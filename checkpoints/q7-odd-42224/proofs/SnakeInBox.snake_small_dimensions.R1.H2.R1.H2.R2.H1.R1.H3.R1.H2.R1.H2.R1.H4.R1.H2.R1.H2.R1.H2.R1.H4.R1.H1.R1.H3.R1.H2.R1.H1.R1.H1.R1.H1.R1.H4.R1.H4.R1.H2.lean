import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s1191667 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 34638307680279) (lf 123709890961569) (lf 17046683655)) (node (lf 46732801122323) (lf 69823216705583) (lf 1040503) (lf 139649520484396)) (node (lf 12819095707) (lf 6241755205) (lf 3195149) (lf 1966287)) (node (lf 102815948431523) (lf 1008925627771322520) (lf 3277149) (lf 102815948431523))) (node (node (lf 1122439) (lf 105565331554472) (lf 13355992209000642732074) (lf 16107372568)) (node (lf 30238247673875) (lf 140200551866551) (lf 17181941996) (lf 105565330604086)) (node (lf 87046201075363972919820304) (lf 1827023) (lf 3195163) (lf 17047535742)) (node (lf 1062946280693907596) (lf 105181121531399715726917660) (lf 3309935) (lf 1062946280693907596))) (node (node (lf 112160656195725) (lf 104466155389082) (lf 139104396091565) (lf 16107405340)) (node (lf 14563942553) (lf 565315) (lf 1153061708313116862) (lf 117660227125306)) (node (lf 2617548835) (lf 6107619411) (lf 3506487) (lf 2617548835)) (node (lf 35737416622125) (lf 139103053652125) (lf 3359103) (lf 35737416622125))) (node (node (lf 5435957261) (lf 8389042221) (lf 9372022478413690945710) (lf 16912810108)) (node (lf 121506572230797) (lf 972891882211803272) (lf 3195139) (lf 139650862661696)) (node (lf 99517413499043) (lf 12618104422856248573974) (lf 3244363) (lf 99517413499043)) (node (lf 132504104607889) (lf 140202833862875) (lf 12886007872) (lf 132504104607889)))) (node (node (node (lf 1409359877) (lf 11437512780695877238806) (lf 9445746397715736690848) (lf 94568200896536)) (node (lf 46732801155093) (lf 96114251527134608856825886) (lf 8523800631) (lf 12080144436)) (node (lf 1318945) (lf 14832738501) (lf 3260687) (lf 17047347326)) (node (lf 129205167055019) (lf 104576584825608357357961242) (lf 3318163) (lf 129205167055019))) (node (node (lf 1122313) (lf 105565197238424) (lf 16040943787) (lf 98966515908636)) (node (lf 84023517438318590189256710) (lf 9371810785588751548590) (lf 2089087) (lf 117659958689846)) (node (lf 88521223381137) (lf 1513254010252525584) (lf 3522845) (lf 88521223381137)) (node (lf 3288719399) (lf 139103053766869) (lf 3252619) (lf 3288719399))) (node (node (lf 385055) (lf 8389140539) (lf 1080994218401956012) (lf 12080971828)) (node (lf 10404368998033204142098) (lf 5704818693) (lf 141304359002305) (lf 138550948364346)) (node (lf 1351843) (lf 51132995510293) (lf 3277117) (lf 1351843)) (node (lf 106114751783085) (lf 9298154428528259072156) (lf 10201653272) (lf 106114751783085))) (node (node (lf 3288604689) (lf 11658900736126495326236) (lf 1153054011731837104) (lf 102266124582956)) (node (lf 990879889489084564) (lf 876623) (lf 3285391) (lf 1966147)) (node (lf 1368103) (lf 118761685827734) (lf 3211601) (lf 1368103)) (node (lf 3557187619) (lf 140202699612375) (lf 1695879) (lf 3557187619)))) (node (node (node (lf 2483200005) (lf 12282405017) (lf 1925283) (lf 105563317338136)) (node (lf 83418980840616371454885892) (lf 106115691405471) (lf 8389615707) (lf 116560312827956)) (node (lf 35736342732825) (lf 14832738445) (lf 3195157) (lf 123159664394326)) (node (lf 1417261) (lf 122060556427418) (lf 3440993) (lf 1417261))) (node (node (lf 110512261177481) (lf 8254906427) (lf 7315742765) (lf 10469531676)) (node (lf 1253401) (lf 4362592305) (lf 14093884496544902398014) (lf 138550679928886)) (node (lf 123705863938193) (lf 132506252353737) (lf 3522861) (lf 123705863938193)) (node (lf 7449600047) (lf 139103322218709) (lf 3449251) (lf 7449600047))) (node (node (lf 1187975) (lf 8389091357) (lf 69826438324271) (lf 1638568)) (node (lf 119859250970779) (lf 1468216364241534982) (lf 141304224686305) (lf 12885549120)) (node (lf 1351717) (lf 1531274456545656852) (lf 3350935) (lf 1351717)) (node (lf 106114751766697) (lf 69825498701915) (lf 11543830572) (lf 106114751766697))) (node (node (lf 11879587985) (lf 69823350956091) (lf 1153054011597390000) (lf 11543371820)) (node (lf 2214846487) (lf 1925325) (lf 3416479) (lf 1884360)) (node (lf 8486285992611741450374) (lf 119311441764553) (lf 3359063) (lf 8486285992611741450374)) (node (lf 3691405331) (lf 9371950412022486253726) (lf 14362402902) (lf 3691405331)))) (node (node (node (lf 73735) (lf 12953493673) (lf 16040911047) (lf 116558433779736)) (node (lf 117110136348821) (lf 140200686117039) (lf 8255266875) (lf 16107601972)) (node (lf 53328528744465) (lf 647239) (lf 3277079) (lf 138553498501216)) (node (lf 130303739125901) (lf 53332555767885) (lf 3424613) (lf 130303739125901))) (node (node (lf 9887797121270329483268) (lf 12752216234) (lf 139104396091627) (lf 116558702215196)) (node (lf 1261025489527685128) (lf 12953575585) (lf 141304358756543) (lf 13423296570)) (node (lf 8264866511433774596240) (lf 8855446076609906966672) (lf 3506485) (lf 8264866511433774596240)) (node (lf 16040452267) (lf 139103322218653) (lf 3219847) (lf 16040452267))) (node (node (lf 1433759) (lf 4362444829) (lf 140203907735783) (lf 14362673238)) (node (lf 88521223397517) (lf 7969930299079227113608) (lf 1157564759124213952) (lf 123158187999296)) (node (lf 3557072901) (lf 1761367) (lf 3211591) (lf 3557072901)) (node (lf 132504104607917) (lf 105784551419033653416149022) (lf 12214919222) (lf 132504104607917))) (node (node (lf 3422740499) (lf 69823350956079) (lf 1007699) (lf 123156845821996)) (node (lf 6375596055) (lf 1679437) (lf 3178761) (lf 14362001487)) (node (lf 792726454291169416) (lf 123709622493337) (lf 3539287) (lf 792726454291169416)) (node (lf 3557187621) (lf 1585320401457348640) (lf 1966087) (lf 3557187621))))) (node (node (node (node (lf 1335431) (lf 11437260579116744491030) (lf 8302034753247350751392) (lf 17046757502)) (node (lf 29139004497941) (lf 69823216705567) (lf 974935) (lf 100067638165556)) (node (lf 14966579355) (lf 14027432133) (lf 3162383) (lf 16912449615)) (node (lf 129204227498147) (lf 1794139) (lf 3211615) (lf 129204227498147))) (node (node (lf 1237127) (lf 105565331554456) (lf 16040960235) (lf 138548666662936)) (node (lf 30238650343447) (lf 140200551866543) (lf 17181941980) (lf 13423263798)) (node (lf 106113677910173) (lf 1958095) (lf 3244315) (lf 16913399932)) (node (lf 1062944631225090188) (lf 123709890978005) (lf 3342703) (lf 1062944631225090188))) (node (node (lf 112161729937549) (lf 4362559541) (lf 132507057627309) (lf 138548935098396)) (node (lf 7969714099905612644488) (lf 581699) (lf 140203706269886) (lf 123157785346106)) (node (lf 3422855203) (lf 5839151123) (lf 3359035) (lf 3422855203)) (node (lf 35737416605713) (lf 9298167940976811344076) (lf 3383707) (lf 35737416605713))) (node (node (lf 2214731785) (lf 8389042205) (lf 141303419363565) (lf 17047027838)) (node (lf 88521223348365) (lf 647245) (lf 3227907) (lf 14227767363)) (node (lf 99517413531813) (lf 122060287959238) (lf 3260747) (lf 99517413531813)) (node (lf 8855234388183685070992) (lf 140202833862871) (lf 1105987) (lf 8855234388183685070992)))) (node (node (node (lf 2483101701) (lf 11437512784544503480342) (lf 9445746396616225063072) (lf 98966247473176)) (node (lf 46732801187861) (lf 96114251522628260181950494) (lf 7986667575) (lf 13423247412)) (node (lf 35736342749209) (lf 15906480325) (lf 3293455) (lf 123159530176596)) (node (lf 129205167022243) (lf 14967087323) (lf 3342687) (lf 129205167022243))) (node (node (lf 1188959098322862084) (lf 1531963) (lf 1925291) (lf 100066027552796)) (node (lf 84023517546408279781031942) (lf 9371810785588751548574) (lf 69827243532351) (lf 123157516910646)) (node (lf 106113677893785) (lf 132505178579145) (lf 3178785) (lf 106113677893785)) (node (lf 7449485359) (lf 121510733455517) (lf 3375481) (lf 7449485359))) (node (node (lf 647199) (lf 3959857197) (lf 1135037413930401964) (lf 12215189558)) (node (lf 102815008792731) (lf 14228717765) (lf 141304358904033) (lf 139650460008506)) (node (lf 11476983971) (lf 1531274456545771588) (lf 3309885) (lf 11476983971)) (node (lf 132503030849709) (lf 9298167940976408625308) (lf 10470088732) (lf 132503030849709))) (node (node (lf 5436088337) (lf 11658900732827557789724) (lf 1085498367919390896) (lf 105564659515436)) (node (lf 990879889489084556) (lf 12175328519692063703106) (lf 3293443) (lf 16912449603)) (node (lf 30239724199971) (lf 999917878962077846) (lf 3342673) (lf 30239724199971)) (node (lf 3557187603) (lf 122610245099679) (lf 14227767303) (lf 3557187603)))) (node (node (node (lf 4630683653) (lf 12953510057) (lf 565285) (lf 10201096216)) (node (lf 99516339658901) (lf 140200686117051) (lf 8523833451) (lf 117659824472116)) (node (lf 53328528777241) (lf 15906480269) (lf 3227925) (lf 138552827412566)) (node (lf 3288703013) (lf 1810525) (lf 3490145) (lf 3288703013))) (node (node (lf 110512261243017) (lf 94905178124557991190806554) (lf 68726792478765) (lf 13423050780)) (node (lf 18143619768341) (lf 4362592289) (lf 14093884496544365527102) (lf 139650191573046)) (node (lf 123708011454621) (lf 123709085524113) (lf 3178801) (lf 123708011454621)) (node (lf 12819243183) (lf 123709890928797) (lf 3506553) (lf 12819243183))) (node (node (lf 1433745) (lf 4362510381) (lf 1648378493627121710) (lf 1376335)) (node (lf 1286173) (lf 127008023060679) (lf 141304224686273) (lf 13893107776)) (node (lf 3020202019) (lf 120960776315076) (lf 3440961) (lf 3020202019)) (node (lf 97318390276241) (lf 69825498701911) (lf 12080021511) (lf 97318390276241))) (node (node (lf 14027071633) (lf 35738356211759) (lf 1007735) (lf 13892943916)) (node (lf 4228128799) (lf 1794255) (lf 3449251) (lf 1966280)) (node (lf 11342766245) (lf 119311441764505) (lf 3408215) (lf 11342766245)) (node (lf 3959840787) (lf 1843297) (lf 15033171975) (lf 3959840787)))) (node (node (node (lf 188423) (lf 12953493657) (lf 16040911015) (lf 117657945423896)) (node (lf 116558702772373) (lf 140200686117023) (lf 2072701) (lf 138550545711156)) (node (lf 53330676293657) (lf 778319) (lf 3375385) (lf 139653010145376)) (node (lf 130303739076749) (lf 68725987057749) (lf 3359083) (lf 130303739076749))) (node (node (lf 95118293082253) (lf 12752216218) (lf 132507057873069) (lf 117658213859356)) (node (lf 1261025489527668744) (lf 17248559295) (lf 140754603065566) (lf 12482895930)) (node (lf 8265006124671624773776) (lf 5839167571) (lf 3522869) (lf 8265006124671624773776)) (node (lf 16040583343) (lf 139103053717709) (lf 3391869) (lf 16040583343))) (node (node (lf 927837191354318982) (lf 8389140525) (lf 140203907735727) (lf 15033761888)) (node (lf 121506840682651) (lf 936859236700815496) (lf 1157564758318907584) (lf 15436611648)) (node (lf 10773132750418740527108) (lf 12618104422856248672326) (lf 3227975) (lf 10773132750418740527108)) (node (lf 132503030833297) (lf 105785658228184424664121374) (lf 12482723847) (lf 132503030833297))) (node (node (lf 82814444134824463330082835) (lf 69823350956063) (lf 1007667) (lf 15436447788)) (node (lf 6375858207) (lf 5436448837) (lf 3211529) (lf 15033172047)) (node (lf 1400875) (lf 119311307448473) (lf 3359067) (lf 1400875)) (node (lf 1387137825643986964) (lf 1585320401457250336) (lf 1966215) (lf 1387137825643986964))))) (node (node (node (node (lf 1327238) (lf 11437512784544503578662) (lf 9445746397716005191840) (lf 85772107743256)) (node (lf 46731190542357) (lf 69823216672815) (lf 974903) (lf 102266661453876)) (node (lf 14966579351) (lf 14832771277) (lf 3211535) (lf 16913129596)) (node (lf 129205167038635) (lf 6376104027) (lf 3244383) (lf 129205167038635))) (node (node (lf 1368199) (lf 100067639099544) (lf 15906726059) (lf 11275567132)) (node (lf 47832447000599) (lf 140200551866527) (lf 140754468831452) (lf 13893025846)) (node (lf 123705863954589) (lf 1712209) (lf 3277083) (lf 17047617662)) (node (lf 1062946280693858444) (lf 139103322218715) (lf 3359091) (lf 1062946280693858444))) (node (node (lf 253969) (lf 4362559533) (lf 139104127393965) (lf 139648446742556)) (node (lf 1269787) (lf 680003) (lf 141304359002353) (lf 15436562490)) (node (lf 2886000675) (lf 1744981) (lf 3195197) (lf 2886000675)) (node (lf 1369121227842879504) (lf 8265136760400524181660) (lf 3441023) (lf 1369121227842879504))) (node (node (lf 3288473609) (lf 11658630516849915559964) (lf 132507192107185) (lf 98967589650476)) (node (lf 121506572181645) (lf 876621) (lf 3252619) (lf 14362001475)) (node (lf 94569275629730) (lf 999917878962077846) (lf 3342667) (lf 94569275629730)) (node (lf 3691421747) (lf 123710025162911) (lf 1638535) (lf 3691421747)))) (node (node (node (lf 4630585349) (lf 104465886920854) (lf 1925351) (lf 100065759117336)) (node (lf 46732801122309) (lf 106115691405495) (lf 3080310) (lf 12080242740)) (node (lf 53328528793625) (lf 13758931085) (lf 3326223) (lf 15436775508)) (node (lf 1053937981860438178) (lf 14832853147) (lf 3375457) (lf 1053937981860438178))) (node (node (lf 92919001391241) (lf 4228341811) (lf 1941613) (lf 102265050841116)) (node (lf 819742003801809030) (lf 9371810785588483047582) (lf 14093884496544902529118) (lf 15436529718)) (node (lf 123705863938201) (lf 132506252353741) (lf 3277089) (lf 123705863938201)) (node (lf 4228243495) (lf 139103053766813) (lf 3408249) (lf 4228243495))) (node (node (lf 647215) (lf 3959857181) (lf 1135039063399170220) (lf 12483625018)) (node (lf 120409073885339) (lf 14228750533) (lf 141304358904001) (lf 12885450816)) (node (lf 1368227) (lf 1531274456545771540) (lf 3326269) (lf 1368227)) (node (lf 132503030849705) (lf 1826911) (lf 1376391) (lf 132503030849705))) (node (node (lf 5436219409) (lf 1564735) (lf 9445818464107209818288) (lf 11543273516)) (node (lf 990878240020267148) (lf 1695949) (lf 3326211) (lf 17046683715)) (node (lf 100617059377319) (lf 122060220711062) (lf 3391829) (lf 100617059377319)) (node (lf 3959873587) (lf 8265145767599913156766) (lf 14228185172) (lf 3959873587)))) (node (node (node (lf 4630814725) (lf 12953510041) (lf 7315431461) (lf 13423018008)) (node (lf 117108525703317) (lf 106115691372719) (lf 8523833435) (lf 123157382692916)) (node (lf 53330676293661) (lf 8707854109071898083468) (lf 3211543) (lf 15436873824)) (node (lf 7315267629) (lf 53332555817045) (lf 3514795) (lf 7315267629))) (node (node (lf 1155085) (lf 105015911211163) (lf 8389501005) (lf 10469629980)) (node (lf 1261025489527685140) (lf 1441187619047604256) (lf 14093884494345342271550) (lf 105565599039546)) (node (lf 123708011454617) (lf 132505178546321) (lf 3309875) (lf 123708011454617)) (node (lf 11745452199) (lf 139103322218701) (lf 3539321) (lf 11745452199))) (node (node (lf 1302663) (lf 4362510365) (lf 140203907735787) (lf 1695912)) (node (lf 85837127537679366701088780) (lf 1035945575865442438) (lf 141304224555201) (lf 116561118134336)) (node (lf 3557072931) (lf 990910679573102740) (lf 3522881) (lf 3557072931)) (node (lf 132503030833321) (lf 53332690001951) (lf 12080701492) (lf 132503030833321))) (node (node (lf 7674638256168252833928) (lf 35738356211743) (lf 974931) (lf 116559775957036)) (node (lf 6375612447) (lf 1925339) (lf 3514795) (lf 16913072252)) (node (lf 11879653543) (lf 123709622509769) (lf 3424599) (lf 11879653543)) (node (lf 92484965266054652776169490) (lf 53332690051105) (lf 15033491552) (lf 92484965266054652776169490)))) (node (node (node (lf 319495) (lf 12148088985) (lf 130857387475110) (lf 123155503644696)) (node (lf 116560313385109) (lf 105015911309487) (lf 1711436586065690716) (lf 139650057355316)) (node (lf 53330676293649) (lf 909391) (lf 3490073) (lf 1966310)) (node (lf 792728653582860428) (lf 53332555767837) (lf 3211631) (lf 792728653582860428))) (node (node (lf 112710479126669) (lf 104466155389082) (lf 139104127639725) (lf 123155772080156)) (node (lf 10268876937) (lf 17248559281) (lf 140754603065534) (lf 13893058618)) (node (lf 8265006124671624741008) (lf 6107603027) (lf 3359031) (lf 8265006124671624741008)) (node (lf 8781505959783715651750) (lf 121510330736797) (lf 3416479) (lf 8781505959783715651750))) (node (node (lf 1187857) (lf 8389140509) (lf 8855513644349823500462) (lf 1884328)) (node (lf 86322065875085) (lf 972888033719779464) (lf 1157563658807279808) (lf 16107700288)) (node (lf 95119098552483) (lf 12618104422856248672278) (lf 3162443) (lf 95119098552483)) (node (lf 132504104607913) (lf 105785658223678075989245982) (lf 12483354682) (lf 132504104607913))) (node (node (lf 1220629) (lf 34638576148511) (lf 679987) (lf 16107536428)) (node (lf 12819112095) (lf 6241787981) (lf 3326217) (lf 1884367)) (node (lf 58826892337187) (lf 123709622395033) (lf 3178845) (lf 58826892337187)) (node (lf 12148048020) (lf 1585320401323032608) (lf 16912449543) (lf 12148048020))))) (node (node (node (node (lf 872488965) (lf 11437512784544503578646) (lf 9445746397716005126304) (lf 11275534360)) (node (lf 46730922074117) (lf 69823216672799) (lf 8523800663) (lf 105565196386356)) (node (lf 14966841503) (lf 15906513101) (lf 3244303) (lf 17046683727)) (node (lf 102816082649251) (lf 6376087579) (lf 3277151) (lf 102816082649251))) (node (node (lf 1630343) (lf 105565331456152) (lf 1958123) (lf 94568469331996)) (node (lf 47832447049751) (lf 7084410014100092207262) (lf 16980476124) (lf 116560447045686)) (node (lf 123708011454623) (lf 53331750395921) (lf 3326235) (lf 139654889193596)) (node (lf 1433647) (lf 123709890977949) (lf 3391859) (lf 1433647))) (node (node (lf 647185) (lf 4362559517) (lf 1135039063399415980) (lf 11544100908)) (node (lf 10404224882845128286226) (lf 1613893) (lf 141304359002337) (lf 16107651130)) (node (lf 11476967587) (lf 51132995624981) (lf 3244349) (lf 11476967587)) (node (lf 97318524526761) (lf 9298167940976811344028) (lf 10200743943) (lf 97318524526761))) (node (node (lf 5435957257) (lf 11658900736126495391772) (lf 141303419347153) (lf 100067101294636)) (node (lf 720662262378037388) (lf 745551) (lf 3260675) (lf 15033172035)) (node (lf 98967322140834) (lf 122060287959190) (lf 3178833) (lf 98967322140834)) (node (lf 3959857203) (lf 140202833862815) (lf 1105999) (lf 3959857203)))) (node (node (node (lf 4630618117) (lf 12282405033) (lf 1892515) (lf 102264782405656)) (node (lf 83417800140907063963435012) (lf 106115691405487) (lf 8523849851) (lf 13893009460)) (node (lf 53330676293663) (lf 15906611405) (lf 3358995) (lf 138552693194836)) (node (lf 1053944579064422562) (lf 14967070875) (lf 3408225) (lf 1053944579064422562))) (node (node (lf 110511187435657) (lf 4228341787) (lf 8389501035) (lf 105563585773596)) (node (lf 963857191877664902) (lf 1581121) (lf 14093884496544902529086) (lf 16107618358)) (node (lf 106113677893777) (lf 123709085556881) (lf 3309861) (lf 106113677893777)) (node (lf 7449468967) (lf 123709890928845) (lf 3424633) (lf 7449468967))) (node (node (lf 9961593105864873607174) (lf 8389091381) (lf 1957999) (lf 12886278208)) (node (lf 119857371906203) (lf 1630279) (lf 141304358772929) (lf 13423345728)) (node (lf 1400995) (lf 1531270608053633044) (lf 3277119) (lf 1400995)) (node (lf 132504104607919) (lf 53332690034775) (lf 11543085063) (lf 132504104607919))) (node (node (lf 14026940557) (lf 35738356244535) (lf 1153054011731607728) (lf 13423181868)) (node (lf 990879889489035404) (lf 1794253) (lf 3350935) (lf 1695944)) (node (lf 127005875314855) (lf 123709622509781) (lf 3490133) (lf 127005875314855)) (node (lf 3691405347) (lf 9371954918371161129118) (lf 14362001415) (lf 3691405347)))) (node (node (node (lf 1105927) (lf 12282306713) (lf 195720318058532) (lf 10201194520)) (node (lf 117110136316053) (lf 106115691372703) (lf 8523833403) (lf 15436513332)) (node (lf 35736342700049) (lf 663631) (lf 3227927) (lf 16107962464)) (node (lf 90673421184014633310388236) (lf 68725718605909) (lf 3391845) (lf 90673421184014633310388236))) (node (node (lf 9887797112474236461060) (lf 104466155389082) (lf 68726792233005) (lf 13892812828)) (node (lf 1261021641035644936) (lf 12953575601) (lf 141304358887615) (lf 12482797626)) (node (lf 123708011454609) (lf 132506252353681) (lf 3391797) (lf 123708011454609)) (node (lf 12819226795) (lf 123709890863261) (lf 3187075) (lf 12819226795))) (node (node (lf 1433735) (lf 8389140533) (lf 132507192090799) (lf 14228455508)) (node (lf 88521223397525) (lf 972891882211819716) (lf 141303419248833) (lf 117660629778496)) (node (lf 3557138469) (lf 120960776315028) (lf 3547567) (lf 3557138469)) (node (lf 106114751766673) (lf 69825498701855) (lf 12214255623) (lf 106114751766673))) (node (node (lf 1543675923) (lf 69823350956087) (lf 974899) (lf 117659287601196)) (node (lf 4228112407) (lf 128657491869900) (lf 3547567) (lf 14228774996)) (node (lf 11879653541) (lf 119311441666201) (lf 3490135) (lf 11879653541)) (node (lf 1482805) (lf 1585320401457348688) (lf 1884295) (lf 1482805)))) (node (node (node (lf 581639) (lf 12953395353) (lf 1925227) (lf 15436283928)) (node (lf 1237015) (lf 105015911309471) (lf 140754468831452) (lf 102266795671606)) (node (lf 87045020344130017658339344) (lf 1712335) (lf 3522841) (lf 16913318012)) (node (lf 1062946280693907620) (lf 68725718556749) (lf 3285391) (lf 1062946280693907620))) (node (node (lf 112711552966797) (lf 12550750362) (lf 139104396091597) (lf 15436316700)) (node (lf 14563877013) (lf 1153027620231053472) (lf 140754602934462) (lf 116560715481146)) (node (lf 1335331) (lf 5704933395) (lf 3424567) (lf 1335331)) (node (lf 1450033) (lf 139103053717661) (lf 3441021) (lf 1450033))) (node (node (lf 1140957193) (lf 3557138461) (lf 9372026984762365821102) (lf 1966248)) (node (lf 121506572230805) (lf 972891882211819656) (lf 3187075) (lf 138551351017536)) (node (lf 99517145063587) (lf 12618104419007622332438) (lf 3195211) (lf 99517145063587)) (node (lf 132503030800529) (lf 123710025195735) (lf 12885426183) (lf 132503030800529))) (node (node (lf 46730922074131) (lf 69823216705591) (lf 1666398940255895602) (lf 138550008840236)) (node (lf 10671579287) (lf 7315529805) (lf 3178765) (lf 1966159)) (node (lf 102816082665643) (lf 977398781112287384) (lf 3244381) (lf 102816082665643)) (node (lf 1499191) (lf 123710025212065) (lf 16912539772) (lf 1499191))))))
set_option maxRecDepth 524288 in
private def p1191667 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x49c0dd81b904c6093c11e883685c31004131824f057e0a4441b42d589ae0764410833108e20c3c1a282e106ea0b3416d846f004e106416a42e1859a0b8209bc053026e00c423080750336106c0bc41cf85361a0433381e50902123c33985d10662135c24685ab04c6170c31385c102660ffc33b837508120f341f284b1039e09b415f43ff891a16ac2e185a50add0a6e26b83ff0536098c31343ff89ae208441a8485072612342d785ad0b6216f42df856d049e0ffc094853687ff135c19881d9104a01f404580890fbe0ffc41b8293057d20de3a2862c8fbf008c01085cb0fbe172241ac4d70662076441288210e8a20ce131862a85370cc433985d1074e1d1422a829b0ce620b2410c1d91041209622a843b08d913061ba882487ff0ffc09b81270532116c260480f8676203c246402d805a193a418c6b50a77061411c446781c208fa16bc26d047104a61a8834d082a11e424e402d8d4212141c9848d0b6a16b42ab85bd0a7615b401686110112165c2098350805b1a84242848d049e1ad42d685bd0ada079441886e10db609843698393068a126c16b86d706760d34045862f10660c3c33585e10da61b743be845908760bdc1c584c309760a8c152846700b604a401d802c9067178436986dd0efa11642358331060a0cd41e1838b0f8a130a418c6a1090a12342d585c30b4a1b4c1a2849b091e1b6c16b856f0dad20be19d834c861317dc00242d786120b5a416c46f08e20c3c21182f6826b04ac09a82ee85af0ddc16982d707860e2c1b143df89021c82184c37d05a60f7c16bc309060a0b5a0c5c18b047d0a5614b829500b5209626783e3104a1022415c025004e1072414c29304760afc06581ce904b0ccc41248278ae216aa016c02d00e9209614c84be9047093c326482186460c7c23743cb88f20d2a1e3c33b06bd0bbe1e582ef078d207e2ee805a86cf027c1e68366903b10a40c6481b800a20660ae81810339205e2df849c902b123c25848138112022c08f4811814a02da407c7730695203627a834c8acb1594175480b84de141228ec51d0b2a16cc24645bb84861b2a278c4f10b752026214846a900f022405d47eb87360d321efc2d307be1faa402c4790699200e05180a10e6514de29b856d03f611f41a64801879a0db2282c0a50916081a27bc4f70a3d040e282804e81a3040c06847ff890a1aca2b0c56105d51ff61fa80b48ff7046c05a47f9807e03ba2b1c089069d13a617584e90ac51fde01f81a48feb06140d147f38036007410445718b8615c23f8c30f084a0bda3f7c38d019d0f9e284859f0a9d0a6e0e7829b07ce13023f6c48109191fae20682f687bf0f7c1b141cd839a016a3f4c63f0b9607862078004839f07840e7805a8fcf10fc17b455d85a60d8a26fc4df0aba0baa3f2c5b909c112d6032806305690fbe081838f07dd12ce19d835c88e712d423984b28fc711dc23d84b08fc3122413f82068fbf0df43db47dd89a21e023edc18104711f663e5805b0faf032c14f823a8f9705fc3e547bf82fe1efa3eac459099a12f23e9c42d094d1f4626484a08f9f0b4c1b64237846e048c0bf805a8f9b157c17547cb853a08e23e4c2450d911f1e38c825b0cf11f1615182a500b51f0e26387c187c612fa3dfc0cb00b51ef6065823e8f770ee426384a28f73060411f479d812a1e723dbc12d01851ed61b485f08f670ab411d4291851e0a423cbc3d309611cee39d823881fb08ec11f80fd0f2d071e0e3805a8f6300140c382388f5f1cfc02d47ad84b619823d5c09501851ea61dc84a28e5f1cbc0fe47a7877204b4198837d08151e96242848c8f47094c121866885330a6414d805a8f43095c311479f84a6095c33f479d877e0d5a3cdc41105ed1e66136823a8f2f06dc02d479582c207f224fc393093d1e4e0ea844108e11e46241848c8f1f116425e478d8882127a120c18104811e2e16983688f13165c29b84f189e216b424647878bc21dda2cbc1e503f50a46148805a8a5306cc07e805a89e713dc29443038b7a165a16fc4f30b5e123216ec2df05ba0c0c1664785826a030a3c1c33b069d1e0622084a08a4316e4290477f8bf600123bec77d03a2075436e477d8cd6077433e477b8baa00123bcc5d100091dde0ae80048eeb0e741a847738a6616b23b8c21d043e1a1a3b7c5ed0dee016a3b6c5e1000916662d885988ed71774002476989aa128a2c6c7570b191d9e08180ce8ecb14f42e1851a8ec7013c17585050b72157a3b0c3b306ad1d7e1df84a28ebb09b41e684be8b2716542c9475b86f20d5a3acc39d022a0fe23abc5c30b811d5611c8753829e00123a8c5b10b5d1d3e07f80ac8e9b03341c8474b87a60fe23a4c3bf094d1d1e2e2853f8b6214fa2bac5c50b6215d23a2c3b7074e0bda29cc4f70a7513d627a85388e87169423f4741809e00ac28185b709f11cfe065823a8e7b02640fe473b83020012286c03b034913be02784ef0a191ce601d8074824f049c09b805a8adf0cec23f44f589ea15ba0c7c1a50342051c0c747378b7a16ea39ac5c30a791cce000804f09c216e428244e58002138e27284e28aab13dc2aa45338b7a15b2276c00109de13b20e2c04f038a140c2db8532846b08d40d041258262049402d473182660afa397c15f00091cb624580a506bd1cae1d683c105ed0f5605383d504ea1ca61ae847d040d) (q (ReplayFast.packedGroup 6 0x4da11ac777033d063e1278830817b00bc36e86d30e8a10ec3698235026d00be016802f017a084c41140bd87260d1424d828d07ca0f0c18780bd0bf6076410a87f70b92059e0a88127811201ca05ec49b068a0b5405e81d70fb102f624d8345051a0f940fb821307860c4418781a10fee051c0b340738a6e16f42d6848d08ee11d440681fa805f04dc01681270dc21204247849b09b21b742f0834505aa0e4c24685ab0b5e170c2d885c10b7e127421680730902123c24d834505aa02f401783e507860c14416407383b6072c02d829f048100be136829d053e12bc02d844f007611b4039802e824f17840168127026f093c35a412785421cea016c02d04c2049c3374135819e08ea093c137024e08dc09a802d026e049c0c782630c65063e0c7848507261bbc30a85e501120a643a2848d030a16b423385bd0f7e067209ac137024e04d411bc53d10661a942ec82370d4a1d1411a843b0d5d04d60938137005a098c12785e50d7218cc09a86f2856f0a4c11c423783ae072402d8291048108d63a2818508ce068209ac49b068a04d40ec84d7057e0a4c242848d0b5e16c42df8393017a08dc216849d046a123c384423783b20afc017803b05220c8c18f846c846b076426b82bf052200ec073823508761d1209bc02d04c219bc09b8485005a1a8a09bc137005a063e12786b8806700cc0274137805a049c09b81d10ca104de016848d0b5a16f42b68127068a063c1c081370046009c2fa85c901121fac19d87b4826f126c1a282ef017a07dc09b82370076206c112418f824e00b410f8650826f126c1a282d5031e0a42093c02d0d9d047e027811f0067140c2db852a805f08d4073402d84c200b40198127005e0adc09b867c856f121415b8263026618aa09bc2bb03ee04dc170c1d104490a660eb81c900b60a44065823d030a1d1209bc393026e17a42e48745011212342d785ad049e16c42de85dd0b7e15b429b8185069a05440cf8479080104de0fb8225068a126c3808299074e04cc09b8291039d04de1998031026d00be019867d09360d1409a802f056f121414d84190bb21a94260402f85da00cc3808299005e07240eb82b70162169406982e0805f00bc176c0330577098c320402f805e0aea170c7df0e8a037c0c2823c857700cc14c402f805e00cc38081cf8a761d12017c033005d04a6169836a805f126c1a2802f049e098c09481cf05c104a613180b1025202f43ef41cf85da0bcc1e44129849e126c1a2802f06fa04d409482910d8d04a6190831f025100be1be8135066600bc09b838b02530aec204412784c200b40198393024e04a40e784850d5d073e1f381cf049e126c1a282ef05aa0ffc0e485fb0f5e1b1a1ffc3e7039e17ec1ff41cf89360d1417781f7025e075c01d81cf017a039c03a838d060a0f0a1f3c49b068a0b540c782990bf60a420c7c49b068a0bbc029812f03ae00ec05e80e7071a0f0c178830f046a063a093c261005a00cc09382610cf9049e01682610066147c09383e70392106a2d2c24100b5106e2fd824f09360d1416a82ef00b61b1c120c0cb04810f9e130802d006617ec20d428985120f9c02745098b3e142229ec24f0d3d106e24d8345005a0984019851f024e04d420d829886730c1419c451f824e17ec24d834505aa0a4414cc24f0d8d049e24d834505de04d40eb802f007601d418283c3071a0e2c0738127090a0a6c35683770ab9049e24d834505de02f62d2848c80670e4c0fb8127006604a405e80210532073c3d887fe85330e4c0938033025202f4010802909360d1416a826d0faa0a4414c8419091a16ac2da85ad0b86155c2de853d0b82147c2b6824f0d3e183c36186b70bb61aec36581e5040a081c0448807091e12bc3c48351023206bc0a0801510051f561c98033025202f40fb81cf80620892094c6670c1212143d280890b5e16b43c485b10b7a16fc2b68128817b049c019849b068a0b5417781f7039e02f43ea82248fff07641ff47d589360d1417781cf03b20e4c3d8848d07fe16b401285c90b7a05e404487bf82a214da3d8c481090a1acc3ea86ac87ff126c1a282ef072612342d785ad0b6216f42df856d049e169411b860f0d3e02240948788846f0bbc16a83ff01b608da2d2c5ad0b7a15b42d785b10b7e0e4c03e80e50a6e0d340a88479034a1006216849c817b076405e85cd080115be227841c817b02f401285d90b9205e4242808902a21e220e7c1d9025e073a05ec26d05220a6405e841989021ffa05ec48d0b56170c29e824f0c1e1a7c04481e5040a1e240b4815102f100ce09385a5004200bc01984190ade126c1a282ef049e19a401083e507860c44017813505aa02f407380cb0f62016a2b7c1270b4a008401780330832126c1a2813503b215ba2d2c21f0b4a191a39cc0e70622010a2d2c127043e173424d8345026a076417781cf083215be411841b85de0ffc06f8241848200121ffc3e507fe0c3c1e1441989360d1416a84018522208a1ffc2d505de0f941e1831101ce1efc0d043e5871a08ea16ac2ed05e60f0a14dc483090a1aa20e7c3350e71049e1a284d70536073c410812705aa07dc11242e18b960a4431642d583b20cc426b849b026a0df4204838b105904de03a831100760f22093c4d710420764198847108de10ec09b82d500420cc426b846f05c220b41c6838b0812) (ReplayFast.packedGroup 6 0x214e0af877890a3057c28745998b32105a427c15f0efd21360af852a859b0c2c166484b82be14a23dac4890f6a040c29fc3d709610e2e29f83f881ff108c1c540af81fe02ba22fc26308bd18de31b82f6805f12043f68277005d2126169841c8fbf11e43ef8390908f001428984fd00460db20c1c43b03052116402849c8f1f13143c7479389a21e4a421c15509c91cae1e0843f094d04be22c8842824704bc09146bd8d7a1caa3fbc1d50fed048e091805a8e731ce4074484387c6132c25d484180ce018c1fd483f83aa11a2419c39b07f120c623e835e8b1b12c42c683f886c70d8c362458f80fe021c15545418aae08da29fc8310b1d0d8e207876a820b0da41b181050159114e2a0853f08a61714419483d881213fc01b476389261d8a41dc33b06b51d8e24a87629073040c233826a906f0ea41ab4835814a141423e835c90670d7423c85ae861f0c3c25148318a660d32416c3930945152e2a58268905310f417b482586ba146c05a4823822602d2410c25704921a120efc1b503bd207e0ac81fa903b1f6c29447478a0a1d1c17641df829606320e6c1df0399206e0f28277040d203612a869a88bf095436f40398072117c081480388fe15823ffc1ef03e20aaa3fac48707a612b23a3c4530a8116de13f81ed0b6e1d1c28240f9879a2052017c02f096103c607880f907f109f60f680a304f91fc622a84ba8fcf092412786868fcb11442574317862e0c6c1fb47e1858a0b041a545d78fe6175a338c6710b9e19b43b145db8c9a198425186610bb6193c269865e8bb7198432f82450bb6191a3d8c4b50f6108c606e814f033908b61168231046d09f613e82068e0b1c1417b47df879a12c237bc6f705ed1f562e5843f0db91f3619684068e031104222870105ed1efe24184b28f6b0a1c14281028f63045c05d41f383e61ebe19f84208f2f0e141a684e9860213a23c4c7950efd1dde0f682368ebb06ac257474f872a0fe23a2c01b003202e23a1c15103f91d06399872509a21c6a399c4c7098a1c5a398c2fd05f60d422a5c0010a95160618b831b07f50c061a68301069d13a62748581074115f61c2840905aa15f42c383d906761e0c1a6830107411bce16282c1069d1bbe37d84d10dfd1b4e15586bb8b060f6235bc10b01f202d21c2c33d070a0d32352c3d301550e2619e839507a20e2215dc33b067e048615d80aa806700cc09046a3863a0c6c25645dd892e0f5c2ee46558caa0bda347c32907f517b60b085288bd30cf41ca834c8bbb0a0c25845db8882129a2e5c6d305ed170e00d8019016d170613c827b080116fe34782f68b7b1a9417b451b8ae2146a2dcc085073a0d322dbc4970b5d16c61ca83990ac916be24387968b5310042d3c47f05a1169626484a28b430f441eb87628b3f0cfc050807a8b3b19cc3f3867c8b370cfc1a644e384861b221c3c38701920f64271858a809f013c2d083dc8b2b091433245898a0a1d74176457b8af6189c122862c8af7091c12c86688aef1224102456d8dce1bec2f987328abf13bc2c5455b89e2140c399440b881612e4201455783d207ac2724551854208e22a6c1e5040d15160f282048a87060428b453d82fe0604275805a8a6f068421d82f68a6b06043b64531899a20a2176c48b05d914ae2fa80048a5317fc00245278b92001228fc5d90009145e2f680048a2717c400245118b960012287c6030009142e2e680048a13179400245078bd20bda281c5e70009140600b800489fb009c00244f18bc600121e4c1bb079113ae2f4800485a30c6416182d089cf15442a644e38aa2149a270c55109f9013e2c4804e8003162400043ff8b3e0ffa260c5a90a2d12de2d4851288ff16a42ad446d8b721f32155c5b90555119e2dc854488c316e4288445f8b721402204c5b7081111762ab8530884316f421044538b2a15da20dc5c308350e262e1838880f7170c03d44218b4e11fa20dc59b08410e262bd838883eb14d40fa407b8a1e01ea027c50b009d1026281804e8803141c027400189d600021ffc4e700010f2625b842308c60f221f8c01b10050f5624583d4826f0c7409b43ef80321d021f6c43d0fe90f9e0f687e086530c5c19443dd863a114a1edc31b07b90f6618d83d886730c6c1ed402b803200aa168c01f05a102ae00d80aa8153006c054431f863e0ce2057c023015d02b601180ac82e300940b84323864611721e4c32308bd0c8619083f087870c841f6438b864611821bec1b910390dae06f87ee86230c841f742f380461d3a177c4cf07c61012176c33b014a0d72175c51905ab142402742bb80021f9428a42ab89c200020c1c183033d0a5e1cd82968553170c2a1407180e214a214cc48f09020a5e278849c852b0f8425f424189961f020e5c1db0396016a11bc5c30e8508562f0873a83b3032400084e30a45075e15580590551073e1998402826f0bac229855f0b721672017c7570b5500b6130802d005e04dc33541c9879a0d8a09bc2130c8d00be01782630fd102f61c584be80e7008c012820c805f00b401780bd049e01cc0ec870100e607640e481d7026e0a3414b824f031f1af440f407380e61cc426b8701049e04de0e786c680e7093c14683a707261af42ee829500760854307808900e605440d287f1033902f601786d30e8a063c05e81b3026e076c36e41378bc21b4c016805b053e))) (q (q (ReplayFast.packedGroup 6 0x241e389825b0ced1946325848d0b5609dc4638907079a1974094865092170474484c1c30569241e24685ab0eae1cd413b87e3040e027c32e878b0ca104a63ab873502510b4e29481c984b61de2094c2d30252027c0e449058cf61e5418441c9840e07243f1464b842e192a463c8c706f619421e5c3cb095d240e00d801d038d240612486c28fe7006c22987f291ff221c323465986321962035c3f900d60fda442c88510f923b617d834a918f231c32d41b5819a06d2463c8c70c9d01a603488ec918f085c325865704ee0c6432c83770ca1175e1a5856100220cfc25b808e8adf03bc2538313008515662b7847286330d643f685ab0ae21d5c1ad86e50b5e0c641688493092a231c2ac839908d9013e01787e308e6124c2eb831d009d225613b82710d3d16ee12982550b76191210bc217112923f61e6826d0961230612a8640904f209c460877b8ef606cc3cf48fb8cf623e60d9830891ef068c28b48af915e219247ac23b11e71fbc1ab47a384b2128c25387a30cc923c631488ef83661dea476c06d07f51d3e1e8874e823f0f4c08f48eb8d32094c33e42df85be1642474c5ab0919239e12a88e584ba1a6a413c62904ae190a3dfc7bf104e1232471c8450d2d238612c867891bf0c3c38b888b8872222a08fc39b11bd01ae035811e91bf205446ec2b307f116ee34084eb0b7505c60a5817090cb219434948db84a616fa46cc2530ce9235e26085c0829708340a5823891ab091c44f8684917322e433282590c5106d61d680e882e3083411c81b502e1234e123876a91a30e74045882e919f103c3bd48cd84861b0c12a863d04a6232e33c88c9836614aa41dc3f905fa0e5423646e587a620ea2d4c3190b510d6e3ab857105860d6c37243c78036007c1e385ee918f16cc2c985ab0eae15c41e985af06b611341fb8493092a0b4417d8802918b124c2b048c3872622f645e84a2918322943cf48bf877e1d7c45ec4a70f47110426d479f8f3e1a6c12d86648b2b1e8c2ca8684914f229c3bd410f821e0fe245dc82109c61a6a45cc25504a6189a256c1b1026e12b245bc8830cfd22d60d985129167090c36048b1834614aa457c24304ae094c3608677115b068c28948ab887a0bda454c3c3098515be0b482cf0add229612b88829103128c18784a10c8a220434047a18f421842451c1a30a4d1f9e22283c1094d0bbe1b7813307660bba271c1f709c61f9c12b86b489c7138c36f481d90fa1b7c121881c913f228c12a82430c590f7e44a848507be227c10986ac913f0f7c242889e90e711140c643df87be1b6c12b825504a6090c31f867b0d8a068c184481d903a1b22387c6d504ae1c3a1efc48510e622941ef82a103c2000c3b688a784861daa452c48510e601cc0f048a38d6a093431748a183a61114286489f90e6084c44a489d898a128a44dc0cd05ed21fe150820c87bf120443f83de9133115417b4897898e132c39148958cba103c285489388be095c121879f11061b223eac6dd08721f52448c71b07721912447c07d01692236150881c91170eb417b48898366147a443c1b30a1513ae0d9850e841713ac10541a389d6068a0d9c4eb0365048e2758122839b13ac0e642f789d60bda038c4eb00e11f1627587c48a6313ac29841cb89d6072a07ec4eb01f91f6627587d8852313ac148405b89d6016a092c4eb0249221627581b30ed921b6436871e910713ac0d9852891030eb421e870890ff103c287487d8f3e1b7c130866a90f701cc002445f88be190c12b862e90f313ac32281b30a1d21de1df852f030a189a43ac0890ff521ce207851e90e30954312486f874e1d32432c2550c75211612a863e90531ac435383bf0c550bf61fc82fd07f5206e26080aa8a5f0efc1d483bb0c6d114e1e9845282b70004297815a903310b40cb4165829205923dec09303f91ee61dc84a48dfb07b442240ad815a0db20a6c14d02e113ae37e840f09d515de0f282770aed1e6e1d6874c8a6f053c11c447784a61a5a105c1b30006016c065873881ef03dc05a420388f608120e3c20b08ee080a0d1c81b03021e6c0d18829038d068e0c0879b0345071e33087bd038d06ce0d987da838f000c40c81d3038d06ce0d985370cbd06ce3cd80031032074c0d988650f7121b612b86da8a6f060411c823f02021e6c001881b039614da0d1c149034521ae24785ae90cf219c15a486983ca1412433c11b0f42182a3cdc81b0f352196080805a90531114414479b807e1e6a29bc1a1088614da187c30f0941211613f8576903703343dc480f81120d323efc07f0b3511be237830708d10a3e21c84a4836312c40d884ac83130a3c0c482388f6714cc39b88448f2f033411d4765884a08e22dec4a10e560eb421c85bc8b3f02e43b2820a8913122440d43eb819a0fa41f587b2890f1bcc24342bb858a0aea226c483101d111e03f859e85e3111c178844c8afb0c6c2be448786361e5a23ac4750fbd0d6e243835a8e53122c3944835891620d22adc5010ab5168618d85a08577006c15d47f788861fda2cfc1f10b3d0e2624a83888b3b217c2ce48638132145a430c0930a4d217e21e87008ce719cc17b485d830a08fa42dc43d0941208e05288228e131c2417b43698046009c1b44859878212921adc3d30b5e11e41ad40ff88e203fc2374857874e0e421c5c115073a0e2a42ac15f0a4d) (ReplayFast.packedGroup 6 0x22f4304403b84a6013c24685ad0a6608d42da84f7042e16cc2c985550b561d5c39a810f007609dc2bb848900da023408d861901020f2c024408d821e0c5c054404983ca0c5c04680488077090c1b1804f091a16cc2c9810f0b5a14cc2da84f70076183416286a68077094c3eb83670cae19d43e5876f03a600ec45e83c1075a1bdc2a1843d03410d9e24685b30b26043c12985ad0a6616d427b804f06ce0b14027849b11450d9e30482c58236201c43a8127101e002c0aa82ba846b0b1416086e30ac6184a10bc01b0bd621d42e341a3892a0f4446e84b08303023c340406b89d61a02027c04f0dc201ac39382490d96096c340825d10f101ae027806b0d3a08740278662811f1f6c287406b809e1b8412a864509361b8412982430d021b2c0d1850e809f013c03586d90c961c6412b808e80d7013c325806b011f087434a406b9162013e325821d00d6013c34382170d42023c36f85e1030212342d5875710d609b413f86b50e7621f20c0c181046a09fc35a86df04c62214317423583ca1b7c36b836711d106061bd86ce811f013c035864b03020dcc41b808f10e208d20c0c09503010dce035837b009e1b3a1adc1af0ec5023e25184a710e2136c21f808e846b0eec047c5cb0c5e097c44f866b0a6a10f425084db03aa1e1c0cf404f8c960874027808f02bb1a6c08ec25d122a18a2047c893009f192c035804f011e08742ea879d0c52235412c86650f460ea41dd85bf087a061425084db03aa08d2047c64b043a01ac027837b0d15013e027806b0c960954129879d0c4e227c45e88770a5e10f425084db03aa067c0ae8510809f01ac0478373042e07dc129846107a609dc0f287f3091a16ac39a85710eae0d6c2bb86b90b460f54239811d035e013a230c865117e19da047c21700d60d1424d825504a620a445e866680d701ac325808f0dbe13d4259408f89c6029c047821d08c1023e047845e89eb098c3b844e384aa097410e869a896719643b844618d3623bc31441298c86096c31340a7843a1e7a047c8a509c501de12d866680d7192c03586d5043a126c34882430d7e095431c88f711b101ae32580770ee201dc34f848d0b66164c2d685330b5615c40f285df0d9a1b4404780b1014e0a1c142812907a60cec46886e500d60e641ca82370926169c2b0412980ee1a7c04780a704fe1ad4136821504be029c24685ad060616d429c80b102ae165c09482eb86920e4c0b5c7d3082d04a61428287091a16cc2c985df0da201ac1e686d70aba1b3a053c48d0b56151436b848d0b561cd42a6809f0d9e1e2c36d407780ee0874325401384ee1fb42d587570d721cd448185b30b2616b429985b50aaa0f2c087806d0026096409440778d3e023c05383cb00ee1a4a094c27700da043c1028013022a02a615a80a907f901de13b87ed0b561cd403b8129040e027c3c5869682531d5c13b87e3079a04a434b4013840a004c103410f87ae043a09bc2b507fa06ac328408d811a0b241ff84f506a102a60d4865080930124054816b05d5029e34f849b014e094c1e588b30cee22b443240f1873204dc23940a786b21a7c05880a708c2230c13b87ed0b561d5c35c87350aee122448185b30b2616b429985b50aaa1f8404080f10152012428c816b05aa01b608e82b500da0ff2230c7ed0b6a14e404681590b2d029e34f87ed0b561cd4244809f011e029c129878b0cf50ffe046881e814f094c337408f8c96029c047821d0d21023e053864b0ee21a7c053864b011e0f2c10e8692879709dc18c408f814e0ddc03bc64b043a1a2a009c6b900260d3423c859b095e14640d782d480271ae403b80a90a2a146423082d5011e06bc00983ca814f126c05383ff0daa090c35f825511ee18e21ffc0a70d3e126c259848d0b5616b429989190dae2344317854504fe1ad40d1876c809313b41ff82ab0a3202a4024804501e21ed424985b0896712cc34f8277014e0c640fb849b10ca22b445944b3814e09541bb824309651ae618e831b08e512ce24d86330d72068c28440a7814e236436a40a78d3e0794058891704a61b4436685df091a16ac2da85ad0b6615c429c85330606164c48c86d707a6234437284b3014e055c0fd8545050a01ac1cc83950692105c1688431100515161e985450db524661bb86ce922f1a7c3358277122e0ddc3374917863219da34fc2170c96245c33389190d42126c12a862b04861a7c0d1851e922f085c325891712330874341491784a61a82463c2590c7922c624d86d904a619e412182550d8622c431e464b8cb6192c3274215842a19aa0c0c76d0c5e097c44f866b117a06041d480ce90e30efc3ea84a6819f08e4067823e8b470f4c13b8791005e16ac2d9847b0926125439a85710eae164c10283d508e60fec0d783dd87ba04dc2d1832709dd192e438864b118e1984324825d0c4a1cf40a4850a86cf1cd43ab820706ce20523e4c25b0f9119a633f82490cd124563cf88ef91de2082463c64b10e2231c324809706ae0ea41dd8655081a1972489c053055921c6449864b118e1e7443849118dbe098c32cc6590c5d151639a85710eae15122cdc33b067e02a2040c0810b35033e08080ce921f19f42acc1b30efd15162a285590dc91fce3f985ee921b10e42ce464b8c96193a2aec55d0db5196644284e28ca301b40e2464b8c9609dc32886590cad)) (q (ReplayFast.packedGroup 6 0xa0e046811b03d605ac24d801503e60e4c1ce88bd0c4d07ce08d848d0b66164c3a785ab0eae1ae42d685330b6a15543f08283021e0ff403680850e6207ca17fc48d0b6a15542d985930b561d5c1404283891a16cc2c9811b07fa043c2d685330b6a15542d587570d7202040fdc7e108f223b410a416b85060e64046811b01a6005424685ab0b6a16b42d987570aaa13dc18185930d720ad40b5890b032a07040fd82c187ae105c1a482c907de02ea0fdc2c103f505ae08d82b50d720e4c1cc81eb05ca12c425783d70356071425a816b01750bee2a384c109ca02ac0f7842085830b0420b42e58936085445e866c85070a0c17285c48507023414182e50b210a0e141855305cb1d443f64283823607ac140c06d02360ad41fe810f0e9e1ae424685ad0a661f840f982e505f60d2c23c84af03560f7213fc2150eba071210ac4970926125413584e70ac905ae1a4816a83f716041fd84b10652124c41d856883f30bec17f859883e70ca42b4856708da102424987e483d714743a241e986a2003c2304155802a1a6400a8695011a1fb42d985930b5a14cc2da84f7023605543148085073a079e3ba80bb03b300342304155802a1a5404687ed0b66164c2da85550b561d5c324811b03b209b413b82710d061a1411c823b0622076c1c981550872129a0edc5d50fae07341fe832502aa10e440441d98d161a540ec839306321a4c0ed88bd0b29076e25184a70e5622f434b843908c616fc42480cd03be08fa0ecc6950d1a174c08783f9079a1a5c20681550d0a125c122808082ab1e6c39585be811b013c00a860b0c3a181c0aa808d04ee055e107860c811b181c046807d091a16b429985ab0eae1cd41a6847d08f20cec257861b089e185430f884902d205bc102860c82ab013c303860b10aa00ea090c239029e149a046c39d0c0a2184207861e807707f43054015807624440908015009e00ec36c86d50c2202242ef86cd0da212342da85ad0b6613dc2c981570d6a125c13f8281050605540ac81f30556145408181190176023405a41578076048400a826d02ae0852090c01504da00ec36a864f0dba013c36c8611011217842ef86cd0da2123409385ab0b6a16b41ce8399072a14e4299862f03f6165c23d847d03ce1a842b186b503d208e411d87d702f603340e682c90faa155c3678561083e10c42e5841b0656113c235401580761b6436a804f024200541ce8611011212342d685330bd216d427b85ab0eae0aa439a86dd02a2177c36681f90c9e076c35a849704961774258866b0efa0fd4220819f017605ec005815503e6076411941db8db20e743178151093617842ef86cd009e1844115815502b2055c33582690882076c2a386a109ca02842a64015809e184436c8089091a16b429985b30b2616d427b85ab0eae0aa436e81510bbe1b341a683510fbe07e423c801509620f5c3278461022618bc0f586b5049619ac3be8441033e05ec0aa823309ca148c19f446187fa02ec0338731065200ac270856a83d708ac00a849b0bbe1b34069815502ae152a090c03b009e184436c81210da907a60f3849b0bbe1b3413485470592155a090c0890bbe1b3424681270b5616d42d687570a7213dc29981fb0b2e11ec23e81e903d61f8c2d7856307ae0fd440380b5001a04821ffc84101710f4612e863c83b71f640ed850c867f0cf419f80c883a7128c18781d286e710f40c2819e86cf066411f4317919218f20e9c3e5078906863ed8510808b222c250403b80761c3c01d81f7009e1e8412b80890e321bac2fe8703023612342d585b50e6a155427b87fb017601140fc800b034209dc1028867096a074a0d0c11b011212342da84f70176095c37585fd0e0601142d685330bd216cc2c9831704f609e40d0800b07fa019c1f7431784ae022424685ad0a6617a42da85b30b2615542d587570e0617f43758253062e06861cc81a0862f046c407810f08f20202022c089091a16b4299811b0b6a13dc05d87fb0b66164c29c8597008a07ea09bc4fb0055020609b84ae807700ec38582530cf2230c04042c588f2124c2434081809e187424685b504861b0c2d6853309ee16ac3ab8735011217cc37387df024e203c417835108f20cf400a80810d5615dc24480a3005e0504369421789da162a040c2530cf2095431e85f50be61b9c37d804f0c3a1f6402e815509ca16142e084b10d6e0f6201dc04f091a16b429982350b6a13dc10b85b30b2614e42aa85ab0e6a095401d86050c7218d408d880710ea02243a780810732068413b81e50aee165c15a84b507fe074e0a081a907e102060fb848d0b6a13dc31c8875013e022408d85b30b2616b429983f9105e0f3443286330f9e238a01dc253009e12342d68533046a16d427b821700760e4c04088bd0ce90206129848d0b6a13dc29c85550b561d5c39a808104ee15dc24486b903a6046c4038089056a12d42cb81a9001605041f841d3809e0e4c0244081872a0e6404081a1891a16cc2c9811b0b0202242da84f710ea201c2d685330a7216ac02283ff03f605540e9827b0576068442084ab046d074e24685b50a7202240fd815507fe16cc2c9811b0b0213dc43a88070aaa16ac3ab84b5034211e429f82ba834300ac27d8237092611b2022c47d03d207ac2b182c9055613ec28a802b008a0236352884081030e4c129804f0093) (ReplayFast.packedGroup 6 0x4f41cc834702a6139400081f5118a08da09ec64904da09c434282770d0608e408d81db0d31048611d853b0241003e08d8085073a03543ba800f034504862ea80cd0fb222842df411589f200aa030c413069d004e00987430101004e25482af068a0054040811d0242004c08d81eb00fa00de24685ab0b6a16b43ab85550a661ae402486f3006d012608d8193056900ee2d985930b5a14cc03081fb07f900de08d85b50aaa0ad427b85ab0eae02ec25a803b073a0e6410a84b107ae00da01dc5ad0a66201403040138102054425482af068a0054027803b055e12a40278121023a188c30381150c0a0d1400a807d041e18341e5861b00260e4c09e860f048a012209ec4a3094e136c21f843905ee1e6c06683eb047606dc11f4013891a16b4299834d08fa004a08ac2af0952013c24685ad0a66171c0408151068a005408a839d04b2018401d807d10090486138813d055e12a4040811d04ee09b40a881210236065411d81fd00fa07cc107848d0b6a16b42d984f70a66164c05d800b03460e4c1ce882d094e18ac26d843f0eca226a0f9c11b04da020425482af091a16d42d685b309ee14cc2c980bb0016068c1c9839d0946129c31284db087e1d9406686548347046c23041958d620556107866082430abc0278120823b0abc2548345002a055424d811c82ab0e6c2478155023607ac0ca825b03e5065612d825d04ee09c409e81578036083c00e41558736020425482af068a005402786130c2e0a643f6825d0b5616b42d987570a66164c0d18415085e10d42eb8350810312a415783450101047e0b0850a821f15d43f140f18366149a046c25d11e102060278015006a1364040810f011a09dc078825b041e1ac2078c27702ae046c0f580f10736123c08d827904f609dc24682970b5616d42d685b30eae13dc29985930d46047c3f087df07360552078c2710cfe07e4364839d1106190a046c08d04d6046c12d81eb0dd61c0c3f685ab0b6a16b42d987570aaa13dc181859312160ad43a781c1032a03c4140426b84b6188a046c283023607ac046848f073607ce3f680618b1a0c6c030408d823607ac375870303e61fb41ce83990b5616d42d6808d0eae155427b85af09620ad41eb803700ca02ec05c808700fe0d1c17d820f04d61ddc35842838c461824247848d052e16ac2168757095e113c41f8620821f00d408787ad04e21984326825d003505563a783fd02aa10d421780670ac2206c05c41f9823607ac141415589de15ac1cd848f07fa0ca421a81f9102d043e02780350c0e1eb408d81eb0cc2194c247839b091a01862d585b50b661d5c2aa859300c1023624786eb03e60e6410a40818c161a6c08d848f0736123414b879f0b6610b42c983fd064a08a434c81d508e101860878080806b00d4046815500c201e447041c384ee083c35540798fda16d42aa811109ee021405a80bb0b5a14cc2d587570e6a17cc37d88bd07260d34402882f08fa0cf432d820f0d5609dc051802f040a12d425783d9035e157a030c035011a1fb42d685330b561d5c39a85f30dce1bec0aa849b00f2018435582770cb6065c08b810b038609fc25784b1056315f40d78451040a11f4243427f88f611e4162820506020d6c23941c3810e01fc0598207038e11ec0f784af035e15b20cbc6ab04ee1fb42d685330b6a13dc2aa85f30dce1bec24d82b50382070c0cb807d0a5602ec05a813f01460fc42be800d005e11e41a74197909a07f20bec4e9100901e601a808d009e1fb42d685330b6a13dc2aa85ab0eae1cd42f98155093619e403c86ab04ee0c5c361849704fa0f9c37e84af096206bc113816302d6045c059857c82d717cc0fe807d017602ae25a857c80f300d40aa8061841e196a01bc6b904fd007633388890c55006e47f86248033006c00c801d0b3d00d60b5808d0236055402781eb00f20184158848d0b6a117427b839d072609c4136811b006e00d403e80bb00be02ac09ec2c1112900d6138827704da046c1b1805d0b6a117427b8191015608e425381fd006a017c3b281470172077c0c6809f00b204f4077820d0c5500de08d848d0b66164c2c085b508ba13dc1cc839d072609e413d827104da00dc05d819702f90b06107864c832f001c41e403784f609e420484ff072609c41368087006e05f61b180ab8472129c0bd881880c301e4046816b023607ac13d8277091a16d42d685b309ee117429985930fc21f7c2c0874f07f20ff41e982c1064e070c0338061017602e4055851508da163c0be8431032d0b0608d848d0b66164c1fc83d30b0216b429987df0b6a13dc13c827b04ee170426080ab0ff602e404383ee80f3005424d808d023605ac138827b04f207ac160839d072612342d985930b0220e42d683030b6a13dc1cc827704d60b942a384c105d602d405d884107a602ac03c87ae8583023408d81eb02d6126c00a828384f609dc08d848d0b6a16b42d984f70a66164c3ef858107f20ff41e98283010a02d405d80ab00ce235a141c11b091a16cc2c983f907a60ff42d685330fbe16d427b827b04e209dc1418067017202ac13584670a290a0e08d848d0b66164c2c0827904f609c441c416b811a046c24685b30b261d3c2da8555056a16ac3ab86b90b5a0c0c27b81eb02d60a0c12c81950382070c31882ff01e303c424982c1096103c61cc85a101e1)))) (q (q (q (ReplayFast.packedGroup 6 0x1c0c240848d0b5a14cc2da84f70aaa16ac3ab873500020fcc071807d0a5203940be804905f200f411d826d09621adc1c2823f036e016c14f86b101fa047e3d8857c81fb12bc0d78451038e029416040498316012447e811e81db212c0fe40e38bfe120400080e3076e00f407e80e881c717fc2408001008604c407483a703361c12038c07900e210b414c83930502112c18980eb09020004098825b0ef2000c07e407184b601e4240815b091e12342d587570002038c33787790006062c04d826d095e113c053807101d60e9c1db867281c7096c03c848102b6191c247811d091a16d427b85ab0eae0004076807d01c603943bc8003031608ec1368815095e0f34227811f065a0c34201866f014e054c0e6829f0ccd054e1ba867702a600a4408415386ea0b6c33b82cf04f1047e1c882f681db003c0fe409b8316000c3cb823d05ee061c1db806080271adc009407980f204741a280b10a22026c3ca407982b6047c21d84431106226c21682990726120424685ab0eae123c35181b3032216d427b8555000201e4280826d102a12bc1b380eb01da042403e82b501761adc0d58065038901e63cb823d0a0e066403c411f83660644240815b023a12342d587571106047c06680cb001e142c3fb81d5033e14340c285070a79047e24781b3090200043cc84af089e142c0ea80a70a1104762408001023a095412c88e70d321f74332411d89020004157811d03ea08542ca83b90322054c12186c709a21e3208ec481091a16b429985b509ee16ac00083f3068a02c4413849b023a022412982350b86057408f86ff0c8219f40be83b903e6217c0668799034507ce0f98640823f134408f87a90c4d047e268844103aa129408f839302cd047624080010d32134408e41a3870602c41a2823501121d5c23a8563101e0c0416483a10a8215fa0a9c1530d31064e26887a882d706dc03040f18f9219a2053c33108d500460c982c5095203c4053816b002213443d4816b0fd1054e268862904d61992008c01102ba190433e821d0d32090c0a9415d8346197a008c2af04a609140ae84d10022087408e40118c4a004432641a389a2191c135862482d7029c07882c504aa09640ae816b043a199434583310f2505ae3ee864682bb197c10e8698814f03c40d1815d0cc2190c053867f043a220c0fa40a78322029a0aec25b049205ac12b821d02b9068e12e8661043a2032078c2c50c42050c07841938596068c162819303f2095412982fb06620bac31287930c4d047e0a38373094a1ee408f42fb89a218cc135866e83f307e4108862905d61a2a0fcc21103f21a5a17ac4a1061e128c172c439023d064e16582110d320b94320824304a6064a172c2550d310b2e0d182e50589068e07882cb03460bd41298257116e190a17ac15d042203c20d1c0f104aa084447240f18c4603c40d142eb89a21e9a147c28f094a11042ce87970c4d0b960a18620859708440fa42c5890212a4157804f00021862078c62304b6097407842c18d4611b435d84ac857702141c542b182c6089a087c0a507a6043a0a4c14906110a5e17b828388220012087c4530a0a043c41a4281884a08fa13fc8c10d3109ee21b84330ac909e605287350ae220c4282426b88821ee201dc03b104103c6078860882df05bc106423782c607f20cdc18b000900461dc812d0c92024c0cd801103f9085644f86288337024c25380ef03fa03a40cd80cb122615ba078c0f10c0905f6247817c83f70c741ee414389a2050a0fcc255119d007e00f85a883eb0abc45d40cf830a033a0f9c3b9094d076e3ff82068387044404280b482b7056c39141a38492183a0bec493092a11e40be4197876e1fe2040c0810d89064e0a9867c82d7006c326415b84b619f412e86410492054e2ac86c6824315ec0a384a3024212820a3c3b5088a12920a1c4a109460c3c21c813d874a0bda090c43d023f0e9431b411d823a09643d48628823b19942508445087a128c1d285be82170b2c18a408d826203f2040c8fb0c7d01e60bf8061824a03aa024c7970e0900ee3cf8257011900de12d800e806b097431f401585ea04d2008c50b028e08e2007c00f02c6214a007c11f0c8d000600082af0952013c30e800f00220d1400a8695006e1c6401a81510cb6123446380d30b5a14cc2d587570e6a1b9c2f986fb03fa083c03e86ab032e042c08b827f005e0ac4257403784b6003a008c0010cb612a41578345002a070c34a400f8002196c25482af068a005434a804f0c3a1b9c2f9867902c612342d585b50b5a1cd43ab855509ee14cc0e1800f0e3200d410780790d560c5c361849707ce1bf413e84af096202840a081af02b605ac00881170af9003e000800f1201004e0d581c4801f000446583d0800312a41578345002a013c040811d0026182c2e986890d1a000424685b50aaa16ac08d8049006e021403f80870076056c1cc83470286085411b4001802612a41578345002a1924027860b091a16cc2c985ad0a6616d427984f70236047434d808102a209b4138827704f61a14341823b018a003c31481210cca000405a80bb0016054c15d80608003004c25482af068a00540408151023a1a6c324826d04e21a1413b8683009e182c2e9868d091a16d427b84f30b5a14cc2d9859304760314007862902421994188811b0e9e16ac344807f010e) (ReplayFast.packedGroup 6 0x13cc299859303d20352053c11d014e09bc1368115041e03cc32f411581e61aba072c2b103f9029e136811d01e6029c36340d9822a22a2053c0a704da07fc29b80d8814f0d8c136800f023a038c08f84c50d5e047413682b30472029c11c8797023e1314090842903720c8c17b87e701c90486242848d0b66164c11c879709860f341fc8393094e1d9417b87e7029e063402b800481c7131c3e187a901c618ec12386c0823b003c34d800f02aa003c13686b104de1b2411c85ff0ea501e621f8858808f09b409080f7097e12f41e6811d0f1e116c023809f00f1047619d87170576190207bc33b098a1ccc07b8640817b12f425180bd02390486263826d052a12f408ec30f023a128208fc4bd09460c3c25083ad023b108c17b411584721e5c21481b9029e06343f382f681fb0cec1a281d30d8618b407bc7910ee616e2079c4c50e56227425e80bd113101863e1873300c21c5a073c6af0f1e1ab2072c40f06f9038e38984c7061e12842518239084a04f2057c6fb090a046c16f8580815717cc242811b03d5018625f84bd061e0fa444c404d86b20f1c28d85c2809705bc114403b81e603da007c00f093600ea007c249001e0d8a023c0ab0419003e007826d05d20b9c171804d0096011c12d86710fb6140a02ec4bf071e1d9a007c25b04da004c0c0826d00ba038c136805d001e0fcc15982af090a12342d9859310660f34030407180fa20bc28940618fb6126c26184bf09ba1164184405d84da08e412d814f0ef1003e12d826d00260604136800f04b6004c05880e3047601c41ac80af01c9003e12e800f04da096c0d08626801f09b402e80e70fb614ac136805d0162096c073823902fe06143ed879704ba0abc09881250a0e018400787f70efd039e24d823b019608e43e381310392000c0c3805a80bb09b413a82730566039c07e87db0a5609b411c82b304e609d407380fd02fe061424580a506760d6411d80cb0f2e004c03c848d0b5616d42d6857109ee0f1c1af80b5058601f4043811500ba016c0cb8506822b0b5408185870ffe0ce4248842081fb122c052823b018a08e412d85cf0cda12342d585b5088e13dc05a807d010e072409f81870416139402e840081cf08ec0658797016207fc179823904b6126c07387db0a56144c076c3e309fa0db2073c7c70cee0f8c26181b908520df43398003076e016c197840306ea19ba072c66702961de2071c7db01b321ec28f40ab841e0532053c14f0a55026e25e8239029e0df2046c42903bd01e624187be80e31a0433c867d048219da030c6250c8e17343ec8226805f134425084a3061e1ea41724013890212342da84f70aaa16ac3ab873500020474017811104b202140e1806100e2004c33e84d1094612841d2890c802702ec3a284810fba083c37f86af04ee028c15a84b5038a004c0d4820280e3018424080010286197a030c02f04ba09643818481091a16d427b85ad0a660214379811101761d1408e85550b561d5c03082b5096a004c23c8493092a0d3c18084df05920452009c481095e004c258406184ee0652017c481000200bc03086410c5a092432184d102410186017811d0902000403081930d8e091433e807100fa1e22038c48100020474017806103261b1c24b848d0b561d5c13884b1095e17e424d85ad0a6616d427b85550e6a0fcc03886b7041e01e435740718902000403083b9093600bc2ed4061805e047407880610bda023401780f102b601c403081d5023a14a41188236811b120424685ab0eae00bc03086c9092e09c4257844f096217fc078815b023a0aa439a800107e60abc03881d5011a04943648497090212a40ca820f03da1bf41f3827d03ae14140b480a1037a05ec1c38232811b00bc078848102b6047403881630fee075403086c9092e12342d5875704e212c425785fd0b5a14cc2da84f70aaa1cd400083f30a52060c38283a701d201f435b820f0d6201e637e81af023d01c63308061805e00c61248362805f12040008031005e012632084d105e900be08e80310936120424685ad0a6616d427b855500020fcc15783b90f52129c26886ef0dd217e42ac867d0cbe0124065884f03fa083c03e877f0d5e05f40018277005e1adc04d8481091a16b429983850d5e17e437485ab0eae1cd425482ad00b61d9402e84490afa0be407e40498f5213441dc84a7047608fc14081b708920634189800300c100c603c812900f212040ad811d091a16b429985b509ee155400083f30092032c03887030dd617f42ff867f0cc20734046807d01ae03740be820f0d6209dc01786b70062016c04dc1a70afa045c4844031866e01d401886f4811b03b4330407181960474240848d0b6a13dc2d5875700020d14247825b00e201f41b580d70cde1de419880030c8e0734107866704ee00bc25783cd089e100c05382cd02a501c612d8481019a000404680710ce60edc0778779023a1204000800301360492038c25b00e1023612d80cd023a0364046803d0ef2082c04dc18704720a7404d815f03f9026e15780b1044d023612d867300e310443bc4049890212342d685330b6a13dc2aa85ab0eae00041f980710e061bac2fe85ff0092023403e852902fa062c04d826d09621adc07183b701d6042409280bb034e02aa071c5ff0e0a08fc1d3816a811b0234073404980f201c42ff85fd0dd6)) (q (ReplayFast.packedGroup 6 0x7f4022884e803b1abc44e84c50b79003e00980050f76001c05580af0f4a16d42d685b30aaa13dc2998593017602d425a80a3014a003c33e8717038217a416a84090b0e159c1ed83fb05fa0ca2007c89d098a0e4c1d684a106a2036400681c100950016157800508be003c00e8661041e1a6a00ec005001e1ac432180850222007438c80378f4a0e74018c5b50b5a16cc27b85330b26079a00ec005001e1ac42428643003a14740e1401d800a003c39180a5013e1c4a007c25d0fd10016002801d03ea0554007401d800a00c2007c00501e2034c00380310e061bac2fe86c90d6212140f6800f0e321e9408d85ab0b6a16cc39a82a90aaa13dc2c9827d0a0a081410382b50142006c24286c903da1e942d58735040a06a42fe870304fa06440e2401b8236001c15a801300da12d40348399072a02ec1ed80870b0a160c272852108da051406484990465003e00282af00621b2435881ed000e1e942d587350a0a1c4c3918897001d00160028257055e21f444681f7055e02c411140058ef6006c00e888703660644069816302ae07f43d280050a5613f429485ad0b66008c08d839b0a66164c0388029900220ca00ec03d003a00dc0fe401d8f8e046c0718007002601f4169813f041e013424287a5015602bc2d585b50b5a16cc39a855509ee14cc2c982b50ff602ec2f481bf00ca028c014801d08fa08140a781a9047208fc27787c501ba035c2c58075064a0fec05283da809b01dc358401d8f8e046c00387a5015e16d42d6855509ee14cc15a87fb01761fac379834f001a19fc0e083f08037034c00e803d0322006a01ec0e3055e02c400285370542089a01bc0371095007600e80e3007a0edc1d382f70e5e037c0cd401d87e6034c0038013032206cc107816303fa007428084f10a52001403e84850f4a16ac2da85ad0e6a13dc299805b116a01c4052804d0a0a1e0c1cb80b70d6e03da02dc023036603b201ec0e3000a1044071809b068a016c4838483091a16b429984cb011e1f141518125016212e40378333007a1d3417b403d807a03bc03e8783058e0bc418a406f86fe02b4201806f01d60a0c44d408f81c61d5202dc3e301fa0404092808f00b5040615182390372130a07ec3e310de132c07e87c5052e02b6197803d015903f61f18239098606e4214837d081e0c8a056c2f10215026e04d83b7074e0bdc056816303fa037c42e40ad813602b41c980e3120e120c24685ad0a6620bc03e872e815b0e9c1db82f707c6109c25d409b87e6034c0038013016202b404d81910366083c0b188b503fa0074278829b0f2201f428080a5009a16ac2da85ad0e6a13dc2998505016e1adc3c1838501ef07c40f7800d042e0ce204dc0d3068a02c404d80e305460a8409287c5053612342d5857101ee0dfc1998407079a241c176801d04b61ac207bc7c505460494202840b07c20cbc14b40ad87c61f0415282a101ee06cc27e80ac81ef1f0415183e3097621bc07181250f8a101c197842705ed038e00181c90bfd036642f859d087219f206ac4c50f01016e02d87c50e7d032e23782f6809b0134052833b000e0d7441287470af215cc08b81f103de13dc29980b70f061bcc00682ab026d02f61d284a2813f04bc38f408f86ea073a039c003108d01162628079008a227202fc20f0cbd011e10785cc801f1f041f185ff097606ec22a82a7024a040400788570e09003e1db87cc800f011c009826d00be004c00780470e4e001c039864504b21a04220872480e7004c02380070072011c009800f0e4e09b4359826f0d961e5c3b28709087e1c92003c047002609b4003805f8d3a094c1218681011e1b2a003c01304da011c0078727013e129c009804707e6001c01cc20f0cc5001e023801307260acc383860104da0d1415780b10d661064137827304ea123436585b504760f9427b84f3018a01cc32283c5010a096406a82f90176017c003803880e7037c03981fc813f129c38d809f074a0ed412382590e121b2c29d8680813f2244253407390a2089a030c245048e2202025c06507dd011e1598047011201cc1ef806103ee09b4157825504a6090c24685b50b5a13dc29980b5105e027c0528393017a0d8c1ac80b10196012c32040cb898a0a3a05ec04701120f7c24685ad0a6620bc1c9825300c2199c357808d898a1e32025c551045221fc0b687d70f2e012c04684c3097a131c1e140738566011c0fb88af00c2011c1ef80bd04aa094c121848d0b66164c1b1826d01b2190413680d9121d012e11c81850476032c025887f02e201cc0b9817500b61c0428640d9898a12fc25e83cd07d211541fc859d093d02f613680610f8623340234061801e011c13682af1039011e08a811d00c2036413680bd07e603dc02380e301f902f613687330179036608e8061090612342d5833b045a09b41ac87bb06c608ec3cb80cb01b10186030811584da047434c878f0d2d039e12387e880c30184136811d014f083c05e84c50cbd0186053806101c7091c137862a80c30d8c136811d0026003c07180a7056608ec06280610bde1be438886a9053618ec1398275091a02141ce85b50b5a16cc27b84f30a66164c05d80d50bd2039c3ac406184da047400780e3014e0182073c3db00be157a030c34504da074c262823b018a0acc07380610c821214042839d091a16d42d685b309ee) (ReplayFast.packedGroup 6 0xfd41ae872908fa0d0c10481ad06ae218c2ea8597001605042ad405f85da02943fe405d85b2179202dc2530ba1011e023802700420b742f2404780ae015402880210006008c02380970186086c3b6813b06ae0efc1de83ab01b617fc0718507049221740c74047807a1214023804f00b3087c2e640478baa000c02c851104aa098c12f80470bc217fc3bc83bb0752132402d40598042008c02c405b90b6141a02cc0950f3a030c0958036808f095413185e10b4a17fa01ec03d008e1762026c7e70946216c1d68506808f084c2e6403d80061db401e822b0bb2011c453404b88aa141a024c25d0a2100f62ec805700aa01440c78023004a000c106828d0eda015c02a8051009617fc0268527000a1dbc01e851100b21fbc1d483bb05ee21740244059894e128c1e480539056000201ec04b0bfe014402b80550006008c012820d051a1db40268527000a1dbc3af83bf094e0f24415803c809b008c012887f0c06000c106828d0eda1204010804f042200442ea837904aa144409687aa8097008c012887f0c060834247848104da009c3f685ab0eae12bc227841d0bed012612c85d08023000c0088516808b015c001874904721e5c3b288730a0d00be242802700461cd43ab85050be20dbc177836501f2180a000c02f0d2e01140008715007a1b6c26a84a300021c5401e86db005e1a5c1dc863f04be012a01ec049007a19ec017804d0d2d012602486c4809719ec000871509aa012a026c8f91089012e000805f0e29012601782430d2d00f601784768003000438e403584d2001c2a34031800e1582000c65d005e1a5c01a803d0bee000436d803503ba012c36286f100920afc29880310521012e00086db006a07740178697049a093c125863f0e3e19ec10f878d0882187c1c983bf075a0f04234870d05ee10a40b3819e8093000436d821f006a07741f9802f0d2e0ae4024805300961b14127824b0e3e19ec3c68441075a0f04234845705ed012e00086db006a07743cb8239031206e406540498bee000436d8035005e1a5c091803d8c7e098c12f871f0f0219ea01ac0010db6134c38f802f007a1a5a000c3f3055e00bc34b83df10da0954129863f0cf611043a4870d00020172017c049006a1c7c03086db00b200bc1d483bb077e0bdc31f8259019e19ea017c02f0c7e01840a4804a805f00d438f802f00c21b6c12c867b009a22f202cc0610db61c3402c867b04b218fc03086db000a187c10e81650095016601a871f00c21b6c017805b0d5a121438680010e42013606a871c805f00d438f80610db600bc31f82590cf61f7438e402f806a1c7c069802f0e3900d603086db00b2013401a405980c21b6c12d89048093018436d86c5048e018436d86c50c7e012c02482450cf5014e0298059027101961dc876880c3086432e403b814616d427b85ab0ae21cd405a803b01ea1ca202fc147094612841d288aa80bb03543904011800a004202dc20f0cb9013604c80930e1a001430f404b80961ef430f404b8db6001439e870c8093058418440458e3e00f61308263049e020201cc38f01a100de2f085d504ae17fa019c063006500c6029833501fd00761e9836080370214411401986de0d4a009c5b30b26046c1fc80fb0b0216d427b874505aa153c2c38401096e11fc2d5857104ba00141ed825704920a2c05280b501720024048834305a21cb2007c1ed1015001e0ac8842800b001400980070b761a72003c013000a00e40098005001e1b2c1248727055e00641228681117a0e4c38d811b0e0e180400386b3083207b43d285ab0b6a16cc39a85550b2609f405482048033004c002800f0d960924393806107e61d02007c0050026003c32280190072004c002871b02220e7404286b300621e9200cc013000a003c322825d0e4e096434087dd0e49003e00980050072004c00284eb000a004c20c86b3000e1a04007871b023612342da85ad0b66155427b85330b26242c15a81c10cc6006437687070c0201f428780b5017617a409f80a501460fc416a8409001a161c2b3835107b60e64347400f800a004c007872707e61d043d4401990a207f2007c013000a096c0354005801e00642bd800501aa039c3634019800a003c00c85950036090c2ea8699098a11043c683c1075a16fc22a87f1097a041c0e584688037003c1b14019800a0064007803700bd006600287bb0032046c01e4019800a1eec069800f000e007401e84850032123405785ab0b6a16cc39a82a90aaa13dc2c982b5006e1b1c374824503da09f42828207040a02840d4801b038900de262889d09420eb421c80d9048a1af2007c037000a003c022827f054208ec262805c808b003c1508797006e001402280d905421e5c07984a711d60f0429d82f6808b06440224037800a003c15080a6801f003c01b81110fd100de00780371172001406a827e806f0124002800f055e02c402580e501aa01f432086af006e1c5a025c04b0cf2189c333839d010a1e942da85ad0b6613dc2998593017607641a8404b84b21fa2024c005001e131c25184a1074a036412c8048801f0014007811b0f7600f6399803d0945003e15780b1001e088a015c00b00550116475889d098a01e41d684a101b210e446d403d91be1282007c005001e03542ac400f855e02c41138005000e00743d285b50aaa0ad4002800f00fa))) (q (q (ReplayFast.packedGroup 6 0x4b428888d300a2015c02a80050ede001c00485c906f2025c0108023018604b40068003004a144412c877910ba003c1d183af0a0d003e028805700aa00143b780090b92025c3ad8006801b01544794009800e014402b8055000a1dbc012803d090a12342da84f7001217c405285ab0e6a003c0c7800d0bfe000c02480b1055e00f40ff800310c60394071400d81620abc01e81ff00ae015400183b10946131c1568045002a08e4288818d0222223c072400980a2015c02a80050ede001c1b78368800b000c009876d000a00342e440078006007c28b852b0052001c004803d090a12342d685330036175446885f106ee1792014c0290056001c00680368057001c00480bf0052000c28880070012030401e81ff005600d40fe8220806b001c001876d043a175402d8007043a1754015805700aa014401c80ef007e00d40c781b50a0e10f4253403980ae015402883ad0782141c01a818f07da038442e40358006090c3b6402b800e00f424280030eda013c2e6821d02ee17544538253036a1de42fd808d088213142388469060a012a014c059000d002e00580ef01d200fc0668506803f001c004837b0bc9007612a85108037001c006c21d0b99002e1d583bd0a0d001e001852b007a121402b805500a2149c24685ad0a66001c23e800d0016006c00f876e803700141a687eb0bc20e4c01c85fe801701540288057007a001c0f6818f00060034287800b0be2149c004852b0bca0dc428b80050bc20adc2f18017007a07c40f7808709ca151c242848d0b5a14cc23e85b9000a07940f6800300ae10ac0c6819104c9003602a805100ae00f400381f103de11f423d800b0be212140018527091a16cc2c985ad0a6616d427b85ab0eae00242958029036212c414382010036156c0068087003a1dba006c05700aa014405b800d0bca0d3c1b8876e8053002c01d40278bc6005c0c88034800f000c295803d090a123400f8517000e002c2f885b30b26009c011802b005217fa01dc3cd00e500e6001806a8057000c293801f0a2e00142f08039072600ac2514039800614ac01e8485091a007c0048381000e002c2f885b30b260fe41e680230f9e0002015c4d30bf5001e00385d50006149c295811b004b004c2f040078006149c00380b30a56046c2f0803d090a12342da85390b2e05442e68025004205e40ee85fa803f002400585f1003b0dc42f24007807a121424685ab0e6a081c10485e50bce000c29585270232005c08681ad05aa152413681130a22046c2f08109001617c401e8485091a16d427b85390b561cd400483710a2e001c2ff801d04ce179c00b840909f20b54296803d102602dc0158596803b000c01e81ff00a208ac1f3850f099212f425f82bf0072007404e822503a21ce200ec4c900ae014410c87d1009a11940f1400782361784003824f0baa004e10c85cc800f00f4242848d0b5a14cc1cd87df021a179c08c8017035a0b542a48525080213bc089811b0b56178c14480c705320e2413d8265000e049a005c0030a4e00f424280030a5612342d585710eae002c28780130611006e08c83fe8027007c415400b807a02941e9835d08f21fd422780528013002402f803d090a000c0238527091a16b429985b509ee14ac00580130be200f40ff80270209004e03e803d0006208c41788630a21002e03e803d090a000c0238527091a16d427b85390b561cd429585e7002e17540f28597002612a41b485f1014a00ec4348209016e02d40d6814100c6002c08d82890ab608bc1a1807a8027017c00180470a4e14ac301801d00250026004801386d217c2004c05f007a121400180470a4e12342d985930b6a13dc2aa85ab0ae21cd4295805700aa01442f185e7002e029400d876f00ba046c1ea874b016a02e41fc83fd00120f3c0338013038e076c15a81a90205004e01e805700aa0144136826f04e6063c00985ff106e0114034405d80ba178200fc4590bf5007601e8485091a16ac39a8869014a079410481ad0b66164c2b8801d050e1d2c08c801e80bb014402b805500361dbc00180470a4e00f4052805f090a12342d985930b561d5c2b8852b0bc6005c02e860307a616dc0878287050a1d2c1fb835d031e09b40898479068208ec28883570fea0e341de8507083e07ea02ec05100ae015400d876f000601742ff80610a220d5c1de83ab0a0e1034000406180ae015402880d304a2063c14988f480bb20dc3e885a50776141c21c85fa8037000c0238527007a029402f8485091a16b429985b509ee16ac2b887350a56014401380210036001441782ed089a14442f083cd07a60f3c163850f00da01842ff87d107820eb42838439063e0172030c0030a1e022400285e100fe021c39b803d00de081c13680610bf501b6001803d090a12342d5857105da0f4c28785b509ee006c2d68533105e022400285e1079e01fc04387370e6a16942ff806d0b1201be01e85e30bce005c23d81ef03da127427284ed04f6151c132406d800a178401e8485091a000c2d5857105da0f4c28784cd0bf5017e001852b008e149c01e8485091a0da42f8805f00fa0e4c2d5857106ae145c002839b05da17842ff83d300d7128c264850e80d3015409a4061899a12fa02fc3930b6a13dc29c85ab0ae21cd401e848500ae01540288003014a208c01d805f016e02d4288876f00c6) (ReplayFast.packedGroup 4 0xa1414380d30b6a13dc1f982bd00260dbc2f880a5002e01f400540178bce005c05a8033016d004e003800d0bc2014402b8055002a1dbc03285ff007a07fc002813300061754130877900120794242848d0b56149c017826d0036133c1d985b50a721cd4009859702a21d8400f8185004203ac0d280cd0a0e0c1c185840300320c82010c03f0f2e141a00fc19d01ba08f200dc2e1057d00261bc8095001100560028015068a027402c85e0802b001c2f0801509ae17ea00ac03d090a00142ea848d0b6a14e400a80890b2e054405880070bc204cc006822b0b5a16ac0ff8003003600b413080e901de1de406280cd007e111c2838185003e0b840cf401f883e178c2f38017085a1ecc1cf83970061006e2f0813301a600f402885ff0772129407480ef062603140218447004d00562f080590b91002e29d800a8027000c03e800f0a22004c2938133076603a406680ef007a01441aa8369061a17c4283804310d2061416b401386f20022007c07d00ae015402880210046022c041876f0b920de43c2400d800a1754001876b001e1784006824d0a21003e0018005114d0036001876b000a1754003824f001a13542ff400d80061dac12787a90bfd002601080230f6d0016003805700aa01440108003004600143b78025001217241bc80970186)) (q (ReplayFast.packedGroup 2 0xe00480050baa000c00e4009801a00f424280050baa12342da8539000e014400185e100121444007826304be165c2ff877902a213540a3804107da02f42834009807a00142ea81e5000e00342f0805100ae015400a876f00ca17fc242848d0b56000c0048527005e07fc09982610ef209b400d84cf0c06) (ReplayFast.packedGroup 1 0x607840004003800e0014006800900060abc01b87bb055e00f40ff805700aa180c15680450021)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1191667 : (runProg 6 (evenMask 217) (s1191667,get4 s1191667 0) p1191667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h50 h52 h58 h60 h64 h66 h73 h92 h113
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u52 (R u50 Z2649 50) 52) 60)
  have u56 := (R u60 (R u52 (R u50 Z2658 50) 52) 60)
  have u36 := (R u60 (R u52 (R u50 Z2661 50) 52) 60)
  have u20 := (R u60 (R u52 (R u50 Z2662 50) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s1191667 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1353,Z2474,Z3937⟩,⟨Z450,Z1568,(R u60 (R u57 Z3000 57) 60),Z4016⟩,⟨(R u71 Z745 71),(R u37 Z1910 37),Z3373,(R Z4125 u56 56)⟩,⟨Z1054,(R Z2275 u124 124),Z3746,Z1054⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R u92 Z1442 92) u124 124),(R Z2722 u49 49),(R Z3956 u56 56)⟩,⟨Z496,Z1592,(R (R (R Z3206 u94 94) u122 122) u125 125),Z4035⟩,⟨Z782,(R u101 (R u71 Z1999 71) 101),Z3443,(R Z4161 u51 51)⟩,⟨(R Z1126 u94 94),Z2353,Z3824,(R Z1126 u94 94)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z1499 u89 89) u125 125),Z2794,(R Z3976 u56 56)⟩,⟨(R u92 Z591 92),(R u37 (R u1 Z1666 1) 37),(R Z3262 u123 123),Z4057⟩,⟨(R u1 Z814 1),(R u57 Z2076 57),Z3578,(R u1 Z814 1)⟩,⟨Z1184,Z2375,Z3880,Z1184⟩⟩,⟨⟨(R u7 Z338 7),(R u30 Z1518 30),Z2858,(R Z3997 u20 20)⟩,⟨Z687,(R Z1870 u116 116),Z3319,Z4078⟩,⟨Z895,(R Z2195 u44 44),Z3665,Z895⟩,⟨Z1228,Z2411,Z3910,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1365 u28 28),Z2486,Z3941⟩,⟨Z456,Z1577,(R u57 Z3012 57),Z4020⟩,⟨Z758,(R u101 Z1936 101),Z3386,Z4131⟩,⟨Z1064,Z2299,Z3756,Z1064⟩⟩,⟨⟨Z141,(R (R u92 Z1446 92) u124 124),(R u101 Z2742 101),Z3962⟩,⟨Z515,Z1601,Z3211,Z4042⟩,⟨Z795,(R (R Z2034 u36 36) u56 56),Z3458,Z795⟩,⟨(R u7 Z1135 7),Z2361,Z3854,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z314 7),(R u30 Z1504 30),(R Z2802 u114 114),(R Z3981 u20 20)⟩,⟨(R Z621 u5 5),(R u50 Z1732 50),Z3294,Z4063⟩,⟨(R u113 (R u65 Z847 65) 113),Z2135,Z3602,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1210,Z2380,Z3896,Z1210⟩⟩,⟨⟨(R u7 Z342 7),(R u30 Z1524 30),(R Z2907 u116 116),Z4001⟩,⟨(R Z701 u94 94),(R u37 Z1880 37),Z3324,(R Z4095 u56 56)⟩,⟨Z917,(R (R Z2220 u105 105) u123 123),Z3690,Z917⟩,⟨(R u57 Z1244 57),Z2420,Z3920,(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u92 Z1423 92),(R u121 (R u113 Z2532 113) 121),Z3945⟩,⟨Z465,Z1582,(R u57 Z3111 57),Z4025⟩,⟨Z770,(R u101 Z1940 101),Z3413,Z4140⟩,⟨Z1076,(R (R Z2325 u105 105) u125 125),Z3760,Z1076⟩⟩,⟨⟨Z186,(R u30 Z1451 30),(R u50 Z2760 50),Z3966⟩,⟨Z546,(R u30 Z1608 30),(R Z3234 u64 64),Z4048⟩,⟨Z799,Z2054,Z3534,Z799⟩,⟨(R u7 Z1149 7),Z2367,Z3861,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z319 71),(R u30 Z1510 30),Z2821,(R (R Z3987 u20 20) u36 36)⟩,⟨(R (R Z651 u69 69) u73 73),(R (R Z1788 u36 36) u51 51),Z3304,Z4068⟩,⟨Z864,(R (R Z2143 u44 44) u58 58),Z3613,Z864⟩,⟨Z1219,Z2385,Z3902,Z1219⟩⟩,⟨⟨(R u71 Z368 71),Z1557,(R Z2911 u116 116),Z4006⟩,⟨(R u7 Z710 7),(R u101 Z1892 101),Z3331,(R (R Z4109 u36 36) u51 51)⟩,⟨Z966,Z2251,Z3716,Z966⟩,⟨(R u57 Z1251 57),Z2434,Z3924,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u92 Z1431 92),(R u113 Z2632 113),Z3951⟩,⟨Z485,Z1588,(R u57 Z3123 57),(R Z4030 u56 56)⟩,⟨Z776,(R u37 (R u7 Z1971 7) 37),Z3427,Z4151⟩,⟨Z1112,Z2340,Z3778,Z1112⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2781,Z3971⟩,⟨(R (R Z571 u28 28) u44 44),(R u92 Z1638 92),Z3247,(R Z4053 u36 36)⟩,⟨Z806,Z2061,Z3569,Z806⟩,⟨(R u71 Z1171 71),Z2371,Z3868,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u30 Z1514 30),Z2837,(R Z3991 u20 20)⟩,⟨Z680,Z1866,(R Z3313 u124 124),Z4072⟩,⟨(R u50 Z884 50),Z2170,Z3644,(R u50 Z884 50)⟩,⟨Z1223,Z2404,Z3906,Z1223⟩⟩,⟨⟨(R u1 Z401 1),Z1562,(R u57 Z2924 57),Z4010⟩,⟨(R u7 Z723 7),Z1905,Z3351,Z4116⟩,⟨(R Z1019 u116 116),Z2262,Z3724,(R Z1019 u116 116)⟩,⟨(R u30 Z1293 30),(R (R Z2458 u44 44) u64 64),(R Z3931 u56 56),(R u30 Z1293 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1362 u28 28),Z2483,Z3938⟩,⟨Z452,Z1569,(R u60 (R u57 Z3002 57) 60),Z4017⟩,⟨(R u71 Z746 71),(R u101 Z1932 101),Z3382,Z4128⟩,⟨Z1056,Z2276,Z3752,Z1056⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u92 Z1443 92) u124 124),(R u101 Z2729 101),Z3958⟩,⟨Z499,Z1594,(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z4038 u36 36)⟩,⟨Z787,(R u101 (R u71 Z2000 71) 101),Z3445,(R Z4163 u56 56)⟩,⟨(R Z1127 u94 94),Z2356,Z3825,(R Z1127 u94 94)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u30 Z1501 30),Z2795,Z3978⟩,⟨Z594,(R u37 (R u1 Z1672 1) 37),(R (R Z3263 u123 123) u125 125),Z4058⟩,⟨(R u1 Z819 1),(R u57 Z2080 57),Z3589,(R u1 Z819 1)⟩,⟨Z1196,Z2376,Z3881,Z1196⟩⟩,⟨⟨(R u7 Z339 7),(R u30 Z1519 30),Z2887,(R Z3998 u20 20)⟩,⟨Z689,(R u37 Z1873 37),Z3321,Z4085⟩,⟨Z901,(R (R Z2217 u105 105) u123 123),Z3666,Z901⟩,⟨Z1231,Z2414,Z3913,Z1231⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1366 u28 28),Z2487,Z3942⟩,⟨Z459,Z1579,(R u57 Z3015 57),(R Z4022 u36 36)⟩,⟨Z764,(R u101 Z1937 101),Z3388,Z4133⟩,⟨Z1067,(R u101 Z2304 101),Z3757,Z1067⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1447,(R u113 (R u101 Z2745 101) 113),Z3963⟩,⟨Z519,Z1602,Z3227,Z4043⟩,⟨Z796,Z2049,Z3469,Z796⟩,⟨(R u7 Z1139 7),Z2362,Z3858,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z315 7),(R u30 Z1505 30),(R Z2804 u114 114),(R Z3982 u20 20)⟩,⟨Z628,(R (R (R Z1762 u66 66) u97 97) u114 114),Z3298,Z4064⟩,⟨(R u65 Z849 65),(R (R Z2138 u44 44) u58 58),Z3603,(R u65 Z849 65)⟩,⟨Z1212,Z2381,Z3898,Z1212⟩⟩,⟨⟨(R u7 Z343 7),(R u30 Z1525 30),(R Z2908 u116 116),Z4002⟩,⟨(R Z702 u94 94),(R u37 (R Z1888 u5 5) 37),Z3325,Z4099⟩,⟨Z928,(R Z2221 u123 123),Z3696,Z928⟩,⟨(R u57 Z1245 57),Z2421,Z3921,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u92 Z1425 92),(R u52 (R u50 Z2557 50) 52),Z3946⟩,⟨Z478,Z1583,(R u57 Z3116 57),Z4026⟩,⟨Z771,(R u101 Z1941 101),Z3415,Z4145⟩,⟨(R u30 Z1087 30),Z2329,Z3762,(R u30 Z1087 30)⟩⟩,⟨⟨Z187,Z1473,Z2762,(R Z3968 u36 36)⟩,⟨Z547,(R u30 Z1609 30),(R Z3235 u64 64),Z4049⟩,⟨Z800,Z2055,Z3545,Z800⟩,⟨(R u71 Z1163 71),Z2368,Z3863,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u30 Z1511 30),(R (R Z2829 u51 51) u56 56),(R Z3988 u20 20)⟩,⟨Z652,Z1799,Z3305,Z4069⟩,⟨(R u50 Z871 50),(R (R Z2164 u105 105) u122 122),Z3616,(R u50 Z871 50)⟩,⟨Z1220,Z2388,Z3903,Z1220⟩⟩,⟨⟨(R u71 Z369 71),Z1558,(R u57 Z2919 57),Z4007⟩,⟨(R u7 Z713 7),(R u101 Z1895 101),Z3333,(R (R Z4110 u36 36) u56 56)⟩,⟨(R u92 Z998 92),Z2253,Z3718,(R u92 Z998 92)⟩,⟨(R u57 Z1254 57),Z2435,Z3925,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u92 Z1432 92),(R u113 Z2633 113),Z3952⟩,⟨(R (R Z488 u66 66) u73 73),Z1589,Z3158,Z4032⟩,⟨Z777,(R u37 (R u7 Z1973 7) 37),Z3432,Z4152⟩,⟨Z1121,Z2341,Z3801,Z1121⟩⟩,⟨⟨Z287,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2783,Z3972⟩,⟨(R (R Z572 u28 28) u44 44),(R u92 Z1639 92),(R (R Z3258 u123 123) u125 125),Z4054⟩,⟨Z808,(R u57 Z2067 57),Z3570,Z808⟩,⟨(R u71 Z1175 71),Z2372,Z3874,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u30 Z1515 30),Z2841,(R Z3992 u20 20)⟩,⟨Z682,(R Z1867 u116 116),(R Z3315 u124 124),(R Z4074 u51 51)⟩,⟨(R Z885 u20 20),(R Z2191 u44 44),Z3645,(R Z885 u20 20)⟩,⟨Z1224,Z2406,Z3907,Z1224⟩⟩,⟨⟨Z410,Z1563,(R u57 Z2925 57),(R Z4012 u51 51)⟩,⟨(R u7 Z725 7),(R u37 Z1906 37),Z3352,Z4118⟩,⟨Z1023,Z2264,Z3733,Z1023⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2460 u44 44) u64 64),(R Z3932 u56 56),(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R Z1363 u28 28),Z2484,Z3939⟩,⟨Z453,Z1571,(R u60 (R u57 Z3003 57) 60),Z4018⟩,⟨(R u71 Z749 71),(R u101 Z1933 101),Z3384,Z4129⟩,⟨Z1058,(R u37 Z2278 37),Z3753,Z1058⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R u92 Z1444 92) u124 124),(R u101 Z2736 101),(R Z3960 u20 20)⟩,⟨Z503,Z1595,(R (R Z3208 u94 94) u125 125),Z4040⟩,⟨Z788,Z2011,Z3446,(R Z4164 u56 56)⟩,⟨(R Z1128 u94 94),Z2358,Z3833,(R Z1128 u94 94)⟩⟩,⟨⟨(R u7 Z304 7),(R u30 Z1502 30),Z2799,Z3979⟩,⟨Z599,(R u37 (R u1 Z1677 1) 37),Z3292,(R Z4060 u51 51)⟩,⟨(R u1 Z823 1),Z2117,Z3599,(R u1 Z823 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z2377,Z3883,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R u30 Z1521 30),Z2889,Z3999⟩,⟨Z696,(R u37 Z1876 37),Z3322,Z4087⟩,⟨(R (R Z913 u66 66) u114 114),(R Z2218 u105 105),Z3670,(R (R Z913 u66 66) u114 114)⟩,⟨(R u57 Z1239 57),Z2415,(R Z3916 u36 36),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1393 u89 89) u123 123),(R u121 (R u113 Z2525 113) 121),Z3943⟩,⟨Z460,Z1580,(R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64),Z4023⟩,⟨Z765,(R u101 Z1938 101),Z3390,(R Z4135 u51 51)⟩,⟨(R Z1072 u69 69),(R u101 Z2311 101),Z3758,(R Z1072 u69 69)⟩⟩,⟨⟨Z184,(R u30 Z1448 30),Z2753,Z3964⟩,⟨(R Z540 u73 73),Z1604,(R Z3232 u64 64),(R Z4045 u51 51)⟩,⟨Z797,Z2051,Z3472,Z797⟩,⟨(R u7 Z1146 7),Z2365,Z3859,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z316 7),(R u30 Z1506 30),(R Z2805 u114 114),(R Z3983 u20 20)⟩,⟨Z635,(R (R (R Z1763 u66 66) u97 97) u114 114),Z3299,Z4065⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z2140 u44 44) u58 58),Z3604,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1215,Z2382,(R Z3900 u20 20),Z1215⟩⟩,⟨⟨(R u7 Z344 7),Z1553,Z2909,Z4003⟩,⟨(R Z703 u94 94),(R u101 Z1889 101),Z3327,Z4101⟩,⟨Z948,(R (R Z2222 u105 105) u123 123),Z3708,Z948⟩,⟨(R u57 Z1248 57),Z2430,Z3922,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u92 Z1426 92),(R u50 Z2560 50),(R Z3948 u36 36)⟩,⟨Z479,Z1584,(R u57 Z3117 57),Z4027⟩,⟨Z774,Z1957,Z3424,(R Z4148 u51 51)⟩,⟨(R u30 Z1091 30),Z2330,Z3763,(R u30 Z1091 30)⟩⟩,⟨⟨Z247,Z1487,(R u50 Z2770 50),Z3969⟩,⟨(R (R Z569 u28 28) u44 44),(R (R Z1631 u28 28) u64 64),(R Z3236 u64 64),Z4050⟩,⟨Z803,Z2056,Z3560,Z803⟩,⟨(R u71 Z1167 71),Z2369,Z3864,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z327 71),(R u30 Z1512 30),Z2834,(R Z3989 u20 20)⟩,⟨Z674,(R Z1817 u97 97),Z3306,Z4070⟩,⟨(R u50 Z873 50),(R Z2165 u105 105),Z3619,(R u50 Z873 50)⟩,⟨Z1221,Z2389,Z3904,Z1221⟩⟩,⟨⟨Z386,Z1559,(R u57 Z2921 57),Z4008⟩,⟨(R u7 Z714 7),(R u101 Z1901 101),Z3337,(R Z4112 u36 36)⟩,⟨(R u92 Z1001 92),Z2254,Z3719,(R u92 Z1001 92)⟩,⟨Z1256,Z2439,Z3926,Z1256⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u92 Z1434 92),(R (R Z2645 u116 116) u123 123),Z3953⟩,⟨(R (R Z490 u66 66) u73 73),Z1590,(R (R Z3179 u58 58) u64 64),Z4033⟩,⟨Z778,(R u37 (R u7 Z1974 7) 37),Z3437,(R (R Z4158 u51 51) u56 56)⟩,⟨(R Z1123 u94 94),Z2342,Z3820,(R Z1123 u94 94)⟩⟩,⟨⟨Z288,(R (R Z1497 u94 94) u125 125),Z2788,Z3973⟩,⟨(R u92 Z586 92),(R u92 Z1650 92),(R (R Z3259 u123 123) u125 125),Z4055⟩,⟨Z809,(R u57 Z2070 57),Z3572,Z809⟩,⟨Z1177,Z2373,Z3875,Z1177⟩⟩,⟨⟨Z334,(R u30 Z1516 30),Z2855,(R (R Z3994 u20 20) u51 51)⟩,⟨Z683,(R Z1868 u116 116),(R Z3316 u124 124),(R Z4075 u56 56)⟩,⟨Z891,(R Z2193 u44 44),Z3661,Z891⟩,⟨Z1226,Z2408,Z3908,Z1226⟩⟩,⟨⟨Z440,Z1565,(R u57 Z2928 57),(R Z4013 u56 56)⟩,⟨(R u71 Z739 71),(R u37 Z1907 37),Z3359,(R Z4123 u51 51)⟩,⟨Z1030,Z2267,Z3742,Z1030⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R Z2461 u44 44) u64 64),Z3935,(R (R (R Z1339 u89 89) u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z1364 u28 28),Z2485,(R Z3940 u20 20)⟩,⟨Z455,Z1572,(R u57 Z3011 57),Z4019⟩,⟨(R u71 Z751 71),(R u101 Z1934 101),Z3385,Z4130⟩,⟨Z1060,(R u37 Z2291 37),Z3754,Z1060⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R u92 Z1445 92) u124 124),(R u113 (R u101 Z2738 101) 113),Z3961⟩,⟨Z512,Z1600,(R (R (R Z3209 u94 94) u122 122) u125 125),Z4041⟩,⟨Z794,Z2026,Z3449,Z4167⟩,⟨Z1129,Z2359,Z3835,Z1129⟩⟩,⟨⟨(R u7 Z306 7),(R u30 Z1503 30),(R Z2801 u114 114),(R Z3980 u20 20)⟩,⟨(R Z620 u5 5),Z1712,Z3293,(R Z4061 u56 56)⟩,⟨(R u65 Z843 65),Z2124,Z3601,(R u65 Z843 65)⟩,⟨Z1209,Z2378,Z3895,Z1209⟩⟩,⟨⟨(R u7 Z341 7),(R u30 Z1523 30),Z2899,Z4000⟩,⟨(R Z699 u94 94),(R u37 Z1879 37),Z3323,Z4089⟩,⟨(R (R Z914 u66 66) u114 114),(R (R Z2219 u105 105) u123 123),Z3689,(R (R Z914 u66 66) u114 114)⟩,⟨(R u57 Z1242 57),Z2418,Z3919,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u92 Z1422 92),(R u121 (R u113 Z2529 113) 121),Z3944⟩,⟨Z461,Z1581,(R u57 Z3106 57),Z4024⟩,⟨Z768,(R u101 Z1939 101),Z3401,Z4138⟩,⟨(R Z1075 u69 69),(R u101 Z2317 101),Z3759,(R Z1075 u69 69)⟩⟩,⟨⟨Z185,(R u30 Z1450 30),(R u50 Z2758 50),Z3965⟩,⟨(R Z541 u73 73),Z1606,(R Z3233 u64 64),(R Z4046 u56 56)⟩,⟨Z798,Z2052,Z3495,Z798⟩,⟨(R u7 Z1148 7),Z2366,Z3860,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u30 Z1507 30),Z2806,(R Z3984 u20 20)⟩,⟨(R (R Z647 u69 69) u73 73),Z1765,Z3300,(R Z4067 u36 36)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z2141 u44 44) u58 58),Z3610,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1217,Z2383,Z3901,Z1217⟩⟩,⟨⟨(R u71 Z364 71),Z1554,(R Z2910 u116 116),(R Z4005 u36 36)⟩,⟨(R Z704 u94 94),(R u101 Z1891 101),Z3328,(R Z4104 u36 36)⟩,⟨Z952,Z2250,Z3713,Z952⟩,⟨(R u57 Z1250 57),Z2432,Z3923,(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨Z88,(R u92 Z1428 92),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3949⟩,⟨Z482,Z1585,(R u57 Z3118 57),(R Z4029 u51 51)⟩,⟨Z775,(R u37 (R u7 Z1962 7) 37),Z3425,(R Z4149 u56 56)⟩,⟨Z1099,Z2335,Z3776,Z1099⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1494 u89 89) u94 94),Z2773,Z3970⟩,⟨(R (R Z570 u28 28) u44 44),(R u92 Z1637 92),Z3246,Z4051⟩,⟨Z804,Z2057,Z3564,Z804⟩,⟨(R u71 Z1169 71),Z2370,Z3866,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z328 71),(R u30 Z1513 30),Z2836,(R Z3990 u20 20)⟩,⟨Z679,(R Z1865 u116 116),Z3310,Z4071⟩,⟨(R u50 Z882 50),(R (R Z2166 u105 105) u122 122),Z3620,(R u50 Z882 50)⟩,⟨Z1222,Z2392,Z3905,Z1222⟩⟩,⟨⟨(R u1 Z389 1),Z1560,(R u57 Z2922 57),Z4009⟩,⟨(R u7 Z722 7),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3339,Z4115⟩,⟨(R u92 Z1007 92),Z2258,Z3722,(R u92 Z1007 92)⟩,⟨Z1288,(R (R Z2456 u44 44) u64 64),(R Z3930 u51 51),Z1288⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u92 Z1437 92),Z2700,(R Z3955 u51 51)⟩,⟨Z493,Z1591,(R (R Z3205 u122 122) u125 125),Z4034⟩,⟨Z779,(R u101 (R u71 Z1988 71) 101),Z3439,(R Z4160 u51 51)⟩,⟨(R Z1124 u94 94),Z2346,Z3823,(R Z1124 u94 94)⟩⟩,⟨⟨Z293,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2793,(R Z3975 u51 51)⟩,⟨(R u92 Z588 92),(R Z1656 u94 94),(R (R Z3260 u123 123) u125 125),Z4056⟩,⟨Z811,(R u57 Z2074 57),Z3575,Z811⟩,⟨Z1182,Z2374,Z3876,Z1182⟩⟩,⟨⟨(R u7 Z335 7),(R u30 Z1517 30),Z2856,(R (R Z3995 u20 20) u56 56)⟩,⟨Z685,(R Z1869 u116 116),Z3318,Z4077⟩,⟨Z892,(R Z2194 u44 44),Z3663,Z892⟩,⟨Z1227,Z2409,Z3909,Z1227⟩⟩,⟨⟨Z444,Z1566,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4015⟩,⟨(R u71 Z742 71),(R u37 Z1908 37),Z3372,(R Z4124 u56 56)⟩,⟨Z1051,(R Z2273 u124 124),Z3745,Z1051⟩,⟨Z1341,Z2465,Z3936,Z1341⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1191667 ok1191667)
