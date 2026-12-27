import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2488056 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178821) (lf 155653) (lf 155653)) (lf 6644129827) (lf 12953551008) (lf 129757943210148)) (node (node (lf 11678236816) (lf 3285391) (lf 11678236816) (lf 11678236816)) (lf 10994520702001000833058) (lf 6241755205) (lf 132507057873069)) (node (node (lf 7822230220957683957892) (lf 125356808634426) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030833297) (lf 122060220711062) (lf 2089195)) (node (lf 51129237069845) (lf 33539064504365) (lf 139103322218701) (lf 3162391))) (node (node (node (lf 10000343173) (lf 3440973) (lf 10000343173) (lf 10000343173)) (lf 15369281699) (lf 125907840344261) (lf 130857454854342)) (node (node (lf 14027202705) (lf 3416479) (lf 14027202705) (lf 14027202705)) (lf 59927477723179) (lf 1712209) (lf 9298226494919463764140)) (node (node (lf 100615985504407) (lf 123159530176596) (lf 100615985504407) (lf 100615985504407)) (lf 31339638464533) (lf 123709622509769) (lf 17114710238)) (node (lf 8117414157133615939724) (lf 106115557187765) (lf 69825364451415) (lf 3440925))) (node (node (node (lf 84122371432581) (lf 3539287) (lf 84122371432581) (lf 84122371432581)) (lf 56628540137507) (lf 179227241021511) (lf 15638257865)) (node (node (lf 29139004465171) (lf 109961363914776) (lf 29139004465171) (lf 29139004465171)) (lf 8707709976289488486564) (lf 6107603027) (lf 140203773452463)) (node (lf 84628054252200188107210760) (lf 31339772698647) (lf 6376087579) (lf 3187075)) (node (lf 18144022470681) (lf 103915996946589) (lf 6510321753) (lf 3375405))) (node (node (node (lf 112709673787525) (lf 3457381) (lf 112709673787525) (lf 112709673787525)) (lf 11879620745) (lf 119311039013001) (lf 62129722712165)) (node (node (lf 99516339626131) (lf 123156845821996) (lf 99516339626131) (lf 99516339626131)) (lf 1071953480082866342) (lf 118761551593620) (lf 974931)) (node (lf 32437539397651) (lf 31339772813337) (lf 68725718556749) (lf 3514795)) (node (lf 88521223381137) (lf 69823350956063) (lf 7181475939) (lf 3506487)))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (lf 11476983971) (lf 1613893) (lf 1062977070777794724)) (node (node (lf 3288473609) (lf 3359091) (lf 3288473609) (lf 3288473609)) (lf 102816082665643) (lf 7315496973) (lf 132507057823949)) (node (node (lf 47830433718291) (lf 116561118134336) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607889) (lf 48934106603545) (lf 1794235)) (node (lf 85835946946058649289785356) (lf 68723570860077) (lf 121510330736797) (lf 3375385))) (node (node (node (lf 13221601413) (lf 3277139) (lf 13221601413) (lf 13221601413)) (lf 12148121765) (lf 125907571875973) (lf 130857387475110)) (node (node (lf 1812111379) (lf 3539325) (lf 1812111379) (lf 1812111379)) (lf 90671650296583557193433100) (lf 123709085556937) (lf 69826572574823)) (node (node (lf 118209782145171) (lf 1753174) (lf 118209782145171) (lf 118209782145171)) (lf 11363446580124630417428) (lf 123709622493337) (lf 8523751521)) (node (lf 2080595991) (lf 103916399665325) (lf 123710025195735) (lf 3178785))) (node (node (node (lf 13490004101) (lf 3277149) (lf 13490004101) (lf 13490004101)) (lf 11745419427) (lf 15436792007) (lf 16175145161)) (node (node (lf 29139004497941) (lf 131951596797976) (lf 29139004497941) (lf 29139004497941)) (lf 1433647) (lf 12470404365078758055954) (lf 7584210993)) (node (lf 119307280507029) (lf 93694038668630720082395158) (lf 14967070875) (lf 3252619)) (node (lf 35736342732825) (lf 7084401006900703232156) (lf 123710025212065) (lf 3178801))) (node (node (node (lf 95118293049477) (lf 3408231) (lf 95118293049477) (lf 95118293049477)) (lf 127555161342116) (lf 8560262142083443769480) (lf 68726792478765)) (node (node (lf 99516339658901) (lf 102266661453876) (lf 99516339658901) (lf 99516339658901)) (lf 11216124826914795126800) (lf 52232775720983) (lf 679987)) (node (lf 10404369013426501148690) (lf 1531963) (lf 105181121531399715726983244) (lf 3178761)) (node (lf 123705863938193) (lf 69823216672815) (lf 1876069) (lf 3359035)))) (node (node (node (node (lf 872488965) (lf 3424585) (lf 872488965) (lf 872488965)) (lf 55528357404707) (lf 46734143692805) (lf 61029808365607)) (node (node (lf 82209907429036952849055752) (lf 3506547) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1053944579064430763) (lf 15906513101) (lf 132507057627309)) (node (node (lf 47832446984211) (lf 1572928) (lf 47832446984211) (lf 47832446984211)) (lf 3557187619) (lf 53332287332425) (lf 16980484285)) (node (lf 103914654638235) (lf 68723839311925) (lf 9298167940976811278492) (lf 3522841))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15369412773) (lf 1026937276964864197) (lf 62129454243913)) (node (node (lf 82814444134824463330082835) (lf 3441023) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 90673421238059478307602444) (lf 132506252353737) (lf 132507192090855)) (node (node (lf 963870386419859607) (lf 131956697071716) (lf 963870386419859607) (lf 963870386419859607)) (lf 103366241058964) (lf 1008925627905638552) (lf 8389533761)) (node (lf 10805829787) (lf 139100906021037) (lf 123710025162911) (lf 3162407))) (node (node (node (lf 900803498022609028) (lf 3342687) (lf 900803498022609028) (lf 900803498022609028)) (lf 15503581351) (lf 57730333745221) (lf 7315742763)) (node (node (lf 46732801155093) (lf 102265050841116) (lf 46732801155093) (lf 46732801155093)) (lf 7449468967) (lf 12544200349672429731860) (lf 132507057856689)) (node (lf 720660063086346376) (lf 93696104730989123407757334) (lf 51133398294557) (lf 3326211)) (node (lf 53330676293657) (lf 9298010295745849426076) (lf 123709890961617) (lf 3424565))) (node (node (node (lf 918828891648401540) (lf 3539303) (lf 918828891648401540) (lf 918828891648401540)) (lf 127555161325704) (lf 876635) (lf 62129722466349)) (node (node (lf 117110136316053) (lf 123157382692916) (lf 117110136316053) (lf 117110136316053)) (lf 12953460911) (lf 103367511405016791359471638) (lf 8523800631)) (node (lf 120407060603027) (lf 11584834534455804051482) (lf 139103322218715) (lf 3162383)) (node (lf 123708011454617) (lf 4362592313) (lf 13134568226422340206628) (lf 3522875)))) (node (node (node (node (lf 2483200005) (lf 3244363) (lf 2483200005) (lf 2483200005)) (lf 55528357404677) (lf 55531042021381) (lf 108203214782563847118569510)) (node (node (lf 11879456905) (lf 3187075) (lf 11879456905) (lf 11879456905)) (lf 26941055131685) (lf 15906611405) (lf 139104127393965)) (node (node (lf 10256777044239291965458) (lf 125357748158536) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3959840803) (lf 12691792317210438467608) (lf 8523735135)) (node (lf 121506572181645) (lf 33538661785629) (lf 53332690034775) (lf 3277083))) (node (node (node (lf 40133852209157) (lf 3359063) (lf 40133852209157) (lf 40133852209157)) (lf 125906229436549) (lf 1026937276964839556) (lf 128108608659657)) (node (node (lf 1220629) (lf 3244417) (lf 1220629) (lf 1220629)) (lf 130304812916909) (lf 1008921229187940496) (lf 132507192058031)) (node (node (lf 48930482233353) (lf 1966192) (lf 48930482233353) (lf 48930482233353)) (lf 103366241058964) (lf 1794139) (lf 1729451534465105984)) (node (lf 14966579355) (lf 139101174472885) (lf 1008928926708973726) (lf 3309863))) (node (node (node (lf 24740957888517) (lf 3514795) (lf 24740957888517) (lf 24740957888517)) (lf 11879637157) (lf 99135754527527676485877768) (lf 16040960235)) (node (node (lf 46732801122309) (lf 102266124582956) (lf 46732801122309) (lf 46732801122309)) (lf 16040468655) (lf 121510599237829) (lf 1085498367919390896)) (node (lf 972865490711134344) (lf 1499286) (lf 53332555767837) (lf 3449251)) (node (lf 123705863954589) (lf 69823350956091) (lf 1013431976714698912) (lf 3359031))) (node (node (node (lf 148437157003280) (lf 3441003) (lf 148437157003280) (lf 148437157003280)) (lf 32438613270563) (lf 1925339) (lf 68726792233005)) (node (node (lf 117110136283269) (lf 138550545711156) (lf 117110136283269) (lf 117110136283269)) (lf 11879686289) (lf 122060287959238) (lf 2089213)) (node (lf 981886983952621714) (lf 35738222026805) (lf 139103053766813) (lf 3293455)) (node (lf 1335331) (lf 96716463925156082222497824) (lf 13134568226422339960868) (lf 3408193))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 286725) (lf 286725)) (lf 87650737709102135901454371) (lf 106115489988768) (lf 1062977070777794724)) (node (node (lf 1187857) (lf 3309935) (lf 1187857) (lf 1187857)) (lf 10994736874783114616866) (lf 7315497029) (lf 139104127639781)) (node (node (lf 7822230220957885309060) (lf 1523770) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12953460881) (lf 1777753) (lf 2089179)) (node (lf 51131384569883) (lf 33539064504349) (lf 123709890863261) (lf 3211543))) (node (node (node (lf 11074084997) (lf 3457357) (lf 11074084997) (lf 11074084997)) (lf 99517413499043) (lf 112713432342661) (lf 130857454854310)) (node (node (lf 7674638256168252833928) (lf 3441021) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 59926403964941) (lf 53331750395977) (lf 9298240007367613317292)) (node (node (lf 118208171548823) (lf 125358553464916) (lf 118208171548823) (lf 118208171548823)) (lf 93089501971846011145191444) (lf 123709622509721) (lf 8523849841)) (node (lf 8117414157133615890572) (lf 106115557187757) (lf 69825364418591) (lf 3473693))) (node (node (node (lf 9731907717) (lf 3178841) (lf 9731907717) (lf 9731907717)) (lf 56628540203047) (lf 127008023060679) (lf 132506789388489)) (node (node (lf 46731190509587) (lf 116558433779736) (lf 46731190509587) (lf 46731190509587)) (lf 8707655931444491223180) (lf 5704933395) (lf 1080995317913796782)) (node (lf 84628054252200188107194376) (lf 30239992635415) (lf 6107586587) (lf 3195139)) (node (lf 35736342749213) (lf 139100905971885) (lf 6510321697) (lf 3391789))) (node (node (node (lf 95118293082253) (lf 3506533) (lf 95118293082253) (lf 95118293082253)) (lf 15637815461) (lf 8560262142083443769540) (lf 62129722712109)) (node (node (lf 117108525670547) (lf 125355869110316) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 120960574849172) (lf 974899)) (node (lf 50031738724379) (lf 35737953558553) (lf 51132995575837) (lf 3522821)) (node (lf 106113677893785) (lf 34638576148527) (lf 6778806307) (lf 3522871)))) (node (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (lf 93469629776035) (lf 46734412161093) (lf 1892455)) (node (node (lf 5435957257) (lf 3391859) (lf 5435957257) (lf 5435957257)) (lf 102815948431523) (lf 100344827939109294114897932) (lf 132507057823917)) (node (node (lf 30238650343447) (lf 123158187999296) (lf 30238650343447) (lf 30238650343447)) (lf 8855301943827497320592) (lf 53332287348809) (lf 2072701)) (node (lf 85837127537679366701088780) (lf 68723570860061) (lf 139103053717661) (lf 3408153))) (node (node (node (lf 11074183301) (lf 3342675) (lf 11074183301) (lf 11074183301)) (lf 11611185285) (lf 125908377247941) (lf 1908841)) (node (node (lf 1812127763) (lf 3359103) (lf 1812127763) (lf 1812127763)) (lf 90673421238059478307651620) (lf 132505178579145) (lf 69826438324327)) (node (node (lf 118209782210711) (lf 125359358771296) (lf 118209782210711) (lf 118209782210711)) (lf 11363464594523139899412) (lf 119311307448473) (lf 8523751489)) (node (lf 6375596059) (lf 103916399665309) (lf 140202833862875) (lf 3359011))) (node (node (node (lf 10268844169) (lf 3211615) (lf 10268844169) (lf 10268844169)) (lf 12282290339) (lf 1646665) (lf 1080992019110461640)) (node (node (lf 46731190542357) (lf 1245208) (lf 46731190542357) (lf 46731190542357)) (lf 3288719403) (lf 1744981) (lf 111225344864161882050265136)) (node (lf 88520954912905) (lf 93696104730989123407855654) (lf 1810525) (lf 3260675)) (node (lf 53328528777241) (lf 9298023808194401697964) (lf 123710025179345) (lf 3244337))) (node (node (node (lf 112711552966797) (lf 3424615) (lf 112711552966797) (lf 112711552966797)) (lf 1044931881714614408) (lf 8560262142083443753096) (lf 68727060930661)) (node (node (lf 117108525703317) (lf 105565196386356) (lf 117108525703317) (lf 117108525703317)) (lf 11879702701) (lf 52232641470487) (lf 1666396739890462770)) (node (lf 87421711769747) (lf 33539064422427) (lf 105180088500219139439820828) (lf 3211529)) (node (lf 123708011454621) (lf 69823216672799) (lf 57731139264581) (lf 3391803)))) (node (node (node (node (lf 1409359877) (lf 3490121) (lf 1409359877) (lf 1409359877)) (lf 55528894275619) (lf 55530236715013) (lf 108203214782563847118798918)) (node (node (lf 10805715085) (lf 3539315) (lf 10805715085) (lf 10805715085)) (lf 1053944578930204834) (lf 14832738501) (lf 139104127590605)) (node (node (lf 47832447049751) (lf 138551351017536) (lf 47832447049751) (lf 47832447049751)) (lf 3557187603) (lf 53332287332377) (lf 139104127525053)) (node (lf 103914654638229) (lf 35738221912093) (lf 9298154428528259072156) (lf 3162395))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (lf 15369281669) (lf 954875284611965060) (lf 62129454227529)) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (lf 97318390292645) (lf 123709085524113) (lf 140203907735787)) (node (node (lf 963870386419851410) (lf 1867876) (lf 963870386419851410) (lf 963870386419851410)) (lf 12617949348) (lf 977398781112287384) (lf 8389402689)) (node (lf 10805829783) (lf 139100906021021) (lf 140202833862815) (lf 3211559))) (node (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (lf 15503646887) (lf 57729259970569) (lf 7449960491)) (node (node (lf 29139004465157) (lf 131951865233436) (lf 29139004465157) (lf 29139004465157)) (lf 7449600047) (lf 12544182333624451366932) (lf 132507057660081)) (node (lf 7969714099905612644488) (lf 93696104730988573316399126) (lf 68725718605853) (lf 3350935)) (node (lf 87046201075363972919820304) (lf 35738356244535) (lf 123709890896033) (lf 3473717))) (node (node (node (lf 918828892453707908) (lf 3178857) (lf 918828892453707908) (lf 918828892453707908)) (lf 1400875) (lf 181426532859980) (lf 68726792429645)) (node (node (lf 99516339626117) (lf 125356405981236) (lf 99516339626117) (lf 99516339626117)) (lf 16174686383) (lf 103367511432038939215052822) (lf 7986798679)) (node (lf 120409073885339) (lf 11584825526706189451290) (lf 123709890977949) (lf 3211535)) (node (lf 123708011454609) (lf 4362592289) (lf 107598382910851810972958756) (lf 3277119)))) (node (node (node (node (lf 4630683653) (lf 3260747) (lf 4630683653) (lf 4630683653)) (lf 55528894275589) (lf 11953868503918762827780) (lf 108203214782563297027211302)) (node (node (lf 14026940553) (lf 3219847) (lf 14026940553) (lf 14026940553)) (lf 26941055131661) (lf 14832738445) (lf 9298240007368016167084)) (node (node (lf 87421443301523) (lf 131954818023496) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 123709622509781) (lf 8523604031)) (node (lf 121508719730837) (lf 68723570810925) (lf 69825498701915) (lf 3326235))) (node (node (node (lf 40133852274697) (lf 3408215) (lf 40133852274697) (lf 40133852274697)) (lf 8412526040113556504708) (lf 1630279) (lf 15638257893)) (node (node (lf 15944596496403) (lf 94568200896536) (lf 15944596496403) (lf 15944596496403)) (lf 103915460010125) (lf 1080978823225868432) (lf 140203907735727)) (node (node (lf 84626873552489231146975240) (lf 138554572243056) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 103366241058964) (lf 6376104027) (lf 1729451533659799616)) (node (lf 14966579351) (lf 106115557073053) (lf 1144036915530088606) (lf 3195179))) (node (node (node (lf 42334217805837) (lf 3375461) (lf 42334217805837) (lf 42334217805837)) (lf 11208532105) (lf 128107668906183) (lf 1941739)) (node (node (lf 86321931657363) (lf 105564659515436) (lf 86321931657363) (lf 86321931657363)) (lf 11745452199) (lf 121510330671253) (lf 1085498367650955440)) (node (lf 972865490711117960) (lf 12282282134) (lf 68725987057741) (lf 3457285)) (node (lf 106113677910169) (lf 35738356211743) (lf 1013431976446263456) (lf 3408183))) (node (node (node (lf 1302673) (lf 3539307) (lf 1302673) (lf 1302673)) (lf 58826892337187) (lf 15705260236) (lf 110016824881924623630630988)) (node (node (lf 6641530511650192507012) (lf 102266795671606) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16174686381) (lf 122060287959190) (lf 2072811)) (node (lf 1286173) (lf 35738222026797) (lf 123709890928845) (lf 3326223)) (node (lf 2617548835) (lf 106115557105825) (lf 130307766132901) (lf 3440961))))) (node (node (node (node (node (lf 141839281831940) (lf 3227973) (lf 141839281831940) (lf 141839281831940)) (lf 11208532131) (lf 12953452704) (lf 127558718357668)) (node (node (lf 1140957193) (lf 3408241) (lf 1140957193) (lf 1140957193)) (lf 10994736881380318601250) (lf 7315628109) (lf 130307900350637)) (node (node (lf 1237015) (lf 138550948364346) (lf 1237015) (lf 1237015)) (lf 16174817457) (lf 53332287348821) (lf 2089147)) (node (lf 51129505521685) (lf 68723570860085) (lf 139103322218653) (lf 3227927))) (node (node (node (lf 13221568645) (lf 3195219) (lf 13221568645) (lf 13221568645)) (lf 125905692565667) (lf 125908377215173) (lf 127558852591782)) (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (lf 59926672416781) (lf 53331750363153) (lf 1957999)) (node (node (lf 118209782161559) (lf 131955623329876) (lf 118209782161559) (lf 118209782161559)) (lf 11363464596172608782372) (lf 119311441666201) (lf 8523849825)) (node (lf 1302559) (lf 106115557187741) (lf 12913153249393756520478) (lf 3490077))) (node (node (node (lf 10268778629) (lf 3342681) (lf 10268778629) (lf 10268778629)) (lf 1324087980348203042) (lf 14362935495) (lf 16175145189)) (node (node (lf 46732801122323) (lf 125354526933016) (lf 46732801122323) (lf 46732801122323)) (lf 8707709976289488486540) (lf 6107619411) (lf 1144045712696983726)) (node (lf 88520954929301) (lf 34638307581975) (lf 14967087323) (lf 3219847)) (node (lf 35736342749209) (lf 139100905971869) (lf 106389051217826615441096736) (lf 3440941))) (node (node (node (lf 112710479126669) (lf 3539301) (lf 112710479126669) (lf 112710479126669)) (lf 15637717129) (lf 8560226109437932765320) (lf 68726792478821)) (node (node (lf 117110136283283) (lf 131952938975276) (lf 117110136283283) (lf 117110136283283)) (lf 35737416622125) (lf 990910679573102740) (lf 811091)) (node (lf 10404224882845128286226) (lf 35737953542169) (lf 68725718556701) (lf 3547567)) (node (lf 123705863938201) (lf 34638576148511) (lf 7181492323) (lf 3178809)))) (node (node (node (node (lf 10872832132) (lf 3375433) (lf 10872832132) (lf 10872832132)) (lf 1351717) (lf 55530505183301) (lf 57731273482279)) (node (node (lf 3288604689) (lf 3424627) (lf 3288604689) (lf 3288604689)) (lf 129204361715875) (lf 14027432133) (lf 139104396091597)) (node (node (lf 47830836387863) (lf 125357211287616) (lf 47830836387863) (lf 47830836387863)) (lf 3691421747) (lf 53332287348761) (lf 8389501021)) (node (lf 85837127663781805736280084) (lf 35738221977645) (lf 139103053652125) (lf 3424537))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (lf 15369347237) (lf 125907840311429) (lf 62129454243941)) (node (node (lf 5570224147) (lf 3383707) (lf 5570224147) (lf 5570224147)) (lf 90673421184014633310388236) (lf 132506252353741) (lf 13503521126143666995246)) (node (node (lf 819742003801809042) (lf 1835104) (lf 819742003801809042) (lf 819742003801809042)) (lf 11363464596172608667668) (lf 123709622395033) (lf 8523620417)) (node (lf 4228112407) (lf 139100906021045) (lf 123710025195679) (lf 3391779))) (node (node (node (lf 13490069641) (lf 3244383) (lf 13490069641) (lf 13490069641)) (lf 15503515811) (lf 40136939708425) (lf 1925227)) (node (node (lf 29138736029701) (lf 138548666662936) (lf 29138736029701) (lf 29138736029701)) (lf 3154468903) (lf 48933972369477) (lf 132507192107241)) (node (lf 119307280490633) (lf 93696104730989123407855638) (lf 53332555817045) (lf 3285391)) (node (lf 35736342732817) (lf 9298023808194401697948) (lf 123710025179297) (lf 3375413))) (node (node (node (lf 774704907479523460) (lf 3457383) (lf 774704907479523460) (lf 774704907479523460)) (lf 127554490237064) (lf 745549) (lf 62129722662957)) (node (node (lf 99516071190661) (lf 109963242962996) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783085) (lf 103367511432038939215151174) (lf 8523800679)) (node (lf 102815008792731) (lf 34638576050203) (lf 105181121531399715726917660) (lf 3178765)) (node (lf 106113677861009) (lf 96114251527134608856825886) (lf 59930162520101) (lf 3440955)))) (node (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (lf 29140078338053) (lf 55531042086981) (lf 108203214782563847118798886)) (node (node (lf 14026940557) (lf 3252619) (lf 14026940557) (lf 14026940557)) (lf 1053944579064422562) (lf 15906480325) (lf 139104127590573)) (node (node (lf 10256632915856673923090) (lf 116561655005256) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3959873587) (lf 48933972287513) (lf 139104060407996)) (node (lf 121508719763613) (lf 68723839311917) (lf 9298167940976408625308) (lf 3195163))) (node (node (node (lf 13745036271621) (lf 3490133) (lf 13745036271621) (lf 13745036271621)) (lf 99517413499013) (lf 1026932878649892996) (lf 1621357445551784008)) (node (node (lf 10403111059) (lf 3178881) (lf 10403111059) (lf 10403111059)) (lf 130304812884139) (lf 132505178546321) (lf 132507192090799)) (node (node (lf 1253401) (lf 131956831289446) (lf 1253401) (lf 1253401)) (lf 12617949332) (lf 1008925627905540248) (lf 7584096321)) (node (lf 14966595743) (lf 106115557138605) (lf 140202699612375) (lf 3227943))) (node (node (node (lf 24740152582149) (lf 3408225) (lf 24740152582149) (lf 24740152582149)) (lf 127005875298467) (lf 99135754527527676485877828) (lf 7181459499)) (node (node (lf 46731190509573) (lf 1277980) (lf 46731190509573) (lf 46731190509573)) (lf 11879702699) (lf 12544200348022960848916) (lf 1085498367919587536)) (node (lf 972865490711134356) (lf 12282282134) (lf 53332555767885) (lf 3416479)) (node (lf 88521357631641) (lf 35738356244527) (lf 1013431976714764496) (lf 3506485))) (node (node (node (lf 253969) (lf 3359083) (lf 253969) (lf 253969)) (lf 32438747504683) (lf 1794253) (lf 68726792429613)) (node (node (lf 117108525670533) (lf 131953475846196) (lf 117108525670533) (lf 117108525670533)) (lf 132504104607919) (lf 122610110881991) (lf 7986798647)) (node (lf 981886983952629915) (lf 103366643761306) (lf 139103053766869) (lf 3244303)) (node (lf 7084274890716363292816) (lf 4362575929) (lf 13134550210374361710628) (lf 3350935)))) (node (node (node (node (lf 4630814725) (lf 3293515) (lf 4630814725) (lf 4630814725)) (lf 11611185315) (lf 11953940561512800755716) (lf 131407277777095)) (node (node (lf 11879587985) (lf 3375485) (lf 11879587985) (lf 11879587985)) (lf 59926672416811) (lf 15906480269) (lf 8855504637150434525356)) (node (node (lf 100615582834835) (lf 1638472) (lf 100615582834835) (lf 100615582834835)) (lf 31339638579237) (lf 119311441764553) (lf 14093884494345342271550)) (node (lf 8117288054694580748428) (lf 68723570810909) (lf 69825498701911) (lf 3375389))) (node (node (node (lf 1188963496839159812) (lf 3473751) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 1368103) (lf 56630687899719) (lf 132506789404873)) (node (node (lf 29138736029715) (lf 98966247473176) (lf 29138736029715) (lf 29138736029715)) (lf 130304812884133) (lf 1080987069898653840) (lf 140203773485287)) (node (node (lf 84628054252200188107210772) (lf 2064508) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1499191) (lf 6241869907) (lf 1729450434148171840)) (node (lf 999887088878043286) (lf 139101174472877) (lf 1843297) (lf 3260715))) (node (node (node (lf 9887797121270329483268) (lf 3391845) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15637733541) (lf 114912455598217) (lf 1958123)) (node (node (lf 99516071190675) (lf 109962706092076) (lf 99516071190675) (lf 99516071190675)) (lf 16040452267) (lf 120960776315076) (lf 1085497268139327664)) (node (lf 1269787) (lf 12282282134) (lf 53332555702301) (lf 3482023)) (node (lf 123705863954585) (lf 69823350956087) (lf 1013430876934635680) (lf 3424567))) (node (node (node (lf 1433745) (lf 3178861) (lf 1433745) (lf 1433745)) (lf 58827831877675) (lf 1679437) (lf 132507057873125)) (node (node (lf 7822122132367603810436) (lf 1490998) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751766673) (lf 118761685827734) (lf 2072795)) (node (lf 18143888236565) (lf 35738222026781) (lf 139103322218709) (lf 3490065)) (node (lf 2886000675) (lf 106115489988768) (lf 130307497435301) (lf 3522881))))) (node (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (lf 11476967587) (lf 106115489988768) (lf 129757741613220)) (node (node (lf 2214731785) (lf 3482023) (lf 2214731785) (lf 2214731785)) (lf 96218878664867) (lf 6241755149) (lf 139104396091621)) (node (node (lf 30238247673875) (lf 109964048269376) (lf 30238247673875) (lf 30238247673875)) (lf 16174686353) (lf 48934106603593) (lf 1925307)) (node (lf 51129505521677) (lf 33539064438813) (lf 139103053717709) (lf 3277079))) (node (node (node (lf 10000375941) (lf 3227987) (lf 10000375941) (lf 10000375941)) (lf 125906229436579) (lf 117111478853765) (lf 1071984270166769830)) (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (lf 59926403915789) (lf 62127843385361) (lf 62129856929895)) (node (node (lf 100615985488019) (lf 1736788) (lf 100615985488019) (lf 100615985488019)) (lf 11363464596172608782356) (lf 123709622493385) (lf 8523849793)) (node (lf 4228128799) (lf 139101174472891) (lf 12913288357932669026334) (lf 3522845))) (node (node (node (lf 110511187370117) (lf 3178845) (lf 110511187370117) (lf 110511187370117)) (lf 1324114368627269666) (lf 15436677319) (lf 15638241481)) (node (node (lf 15944596496389) (lf 126454038577176) (lf 15944596496389) (lf 15944596496389)) (lf 8707709976289488437388) (lf 5839151123) (lf 1974385)) (node (lf 84122774184073) (lf 65424633159703) (lf 1810651) (lf 3227907)) (node (lf 18143888220177) (lf 139100905906333) (lf 123710025212121) (lf 3457325))) (node (node (node (lf 112711552868493) (lf 3359079) (lf 112711552868493) (lf 112711552868493)) (lf 96768164659336) (lf 8560262138234951729288) (lf 59930565189677)) (node (node (lf 86321931657349) (lf 1409068) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605713) (lf 1761367) (lf 811059)) (node (lf 10404368998033204142098) (lf 1405154423445291032) (lf 68725718491165) (lf 3383707)) (node (lf 106113677893777) (lf 69823216705591) (lf 6913024035) (lf 3277113)))) (node (node (node (node (lf 1089541) (lf 3408201) (lf 1089541) (lf 1089541)) (lf 29140078338083) (lf 55531042054213) (lf 61029942616103)) (node (node (lf 5436088337) (lf 3473779) (lf 5436088337) (lf 5436088337)) (lf 1053937981860438178) (lf 14832771277) (lf 139104396091565)) (node (node (lf 47832447000599) (lf 131954281152576) (lf 47832447000599) (lf 47832447000599)) (lf 3959857203) (lf 48934106505241) (lf 1711436585126035516)) (node (lf 85837127663781805736230924) (lf 35738221977629) (lf 9298167940976811344028) (lf 3490073))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (lf 12148056197) (lf 125908377182341) (lf 57731273498697)) (node (node (lf 5570256915) (lf 3408255) (lf 5570256915) (lf 5570256915)) (lf 90673421238057828838834188) (lf 132505178579089) (lf 13503584177088541573166)) (node (node (lf 963857191877664914) (lf 126459138850916) (lf 963857191877664914) (lf 963857191877664914)) (lf 103915996881045) (lf 1008925627905638600) (lf 8389533793)) (node (lf 6375596055) (lf 103916399599773) (lf 140202833862871) (lf 3522851))) (node (node (node (lf 13490135177) (lf 3318163) (lf 13490135177) (lf 13490135177)) (lf 12282355879) (lf 57729259986953) (lf 7449976939)) (node (node (lf 46730922074117) (lf 94568469331996) (lf 46730922074117) (lf 46730922074117)) (lf 4228243495) (lf 12544200349672429731908) (lf 132507192107217)) (node (lf 119307817394313) (lf 93696104703966975552176150) (lf 68725718605909) (lf 3318163)) (node (lf 53328528777233) (lf 9298023808194401632412) (lf 123710025113761) (lf 3391797))) (node (node (node (lf 918820095555379332) (lf 3506535) (lf 918820095555379332) (lf 918820095555379332)) (lf 127555161342088) (lf 876621) (lf 68727060930605)) (node (node (lf 117108257235077) (lf 116560312827956) (lf 117108257235077) (lf 117108257235077)) (lf 132503030849709) (lf 103367511432038939215151126) (lf 8523800663)) (node (lf 102814874558611) (lf 11584834534455804051498) (lf 123709890978005) (lf 3244301)) (node (lf 123705863905425) (lf 1581121) (lf 13134568226422340206660) (lf 3473723)))) (node (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (lf 55528894341157) (lf 46734412128261) (lf 108203214755541699262988326)) (node (node (lf 10805715081) (lf 3449251) (lf 10805715081) (lf 10805715081)) (lf 1417261) (lf 13758931085) (lf 130307497500845)) (node (node (lf 10256777031044749778962) (lf 123158724870216) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3691405331) (lf 53332287234073) (lf 2089087)) (node (lf 103914386137229) (lf 68723839311901) (lf 1826911) (lf 3244315))) (node (node (node (lf 40133315338245) (lf 3539285) (lf 40133315338245) (lf 40133315338245)) (lf 125906229502117) (lf 1026937276696404100) (lf 132506789404901)) (node (node (lf 84672462880915) (lf 3211649) (lf 84672462880915) (lf 84672462880915)) (lf 103915728511141) (lf 132506252353681) (lf 140203907735783)) (node (node (lf 31337759301653) (lf 1884262) (lf 31337759301653) (lf 31337759301653)) (lf 12148048020) (lf 1008925627771322520) (lf 1729451534465237056)) (node (lf 10671579287) (lf 106115557138589) (lf 140202699579551) (lf 3260711))) (node (node (node (lf 24740957921293) (lf 3490145) (lf 24740957921293) (lf 24740957921293)) (lf 1035927981531652258) (lf 99135754527523827993837576) (lf 13355938164705535475754)) (node (node (lf 46732801187861) (lf 98967589650476) (lf 46732801187861) (lf 46732801187861)) (lf 11879702695) (lf 12544200349672429617172) (lf 1085498367919587504)) (node (lf 972861642219094152) (lf 1499302) (lf 68725987057749) (lf 3424517)) (node (lf 106113677910173) (lf 35738356244511) (lf 1013431976714764448) (lf 3522869))) (node (node (node (lf 385041) (lf 3391851) (lf 385041) (lf 385041)) (lf 58827026571307) (lf 1925325) (lf 59930162339885)) (node (node (lf 117110136348821) (lf 1474612) (lf 117110136348821) (lf 117110136348821)) (lf 12953460909) (lf 122610110881943) (lf 7986667575)) (node (lf 981886983818403986) (lf 1548349) (lf 121510733455517) (lf 3260687)) (node (lf 8265006124671624773776) (lf 4362477601) (lf 13134568224772871192612) (lf 3375425)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3342667) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12148056227) (lf 117111747322053) (lf 131407143297191)) (node (node (lf 14027071633) (lf 3391869) (lf 14027071633) (lf 14027071633)) (lf 59926403964965) (lf 8707854109071898083468) (lf 9298240007368015970476)) (node (node (lf 118207768879251) (lf 138551887888456) (lf 118207768879251) (lf 118207768879251)) (lf 31339638579221) (lf 119311441764505) (lf 17114718431)) (node (lf 8117414157133615939732) (lf 68723570745373) (lf 69825498701855) (lf 3391773))) (node (node (node (lf 1188989885118226436) (lf 3490135) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 30239724199971) (lf 179226167279687) (lf 16175145191)) (node (node (lf 46730922074131) (lf 105563317338136) (lf 46730922074131) (lf 46730922074131)) (lf 6936768500368374268044) (lf 5839167571) (lf 140203773485231)) (node (node (lf 84628054252196339615170568) (lf 2080894) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 34638441930791) (lf 6241869851) (lf 3162371)) (node (lf 1318945) (lf 139101174472861) (lf 53332690051105) (lf 3309867))) (node (node (node (lf 95117487743109) (lf 3424613) (lf 95117487743109) (lf 95117487743109)) (lf 15637815463) (lf 128106595131529) (lf 1941613)) (node (node (lf 117108257235091) (lf 116559775957036) (lf 117108257235091) (lf 117108257235091)) (lf 16040452263) (lf 120960776315028) (lf 974947)) (node (lf 32437673631771) (lf 35737953558581) (lf 68725987057693) (lf 3490053)) (node (lf 123708011454623) (lf 69823350956079) (lf 6913040483) (lf 3473719))) (node (node (node (lf 1433759) (lf 3211631) (lf 1433759) (lf 1433759)) (lf 58827831894059) (lf 6241787981) (lf 139104396091627)) (node (node (lf 7822230220957885309074) (lf 105565599039546) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 132504104607917) (lf 999917878962077846) (lf 2072763)) (node (lf 18143888236557) (lf 68723839311931) (lf 123709890928797) (lf 3358995)) (node (lf 6644097059) (lf 12953551024) (lf 129757943210180) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p2488056 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5a41b484eb0bbe27ac33a8981119624744ef860f0c9224e2307c26d02ae183c2b4c21f129113ae14b84eb0e1a15a233dc4b108d115a633d87350ad113ae32f854b07de05ec2b28559119613ac48e874f93aa191c47944eb84da1cdc275873d8a5a24b239bc9b511d913ae136815709d6274c307c3c90e2a23e2275c94311e513a6082823d00ea01dc01a89c5068a0d0c1a080010f82045c23683470112021c01b8083002a004c00b80110066000c39e8323138e1f343e887d30faa205440b881d0ece1d643ae87610e821d143a7888911561e843e28861106a211c43e88b50f661efc0c782b1048e11c432884e90bbe27ac33a85f50dd6183c275871d0e6d13a611e810509d2232c14b817b11921b1c33785690b7a24744ef89dd0c8e24ca4efc52b124d2776137815913ba0c2c03f81f693bb0bc4466c1db01012326386867a8e7312c42ee461181be0032274c5650ab212fc26986eb09d2184438e87388e7b041411e807500ee00d44e2834506860d0400087c1022e11b4273815d0112021c01b80150026005c00880330006233429f89c90e8a1ecc123860b0e7a277c4f588c9124b27744928907122a246c18280f104ce02dc4a749eb8bbe19b431682b113ca17ca4efc8cb13be27a647688f311de112421286470a56119a39ec0770006041411e8075006a27141a28343068200043e0811708da00cc00880170026005401b80870112233429f89c90e8a1ecc12388b70aca15644e885df13ce19b439e49e7856217dc4f2c7c513b7225c42f49d19196274447688f191d6267447849d188de241c48f891913630ee4495c231066511be4e9892b08de14b40ac48cd831e1e843d187590eba20c43e382b113c2233433a866d119227744928907122a245c48f4925939624244ed8924919b197c4e8866f119619c447688f311de1094412c6470bfd19c64ec8907122a247c48c83b901e208c419d446f921a07c4495446d8112021c01b8035010601dc03a80150026005c0088033001e000c000846d08de19c41c38169050a1e6444087bc8ce323343aa87f907f219c419187d10eb21e843e28824919b1e7c3e18825831e1214158467188fa19c415887c70eba1e8c0c7854b0aba158c2b389e50bd2279c3638825119a230c45f88bd122f0ee44d54825922e26c441249e793ce232646088bf1192276e32489da93cf245c4eec8ed11ea19244ee49179242245c48a84350a5203c4272492193962484484899d8a5a26724f2c9d10d8e232c41289d9136323bc47588f10a5626760f88158904b241c48b8915097614a40f885dc8ce319dc338848513a2063c3d08759106226723e0c07500ee00d44e283410686022404380150026004400180010f021e0c3c387410e8a1d343ca87bb102e20943db8247138e11c40b489c9070e01d403b8035138a0d041a2823d020a02240438037002a004c00b801100661f040c7879f0f421e8c3aa87590eba1fe441887c707f20ac433b867113a2267626b8503119626744f288ec933b055c06e89d5123226c44a7899c93ab274c49949d193a226c44ea89d9118a190c46449e593aa27724f1c3050dad2756479864311e926c64d8891893a327544e889dc93c312fc26a49df93b224724eec8eb11ea276e182826e93a327644e8891893b3272c4e98922939703c429581568f8322d403a8077006a27141a08343068e0d140458089010e00540088001090a15742b1856705621f043e187670eaa222445587f9110a0fe44e584c909d6276438e86a90e79276645a873893af149449449d5918a274445e49d38c8e2746118826c939f0c1436d49cd8a56137c26e80f1084a23ca4e5c6eb0c221834365873c88e311c40b182849393205c3ca8075000205a413e8472938f0e6419187d10eb21e843e2818f0562121429f865108e527160018001022a09143c389c391021eda4e0c4930e2926fe09e89bd8fb222b43c449bb80f211cc3b989b99136205a4dbc57d09bd26d6118891890af216442b49b381ca00324d8c645123521ae44b886a8fc71d943f149af82ba0dc24d6c8ad115526ae199833501ca253a4d4c63b0c451f7644b87dc8faf1d943eb49a7827e26963e789a391421e2a4d0c97b0fa9267e06f84de933b03c44cdc0ed1333181430084950865265e0f78080932b2224375499380f200fc3b888990ed11dee07b83388ea701e43a9877a93230e6c4c7c2170649263610482569317077c0f980809313197c38749878812134a11bc68b046e18024c2c2e30db9260e183804b04dd260625f86ea92ff0c3c387832712fb2564451497b8ec220d24bcc30f064d081e16382c5040e0a524bbc8a10ff1227e450889e92eb08c419b4973896e17624b8c85b12df22b4433496d8fee25ae45687d892d31914183827101361b724b3c18f031a01640b0815f12cb001403c874311361dca3b7c18f031a01740b0876f0e9300143a3c7490e8d258e3e98961910e21823fec30d064d161e3b287fc8aeb15d42c3847a92bf2284417495d8ae2160423d495b800a11cc3a38895103125663ac87d092af12dc18386da8ea300143a9875092ab22843e7495385f61b5a3e4c07905d21dc444c87c892a307a40ec8080929f087c117800c929b18fc129826e92970ccc19a822f129303740064947884a13724a2c333066a250e06e80ed043e00324a0c35f11ed) (q (ReplayFast.packedGroup 6 0x540418035006e021c082815d047a01d403b89c50682003c04483450686000c0c187bd050a0ca43e887d30faa1d643ae87610f42218441a836b123919c6258846b09d710e4236c4950db90dae1b5862b0c8217d42ef893686d709b4137832311b6087415982eb056e0034040836b0e1a24221b5c36b0a0614b426b855912150dae0ac81dd12160dd42ac88ff0706063a191c2f711cd0a160198011002e004c00a8083006a00dc0438105047a01d403b89c50682003c04483450686000c0c187bd06521f543b088350d96003c0198083006e04141b58013002e0a1449942ad822e05a4150c78311361e52142c64709d609b20c1c28503060e4c1fc82a90ff222843e1428587320c8c15482a10fa1060e0c188ca8503039405b4183850a23dc0c18907050218ac236891b060a0ab41338675129e19c448f446d8cda0ab20c1c46d043e060c3158649055a19b433a890f12760034338c3b90be7037419a418384de087c48882f103060032236c26d0c561924320846c855b0ab42fc446d926e24e42ef866d0bea0ab64f282ac8543225c3e24285850a183c4764285923a274c486874f050309b4137894f05e2060e06e808103b60542001c035119601dc14282a100ea00d44e2834106860d140828089010e00dc00a80130066060c0018653050221f4476891501e208a419b428185022372001c07708da08f401b80150026005c019800f000617cc19487d30eba21842fa85f70c56194414187bb0e8a1ecc123862d04de19c417b82fb121d19c646d830511c917ce42382810be60bdc1338229043a1cdc47745f391d6272c484428191ae272c46f418380ee0a14150846d00ea00d44e28341068608f400a8013002e00cc00187cf06521ef40c185f50bee18ac32882830f761d143d982470ce218b413788e7045217ca0c1c28500ea01dc01a89c506820d1404480870026005c001800110ba21843aa875d0ff220cc1fc837d03060a0426a87bb097e1d143c18116908f241c47688dd10170bdc11482668f9f01dc2368075006a27141a18347002a005c00180010f9a1f4c3b3875d111221842fb865105061eec3a287831302045a236c0030bbe1784123828308da1eca3dec8e70f7a1f0611488f68f7b099c17b891088df1d643d0818e8543004c00a8087011201d403b8035138a0d141a183410542194c142823d006e00cc23788c11176231445f82f70f6f08b4323826a88df004c00a8087011201d403b8035138a0d141a183410542194c142823d020a00dc019800f08de0daa329c38f0ca60c8c4aa87f886d71b2c1b587b7045a088439b88de8e1b14ac38647b791c6248c10e87378a560034386c0df02ad11be150828500ea01dc01a89c506820d0c1a2823d0112021c01b8015002600cc19487cf0faa1d543b087f9106a194c23786cb920e246446e82f7045a099a329c38f07f111be08280830026005c019846f1266191c275c22d11b609bc178808103b60564281852d09ae1564470446f80660dae386836a88db226c3dd436b921a0dac47142a1850a01d403b8035138a0d041a2823d020a022404380370026004401982a108da230445d88c3118a1094323822d0c0911b623684eb0ca6152c48e89d9139a23ba236c46d120e1cdc1b588dc88db276427488eb11ae0dae17b826685430a1403a8077006a27141a08345047a022404380370026004401986cb05420a1411e8105010e00dc01a80770026005c0088033000611b423789e1048e20c43d987590e8a1e843dd818f06d60a02365c4eb0ca6159436588ed123e1cdc46e879d87860cca365c4e90d951c36323826c8d971d3c13644eb86ee0df41cb870d09d613a419986ff11f1194e0c783f912ee1e7a237c2a1047a04140458087006e00d403b80750026005c008803308da2784416882f10621d9c3aa8759111221543d0818f06ee0dac23742a1850a01d403b8035138a0d041a38345047a04140448087006e004c00880330006000408b87830f0e1d143a687bb0f6e202c1408283048e10fc1b585e50ca60a841fc87f70ece219c309867109d21cda338c62b04d917ce17d88f489d313a4479822d11ad13a64e9822911c50a86150846d8aca15644e842a1831e1e743b388670c2618ac136873704de275447582f711ad0a1603a8077006a27141a08343068e0d1411e8105006e00cc00180010f82045c273846d09d20ddc1cf839907260e1c0c182a108e21d143d982470c16211c3388285118626ac45e42858bbe08f40ae808b011200dc03b8075002a005c01980030002249431685f310b621743b387551112221436586a7050a1ef43a6879902d2150c375487d91ee272c4934671919619c44f448478116021c01b803500ee01d400a8013002e00cc4f0882d105e20cc3b387550eba222442a886108de177c2fb446f938a0d0c1a3823d08de232a238c07700061eec23889c888df11bc386c8ed0e6e0cca237c1050e1a11bc478470d897e000c00085050b8a16640b487990e9a1ef414285e50dd5183e4ea88f689d724044e988e889d3041411e807500ee00d44e2834506860d0400087c1022e11b414b834702f602240438037002a004c00b80110066003c00184e907de0fe43fb87f90ece1d54444879f0f861f3c0c782b10646152c29f865f0ca227242398745102a206c3d987410e9a091c423887d0f32) (ReplayFast.packedGroup 6 0x4400b8013002a021c03782ad071e235c0ac808303ba0204463824906aa0db647e836d11cd000e0198011002e004c00a808700de0ab41c788d7020a020c0ac8471000608b4136827105ae02040ee87c7124d000e23881050066004400b8013002a021c03782ad071e235c0ab831b001e05ec080800b02b2000c01b8035010601d400083430876236c2de81dd01020bac137867104a2112427381170f021e0c3a0874510861e5440b85191192021c03a80150026005c008800110aa14fc2b1816908e60c3c19587cd0fa61f543b3875d0ec2219c430883509a61b8437288dd0bee1984327861b12692376498892f0d4e186a46dc38f11ae055c18d817b0202002c3e388c888e3004400b8013002a021c03782ad071e235c01a80750002236c23888e691b70c6c007817b020a00cc0ab81010016232246bc52d13be1f1e45a892c86db0d7c1b6447186da0d7c23888d702291f0e1e983f88f4f110c27e47a38a5610943ec82210ad3003406f84e0857325c430b406f855a02240438037010600540098017002200cc00782b9123a18ac08286490c82191c49c8937126623dc43e85df0f9e17d4473885f10c21d643ae87a110660c2c0ac806f05d6020425ec1dd0ad10c2e281818313ad01be114826702f605640ab80dd001a0924104808100de07741bb892d0ab2063a15cc2ad0006041401b8015002e00cc007830b057223b4114833304e20f0c17d891f0e62246a15cc8f7045209b413882fb12720ae425e852d0ad31cd449644bd9266272c0ab834301ba10ec006824b049a23f449b86f50bbe18b430b89710be90ae619982b90c0111be25e8342861700dc48e810502ba0c2c3e188f68617003c0198011002e004c0418037010e0414156856907de022401a8075002a000413682d706161e8c2f488e711ee21f41c98077139624f419b833301ba0eb40068903049a058c49b85df13ce19dc3338473102e1d143c1811709ce12fc22483430a0614b423747a391ce24cc43e83930c02197c34382b1127a1f1c2b2875d0f46063a2b4c91d04e209bc10288e70e6e0e4c2b488db110a2374281852d13ae24b425f85590f4e134a46ec2711286055a46dc271046223da2b4c9df11de15a40ab42ad806a232c1568910918f0874175880b849209aa3e0c24904cd12f62348467083e12f2156c037055a2472198c2f7101608a41da806f066208244a4436b92c617d2037c2bf0582127403742ad806604144ce836b05ee021c04180150026005c008800f0f82231c31586410c8e24cc49689370bbe17d4430875d10660ab44ef88c902b208740ed826704920202156c087006a01d400a8013002e004400088b50ab213541c18543097e0ab246bc89b0f05231e08282f704e2087446388c98e6e249a463c99d125a22d43dec383073a1ef23e0c033020a0dac46087c0918b218444388329183267432488f7125a24e442e88bd8e5e24f23e0c2f70f8209c21b5c36b117922fe127835c917b00dc48e470d84960d521b5c8e706d62442238c795073202240438075002a004c00b80110002215429f856308e10dae00780330022005c00980150106021c044810502ba0dac38686490c82191c499893711ee24e41cc89ea8e1b00cc082800f0022005c00980150106021c044815d06d61c342f4888505e2267449688f7073222d44ef88bb919a0562386c033020a003c0088017002600540418087011205741b5870c88e311c40b482a9061e1f1c195875d0fa51c36499899d11ee0e64496870d116b156442ac18f0f421d643e8883106561ba426a470d93be05640ed892701021c34178800d044209c21b5c36b11cd1e9e41b818f0eab1d943d3436b86d624cc42a836b0eaa24ca455c8870f8d21761dc89448fb3109430247c585e202023ccc37712891216450885c86db000c0448087006a01d400a8013002200041cc832d0f9a1f443b387590fb21e843e2818f05620aa429f84850ca211cc238881b0e8a1d343c18799022a045c0b486f706d92216138826f040a08ea42ac6490c821f3a423c21f06651f3e18d8939126e21f44f58077070e1ef21b6c31506da0d2a03bc39f0cea159403b82b08eab1d543e1c94f01ba02da237c4d3125a20c42ac846e8eab09b41388337066603741bb800d049a2444182893913d624da1b5c2310c8e180432f836b073e0ac43e3875d0f46063c2b2855f12410dae4e98647046209c416b836b061624f4274c3b906650dae182868712250d0e2348467091a10e2142c39d0abe063a0c1c4bf09a501de0c787c7110e1e8a001c00300ea01dc01a89c506820d0c1a2823d020a02240438037010600540098017002200cc0078183050a004c00a8087011201d403b8035138a0d141a183410ca608f401b801700660dac48e84e90c56190449b85df0bea21743aa87f907f20df41cb87bd92061ede37f893c8e9f16bc27d44e984da1f04473436b806e24740098015010e022403a8077006a27141a283430682194c11e80330e9e00cc11e8013002a021c044807500ee00d44e2834506860d0432984e904d90a1600780330022005c0098015010600d401b80870112041411e807500ee27141a283430682000c0c187bd050a230445d88bf05ee1edc46283290fa61d74430836b04dd1eee1ce86cb8aca1c3a1b5c62b0c8217d42ef88c6850b00cc00880170026))) (q (ReplayFast.packedGroup 6 0x164a508c04d0145283e35986810db128362d7852109f5282e08f84fa8c0708b43014a09881202e426a4a07897e13420b2c35906ae04840b24a05849e0d5a501c6db0dba126432c847a9403151427c49ff8926123c23149fd809e056a3e2c3030f891976390865d06ae094c36149fb8096028a4f7c9ef0bed27e632289f78cfa18024fac4bf09e127ce12886c10c45165632185fe8b1f165423a858e93e30c1420249ef881211aa4f6c2330c0127ae10e828b057d27a6183804d04dd2796187838506551666262859909d91cfe44c873f0009201644a880493c3043c09f49df809e09ba4eec6b70c41276618680c91399275617b83fe93a7025c010814b00a1274619389a109a1207e40f8472939b0c9c4d2813a9397144c06889c886730ea419c49c98286271e4d28326938b0c3c1bc8326936b0c341a749a3897e141c20784d3118a17ba233c04f08cd26763188411132e185c30982410d4e256a4cbc5e50bce256a4c0c55709a125b61b183d3062a0fe44b6879092f30c3445f49778216041c4b24971861a0ca24a4c38512f1250e1b2832c9227103c489493b8dd213423b0c70f0ec213423c8c10f0dee0d3217ec43d0c2d0bb617e82ed01011e3644b878c8ecb1d943c847738ee601e249ac9a5028524be24686dc924b10f42ef86128373177424684dc82f306e40bc492389561b72148c2d505212486248848f0e29247e24b8606923718dc3004919841a0cda40cc81908e52456333895a905f268c41749138bbe17ba444c5df097e1bcc2698981105a22b4444490f824a13f22dfc5bf0279243620786330bf1235e05a88d69217035c47fc55911fd24262fa86e509a523fe28888fe920f165c2e24901881e060a47fc40f09ad23e6116860091eb04f4479c10506b123c6323860091db18ec30048eb82520d6a472c0d109a5238e1e3871491c304941ac48df860a1b7246ec24b06ad236e2158606903721243a6c4730e9a206a104c2db04120a5246bc1b702f11e3e42c878e906b18ec41a48c983ba265a463c79509261e8a460c0d1065920e64568838917f0e6c19248bb83da22d6181840490fb0e8419947f38eee22043f94867836a027404048618856137231cc4250c72181242fc233085e181242ac5a90ba9210e2d484f8906b0884300483185e6020240bc67d0bfd205607784e08fa3192436e47cf883e1372184c30905ea02023e1c09d05b202023a0c741102a11ca3dec30f06f20c923d2c34d06960444121824112c91e8644d87428f33112432084448f2b1c5433f868d0f3d022e22b808b08a91e0611e8253126e177c37686148ecf1aec17986da8ec3228c3acc8971061183e37883e7069900d621285fe800700d400188ca87eb205c23943318ec21e92185c3790f85062e10e826680ef19241aa401385d60202001c003020a02240438037010600540098017002200cc007830b10860414307891d11aa0c6c43e89110662230442e88e7127a159403b818b12661e84118875904e220c417883f51175183e48e810511aa0c6c43e879903121e843ac883107ea05640ab80dd0c1e077439bc92d0e661cb4386c93d0ce31be449f460f929e003418d80810492183c13682670c92190417587cf11cd0fd6281852d09ae1564496430b806e24740078033002e004c00a8083006e1c340bd8737020a23dc0bd86710c921d9c29589df061620d43b087d50f020fd43ca4781865a0d7c3c0470d800604140438037010600540098017002200cc007891d11aa23dc3de88d503121e843ac87d111aa23dc46b815910aa0cac186870c90ab23dc46a8927065622d4186892d11fa077445f80808e1b132c464870d11f9000e01a8003119501d60708334800701d4001810500662354421c0e902a2078c0f28911125a25141e287c78e6624f23d1c6fb0f3f1bf423d475d896214b42ee4075800600dc01a8033001e01d44658737820a247446a891103c626740a8892d01b6003439b8939060a19240fb47378e5e24f41df8400840b1ca449f41f784de08141384165849e020203ac03700ea247208ac9a109a501d601a88cb0006041400a801700661cdc31586410c8e24dc49988d511ee177c2fa88610eba1f4c03a81150a5603ac0ab4075800600d403a801500260004196832906f20c340fb81648e6f000c08280830066003c39b879f0a561d9c46a479f8e6e000c0828083002a004c00b8033001e04543cac8d511ee249c3b3830b106a1d843ea8329061a1e061ac88fc8ecf055c0ac80db03aa0034040824905e609ba3a2c2fb045a09c239bc003020a00cc338c8d512721cd4496852d03ca0562330c9a106550456001803500ea00540098017000223dc4a081150f061d143ca816702ca150c29f830f06f20cac3ea8859124e20d426a464f84461e72238c8a10f3d000e01a8003119511be347871486db1a1c300435585f61a3c36e42ad8baa17740da81f4854308a417d827080df094c1364003806e2474156806f071e021c01a8075002a004c00b80110002000c31586410c8e24dc49985df0bea217c43087590eba1e843e9818f065614fc186830f02d207de1508114800700cc008801700260054043806f055a0e3c46b800f00061e8c1f7817b020a020c0ac873706aa07dc0da846f0e1a0db2237c21d04da09c412682fb08de13ec2244355801e00cc08280030e6e) (q (ReplayFast.packedGroup 6 0x10e256ec56514c10266134809904d9230e06b80c911852b6e119822100192b6628d857d11d11a0e341893095af1a3433f847a923f127448f4ad5870e0dc239cc5270e711dee1e0877a95a7134c37285ee95a308f413345e38bc2178a567c73f1002106a566c15b0366055a565c25306ad2b26109874883cf0b1c15f86810529075e0f381d6958f1ac43104ac5860a09a2561c6b10c452b0608d815083af075c04048f98d1623e255fc63713b92af636c8721096e16cc0404abb8c921b6a55cc64914052ade0268464956b14340a04ab3837e101250bc02300a1269e284810f061a03444d38898907b212c2d3482992d625bc1a78617020a10ec27e46e78dea043c287843d0dce13c437486e5069e285c30b46e78dea210441e87e310520d3c3738616956316bc27c4aaf869e2ab637484f095571bd4087843d13e92aa605f80cf0e852a9e414883292870d9406481c9126a250a552c1b306b12a8e010802b04d92a862a584dc953f18c421e8458953b03c419b4a9b881217ba54cca7d09e52a5e05c84e0937f26fc42741bb89fa13e40dd8a95816604b2549c43d0c311e76114879c8267056c0598132952312fc2764a8f8dca184a40ac4271029271e36e86d505b21b12081c9c7027903fe07f800702052a361a789bd027d2a2e41587d49513034443a4a87918a133a542c1b50b752a0e0e484d1105f20bc09e4a818e8e1f3253fc1cb0279231e34388c70bfd29f6415886e94f719141b649819042228a1bfc513130108d61bf823493030c340688361130226841934a798dc212fc26186170e86202421f401d819a29c40a1878b12aa257c194801d11c929de10d832894e3005400b8a7094cb1e4453287f490630c1c4184a7580722592539c30d07ba0d321d4c22907520cca538c115065129be0d9812c946b12c42354a1790521f7a474c4dd09be00b421a48d98af612b42ee48d18bae17742d98a34912b138424984de895f1314263895a86030c042578a16846b0ddc1c88395072e23a446c88d1066608d4111889494db0bfc1da840694d717bc37284ce81570dc40558a6986de0dc432881670f36207a533c3b50801299641587e0919f22544674a6382521e9a0c1c509030529862848a0694bf057c0e0818c94bb0f941f1875e94b7228c3ac84d694b3228c3ac84ce94af130c269487f80560032356c87f0d5929562f085ee949f0c540858a4e90371b9430b45e39032178c3a4456b903615aa0d4c1a906e1294e01d814294a316bc2ec4a4f87ca0d32456c8ad12631a4c23d48ad915a24c2526c4b10bb1292e18788989493120c26b4a4787ea2126268848109a515b63a688490ad92916260853b09a1290e06889c48f4312fc26187a10231287e50f81d2948308d419d454d8982153426845958842165251fc6ef125128f643285f49477041409f4a39816604ba51bc8390f1127a616c86c29373103c2fa45bf821e12fc28987cd0faa20e43c7897b0fea16fc268499d877a11ba2cfc86d0651166e2cd859f13751dd613c85e70ee902c62618107016122b6346847a9143130c268489b84f20dba070c0f301c2003244cc0d1064d225e336890c912b01d40064893820a183a448c27d12b5223e38a86fb0dfa1a6423d488d84ea2592445c41109ad221e3f0882b09e1024602b84a501212206378834a90f712dc2ee4879896e1b7243bc70708f521d6186884f064e21b64aa87da86230c44189874890b3126424a84e2909f0c341a6483f861a0d2a403c6f513391fd637b89b88f371fd43cd4473909e11ca03cc84f00f1001644080049007220440344c9912a13223dac8950f691e1644a878487eb226c1fa474391361d0a3ffc89b10051d8e44c87628f6322643d8479391321e4a101c7ff0405007e3ff801e9043225c4104757912e1d5a408c89710212076450881c8f5722843d5477191421dc23f5c8a10fd5024642c80908e9721643a5482b90b220fa409c85910251de644387788eb7221c3ad4829910e21b23d7c8ad0f5d1dd64568774816322b405846eb911e1baa413c8910dd5208e44986ea90432234375481d91161baa32bc8790cad1ebe43a86568f5b21ec32b47ab90ee195a264c82709911dfe41584c88efb20a4264448b9042122a3bcc823091511ce40e847284071ebc10147758f56080a3b8c7ad040502c63bf80b081231df404840798ef201e23b1c77100f11d7e3ba8078803f1d8c00f47578eae007a3adc75b003d1d2e3af801e800b1d2c002499d881626723d2c6f30f49259e1c3896693b30d844ec49b98a1226e20dcc57b03710c2e1af830a931b19244f446038c76180a307c3150c1d1d16322874485b70b6c4c64a3589660202519c5af0bad18862218620937312fc08784ee8eef1ddc03c47a1800a1e843c145a58b4a11cc4dc884a8e871d0c0024a318086099a3f8c7ff0fe11fa645687e880270be40094a2f8dce17c2516c12906b126562d784b10a4217523a3c8ad13290bbe18082ef010101ce0b380050e8e1e5a013c04b13f6056c24d802700e528ae0958358927724ec1934a298932126c1624a27940a1972512c48f09321b62511c68b0c11288632286dc943f01e43b888990f51287634586029437048c2d884fe8fe7110c27f43ed87da1fcc03c477791021dda50cc20d04d5285e34886d8942b18f435b86da942706fc201459382f6) (ReplayFast.packedGroup 6 0x2f3449e8b3f124e22643ea895912f6228c5998731123a24e42908649096217542a5870f0cbe19d436e8b9d85f6239a59fcbdd179a2edc49b86f511fa24445dd8b8b127e2f3c2d784cb0a362e7427d8ba302561aec32484b101022cfc2b785d497472f4c49e4b9f976e24445dd8b8b127e2f3c2d78bd10dc62f3449e8bdd1746249c06888990faa25644bd88a317be24e435986bb17c2247428a8b831752152c46a8951173e17625f0c6450dc2148425885d50a96135438784090cbe182451a82610db92f7e4888bcd17b52e8e5e784cb0a362e744a387310af615bc5d1893897bb2edc5dd8b8b127e2f745e74bab8a422eaa5edc73112792f5635b8bda976f2e2c49f89110df224f45ea8bb711fa1bdc5c5893f177624a45eec5af0e412f6e31f86228f3318a43cc862297b318fc35b862697af02e42724bb7976e2f34488893d17ae094c3988b9512712f5e31f8bd297ab1adc5e9c73112712ed65d78bb4966b038c59a4bd1979a24441c8893c979b2e2c33847358e6a24e25ddcbcd179e2eec5db831b125a24dc37a88fd11ba1be45e58305080a0ffc38287010e060d645028b2d15de0f4414a847b0252024c348800d04560b0a5e7c9290de624da5e6cbbb176e24b437c8bcb060a18fc35b8b5b17812f2e5e3893c97930e145444bc78e5e24e25e2c9290dee2f0e56588fc8903120422a4bbb922224b43998bba97831c04381847a977f1c0c5decba70c092eee5db86f912792ee639a8910976f2e2c49f4bb58a362ece5d384dc976328ec2804baf8af611ea5d4c6e10dc62ea25d6c5210bb52eae2218ab0975315941ce89d0974f10ac23d4ba5877e23525d1c6b308f52e8605980fa973f1c0c256847a973b249c49b84470de62e6e49485af0a3613e25ccc63d13b9109e21384e491a325444684b9792f62cca5cac6b70c452cce28a8b3297271c8c49c4b918e4a24f25c7c72d12592e36393893c97171bc447e86ed17132b2c49b4b8789ba00b426f4b858e5a24425c1c6e10a2a22825c0c09b014209ba5bfc54508f52df628e894696f716042b88b798df611ea5bbc515123904663c2811896db0f145b64b75817a03343a84b73821e290a5b8c05104cd2dbe21e84ec96db03a419a4b6b846229ea5b4c26102b52d9e08e835a96cb16141d9871496c708a419d4881862a220215cc5df087a0ae44894b618c8a08c456249a5839225b234ec7eb0fb50d46110821d0d390d26186835f06490b160d6813c85170d44371834882db269409e406b875e0a2c03582c502da0dd239fc73f0ed127ae06888ca80d71c240358876858b004c4f542bf858a0afc32f820d0be1236e49989390cd624f2112c2250d2e236a5aec68516b92d7e186879096bb1a5c23d488187ce2202450c0d109a102fe05f88a096b71b6c24886d696b3111c2804b578c7e1b125aac17303412d4e2ab84d696a30c142014b138cea2c4a4f2c9e5169f25f438749bd937a0d325a1c3d315131c144814a738de229ca340c6910d0211ea541c0cb150504de379813694870d8454446a386ca290a058c0bf01611a6e34d84770d4529e63728a7890271bcc40941378a1e04da4dfc361137d29c606c8a708b3f0d842cf494386be2d0a47cc63711f1073e1c789428123073c04849a786c2269a555c50715551dd618c877481630c5c0584a3185f228c2489c62f12252bee3238afa95eb191c57a43538de20d4a2cac6890b292b1e31e8ac6969b14b451a459f861a03442cf834e90471e443f18822950715945414aa78bbe12fc21e8507081e185c55384d29027141c21e84bf0bbe18bc20785f510b6218c41c881312f613c422b84d3020a00cc05c815696971d1c42d4b4981da2d1e1178336968b216c2fa4b4386f20f4c43a4a7f821e143453f41038826086c2fa40f38a1e040a03ac075108e03cc0064b41891a12ea59fc4b70bb6175404e8a02967b177c31785f09677140c28b850b1196243c4944a8f8c6210f441c896f151e13c259cc37707360ff619183fc966f094c5974b19809a010c2238b1900192cd607a800c96670344598c40f09a528c61158a3088b7140422d84fa965f18ec3124b2d94560202595c09900a209b2594c3bf0b1a1c52593c2170cda2baa4eac3bd13a92c961818b23808609c2590c2c705860e8c14a4b1f91ee0d8447e4aed841a2bb258ec24d0c452c6e13e87ae963304a428049b98c5e177c4dc42fd8c5e177c17e4b1780420cda1a0c3410c2d2c56206841312b504de21e840f0c5e177c30b886910de257c4158183026e27d250bca1704d12c4e2078a6a8ee30c542ef86f5048209e410886170ee221a2588c4f1104f20ac4134b0f8d4e09f432b4b0d897e15940658760961717342e580a2961320ac4314b078422256a535c70f11461d644ed8a6a960b0e6c10b832a960716242bb847a9603138426f8493086924662fa80b912312bfe17c804315fb08ac138481b903613c257dc0490852119257cc25306b504be1078748816b02d40974af78366101257ac04915e708cc13840f381e608bc19d436d84620db2578c495087126ce4d984de95df0d5c202824f03ad2bb63358aeb8bbe18b42f84ae98cbe1b721a9c31507ce0d4a573c04f04e12b960268270836f0eb41dc890307b22442097c1b7025d2b8e0668039028509fe40c827f0ebd2b8628d89b6945f28bc1954adf804a)))) (q (q (ReplayFast.packedGroup 6 0x841aa8bef11090c7649b8b8f0e561c9c49e824511ee232c38b84cb08962fc42238657121e0c7449446578bbe232c5c785030a4624a421e8901105a0d9e41c896f119e1c643094245867a24e4465831b16f60eb448183670fce1f944e1824504ab09545e6424591c224a425f894b11ce2db446a833d0e2e132c49b8a7d08962fc4283899b1266177c2078245066e083454385f50ac615444ed874104fa199c3558656848b177c283843d017228cc48086bd03f220b4122896f05a2184a12aca3304aa0d5a5bdcb7b0f29306e027852d04a209344648a3302b50a4e60d82510d720bcc17086d70cfe0a4a60dc8c902b60554025811b0101306619b8c178c7e25141e183ad14660934105826915860a421d4c50707512b0631f89570c4e094412d88c9158202021d4c377017228cc480824d04160ea44164b4d85e6253c1344af1809e14b432484b10cf62d342248c17045e2bc421c8477138d305e324804f0a5a09b413882d71062232460ac12302b1304e20785df116622bc3f8829f890a0dbc489829f0be90d0625f85070681301e2818523125212fc1a0494d8c7e25344f9804500192fc649b844b0c5618bc318893312722dbe3438aa713da10cc23b84ad138d2a9e32286870bfd0c76283840f10260c8418e888892970f0c327894a8cf7192433d4a7d923a24e4296804f0c922fc44a78bef04e1266e4cd8938919f12fc2838b6e8d7b18bc55346198a0e10f44fa8a7d0c310086010802d14690ea613986bc844f089c3004397805210ca070c0e111a908d61bb8395072e301c11a833300560ea442388ce94531a2c36e449b825213ea16ec6490da9081e514849b144a0b741034a3793ea28dc09f4c11847a303e019826a981b130c3a34b558af22d52605c41509ad2fee1898bfa96230dac1a44341887a18bc2ef881d162221a41a04c0981ba0cda3bfc7510efd301e1bb833486a708f41a9436d8c7e0db2566c157020a0d4a53bc26f04da20c41978acc83f707ec123411581b2106408a8a76980b036420c8a771342135a5fdc0c517f529de06c8a76829b053419b4a57818a295a50cc2e3143105ce1d98172885310a43044c03841a2baa600c4bf0986045a5ffc3c708dd29060768a4097fb048c27f4bfb898627425fcc227047200325fbc0d70ff92f7e014843482e705cc5ef4bf58a0a249a5f9c62f1239266e118864513360cda5f8c0dd023a055a5f7cbd1106101be31d8adb00dd2fb64f684330bfd2fa63248be897d703bc0064be3861e2f8a54cc2fd0a1610f454c4be9896a11a2053c4c7014e13c25f3c21d0026099a5f2c24f04cd2e165c2892c83c306dc49e41d583aa0782543c5df081e2a1c2fa4be395021ef249dc95512be24ea5f0c6870c8618025efc579033d2f36129835b023a253c19b4a078ab2035c5034a3f838607343af4a3381ba03b400641a9925a2444396893e815706a4055498b866e08bc580487f908e0cd443f83328047008c0178464916b039407c800c8ddf28fc49f45b788ae022c01e445589421152096c12d119616dc5e789370dea238447e45b7825a232c4c586ef127a22d449f85b703e2076c466892d0d821c04381847b0e5e24e4184863f16b516de45a893f0dde24f409688cb13162f345198523125a1cbc2db4a33979a22d449f898b146616de49c86b70b6e1012519cbcd116a24fc380870308f62f7c49685af1466123c2ed4bdf8dde22f22dbc3090b6e1c825eec1230f892f3609688cb131624a437b8bcd11f92f4609083588ddf1be43774bcd880a2be409087c48ddf04b446586ef127d2f26022815a976b00cc05c8150916b04b446586ef8de223f437788b4919b07b44664b8389c20094580498b970623f437b89290dea24dc488898b176a24b437c893d17a62f162d78ba2976b24445da87c692a718fc4a946818d02239a5ddc73312212ede344867d08f52ed637c898a9757108430241e183c202025c1c98b170624425d4c73312592e7e07380db001907be0f7892c970704b446588e1025a232c5e786f9127a2e0c090816500962f4c4a6c83112992e0e57c8bce831728c417c818b00192cfe05086d696731a543034a518e062e9a4f9c2550c490106020815a9317262c49f86f111f9262e096893f11961bb43778937116b24a4371c253024a0d7236fc52312591af63f4836e825b0c6c0968365163e244436f8bcf0d7a04b4496831b163e2e2c49f83651222237436f8bcf0dc22f345e58305080a0ffc38287010e0628145968aef052a0f4423d809304561a4416146e1945a003236fc12d06362b2c58f412d967e2eec0968bcf126e1bd447e86bd940a2cb44c588b4825b2cfc5dd8b8b127e1b84371812d124e03445e28bab123a145435e8933166620dc3eb88990ce224f459c8ba903d6235235ec12d124e2eec5c5893f167e2f142d78bab123a145437086e30c7627cc4c58bcd127a2ce444c87d512f62e0c472854b0812294439086bd0e0611ec24885fe825b2cfc5dd8b8b127e04d43718bc50df216bc28d893d09f22f24221891d173e2b2c36f88d501920c9c0968ba38d6e1c82096c933127a24e446d863302591b7e28d81eb0afe28ca096c5af0a3613ec36f87d312b2258445185ef0e1e10242a584e5146602cc0ef812c973f1c043818bb4967f2eec5c58bb7127e2f3c2d78bd10dc21b8c4888b9f1266) (q (ReplayFast.packedGroup 6 0x1c5c1f781a90a0614b4291891d12522fc4207843d044a2034416885b08ae022c52b81030bea00f4109873e844b10f42ef812d06cd05ce3de832d120602e406b88d503ca2d940b98ad683ff089423d41cd8e0e1c245d9404181de01020a6c31b029a1c5c1f788cb124e03c40d485290e4e26dc49e41c3809e011458041a581da08e419b414d8e2e053437686f111961bbc49b86e311f905364f288f7082e24dc393893d171e1cac49c8b7b0786239c1d68903078a23541bb88cb02d618fc12a88fd062a053417182e707ee0b940e187ed0fba183c4408105047a09a4137832f129e012c0e681a50226020449486b90a461b6c50585cf02a907363bb80790f0e1ee40e641c3862a0dbc1b8827904fa0a6c0b0815f02c601e43af89bb0f721d242b1824501aa1f6c238818e829b2e3c395893916f60eb448188cb126e095447e831506da24cc31f83c311ce0f1446a837702d6000c3f687ef0fd21fac3ee88ab0fee22bc307888107f2041411e81bf038607fc13a823f05a21c740a680a50222253c4948523182e05520a6c10506ee232c123820d043209b43a1804f029a1e0c48e81550752045a123c2a90556016c02c86670e921d0c40c8783052507fe0e18a3f0f0a1ed40e6cc01048e07fc4104003862a0dbc1b8827504f209f40b0815f02c6000c1fc81cd147e05fc4dd87b50e9219dc1228219056222ac3ef4003862a0dbc13c82750fee1fec4b5860f048a1ecc3dc874300f2035402c82190832000c3ab44178c161c9c49e8b8f0e5624e45bd83c311ce0eb448183c511aa0ddc465816b0e2e132c48c88fd062a2dac5788933123a177c317840f02461f6c30788810486090420b87ed13b620842fa89130982130c10c86771229105e09187f902d60dbc1b8816102be279c1fc81cd147e105c10c874893cf177c173829d0eee244c3c3885b18021d1a48cc60b0e4e24f43958939171e1c5c26588e114fa2dac4948bf11266141c21e85df081e1c644af848512320a9a38cc8691076184c38c8a90882f177c1b7837104ea09e413e816102c605fc3b987431376105c33b89e6940f19cc2f749e587b2240c375c6eb171926f61b189bd0b41270e1e28074848b0c541228880937f035c1c787fc81fb097407e401f818e007a4d2c62f150d0ae637982b89047198c58745058a0a281a091c62f0245104e37b882281fb094c07e401f8826007a4cdc12d17c518663798618929b1bcc54c42b98c5e0ae24a1c6f3151d240609689be90eb04b443a41e1875e0782471c6f716e50df61be89a4919f04b44a146bd8de61af22cfc12d0b3d231e1c289e4909f04b452143b387662d5241fc6f3119d20562958814809b01345f442fd8de60bf2419c35f14e520be096884e8fcf04b441f47e58a46286a3dbc3b516c51ea624b8bde8627031418983268f0304ac04046eb8e161eda2d0c1c9019604f2034c0690019119628387fd134224021aec5150392032c41789008683059c3c987a8863b0c3444c42a78a0e240214fc58511c50a4e2d08116848b0dbc0fe824683c305bc0cf85730b0621da0b5cb8f01b60d941b188f711fa2e340b5891d02ee00b656584b10c921c5c016833706ae03f61278259037900b65bd83c5099604d401681e101f906f636d86dd0cfe1b12016c02d037907860598358837b12c4324804900421194290844882ef1cac49c416b81b60d9447b836311fa2e343858b8f0e5624e45b58b7b12660ddc0f083c5075a235448181c91596032c20785150f3a239c38b84cb126e2fc42ef801f02d60d5a00fc059043200e400f8a3c82d7103c11e816b0bbe05dc4168837106625bc3aa89610f02244c2fa86ab0cee0a9c0c781890aa205844ad4177881e08f40b584d709a6158c2a886e90986048c3a88869103e1aac3c0416b8bbe08443ba8b44828f19244188125049e09a209bc12702d602da092c64910622b94040411b91ba1b8206ec92906ae08f409b40db971e1cac465893901b623f44a0894501ba18fc08d891d0a5a013c60d8a768237036c395893901ba18fc5c78727127a23f44a088cb128a0eb41e1844b024a046c60c821f0526253a08dc63f11fa25044a28523088a0cdc4a78ac10c4a1ae4464863f04b2096c0a8811b01021c4443c412591fa25044a2832f182d03765c78727127a1cac49c80db11fa25045b588cb0e2e132c06e8af11239037606e893701b623f4393893d1282232c4a283ad12060c545b68b8f0e5624e4225844716d624cc1a08c071252286c19b894f1416047c2d48175016d048e20785df0fd60a7a06ec93701b623f4393893d1282232c4a283ad12060c541e1871716da2e3c395893909960374519832f14f624cc578891d088e0d046038929108605dc09182f30492099c0a384fc8247232409281230b6206f2092c8c91062020425b80270bb9036e56580da8243094c1ae8125023a0484222894c81b72e3c3958727127a24e446587170996036c0ab891d048a24cc3228b6e82af14b4027867b02ae04942244245926e177c5c7872b0e4e24f412288f70996232c38b844b17e2103c18e844706420c7c2fa89610dd624a4291890e8dd712fc37540db87de2e3c3958727127a091449c88cb0fca19144638aa714f600bc1168221001a036c37f83c88fcb02e45c7872b0e4e24f41228939119624cc18e891d0a5a013c32484b10caf) (ReplayFast.packedGroup 6 0x152c26b882d106e1fa43aa896702ef0c6444d4123978624da001c0cb081e14540e483f90fee1fe43fd87e912be1e3426985a102861ba401c837102460dbc0af800304f21e820b5c933124e0b8c1d689030786239c1e281b706ee1c5c37d86fd0e2211ec25686dd0db218ac31f86a5126e1b1403e807f03ea0ab42ec859709ee1c741ac8c13062a23f20abcb8d01fa00841b188fd0132249c2be851b11ba053207ecb8d0e5a24b41688b8d01fa055c47386950e5624e40b5857d0df61bf423d8ba7095a181c15d849e82af055c3758b8d01fa008409a871707de0a5c1e485850e5624e434386fb0dfa11ec25681770a66175454285dc82ef2e9c24f819709c505ae0ab88f70dd6240c07e891d004224a42878b8d124e1cac25f86a301a224e43ea8aa712f6261a0abcb8d01fa1cac5b5893881fb2e3c5c682d1171a008448e8929126603f447b86eb12060f641b287170dde1cac49c815705f61a3c1e388d50df61bf4064847b138a12b43e683550db225bc315863f126e1a944924157923a24a449988f712060c3c1bc8365088a239c10b87bd0f9a25ac3f4879106de23f413e827902ae24dc31f82530c49055e10b87bd0fa625842ef862f167a266c0818677095d03f65c78b8d123a0084494850f0e2e0b6448183d902d615f40bb8b7b053e0ddc1e288e711aa072407e88fd06c60c54087896d0f220b9417387dd0fc21fb43c7836f06e2050409e827902be02a453a40fd8afa03e419b84e3045e10d425680fd06ad03e607c80e502ad05ae5c68933123a0084494850f0e2e1bbc493872b02d624e45bd83c511aa032c1ae82a7020a043c4af88fd15f224dc5f885df087a1c6216ccb8d075a0b465bd8176856f0724064890085531bec37e8bb2853f0f0c237429b8192078649a832c80d71a24304406980d60ebc0d181e100d10a4e33c8669103d0266395893900421c5c1b2816b11ee1bb4377893715f2094c31f809902522d3204ccaf904a618fc0948781129e0262143c6890bfd09ce2f2861284ab255c040421d821e25ac41c821c848f032443a41218242137a122c7a909c908765568790829b2e1c4d94121970e03be071800c81b714ec26284ec80431c5c1f7814d11ee232c0d4802101b61cac49c8b8d024224cc0778217096201de03b88e681df14a44db81ff01de15f410688f71266085c37d86fd11ce137423d82fb0372087414388c8847315bc5d7421d8f5210d424a82c283ff037c5f541738c8e1f6206dc8cb0e2e0fbc0d480210a522e342be899f01b605cc0a9804f001a1cac49c873903ba07fa06dc8cb00421c5c1f781a901b62e320b9c14d11ee05cc47e830d07ba232c010871707de06a45c6857d0a52267c3958939136e08945bd80eb01de0d2437f8711001a1f3426e8903079208743f487a905f60dbc13982c282431bfc09041ff8c9220c40fb40db8afa14a44cf80db001a088453d817682e72e3401088cb0e2e0fbc0d4857d0a52267c4db80ef02af2374006415381de109a090c57d0a52267c06d800d136e2dec07583c90df61bf40ff40db885e03bc272408b805e0032010c72b12720084393893d0116083453d408b8e4e24f401089270e5624e40a688f7025a1c5c1f788cb03521a1c5bd822501b616f40b987cd0faa26b4198897b0116112c296864309622f842ff86dd0daa102416c82b70d4a2324473875d0bb6152c2c2859711aa035c26a84d7097e1c7428c83f307c20f7c422818f00ae1d4a045c727127a008439589390e2e0fbc46581a90d0e191453d8aa713da10cc23b84ad0dba1b544e3825901162cbc291844480431cac49c871707de232c0d48021126e18fc5c681210a5a12c404586d50db62b5c418857103ba1d72090c14d11ee04b438b83ef119606a4493872b12722e341128021126e18fc49980db123a048447e8153042e239c347835512a612dc25686b10d72020423d88c90ae216b438a85d7078e148c46a892901ae11920a9c8cb029a23dc096871707de06a4493872b1272008409088fd07ba2e3411289370c7e036c0b987cd12d626b43f3823d02a62b0c31186a50d72022c38e88c9095a165c23d85710bad054e0a688f7025a249c06d88cb0e2e0fbc0d4872b1272008409088fd07ba2e3411281730f9a25ac3f3823d126e18fc29184450c490486090893681171ac435c88c912ba1772010c933124e1cac49c814d11ee04b406d871707de232c0d4860b0bbe1c9c49e808b11fa089411c8157009e19242588a3506aa1024473821706921f343e9896b12c220cc2fb81050cbe1b544e384770d6a10e4464802102a5055e38b814d11ee232c096892701b61cac49c860b0bbe08e41f781a9044a24742238bf1081e055c5888929042e1f9447388310d1e09143e687fd01ae0a7c46a42458e5624e4347814d11ee04b438b83ef03520f744b589ad1066041427f85970e3a13fc2d486a50db212b45bc423f87621c5211cc3ef03520894493852d0a4624744948bf102ad08961bc838d071e240c47388d50d1e2d920abc40f1622119410b80d711ce2354347829e81171cac49c814d0e2e0fbc46581a90e4e24f4499860b0116089402786490962195c0ab42258116232c305814d124e23dc38b83ef035224742238bf1081e243c49488130a0e10f4112821b0426203441685b714ae1cfa045c8cb0bbe182c0a6892711ee))) (q (ReplayFast.packedGroup 6 0xf242848109038a04340b68310821323dc09680d10792142425f85bd000624dc48e843d02120c463518a8882131f343ea883912f620fc4fa8183109229142d381090822265c42683110e8d080601d8039004106be0d785a683571bdc28484bf021e0c541a68a6508261f6c3f5895f06de08041b8406580ea06ac032893c878317dc20c807280cb1ccc4968bd311aa0eac3638064835724f414a800311aa23f41d583c11206239c18a8733079212fc2848a650f221f6c3f5895f06de0dc413e82790a8206ac1e142dd895a1a4416e43c98e660b4449640e192a225cc07083c78ae60f16380847a840315040d5865504020f0e2d3884b1552291a1d9c64912ad0ebe52685330bad01d603a88d485a31cc416843ad8a2624b21d4cba912790e5e001893e871f1f543c788f4852b0d9c14a436d898213421b3c0030ce10a5614a893c86bb017c16143558df21c144824295800624fc5d48355052a0d9406883f30e0a240c35187d50f1e0d7428488f486bb0a5438289030d461f54198878f061e0f5c1ea83f30e620e44068836506aa24e449482d10b5e15940c787210d761adc05a81050f0204f44e680830a2a00444c942d18e021c0c49c892911aa0b4423d42c5834e0b1214ac29511ed0d5654483d311f90cbe23d847d13750c06068831d0a120bbe087816c85cb1f3441c87f4852b000c14a893e85bb16cc38f82d985de1b62168c5af024f12b42c18126852b0fc439887330542240c1e988fd125a019638087030e160fbc46e8061140a0d644948105097e14245418064824f1c842ec86bb12a103864a8858312e502d62d78a0d16b1019623d892901c212fc19b80b5024e253a030c9390e061c0423d88dd140a0a541ac8acb0b5e28ac3c0812900ca046c3908831129e21fc0bd806105a20f3c36682c280cb0d6450288dd0e021c0c2d78a2b0f0211ec58c893911aa20c425b81e900ca028a05ac081026a041405a8a39150623544a8858300ca0672168c11b165a08bc59142bb90622842150c003044d0a7e1b188fc847f0eac46a42278e0a24fa112c5e30be9073e24b8396836f0c3c54089488327036410a832c80ef1d24188820f117d01ae210806a805b192402782a080430d2c1a68243048225da001cb8f171a008400185270afa1f3c3d1402180061cac49c8021171a16543d14021924e1cac49c8b8d0006008401688fd06c60f745c784b1032623542c281b711ee01dc11288e3069224a44ac85210ff617742ea81bf0b520fe456b823e836f0f145bd41938e5624e400188fd0de22e3c2588b8d07ba00841b1817b0392032c0c988f700ee0c3411283490ca602643e6896b069608f4258813507de08fc56b898d0ae20ab20c9c02103921cac49c80030de22e3c2588b8d07ba0d8c5bd8377075a0f0c48188e7062a02641138a651252064c11f83f90fee26b438e86a505b9064e56b871310a902662818521137a043c494402d924e1cac49c8b8d0006008404c81b713ca00b447b812d171e0894258807711821f344ac89ad0ff6064c46a85850bba17540df859707f20b8c32486db0d4a1c720c9c021124e00b447b8099171a2e3c3958939044a000c2588077118225643fd87d312c21f543c780d113ca06dc49981c907f2073c4948193126e0a7c09d8105096208fc56b85a909f50a7e2ef8033047e197c32489ee839f008428481ce805b2e3c0168926844f0ddc25881c90b2e089c2ea87f90e260fe411fc2e30fa1089e4af84710b7a032c2cb85d50a9616042b88a6114be06340c7847b02c6016c32685a4836f249c04c89330e5624e45c680030896008438b85030e5a24b4258852112521bbc25f89e5005a23dc03b80d1044a23043e687d50fa625643f488390f1e25ec45587fb11422394424854b0832073c46a8bff11ce06dc0df83f7149a165c2778109044e240c187899b06e214fc2f1422796ca197c56b82b100a60eca0dbc1e1027a0fe408681b6839f12fc01088c10faa25ec47284191142152c068884912b21fec3c7872b12722e34001844b0392073c2d0855107f2042408685e31336240c0db88e70d1e08fa0dbc08905ca264a016c72b1272000c5c6802d004101de47b8933042e01da0cbc22717f210a400641938886298c31e89f308c611a4006842315bd05ae06487fc82af137407ec41f08f50136258804d0559000e5c78b8d05a22e3c07e8157171a15f428d82a9171a055c07e8ae1017215f428d84dd000623dc3758903061e0f641bb802106ca04b409a83ef15b21cac2468939064e175446c87cd0b2e16c40c981f5135a1c741e486a50601055e1bb8021000623dc1b2891d171a0fbc4938b850e56145406889390dd6240c1ec830f0d461f343ea87d312b21fa44bd89610ff60dc41b7815711ce0f1c46a81c902be27241fc803b05961f220abc9030b7a23dc49380d1123a1454385829704fa0f240bd815712662a9c53d8409005e239426b8433098211f42b6415781a2145410b840f1666135c37284c10bee19dc2b64003971e000c1688b8c80072e34395893916d61cac49c8021171a0f1407e81350e2e0fbc001857d0a362b8456c84dd11b20cbc23b84ad092a274c156807d060e09c45ab86d88007008448e8b8d036e0eb448183c311ce0f1446a81c91266055c395893906ee03f409a83ef124e145420780cb00060b941738b8b02d6) (q (ReplayFast.packedGroup 6 0x143c04e8001124e02bc0e482290d8e043c14b862b0c7e24dc373843d0486090400e8789027a050405c80c7017600ec19c874912061f2c174837c81bb000449382290e061c045ae8ba70c0d02be114877b11a9027637c893d04aa02bc4738001124e02741f7826111ee1ccc4968bd311aa0324000892707de06e4293891d088a099449b87050e061c04481847b061e271406e87d312c20a1c0d58932850f2e9c143426584a62f620dcc1350e0a1c0c3808903047211ec18784dd095a06e424a80dd055a1d9c2ea886710f1098604489aa84ab1be411ac93d0e6224f40008939026f04dc5d4421d891e280a09bc4e7124e08d412a8bc5088d00765a1801c8257043c079409d8df20272070c4990d3d0276057800111fa235449e8731013a23dc0648733026d027649e80e11266239c05787331272235447e8001124e0fbc09a892d0256027449b86b712ae2f144ee84450962149c10e82ac813b2354095892d1272000449383ef026a182c04e891d0962149c12a8449009a19ec231856f09b6280c130833684ab265410ec701047102763058001125a027433a83930392112c2238235168618bc373823d087a143c37a821d0f121fdc42d814107f22cf40198a1882570004496809d127207240958a88846b2e6c49340e1815e235449e88fd01c223dc39980c9000204de496809d119e2a22070c93d0e6200044938231127219144fb8bbe815f1be447380af127a038447b81370e0a1c0c380890308f60c3c399892d17a60374256876712a217642d9871f04a904de0008235124d0386000892701ee281419b894f046208bc09b8001124e038411ac57f1751038604084df09c61ccc5e9892d1062038429384350f522164585826510f102be37c80ae83eb085c1a440af8f8e02ba0d5c675021b085c59e40af821a06fc00083ef124e239c47e893d125a15fc1ca809d07e61c144818315015e23dc1e588cf105e02e43ed819f0fd626ba057c93d07e62f4c382890311fa0c5400089270afe06fc39c891d013a0e5407b81ab126602bc49b81f50fb61fac1b8815d033a1ea427141f5851608f45ea40af8cea0c5437a862f0bbe0d343ed87eb090a227c40e836f06e217bc38780af0a7a09f413c8b1483570004493893d17a619140d5410d8002239c47e893d125a0e5404e870512060f4c18a81f511ee20bc3ed896b12aa1fac3fb8979021a0dba0fac8fd127a2f4c000892d013a240c09589270afe0e5407b84df0e061c04271851b08f624a42568495130a25b20d5c23113ee1c0c300885908f504ae18a83d3072a18ac31f8645126e24cc37a85df0cea0d343ed896b0fd612143fb836f0be2043614c83f881bb192431f8645123a24dc4998675042e26444b18b3c817f0bbc3fe40b58ece234204ec927020a043c494851b0e9d018610d8ac880030d9c49e806100010266021822b00610006000839111ed01860008235127900060018001127d00460658adc800300441b2829f11ee281400085030a2a14241d6891d125216bc596849b00f6253c092865c8003000c338800080bb12d43e84001875200040018bd30e190006008829f1596000c49b86710d8e00441b288f7053e000406583ef127a1594030865f00ba12fc3b0405d80ba24a2030c00100220d9447b829f02f60fbc1ab806104b20bec19980898e0a0f3a030c6c7140a1c0c55e86b308f612b436e86490c8a247449980dd00bb1c1403040118e6e000c0d583671272000406581c9052a24f42b28099125212fc2848a61150620b441b810d0fd2161c3b2875507f2050c0c7808900221c143b08903054a12243b7805d06321db41b782cb0ec5026604c85af0e0200040bd83ef026a1c0c23d84ad016a140c28a85db0baa13ec48e812b03ea027416840b58b5e2e8c04c8001127a1c1448187030b5e1c042738565067a032c0e48295016a1c84082812b0d762a0c2d080810dd213043c4878b010602fc3f48471113e0fe41b78a5f0e1e0b2c328832e85a311d455c40bf8aca032c0e487f9017e11c444f827f831e122438741198a02116c22340bf8aca032c14a87f70ff21fec3f484710f1a0dbc52f85a112be134405f84c1023209fa15dc36717b502660018099035719c45ed4099800619c449e893911fa16f4000829500061c1448181ab125216bc04c85030a2a2ac448e844309620f0c4ca86490e0602d43908a0303661f0a04cc929127216bc47e8903062a0a545d1893705761bd454181050a0213ec04c8446857724dc37a85af052a1ba415d89bd088e041404c84fa85770a543748501020a26f2000c00106ca0aec49e88f71386235215dcba900020a7c265813517a62354502895105a20aec2c183c685a316bc0708b2c85770ebc2d585b3010220c425b887b0a660ecc32482bb0d6621e424e847a80031be40004183842e2432084c55518150196186830f11f5007637b821c800324f45d4806517a6000414a88f7025a03441e484bf003a142418884b10f9a1f544ac8a15107225ec3fd82e314c20fe42a581bf0bb2165c276843b1731007600083c9097e139c47b891d088a0c4455f87d5172e24ca000c10908960a5447b812d01a224dc16884bf0a120c443e687d50fd225ec53081831092153c3828903061e06dc1b885df0bca207c3a0879b10021074000801d038a059a1e1c4b10b5e2eb2084c8f701a2) (ReplayFast.packedGroup 6 0xd840344587873a161a143c475050d06de09681b686bf0d7c4df41d186c207420c1c66d03050c061b083008c4f192431344f783da13da31dc36116bd07d61c681f4863b0d8418e41578a4e055a2dec6451439054e29581528a5f16f429745378b7a14da298c5bd0a6116462de85908a6b16f429a44b98b7a12e22dcc5bd0b71163e2de858e8bb7176c49645d98bb224b22ebc5d7125917562ea892c8bbb177449641f383e624b20ecc1d9125907760ee892c83bf077c49645a98b5224b22b9c573125915be2b7892c83e307c449645cd8b9a24b228dc51b12591486290892c8b97172c49645d38ba624b22e8c5d1125912de25b892c8b9f173c49644b3896624b2258c4b1125917262e4892c8b6316c449645b38b6624b22d6c5ad125916ae2d5892c8b5f16bc49644ad895a24b22bdc57b1259160e2c1892c8b03160449644a9895224b22bfc57f125907960f2892c83d307a449645858b0a24b22e3c5c7125914a6294892c8afb15f449641eb83d624b2293c527125918e61d3859482af1bec37e81568c6f0f241b545698a5615a2314c399131d189e18289de8c4b000c00e462385fe0ffa310c2f7076a0ffa28cc3a30a31187e08e83588c3b1924573405380a60622305c5df0cea0e242b2860b14d62c4c3b0870f08ca21a420c88a914f209e410882028c17227c1cf86ca843f087c12683af1589112612684488c07087c19b45b789f21c84194836684cb093413245a5862a1d1a2d0c09b02b5165618283fe8b13139c222843885a70b4c3574569884a05cc11082330ad1161e06b856513a115c60ed830886fb0ebc1be41578aea055a2b6c3af060a19fc1e186d6848f05dc12345638f8a10122aac04b02c9152612982648a5b0e0c1954523887a1bcc4fa8b091225147641c896f1035146620083ff03b60bb227bc30313f513d614b869a848f0e1c12344db8a3a13e226cc0330275135632484b5156d126e064839d0ff9125e1dc84068913165c38e44718aca035c1ce8465169e0caa237c8a30e1d1196374876088b7182c4f4445791da24da132c265126d11265ea8936888f2e5449b41198c1604620dec60b0379110e58e893688732cdc49b406f80de24da214c60b179d109e4d489368847254c49b441f95f224da20bc799126d104e3f9893687f32cbc49b43f791f224da1f9c621126d0fc6563893687c32b0c49b43df923624da1eec603126d0f6641a893687af18e449b43d58f4e24da128c251126d0f2e30f8936849b093449b43c9888624da1e3c6b9126d0f16360893687871ac449b425384a624da1d9c61d126d0ebe31f8936875b18ec49b43ab8c8224da1d4c63d126d0b6e30582da8727182c36142578c16095a1c7c629126d0df6313893686db188c49b436b8c4a24da1b3c6b7126d0d7630584488673182c36243338c16192a194c60b088d0c6631b893686230c1451042ef8a9e0db2174c38317ed06160c2814085bb0e9c20042d5873a159449d42d189b2136c0ad42cb810e116215bc22d16710ace0308818855b22ec0b242a5874e0ffa14dc04515e50a6628f84de852b190c01a40b182c202c2147c10b038204f2145c0370eb503de07b889684e70acc16a828e84db072c14d4265809e190413641a989f2210c2da81a882f315240bc4079821e0344186812d105a20dc4b588390fae1d945af834f13ea0ca409f813d058a0b3c00a8087132601e421e87b903f50986096830f0e8d09563ca86fb0ae9091e1b8836f02be058444641ad898e13142578b15140d045e1a7834b035a045a0a2c145016629ba11ccb1f021e091a11ac9630251007600e893e83a3032453f41c989ea11120e2c0cf111506e65458aaa832b0dac19541918b2e2a420b6c9810e1d04de353827282530c3c10b83810649049e00e88ca81f311d423c86a081ef231415340dd84962f9a063c645145102de07b80f909c603dc07c812701ba03dc19b802f066a0eac07c87a9086a11d405b80c6824f138c3808a5081f316242bb83c4816f03dc19a8a05066e06440ca81d512a208bc10f84df09c6003405b81290a6a037620f8bc0818f067446b8358816b08c43228270815f1a2436e409d8d0a1802034c16d0ff9007637c801c809b08ac1ae401d927a2f4c000809d003a24f402688f7015e072406481371252249c399892d0e061c143808903047211ec4a48069071d02be04e88d517521c0c380847b05ba049a034c5030a1e137420f891c809b0004493822901f20cda00ec6f9127a2f4c47e8235127a007447b830d0722027417d8929009a01a410683490f9a25ac5a1879080d31924186810f0dee0004493826904e208f4019834f0fb61f844aa878f0ffa032446a8069125a074455a40698c9212c4293857f01690136186839105f624a408786f70002249c09a891d0a1e01344998b4316be21d43ed87e10172033405e89550fd61e3c4158325041a084c3a48797015e00cc0a081bf038a074449682b711aa15fc034890306e2059c2a1854109dd02be13882670c5618fc49b823d0dcd0136116868b0c8a1d144b48609085e014200ec93d013a0374499823517520274000892705f602bc0bd83ef026a00742588527141e285411c84490099007604e8001124e0bec05781c9045224a447e891d088a031c00e89dd126d0076287810f087a18bc00e86e70f1208f46078140818f))))) (q (q (q (ReplayFast.packedGroup 6 0x244417d8013097a24e2020c5e9008a00f400582ad1222000c0ff8b47001e010417d873480832d1c022822b05d60754133871f04a60ccc020805f954a0202020c05f03ce19c41e6403d8016187c01e400b8aaa002a01ec00d010600340228165031608f4129803d14662d1a01ec91d0e4e10f4273842902ca2bfc3158445008a23dc0078b3b007a249c297815902b604145cf851d0e0e235201ec727087a139c2148aff0c56011402081ff02a2041401e851d1019020e0b2872709ce08ac2a4835d008a0bac156891100f6028409287350331002e005824b03160592037c44706ce0ea4222838e801f003c0f781dd01020bac115824f01ba2d9c006400f82ca23dc007806f04a62d9c0c5406f8e7a2474294892700f60374393806f033224cc006811d16ce054411e80b90d7901be39e891d025a23cc17c822d04ce08f43a289390c621c9c21e85030a3a20341ac803d8a0601ec06e82f9023a0524006805f0132028c2048454801f01ec06e82f9010623dc0968727026a1cac0ad8105023a02e439c8745045a01bc1338271047a18ac32381ff124e00345cf891d127212fc30c800f00be235421e85070d4e028c28e84a1101a20b422c8233109200f42a886b08e731cac08e807b01ba1ce41298a3100191ce6395811d00f60374006819985f2066238cc8130d7a0834568419995fe017c38c80a2804f07bc02580a302b6009c0cc85dc8e3312cc38c473787ea20f2244c04f0e7a1222396c16302be26ea395c04b03de0562393c8e11251028657a80a115f50bae1758be48e3f011457e4719896e0cca013c0270bb91c1e41685048a5b0c3c29646ef93ae2472375c6bd12391b8e027873d02b11b864f88938840b081449c45a189ca16845a0463783de077404044138c6e104c11e810501c91b3629386cb89621772362c08713251b0e1ad85d88d831cf44fe4111898e044427746b985e22332325c0190c951ade027852b02b51ad60f88404855304f4154813e8d631d043b443ed868a0b3c06487fd0faa1e3c147813f00d2021c1f646a9895a10ca349c1f303be02041e38251084d039609689b4800f001c00580e5029a138c29384348d070ee42994663940a2cb216bc2d704ad11ae32484b108d5192e33b8667160d107e21e889d114620e4408875913ea2a7c1198105176901be20f811d00dd18fe0f4808087ab04141ea463b8bfe123436a45b183be16c42ed46118e7a12c40f885dd0bb615142fdc649060a280a139c5d7091e176a0d8c3ff08021f140d8870706ea21f442382728b7f05840b1895a8a670ffc20081df0f890bb60ef82ed07fd13de1b3842289b7077c0f98080891312c42344437820a0d1424484fa80cf258c0d5402f80ce127c21b802f00122c82268c6490c95124e41886da88c70e7405f443987460ffa216c0f113150fc625883a90a420f241ad84630bba11a44ff8ade86b707cc0ef863e86a327dc5de432f8ade251a196c3c909b60ea41f840bb82c202ec0c64327825a0c3c19387cd12d6293c2df87910602269c1f182a9810e287a119c4bf0a0e1342077c0ef065908064f58926823312b42ee40ef84021e8c15483bd077e0ddc23e80ef0d62046410686710dfa1bec37f823304420034052835b085a240c49388e711ee235449c891d061e04b406b832b0f9a1f4c3f4896f065e0f9c47e83570dc20d4411e89290c621aa4549432f86e20dbc0bb815f02c609d413e832f12b6015c208828a885b1084412435b8d621914182892f0bfd0d4621c825311d61112154c6b10ce2194415486450e5224e2154c6b1138217fa100c23102330aa409686ff120603bc33886fd14f60cb449386830f4624e4303860111e2115c23e891f08121234249842d0d522ca438a88d506ee0ef406b88e7040223f41f3835111661c74394859702310d4618787d70fe20cac56a836f02ee08540b181611121046649385d90baa07c429988cb023204144274201924e035c1bb86a9123a04b410088cb0a2a1ca41a8883b115e0d6c38e85970baa046c299435b8e36046c41f892886a30c3c4aa895f0656295c4728215041e1b94260895b04fa198c3d5432d8ce20ade0018910855319c400188f713622442100c4f702c903be07786b50df61bf45d3820081df1bec37e8ba701de080649885fe81f705ec07d40ef8df61bf45d380ef1262181a077c3ad0df61bf45d382b70466088412e823101de15d41a840ef8df615d410686fb0dfa2e9c27180b90552140c33886ff11ee000c481891111960034473830f01de02cc1c3835b163e23f419683e70f9a25ac31d8201125209b428d43518df61bf45d3861109c503be46a86fb0dfa2e9c07786c70aea138c2fd85ff0c0a1a4c1a88b348bf70efc37d86fd174e15d42fd86830c0d17ee2fd871481df1bec37e8ba70aea138c2f488ad0c0e17fc0158645044203bc46946b58c8e2472358c6fd0d0508de32282368d5f16bc36f84f88d47077c040469b8a42013c0f8815917ba101234ac4b303e6176a231c3c90a42118a342c4b108c519fe1188c088cf703f423543f18962149c2d483c907e203f42314657846227da32ac4ad0af61752329c23107ad19462c087148c9712c436e46418baa17740da81f30c7f020418483c70db518f639e81f10bb9080637a820080431bd4010407986c201e211cc31b047102fe1b080be80d3) (q (ReplayFast.packedGroup 6 0x12742ec80e302f206820d6c99307d200820ccc6b905b9062e1d081b083131b940d6416d8a4e1a120a8c51b09bd0526293832e828f0f6c1a6401b8836006c00b8142823b03c435b411b809e0522086c6050c0e0c6434f40ff862e303206ec5611491029e20080a707fd02b60f88400814f077c1844097875e1b6a049c51b09b90226056810f099101ee02c805700bb0c54123404d809a0dc429f854302d901363f687e91042227429e870e80871aac13e87ad0fe20dba011c08906ae093c021802301b9010e018893f005e0d5c0448b890016010c5c8835d125208f44d884e9077224cc12d825d045e26ac19a89270a6202e41a186ea808700c40178357049e02240118b890cc6010c49e84e904ba081408684968087029c018c02f06ae092c127823d0112008c5c4800b1196024c0188a2d0236253c0218b250c561be449e8083124e0374289862107fe2bbc47383a111aa240c0658bcb0c1602d44994031812601342cb807b011200bc1ac810500460d5c12780dd17121be411e800b125228e42dc87b7006224e42028097016a24cc07c894d00ba2472049c08900460d5c127835915ee0202026c089005e2e2437c893d00460d5c12780dd06b208f400588cb00f6013420285950e02075c04b862106ee1c0c46a80b511ce11ec2af89330cea1c3c44e896f012624a451c850d161a0bf4493891d10b20172049c089009a01ec0118357049e0374017824b001628b44a78083028e14dc2db404d927200c604486f9127a008c1ab824f006100be1ab824f0112008c5c4800b012600bc02680ff01ba047432e41498c8e09c208ec07b023903fe1ab824f0102008c04480ff036a101207fc00b1712008c0448357012600bc127865c809b0ffc49c804d077a24f4513872f0b5d0136127840503ae1c1437c83d0805f092c12784050b2a075c5528081013e03fc017805d028e0af4026823a805f00bc493824f080a2a9406e8149023601361278405154a02040eb85950df21c04381870508f60f4410486910099052629a81490d661c0c1ac847b147222520a4c721023b1c0c2dc40ff8c8a031c36e86870331024e0058b89004602241ab802f049e232c49f809301fe03740778b90821b027c0de40ff91ee093c11e893301fe0ddc0a4893d077e0ef41d388d511ce240c06482170a5a1f343ba810d123a19240de84ab0f45043606482170a5a1f4c4b087d506621f343f4830f0bbe18bc086801f023a199c24185bf06e60a8c55981888293054449f40ff924e095449e893f0e4a14ca049c023011205241ab405f8a3613f2017c02f00be24f412789390063101439784da805f017c49e88cb11ee0344265824f047a062c2028aa503ae136c04088d501fe144c04f80970062051c138891d0c8a24cc35e8929005e046a018c20d04ba2ba4238402f880a2a9404080970126027c26d81d70b1e16540a38271006219142188477092a00bc0ccc70507a1062e49f805f127a0546127872501b9049609288e680bf23dc46581510df2017a0b2c0a11251017e06886ff120627544738165049e06f4202809f00bd0596187862b0c92191448e89330bbe103c08e41518df20526127820501bb03743518404824b0eec46a411d8702085c0ca40dd83e6101205bcb871742137a053c725127d028e284867516190266341893c81130d5c00588cb1222004c47b8001124e092c45a83370452002c46589110002249c00988f71356000c49f80b70df20222011c00b119602645c4800b11960c1417b893911ce028c1ab825909d223dc01180ef1265008e338831b164e085c43286ff0fae008c48140a3814e24fc3e282f1127a0c1449c80a30e5e16ca053c93d060a2e4a051c939127a1c8c32e893e813324440008013124e23dc1ab824b04b2020e45a8336807b1c0449f402391ee0e04187832b0e52032400ecba50a6500663ea87d312f62584569401380060d9400e400b802624e40058253075e0262005c00b002624e439384e706ba020c00c891d009e192404c824f007a2f4401140a18a0a035c33040238c9220c409280810046221201ec0131272006448e86490132093c005803d0e4e139c1ae808317a2051c0518831010208bc25a84eb09a900660058013003224e401e872709ce0d7404189330852239c156891112060dec2258b3b087a0d5c11e824f05fa21a443784851056166405088f717a220c404080a30096249c2978719057226e4053864a81470ab44888003127e02dc4d586f9079d028617e886f105621a424288710fae18bc21e85df042e0c3c0868103065619dc33380a7103e1d4413c8202803324e439384e706ba020c013891d00320d5a04cc98302c9009e3248488803308f4499872709ce10a4473843d05fa21a4437895f090a20ac0b28307096e009c2818529124e12fc15c840f054e26e441f86770cce133c0538019042214ec4ad40838c8a05941ac804b060e047456d8270807b0ab41508910804712d40114013855a0aec488400f83ca2352005c00b007a187c006804504560bac00786370082004c49c404185f61872009c2ad1771003e02282ad1222004c4998b490e8a1cd40074013923a08ac02282ad1222000c49f80130e0a0102009c03d05d6075446a8727124e12fc283840f0026099c11e825305fa1af443480d712be23dc267879d0aca24f2009c03d055a) (ReplayFast.packedGroup 6 0x23f4001893f005a112448e83290e0a240c18a873309da1abc49444ed881e141c444422389a6088c19b44d3946608a419b41a383462352241c6f7062a208221ac54b05450fee3338b1a85d3220443682e8876321f41d085f317f10be658188d485b30e2448142898af22352141c57711a9029e1d080a684bf15ec43041f58786108a0c8c5d5095211ea093c28909b60ff2018c91100622f4a037c36f06e20a0c0b184ec80630c6c4888941056e24fc1fd812700621c0436f85af08f612b42ed86370d760be2018c2b7127e01bc01888fc80df049c037835d0322009c48e419180de0fec21a847b095a24a409382b7127e2444096802f127a10f43178067076207d443887d7032201fc35d82d883eb18bc21e85df0c261a945ce86d8832318dc1d885df095a04b45ce86d90d4a184c437882b03ea097c08c85d9124e140c0c841f58af6160c493835f11a9019e10b806712f101be1fd843508f6244415b893f09a607d43e6896b0fce08f403741f583ea0ec424144d3856e24fc5a18910886b0adc01e4127856e24fc0938910883715bc26f43fb856e0ece381893e86870c1435a431780321f543e9897b12c2134c2fb42b3878e1b5a148c0cb019223ba017c6fd005d098e13c8890805f1be449f802f056d06ce0d9814502a204c212fc5290685082e1d786dc832b098c12f8291066e082c45a402f805e18ac56b83050dba12b43d140cf83e2101a017c6fb005d02de18284d0805f2b5c23d85810ca22ca4077841b06ee0e9c1dc88d51266240c47b8217061e00bc0f882b9023224742818529124e035c0ca402f8b0203bc4998651077223dc1d38903061e106c10b8b2911aa0ddc23e86f9127e232c064832b0f9a1f543e987e912f6258428680b7124e0acc067802f03dd0ace2c0841b01de24cc10b830f06561f4c4b0850d0f9a11f428185150566046448e82610bbe0c5a05bc651074e240c59488d507720ddc2c0841b01de12b423e86f902ae247428c8503023210d405b83fb09fa1b7436c83290765146647b88cb01920c3c28c81c70076272428ec023163d1466077893311ee085c18780c906561f4c4b0850d0f9a1fa437c893f0a0a00be1f3802f11f914362f086670be114161b78ad504ea1cb226ac27d03dd0efe1bb83bf09aa1ff227bc30909a112763f688a306de0dc4387827502c6057c24e441f8de6107a269c6e50bd6134a0cac40f065606543ea86e512f62cc2276c4730f7d0e36117840681d703ac46a4121824223520bcc38d02f113ae110880a82f30e640bc88d489d315fc46a44d581922352266c527062e1b2a0f5c1eb11a91206212852b01e2138223fc5f10bde08641088ace81b7036c2b5847f090108b6191822c81db03b45e44439864610e2172c2e5063902be25680ae8993146c2b788e8897b03442b2839d09ae268418e44b587ce240a21ac43509b912763a98292837306e418e4435970e10d423a84ad0caa2a142ee426f942e09ba193c0d106c20c9a051c39f0145051e1d085948227044c0a34203881e14441014497866e03a41dd44898e9229720fbc1f704dd080e06b8202890b1434231c0c908c5033e20c80cf121110a644f84850bbe19ac54d838b15421c3a176c2ed08510a5e24a849909b9081e10388e6845b08b4473410d852e0432020c04111cd0bb617688e685b30b6447344398872239a241c4f711cd11c652088e6846f08dc47344598c46239a22ac62111cd0f761ee88e68847108c47340e1852e038207cc29701f1031e06388e6813b027447344478b7a239a016c02d11cd10c64a588e687ef0fdc47342bf857e239a214ca6711cd106e4ce88e687b7223c4734291852e0a421e8c2971109018e03188e6879f0a5c34f42b5856a239a1e6c2970d4101b614b806c80e30a5c03842c38586239a1dec69711cd0b0616088e6858f0b1c47343bb852e0f3a1dac29707a10ec634888e687471a3c47342bd857a239a1c7c3b111cd088e11188e6845308a4473437b876a239a1b9c4db13a61f021b2ca5b0e1d080e2b284d7106e1d643eb88a3040614b21adc0c906c221d2152c5d7091e12ea101c2030bda1eea101c759114620b4109821b025a0c3c3dd87470cca19cc101428d84920a3410542898512239a0ccc1990549056628c88e681670564059815a86b307c41abca6d11cd0d0e31b811885ff22c438e42078d320ef417f820713390cd641384ec865f16a42eb42b38dca133426184c10566065211ac23503050c5e25883a906b50c1e1188baa85f71a2431d42f98b5e1c8217bc527128d0bae32788e685bb1a2c47342538962094a116c647045a2b9a165c3e70e390aee25f810f0f22142444342b9896218f2153c31507ce0e24307869d06e10a8e33a870e8543043c0688509146d097637a8828813708b4473407d8db62d6c25c8b8100fa026c0fbc1f704ad09662f28822811f023c16542538c6e176a127c31507ce0dba125ca2311cd091e17f88e684770e8c473422f877a239a115c03b08b2023c0a042098a3613e2102c6670cee0fd2101c4c30982256a0f7c38715aa05dc2df41d983b218fa0f3c4b10d51079659f84b883af1f5c2428a2e83ab08840b9417982f2249a0dec31b036b2c7c465417982f20efc48841b18a2e232a0bcc1790df2095410241a1804623f20bcc91103d61bfc37d86fd08f6162c38a892110b2))) (q (ReplayFast.packedGroup 6 0x150c2a4803d07250aee36f854317f9048e2518122854316fc56a429b927224cc319891c848b002455182d7053507ee06884bf021e0aec4fa82a1108229c43eb87e3083a25c41a78801059e1ec40fd41a389d2146c0f5824503450bd63528a24853f08a436b420985d60822114c5470932196c23d41a58ffa0682026c92701ae232c13884651132256445187ba804b00941ac8499005e0c14159804d0b260a7c33e8378809b00bc23c80f90452191418b4025804a1bb40d284990cbe152c17a89270ade13a41ab8bb7119624cc48e847b00461a044d585df0c5e193447e839f07421c3c481889d11460f9c18a896b0fd2276c1a68177009a17bc0838b1486af00bc49e42f585ea0d5c1828645046202d4144cb1705110d5e012835717e624ca1abc271004a197c2a5802f127a232c499891d1226103c4318a6b12f6135c06585730d02062c0be4025875e0092138cb771195043617a8298804b0e0417a8499005e0c1414c82b30db6164c2e9847906ae08a41e6831704e2043401282888703196c24c8378862f09c430e8045153a26620d2c1a505eb126432c854708f5069601181a5036a0d0c47e89411221069601784990cb608a417a81a50c3a0c5c1ac83cd0c8a2a7414d8998862f126432d82b705e72dfc2a441a5805e126432d822905ea2e7417986d1079a06943028a9d086611ec2a28252845308c41e6822885eb196c0118499005e0a2c18289f10ba61b6c32283cd08a90ace0f583b7080d0a7e01780cf076e0a742948592853b0edc21685928533192425889ce85170a7c46541dd83ba174c24942898db609c425b8050844b24f449484591195081e1d98205807a11ea0bec2d91279057e481838111ed0176338805d0752057c37e8ad713c5057e02e83c302be12ac3cf415f84161c442ca409f85ea0aca048c3c707962634040405d813e017404841238cee157402d840d0ef1024647b83b904a90176077809f1266247402e862b02461bf42b6857504aa0e9c48183e7060a0c3c1178217174a0ddc096802f15ae11ec10586d708fa123435284e301720cac3e687d30fd226b41278ad500f605dc38e827d04ea05840b185bf0b362c54145405d813e03bc499891d024609541d38903061e08bc10b8ba506ee04b4017833d006e18a419580b90182034c1d783050ada15d402e81bd053224a202ec3e706ee00bc363859d0a160244429805d0fd622bc38e86a50e221b5a02ec3e715aa01740be8181094a1712048c3e70fd226b412781770e3a09f413a8206806f0f9c3e687d50fa61fa44b0824f15aa05dc286827502c2057c0b18b150bf219dc14e8225040a00dc04842078e861ab204fc207123a155423a80ef005e24cc4938123060a0c3418b820b051212e42c5809f07190c5e1868305005e249c288840f0746162c5d283170a5a080218bc3a3042e197c18b8589861a0cac1c085888b17085c06b88ff073219822aac38f11ed0a265d282890e2914b60f18406871f0c141dc83fe840f15b4103847b07721a34490820b875e237a103c91d11ee249c077893308f61a342968207071e091c490820a8a5b00bc3468555121620dc3eb80d7042e14b42c4c639120515565d285550e2908163b989bb040a295214ac51b05d613ea075c52901d613a426f41e586320a540f245858a1e27822c1c96b10722aba073c6a50a91011e02380e702b516061f482a883d307a42b985d8877720c455d417b82f60eea2bfc17b0b210ed60bd83b4820305ec080406d82f601b20bac17b02e906760ce88d4833f067c46a41e983d223522bcc58511a915de2c188d48ae715cc46a406380c62352073c0e711a903d607a88d48337066c46a41e383c623521d2c3a511a90ede1db88d481c7038c46a40e981d223522aac58d11a905c60b888d482df05bc46a43398e2e0ce22a8c7170b751526390893e8a8716cc49f453f8d7e24fa282c5b5127d0f161e2893e893b1aec49f44378d6624fa1b3c367127d0e1e1c3850488530e2424e43478c5a10a202ec38700b90c9e1a3843680f70e1c03d400180020c9a11cc33d04710aee37b82ba854304b4150449b870a25fa22cc509161901e6284807886c30d8424d43f18ab211621a5c31506950cb619683f082271bdc08942538e7a094a1adc39d06b5148e283852285ab035c16a420788ee081a08dc2310235044637b81108a63191432b41c58a2a0712063cb9d018d0d261aa834880d7190c035451d86361472238c37b08e10a7e14f8910860f191c183452f916a2162295c02f12710e5e2c4872683b3076446a427f8ace09fa1c8c5ab127d0de62b7847a8027004c4654355872e0de41c883548a33249c00088ca89db0e1449382010aae25fa02cc18d031e01642df446d895a11b20b6c5df167a17c42fb891d0c5610240b644d5862a0f9c45187ed06ee0dec1db82a3049e23542b384d489a7085c1cd897912fa0a8a22cc0cb0396063a143c477050d1126273844b009e1bbc57384318f8a076c60a412f83260c4c097832486970f4c1a542c385b60b0a176c149084a190c40b828708f50bae2d7893e819f0c14067423791ee23f458f87fc84471ba41c3818f06de015c13c827512ed07960f286d4805b14a420d400b801610c449e893917a624441bd872f05d9002e005891106f61162005c4d305d624f411180f1124e02e411b89330016) (q (ReplayFast.packedGroup 6 0x6842a4806d003202c4494810f01ee11540518927023a149c09c84db0a7e0ecc0c8847a827309cc11a85d6823b00c409a8549088a04740ef84db03e61f0c1e282df093a0ccc137411d8a9204c41d08455080a0c14181811d08ee15ec22d85d916820654271836b049a22d208ec4bb046a176207bc54902620ddc01181a111ee2c7c18680c906c2089c3e687d3076a25ac4b0832301ca101411e81bf09b627341e2849d006624e45768266816300640368135126600c40248023044e0ecc01e890308f60e2c08e84550cea03dc493856502521c3c48e88a30a4212a44ed84fb09f202c42d88a95079224e4601833681ef146c2bd80f68253032c2b28515081e0d9208ec031009200f41d9847b044e240c2a48131003201b401181a111ee2c7c1da80c906c20c8c0948959080a228c08e84da826310041ff81df0f85006603689330062012401181a103d60e8c202840112060b8c1918377076e0c5433a88f7163e006410b898f007a24a43e687d312b2000441c88ab12c2228c1d9892705560ac4387847b04fa121c139856b0a4e14ec1be41298a4202c425488db0baa152c24d411d878a127419488db04121eec49340b1860a0f1a00cc03103d601b409a893300920684145891d044e0ecc01e890308f60e1413985770a06146c2ec8927040212b418e840f11b60a6c00c406d926600c402488cb03e21004202856306ee0c8c182867500da24a405881290262249c29480f1023a09cc2eb841b053904c625f8565007a0ecc23d82730a061cf412d833a825307c4088c401018b089c1da40b192720ddc0f88933074a0edc48188f70162247414d80c5124e14a427485d6818b085c33a80c481631b0439e819b0bad01b60f88405060a22ec36f85b10d360a92030c675062a032c2b284290e1e1d6444e88a9114e1fa4058875506de0dc452f827904fa09d44b383870ee605fc20a874309ae086409c874a809300c42a187c500920f2c2024049866a04d401885430f8a0e441758933026201841ff840506ee07ac26d81f30b9217342e78929163e11541d0867502ea11644938281129e04441bc84f5009209240a6404984ce09a4024845f00da26cc24f828d08f5044609a814d170e09245b84061866a04d42a182eb026200c43e2839112660684494810f0dee018433a837b06d20c541c48111014605d449383950a4e04a41408405129e06fc26d85c906f20ea449c83470fb61e2c1a7823d04ce09a4019845f17ae04ea094c52706d2150c3e2839111ee0ed410b812908061f4c0df84db0b9e25844ec8379006624e45758362872b24cc018833505d6150c3e2806106f624a408880a3124e0e441b48175034204d4098891d0a1e0e541408405129e136c2e683a90c5e1b9c11e826713a62e0a1d4c3c504a2105a1cac8f7076a0db65098462822324cc018859705d6150c3e2833506f60e240d083150cea24a437b810f072207ac20183b711ee000410b8129124e1f343e9895909d225ac41c896111460d3c11e837d0a4e0444366808112722bac1b6437d9266085c33a81a10dee043c018891d0a1e019c27783170dca0a6c2f8437b844e240a10dc1eb074a100a030c2eb126600c419a892903421bdc08785430f8a0e442cb8455063e23dc1ce80c905ca08e41868361124e1f343ea87d312b225ac41c878f12c2228c1a7823d044e240c030891d0a4e0444040836d0bbe09042d284c706f224e446d862d15d6126c2f7821b0ace2b3a1bcc49d05310db61d583c506d90d8e01e83ab0cf504460f984b30bba152c2fd88db0e1d018637b810f0a1e161408884ef09e600ec227844d0dca297403085f4867b0dec4d543358a8600c42b181f1119506462bd8190863f07ac0928402815b0dec05641198af6046214ac105021e0a5449442d18a3603dc2bd82358ade08120c2c10f0b0a143c0c240f785d60a540d985d6818b03dc1d4823501b203142a785610bc60c7a145c2eb03d614842ed85d7095215cc102425b881e24720b7c5430bad02461b18624806319c40d0803112220cf4465828b0c49004e0098910806302444998529004600c447b80f109be13840e1837905a20eec31b40918ce2024204bc24112b502464888519124e108c04886df05d6282c2738727126600c447b894f044e125c4a24091804624f44888933072a08fc49c88fd006223dc04b856502de024448e416f82de24a204bc929097e24cc33a800f01d21b0448e84450a0e096c04b816f0a961764256820682df141c20784bf0cea0cea04bc6f70b2e150c2e585c7106205bc4818315012e177c21e8334812f0d9c04b433b94b21c3a12dc0ed02b60554082852306ce0ebc221837d001a096c604423f8e622442099c04f0e7a04cc371416f847e0cec0cf816f129d108e499842312210f1e25883c709a1108e28c8023001623dc018c93d006223f21ddc5c90a7e15220ebc84103ae20ea048c4b1004e0d7412980910775104e1b38422863f103c25f812d134617bc18f8b4a86f315ec1bc43a98a0e2c4a129c07f04a50bc61d482f08797281426d43c784521752129c54304a50c5e18283af062d0e8e0f583a508010e3629082eb08250e06120877486b3034403c8a6086af192440a804f07a10ace18282b2869b0edc0f18400862f0d9c178cb5b040d039e2cb80e685af07c42ed42cf83e2101418287c505e2) (ReplayFast.packedGroup 6 0x25843528659045203e40b680fd0d9a10ec1ae846b037e186c19384d880370c1400d86b4807f19d406b87bb12fa2c1201bc8f7127a00140018911009600fc1d38903061e24cc49c805d0bbe249c01780190732068401183e7006e232c0da80c9077e072c43a87cd0faa1fa41308331049e01ec1b8827d031e058c2ae8089103100de00281a107ce000c4888939060a23dc187893300ba177c01780190732085c0968357123a18bc01b85890172034c02b86770cce07bc3f689db104217d420484e10a3e24a421e8771095d015e00289330bbe010c59e885b13b61fa41b881ef0302103402d404b927a24cc49c802f11ee0064002800312220174058891d0ab2035c1cc82170342008c186858901421f343ea892912d61e3c198804b11962c7c289828f07e2301413680570359012e3248305000a0664377804f0c4e112448183d1047a00ac566403f927209544934019800a000c488801903d61b8200cc019127a006e3928004803323dc0d080050006244449c8305004624cc10b802f174a017429682550bbe232c0da89270402053428987cd0faa1f4c4bd89610212153437f87e912d623dc1868933042e04b4002890302be0f9c3078371015603fc0bb8a4f0781001607b801b08aa23dc002870d0036006449981230e5e008c28e80c9073a24e447e82370f9a1f544ac878f0662228c0e8837b0192072c142839d0abe0634186812d0176126c0b1827f0cbe199420983f50e9a177c3b585a50efa080c28989cb180a021401f404181ea0032002c12311ee232c09b80f70e1a006c00c893302a624e40d08023124e091c0b28159120605040df81ed119a076c24e85490b2e010431583af0c920ca448e80050cbe1b6425c848f08ea12342dc851f09fa051427240058bbe0e74096855f0e1e227445488a3114e16943aa89db10ae040c2f785f1081a0834109804b064206343b7816102c61294002877d0a161712025c55f073a1c3c44e896f12d60c34096849b017203040258005047a1e1c17e811680831b5c36d8b5b057a010425c4141848e101209bc8cb003603dc09b8159120504de38680191266006c07b8bc7048e05940118203123a013c324861d026e0af40fb813d893a1b5a025c1650646099c0258405119a053c24e82e1056a1b6425c848d144a139209ccc1101c904de1b3824705e1048e07b801b0197049419183fe803719c449e801b01ee0064030c72f062e24e200dc6710032006c5e5405984b221ac09b401b81ee006c02c818b12050166338893d003203dc00d83050356157c09c88cb03960e7c0d086f5126619d42ef870f113a22a445185a50eaa276c05d812300c2249c1d9803d08f611f402c891d0c5e007c59e85ef0422102400280cb05ea07ca02cc47d0c9212ac5ad80590db9032e4b787e9062a1bd42ef83fb0c2a0cfc1504061873e157c0e586750e1e22a43aa80bb114e215c4518759113a144c065812905de2d4c1f8810914be247420c80570282098c03086a50f5e0f8c4dd41238ce224f407b801b060a06ac1cf80190abe04e446581cb126619d438788a90eaa02ec2ef81a10dea22742d288a313b625ac527813d124e0ecc01e847b024611f4281851708fe0a5c48e862b1245050618286490db6128448385488247006c49980190272232c338893d034203dc18281ab0bbe1bd41cf855f0cea1c3c44e85a512d6293c09e8927039622a43aa80bb1146276c3b288a50046078c48e862f003e2cf409185ef0422102400281f302821a9451282f283f30c5452e8020828318bc4b787e9062a1bd42ef83fb0c2a184c150844d068a05020f9c4dd09c614d405c84e7031a058c3be41e38036006407b83050356072c33889330bbe19240f183cd08fa2d6c02cc52f10b21a940fc80b907f601620f1c6490dae1b7424e81f70066118422e8a97028504f61cf855f0cea1c3c451875911521d543b2889d0fd2072c28980cb02522d4c1f88143027a106402b822307c6264a0d5c3b707fd006e4998139003219c400d419191ee0e6410b893d02fe19d42af8b4e8037006c033c8f70342247449e8023036a019a00dc44b003505fe47b81a1127a008c0da8978803723dc10b85df1196068449e8023036a19d41cd89790f9a1f543e989590f1e258445185f702ea132c00d80bd019a0dec387855b07022b3a00dc17f06f604b42d288c70a7a156c2e18069017e006c08388030ef905fe2e0870e82eb249c2ab870e829b23dc0d081b5040225c209cc933003203dc09c814d0ce20d3448e893d073e157c33a870f1146276c59e8913041a2a74493416587fe15c420040b1842e15642c586e90161053600c814d126623dc09c80f70032247449c830502ca0e64338893d0cea06ac2af89db08dd05960f18404827304e449c815380320536397870c8273006407b8139009e0ab4182864903ee03dc24e83050c922d6c36b83ff029a0ee401e83cc829b03dc15688fd093a152418286490dae0ffc30e820d009e006447b83d1061a03141bb871315ae054c2828165124d04e609c813b83c627c45e5413983c62e94200405b80b6128c2454091919602440d0411d82261e9207bc671127a24443998018816314444d240198ce20062051c5430ac501b6481892911ee23f4493815f0001012649488f711fa0d644934019803224f2018c323063d006601889330092)))) (q (q (ReplayFast.packedGroup 6 0xa08cc3df000502d605a8002818f031c001409d813a000a08bc447000504565f680028213065c0014103839a000a07fc999000503f65d3800281f32df400140f796c2000a01ac035000503be077800281eb092c00140ed9256000a069c6050005033e11080028183190c00140bb800a1072058c3bd000502ae2158002814f17f4001408b885e000a044c5ff0005020e300800280f718240014075800a18d2037c2dd0005019e322800280bb08c4001405b8842000a02bc4250005012e3238002808323dc020800301e20eb442f867f0c060032020c0030ca6000c1d6885f04622cac1268082804b000c18c8287040d006e00183b3040e2e9c2978606800f0fdc00140058bd2000e00d8003004a249a001c0030082008c02581b48007001c0028003122207c4029c323080901060038005000624440208030808704941fe4041808200140018911000e10e2020c9031266010c2b2804b11ee035c4a4849b0f9a199433987e900820682025c00500062444003845480830c3c1c18005000e0f9c174824f059a0102021c93d000a000c4888007045e14ca020c1fd00dd00960028003000e00944888037927a08bc2be83da804b010c012403381c60102012c005056e001c49c8b9d0d6a24e40038b9d006e068401188cb067a23dc58f830d004a12c404485270c9202dc1e3839d019208a434084cd0d9a16a40df892906ba043c23480331399009647b88cb163e001c5ce891d004a012c02989290a1e0db40f5840680a70ebc003851b00ae132434081f508f5012e1d78007000a08ec025805b12061f3449483e712d6146c3f38057047a13241f0847a804b23dc18688cb163e00143788007173a24cc26585df0c5e0ca402e892900ea00941b0839d01921f343ea87d312d61fa43a3833112c2040c033890316a2049c0df8375057e0574029406787ce183c440806706e101d6499862f0bbe0c34002800706ee049411d804b0192240c3e687d3036e0f9c4b587e912c20d6c3f383710206019e083824102c61dfa02ec0070a1e016c1b6803080b7001c0028377024a08ec25a8238804b146c01240578af612b4320404b86ee05ac09240258376068a00dc0050e4a00140018911000e1ca449c893d048e08bc1ff401984ee09ec4b24007800e00143918025127a132c00d891d000e1b1c14d800500062444499866d0342008c378891711ee006410b8179061a15f400e804b119606d4064832503ae1f543e9878f12c217e42f884090dca024c494850f021e161422684f0809715f40018911061a132c0bc86c703e214a40cc85dd0bae240c2cb804b065602e42d0404b87ce1bc43e687d30fd226b4455807b0e3a1b241584025800e010c49e80050006244400c8683000a000c48880230342249c00d891d000e24cc47b821703060c3442d88650fd21f5c0a681f10332240c0af83e706560dc405c80d702ba2e942bc819e8037009400d893d0032055a00dc005127a000c488801b07720064299401b924e008c0d0893d003600140018911000e24cc47b821707320c3406b832b0f9a1f4c4b58961164e0eac00c804b036a07c439e804f03321b0437180b31206040408283531545012e002800312220eac00d83990342112c02d88cb009624a4290805712060e9c09883f280b7000c48881f103321b8c449890280af0f54307404b861a001449984bf05ca238c4d383010a1204542d183e90d89010e3918004807f0edc03a4025800a1c8c003401b800e001439180050006244449e8019174a07ac00d401f858a160200dc4011221006600387290009001e49c80570032006c02d8067124e007c0028305075e087c45a898b000e00942e8820a800f22d4271846d066e001c045401f80ba24cc01f8057123a177c025862f003e0014376839f0032019c493805b0cea006c0d089ab014e240c18a83e709aa010c4ed8821167a17bc1088409081a06240f789290fd2024c44e843480cf015c48e804b007e24cc33a805d073e04a202bc05b00ce015c493408983d613a43664067803612c402d804b026a001401f89330cea1c2c00c805d073e1594112870f065a14842d8889d0dda0c244d681a1078e0a642cb80a70d4a0b2c481405d8036016c15980188097016c4658019003607c402e804b124d017600d8611123a006406783b7007e1c2c0a3817d03e224cc33a840f0aca0a8c45189db1226087c03389290a0e0172033ca330dbe0554076811f0019017625f833a80b70adc0024057803600bc00284b1053202dc086852701f2196436685d501fa077c0498550809714a4078815b01e2070a01fc01b006f14ac49e401b927200143928005003224f4001838f1221006649c8005006e24cc33a870b003223dc10b800312220684011830d007e249c025801b119605fc0da87cd0faa1f4c39284d310721e3c45589610a96154c2b384cd123a016c37280570be1016e1d78399000a0174320805b095a136c128809f07c20f3202ec12d0a06146c4948239021e1c6c277405b899a0464474405781920c341cc8217025a1d1c2fb845308a20a3c0f0813f038e061c044875f055e09dc40c401b806e00140018911003624e2025c93311ee006401b800503420c3401f8927004624e433a870b042e04b400189110bbe006c0c888cb02fe019c0da80c90f9a1f543e98527053202dc4b789ad0f1e) (q (ReplayFast.packedGroup 6 0x30428e81a50faa25ec00889290a420bac2d886950baa08a400c40338e4600940068001119624e447b8927052212c41ce851d034a1f544ac897b114600443dd89290cbe14842d884f6804b00340c18b930a4e06240a48204802f232c0118236801b24f400b8001004a24a4019800d02da249c25f8bf50abe05b4493804b00ba0504084865f00820cea019c8f7073a068409f804b061a249c050820d15ce0c145e34025927a005c0198001002e0584392872f004a24e2006c377073e17cc4238471001900ce292804f0862046a012c0c502c9005e49e8033002e0004025805d0316009446589271252240c1c584590cbe020a020c40901a500ce49e8001002e232c47b81a11252072c2424017927a005c02e872f0e4a24e41d9814700d611ea012c05d0289005e01180050002157c22581b5004a23dc1ce88c3119623f449381cb06fe08dc1868513097a24ec4e584c309821f544ac80690fb6005c19888a302160fc413f818d0176021440088050f2607e40b44025978e012c07c8001060a1c941d9821d0afd0006000802503d624f4019840105161cf40f580230d8204cc0cd816e806718445c94025807e000449e88cb0062008c0208939004a1c8c1d1828b00d90096274802502aa00ca020c02303d6060c25880b7021a057c2ec85a90e1201b2000c13b007e000200cc309027a0202000c023000a010c02084cb089606d400c893d119623dc481817d11fa155c0688513025a01942768a4b00021c941bf893b17f61cbc33486790f9a1b9426087db10d21d0423983f50fd2293c4398883101229a421f82d300ea184a00cc1b50086010449e88cb11ee240c068851312921cbc3ea893912f6006408b4043927a1c9411340418082249a015c09b009602c40154041927a012c02b80410e5e04dc49c404182aa00cc17c802580ae138a00cc40916a500160118004802b0d040e94007835e27d2002c0ef000a2444030893d00862f4a002c061004a0184020893d000a001c0f8811100a5001e0308041000e15dc1034007800e001402081f100c204d400c81f10145001e0208047000b23f447b8007124e018402189391196001448e8515002a15941ce8361097a256420488a30e1e197c337815c802b001447b88cb036a001c10080610082249c021893911fa07ac1d18903070a000449482eb002a19bc24d854b026a00662ec82070922001c08a848d011100560308018800b06d446588f700c223f402083ab000a0e3414587db12aa0d82002c3ab089623dc0038201036a232c47e830d025a249c4948049097e142408780790ac22394002843b08820dac404823d0ffe167c546801501750186077806080e304141544061927a1c8c15b804112720c140a7840480b702cc0804025804a04d402e80d3092a010c22a803d079d010e1d78042802701bc009404386ce054c1034019808200640ec8042808f07ac39e804f0166011c00680cf04c90106077893d177624f45c880608057016c03d4019878a0062012c05d0251004e07a81cf058d001e077893d000e009449c8013047d00661288130802700ac03880410636006400981f101d60ed4200402b800e00ac49e4071800e089a00cc007026a026c00c4035872215bc2eb40078026001c0bf813f0027008c009801f81de24f2009c70b003e01c40438041000e083409681bd11fa004c4658979061a0a543e682d112d60d3c11e803d026a0c5c0918445006a03840ac406780ce24e2043c09b003d00661d9801880e3001c015c13507662f1c0c7836702be064200fc007026a034c0558206800f0adc49e800717250066069809d01f9001e00387250685001e49e8007008206f418d839b012a083447e88cb12f21f543e989590f1e22ac45187231272046400f891d0e4a01c432f80a702be08a438780930a72159c49484e30472143c0c28463005603ec1f483eb010e00e40c380a5137600641574071875e027c26d80890636278c1058305078612dc07e80810ade16b42eb87090a06146c1da836d1251007e10688fd12f21f543c787cd12d60c341f78119123a1c942748071014e024c49484e3021e143c3c880b9003d01c61d78089011607ac274818f024e278c105815700660f0c25b80fd00e205c40ce41198e4a060a04ac007008206f447e88cb012a1c945c9836112b2228c3ea878f0f9a25ac1cd81190cbe1c3c08c8229075e053408f891d060a053c09c89290a360cba09cc10f0272061204ac041000e2e4c0de88fd075e053414181191196047c18280950886093436787250c821b0c0e48122812b0ebc069808b029a0a0c0c7830d025a003401981710e12240c1f3872503d605440ce892900e202543c881e90db61f742cb86a505fd001e49e80071725000e1228002800b00140fd419183ca000a035c06b0005063e14380028313097c001418385da000a0c0c3b1000505fe1cb800282f30c44001417393f2000a057c0af000505b6240800282d713ac001416392ea000a04dc09b00050586116800282bf2edc001415d87ba000a0adc3070005056617b800282af2b6c001415583aa000a08dc11b0005054e17d8002829f1a4c00141498292000a0a6c3510005051e2988002828b05cc00141418cfe000a09fc569000504de40b8002826b0eb40014131884e000a094c4570005049e1ec800282470fe4001411f87ae) (ReplayFast.packedGroup 6 0x1740094021800a00440018001065200f419b8501072601fc54a401980220bac2a440158006000402e8305016a10144e983368023005400180110131005600c87230029006639187250006000449c805d00ce05cc07b8305016a0a2400c8004802f00fc0014015800601740008067169203fc0788162801b141c25f866f0aca1d82001c0150006003400b401d85d61b7c2eb82731402164a00bc2cf0009001e0038a90802b008c00f80051196000448e801d124e145400b88f711fa0c340da801500060034194839d097a159416a858700922fec434878b0982201c2268042803b001447b88cb002e032447e830d036a000448e80150c620034001832907de082414a8929087a143c373801d073203cc0e0801f000a0e64064812d06c20d6c33787cd12b20fb424d883904b2154c2b3873709e500760028001123a0ca410489290a1e10f414a812d006e0d843e688391286039c2794017800a23dc47e81b5002a1b1c4658003001a04b4000891d06520fbc00e8047127a240c1c28017124e080428a831d03721f343ea892912d61e3c1758a4f0a9200f41c98501059201c200bc0050006007449e88f7001a011c481838511fa0c340da8001123a005431888cb025a0ca41f784cb04120a54494843d0a1e1b9c12180cb0cde0164010801710ea03cc3ea81a70055008600286e70482143c21e8385025a033405e80210e921e24406889d0e1e036c42087e3045607e200ac02311ee000c49c802f127a232c28e800d000224741f788fd002a0e6c01280c906c21f544bd8033124e09c425e856505de1cec205804d116e19a41fa4033800a23dc001802f127a0d843e6896b001a000448e8329041224a42878305008100960018939002a232c00681eb008e0094036803185d6081c25685770bb10096002800d008e240c47b8003127200bc49e8015073623f4465851d0002247419483ef04120a54494843d0a1e009400b88750faa0f941f1802b8f1e0aa2012c8cb052a24e4017893d11ee147406680bd00421f3403b88b90e750086002812d12d620e42c18a4f09e213cc12084c50b4e2dd44284015807624e2006c00d0e46007a006c0030096008c00f800511ee23f418681b5119604b4000891d00060ca400a81bf03d60d84064839d0e461f343ea800d127225ac4b7878f125200940158031124e09c425e858702862b8c03480330dca114c2268021068a185a018c51b036613fa015c5a90b9e057c0bc40258452174c0bc40158e46001447b88fd061a06d44658001123a24e400a836101920e743e687d512b225ac3c7897b114600ac4948025124e09c425e87bb05de0a3c01984090822102c08b80210cd20fa44dd4025800a24e40018067036a23f40008329004a240c307810500bd00ae0028839019204b421e810f0a1e08e42c2858309e20a3c01983e9007209042638964804b000c18280af004a15bc43b40258a36040a00ac939060a23dc47e830d036a232c0968001123a000c1f78031073600ac493820104e20c743e687d50fa625ac3f4897b11560bbc10d890307ce183c0128a4f06e205dc0838167002a01cc3cd8055011a085414982b08057001449c80310736019c0968001123a00ac494843d021e143c027890307ce0a9c307887501521f6c3f080cd0fd620ac0bb84f109e613142d18072809f0c1410d404b83e21b82023c0030745010e10482eb05222ec2020c39b0e160fbc087836d047203941da836907d900ee03780670136020a019c1c714a500ae28d84e90bae04842d480cf0299000e0778002804b001447b81a1061a008c0da88cb002e01a44e487cd020e00ec01c896b03f200843a48345041e1dd2006c30d0255000e45e80ef002224e400182ad0019000e0118005127223dc4658001123a06c4008893d065223f4001839d0abe03240e58361017e01a43ea8929020a215c1d9815f02f212842e285970a01000e002893d11ee004449c8003073623f418688cb0a3a000448e81b100ce089c01287cd0faa25643c7897b114600cc01589270a6e080403681750082155c5fd837f038a0bbc06e86690dca025c12e4041800a23dc48e81b111960ca44938537040201b45a98453147613f2019c3b302bd00ae18286d702f210dc041815701c60ecc23d80fd091e138a012c067127a23dc008893900060e6c47e88cb0a3a0c744bc8927041a004e0b983b302be03f403d400d800a0004033830513e201f424e88cc800704940338003000224e4182800c802303bc5c8400d813624e40338012800700141828001024a01bc08b809b058e022c160806305b60144135400181de24f4002800d000200440f8800302da00940568043073e249c1ae8565006624e43378929097e1c3c45187590e7a1b045048040804b00440018723000a05b40154003802200941568005001a07c439e80010096000a021c00d03e21cf400082eb0bae09cc1d985928083012c2334003809e1b04001805a805700ac1ae89390067003439e8001057212c406089ff05ae15142c9402b801a1cf449c82b9096200ca008c0110056056c103402b8e460044006802b127100ce2d8822909ed00ae002814701ee0a6400cc2df0671004601280010066232c49382910aca004449c8019004606d200cc8f7044e240c24d866f0056081a008c00111ee0e7401288cb0522249c00680330962))) (q (q (ReplayFast.packedGroup 4 0x153c00a402f897e0052016c241000900ae30680048053141c00a402781b20052012c4cf002900861948004803f10f4002401d8aca005200cc0d70029004e0098019022d006e0068253003620c411484d08037003400284b10e7a009c2ea82eb06b900660f380c6802f0034002809b008a00a4161826a802b249c009c0ef0002244449e8731002a0004006893900260adc06f81ff0a52019c0ab814d010615bc1c880350baa18dc0a586d302d500560008911127a1cc4000800d002600b449c815f056e14a403380150112055c07e899f086e0a7c0ee8b68802b0034009802d02990046008893c8027007c008c73300110036048800980022442001c2b70003008c002800300020ca40088013001600240f8885d069a247447e818102fa005437a8903062a005c49c86310cde006c494843d00b2006449385650a0e12fc387800d0676227420f80d50186102c3f48747094e0e1c2f384888037082400e4017802600241a140158026000c42e893c8027007c00a89391196005c00480030316115416c866f002624a422c892700330024008800308aa062c02e8001007a0ecc19b801b01fa034c0ca83730809004e001805d00220bac01080188013007c00280110006000402e872f1272019c07b830500fa127412b8013001203fa009c0030022) (ReplayFast.packedGroup 3 0x120c3f68370804b002447b835512aa257c44f8349004a0834204898900f5005e0048003003e00a401788f7061a25041aa812d006a00cc00b87db1076044c01f80070e6e213401b8a81009d005e00488f7061a25041aa812d12aa2074021804d007100560018226801f000c00780311271004e009806f022e2e7400b4007800e0052002c11d0009003615d800c800300040bd405181d20032007c00f0019013e09780148017002c006404d83260052025c2330029012636f800c808f0d7c00a4045800206a2021c313002901065fd8014807f001441f80148077274400a4039932e001201bc5e5000900d62b080148067)) (q (ReplayFast.packedGroup 2 0x24f447e88f700ce006c010891d0026001400c8047003a1f544bd804b1252012401e800d008a11ec41880ae800b002400189390036247403388f7061a25041aa812d001e24a40178029003e005c01d8041004e00943fc87db1076203c01f801512060f4c1a58005005a0b9c3a8830b10a2023c003802b0a82) (ReplayFast.packedGroup 1 0xc002800701da00540778000800f000c0288163000500160058003804603bc004893d0e62002400189390022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488056 : (runProg 6 (evenMask 217) (s2488056,get4 s2488056 0) p2488056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h58 h60 h64 h84 h92 h95 h122 h123 h124 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2488056 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z830 1),(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3823,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1044 u5 5),(R u37 Z1910 37),Z2783⟩,⟨⟨Z491,Z4059,Z491,Z491⟩,Z1224,(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3142 121) 125)⟩,⟨Z659,Z1505,Z2369,Z3422⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3674,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z894 84),Z1750,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z370 71),Z3875,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1085,Z2011,Z2804⟩,⟨⟨Z525,Z4133,Z525,Z525⟩,Z1302,Z2254,(R (R (R Z3262 u95 95) u123 123) u128 128)⟩,⟨Z702,Z1527,Z2394,Z3454⟩⟩,⟨⟨⟨Z178,Z3724,Z178,Z178⟩,Z932,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u84 Z2683 84)⟩,⟨⟨Z446,Z3948,Z446,Z446⟩,Z1124,(R u57 Z2070 57),Z2850⟩,⟨Z571,Z1349,(R u37 Z2291 37),Z3318⟩,⟨Z759,Z1543,(R u64 Z2447 64),Z3527⟩⟩,⟨⟨⟨Z286,Z3780,Z286,Z286⟩,(R u84 Z1008 84),Z1862,Z2754⟩,⟨⟨Z472,Z4010,Z472,Z472⟩,(R Z1177 u95 95),(R (R Z2167 u105 105) u122 122),(R u57 Z2921 57)⟩,⟨Z605,Z1397,Z2346,Z3337⟩,⟨Z795,Z1563,(R u57 Z2493 57),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z849 65),Z1712,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z340 7),Z3833,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1051,(R u37 Z1915 37),Z2791⟩,⟨⟨Z497,Z4070,Z497,Z497⟩,Z1228,Z2227,(R u125 (R u121 Z3150 121) 125)⟩,⟨Z673,Z1509,Z2373,Z3432⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3703,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z901 84),Z1754,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z392 1),Z3879,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1097,Z2048,Z2811⟩,⟨⟨Z535,(R (R Z4144 u60 60) u124 124),Z535,Z535⟩,(R Z1312 u58 58),Z2262,(R u64 Z3272 64)⟩,⟨(R u7 Z716 7),Z1531,Z2409,Z3469⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3746,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z944 84),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u84 Z2692 84)⟩,⟨⟨Z452,Z3956,Z452,Z452⟩,Z1129,(R Z2086 u33 33),(R u64 Z2868 64)⟩,⟨Z576,Z1362,(R u101 Z2317 101),Z3322⟩,⟨Z770,Z1547,Z2465,Z3545⟩⟩,⟨⟨⟨Z290,Z3786,Z290,Z290⟩,(R (R u84 Z1018 84) u92 92),Z1869,Z2762⟩,⟨⟨Z478,Z4018,Z478,Z478⟩,(R Z1205 u20 20),Z2177,(R u57 Z2928 57)⟩,⟨(R Z625 u5 5),Z1447,Z2350,Z3351⟩,⟨Z799,Z1571,Z2541,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3654,(R u1 Z36 1),(R u1 Z36 1)⟩,Z871,Z1727,Z2607⟩,⟨⟨Z360,Z3840,Z360,Z360⟩,(R Z1073 u69 69),(R u101 Z1934 101),Z2795⟩,⟨⟨Z509,(R (R Z4076 u60 60) u124 124),Z509,Z509⟩,(R u57 Z1244 57),Z2234,(R u125 Z3193 125)⟩,⟨Z681,Z1513,Z2379,Z3439⟩⟩,⟨⟨⟨Z87,Z3710,Z87,Z87⟩,(R u84 Z905 84),(R Z1759 u97 97),Z2653⟩,⟨⟨Z410,Z3883,Z410,Z410⟩,Z1102,Z2054,Z2833⟩,⟨⟨(R Z544 u67 67),Z4154,(R Z544 u67 67),(R Z544 u67 67)⟩,(R (R Z1335 u89 89) u92 92),(R Z2272 u124 124),(R u64 Z3279 64)⟩,⟨(R u71 Z733 71),Z1535,Z2415,Z3498⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3757,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u84 Z950 84),Z1832,(R u37 Z2710 37)⟩,⟨⟨Z456,Z3964,Z456,Z456⟩,(R u7 Z1148 7),(R Z2140 u58 58),Z2898⟩,⟨(R Z593 u92 92),Z1366,Z2336,Z3327⟩,⟨Z777,Z1551,Z2472,Z3566⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3792,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R u84 Z1022 84) u92 92),(R u37 Z1885 37),Z2769⟩,⟨⟨Z482,Z4027,Z482,Z482⟩,(R u84 Z1213 84),Z2194,(R u57 Z3012 57)⟩,⟨Z632,(R Z1470 u61 61),Z2358,Z3382⟩,⟨Z803,(R u64 Z1613 64),(R Z2563 u58 58),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3665,(R u1 Z43 1),(R u1 Z43 1)⟩,Z883,Z1732,Z2619⟩,⟨⟨(R u71 Z366 71),Z3866,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1077,(R u101 Z1939 101),Z2799⟩,⟨⟨(R Z519 u3 3),Z4108,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u57 Z1253 57),(R Z2248 u60 60),(R u64 Z3219 64)⟩,⟨Z696,Z1517,Z2383,Z3446⟩⟩,⟨⟨⟨Z156,Z3716,Z156,Z156⟩,Z910,(R Z1763 u97 97),Z2676⟩,⟨⟨Z440,Z3889,Z440,Z440⟩,Z1117,(R Z2059 u103 103),Z2839⟩,⟨⟨Z564,(R (R Z4162 u60 60) u124 124),Z564,Z564⟩,(R (R Z1339 u89 89) u122 122),Z2276,(R u64 (R Z3287 u60 60) 64)⟩,⟨(R u71 Z746 71),Z1539,(R Z2430 u103 103),Z3505⟩⟩,⟨⟨⟨Z264,Z3763,Z264,Z264⟩,(R u84 Z997 84),Z1843,(R u101 Z2729 101)⟩,⟨⟨Z460,Z4001,Z460,Z460⟩,(R u71 Z1165 71),Z2154,(R Z2909 u128 128)⟩,⟨(R Z597 u92 92),(R (R (R (R Z1390 u89 89) u92 92) u95 95) u123 123),Z2342,Z3333⟩,⟨Z788,Z1557,(R Z2485 u128 128),Z3572⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3805,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1028,(R u101 Z1901 101),Z2773⟩,⟨⟨Z486,Z4032,Z486,Z486⟩,(R u84 Z1220 84),(R (R Z2217 u105 105) u123 123),(R u125 (R u121 Z3132 121) 125)⟩,⟨(R Z651 u69 69),Z1501,Z2365,Z3388⟩,⟨Z811,Z1627,(R Z2567 u58 58),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R u1 Z6 1),(R u1 Z6 1)⟩,Z833,(R (R Z1656 u95 95) u128 128),(R Z2590 u113 113)⟩,⟨⟨Z334,Z3824,Z334,Z334⟩,(R Z1046 u5 5),(R u37 Z1911 37),Z2784⟩,⟨⟨Z492,(R (R Z4062 u60 60) u124 124),Z492,Z492⟩,(R u84 Z1225 84),Z2223,(R u125 (R u121 Z3143 121) 125)⟩,⟨Z662,Z1506,Z2370,Z3424⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R u65 Z64 65),(R u65 Z64 65)⟩,Z895,Z1751,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z386,Z3876,Z386,Z386⟩,Z1086,Z2022,Z2805⟩,⟨⟨Z526,Z4134,Z526,Z526⟩,Z1309,Z2256,(R u64 Z3266 64)⟩,⟨Z704,Z1528,Z2401,Z3455⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3725,(R u84 Z179 84),(R u84 Z179 84)⟩,Z935,Z1799,Z2685⟩,⟨⟨Z447,Z3951,Z447,Z447⟩,Z1125,(R u57 Z2074 57),(R Z2855 u103 103)⟩,⟨Z572,Z1355,(R u37 Z2294 37),Z3319⟩,⟨Z761,Z1544,(R u64 Z2451 64),Z3528⟩⟩,⟨⟨⟨Z287,Z3782,Z287,Z287⟩,(R u84 Z1009 84),Z1865,Z2757⟩,⟨⟨Z473,Z4011,Z473,Z473⟩,Z1182,(R (R Z2168 u105 105) u122 122),(R u57 Z2922 57)⟩,⟨Z609,Z1400,Z2347,Z3338⟩,⟨Z796,Z1564,(R u57 Z2497 57),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z859 u89 89) u113 113),Z1723,Z2594⟩,⟨⟨(R u7 Z341 7),Z3835,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1054,Z1931,Z2792⟩,⟨⟨Z499,Z4072,Z499,Z499⟩,Z1232,Z2228,Z3158⟩,⟨Z674,Z1510,Z2374,Z3433⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3706,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z902 84),Z1755,Z2647⟩,⟨⟨(R u1 Z398 1),Z3880,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1098,Z2049,Z2817⟩,⟨⟨Z538,Z4147,Z538,Z538⟩,(R Z1313 u58 58),Z2264,(R u64 Z3273 64)⟩,⟨(R u7 Z720 7),Z1532,Z2411,Z3477⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3752,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z945 84),Z1818,(R Z2694 u124 124)⟩,⟨⟨Z453,(R (R Z3957 u60 60) u124 124),Z453,Z453⟩,(R u7 Z1132 7),Z2117,Z2882⟩,⟨Z583,Z1363,Z2329,Z3323⟩,⟨Z771,Z1548,Z2466,Z3547⟩⟩,⟨⟨⟨Z293,Z3787,Z293,Z293⟩,(R u84 Z1019 84),Z1870,Z2764⟩,⟨⟨Z479,Z4019,Z479,Z479⟩,(R u84 Z1209 84),Z2183,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨Z626,Z1455,Z2351,Z3352⟩,⟨Z800,Z1572,Z2544,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3658,(R u1 Z37 1),(R u1 Z37 1)⟩,Z873,Z1728,Z2615⟩,⟨⟨(R u71 Z362 71),Z3841,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1074 u69 69),(R u101 Z1936 101),Z2796⟩,⟨⟨Z512,Z4077,Z512,Z512⟩,(R u57 Z1245 57),Z2236,Z3204⟩,⟨Z690,Z1514,Z2380,Z3441⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,(R u84 Z906 84),(R Z1760 u97 97),Z2659⟩,⟨⟨(R u65 Z415 65),Z3886,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1103,Z2055,Z2834⟩,⟨⟨(R Z545 u67 67),(R (R Z4155 u60 60) u124 124),(R Z545 u67 67),(R Z545 u67 67)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2273 u124 124),(R u64 Z3280 64)⟩,⟨(R u71 Z736 71),Z1536,Z2418,Z3500⟩⟩,⟨⟨⟨Z247,Z3758,Z247,Z247⟩,(R u84 Z952 84),Z1834,(R u37 Z2716 37)⟩,⟨⟨Z457,Z3976,Z457,Z457⟩,(R u7 Z1149 7),(R Z2141 u58 58),Z2901⟩,⟨Z594,Z1367,Z2339,Z3328⟩,⟨Z782,Z1554,Z2476,Z3568⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3793,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1023,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2770⟩,⟨⟨Z483,Z4028,Z483,Z483⟩,(R u84 Z1215 84),Z2195,(R u57 Z3013 57)⟩,⟨Z635,(R Z1472 u61 61),Z2359,Z3384⟩,⟨Z804,(R u64 Z1616 64),Z2564,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3666,(R u1 Z44 1),(R u1 Z44 1)⟩,Z884,(R Z1734 u33 33),Z2620⟩,⟨⟨(R u71 Z367 71),Z3868,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1079,(R u101 Z1940 101),Z2801⟩,⟨⟨Z520,Z4110,Z520,Z520⟩,Z1288,Z2250,(R u64 Z3221 64)⟩,⟨Z697,Z1518,Z2385,Z3449⟩⟩,⟨⟨⟨Z159,Z3718,Z159,Z159⟩,Z915,Z1765,(R u84 Z2677 84)⟩,⟨⟨Z441,Z3941,Z441,Z441⟩,Z1119,(R Z2060 u103 103),Z2841⟩,⟨⟨Z567,Z4163,Z567,Z567⟩,(R (R Z1340 u92 92) u122 122),(R u37 Z2278 37),(R u64 (R Z3289 u60 60) 64)⟩,⟨(R u71 Z749 71),Z1540,(R Z2434 u103 103),Z3519⟩⟩,⟨⟨⟨Z267,Z3775,Z267,Z267⟩,(R u84 Z999 84),Z1852,(R u125 (R u101 Z2734 101) 125)⟩,⟨⟨Z467,Z4002,Z467,Z467⟩,(R u71 Z1167 71),Z2161,(R Z2910 u128 128)⟩,⟨(R Z598 u92 92),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2343,Z3334⟩,⟨Z790,Z1559,(R Z2486 u128 128),Z3574⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3809,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1030,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2774⟩,⟨⟨Z487,Z4034,Z487,Z487⟩,(R u84 Z1221 84),(R (R Z2219 u105 105) u123 123),(R u125 (R u121 Z3136 121) 125)⟩,⟨Z652,Z1502,Z2366,Z3390⟩,⟨(R u1 Z814 1),Z1646,Z2580,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3635,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z840 65),(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 Z335 7),Z3827,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1049 u5 5),(R u37 Z1913 37),Z2786⟩,⟨⟨Z493,Z4063,Z493,Z493⟩,(R u84 Z1226 84),Z2224,(R u125 (R u121 Z3144 121) 125)⟩,⟨Z665,Z1507,Z2371,Z3425⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3699,(R u65 Z65 65),(R u65 Z65 65)⟩,Z897,Z1752,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z387,Z3877,Z387,Z387⟩,Z1092,Z2029,Z2806⟩,⟨⟨Z529,Z4136,Z529,Z529⟩,(R Z1310 u58 58),Z2258,(R u64 Z3267 64)⟩,⟨Z705,Z1529,(R Z2404 u39 39),Z3456⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3732,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R Z938 u3 3) u20 20),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u84 Z2686 84)⟩,⟨⟨Z450,Z3954,Z450,Z450⟩,Z1126,(R u57 Z2076 57),(R Z2858 u103 103)⟩,⟨Z573,Z1358,(R u101 Z2304 101),Z3320⟩,⟨Z764,Z1545,Z2457,Z3530⟩⟩,⟨⟨⟨Z288,Z3783,Z288,Z288⟩,(R u84 Z1012 84),Z1867,Z2758⟩,⟨⟨Z476,Z4013,Z476,Z476⟩,Z1184,(R Z2169 u122 122),(R u57 Z2926 57)⟩,⟨(R Z620 u5 5),Z1406,Z2348,Z3339⟩,⟨Z797,Z1565,(R u57 Z2499 57),Z3581⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3652,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z864,Z1724,Z2598⟩,⟨⟨(R u7 Z342 7),Z3837,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1062,(R u101 Z1932 101),Z2793⟩,⟨⟨Z500,Z4073,Z500,Z500⟩,(R u57 Z1239 57),Z2230,(R u64 Z3172 64)⟩,⟨Z675,Z1511,Z2375,Z3434⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z903 84),Z1757,Z2648⟩,⟨⟨(R u1 Z402 1),Z3881,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1099,Z2051,(R Z2829 u39 39)⟩,⟨⟨(R Z540 u67 67),(R (R Z4150 u60 60) u124 124),(R Z540 u67 67),(R Z540 u67 67)⟩,(R Z1314 u58 58),Z2267,(R u64 Z3274 64)⟩,⟨(R u7 Z722 7),Z1533,Z2412,Z3479⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3753,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z947 84),Z1822,Z2700⟩,⟨⟨Z454,Z3958,Z454,Z454⟩,(R u7 Z1141 7),Z2119,Z2886⟩,⟨Z587,Z1364,Z2330,Z3324⟩,⟨Z772,Z1549,Z2468,Z3563⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3789,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R u84 Z1020 84) u92 92),(R u37 Z1875 37),Z2766⟩,⟨⟨Z480,Z4022,Z480,Z480⟩,Z1210,Z2191,(R u57 Z3010 57)⟩,⟨Z628,Z1461,Z2353,Z3372⟩,⟨Z801,Z1577,Z2548,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,Z881,Z1729,Z2616⟩,⟨⟨(R u71 Z364 71),Z3854,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1075 u69 69),(R u101 Z1937 101),Z2797⟩,⟨⟨(R Z514 u3 3),Z4105,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u57 Z1248 57),Z2238,(R (R Z3210 u122 122) u128 128)⟩,⟨Z694,Z1515,Z2381,Z3443⟩⟩,⟨⟨⟨Z152,Z3713,Z152,Z152⟩,Z907,(R Z1761 u97 97),(R (R Z2673 u20 20) u60 60)⟩,⟨⟨(R u65 Z424 65),Z3887,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1111,Z2056,Z2836⟩,⟨⟨Z546,Z4158,Z546,Z546⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2274 u124 124),(R u64 Z3284 64)⟩,⟨(R u71 Z740 71),Z1537,Z2420,Z3501⟩⟩,⟨⟨⟨Z259,Z3759,Z259,Z259⟩,Z958,Z1839,(R u37 Z2719 37)⟩,⟨⟨Z458,(R (R Z3977 u60 60) u124 124),Z458,Z458⟩,(R u71 Z1158 71),(R Z2142 u58 58),(R Z2906 u128 128)⟩,⟨(R Z595 u92 92),(R (R (R Z1388 u89 89) u92 92) u95 95),Z2340,Z3331⟩,⟨Z785,Z1555,(R Z2482 u128 128),Z3569⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3801,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1025,(R u101 Z1891 101),Z2771⟩,⟨⟨Z484,Z4030,Z484,Z484⟩,Z1217,Z2201,(R u57 Z3014 57)⟩,⟨(R Z649 u69 69),(R (R Z1494 u89 89) u95 95),Z2361,Z3385⟩,⟨Z805,(R u64 Z1619 64),(R Z2565 u58 58),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3668,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z891 84),(R Z1735 u33 33),Z2626⟩,⟨⟨(R u71 Z368 71),Z3873,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1080,(R u101 Z1941 101),Z2802⟩,⟨⟨Z522,(R (R Z4111 u60 60) u124 124),Z522,Z522⟩,Z1290,Z2251,(R Z3237 u61 61)⟩,⟨Z700,Z1519,Z2388,Z3451⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3721,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z917,Z1773,Z2679⟩,⟨⟨Z443,Z3942,Z443,Z443⟩,Z1120,(R Z2061 u103 103),Z2843⟩,⟨⟨Z569,(R (R Z4165 u60 60) u124 124),Z569,Z569⟩,Z1341,(R u37 Z2281 37),(R u64 (R Z3290 u60 60) 64)⟩,⟨(R Z754 u95 95),Z1541,Z2435,Z3522⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3776,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z1000 84),Z1857,(R u125 (R u101 Z2740 101) 125)⟩,⟨⟨Z469,Z4005,Z469,Z469⟩,(R u71 Z1171 71),(R (R Z2164 u105 105) u122 122),(R Z2911 u128 128)⟩,⟨Z599,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2344,Z3335⟩,⟨Z791,Z1560,(R Z2487 u128 128),Z3575⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3810,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1032,Z1905,Z2780⟩,⟨⟨Z488,(R (R Z4047 u60 60) u124 124),Z488,Z488⟩,Z1222,(R (R Z2220 u105 105) u123 123),(R u125 (R u121 Z3137 121) 125)⟩,⟨Z653,Z1503,Z2367,Z3397⟩,⟨(R u1 Z823 1),(R (R Z1653 u92 92) u95 95),Z2586,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z843 65),(R (R Z1658 u92 92) u128 128),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z339 7),Z3830,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1050,(R u37 Z1914 37),Z2790⟩,⟨⟨Z496,Z4067,Z496,Z496⟩,(R u84 Z1227 84),Z2225,(R u125 (R u121 Z3149 121) 125)⟩,⟨Z667,Z1508,Z2372,Z3427⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3701,(R u65 Z66 65),(R u65 Z66 65)⟩,Z899,Z1753,(R Z2645 u123 123)⟩,⟨⟨(R u1 Z389 1),Z3878,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1095,Z2030,Z2807⟩,⟨⟨Z531,(R (R Z4137 u60 60) u124 124),Z531,Z531⟩,(R Z1311 u58 58),Z2260,(R u64 Z3268 64)⟩,⟨(R u7 Z713 7),Z1530,(R Z2406 u39 39),Z3458⟩⟩,⟨⟨⟨Z182,Z3742,Z182,Z182⟩,(R (R Z940 u3 3) u20 20),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u84 Z2689 84)⟩,⟨⟨Z451,Z3955,Z451,Z451⟩,Z1128,(R u57 Z2080 57),Z2859⟩,⟨Z574,Z1361,(R u125 (R u101 Z2310 101) 125),Z3321⟩,⟨Z769,Z1546,Z2462,Z3531⟩⟩,⟨⟨⟨Z289,Z3784,Z289,Z289⟩,(R (R u84 Z1017 84) u92 92),Z1868,Z2760⟩,⟨⟨Z477,(R (R Z4014 u60 60) u124 124),Z477,Z477⟩,Z1196,Z2170,(R u57 Z2927 57)⟩,⟨(R Z621 u5 5),(R (R Z1418 u20 20) u60 60),Z2349,Z3341⟩,⟨Z798,Z1566,(R u57 Z2503 57),Z3585⟩⟩⟩,⟨⟨⟨⟨Z35,Z3653,Z35,Z35⟩,Z869,Z1726,Z2601⟩,⟨⟨(R u7 Z343 7),Z3839,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1072 u69 69),(R u101 Z1933 101),Z2794⟩,⟨⟨Z503,Z4075,Z503,Z503⟩,(R u57 Z1242 57),Z2232,(R (R Z3183 u58 58) u61 61)⟩,⟨Z678,Z1512,Z2378,Z3437⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z904 84),Z1758,Z2650⟩,⟨⟨(R u1 Z405 1),Z3882,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1101,Z2053,(R Z2830 u39 39)⟩,⟨⟨(R Z541 u67 67),Z4153,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1331,(R Z2270 u124 124),(R u64 Z3278 64)⟩,⟨(R u7 Z723 7),Z1534,Z2414,Z3486⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3756,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z948 84),Z1828,(R u37 Z2703 37)⟩,⟨⟨Z455,Z3961,Z455,Z455⟩,(R u7 Z1146 7),(R Z2138 u58 58),Z2888⟩,⟨Z590,Z1365,Z2335,Z3326⟩,⟨Z773,Z1550,Z2470,Z3564⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3791,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R u84 Z1021 84) u92 92),(R u37 Z1876 37),Z2768⟩,⟨⟨Z481,Z4025,Z481,Z481⟩,Z1212,Z2193,(R u57 Z3011 57)⟩,⟨Z631,(R Z1469 u61 61),Z2356,Z3375⟩,⟨Z802,Z1606,(R Z2562 u58 58),Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,Z882,Z1730,Z2618⟩,⟨⟨(R u71 Z365 71),Z3861,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1076,(R u101 Z1938 101),Z2798⟩,⟨⟨(R Z515 u3 3),Z4107,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u57 Z1251 57),Z2241,Z3211⟩,⟨Z695,Z1516,Z2382,Z3445⟩⟩,⟨⟨⟨Z154,Z3715,Z154,Z154⟩,Z908,(R Z1762 u97 97),Z2674⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3888,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1113,Z2057,Z2837⟩,⟨⟨Z549,(R (R Z4159 u60 60) u124 124),Z549,Z549⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2275 u124 124),(R u64 (R Z3286 u60 60) 64)⟩,⟨(R u71 Z742 71),Z1538,Z2427,Z3503⟩⟩,⟨⟨⟨Z261,Z3762,Z261,Z261⟩,(R Z969 u67 67),Z1842,(R Z2722 u61 61)⟩,⟨⟨Z459,Z3999,Z459,Z459⟩,(R u71 Z1161 71),(R Z2143 u58 58),(R Z2907 u128 128)⟩,⟨(R Z596 u92 92),(R (R (R (R Z1389 u89 89) u92 92) u95 95) u123 123),Z2341,Z3332⟩,⟨Z787,Z1556,(R Z2484 u128 128),Z3570⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3803,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1027,(R u101 Z1892 101),Z2772⟩,⟨⟨Z485,(R (R Z4031 u60 60) u124 124),Z485,Z485⟩,(R u84 Z1219 84),Z2203,(R u57 Z3015 57)⟩,⟨(R Z650 u69 69),Z1500,Z2362,Z3386⟩,⟨Z808,(R u64 Z1626 64),(R Z2566 u58 58),Z3614⟩⟩⟩,⟨⟨⟨⟨Z61,Z3670,Z61,Z61⟩,(R u84 Z892 84),Z1749,Z2639⟩,⟨⟨(R u71 Z369 71),Z3874,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1083,Z1957,Z2803⟩,⟨⟨Z523,Z4112,Z523,Z523⟩,Z1291,Z2253,(R u125 Z3251 125)⟩,⟨Z701,Z1520,Z2392,Z3452⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3722,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z928,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u84 Z2680 84)⟩,⟨⟨Z444,Z3945,Z444,Z444⟩,Z1123,(R u57 Z2067 57),Z2847⟩,⟨⟨Z570,(R (R Z4166 u60 60) u124 124),Z570,Z570⟩,Z1346,(R u37 Z2285 37),Z3317⟩,⟨Z758,Z1542,Z2439,Z3524⟩⟩,⟨⟨⟨Z285,Z3778,Z285,Z285⟩,(R u84 Z1003 84),Z1860,Z2753⟩,⟨⟨Z470,Z4008,Z470,Z470⟩,(R u71 Z1174 71),(R (R Z2166 u105 105) u122 122),(R u57 Z2920 57)⟩,⟨Z602,Z1395,Z2345,Z3336⟩,⟨Z794,Z1562,(R u57 Z2490 57),Z3577⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3820,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1038,(R u37 Z1907 37),Z2781⟩,⟨⟨Z489,Z4050,Z489,Z489⟩,Z1223,(R Z2221 u123 123),(R u125 (R u121 Z3138 121) 125)⟩,⟨Z654,Z1504,Z2368,Z3401⟩,⟨(R u1 Z827 1),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z2588 u113 113) u122 122),Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488056 ok2488056)
