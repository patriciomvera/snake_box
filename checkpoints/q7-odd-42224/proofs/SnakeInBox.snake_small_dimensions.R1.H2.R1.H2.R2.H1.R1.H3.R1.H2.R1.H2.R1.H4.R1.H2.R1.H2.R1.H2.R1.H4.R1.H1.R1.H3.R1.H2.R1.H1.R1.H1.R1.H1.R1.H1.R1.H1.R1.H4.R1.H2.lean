import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12214460470) (lf 286725) (lf 286725)) (lf 35737416605737) (lf 53332555817045) (lf 3416479)) (node (node (lf 3422724115) (lf 139652204838996) (lf 3422724115) (lf 3422724115)) (lf 16711688361) (lf 1925283) (lf 3375425)) (node (lf 12819112095) (lf 125907840344261) (lf 139104396091627) (lf 3457393)) (node (lf 88859811084653856798556166) (lf 62128917192777) (lf 679987) (lf 98966247473176))) (node (node (node (lf 581639) (lf 138550948364346) (lf 581639) (lf 581639)) (lf 132503030833297) (lf 123709890978005) (lf 3227927)) (node (node (lf 3556941829) (lf 136355548954736) (lf 3556941829) (lf 3556941829)) (lf 106115557187757) (lf 1071984270166769830) (lf 3539273)) (node (lf 6509830161) (lf 12101532530700077023300) (lf 69826572574827) (lf 3219847)) (node (lf 10920940892388331929608) (lf 8855446076609906966672) (lf 206716307161192) (lf 98967321215016))) (node (node (node (lf 110511187435657) (lf 1867843) (lf 110511187435657) (lf 110511187435657)) (lf 169328347856932) (lf 8523603999) (lf 3490079)) (node (lf 86871620378758) (lf 105015911309471) (lf 132506789404841) (lf 3408215)) (node (lf 2617548835) (lf 1925339) (lf 140203773485287) (lf 11275395112)) (node (lf 1417261) (lf 120960776315028) (lf 208915598884956) (lf 98967589650476))) (node (node (node (lf 1140957193) (lf 15033172047) (lf 1140957193) (lf 1140957193)) (lf 12282405033) (lf 123710025212113) (lf 3391797)) (node (lf 14631026843) (lf 106115691421873) (lf 7315742763) (lf 3539297)) (node (lf 99517145063587) (lf 13758931085) (lf 132507192107217) (lf 14228185172)) (node (lf 3288719399) (lf 136904298930377) (lf 140203773386943) (lf 12080144436)))) (node (node (node (node (lf 872488965) (lf 15302311990) (lf 872488965) (lf 872488965)) (lf 35737416572945) (lf 6241869909) (lf 3547567)) (node (node (lf 1677893651) (lf 136354475212896) (lf 1677893651) (lf 1677893651)) (lf 1116998272919339160) (lf 130307766132933) (lf 3506497)) (node (lf 14966579351) (lf 125358017413317) (lf 139104396091621) (lf 3359091)) (node (lf 6715398561535624495238) (lf 101553901283135817486237712) (lf 991351) (lf 10201096216))) (node (node (node (lf 1630343) (lf 13893107776) (lf 1630343) (lf 1630343)) (lf 7084346957107568115856) (lf 139103322218709) (lf 3424537)) (node (node (lf 117110136316053) (lf 139654620758136) (lf 117110136316053) (lf 117110136316053)) (lf 139100906021037) (lf 62129454243881) (lf 3260747)) (node (lf 53330676293657) (lf 119311039013063) (lf 69826572574767) (lf 3441021)) (node (lf 11879653513) (lf 745555) (lf 8523849851) (lf 11274838056))) (node (node (node (lf 1155085) (lf 16912449603) (lf 1155085) (lf 1155085)) (lf 169328347742228) (lf 140202833862815) (lf 3309863)) (node (lf 1261021641035644936) (lf 140200551833775) (lf 132506789388489) (lf 3539287)) (node (lf 11476983971) (lf 6241787981) (lf 9372026984762365821102) (lf 12080701492)) (node (lf 59926672416781) (lf 6376022039) (lf 16980476092) (lf 11543371820))) (node (node (node (lf 3288604689) (lf 16107044943) (lf 3288604689) (lf 3288604689)) (lf 12953510041) (lf 123709622460577) (lf 3522869)) (node (lf 1279072873855795220) (lf 12953460897) (lf 1941739) (lf 3457383)) (node (lf 125905692598437) (lf 778319) (lf 132507191877809) (lf 1867911)) (node (lf 16040468655) (lf 1117015867454554312) (lf 140203706269886) (lf 116560312827956)))) (node (node (node (node (lf 4630618117) (lf 138550679928886) (lf 4630618117) (lf 4630618117)) (lf 91882494582086001678942224) (lf 6510321749) (lf 3326221)) (node (node (lf 5704425491) (lf 16107995248) (lf 5704425491) (lf 5704425491)) (lf 1414197357163462682) (lf 57731273252903) (lf 3227973)) (node (lf 4362346527) (lf 98531217785703672605851654) (lf 139104396091565) (lf 3375481)) (node (lf 57727112241189) (lf 132506252353741) (lf 8523800631) (lf 123155503644696))) (node (node (node (lf 40133852209157) (lf 126456722931776) (lf 40133852209157) (lf 40133852209157)) (lf 3959857203) (lf 1135028616763703500) (lf 3244315)) (node (lf 30238247673875) (lf 139100905971885) (lf 66528037642313) (lf 3211601)) (node (lf 123705863905425) (lf 8560226109437932765320) (lf 69826438291503) (lf 3383707)) (node (lf 10994520702001000833058) (lf 1531274456545771588) (lf 8523833451) (lf 116559507521576))) (node (node (node (lf 9961593105864873607174) (lf 15302459464) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1396146124410372118) (lf 1843297) (lf 3424553)) (node (lf 10805780617) (lf 1581121) (lf 136905372803273) (lf 3318163)) (node (lf 24741763391523) (lf 7315497029) (lf 62129856946225) (lf 12885426183)) (node (lf 103915728511141) (lf 1540295949250248726) (lf 139104060407996) (lf 15302230060))) (node (node (node (lf 10805715081) (lf 16912449615) (lf 10805715081) (lf 10805715081)) (lf 16711606425) (lf 1013431976714698912) (lf 3473719)) (node (lf 1302559) (lf 680003) (lf 1941613) (lf 3441003)) (node (lf 30239321546787) (lf 1827023) (lf 1085498367919390896) (lf 16107233392)) (node (lf 16040452263) (lf 1794139) (lf 3195139) (lf 131953475846196)))) (node (node (node (node (lf 1105927) (lf 116560715481146) (lf 1105927) (lf 1105927)) (lf 132504104607919) (lf 68725718556749) (lf 3260687)) (node (node (lf 5704458261) (lf 131956831289446) (lf 5704458261) (lf 5704458261)) (lf 104466222637210) (lf 13208400238713586106406) (lf 3375433)) (node (lf 2214797329) (lf 1646665) (lf 139104127393965) (lf 3473785)) (node (lf 57727112224777) (lf 132505178546321) (lf 2039929) (lf 136349643374616))) (node (node (node (lf 40134926016521) (lf 139650862661696) (lf 40134926016521) (lf 40134926016521)) (lf 3691405347) (lf 8523620447) (lf 3391773)) (node (lf 3691192343) (lf 140200686117051) (lf 132506789404901) (lf 3473749)) (node (lf 1008911880453079192) (lf 876635) (lf 140203907735787) (lf 3539327)) (node (lf 129205167038635) (lf 1531274456545656852) (lf 8255135803) (lf 131952670539816))) (node (node (node (lf 1302663) (lf 138551887888456) (lf 1302663) (lf 1302663)) (lf 1396180759362191382) (lf 12986944728738600452128) (lf 3309867)) (node (lf 3959644179) (lf 175926222913568) (lf 8855486620552901755048) (lf 3440993)) (node (lf 24741763391493) (lf 14832771277) (lf 13577312605488510795824) (lf 13422878792)) (node (lf 8707655931444491223180) (lf 123709622493337) (lf 1720444884832141422) (lf 138550008840236))) (node (node (node (lf 14027071633) (lf 126458065109076) (lf 14027071633) (lf 14027071633)) (lf 12148088985) (lf 1925349) (lf 3391803)) (node (lf 2080595991) (lf 46734143692805) (lf 68727060930605) (lf 3309935)) (node (lf 56628540153895) (lf 62127843418185) (lf 974931) (lf 16912539772)) (node (lf 35737416622125) (lf 14832853147) (lf 3285391) (lf 102266795671606))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13893025846) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62125695672361) (lf 68725987057755) (lf 3449251)) (node (node (lf 5570207763) (lf 15302656096) (lf 5570207763) (lf 5570207763)) (lf 16711688345) (lf 128658297356450) (lf 3408193)) (node (lf 14966595743) (lf 125908377215173) (lf 132507057873069) (lf 3482023)) (node (lf 100616656707747) (lf 53331750363153) (lf 1666398940255895602) (lf 100065759117336))) (node (node (node (lf 1122439) (lf 12885450816) (lf 1122439) (lf 1122439)) (lf 132504104607913) (lf 139103322218715) (lf 3277079)) (node (node (lf 5704425477) (lf 138554572243056) (lf 5704425477) (lf 5704425477)) (lf 139101174472891) (lf 1908841) (lf 3162443)) (node (lf 6510092321) (lf 12101532526851584983048) (lf 62129856929839) (lf 3375485)) (node (lf 10920940892388331913224) (lf 696403) (lf 25233924200) (lf 100066832859176))) (node (node (node (lf 110512261177481) (lf 15435874371) (lf 110512261177481) (lf 110512261177481)) (lf 169328347856916) (lf 105785658228184424664121374) (lf 3178789)) (node (lf 1253401) (lf 140200551866551) (lf 136904835915977) (lf 3424599)) (node (lf 2885984291) (lf 128657491869900) (lf 140203773485231) (lf 11543085063)) (node (lf 59926672416811) (lf 118761551593620) (lf 1711436586065690716) (lf 100067101294636))) (node (node (node (lf 2214731785) (lf 1867855) (lf 2214731785) (lf 2214731785)) (lf 12282405017) (lf 123709890961617) (lf 3424565)) (node (lf 2214813717) (lf 12953575601) (lf 7449960491) (lf 3359079)) (node (lf 99517413499043) (lf 15906611405) (lf 132507192107185) (lf 15033171975)) (node (lf 7449485359) (lf 123709622395033) (lf 17114710238) (lf 109963242962996)))) (node (node (node (node (lf 1409359877) (lf 126456051843126) (lf 1409359877) (lf 1409359877)) (lf 62126769446953) (lf 8389369947) (lf 3383707)) (node (node (lf 29138736029715) (lf 138553498501216) (lf 29138736029715) (lf 29138736029715)) (lf 1116998272785121432) (lf 1062977070777794724) (lf 3522881)) (node (lf 14966841503) (lf 125358554316997) (lf 132507057823949) (lf 3424627)) (node (lf 8486285992611741450374) (lf 101553901350691461298487312) (lf 8121147447) (lf 109961363914776))) (node (node (node (lf 1122313) (lf 116561118134336) (lf 1122313) (lf 1122313)) (lf 8855301943827497320616) (lf 139103322218701) (lf 3473689)) (node (node (lf 12080840853) (lf 139654889193596) (lf 12080840853) (lf 12080840853)) (lf 106115557138605) (lf 66527500755017) (lf 3293515)) (node (lf 53330676293649) (lf 119311039013061) (lf 69826438324327) (lf 3506557)) (node (lf 8560081976655523119240) (lf 679955) (lf 8389615723) (lf 109962437656616))) (node (node (node (lf 1140957189) (lf 13422420040) (lf 1140957189) (lf 1140957189)) (lf 12685058197) (lf 140202699612319) (lf 3326247)) (node (lf 1261025489527685128) (lf 140200551833759) (lf 136904835899593) (lf 3211615)) (node (lf 1368227) (lf 7315529805) (lf 9372022478413690945710) (lf 12214255623)) (node (lf 11068532859376786292772) (lf 6375923735) (lf 16980345020) (lf 13892943916))) (node (node (node (lf 5436219409) (lf 16107823216) (lf 5436219409) (lf 5436219409)) (lf 16711688375) (lf 1013431976714764496) (lf 3359031)) (node (lf 1279072873855795212) (lf 869299194305052832) (lf 15906726059) (lf 3506535)) (node (lf 125906229469349) (lf 909391) (lf 1085498367919587536) (lf 15435874311)) (node (lf 11745452199) (lf 1008925627771322520) (lf 140203706269886) (lf 123157382692916)))) (node (node (node (node (lf 2483200005) (lf 139650191573046) (lf 2483200005) (lf 2483200005)) (lf 106114751783085) (lf 68725987057741) (lf 3162383)) (node (node (lf 46732801122323) (lf 16644866168) (lf 46732801122323) (lf 46732801122323)) (lf 11585104749883086422042) (lf 61029808136231) (lf 3211591)) (node (lf 6509830175) (lf 113263121064070) (lf 132507057627309) (lf 3408249)) (node (lf 26940786663433) (lf 132505178579089) (lf 974951) (lf 15302066200))) (node (node (node (lf 40134925950981) (lf 131954281152576) (lf 40134925950981) (lf 40134925950981)) (lf 3557187619) (lf 1826911) (lf 3277083)) (node (lf 1677910035) (lf 864795044787683500) (lf 66528037642281) (lf 3375445)) (node (lf 123708011454617) (lf 8560262138234951729288) (lf 110620845065368920025317422) (lf 3408255)) (node (lf 10994736874783114616866) (lf 1531274456545771540) (lf 8523833435) (lf 123156577386536))) (node (node (node (lf 1187975) (lf 126457259802696) (lf 1187975) (lf 1187975)) (lf 1396180759362289702) (lf 53332690051105) (lf 3457321)) (node (lf 7969714099905612644488) (lf 175926222913568) (lf 136905372803241) (lf 3342687)) (node (lf 29139809902627) (lf 7315628109) (lf 62129856913457) (lf 12886007872)) (node (lf 130304812916909) (lf 1540295950055555094) (lf 2089087) (lf 126455380754476))) (node (node (node (lf 11879456905) (lf 16913129596) (lf 11879456905) (lf 11879456905)) (lf 12953493673) (lf 1013431976446263456) (lf 3506487)) (node (lf 2214846491) (lf 1613893) (lf 68727060930667) (lf 3309933)) (node (lf 56627600613411) (lf 1958095) (lf 1085498367650955440) (lf 16643981319)) (node (lf 16040583343) (lf 6376104027) (lf 3227907) (lf 136351522422836)))) (node (node (node (node (lf 73735) (lf 123157785346106) (lf 73735) (lf 73735)) (lf 132503030833321) (lf 6241820749) (lf 3293455)) (node (node (lf 29138736029701) (lf 136354877866086) (lf 29138736029701) (lf 29138736029701)) (lf 103366643761306) (lf 108203214782563847118569510) (lf 3424585)) (node (lf 4362346521) (lf 44535120453641) (lf 8855504637150434525356) (lf 3506553)) (node (lf 10920688686960707141640) (lf 132506252353681) (lf 206716307161192) (lf 138548666662936))) (node (node (node (lf 40134926082057) (lf 13422362691) (lf 40134926082057) (lf 40134926082057)) (lf 3691405331) (lf 6510338079) (lf 3440925)) (node (lf 3691175955) (lf 140200686117047) (lf 136904835916005) (lf 3490133)) (node (lf 1008911880453079184) (lf 12175328519692063703106) (lf 140203907735783) (lf 10200743943)) (node (lf 102816082649251) (lf 121510599237829) (lf 2072701) (lf 136350717116456))) (node (node (node (lf 1433735) (lf 139651399532616) (lf 1433735) (lf 1433735)) (lf 12819292327) (lf 1585320401457250336) (lf 3457325)) (node (lf 6107389979) (lf 175926222913568) (lf 9150634525732254580904) (lf 3473761)) (node (lf 29139809902597) (lf 15906513101) (lf 13577312605488242360368) (lf 1105999)) (node (lf 8707709974640019669132) (lf 136903762026697) (lf 1720444884832141406) (lf 100067638165556))) (node (node (node (lf 14027202705) (lf 131955623329876) (lf 14027202705) (lf 14027202705)) (lf 16711590057) (lf 1876131) (lf 3440955)) (node (lf 6375596055) (lf 46734412128261) (lf 68726792233005) (lf 3342703)) (node (lf 56628540137507) (lf 44535388905489) (lf 974899) (lf 17046757502)) (node (lf 35737416622121) (lf 14967070875) (lf 3293443) (lf 105565330604086))))) (node (node (node (node (node (lf 1335431) (lf 116560447045686) (lf 1335431) (lf 1335431)) (lf 35737416605713) (lf 6510321755) (lf 3482023)) (node (node (lf 1812127763) (lf 126458870415456) (lf 1812127763) (lf 1812127763)) (lf 16711491737) (lf 15906709733) (lf 3440961)) (node (lf 12819095707) (lf 125908377247941) (lf 139104127639781) (lf 3506545)) (node (lf 127005338443943) (lf 62127843385361) (lf 8523817079) (lf 102264782405656))) (node (node (node (lf 1237127) (lf 109964048269376) (lf 1237127) (lf 1237127)) (lf 132503030800529) (lf 139103053766869) (lf 3375385)) (node (node (lf 5704687637) (lf 139654083887216) (lf 5704687637) (lf 5704687637)) (lf 103916399665325) (lf 66528037642343) (lf 3195211)) (node (lf 35736342700049) (lf 12101532530700077023240) (lf 69826572574823) (lf 3391869)) (node (lf 11879653543) (lf 6107603027) (lf 16712016089) (lf 102265856147496))) (node (node (node (lf 110512261243017) (lf 16107044931) (lf 110512261243017) (lf 110512261243017)) (lf 1387137825643986964) (lf 140202833862875) (lf 3211559)) (node (lf 18143619768341) (lf 140200551866543) (lf 136904835915945) (lf 3473751)) (node (lf 2886000675) (lf 1679437) (lf 140203773452463) (lf 11543830572)) (node (lf 59926403964965) (lf 120960574849172) (lf 208915598770268) (lf 11543273516))) (node (node (node (lf 3288473609) (lf 1867983) (lf 3288473609) (lf 3288473609)) (lf 16711606453) (lf 123709890961569) (lf 3473717)) (node (lf 6241394715) (lf 12953559217) (lf 13355992209000642732074) (lf 3408231)) (node (lf 125906229436579) (lf 663631) (lf 132507192074449) (lf 15033491552)) (node (lf 7449468967) (lf 136904298930329) (lf 17114710206) (lf 12080242740)))) (node (node (node (node (lf 2483101701) (lf 131953610063926) (lf 2483101701) (lf 2483101701)) (lf 62125695639569) (lf 53332555767885) (lf 3178761)) (node (node (lf 46730922074131) (lf 139653010145376) (lf 46730922074131) (lf 46730922074131)) (lf 1531963) (lf 1892455) (lf 3547567)) (node (lf 1318945) (lf 1630279) (lf 132507057823917) (lf 3539315)) (node (lf 1384489) (lf 123709085556937) (lf 8523800679) (lf 10201194520))) (node (node (node (lf 22541129293829) (lf 123158187999296) (lf 22541129293829) (lf 22541129293829)) (lf 8855301943827363070096) (lf 139103053717709) (lf 3490073)) (node (lf 14228324501) (lf 139101174472885) (lf 66527500754985) (lf 3342667)) (node (lf 123705863954585) (lf 8560262142083443769540) (lf 61030076833839) (lf 3539325)) (node (lf 1400875) (lf 1744981) (lf 8389615707) (lf 11274936360))) (node (node (node (lf 3020005381) (lf 116561655005256) (lf 3020005381) (lf 3020005381)) (lf 103366241058964) (lf 1008928926708908190) (lf 3375401)) (node (lf 1261025489527668744) (lf 7084410014100092207262) (lf 136904835899561) (lf 3244383)) (node (lf 1400995) (lf 5436448781) (lf 1974385) (lf 12214919222)) (node (lf 103915728511147) (lf 1540295950055653446) (lf 139104060407996) (lf 116559775957036))) (node (node (node (lf 82209907429036952849055752) (lf 16643981391) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12282306713) (lf 8302034753247350751392) (lf 3408183)) (node (lf 1279072873453092876) (lf 565315) (lf 1958123) (lf 3539303)) (node (lf 125906229502117) (lf 1712335) (lf 1085498367919587504) (lf 15436144742)) (node (lf 16040452267) (lf 1117012018828214424) (lf 3162371) (lf 15302295604)))) (node (node (node (node (lf 4630683653) (lf 109963645616186) (lf 4630683653) (lf 4630683653)) (lf 132503030849709) (lf 6510321741) (lf 3211535)) (node (node (lf 1677893637) (lf 16913301628) (lf 1677893637) (lf 1677893637)) (lf 105016045559963) (lf 13208400242012188368966) (lf 3227975)) (node (lf 35736342749209) (lf 1035941177416278150) (lf 139104127590605) (lf 3424633)) (node (lf 57727649128487) (lf 132506252353737) (lf 7986798647) (lf 126454038577176))) (node (node (node (lf 22541666230281) (lf 136352327729216) (lf 22541666230281) (lf 22541666230281)) (lf 3557187603) (lf 6510338139) (lf 3326235)) (node (lf 30238650343447) (lf 1135012671898681516) (lf 62129453998121) (lf 3391829)) (node (lf 123708011454609) (lf 8560262142083443769480) (lf 110621361574202983892762670) (lf 3441023)) (node (lf 102816082665643) (lf 1531270608053633044) (lf 8523833403) (lf 15302197288))) (node (node (node (lf 1302673) (lf 131954818023496) (lf 1302673) (lf 1302673)) (lf 1396180759362289686) (lf 1585320401457348688) (lf 3522857)) (node (lf 1269787) (lf 21475369008) (lf 132506789159081) (lf 3375457)) (node (lf 29140078338083) (lf 7315496973) (lf 62129722695729) (lf 1105987)) (node (lf 130304812884133) (lf 123709622493385) (lf 69827243663455) (lf 131952938975276))) (node (node (node (lf 14026940553) (lf 123159530176596) (lf 14026940553) (lf 14026940553)) (lf 12953493657) (lf 1013430876934635680) (lf 3522871)) (node (lf 2214846487) (lf 46734412161093) (lf 68726792478765) (lf 3211631)) (node (lf 30239724216359) (lf 1712209) (lf 1085497268139327664) (lf 16644104312)) (node (lf 8781505959783715651750) (lf 6376087579) (lf 3252619) (lf 138550545711156)))) (node (node (node (node (lf 188423) (lf 15302344762) (lf 188423) (lf 188423)) (lf 106114751766673) (lf 8389369941) (lf 3326223)) (node (node (lf 46730922074117) (lf 138553901154406) (lf 46730922074117) (lf 46730922074117)) (lf 104466155389082) (lf 13208400242012120989734) (lf 3457353)) (node (lf 6509830169) (lf 57729259986953) (lf 9298226494919463764140) (lf 3539321)) (node (lf 10920940892388331929636) (lf 8265082710607389065360) (lf 206716307161192) (lf 139648178307096))) (node (node (node (lf 79790579942186610048679940) (lf 14227767363) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3959840803) (lf 69825498701855) (lf 3490077)) (node (lf 3691241495) (lf 140200686117039) (lf 136905372803303) (lf 3539285)) (node (lf 1008911880453030032) (lf 1794253) (lf 132507192058031) (lf 10201653272)) (node (lf 1053937981860438178) (lf 120960776315076) (lf 1711436586065690716) (lf 138549740404776))) (node (node (node (lf 927837191354318982) (lf 14227767375) (lf 927837191354318982) (lf 927837191354318982)) (lf 104465886920854) (lf 1585320401323032608) (lf 3178801)) (node (lf 10404369013426501148690) (lf 175926222913568) (lf 1925227) (lf 3490145)) (node (lf 29140078338053) (lf 14832738501) (lf 13577312604388730732592) (lf 1695879)) (node (lf 8707709976289488437388) (lf 119311307448473) (lf 1720444884832075870) (lf 102266661453876))) (node (node (node (lf 7674638256168252833928) (lf 136353669906516) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16711590041) (lf 1925351) (lf 3522875)) (node (lf 10551960966121102983190) (lf 11953868503918561476612) (lf 13429734148749316948012) (lf 3408241)) (node (lf 56628540203047) (lf 62128917192781) (lf 1007699) (lf 92369177608216)) (node (lf 62125695688745) (lf 122060556427418) (lf 3326211) (lf 12214362166))))) (node (node (node (node (node (lf 1327238) (lf 123157516910646) (lf 1327238) (lf 1327238)) (lf 62126769446957) (lf 68725718605909) (lf 3514795)) (node (node (lf 1220629) (lf 131956428636256) (lf 1220629) (lf 1220629)) (lf 864791196094234776) (lf 15638241477) (lf 3473729)) (node (lf 14966579355) (lf 116561924391109) (lf 139104127639725) (lf 3539313)) (node (lf 127005875314855) (lf 62128917192721) (lf 8121147495) (lf 105563317338136))) (node (node (node (lf 1368199) (lf 12885549120) (lf 1368199) (lf 1368199)) (lf 132504104607889) (lf 123709890928845) (lf 3408153)) (node (node (lf 46732801122309) (lf 138555109113976) (lf 46732801122309) (lf 46732801122309)) (lf 139100906021045) (lf 62129454243913) (lf 3244363)) (node (lf 53328528744465) (lf 12101532530700077006856) (lf 62129856897071) (lf 3416479)) (node (lf 15637749927) (lf 5704933395) (lf 16712007896) (lf 105564391079976))) (node (node (node (lf 756688309946753158) (lf 16643981379) (lf 756688309946753158) (lf 756688309946753158)) (lf 1387137825643986964) (lf 123710025195679) (lf 3227943)) (node (lf 1261025489527685140) (lf 140200551866527) (lf 136905372803301) (lf 3490135)) (node (lf 1351843) (lf 5436448837) (lf 8855513644349823500462) (lf 12080021511)) (node (lf 59926672416805) (lf 990910679573102740) (lf 16980476124) (lf 109962706092076))) (node (node (node (lf 5435957257) (lf 15435874383) (lf 5435957257) (lf 5435957257)) (lf 12953510057) (lf 123709890896033) (lf 3506485)) (node (lf 6241394709) (lf 12953559201) (lf 16040960235) (lf 3424615)) (node (lf 99517413531813) (lf 647239) (lf 132507192074417) (lf 1867783)) (node (lf 12819243183) (lf 136903761928345) (lf 17114579134) (lf 13893009460)))) (node (node (node (node (lf 4630585349) (lf 136351656640566) (lf 4630585349) (lf 4630585349)) (lf 62126769446929) (lf 68725987057749) (lf 3244301)) (node (node (lf 3556941843) (lf 15436906598) (lf 3556941843) (lf 3556941843)) (lf 1414197357163462698) (lf 61029942616103) (lf 3195205)) (node (lf 2214846489) (lf 6912811079) (lf 139104396091597) (lf 3252619)) (node (lf 26940786663461) (lf 132505178579145) (lf 1040503) (lf 116558433779736))) (node (node (node (lf 22541666164741) (lf 15302393920) (lf 22541666164741) (lf 22541666164741)) (lf 3691421747) (lf 1008927827197329612) (lf 3522841)) (node (lf 1237015) (lf 139101174472877) (lf 57731273269289) (lf 3178833)) (node (lf 123708011454623) (lf 7969930299079227113608) (lf 69826438324271) (lf 3359103)) (node (lf 58827026571307) (lf 51132995624981) (lf 8389615675) (lf 13892911144))) (node (node (node (lf 9887797121270329483268) (lf 123158724870216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1499191) (lf 1144036915530023070) (lf 3408169)) (node (lf 10805780629) (lf 9371810785588751483038) (lf 128108474212521) (lf 3277151)) (node (lf 1351717) (lf 6241755205) (lf 62129856946281) (lf 12483354682)) (node (lf 130303739125925) (lf 1540295950055653398) (lf 139104060407996) (lf 123156845821996))) (node (node (node (lf 14026940557) (lf 16644694136) (lf 14026940557) (lf 14026940557)) (lf 16711606441) (lf 1013431976714764448) (lf 3424567)) (node (lf 1279072873855746060) (lf 581699) (lf 16040943787) (lf 3359083)) (node (lf 1368103) (lf 1695943) (lf 8892402629997261095088) (lf 16107044871)) (node (lf 12819226791) (lf 1117015867454455960) (lf 3187075) (lf 126455917625396)))) (node (node (node (node (lf 4630814725) (lf 13893058618) (lf 4630814725) (lf 4630814725)) (lf 132503030849705) (lf 8389402717) (lf 3244303)) (node (node (lf 3556974613) (lf 17047519358) (lf 3556974613) (lf 3556974613)) (lf 104466222637226) (lf 13208400242012188368934) (lf 3293511)) (node (lf 53330676293663) (lf 126457663250566) (lf 139104127590573) (lf 3449251)) (node (lf 57727649128485) (lf 123709085524113) (lf 974903) (lf 131951596797976))) (node (node (node (lf 40133852274697) (lf 138551351017536) (lf 40133852274697) (lf 40133852274697)) (lf 3959873587) (lf 69825498701915) (lf 3375389)) (node (lf 2080579607) (lf 106115691405495) (lf 66527500509225) (lf 3424597)) (node (lf 864779649745617040) (lf 8560262142083443753096) (lf 132507192090855) (lf 3506559)) (node (lf 102815948431523) (lf 12544200348022960848916) (lf 8255266875) (lf 126455112319016))) (node (node (node (lf 1433745) (lf 136352864600136) (lf 1433745) (lf 1433745)) (lf 11437512780695877238806) (lf 1585320401457348640) (lf 3195179)) (node (lf 3959676955) (lf 21475368992) (lf 136904835670185) (lf 3408225)) (node (lf 29140078370853) (lf 14027432133) (lf 13577312605488510992432) (lf 13422362631)) (node (lf 8707709976289488486564) (lf 136904298930389) (lf 14093884496544902529118) (lf 136350985551916))) (node (node (node (lf 11879587985) (lf 15302557780) (lf 11879587985) (lf 11879587985)) (lf 16711688373) (lf 1892581) (lf 3359035)) (node (lf 6375612447) (lf 42336097181701) (lf 68727060930637) (lf 3285391)) (node (lf 56628003282983) (lf 53331750395977) (lf 1007735) (lf 16912449543)) (node (lf 1450033) (lf 14967087323) (lf 3260675) (lf 139650057355316)))) (node (node (node (node (lf 319495) (lf 131953878499386) (lf 319495) (lf 319495)) (lf 132504104607917) (lf 8389369933) (lf 3457297)) (node (node (lf 46732801155093) (lf 139653412798566) (lf 46732801155093) (lf 46732801155093)) (lf 106115557187765) (lf 16040911015) (lf 3490121)) (node (lf 4362346513) (lf 44535120437257) (lf 1957999) (lf 3187075)) (node (lf 10920940888539839889416) (lf 8855378520966094717072) (lf 25233924214) (lf 94569274638376))) (node (node (node (lf 79791760605864921497911300) (lf 15033172035) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1482805) (lf 8523604059) (lf 3522845)) (node (lf 84022336846697872777953286) (lf 140200686117023) (lf 132506789404873) (lf 3359063)) (node (lf 1335331) (lf 1925325) (lf 140203907735727) (lf 11274616839)) (node (lf 1053944579064422562) (lf 990910679573102740) (lf 208915598884972) (lf 139649252048936))) (node (node (node (lf 1187857) (lf 14228774996) (lf 1187857) (lf 1187857)) (lf 12953510069) (lf 123710025212121) (lf 3375413)) (node (lf 12483543195) (lf 12953575613) (lf 7449976939) (lf 3514795)) (node (lf 10773096719422698307588) (lf 15906480325) (lf 132507192107241) (lf 14227767303)) (node (lf 3288719403) (lf 136903762026649) (lf 1720444884563640414) (lf 105565196386356))) (node (node (node (lf 1543675923) (lf 138552693194836) (lf 1543675923) (lf 1543675923)) (lf 12953395353) (lf 1892515) (lf 3350935)) (node (lf 10805829787) (lf 117111747322053) (lf 132507057873125) (lf 3441009)) (node (lf 88858040197222780681601030) (lf 53331750395921) (lf 1007667) (lf 94568200896536)) (node (lf 62126769446959) (lf 1810525) (lf 3350935) (lf 109963377180726))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x181630286529557243c2d049bb9376168a554c589074616844d083b28ca31c5c3284aa781322a5a552c96508b92a8e0d182db11f723ec3284aa1870204a419382db11f61a6a54fc38108b91a9e353833a953b046c16b493992721ad254dc453018d2a6610582dc952f04745484a9585e60ee2549c4cb0b4d2a4601d80cc9193168c46488ee951f027c1da4a8d8b0e2a2e25585a091e323c42cf4a8989aa15d2354c8f10b4517e619d85f90d512a1e0ba8252950b00ec2d180c90e362a0e36f862c9503031c53fc2d314fb23ec3144a7b846224aa53cc59502f2094a53bc58b0b4129d600e801f04ad26062bf857b130129ce0bc84af033d29c609489690b7d29be464824094db10941e243c788520f5c1e34a6b813e092235fc7310d7d29a615b829894cf0fe40704a65919a16fa531c3050779298629c8a5f8a0215aa52ec5850b3d296e22285e294b3043416b472f8e5e1cc432f4217842e017252bc47f000d295629d85e294a7089c10c805c94a30af42f24a4f8a02293628783428d4716142ce45ef8bde1a8c19d4a4b8a4a10e42ee4a4984aa094c05d817d02f623e2523c29907f617aa522c5a90b7d290e38b8728827b164429284a9117d04e609c80550279018e032806305b5177e04f82430b020ed22eec5df0aee1772520c5b5051d28fe2bd857f0bb528f625b85a2947714fc10b857294731ca435bc7170d6d28de2c88254946b06dc14b49ed8afe17024eec9ed13b928ce27885ce8c7b1a9419d46078c0e18f2518c2c5058e0172517c5790b3d18063008660945b10e42ed4a2b858a0a5a514c4d10b4d289e18183c6944b27e41854a238d0a180e3018715143d18063008713143d28861ca83e308e9287e2c5859e943b255c3914a1b857a0afc02e4a198e52171250bc1b703ad28562528a138f6a284623b87b6941f0d741854a0d8562282e0b1824c8c731c9c31c4a09934e0922503c2b10ba314442e84a0589e215ba501c4a5140326f43c949ff843614442ba49fd8b12167a4fdc5cf0a2e1e4a471c5c708f2238a4fcc35f06ba171a4fbc3e10b4d27d628485c693e7228c28b85c693e314ec2f249ef849223de47b866093db274c199833506020e824f5c58b139527a620e89e78b5e17024f2c57d0b8127764ee89c693c71adc38b863a93c31804389859e93bf1d4c481882e93bb0cd419982ff0741276e2c5822f125209124ecc2bb0bc9275e0f3810100b92756302866493a70db41b783348c7f182431f465b8e06196a4e8c74512061f424e7c7ed0e92240a4e6c6010dae11724e5c2db13931a1430187150b3d271e19a833306ae0c2a4e2c45d0c061b624dac5171369270e09980d293830e8c1da49bf8a2217224dec4770f2926ee47e82da9373180c38a859c924f0b6c345c9270d1526de23b87ee936b0abc2e449b38ee2001a4d8c775000d25864b086b4935f0ffc1e049ad8e92001a4d5c7b50e82240a4d4c5170b91269e4638682934b1d1400346578e42195a4d1c7930e7a240a4d0c8e50e25267e28b85ce933b09e44cdc27f0fbd2666142899784f21fca4cac3e707ba21f24c9c4a50b3926463b0885f00b9263e3a98006931b1d3c003498b905e04cc4414989855a172a4c3c27504f21e9a4c2c27d04f21eea4c1c2230ae526064ae82d4928f14144a3497f8976169a4bec9570da925ee08380e092f30d74184497784021f1a4bac0c70cd719ac398862492e7014419d86150e421a924b8c2d7120e09524b7c4c70b4d25b628485c892d710cc2f34969922a0b724b3c45712cb1a2436ec6df0db9258e22b872512c31c9c36b495f92261bf24aec5d91287250c39746e78e2e1b9a33ac6090ce9077602481dc92b71044091845692b3048c16c49578e621cba4aac6e70e2e1cd24a9c7170e2925463718496929f10e422b494d82360b724a5c7350cdf1c5c33749498e6a1b0e38b86c2928f14541a1494589e217224a1c7310d012506286822103ba01bc2ba493f8c1219a249ec0c91277198449cc7270c4d24de2c185c10e121cc43914935923a199a499c41d0b8124c63848582925f014401f86130e3e183230ec3ff0b8917fe02885ff0c3924b620b84569257055c12049298cd2249e2d086090e39249614087aa92470e8c2c1492182520b5a48fc8d70e51247630386ba923708c41214919922a0b5a48bc12905ae170448ac68312271c9c3924911873611c2487c9050e212436091890092171cc437149098b2a08040bc82d304a6241e34089058e6219aa481c47b000d24062d088ff85ae23f638a88fb8e2e1a1247cc00300a217c4390861491ef180447ac68305a52056118822f102a0b0c3ff460f81de03a402780d90c1e17d600185f38bea17ca479c5a111e31c4c3008661048523be118824091db08bc12048eb845e090a474c6090d15239e15d82c30565239639386b491c7108c215834291c3015402b82cc91bf000c19d85f30e1e1a9a46ec4290b8d236e15685c891b30d0421848d78c06198a46ac5af0b7d234e1cd82250ae517f600185ff0bf923462df88cf8b3a233639287270e25232e335825491931c4c463c7270cc1231603488c380a20844309871f0cb9230629f85e4917f05e424b48bd8b2e02e41e848bb817a10ec45cc3cf0b02095245bc405086a115a45ac80b094a2032459c303077922c644788af894a2242456c20705a9) (q (ReplayFast.packedGroup 6 0x1fb25dcc0c90cd614d25dbc23715822a725dac11b013208045d9c2dd0d0a18bc05c80c6976300ec16e8baf94fa03325d6c4bd0b4d2eae2c8825297531eb43d488f8974f07fc2798972974b0e6c2ba436f86de1a5c47c4b3b888a0ff258ec22f0e42090c57ec8c70cd92af6161829c950b08cc11a85f48ec30d8c1af83c48e630b0c14b47278b8a16fc205841f0b561a9a390c22f04a91c7e11782528e2f12dc542470f846e2422386c59717491c2e3b280068e071de400347018e7a001a37bc74d000d1bc63b080068ddf1da400346e98ef6001a36fc741000d1b463ac80068d8f1d741a146978eb6001a33fc019000d0dbe3aa8006862f0dbc18b431386de0c4a18ac36f06290c461b382ef0621192e33f864a8c6b19fc31a46118cfe184219dc6d106750146368805080071b4400146958da21a5a2fbc6f70bed191e38786468c431c3c310468f8e1e1a5231ec7210c7917c639085f08d1b1c8434746138e3e184a32ac68d0ca9186e38b861a8d371c5c34d46798e4e19e207ec6df01f91aae36f86c68d3f1b7c34f406d8e0601b234ec7030e01190638186e88c3f1c0c34e46178e62185a2c1c70d0b05186e385858289cb1bc427246178dde139219dc6ab067503f632080fc80db187c03640518c360142309c61300a117ee30b8050800717ec00145f78bee000a524c593149128de58e8b3a925f007455e48bb8b2e22ea352c36b0d49152600d892e8a6b08dc51b417f803e05fa05fc01d017d060600f818087130d941c4453386d614ca221c36b0a690e7e1b4844285fb0bb417e403f803600fa01ec01b00790c46010831087170d941c5437386e62bf2023c023008d0db61b6839e873b0db41ce43a186da0e82060c0250181062e013818a8a8f0dcc2a34189804e0622227c3730a910dc61b8844e889b0dc4226454b86e6152a57dc1ed15f52e961d180b9079d186630c8050961710745854ba3881e17025d0c2350466056c2fa4b9f813e246a5cec0b904ad17c62f88002833f05e40cf4b978966224233ec68d0cf9275e11886a88cef1cc433b407780ee275a588c2311731190e2d4858513c216f22f6c4450bcd057e001815f0bda1c7c32143af8b122c4411888f1075e16bc1188b970b3d2e6e38989fc973316244784b9792621c425aec41d16b92e5625b85a08c0308bc3008242972708bc2c5859f0c161c425c8c221042a01725c7c91b171b197c498c73112612e2e2078b108be7000c2f986308d4b0cec29986a50e421bd25c4c9570e212ade33485a08d6b0fdc2f346698e3a1c4c34687270cd21ad44eac9d50485205e55b85c08dc71cc437184948e9f205c3a74b878a7217925bec5a916fa1a8a5c2c35906c615c24c9c58713252e0e2c48b10970314342454b7f8b422df646685c296f70ae414b4b79888210fc4b94b77813e0e8c5624b7588ee1db25b9c16909152dc63898b6f8e4e1ad458f45418a821792585c0a516152db628f855a96d7029448d4b698b3a2c5450a4b678b52170230cc6f70c312d961e5849896c705bc28f84a096c308bc53c4b5f8a2615c25aec0a51601248e05283ff16011c2638887310e12248a5adc58b045e02944784b5985420ae41754b57897e2d5629d857292a31cc44a84b53814a2bb24d0c3a31342167a5a8c1b9052d2d3e122865303392d363298244969702945a4c58b0b3a1c74346866911d52d1e2be85bc94330ffc38ac59d0e2a1c5c50c4b4585e6021c1db4b4388ee1ed25a0c3ff16112cfe404847710152cf63b68006948716a45214b3b8ae615d41b184e706852ce644c8b3788ee224259ac4770f252cce05783ce96630d741ac832c9197162c11788ca965f055c3da4b2d804e00a42504b2b845e24aa594cb29096e12ac3db4b298f5612b44294b27814a2aa2592c2c905960172581cb03105d2c8e4f085c49643029412186bb8cce1b7c35d8b1f87460eca58ec37306da15ca58dc7150e261c5c39387290d6a17042be83b096330e8c1e84b1789f2224257fc4771011198e1c0855c8cc32bfc49586610cc61c9c38b87130e52167c2bb85c0962b12cc2ce4b1388ee2212588c9e113cd2c3e4428b0d88ee220a585ca4304852c262d48585160f27842e04b0588ee22623a7c74f00b92c0e23b883096032bfc47882430aee290e3318a430b812bfe2bd89e113d92bf623b84790a952bee27781bc95f316a42ed4af78e3e17b400146918e1e1a4257ac0b9019126864d083b095e7227c2ca8812939b165c4094725939a1c92578c66b01952bbe24c890b0e452bb61218935926a0eca575c8e905ad2ba62cf87130e4e1ad405289d511e12b9e2d78ae5882e1702356c6ad06752b8e55a8ae1920e0b5a56fc4e70ae52b76152824c95b713444fb4ad994fe032a56bc62d01992b56117825695a72b1c04b862d8c5a1b7c333824295a31dec4818896959f10941fe4acd87060c924f0c9e10e492b2e47f859e95932b1451c85c0958f025c06649c5938a1c52562c40f07652b0e11b82d31583241c55a4abf8afa0eca55ec0b5016223e255dc24513ab16041d9465393aa194a55cc5c3156f28e41d94ab58172165c12a421d861e1262109c21d04260172314c6290e2e1b6454f462f8e2e18a2304c6090c5d185630a8050956724ec0664ab1861e1252465ca6f0b41182e30585970172232a557c6850cde29e2556c4c30b4d) (ReplayFast.packedGroup 6 0x7cc2a34bed8ca62fb268fc5070685347608183709273046c1d98939018d346e1058aaf05a91c16208838102461c125d8c12904162ec268cc3cf182a031a68bc11d018d33be1878cee86bb0d742454d158d561baa689c4290b951c1622e87050ab91b6e30f86da9a23082c5f6497992f20f02687c9f90611343648584989a170f741e14d098ff216bc4084d07822e0b5a682c55d175f1a7434341f183de07c42f241eb813627bc16e800d175d05260f58148844b16440528b1c829305240de4217844a085a18ac5a7097a134418a417382e61ef426688949a071a043428687121618bc34e8495019a0c6c2ad45df918e23942ef4bff85e60cba314ccdf0c5e1a144a641738c52128c44a84bb0996227442c817315061a7c48e86ab00760264548810d0b260e8c1878b1f064a0f341ff8bfe82e722542658859007612ec44e8bc9114602642518689129a20dc0b980c9017209ac408417390e221243bb8172998b056c66241738c4e239430480990b262c7c20481729a030424060468f8d1e1a9a314c8951116131c26584cd1146216431487bc99ff0e5419b4cfd82f229e424d8cfb8c8219c267cc309077933de0178095019933d62bf85d899e702dc05988f899e308e411d85f099df12bc2ca817909321bb437586750d5629e42c083cc96bf08841c98b5e99db02a456e4ceb86060f0a51cc2c3170d25a64b485c48a87150c2f2495f948a257c2ab45238b8228e458f4173861e00ec35086c90dda0c8c1928b190932125417c82f5070a02cc05b81730a4533a6257830f0b260c941ba856b0a3e1252673c58f0872175a672c5bf123e0902671c593136d33861ca83e108e918d631a86ac99bf026408d8a90922f103c48b4cdd883a2c2266dc6bf0e19336639486b7076132fe4308cbe99af11dc59ec47b167933565c485da81e703cc16b4cd389c20a3a37bc80908f61bda34bc69710c503ce079829099a3078c3524a87846e2a1a667c237016a0952666c5390bc51a5e23d8696999711c4237839507d933261008ca4998f207423d898c998708c4474893f18da31bc635891b04821854045809b1985331630a8cc382a617c2379c4df0bb113f611b8a78867713f419d86f2997332e44414cc1874a0ec2297c52f0bb132fe3b1883f12e532f623d86e8997711ec4d94cb988f61c2a65bc03b064932d620c84f70b7932ce53a874a9963145c3cf4caf91fe2972656c2070f3d32ae09285fa99532a9c47e8a5c994f068c0a081a0994b04a416d487390e60d0a651c23117a9328623b887890bf217c1a14c9f936e1fb2526cc9b1499046601a811901993276288851910d5326e284851510d721ac1a14a4d912221945264c798a2231e264cc7f10a121fb264bcb9f0fd9305e3ea85090fa115e63418579182d325621985e299272a143534a339466155a5fec55d17fa0e1c30a4c9184620a42647c12305ad32362c28c8b896632261058c878b3a321638e8c8391d20b52291c5f10bea185429186a68803100422b4c81803a006c0654c7f86920d1c1dc4c7d8966168c38e8c7b91d2307263cc517112131de541868905ad31d61b2836908b531ce0f2855a86fb0df4206845498e30ecc1a783b4937712cc10589ba98df045416b4c6d83f60b52635c20918d3049416d40fb822a03ec0634c67874a0fcc1d94c6581ee176a631c36b06d2175a630c2f112612ff62ae855706fa2ff262fc5b50a5217623d7c7af0685317604f80b9163901d6199832d00ea011a62dc09f186d31662d38c57898e1ed262ac6831241314e6088c5192860b5a627c89508f61c0a626c6d508ad312e1f08a929893171c623c509112531164498c4388f626c2620c9a704812fce5f9864e985f025c08d8c2e987f21e461ec47710ed30ee2638876987309ac404482990520d0a61bcc2b123530d608d8ad69867055c3e84c31803a006c0644c2f91ee246a616c1291857269c16b4c298d02255c2ee4c278c821992612c15713dd17be1c485ef0d5d308e263882e98430e8c60ccc1905b9307e2c986ed09292536105894c983b082c16a47e78fce0d0a60dc4e70a8d200e401834298331a0c60bc8e51825305635f86248e0b1b743824c13813210441d94c118b6a28b2607c5b5145a220a606c5b517f5302e2eb8949079930264ab8bfa980f16d4602c2d512862fea601cbfb140130061328780890b1e4c24285c697ff10cc1ba8470954b1e5c263879285b32a9416c4bfd8a4218f2516c58f14592fee2c685250bb12fe60b1870097ef11dc44e4bf58bf61a3c1884a9b81720e8c32f86670d7e2a0c48e870d15360eca5f9c8c714f5174615785d097e3226c5f7c4771125091657e824497db00ec25a81a297d711dc44d4be9941a26c25f3c50911051f2e3e58a4d0fa92f961d383b297c716440ba852904a6252c2ec4be1813e246c5efc8c70d062a725eec5d111412f6e10088c70d060b525ecc68305ad2f5e5538683118e24aa5eac09704852f4e04f8242978708dc5e14bd1979e2272550c03b041612d45504bcf88ee22525e6c4e31797014437c85329793131c44a4bc78c3e18aa1bcc379064d2f161be89728007000c32c81b297872b045534a9982522a625e0c90514f12a9e10082d48c5304742088629154d24be2c882370a6a24bc1294bbf88222c7a497c175125d2ef608d8ac2925f05c44974bbb855a))) (q (q (ReplayFast.packedGroup 6 0x17642bd82408a4710742914a5182b6054c2fa4189894211fc4ec8a51031138f628584ff10e538ee33582549c7338845e84e37947e29e25e4cbc90b4d38d62c887209c6714fc2b64c27984e1262718c5130a0621ca590c4111641342e1818d0a9c2710942e34939813224e26a6c58f1a992f1e01b8bc6934316244d04db9881e16a42e08723045b255c516422b8456015c11646ff88721bfa6c0c20f1b01340e2538d029a9b10e46a64daf803636ba6bec58f1c250e1e1b58d7c86cb0d941c3443586d210d245cc5971171356600f8db899fb165c6ac4cf38b2a22fa5bcc01d19e527762ca8cfc8cff0da45bc436f8cfe0dba4e9c9d313b936b62c986e2875316cc1d44ba98e7e2ea2293c1fd0a4d32762688dac862b00a418a4b3b88422cea3e5c7cb1937141c64e4c798a0a326a60bcc79182d21be4378342862f00a418b4cff87c633fa717c4a9041606726d7c035005e36ba122c22f013e091412b4939883a24e2716c3f706e1194e3298240978f0e0c0938325178e032a715c1f912e538a628385c89a2f02e468b4e278702129c1904ae195c21c7a712c2a70b9538860bc8e209c47247c2e24e21895e364270fcce70fc5387618786e29c37121c1de431380520c4a70cc4391ad5339e253852519cd385e1c1812b08b938561c1845a9c2710e4708ca2d0afa0f326f8c5751be215ca707c2c30bc938361d1841d01322ae2705c6bf121612541e98c958a3e32526b6c595061e02e46b684949c1317942f1810b08991c9620b81230e491876489861c92f325e41e14e0789f22912702c02b0661380e2c685310bb138061ad83a09bff0c2c1af85749a6f048c2088d369bfb05844d24dfb8132107440b4df9854e0a626fbc35f061537d615e88c0966710cc5994d379a6e115a6f9c91313d137c6273854a9bdf081c3bf4ded82522a426f5c09b006203326f4c41d163d379e05280970f1d379620b89629bc716a45724d6f918e244c6b7824099cf0c3c2c7843919cd33562c28cd514b9251e4378946949f21bc5274de18f86377e0ab87a29bbb1b1c0034ddb957e16f26ecca6f0b45375e1c084549bab0fd42f980dc9ba7105c04b8b009b3b102c6ce48cd8d4623345224dd193da0902528c54514a12ba62088ae88357061c0d54dcf8c8e17ea6e6c51111b9372e047824286c30d841834dc98a021722007c00f05f9371e29d85e3021617926e2c587095a16726e1c57f1569370604c8aa8968f244c4728b4707611c9639285c49b7f1a044904ac58b5613d42df49e59226239420789e5158924f605c822f013e24f45e94dbd8b2202e404b8b1c9b772be44a18920974f083c27b8ba68d971b2c1cf4db982ea05c447c4db78d7e0f4a4d7c243135e17026dac2f300560cca6c8c59501720c3c6c883d10b02095c67dccfb093136462ca8d910d8936ce25e81ee92ab2fec09ec955027936c6094840f08ad36be67886149b5b0f841ca8335008e01c40398ce108e60fdc51b4d57945a1ce439b86750d56355a6d5c129145a032c304873883df14ec4f884a108fe07bc0c44da98b020f424bec5db12fa115a04ec59501720c3c58c408d811a02742f84da7880e25ca6d2c68505a9368e67882569b4315fc2df4d9f82f216442d4822f0e3e346c6ca866d0e5a1ce446385bf0b82176457c892b06a614ac1f9833a9b2b08bc474893f0cea365416a4cd98b8a0bcc66c4d9d8b5a17026cdc4131b3313dc2e24d978b8216fc1a984030d4d3656129818f0481357e1048d5e9b27346c292820b130136463208498886b10ec21a89728d73126432086b89b1f025c08d8ab3956609226c6c8c71b1617ea4d7c087135d362e124824101362a126c4c3db1451361e30a85fb0be22a1404582429b0b13e42e24d83881e24d604f89350e5a1ca449f86b713a924d604f89ed0b822f4c2be8934981718540ad8153046a17c21d4c3a9087e163c292830f1815149e25485270ab535fe2798d7e9b0307fc5d389731aff16ac2df4d7d8a5214844b94ba184922e841214ac98746103c564496392c617026bdc93f048135e616b8a7d019535de26284a09aeb255c2eb4d379a6e1b5a6b9c955093502fe03f80be9ae3129c18783249adf15fc2de4d6d9a2a0f4a6b5c38108b525d64ba87209a7f14642e74bfd9a7e248237fc6850db21bfc39a82db0bba28b408b812b0a5214842d9897317fa0e1c1a984549a9719cc33786ab0e6a352a4b2c96508b535a605483c09acf1a0416d496185b62ebc2ac437d881a0bd41be8961076135762d88d5c9acb0e8c1e64d63947e094a6b0c49512161a626afc12b05b935762d989729ab7320c39c4bc5884a0f021c3c3871789356605c8d57956a16041e74d558a22354e15885c89aa3080416941e98aea15ac0f4854a952f025c54b4d4f8aea15ac0f483729a9b248434086bf12ae352e1e7857d14592a6e1178a9a9a93139c6904d478bc610cc22d8d4592ca0b6a6a1c381096a156a6a0c123014a0b7469fc9a7048534f621285ca9a770f6c5564d3986c6172a69bc8e5076534d658f8d3387fe172a49dc24912762a5a698c51f0bc5339e24a86eb0dce1aac39a83cd0afa339a54dc09f153534be1ed85a69a5b095c33580c89a571044694c3a3076634a41e64a9b95362f4a694c8e50d812d3e0bc8b4e973b05e45ce4d2787ae169a692c91d0ce5348e4d38bd29a43) (ReplayFast.packedGroup 6 0xbc421c83cc90633c4c44687df10721e9c4168831095a167c38886bf12ae10e47088411164d384641583dd104a0c3c7084f6f8b6a08c4498488d9eda1fac4468861107e1d8c3d98a5d0e3a23a449f8f591eb63d7e6368f5e9edb23f42cf4f6b824632ba7b4c4390e22255c35f89531eaa28b46be85dd0b6216cc1b386ff0246188a7b3c01d00420f4a08bc36705de0e8c21c871311ca1c444ab8a4b145a17742d885b30a62045c3114f6582463542311c3670e361b7438e88e905b60d247b181fb061e1a9208bc1170256357430c8c710c4602fa7b1c2db0692116c10485ee8083008c02046ff841612cc37f4f619b3a2b146a886ad0222047c2ff4de58246379273dce7b0e2138560908e149ebf0b5c7aec111023e17ea7adca511c9d3d6611a808f11e11a5634a86489eaf10e46b24bf586ce2fd27aac9570d7e0bbc6be4f53803a008458c43478e361b7438889570d7e10e45168d7d134211542d885b306220d1c3474f519d2e1ef2727ce4f04813d3e2d188fd91fa323a7a6c5cb1e97109478f4f498a9a305a7a3c11708ad3d1621c8f428a4716a42914f4382463cc27a0cf2110fd3cfe3d88f2188723c8279ecc1d1e77269c4774f3988723cce7998aa69e6f323c4a18c1097bb0b5c34486dd08ae35ac1ff8bdc9e6b048c10082dd1e671a043418957118e28fc4954f318b523792797c7f310fa3c861d18f209e5b1a0416a4c2584023092795c0a50b522c2c2c088169e53331c0ab8f28810316a420785c10e5a24fc3918957048209240408233014e17c430a843d15f13ca65ed88ee9e4f05844d84f258aee245a791c58f11011fde1dd858f0fed3c860528d369e3f10b423e8342877716241dd4f1d87322d5a452c58f11493c6e2c7888c9e33163c4554f178a1613fc437407b80f60e722bdcbad11210eee2bd83ba9e2b0aa42e44f1388ee3ba276bc48110dd2cd62b5807b0ad915ee76b8b350af53c4621985e88af715ec1388f0f8b261e52786cb2110ed0106020805c9e17082c6a14b358af62cd2579caf30b1a164440549cd8b1e2732784c79d0b221e0a783c4df19a12fae4498beb11512cd61388b34913f163c44f4f0581262942781c5ed10dd3c0621189f49dff04546c34efd9dea168a77dc5890b26226a77ccb3d111d0c1623c83049def10b41a14ef589622242779c2c304b912c625888509de30bfc1a14eef89da21ba772c42b1dc93bb620e8aec8ebb1d742e64eeb896e2142774c47f0ddd0c1618283428af716242bd4ee7885a3b9628a85c68af715ec449857b18853b8e2e58d39084a21ba770c3951dbf14ec25f856a9dbb14244714a6f94de28f276dc4b70966215276cc42d084a11e44374ed78b262fc276ac53f00b92f7e28387ae913f164c44f43bb8b262f7c23b83ba9da722142ca88069da3172c16f85e69bbb081c652457b8af6377423b8ed104d62f52768c59310613b3e2ca87fe9bbb20bc13583ba95a700ec56943bb8b2e20220a3c3bb0916051c23c8ddc9d9b10946874ecb8b261eda764c4291a1d3b1e01d8ad692cb04a44b282d697bf165c405448989120ef212dc9f10a76096c2504bd58b2e164c405457b8af62f7c5ea4cb199622372762cb2f18661e7a761c3ff08b130b66168bd49a3f15dc572475d8eba347a10bc75d042d084e3ae821286871d741a140778eba01da592c75d164928c63ae8a3094371d7450d4b918eba2e42529c75d14a5238e3ae88e280bb1d7402e4ec183fe0b5275fc425085a21ba687cd0f0779290e52182409d7b055c3e94ebb8b1a2fc275cc11b15a52fae2c68bea9d6f2f244514eb596ce0ffc7264eb3982e1f6428688a29d63305c2e44a2787b6289a1a4c4570692116a5eec8a717ba1f5a6a5c4391a953a760948c511495077674e82da81d707740754e2785e60c3c7134c69841e31a24a2c9450aad3abe18783cc91f3050447c4ead927e29ea755c4f71d53107c2e24ea79ab2095a727ce4f04913a965288a850126090a6a2c20b1a8a35aa751c3ff16cd073e0e7824c85b30e0416c4ea1994a1a0448286bf19f93a7e15489a89d3b2ebc2ad48658a560cea3aec75d1206219274dc15704912b760b68adc9d3305e41284e97882e2c225d5c23717553a5615185c89d27052c0c54e91840a25ca747c22f17553a3616a891514892aae11b8aab175529965328dc49d170f841894e898f722e5c4504e859d0a3a1e44f86a311353a166e2852511513a0e43b809f0f253a064d388ea9cff388442a4e2f9c422142329cc1d120e2d8212cc179045e194c717425184b215ec1284e7d924620aa4aec5a912ba307273dc9571ce139e66cf880c9cef0cdc19784c3062d39d63f8820b0f4139ce3d9820b110d39c62d48a2c9cdf02e409489758b2e25d2736c22f1569347e28c8d1e9caf1ecc3d58e570f6d39ae3f88bfb0fdd39a651688069ccf1fb443188411012223c6cf882e9ccb1ed444784a91121398e44884b510a139866d082429cbf025c08d89ee9cbb0f9c1894d399a72172272dc5770b7d396601c8acc9caf1ee467387be9cab172c2e385170565394e463891313da090a728c425085a200a727c0a1150924ee04b893a9c9b0f6c4594e4b813e0eca724c57306b615b2723c15d15092d5625c8b5482cb05941264e4580761ffa721c4c710112aee4728aba9c8313ac14b4e3f85ae1a043418957118e)) (q (ReplayFast.packedGroup 6 0x3db46214a3d90fa1fcc416c0a50c473a0416b4379840a0b6a17bc4790f5d044e033845c81230b0404883df07ba044c41f88070f6620b4444884f096e168c388871d0e26255c20688e91226045c17b843f06f2222c2d48a450bb22c2416a835309be082c6684379905a20fc43087631112168c38e88e9127e3d6c3f58aa70f9e22141588f4c86cf109477b42f7900e12dc2d1871b0d3e1c4420689570d7e241441f88611172176c51f85dd017a16c42d9825306ce07945e58cbf00660bdc1bc411381220f741ef82c10226209c41187510ff61e9c41a8825096e168c388871b0dba148e21c8e1512ae1afc48288b9145a28fc2ee8a67017a094c0f284151ab9044e04883df07ba0b0408987ad0f521cfc3d187bb0f5610e40918cd50b3e15fc388871d0e36241435f88e90dba094c45d82db1c2a0d240f08d5c82270b0404883df07ba044c0918623024610e46778dd717de10e44dd8a3d19aa1c442be85b10b661afc4ab8f550a45375e7ce889b0ed63da42d146239076212c42b84391ec5148e1e686230bb9044e091880f0e961ff440087ff087212dc51e8f730e3a1c6c3fc88e9127e1b747ad8457125a1f6c1ff8e25102102461608113105a1ecc40388750ec620fc4308dd7111610741f48b670a46047c08887230e5a028c048890511d20d9c7af82390be9375e4038dd70fd61ecc58781791ef63d9c4414f7b854e0ac440d87cf154e241c5d54f679b263cfe4b688869baf1ecc4038875014a23ac32f8883120a11dc5b08884822f082408f82da8227045c3d3801507ce10e40898d2b84fa1f7a089c825105634ac1878b02802b20d4160882b0b3e1c6c36e871311ca1c444ab890508221fec411882708720e8c4d08457147e0ecc00a812102260d9a533c957120a176c71b8a3f0bba11546eb85b10b66094c1bb8f9a822f045c5338f3f1ea309f43d04a67824632bc3dd41178582045c1f38a671f42323c7a886889a6f02944754a6782461ff440287ff082210e41d1845712fa1b5437086d70b6216cc35f895711d223947ab85dd05b60ec4187820b05ea33421f4c91916cd045e533811710da211c43e8411024610e41d1895b12fa1b54370857f120a1afc4748d3711760b6c051820906cd045e16080c308720fa418c8117107a21740918f639376167c66a871d0e3616c42d988e90dba3d8a00ec01d003e0942533c2c1101e20145338a5c9ea31b747bd4e719ea21eea37fc43914ba1c444a989050d7e255c7aa840d1ece22ec7388a2d1afa28fc2ee88710b6216cc12986ff02ea2f2c09586229f43213421c8cef187d29d600e8d4b14e93e7e774888e822f045c1a34f9d9652226c257885696cb0b0440387b31112167c3888b0f081b242c4828179095a38dc5b28e9886cf094c12a80bb1ab10d1e52e87110d7e255c7aa8f57145a0d9c18885b10b660d1c349840d0c792f2e66a8a3f0bba16c4659836b17953e6e0ba86a49f331a0471bc90512ae38da08bc59f08721c4448286bf12ae3d9c5168d7d147e15f453c83cf022e2012662cc6d19890b06568826d05813e5e78a82a90a32141c2e584250685133e18184cf06653e1e26a8f869c3f387c3f74f95883a3dd43968b66915708c44554f93898e220a7c8c425085a3cea7c7c89510c61d9c4208de29f1b0aa43e04f8b85ae1a043418957118e28fc1204f8998f61c1a7c3c39906690b0613882c09f0b082c6034f83810e0922160cf8305822c3a7c1cf8305822c0a6f1cde31eea1cb27c1cf6d05822fc27bdc43912b53de644e8f791ef53e0623f847b111d3dfe38e859c9efb082409589ca9ef71cb46f14f79927e23a43b5884310ce3d6a160c2c1105a22243d98f7904c61faa7bcc763107e21846e28f778e3a3dd6474893f1eb73d7c6e5cf5b046a372a797c4171ca539ee1a488b712e5314618184c90659302e73d859e94cf10e462842c18582277a454c29914ce0f02160c2c110633cdc66342c19152098c3f987bb0ee6211c4368831010e26c409182c1114e16a46f187230e5a255c474893f1c06341c16e82490486082460542c18fe6021c61287d7036e0aa451a829b0582299c2e5483191523cbc418812305ae1a2436e887d024610e4575845710ae0ffc1df830311253dce6088b890b4522a645489aa9ee3048c47fc8ff13f93d3e52c80d297b7055c5ed82489e5f3cbc41a826315d21f7a5ecce5317b13d0610485fa9e5f10e413183ad1e5e10e4628859e9e7711e41a14401886e100233dc88d0d05186e30d867a9e733cec16b46e38a4a1b8a795c8cf0b8134ae0528d2a9c3f387c3f8483184da20c2789c7110b3d314638d86dd12b52f764ab86bf15f22f7442c4aeb824631441878d7d02462bac3644bdd861e35f22eac5d5092d20c61318830932b26e439a48a9895a3d3a418c831115209c441a48a9906222a44ca4b8d883a3caa4cac271111122ae5c688ee915320c445482710fe522a6418899517ba22a445583df11022b260528b210afe2b225eecbdd1c220f7c7a2887e9c233d144534bdd875a36e47a049959062265413888a8964f331c4eac23116412656418899504e21eea4cac8311e2627544ca8123164e0f7c43c884d19ce21ec79c87cd0a223c545ee4b278246265442b84391e722c9c5eecc53198d2c9e2dd87d705522f724eac123082202945ec888d918e23944ea483985de) (ReplayFast.packedGroup 6 0x75e0258f210f22046c16b86810d06255c4638bd30afe2fec58741b98a0e06e40eb422d8252027c16b8bfd0d0215fc1164387887a0e1a51ec96d0f2527ae4638aba91f323e4444887d082227aa4f7c68112ae28fa4f5c04b11f21e64444887d013e223462a4163846a058a47cc04b11f21e444cec59f12a31c744748a9c91f3012c2cf871d11d22ba4490878e85e30bc4176883d151e1e22412c0130e4201fc4124083810624c2025c04b15a123c668380bd087636dc340482780723562095c1550be21854095820513d5209616a82d70e3e01a40f088f888b323a449f82dd1b963d021e4c5a9120a255c22c872107922be217dc2fb01460eda411ccf114911d462d4883088b308bc49840918a1e0242025c04b19710d1e6068739127e064605282428097005413c84590fbe00541428459068e012c4118751104a06441e142c18552172a025c2c10ff620d4117804a90470d1c1ee8459104a1d4622c883505821fec2cf871b0dba1c7449f871112ae241411787511046209c4788241002610e438f87210bba050405d80bd03ca17c470a86148bab16a4117865f0e4626ba22cc5d5139e00541428458905b202c4068ce70ffd116622c822f1eda29d44368847087220cc05e8123191e2b8434086890d7e255c36e8a2d1afa177445b845b0b6220b23d3c833017a10e43d3490f82ba05542f84831845e2c2a415c1f70ae51e9e0918c8f15c21a0434489570dba28b42ee8e150b62079473d4347802a0a1422c8347105621f442e883d0ebe2c0a1a3c015068e26741a38ae910690d1e1a385d584f200521bec2a710610d1e22c82c106fa1fcc3f08a5d0e22255c4828439068e358a1bec45906fa175237fc43d1e8d058e049816286fb11641608a5d0e2224147478f55068f297438889570a52241400e86bf087227bc1a388bb1eae1774095830f03ca0df45e5406b82560b6c035845c868f297438889570d7e241421c83471eae177451f849304a517560918a3c8a530dac1b485dc88b30b0437b437f84f21f6a082ca8502aa0902048c5010685005600a888306fe0054160809108b2041413e87ea827b175409e41058f66201c0828b1288b325bc443437f802a2d92016c02d1b890d964f68a7883230c0c4174171895e087200ac01513bd012e04388f0805b243c5b04015805a00547a287bc805b00540c8802d1e8a3cf2016c2c1002a1e9c6478681120a2d847c784771ef10056160801503223d4421c87a30e7e1ea43d68123191e2b8434086830d1224144ab88c70dba38d451685dd017602f42d885b303ca23b44758141002617d45d486a7082a0dfc22c401583220244160801504fa1f6c3a387e10fca10e464786810d0e1a24091890512ae38dc36e8a3f145a1774752825304aa16c42d98529041605c405d80bd06ca116420a83870d4e17d4025802c802b005404886ff0246323c5708d950d021a0c00f817502f21b8439c8905118e38d4475808707820ffc21c85db0bba11642d885b306d602f44b3884308ee2102070c29701c20a6a37fc2c108723ccc3e18b3f106210e415489bf101a048c6144191858206447388e110dfe302c408419192a206443d687a90e7e1eec581c12313df10e44fe8cd50e221c6c2bf857d0b6216cc48286bf12ae1b7412988bb079a177422d882d83ca124c4b3419192a2064400a80911ee21fcc21c882d1f32048c05484390ee6211c436882d0d021a2448286dd0782255c1ff8ebf145a177451f845909ba16cc12a8253017a05d44b3c3650a661a9437d837f0bfd20b6553882c92a3064400a82c10f461f6c05482c1101e27f4388871d12ae23a460887f910122b747b287c280f701ec2b6482d8fae02a45f4419183223db43dd4191858220b40918d9505ae2b8438e868302f2231c47681910b3a2fc2206cdc5081a1c42416c80f0e961ff44008f7713f91e9e3a587fd1002378c40845f78a4a2542082c5d51bad005600a81051a560b040488015020a17dc41687a70ff6175458148339a961c822fbc2c1002a04143d387fb012217dc416c8331846169a2fbcdd71605041600a82c1020a1e8c3d88123105a3d421bec5dd0bb614a42be837d1ab9063e0498be4820b005404881050872063c64786811c6e30fa0c7c18f0bee255420881230416259c16d495584fa1fc22fbc18f0822048c5d6827d0fde38dc626418f824608bc6a08f8b031e2b82082c01505821d2c3fe8801100a255421b843d020a20446f18cd0820b17dc66840e1820a03822fbc4110ffa1d2c09180a5186e309466387c3055226fc406820b1a8227bc16e8233046a056c34185f70c7218cc06e80e892ab0b044aa8f43102125564aa8cd09853082c2928c2905b5255640087fd0e96048c0528f75186e309439c8cc70f860aa44df880d041628fc6a045d58baa25542bf8a789e7b09f43fa4ef79b2a1ce457c4be392fe09f43f745d58cde1cd4338864102f212a42ea8bfa800716d41178bd7183a3cf45f185210d02054c0ad89050cee318400e853505220a3c04280029d4b1fbc5d687f0827b149409e85dc8f9714043e54dd796c2149433787350bb9334613e87da874f16a420785c10e5a23a4636893f0bf63a940404163874e2bb200ac163002a1e9a65fc1791755299e0f081e319ea094a50bc51700da1b7a0b1cf6d14ce224a036c163142d00b6016806c94cf)))) (q (q (q (ReplayFast.packedGroup 6 0x8b21b4c369187908b60628081045a1e8413e8c8304fa1df43d4873f0f5609943d18a130d8716a404e86c90d821b0c47489130e6a0b5416b8a4516ce2be42ec8e0300d2137c5da494b929614d2641c3e1062a32725e7c5a9074637ea577c85106fb3884404422d845a32ac23b80c51956131c64187ef0f0209c45e78aef06fa1f8a577c1790b522bba641c081062e09945e7827d193a16a43ca878b02f22bbe257830f15de24ca1bec081072a16a420e893306fa1cb40fb8c8299571fb4602c27d0f252f3e6688782966f045465540c5966e2f3c0624b37818a301459b4c77823631dc66f4c93851e31d60a28180987b3bdc4004c05818a313c5a140c5818a1ef4451889d027a204413282710fea063c3cd461791ca27021d3c03b0341063e292820b05aa260469140c58b52031439f87a90f5a1ee43db8525031e1e841d3809f17f61ce439988e9127e244c72982d505ae2e7c0d8ccb5080e07fc08a8ba7041e185432b82071b0218f4391872d0c2e24fc0d8823317a52b8616e868303d630f200bc01715090e9e3be82710ea21e8a0c7c7b90f5a1ea439f85a904fa1df45fd87390e6623a448985a9196a0b5476082d70b8235fc10781151b4d0316570876f10d2211444c80c50fe2367c40682710f2e027c0c78bdb17a629ac119815b074e0b5c6368c6b1dfd031644c884510d21dbc13e82650f2e20342d48c7518da0b5c6358115018a308c3918a450b8210644b984df0bb21ce433a8c04818b101c1d285c10e46241474c80c5102d31d63408c23920a301605c8e9895c316a46118c0504e2300c3b5886710861fbc3ca809f031e257460e8a6b0a421a0c0ad8913196a2b82611c5a904fa099463a85a9027a308c3c14c7f81ea2092602c5a904163014405876b10ce210c3f7822f1b2a30744ae8e8d0e5a1a0c29084f70b82231c20388ed04863c143534c7598461e52627c20b0b52302c16a42f9926a106404f85df05f230f2626c5a9184530f64898d7f15c1308e4a68c0b922a24ca1a3c231068d3016292895c980716a45fcc20b18092fa6527886f17cb10ac2e34bcb808a13541ca8cff1bee0c2c19f81e8976b106433f4b8997f62e244c94379823e0de25d9c5cb0b92108c5274abf87463aba50ec59b140b1c4c48989329157101c2e046ff861e2c6468a849a8b7b059c6fe443d824a1852040c08119710ee640882610f790bb636e8c748103174c16883ad0102174c16883ad05da0ee21bec5a90ae615d428f84f106fa1762200c949147d02060408c4e8773020402588aa870f147c502437d943a16f2176c5a9122d02061be838701020bb413d87b304ca201c1dc8bb50f9d0ee604c811b05622ecc4df8e72871305d46d742ed810222241be811392a22972040c37d025202642088c8f02261a2436e812905da0202089c6850d1218bc36e811301990bb621e86ff12fa1b5c4728abe8103117420086810d061a144ab88e50c5e320429480cd07722afc63f82ed063e02041c44a3d9e4e0932358c063019514be23c889287130e2435886af0c7a184c2d8852e870f01ac4e7437d809601ac3c083870f2e1e441be8a3c96cb048c22e447f8f0604f423f8794921f04f43ca438780d60e1c0258781121e09ec3be490f80d60e1c025890f0f252c3e5fc877e921f012c035878104ca21963c1813d13790e1e02587810f32167c38e88e910ca34cc1c348f9854e37e42e485cb1a720fe47208342870f1e642cf871311ca1c74474871112ae1e044328387076615f46014387810e1e4c3cc859f0e3a23a460e87810efa05ac1c34865856237bc16a4387849a1e02035c06b13bd036628c8828810317641c385da80d7012c06c806b0f1e21d4040887e8cbb2b14748443784de1ec2040c5a910ba20f43af89211b761a04341843712ae231c48985d9148a2d9c26f83530d5a1a9c6c58081067605540ae85fd150a022c5fe43e982ae0cea040c5a917f630fa035c0d911f201ac040822d11150e9e2d486810d06255c4898e530bb22914203841910c908b608d8211883a0fa20c7c5a90cbe235c4ab86850e52176416b8c6d18d629145b381150c2a0d4c26f84070c79020606c88f9045a01ae02587910f36103c5b3872b0dba1ca435b872d11d21c8c4ab85a90e761e243c68af90bb210f41d3818d05aa063c03581e301021854309865d121e08421d3c40f16ce1c8c4ab8af9087a1cac36e872d11d21cec3c4878d0efa31b403583a695c3231c7298243080e324a1d3c08102b60e9a47cc0d911f2012c570822d00962b8404f888b0b522c3c3d9826f100e23ac32f88d712ae1a1439485d905aa15445224b0f92ba220c2928b1295c31e44455cdb90f35036647c804b01b21e3c43a8129115621ec5708cc70b6a0b5c340868912ae1b742ec851f10ee131c284856b06ea1174581c3ff13e92b8643a8129012e2b8415487cd184a1ec41378e6f10092b864b688769157036402588f910ea1e3c04b8129191e1a0c4638ae10f6209bc4554ae1987a21e421c8c28915723ac4024833817220ca0ebc9051cd9036647c804b1e421e440eb8b030552046c40d8b9f0b6a08c432f88d70cee1a14520829105a6035c06c8ae103be1d8c41f8861041217ec52883a311552c0e3c887cf0236027c6128ae18f6609bc62e88069577235c34288ac83af3c840eb8f3f110529d65e98e4714d5) (ReplayFast.packedGroup 6 0x1c4438e8957127e17642bf81908aab1b8c2ec85550bb904f609e822504f21e6a2aac57f07960952112c003044a228442288690ede04f40c6859f0e26244c5b38407083216a42cf87110e3a255c4748af90bb20b5416b844103c61974462454f97f62fc21a3c59d15fe22d2112c5a90006174c49987230e5a1ca44ab88e912a62fec2ec82d50aa616745f78e86827b04f445187bd0006322c453413d827a089442288690f721dbc7ca42258006313c39f87a90f5a1eec4f085a9148a2d9c65a8407044a0b5416b8d810aaa265463242258d021a144ab89530bb2153c2ce413d827a2f4409e8b39027a313c50941b1990a2c5209ec003027a06c43de8777109221c445388a30952082c6e285250e221c7438c890b11d21a742ad855706962e242d885b3092e18f40bb843d05b906c600185a903621ee4434884511423714388895714ca1bcc6e2871312261c7447485a914ca2d9c1a98407039f2a9c19d41b18b52000c6268b890f7504f60d887bd11461e6c3fa813d04c620420d8c0030b5206c43dc88a1140a37120d8c5a9000606c411287bb0f4612940e78a76844b16a4001813d0952287440741b183621e84131877c836316a400184a9036216740e7cc090e2106c63f982630f31000e0d8800319fe0a1413789bd039e11dc6b141cf84f626da0d8ccff010206c476e81cf00060a14137861718ba000c0e7828504de185c5e788108363073c0018cff036209bc142822518ba02040018cff03621ac40e7826f050a08943e1834718961cba358c51711c50d1e67f81cf0362000c1378285044a2034292809f040e046c68182dc844b0eb43cb8783068e331c74f877f1bce2cc20d8c6b1039e000c0d8826f19c106c6137822503611ac60e78003050a09bc30bc79b0ea21e0a0d8c81110021d2c3fe81b0839f33fc04081cf1dba000c04081cf04f634ac001827b0fea0a143c0826f0fb61d1c3f086c2839f000c04081cf04de345413d87f10fb602e45e48cc7129630320e7c081000633fc4a4826f091a133418b8d15039e1f843a387e50fea1f6c3f185a901720f8473587390e6e23a430486750d562ad4128870d047205f422086b10e72182405c86171b6a032230bc6170e6525266d3800319ce09ec24687f50fb616a404e89491cd5369e68a80029b3f144478a4d6398ba202a6acc3e115592f265e482070236026454046b1811a10f435886149a572b6c3f14d2389d2120a68ac28504f61e0267fc003050a1e4c0e787ed19ce31744044ce784de000a397cc5d0ffd06c62d481b117f61cbc5cf4ce198ba20320d8c09f0b5214945fd87390e6623a44898e5305aa06c416b4c01850a1e4a112c0b9044910f608a843c935308bc5e941cf84f6000a062ce8d1139000e04080c5039e3b740e78003018a02044d487a1180233845f0cbe1198d33860018081018a073c4d487a11802027c3dc8e9f0f3e046c10382dd18961eac23b87b70a4a340a600c9a90f421ee43be83e504e225fc3d187b7068e331c74f879f014a2cc674088ac93532cc466387b908ee26a43db4b31854e172c2e48d39084614143d749a9980e081c3cf8955856226a20e7c0030f690346068879f1d8a081c72f418f973e29ac6638ec501a30aa478a89550a0e172c21187ae800702040018c4b0102073c068800307c22ab40618c831122063c44741cf818a020400180d10186320c1d681cf198e02041f08aad14ff223c7c28890839f29fc2e585c91a72108c6008b3109d6038405681ce81a302040018c4b0102000c1f083ad19c203446414ce18102000c1f08aad19a31e4c448888f04e230d66c9880898030704275c51b09d6038253fc2a70fd9000e04080c5000629fc6008c351dba11dc42a818f10a530d64288c01800602040628a7f013e00ec6008edd186a30f41548ec51b1d300601d809f1802334461accc7046230d2668ce9f0076337c6c7862f02ae1a144a687d494ff000c04080c514fe31dc3f18edd0c521fc263bcedd08ee31dc42988551b2609943ff4a7f800633444288081018a1fb461e82b10fa2046c66f820114fd33464288003180318a44484955885634fa001c081018a000c6008edd19a20f941388bad111e25544044c018006020466883e512de3002668c0030102031476e879299570a9c61ec5c90b9634e4280822d88460d0a001c0c5045a30f423b8cab04e2000c406889912ab2d844aa866c800733441178d931b2a2f5c39c87d31d3e331c2da80030bb133464058347198e029474f8bdb0f8532ae04084770f2e1e2c3ca84b504161e343c4873b0a4a238c27885571eea1c1a61ec793112209c4105880905aa1a0c4aac8c71a6d08b61168cab08ee25544874be399a20f9413e8be3027a1fc24aaccd112aa02041f2813d17c5243e3cb890f0f05300613e87ec96631f045988f1497931f0478a82a91663146428385cb08461f9a116c2711801031604080c51662320c5e480c5045a2cc43cd8c3d0f793356710889c987b216444a8477113a2254263803b013e0e8c43888490eee15345ed87d91d6630f4535814f17020bcc7ba86bd151d30f632f866712161a7c6744bc9810203141168b310f361ef43fa8c8310b2099471c881096630204062822d07ca2f22068c315072a0f84268832d066a03441858b3119c12ed6391872d12ae23a457c8c6b18da11042fd422d971a)) (q (ReplayFast.packedGroup 6 0x244c57c85d90b8a27b427d825314f205d421f86a486f335a443e4339978a293c46e42fb84fa09ec132878f0f061df41bc8791180a0bec3cb84c7191e0dfc2d342fb84fa0ce43cd83b706f21e4417d8bc504ca174c784827b0efa15344878f1f07810bee13e827b0efa0f6c17d43b784fa0ce43cd827b0efa0994380824b076e1e5c23fc5cb085a10946e48342876f174c784847e86ff1a2436e86810f1a1e2439d83db0a461e2a19cc27d06720de6132827d04f61df41eb8c0506f225bc3cb43798ba63c2443243399e8a1e4217dc78b0872048c6a240158ba60f645f5801484231bc423d887683c712ac42841878b1e061a0a2c1e30d020de416b82d5022207e42ff80510df6192410887390cea19f40a242118bb214cc2718a410746186a0f1c237120a19dc4ab8bab148217640f284e3028a14cc32586fa81db08dc5578aa68147028c11b85a9003e08444998111023e1c8c39689050cee255c4748bab1482176416a81e11799028e2d48211083a24cc088811f0e461ca448289571c6e1adc2ec8e030a560bea008c5a9003e084420e89330222047c391872d0e52255c474863f0d6e176416a81e30c32014430a86330df214cc19c83a3126e08ec67880dd01460edc00880ec85f718541d1882305f619fa0c3c0031889059e0c3825c803f007c08d8caf06fe007c04c81670aa60eec001854f153a007a2a9c7f30006164413787da86ff007c08d816706fe28744dd87a086ff059c2e9837f0d06231c1e5801f02ce02643f987bb0486224c2bf847717f2226a1a3c2a9068d0f2e3fb800286ff007c0b3811b0a9a0dfc00183bb1cea0b721bfc94d0f750d1e08d894d195a0b720b3c1670b0a267400f422d92862a720bfce3b0cb9059e0b38bef02fe059c407801f0172226c29282250c4a1972112c591120a255c67a8ab482ff059c0bf819184c21eea0bfc17f0b0a059c75d417f991605fc0b38bee82ff059c44d801f0952082c08d809905b62a04614868107961b8a0b3c58f0005007e2e9801f0fee007c2e989cd003e16142e9826517d504f6208812305b10216020832e809b15fc12a401f809a272409e82d71d82331c042801f009a059c38889fc82cf241433b8957003a14a47ae8647181a051611b85b519262eaa042cc8d0099007e026813d003e1e0c11687f90e221c742da895711d2176416a820b0aa61e8c0c8837e809b04f400f8003101e331c3b9884710da08dc2da822502ce1a0434189050cee255c31c8bab0a6a0a3c1488c5f181a17640a2808509c6036c0c086450c8e195c2f8863d1eba06cc026841b014603ba0b3c22500060b5416b816702fd0896001801f037306e4407413d827a1a144a9859f044908b600f854d068d089609e8683118e007c001880f1a6e000c00f880f02fe06e66c98bf0827b007c2a6813d014a0b5416b816703721ce439a893f12a623ac1a341b9814a06442a985d90afe2e620c8c0a5003e0644351871d127e23ac59f4167822207fc10780a5003e000c4078773108e21b4475865f0cce255c48e81670aa608942ec416792ae06e45f8413d803e153409e800305aa07dc105820702fe059c2aa873512a6167411682790f8915562aa837f04f21f1435187110372327a2aac54d027a081c10581f7045b1e843cf8a170f6906e648285250aa9059e2a6813d0e8602043c0877d0efe059c0dc822d13f505fe3dd89970f31007e0bf826d0a9a05fc00f88b514ca0b54342895316d129961058a650f4a197c46385b512ae1c4c2ec85530b3929962a6820b0f4a098c5b58e74916b153400f8003198e1eec10582d50d06231c5b5817f0006098c3f9417f916a05fa095c15d025529262c88ef692bb0eec4ae45238b1e148a411c01d1045259e00e8a4886d70dac4b348f18b2e23c250ec3bb133905c62c98170942f0aa450b4a158b222aaa509c3bb1b291bfe2c986fe8dc7163437143c98b1e0f22502c3bb1eb1280e2cb8c5c94030eec58e4245877609124f0c3bb19c506e615481b8933f164c55f402180422fd24cac0431f0d01b6152806c93030eec574472187761c8238fc3bb0e3d252e1dd8b14929306347ce48e38a2238c2462c5091c790c5674583148f8b129464f401f803e1f1413688b58006280c3cc47c580061f143e4c4b314291f163a887ba803f05fc136801e8e870a9c7c6454f8d021a0c4ab88c7048615fc2a7401f827a1d0c00187c50f921674388871d0e26255c474893f0caa239429482d505ae007c10581ff0f521e7c7ae82631cea029445a82430f6a16044cf83ff076d1f262e987bb04160b543418685118e254c13187f3014a090c449898108ee3a123e2c26311c51d0e00182a70552238c3eb879f0f821f243e287431189238e001820705aa1a144a9859d0f761fcc0528bda82ff238c3be80030f32167438e88e90f1a1cec12782d505ae083c0ff81110bf605fc130878091c7000c64487988bef024c11ac2350485007e00d801f0e7e082c25981a082ff191c052859d0e221c7449f8243046605fc2fb8a00918b12cc7ba8f7e845b10ac11648b59c9e005c121475189522fc2112c57d04491cbe27885568de733c412a422598e2357209ec225027a000c4ce88a68cbb046c04c80c6827b0894451813d0cba1fd2361c7110e3a2414474893f1c6a0b5c4758c7f11d9197600188a717a2064629284a50b3a) (ReplayFast.packedGroup 6 0x15ec23b837a82b7056c7a287b282b711dc2e9889f0672056c13287ea86f7174c4e6833905db213c4038e211109056e29583bb05da16a43b1883f109e22145fc830f095e056c1bd853102ee148a1bdc125022a00ec59b86130d5e18cc33388d70d3e1ca41918325148a0d441c5415b895e00ec1bd8440818b0f2423b83c90d4a0f5c062826f0a6602fc0ad83d7075208bc30585d487530f5c13783a88df3188c1d4c96f1019056e05f815b1b7a202a0adc5a917f61ce4399895711d2244c2ea82d705aa29143ff88010ffa1d2c08a83a9174d031635283c90a6611dc1eb896f017e03143dc885510d221143b7803b02b5031605f822d0f6e219c421876b0189129e25384a90f5514ce35283c9017e14cc37c4735976e1f6a299c27b136e0f5c11685328c3702e430d422d8b5208b45fd470787ae25ba37dce7f10191be635283c9017e1be41eb896f0df5186e48286bf0c351bee23b85a90ba62bcc37d87b90f6e149411685d88df71bec42a88991c42203237dc5a917f22cf237cc6a507920f5c4b782650f421fc423b85a917f21fba36dcf4510e91a961e480bf0d4a0eec00186db04de36f440246db8776000c3d883bb000620f442e875f018918ce6c58a5101162e820adc11b012e363c56b80cd02b618ca352c5d30d4a09ec1e546a58ba61a9436d87b10f42089400146db8ba611dc4e68003109a201471088788d57364c65046a58ba609941e5c3cb0fd119fe1dd88328c47046c21fc0970c450f2644a83c9017e10fc323826f0f69195e29588828c97144c2ba42ed8b52318c430873702520bb2323cdbd101119166de88068a570eec19c443f8792218c420876701890dee2d48bf9061e12bc0a9815b00760eec16b8d790d021a0c34280b712ae231c489869b0bb2176c7018d87148a0c94295843f06f60fa2220c5a905ae3e2c71f8aa30d06110429882091b1918ce3178a850d0a3d7a310c11b012e282416b43c98fda0f2413d87b48c3736a455a46198672220a1e4c851017e00ec08d82650792202217dc2fb1a963a840c982508be3116c36d83248af7174c4e683390f6515563ed87eb0aa702e46a644f389a6169a1e4c0b91af10da61eb8bac867310e46dd42fb817236aa112c2651399087605c8905044a2d8c12841cf86fe163459c81b9803e21da0c3c5d31e46007c45240bf817e005462140c58b520eec7ba872d0e7229142e08d9d0bb20d4c26f86a71b96235c3428c1d039d02fe4498015817e0a1419c8187002a02fc10e827114220b442e981b912de0b441e483bb0ba6012c0dc80c5189625fc433884310162264429820b05aa12d43408685120a194438f8721017602f401981a302ae154c3e940c5960a0f245fb847707760da4105876b1086202c0628a4905aa13cc27b843f0d061a9c4638dca843b005405f818706720f241dd85d305a2012c0dc82fb04e2312c4b7821d0f561ee4253830f0dc61a044568cb08aa7145c46e421d8aa60eec406885502f22d84257821c8aa714941058d9309523e146638e9f1bc2237427885150a0a155c4018707178a24fc7c142fb802a02fc19c85d305a206e417d87bd04e220446c9896f1145153e23c887285f7005405f818706720f242e982d10372153c13882fb0f45153e00a80bf06720f242e982d1037209c4601896f07760da44228e788793174c16883c900961e840dc827112de2f8a299c96f0fe1148e6b985d8867302fc19c8485850a1ed219cc015017e061c3f683bb0ba60b440258485112a06e42918339111d148e00a80bf030e1fb41dd85d305a2012c242889504e2202411781b9091a364c5b08cd10cda231c33c8523198e16d41488dcd16c219b4463822f0fa230cc48480e30491148e61e88dd055214046198a4d0492021c5e24521978a0f1c4fc8bdf11b900ce0198826867310a419c44e395fa2d82242c0bf050a005405f87ed0ba60b440dc87b5090a223c2bd886310821d9c1dd895d183a1484340868312ae231c4898af9148a10fc27b8dcb0d4d12163da82d1091a09c473343c98ba61fda0c3c2d10ba6005405f81b9030e0eec025800304e220141db83c910fe25fc43c82850f623b746c9887a87930eec00183c9050a1ec21e4c5a90776000c41e885d0ebe2924509872d0e7229145b385d912de137c1a983f310f61a9c60e89a71b950ede1dd837f800621da0c3c015030e1fa20dcc3e50fee012a05fc015017e1df40dc8793099a169a1bcc6e30d010bee1e485d4837302fc3be87810776000c3c7878d0f121cec1eb83db0f221e2c137878307761e9a05fc781017e06e43cd83bb00061e3c3c98f910f2625bc3cb83790f2226f41dd80030f1e082c2928f891a860bea1bcc3bb00061e3c21484850b4d0ce669d8d0e837302fc3c984770f2625bc0dc879685f739343c541b998061e5205fc781031a0eec001878f05a20f5c1ed87910f160a1c05f879b1e6e10e43c28aeb0f2a3d2c2e582a91e6a1dfa05fc24f0776000c3c783d70f2210e43c687890e762be439c873711d224fc3558d5f1a0e31b42fd8621174202fc1e78581075629441204015830e0bec3cc826304f22614449887d01520b4400a85d3101e164402581b911420ce4453837907fe1084213886f09ba342c42b837f0fae11dc56e889b1292331c0bc8bab043b19c4320821c86ff16a42c88847154e1a04341890512ae))) (q (q (ReplayFast.packedGroup 6 0x82c01a8303017e11dc4a68e5f113a1a1c0a7852509521a74397848a8bab0fcc01a858f1d6a1c8c396895718f616a45fd8a108b1f00d405f80c3190622441168531912a02fc3da84f790821d9c43184c598f61cb4522837b89ee0dea1f9c22d0776000c01a8c4b10ed0dee6bf894d1b3a1a0c1bd86a6845b00d41168c4b0fd908b60e78035045a34ec62580bf018609ec13282a705620f1466383f311321ee440687d502361c3a1f9c88f1f0a32b4603422d839e00d41f083f30fda08b43f88395062a3142116c1cf07e61fb43fa80bf08ee08b43f743f3806a0fcc1f0824b19d50fce05f80c3006a0f1444883f3198e09ec05f87b5041609945de880887e70a9405f811b0fa202fc0618035078a0fcc44844018b522fec44743f3840e0b7434189131c0e22521e5c5d307950f1613d8c82839f00d4625803515b6073a10ecbb3114100d610e803518850de605c83479a962ad42008cfc843b00d444940c5878a1d841844035868e00d406280bf07e60de410e44a78c46201a10ec26f043a11dc4fa83ff0236174c3fb84a705ae1a0434486dd129e2214403830f0c35087613784cd043a11dc31185d4843b129c18987f10fd61f6c2628129043a1b5439b44c59c3e1faa1bcc03507e61334693837887e70d1c01a80bf07e609bc2aa86230fb61dfc40344a78ffe1f8c33f884e87e70de41f980c4878f13142d34379868e00d406280bf0ba60b443fb80030a421fa429885330d6208bc55a87cd120a1a044568edd030d0db604b8974868f09ec01a42ed80060bb41dd87a085db000c2c882650f4508964df87cc806b031405f822505da331c2da80350b1e000c3d883470e0e1ecc0948439160625f21a3c0350b1e000c3d887b906f20f5c4bf87b711ba301c28b8cac806b174c16880350fee000c1a3852106da14247c885c686db0db43e2888686db16d460e8f850d02255c5168b12868f00d476e86a50ba61fdc0018346806b0db41e3896d04ca0ac42758921094e1a0401d8035005e24147aa884b125e1ffa275c7cf1786201a253c11b0f290f1e1b684a7078e205a253cf37110d0f1e3c8836d9dba31dc1a3826508ee0db43ff88531b2621521b6c5d3139a16d401d878d0416046c1b64347830e11dc7c2887885db0bb42c780030f620d1c1bc89f5085a109417b43798ba60f1a1a3c58f00061ec43d58d1307ae10a44bf89f50f6e1ee418784a706f20d1a1e3c4771cad0bb6176860b078e1f8c74f84ea878f0f1c01d862113ea0ffc08d82d70d0a1a2431786dd019a025c4a787ea8c431b8c3f8862102ae1f541548eb08dc70f1c371811b041600ec16d86850c5e2b1a2eac82d100d0f1e1eb842911ba3a7c4bf89f5078e1f8c275c5d50f8d0f1e27885bb078e1fc42ea8eb2878f12d410582d50d0a1a1c328869d1a22155c2928ebd0fdd0bb6153896d078e0bb442a884f087209941058ea10ffd0bb64b683c704ca11dc176882d0e66388444c43c79a2631dc2e58d390b92108c282885e844b031405f84eb198e21442e982250fee000c1e387b10fa6114422043c7878e046c3b582d68a43174c03587e8878f00ec29085d3044a1fdc0018877023616d41e382d68a43148444888230f660e0421c8964904730743b5c68112ae303a290c5d3044a1fdc00185b50ed61e843d887b907ae10a43d3810d08de10cc2ed873911d224fc456891b0f3e021c29047a787ae30dc79c80870a423b123b5c5d3044a1fdc01d8531112210a41eb85b504160db4086846f0866356c2ed45318ba614c2112c2250ed61eac40b88550f4e3cdc42747a788521e9c5038976902f082c3d3c265177a1ffa3b5c76b0f4e1f4e3d987c58252314a3d3c03b023609943cacf371af202e44034791807616d408d879105b62b64340895704ca02e473447919e6e39ca3c6c7b9101a00ec05c811b15e214d23b5c3f304490f1e21483d70d021a144ab862f0bb60334219808708d60f1c1c8830886db10a41eb82db0d021a144ab862f0bb60334219808708de11ac1e3835700f20db2357cf1b000621d20c3c187000621ea112c5d3044a0dfa291c097156513ae35784eb0a461fb43b584410eff10e404b8c8f13de2ff23b5c77f137e1daa3bfc2a90ed730cc3104763884a1f9a291c6af09d60fcc42888910a461ed2371c6e30fd5148e105811b05b61a2436e85230e6f38643f544eb8d5e0a9c23f82a70d5e34e42e485cb084a13ac28383668e67174c72b82ed0dc704a421c8d448d5f174c29880c30ba609944e680030f6220144268e21017200ec43c86af07d621d45d681290872351443d46af8f6232ac43d811b04162b62305c60b077616344db46a587ae10a470d85a68c17000c3d887e91d3e1f342eac11b0af7025c612453384de2012298c7f706fd148e105811b05ba1a143178883012e37b2220c7b307e70f5c76443c982aa17f41d243a9948a2d9c1a983f31e0d0e9627d84f50d590e2e20383a5102d03160628c43018a224a1bdc8c70c650ce630986af0715031605f80c506720f244458bf70872174c78c8bdd1b7d0ce60628339017e09bc408827b0c461fd219cc0c50f7a03141e48859067221fc1eb896f11462fdc25a820b061e1b8c79643398ba6056e78c8002818b02fc062815b04de0ce4295827b0ba627342d487db017210e46ab4339900e36f413d87ea82b703141e480bf02b6) (ReplayFast.packedGroup 6 0x3a4a2a9c8c5112905261bd80570bce1794219853b1a3202bc0a445318a1e2f92295c5e70866256a294c88913761eca290ca2f18250e4e153896c84430e4c110864a892f064c24b43478b5e0d1a27bcf53182a30c2275c2f90d82267a00bc09f0e5a1ca449f86b717a6005c4e044c5926a106404f8125041e2b82254c21709a615d2206ccdb0e450fee362861f0c82202428583f3898e33a21bfc27b0f450dee2f385e508923b520a4c37b04b90356450837f01aa0e8c14e8939015e02e44078ef3147205221e5c299076f179c1c3c3fb12f50dfe04c841d01d2278c58f437b84c23a4a1a4c41906910de62f28297029a2bea1a4c4fb0b89093620c8d98839f16b445541618226000a00bc01714d502060b0824c803f004400f8cbb039e0204008434784622e3a0e7c3470ef2240c00841b989020d0a040cedd010105162d4872d0e7229141c385d8823f0414053815d0491041608285f4814713fc1a1401190ee007c44881cf101202040a287d100220d1c44a8d55023e1fb2008c01f1122218c42087670f26004444a8d550fda000c7ba8739003e16143618d370b3a235c7758685037100460018585081a028c0084145839e2024001814516b61fb20a2c08100061e4c0e7880906921ed41a38895003e224443187670ba632ac40e8145091a0de45e58a8d10a10de611b85b50006161438443499952000a0a2c003003e16142da82370289047e05288eb0cbe235c48289570d0a000c294801d0b0a0b5416b811f0222299c461434799ba000a17dc40719810bb652e8002839f1e4c0e7822584da1ed20e7c0030b0a167c38e886310821d9c7ba82630fd906e616a8201072a0f8c16a82d703ee04345108473084610cc2ee851f0f9615c20c3c0a51621020600185850ba60b4402580810f1d02fe0558bc480d7082c0c840359dae26c2001c0350006310a01ac893000700d4001822d00d5000e2e98187139a000c05f8805017206e41db8439068d06e601a806b09ae27da0c3c26f00d7073c5a181cf08ee00d40358d89112202fc0dc8129039e123401a83190416329434086890d7e255c36e8529108210e46be8a2d06920c442d881868373073c0dc8b0c839f06e401a806b1b1202fc061831700ea073c3d987b71d3a1ee20e7c883112202fc1058ca50d02255c525888e830f16cc34740d188720de203ac3db06fd01ae05f807505da06e406885d3076e01ac13289cd0006201421c8ea1041608041128186837301d40688d13039d056e06180aa80eb02fc06180350372056c03582fb07b601d217dc7b50372056c3f68f8f1105056e17d8035017e030c0ad83e1112a01d626583030b1e01d217dc2fb08ee00d405f80c3190606e43f687b5112213dc05f42fb82b600d41f080bf01860c5c1bf8035017e030c64181b90fda39943da88911082218c1058767111e31ec292872d06f6257a0adc5d303721fdc1e5815b000602fc42e883d0ebe1ec401a80c3190613140c341b985f609940dc847707e506e601a81b907b60bec13280bf01860c5c1bf83f3817e0fcc295888a87e7174c29042fb85f611dc77482fb817e030c01a8265078a06e41ed831705f60dfe265830300e90bee3da8891186a223a0dcc0bf0ba6056c2d48265139a000c3d88805017206e41db843905f506e62e989cd000620143d880bf006a030c1e281871b2621e423b837e81a3034401a81b907e601ac116c3db04590fce13d81b9806a182c1ed8a930372034405f84a909d615541f985310aa61e8a298c0bf0a6204a415485530af61f0a275c1b901a202fc15382b1198e1f1427587b2895300d430583db0b4e186401a83f3037213443da80bf025214c41548ec5095215ec3ea461984ca1fb2305c0d10c1601ae2e982d10fee01ac1e5460b81a20edc05f81b9054e14c63e28cc6876f174c35742ed85da1ec20dcc0d1017e06e41db888b04de14aa1f9c0d1110506e60dc83f3076e228c0ad803507b6132c05f80c30a610ede1db83f3006a17561ed8a928a6314c42c7c477062d14c61818c5106660e6402344018d021a0c482891313da2ad21dbc0d1017e0edc36d43f3912a0fcc0688657017d0fce01a83f307b606e42008eb68a57154c40844018fda0fcc01a8d3b0ba603441328af3080114864e684018c3202fa1f9c3f302b7174c0ad887e87e7034405f8877076f174c0018f251e3506e606880350ba60b4400f81b909960edc13789cd07e634bc29043f384f60ede01a81b90996174c06882d1076e0eec697806a876f00d40dc84cb1a5e007c3f487b104ca1aac40241b981a202fc0dc83b704de22542958644876f02fc0dc80d104de09ec2aa41b98a6200d405f81b91a76046c3f6826505ae1a044ab84010f7a22746c9881081a300d4625803507c208b40688035017e030c641889081a300d4625803507c20344116c4d70b4d03461db803507c20fcc55680bf045a0344663858f02361e9a2c7c54d14fd034615480d11d8a12a61058e5e876f0edc11643f387e608b4254826f1022188c05f43f38b1e00d4254826f017e08b41f086f9045a16a401a83f30b1e3ad439189570e5a24fc254826f07c22fec23b8ceb1016021c475458f895209bc05f8647045912a61f980bf045a0eec01a80c31906163c25488a3108a1dbc43487b91d6a1cb449f8633176912a601a858f09960fcc11685d50f7a)) (q (ReplayFast.packedGroup 6 0x21aa038c125006201c20b3c16704c2239a0c1c7b91d120526100892681ab026403880d50b8e0ffc2118aa910d611e445840d581aa179c2f182c918350356222861a80e33b944484031824a14c4018853b0e1e178a018c0b1024a14c4032811b075a030c77d831700620e6c397834308463c0422285c708d624442f1855f07da01c406a40318a620b440188059026e05246668ccb08461b1a0a4c531088a1b1c280872f08c2171a092c065011a1de445180b1023616240188055073606f40928b551129049608d80b100ca023445185890ef200c402a81bd07360e8c127809905a2227418b81831042052411e8125163e2aa435e84a3095a12ac31f85730f7a216407785e100862654024837b08ca01f2092c099011a0e6c08d858900aa06f411e812507460ffc204841b06f617841aa857305a6128c345437b873616241d680c30bc6332c235855f00e20fb419882f313821af4472893f0e262e7c2d087f5095a0ee21aac05f0b1221244388777088a0e2c43988e3016e137471587d8847b0e6c04685890132046c1d680c3174a15c4251851f0bc2168455487110e3a0ffc48588e90c1211ac16980cd07da135424b87bc837b1de40fb821705a61ef4342843d1371052604688a30ef200c41cd85890746026408d81490bce1fd42198b9f0462197c33388c715ae1afc48e87130056267c4e085a110b20bcc251833083071de445180c314720b0c0a485ed0bca179c1bd88730a7e10cc68c80af1de615543258183044206f415a8730824b142c44a408d82362b2c2bb86ce80cb02c44508065011a111452a8124811b02c404c811b149e2fa404685c70a720e6c1ff857103ee072616981a796de1a0a092c3170eea0eb406184231e0211142f685c71996178c592855f0ac201c423583ed01ab289419840658236229c20e809911422c7c35e88e905a607dc1d187750162019429d85e505862c94663839b0b5e15c42788ab880cb046c453841d0132228458f86bd0c7e03bc30480cd001223a4169806507461acc423877301623bec06a81a7198e16bc55c81c906aa04920d3ca3905863c0a06acefb0236229c20e8099163e1af431f80ef0c12033400488e905a601941d186b3108e1dcc1a280d5198e16bc55c81c9024b24c411e860e81ab228477d88a7083a026458f86b30d7e0e8c49c80af0eea02c408d82c31de603541bd8125034e0882058c11b0e1202c447f86358132203c362824d8172165c0bf865d046e189c66388e5054e34d2058c11b01622b2c2bb858b0d9e2042058c11b101e21b442388a7083a0b5c36786810d0615fc2bb85ab0b5a16bc482863912260954352824d016a02c431a80dc8e13046c47f87088e5f14e42808a610ae2128c0fb89268e1f11f422283428cff046c33f470d8b421c444858cf28e1311444078709043a1b1415380b90b2e331c11b817e8e13203c36988a68dc70b4c53e8cde8da70e8c05c89388d9f302c16b449f8586127a366c22f04621fe22acc5590a3e351a35bc23702522b8a33fca2305ad186e63c8a4d0a0222422fcc4e90685177e2cb861a8203040416642f987460eec16b8c5b05f21a02275c7f51406204217cccc70d7e0be2262c8c70bbe29ac179814f0cfe2e043e744198896179a206c7eb0252245c16b85af0d12331c36e82c312d636c21cfcbd3102a155218eccc705f30b0c092c5e71666155208ac4bd04b502363ba8031964a0dea00bc2d1062a00c43ed87fd0e9620043ff880d05f2131434182d705aa04540ff86b7002e17ea018ca0308a21f943a387e10fc61fc405c808d022a0b5c6bc86810d0600c44828913156a35fc12681cf0dc502360b0831d024a023434086830d7e244c3868d7f049a073c2fc86cf073d02360b08ec105aa17fc35b86d3081a0e7c2d6808c863b165c05c82d71af21a043418687006e00c4482861b12261a743798251063a0c6c35b8c730c290c5618a8db309a614ec59689f11aee234c0c28a311b8e0b32203ca030fd503ee1f085a709ae0a1a04ec16108a202743ed87fd0e9620043ff880b101a027c17c84eb126a1a0c31380fb080e106416a839f1b02005c366409d94061be43f287470fc21f8c3f787f1013a0b5c16a86c1022a244c35b470781f61b341cf46f98d06231c34086bf13521f8c04e87ee8d8b1fcc501880e87f71fbc501880a878b1ef440880c3062a0f146d98cd510b10fce0c683151b66202c1878bd5086611146b286c507f6187c3208803101213fc1f946e3847608e446f46db840e13e416a86810d0624144898da115691b0e48c85be887b12dc2568859113a2254770853b14b623121c5c39b086611142f083cf0d7e1c442d084a30aa615aa046c38b0e5a02344748c68871704a448b82d70afe2b02046c0b902c21c8c396890511d22ad412882d705aa08e408a81e1087a17fc04686d307160e7a35bc24d039e3602357c8a713ca2222355c23115d91a9608d809901d1127e2f38d01093d152603282010a91127e2f28ef304de127a347c42b0a32171a33fc15704de1eca32bc50f0685192e12e81a70515069612e828b034e06942ba449f893e155210ec21d111115562aa825c8c8f17942e586b50c8b34e42e484e7068507b627781ed0a8d188613285e50bda3bbc30ccee51125182e69c85c909ce21ba2c7ccdf0ffd15ee132825d114209844f8855583e2) (ReplayFast.packedGroup 6 0x17d42fe8d970b5a0e9446f841312d10586476815d1b0d04e640288071a4e13344044125824a04e444586db0f9d04e669384cd027210fc3e04139840e0b7434089051cda1fb2092c0170f9a1b6c43f40d5900a201c06a880c822b142c43b41098fd21fac3f880d587ae13ca057c2d7120e1c8204ec56508d501f622686450bc501ae05c8974802f058400b8897002e058465e40659c421f8a024cca7034205dc5bc403180ba28c4460402b922a171200bc02b0236030c00b803100920194137849f198e01ac5f08e75184101ae3f58e730305019601582650061012600b80310056026408d826f04ca01943b287eb0f6601240358c25022a2eb43e7832916ae371c5c84065818600ac01880990822019424f8071998e0e8c3554065805601c4268801700620994032826f02361e843fa83a318321d240fb82010f8214442e3856d0aea14e41ac83990fce2c9435a4071802e00c406183ad00560994208826f01320fac4b7849f0746331c35580d50fc501ae015801700620994137811b05f21faa032cd83081901263f5884f0f66220c7c98cdf098a189a018c0170132046c018804908220b5c3418685111a18bc68b87da8063005c04c811b00e200c420880648093101c4034031900e027444540178056030c00b8031009209bc6ac849f198e11dc08440498062005c015811b018601f409c816b0092127c663889100d6082c16980af0d0501ae1d1809902361cfc3d687a90f423b2c0c781250d550126035813900fa00ac024817313ed05ae09c807d074600c400b802b0132046c16880c31896012424f8cc702fe05ac42a87e30416060e47b8b9e82d7026408d862902d505fe3d086ab07fe39520b5c7f10f7208c476340498132046c024816b00e221620b5c62919be228c0b3c62711ca02c209cc01704de00aa092c2310812106c32f866711ae24c454186850b6e1974169863d016e083c0ff861480fb00c400b802b018609bc56d807d093e331c084c85101ab1ed466f8627015f231c64b407d80562b6c01880171dba00ac26389e104de0e8c04c807d01aa1f8c42c8939016202bc35e893f073d03562a6811b19be00ec31286270c5618bc48588e50c3e1a141698201016222747598ce8816302646f4407d87461e843de841d111a1aac360831c806300ac13280178062005c57f84770119005e06182d1005600c407d807d002e2f5404c811b09ee0fec228816101621ff43ed87ff101a202435887c3040e0b4c34086830d0a1afc46388e50c5e267c53a8c670e0d02c608d86f91406023416987f10d62081c3e04031802e00c423b8809013b0264126403180fa005c0158bd5013a312c0188808813b005c03e8bd50236027401887ff0f46203410586e280630e8c04c811b017200c468c8cc708660a9c2f185e71a92172204ec27b005501f600b802b00fa3b74404808d94061fb203ec2d1062a2f542988adb1956331c018837f0ffe00ec1f98ccd10063c044044031846e02e40bf4017806201f427580c305a200ac07d8017013901f606182d1005600c407d831509d62f5404c811b083a0e8c27b86d307f62c7c49c87fd0fb61ffc35e80b701661aac576830f0c1218fc1198d291bd6375435240318056026408d803104f601240358173114627dc10586e310b101ae08d809900e1012603887bc8063026456d827b078a107401883a3163e24e435e80b90c12163a018c6d306fd00ae08d80310056012450e82d7159601f42c585290fd609844034049806200ac0358049153a1a0c342807d118e18bc3b280b1011a27c429d82c3164a206c5cf87eb04c21ecc66f884f097e0e645f3856a816300c454e802b00fa2c34058404982360124443408d80d6026454e86830d0a01f44728953110a161c2d084a3095a1ecc44189f5011a0ffc0b5888d0fd502c6018802b00d6026454e86830d0a231c472895300fa3b4c44288070b4226a425184ad0fd61ecc441816b110e02364fa850909160ffc54a407d8d0a254c34188e50a4101ae046811b1116012616b8579159500ae16880c3006204e404c811b0eea222420880b101aa04242a682d70d061a1434386890c722234317869d0dba03bc3f980cd12b61174024806b0a5600ac2198375164a178c03e851f04c21eec11582b10ea22512084c0311112104404c811b039200c445080b1188e228409283a301aa00c4058888908220b4404c85c90212179c1618cc70d561fcc15887d704020642084c8a1075a030c1fb844d085e0b2c08483590af60692092c031189202c206ac0310c6a02c644480990d5e1a0c6474031823623fc5f780b10062026408d83a3024a0b0c66380d507fe1aac3f9806b039103560588125059200c406a854d0b8e059c0c18c1b0bc5060e22284e910dd059e05880310c320352092c3a31df602c401880d50132046c2f285e70866346405784ed0bca17b4305854d05a2151c43781f10d1e188477982b281ab035463e808d143a1ef413087f481ab026408d88a700e31074032c1a705ad00c60588065024a00c406a807102ce108c23e886a82cf00c40588065024a035403881bd0586207c2c483a3011a026408d85cb0b8e059c2f184e703060ac44f981d503a61fc45cf823115ae231c01587130b42128c0d58e88830711dc28d41678b1210cc2228d19193631e405787d502ce060a0dec5ed0a82))))) (q (q (q (ReplayFast.packedGroup 6 0x4a405741eb87ee0d0a0efc3990ae507562d480030b0a1c4438e871312ae23a44898af90bb20b5452285510751074e52d8d210bd9072602b8372838f367416a82d7022236020decf6b000506ae2668b72834b026468b41918006220400b879c831f0cf41a0851a83070cf41a0851c82ff0f3c1e680bd004105ee20b8f2a82e71a0c342891312a6347c2cf416b958a1f420b4c5af0e221c74389867711d2244c14780f305aa16fc0ef81c3118505860a683870539051e0fc82d481f700ac06bc11b11fd00ae06b87b501ae00ac03e80170f62145c7738e1305ed035e622826f188a01f401580d7028e030c1688f9704f603ec25386cd185903ee1eb88dd01f6145c764414781ae051c663826f04f61cd20a3c2a904f63c5469c85cb0a0e1d8a06bc0170a6609ec06b40d591c21ad203ec9ab188a09bc03e409b812e035203ec09b188a01f41eb811b028e05844088807012e105c5ec41618c46051a03ec147188a026c01584f302c205ac03e84a7012e05a203ec09700f905ae168823f018603ec2d384cd12f105a6737880880fb046c0b484cd08ee0c5c253816b1cde204440687ff082e01f20b5c303099e122c19680431c0105860a3815b847e056a0a3cc4504de311404d827b0fb61fd40a387eb082e100464741479a4e13343f640fd882e2a7a04dc0fd002e1ec462280c31bce026a07ec0fd002e10dc62240fd988a005c3d8809b100a035605c8a008137005c13d87e8812b025c475408995ce2454647407d953e394c36b403f8d220bf2015cc45011200ac04a803f0f7a1ed43cf826505a2060c7738429084a1ebc28285c911ce0acc2f285e709de11340838abc807f02543cf811b188a00ac01f87b9040e13e416e8683118e244c132807d0f4100fe0158c45011202543cf8c570e7e1ea43d682651a4e1e8401f87b2812b3114137802a8113005c6228437005500fe04b811b082e00fc729809b11e901f604b8e6080f7279c48f891a8057005c01587b10f461e7c08d807b0f7a0224103814700fa06443d0407d854e344c2e58647084a0b1c03e40898f4602e43dd811b002e1ec43dc8d890f560c4c6d987b7061e177c31280c70196021c04a8089006e035407e81090f6903f62d287ba81ab1ee46c487ab0b4e25bc5e284a308823644228817d02f62ea4078843b089a34c46b640af87022db46a3407b80561e7c08d87a300f613e406a407b8f761e8c00b87b10f7236243d583131b661edc18785df0d0201ec1eb8c8f0f6501ee62c87b8805700ac03d80fd015e09ec0b087c3101211e472881a482c3046c0b081910f81058608d820702c20f6c0b58ddd024a1a243f186dd0702063c54f41618b4e135c0b0416b82360f5c0c887ea82c3081c08d83c7032205ac6b340af8236005c402827b015d051e5618cc681fb00ac03d827b002e03f4402880d09a613cc084880881fb035c07e8147024a1fb20a3c4cd0b4e04243f88125812e08bc3168d1682133b9c28489f51c26051a07ec0170211035e08d8017015f06443f4407b80561f5c407807b015e22246ee86850c5e035c09c87f281af02bc4448ddd0d0a18bc103811b101e345c5618087198e0a9c51e40af840e005c43e80af112610a42e588dd128e2cec14a85ec815f203c5de8cc680f7046c407807b03221fca03dc01710fa228407e80af08a2203c43680c3024a0a9c0b08cc700f60c6406b40fd9b923b8a06bc0b90b2e046c5de823703f209543398a831a2e032c04a85490876035c07e407b82fe10b42128ebf149e298429c807a82c33b644fa412588a2203c06184a30982135444d885707de02e41878bc71b2205ec0be8451002e21f4423886d0ee6177c3128d17010e02540448bc50bea293c2fd85c701e23afc2268ccc815f046c407821d017202bc66382a706da1fca057c597023608dc4b8402b988a02bc092802b0fb220446ee86850c5e09ec3fa8139812e345a015c41700561f0c20b8161005713e40158ddc824b005c09c811b04f6049206ac0b9009902be62280d5025202bc408827b03221fd2057cc45015e1f0c0b0c27b0c461f02057cc4501aa105c05787fd0e9620041bf87db012e394c341803f01363292057c161025209ec05c80af0fd9058613d817302c1035600b80d504f604263118108832302e41b6404d85ae1a0434189051226396c02685be8307171c27880170f6227d43dc82071c9a1eac0c187b3025206446ee418387ae1224693417f87de343a0aac6a70b5a365a04dc4fb09ea04a410281f9038e10d461581290482362c2bf86a70806258a01fc129007e060c652403f825208140fc809b185600fa04dc1290afe1b0a01fc3bb0486090404d808b02aa2de46c38af70876183401f817f0b7d00fe391872d0e561afc30486dd07a6032c22d831b007d069e3738494834b171c2788017100a27d4266880d0b4e349c10383db100e32943ff812903231a1c1c0869d0ab1063e6a383ff0a3e171c278896082ff16b456285bf0b8a15fc209817e83071a0c4b48a7103d6231c20984030afe16ac0bfc6a70486022c082417382520b5c340890502e639b436d87f082e704a416b8681120a362423b8e6d02d71f8c3f7830f0bbd058609482d70d02241400e8683118e005c42e883d0fd21c84476816b016a055410281f902c105ae0948ca50d06231c48988ed11d62b140aa815d0116) (q (ReplayFast.packedGroup 6 0x24fc11782411732004c38989131b3a281420b85c501d61c444858755003202bc0af40eb8eaa1d6c00c83c8815f08d40894067800a02bc385406380fa162c03180050e163db44c7406384ea002a006c03b033d002e002807d0b161c2c380859f0e3a182405c800b023a032a005c0050e1601f42c587010b3e1c4435f80b90b32020c1f7800d079e10ec45e89050e3a034437483190e361b744748ab51cda094411c823b0e9203ec3a0813b02fa03ac005836f024e018c033845d0ea60ffc20b89890ef105f61888695030104ee03e817d022503ee03e87550eb60e22075c07d0b16001425684910e82095c117874904e603ec4c7400d80fa162c2cf8711120a160455a400b80fa162c2cf871d0c12002c00680c713b604a43a482730ea50346068807c8107020c03e858b000a03ac380859f0e3a182438580871a2e01f2041c13b00fa162c00280eb0e02167c38d86dd0e3a182447487110d7e241438587550eb6006405c8083025222ec06380cb08ba002c03382510de60b6c0f0861481070014075870100fa162c2cf8711120a1d4c0418e6d0e91020e00280eb0e0201f42c5859f0e26244c38581a501060b3e068877a834b001414f82ad131a2b9c3bc408380a6016c02c81a51322001403e858b0b3e1c4c489870b01061de402d805900a62b9c3a782b91151020e0418768834b0014075870100fa162c2cf871d0c12069438541d38d8e14143b4413b800a1c2c075870100fa162c2cf813b010e0ffc38e860907820694378413b8e3a182438886bf120a01f405c80c708a622e2075c07d000a03ac378813b0e92287c0e980a516e1074e00280eb0de21044385413b84ea001407586f10e1601f42c58023004a167c38988e50276034c0438bbe82770164029813a81d701640298023004a03ac05480d304ea04ea075c07d0e9208bc0758b98830f109420086c681d7008c012808701a6043403e858b0e92167c38d86dd0e26244c38e863f127e08bc002870b00b2014c3aa875b003209040a7813b140a22dc13f82e705d21d044958dcb0ed2269431889b50ef224b457384170e4e10ec06e84f101d5044e3b6809d88ee1da2041c2ad0b92172c69c8505084a1b1a03ec1130106044c146874d00b60164013802500fa174c167407d813a00144c781130e9a01f437880170e7a098c0c3874880fb0ebc3b2807d000a1ba446e876908ee3b9476e81d2875f0274057c0051ee2263a04ec07d000a1ba44c7874d0eea09c41378701013a1c2c057876886d310b436340af80a6016c02c80050e02005c4c88741021217543b88759041612d40578baf19490276029805b00b2005c4c880050dd20f5c46e8d27013a1da44bf8ee503a714140e986c6813b10a42e383d70a62027428086c680fb044c03e87530107020c3a482310e9a0014134826b0e021dd406bc0971731020e12f874c80fb0014041870100fa035c3ba407d800a166400186e900a6016c02c80830e02005c4c88779022616bc3a6826504de01f43a48231075e1d941eb843d0e5a0da434188c7135d0da608985af000a1c0421e872d0b7e17041a986a1075e1d94029805b00b2005c4c88d27094631bc6358c6d129a1d94002870100521d6c00c8771067232741b487591df20c3c65b443d8eaa1d6c00c8cc2875f044c11885af0eaa1d6c00c89210d021a0c33b88c712260a3c31985bf09c2365a041c74d010609c43ba40838ef21d3413187490776044c2d78005075e1c2c2cf87110e3a23a449f88ef087e08c433b80f317320eec3aa875b0032020c1d542cf859e09721d7c05300b601643bc81130e9a098c3a483af132210f421fc26d0e8110f61ec85af04620eec01187550eb600640128b990b3e021c388871d01a619dc474810d01e631b422c43af875e044e3a6805b00b2014c3a78025004e3bcc3bd800504ba0adc4c780030eaa1d6c00c811304c609b43a487411eee2972089c025004e3bcc3bd800504ba0adc4c78003000a044c38044378f2e1bec3dc409d8842296c222809c83a70d040e9441b842a38ca206c1f30a95102620e888c880f394c3894401855e38a21fdc8c711dd0fce20789e681fb048c07e43ed841625621e8c15711950f1e15185ca852708c414943c58076148a1d5cd5f19890d561dd859e82eb051c7b041198e26244c38e88e906a9043e2cf861d0e2502d61ca83d518a1008605c858b023202d438b80c9005e00841e8858107563a9a010c31100421a4c0ba8da2816b02d408780c68773162c46842918852262200fc017003d05ce0b98c8e81cb16bc11b87110e3a1c4c33b88e912260a4416b80e50b81065611b858b11d219d433e82d505ae094c14780f303c201a40ca8dcf18e90ea61f38a28874f0474291423582f205c2045c08b04690d265628349039e1a9a1cfc15102b2237a0ebc1d70d650e2e1dd8f6e86ff105c6c24189897a14ec0c4437b936611ec44843738ce219040b8436d855e26fa1aaceab038d0c76366824086370ac44e841b9877a0bfc0dc43159af61bb2106c039041a068217ec15703390be629d8e0e8213131c084896e81b3141c06c42f7871e07a214ec4af074d093618784af02f208bc1dd8c270481073614c81cd053908f651880310bce041c14c421d80e6015c1cc8df0841f131c5c0416782ce06920ffc59101a107f608e8f3083e308340fe8972815f) (ReplayFast.packedGroup 6 0x12344a443cf94ae3be21e4c48d1e1d0ece78e8ef8875f3b7c77c425b84b63be21c6c48d1cc907a624681e883df07bc77c43899a763be21b7c9f11df10da66e38ef8867f36cc77c4317975a3be2188c48d16510bfe5ab8ef885ef25fc77c4185830a3be2174c53d1df10b9e2a28ef885b714dc77c42cf891a1362148c4c11df1094624684da847712fc77c418b891a062a11cc48d0a8d08d62508ef883c314ec77c41d3891a120a0e7c47d1df105d6246831681f712342a540af89723be204ec4bd1df1009e0578759013a002c3ba8005004e0f941eb870101a70014378801702ea1d4a013c00501a6263c01380fb0de1009e01381a586be0d8c1de40fb8016009c3ba807d002e0e8c39e827d0e92019c20e87790a2a1da2069c0d300161dd400282830e0202bc0688758815f0274013835b06be002c3ba802900460f84197409d804e0d6c1af800b0eea00a4011809d0eb203ec198409d813a001438580af0ee2073c002898f016a082c01d81a4839f02740bac769024f01f423b8ef91c42034e0758740815f01f400587750b2e027406180050e16093c01480f50e82049c3b68db3059d0276002870b0e7a034c3a0809d0de205d43ac813b015d05d6013835b06be002c3ba802900460f9c19740af800a002c4c780030dd2009c278817d015e1dc41058704813b034c3a080050e16009c1ad835f09e2002c3ba807d00460f7c73b87590b2e05f409d898f009602bc3b88381041634141f64027800a009c3a0809d131e02d439e80d380160a143ba40b5800a002c001802b0dd102760058775016a009e069800b0eea009c04e817518961da20bac00b0eea00144c781cf0e7a0f9c19f805b00a600a401189d30986151c19e8174839f002c3ba805b00b2014c0148023002e264417f83db065e0d641de409d800a009c4c7809d0eb200ec0698771041601f405c811b15b1069603e80b902522b6204ec00b0eea1cf413e809d01a61dc40028027131e1d2477c819f8ca601f20bac0050016263c0018e090dd1009e0ba800b0eea009c069833f067a016c0cf87590ed211dc62585471c11067e3b4807d1c422dd20c3c2b90bc90346005877500fa38843b6897f0ed1009e0058775004e03443b684bb0ed10346068817582761cf207dc4cb0ed10346005877500fa1da42658e210eb1009e069805b067e113c03e8029004e00142508ef901a21d6407d813b801605d2068c76900fa00a43bd859100161dd4011800506020cc4199838d07ce1c2c068870081a700a4011813b094603d43a0817d01a61d6207ac00b000a03ac07a898f00061dea0bec4af022504ee0058775027602740be875900161dec00187530eea0a0c005877b00061d4c0758741024e3be20bec33f09a20bda0bac2830ee904ee0058775015e0a0c002813b0eb203d43a0807d0052002c3ba824f1b6603ec77c413b8052002c3ba802309a2034e1c7833106021da2057c00b0eea00144c780af0eb236241c780d30de20f9c00b8700815f0014014800b0eea01f412780f51b663be43a080af067a03ec03e800b0eea016413e8749089a08bc1878d3113b9049e03e800501f7388438040f580161dd4002818d01d6263c01582850e7903ae00582810ee902be0058775015e25bc3b440d380161dd4014802309a20cd2057c00b0eea01f400283d707ca0f8437887010eb2005c3a980af1df2388405ac2810e8102be005877500fa093c01482811b65019e1178b52804b10941b4402182ae12b4465400b80ce01f42c580210e92167c38e893f11d208bc005805b00b2014c0118025173234dc043809713221cf41ec8f4e81070e142ad40678ea601f40108749045e002c5cc808700b601640298023004a029404b89910e7a0f644e1406381ea0b5a010c05300b6016403189910016019c39e83d90152008c01280d300fa162c010859f0e3a23a452c4067804219fc03e402180a6016c02c80631322002c3a9802105221de2010c75300fa001413a870100ce1c444828dc300b2014c02d80830e9e00140338713122617042df80af134a1da4139874100fa001413a87010172019c38e86090e221afc48287550eb6006456e80871d320082057c07d000a002c029805b00b2018c4c882750e0202e4033871d0c1200a427c87710ed202d413987590e821c5c01d80e70195020e03e823700ce1c44482800504ea2ad43804063800a018c041875300ce0a7c1568713131a37cc3bc4083801601f42c5859f00c6005c39e80eb0ef2020c3ac87131226073c38e88e90eaa1d6c00c8119126610742d589a1015e1712075c07d0b16167c38e88e905621d1455382790e81018e0318779001617242e58d390846074a031c00500c6263c005807d0b16167c04187590e26244c38e88e9002e1cf43aa875b00320464499841d1636073c2e285ab015f0bd419d827902ea1d02041c0170e7a00a401187550eb600641f18119083a1dc458d839517fd019e50f807c80c7018c13a873c80c70e8c03e858b0b3e026438988e501620ecc69987788017001400586f100fa162c2cf871d127e018c69b8748801701f40318749045e162c2cf871d127e020c3bc8067001602bc3a2892b01d502be15785cb1a72061a041c07d00c61d24117858b0b3e1c7449f824100ce020c00583dd0eb2001438580af02a603ae13f8740815f01f42c5859f0e3a))) (q (q (ReplayFast.packedGroup 6 0x15b41ab80fb00ae0e72170c11504d623b4402421d987e0a043d8826b100a0a0c3c782e10305011e1ca8335043a011a170c3cf0a55060e4b7887680d701ac08ac2770fd101ae141806b1bea14c40c1842b0a4e1f3461d8114830737d429882e10a52060a298c5310bce083402d82bf05760a0c113839b100a1e3c2ba80eb09a214ac3d84531888a014c014839b04d615c42ba80eb100a078426887b1109a0a0c710878e822b37d40e0818305c211140298029073615cc29c811510bd0b862f38ccd0bc6016c42f8561026a0d8c231418385c2060c215826b050225bc106880505061ec41e7878f0a57388442642e185c2143c280885f084610ac76842e18b92171c214842310be14e466685e5088e0b842b845298a1a21da293c5130a06217a291c58b01ca1672290c8cf15cd11de26a847687d3334c1f4451181a215ca035c26b100a1e3c08e8de700d514161e7831289ef0d4c26f833a85d30ba42b7446b826a04bc23544ef884222ca0dcc1b9000d06ee04b81ba809f02a4505400980120d3402744ed88560d0a275c3d70b4d055634b815480c71a5c03141958d2e065208cc69702310eae34b83aa86931a5c1a441f18d2e07c2270c6970bdd05a634b8168838f1a5c0e3439f8d2e0e7a024c69700910e9634b83a489b71a5c46f43398d2e0ce2019c697006504ae34b812a87d31a5c1f444d98d2e357226bc6971ee9133e34b8f5c899b1a5c5bc44c58d2e25ca19dc6970675130e34b863c89831a5c35644bf8d2e17fa25ec6970c29014634b805089771a5c30944b98d2e1a9a254c6970bf5129e34b872689431a5c4b343fd87221162123c09f17da091a0ddc20302ae2fb474d4137872e04d423340ff884e116206fc42108c2001c1e0848907fa02a412580ff01be04dc01481bb16f512662108342892f0e44213845e891b0e6c02d448988c201e422f4483885211c223ec4290b9911de1ca857488eb0f941e044738b9634e4238c423068511be1f285ca88db117c22c8103026a11ae014805305d215ca234c3e30266116216dc42305b60d0a0bfc59702fd0036257800c868f0eec1a343cb85720f2a228c5931d5d10be228842e87d711441f5439d88a20e72226c4510899119e2398cb888cb11b465c446388e232e2230c46f1971117e2358cb888b311d465c4131826232e209ac135197104b60968cb8825f04bc65c4423884632e2210c421197104ce0998cb887c70f8c65c445388ce32e2227c463197111262348cb887370e6c65c4397872e32e21cac3951971111e2308cb8888b112465c4441888e32e2215c44519710e461c88cb8884f109c65c4429885632e220cc45f19710f661ec8cb887cb10a465c43e187ca32e21ebc3d719710f561ea8cb886bb0d8c1ae42db85b6297a1e7c3e119710e861c483128667277c185c00315a10c1e1bb841308b9096e12d81ee85fb2a2c70e871084ab12b40bc8a1480c708bc1dd859d11961aa4388871d120a23a40318254847b244c472841d1bb5085e0528eec84270634015420d83c2178a0fec05b083200a20eec11105ad067e2f285e30ada2cd4085805d03ce01d4166417d80b6179a09dc20305f9018e0318824824f0f9c21e4113817214d201bc037159903860db80e081eb10e40fe4005800a08f2018c005006103ae00284a881a700141e740d1800a085a03ec005042501de002807680eb0014592405d800a28c202dc005143501660028b9080a70014529404b800a240a014c00500b9009e20e85c4804b105c591402382ae29ba003c005000d006629f82bd0bd1002e2bf85811571001607a80050882008c00586d107b6114a005c0050046110400c89b300161c0c08486ee8017001403a870b004a10e400581fd0e01002e002800b000604ec4c74025800a00644d980230dbe01f4127844100521ba419f8e210e020f7c2274019800a110401287030032263c1418701024e1bba012c0050096263c18c80230dbe1104013807d05061c040938e210612073c363802514da2624055404b800a01d438583810dbe05f400580030416012c37480d11a8d006600280750e160e0436f817d00fa082c02582dd0d0a1a1c328869d1e16157426f811302f2149c106804b05ba1a2436e800500ea1c2c3aa801905b2104c21a8d6a8097001403a81230e15008e03a8441004e014c0148023000a0164380804b0da20f9c549830b00b5012e00280590e02110413e89ad00fa08bc14183bb00ea012c4c786df049e009c0148319060e034c4d9833f061e1bbc07588c712562694107814f049903ae03e817902fa0eec372849881a701f4329811281a3147c0ee40b582f20dcc38f405b816a271a02cc00500a6016c02c8991002e263c03a870b00fa110413b8a9b135902d619784d1074101d6220800500ea0f9438083d707c2034c36840758882001403a818d01a2263c05a82850e0103460758075800a11040cf82830e021b7c03a80d10da101d600286ef00fa00142208023033e0a0c380805b00b2014c014807509962644199827707460bcc4d681d7151d067e00284410dbe067c368845395261bba0cfc07d000a263c22084531366044c710870104fa067c4d64453800a1104227c96f0ddd11060058774887f1614001440d891a103210ec48d043907b624681ec85f30be477c418983123be221ecaad1df110ee2468d2287df) (ReplayFast.packedGroup 6 0x1e0c04384f1045e388c121413d8f0e03343be80fd040e274420b81230702117439286d909e21a6c0d58e2719ad03f620b812305ba050c34186890f1e244c36e85c506fe13c44e881ab060603f43c540cd882e1e1c091820b02861e3c09e83db0199050e09182dd0d06244c1bf89d1082e171427889ed0d121b744728d4113d224cc54f89cf198e15f43c5816d15ba132c5a2848a827b1e1c64786890dba04f43cb896f0f2504f607e878b15261e4a033c26f04f61e0c03389ce81df105c2a5405f8b4a08bc02f878705020b7c02d877d16c219b446382411256053c4a089d080bf08bc3c480db0f1e04241ed83d70f361e2c0448c8f082e0c3c66386810d06394c478805d120a028402f84a081b708bc1d18067042e0ffc4fa879a819b0b643c5406193a21e3c0308797040e04f2030c27b056625b2028c051098a196420280db0b7203a431b863b0cee235c1498249028606ca004c11d1506181c36e80cd01de03a422b845d00c200241a683f50a9102ce1ca80b2835f14b40d784e4801f0c940078320854310a416d421f843e0a84175439780d621ea1c1c897000620ba1a8c39508d10c8e27c8ce4826f10ac09b431f802e1e4a107c0170421059e0948166840b00ac3be416784160b62065ce450f4502de16a8205158a12fc6ce83a51d521302059c1ff08cd01965c089d08093335c1c0803b1ae20e5c3504013861e00ec25a816715460b74342862f0ca21a6c0668ca71ae2004c1c280b2807f07ec0bb852918d900de2d280650fbe00dc3c08d150a820f9c1ef8e5d04e20f843d087e30fd2096c3ed840f095e05e4187835105e61fb41b5864d0daa00fc18f8b64807f05e42578a730342053c100820f13a100de03287df0b4a16640618555002e00ac14387e90ab20f5c1ed83a102521f8c257830f00760e0c024851f007e00dc0658dad0c4900fe01d8129016d00de3ef81290b3200ac2aa80170fd20e84257830f00760e0c024851f0fc200dc2c98747007e0c8c21984a90aea0dd46b083248953016416585e6864700ec18784af0252307c2f886090caa0dd46f68575002607dc0d140498ad62cd41ba80751e2217c201fc03b0b260c3c2578129002e125437686eb0caa1a7c36e804906460c1c01f43838fc200dc28687ec82cf164c0658e0b0c4902ce05985f5009102de02f838300ea25ac2f84049816e12a40fd8048806f00ec18784af0252274466482010d0a2b6455186510d36056401b804880cb09ac3ed82830f020a043d0816707b601941d0416785061e0413587db05021e842ad855902ce1fa22b7c21f13a115762158421091201d42f345598ab21fd22adc18d079e14143f18e21031115662a687ed1932131c4b7810912da27d43f480170fbe0b7c17285e70d6a15d420c8359085d15062cc854113321e822a0c54d0fea0a0c3ef87ed1932131c4b7896d0a82067c1f083e704e2147c3f187db0b2612bc187817909361bb4474867509fa331c7b287428aab166414082130fbd154615089d08a97323c1b2c6810d06241448983648a93184426045479e2a2742110c599042634520f3c22113a105f629f857303ce179209bc13702f90abe15789d08a8b328c40e4543854e11ba19dc539067633322a0c36903c215b4029819e889b178c2f282bf0899041e083844c83cb04bc2308459088a0792277c5ad08062c1a26cc3d509dd004600b801086771794085844c84a7094c19d44bb81721502249c58b095a1c32247c39507c6119a22dce2d08b111567558d9d1b9635fc25c4019803204bc231443d885a171a062c3e508de14cc003847b0496031221cc3e507aa0f021e6c1d716ed0ec60bc8540874302741d0825a872f23a454c436b8b2e34321a8c4af061e05e42cb83a30d720ec21a7c3cf087903ee26a804507c603ea071c71d127e23a4388867705ae0d3c071891a869f16d4648434987ee1132193c3e50b9d094e1a8834b064107fe098812d0051047e2cf871d0e2624fc489811f069106060c082d483e7070415941e5872e00a2080c5e30bce01d402e81f30201060610281f9095105fe1ea8121872a116201ec3950ad500ce4c3878704e61df200ec78113361e82000c58b1e2607fc21c858b120a1afc4ab801d107222e451685dd147e02f405d857d0b6616c428f82530b3e0f340b781e50e360c34249869f0dba08d41b584a308aa048425d805102fe13643068649069e0c9c019803d00020602090c4390b16255c516859f0e361b742d98905003a1afc41c85dd0b6222e405e8a3f04a607942be83cd09260dac090845a887f1c444ab8905000616a421f8e8f0bb2075424780628a830eec56a453d87ae064229dc0970776107455b44df89be0bf229bc395146d14d626a8395066d047e2fb811e82bb0574082453387ca171a298cc6d09510bf625582fc8a57254c35145158a2a0cd2294c8fb05390836215820c8a4f108c214885e89c7079c2a143358852171a0a5c14b03150cae4c980d285c3086c544423981ca287a10ec2371a35060e11c85e2826b131c4a0412f825e04d4014411589ae3dfa07dc395066901ae08a826b050220143d88c3f09c60a043d8826b100a30fc08a822f00d6060c2d280fb0482053c0ab87cd10ee11e45c0850d065607a207dc1830b4a087461f82810f62045403582e1029e055c3e68877043e11e45c0850d1a9e)) (q (ReplayFast.packedGroup 6 0xc34372849c863b0a043da821d170e0a0c3c9812505be01ac17b83431c5e0c2a16fc7931b1209ac5778316824b0a043da82830f260b440928d89074221447108182824b08745c382830f2601ac0a682f706860c2c141806b05021e4c16f85a505b215d409283908617078404e8e4885ef179c1e6842a85bf1ed40bc8b2f049f02e4122421d843a092e14087b4843b016c141818d043a0aec40482b9198e08dc53c866d118e09dc4e7891b026b06347418793074238846c4885081370b440c1824f0572016c10e809b16c205e433688c7165623ac18e814f049604d41b98850826b016c16f81348497016c6c4828309a20e640b68e8281370b440c18283013508760c483b30625049614181250f25026e04d877c842f2a6c3c941d986820cea0dfc1bf03b1060e4ef814d84d61bda083c26b1b121ffc18782810f4612bc14187830776113428f84950dda182454b40fd884620a202fc05f0f25004e3fd8805002e1e0a002c27704fa004c00280ef863e21da002c4b504ca03bc4ef8013000a017c00b880501fa21fa077c9df020e005c077405f80be1e6a083c01304f61ec2077c27b04fa1df2009c4f900260c2a070c3c9000d01961bf83428027034c0098065099612d41e4843a80cb0994069800500ca0a942cc8cc704fa09ec1028c8f0d021a0c482891309fa20446848ae480cb004c244800680271664003824b002609f413d820504ca0534240847b01a6001440480651b1203bc070406580ca041c14d82c5070e060a009c4cb0026172a0edc81101c303843cd4065998e2024032821d0f2d019635b880880270dfc1b34005800a01941eb824b00260e2417b89788027140c032827b04fa09dc00282a5198e277c1eb82650026076c40440138b3208141eb896f152610dc105821d0f061d2c3fe87ff0236004a032c27713be140c13e8005054a331c13b8211002e1664132827b0f06081411b8065079e14143c580d919ae0cfc1c2837a81b312bc10b40658422005c1328783046e166413d82050b4e019468d837b098e0c7a032c0650421001613b827d000a11bc4d1820f01b103867108858800b140c002821107ae037c1b08cc701c2001a06fc42b01bd0d862cc850304f609f427c8205000a08441eb826506c20e2418b82f7101208dc1c288550f2e00ec05c8ab502362bc21c2cc1d0d02241455a879286c313e42cc850304f609f4102800504220f5c2d384a304ca076c3c187fd02360d84105894d0d0a18bc328869b10122a4c3ff80cb007e35c456c8ca719ee0e14266436189f209f4132850304f6001410883d703b6169c721880c83b7166410285a7043a2a940ed896f152610da0edce2f14522242002c277000a005c4ef406599ae0c7a002c3ad04fa09dc2868513079e169418f827d0f1609943c1827b0efa09dc3c3850319ae11e418784af0a2e0dec0a1806508f604d420d8361000a076a28bc17906d61a0460e451384fa09943c1879b04f61df413b87870f2625bc17b837b183a10741b2450d84fa2c3a0edc1bf03b50c7e18f882e8a0f02e45dc45038b32099413d827d04ee13e40c883d70a06141c17b83828a0f1664001879d0f7e216c71088128a07166427c827d03220f5c13b8a93070513e613b89de89cb277c185c599061507064da89d081b303644e840618382018210fc21f13a1063e0e0818e8997354c4e844c59a7e274225ac95513a10b8617089d0809f013c4e844a99b3e274209ac13513a1038607089d0839b07344e8440188022742160c2c113a1106e20d89d082d707040b544a18eba2742244ca0b13a10db61b689d088d726fc4e8437983820de222eca3513a108ae0e0822a88af33b44e84455838230ca03ec07d13a111462e889d0880b2d644e8405980b227421facb5113a10f2650689d0874b27fc4e84215842a27421bfc50713a10dc60e0851c869b070428d41b7836e2742114c1c10451076e0ed89d083b307644e843258a32274216dc50313a10b6628989d0856b145c4e842a985522742152c2a513a107460e889d08437086c4e842ab85562742159c1c105690ac62c584ad0b36308c388406d80da274214cc61b0b910a3e58b8a44836b06d44e841c5895a162c2ce823717821c420e1c5af046e05e453c866d0ce219e44898605051e170c0e281c3033903661588d530b96108c06c4297872a13242ba4293872a0f8c1f280a902fe117c5e2812d06e1095612a87dc834f069c4fa41ed92261152083c299052e07b452381070bd509262198ec2848335544e8422188c212240804217861e33bc64a89dc836704ec32788c7165506ae1ca823b08d505a624185c680d308dc51182d705aa01a40b48a1e834f108c2148f3a827b19a454640cd96be2742033c00301c6297202fc787082e048c03380cd0f2e3624263878b19ae0f24187805f0efa12bc09e845d06ea064c16e86830d0a244c2e284f10ad6147c0d3419383ee08040b6c575028714344e8413d895e0c3c36a86e10dae1b6448588e912261a6c16e85c503ee13c42b68ce90a3e064c24d405f8b32000c3ce8d8912de335c3c58417024609bc68a878300be179c2198de508ae15f436a86bf08a1019e3c7878700ce1df456489cf04ca1e0c07ec0ef19ad019e3c784170746019a066c0cd0efa1e1c07e820713a2105c2cc80030f3a04f43c583db060609bc1108ceb0356) (ReplayFast.packedGroup 6 0x15d2051c04100ba0dbc01885e702ea02440068b8708960d0c6c484d102fa01dc11480a303520cc2051c30101dd0246020805d06de05d4268817d00ee3624006828507ce08a44b78dff065901de1d4800d00ee050c6c480ee80ef13442ba805905c2362402a8041007200341d480f103ee00144e789df0b32010c143820500ea01dc39d87890f1e024466383b70399024620783f300f61cb404988e9127e0eac4774077994a1a0c02dc0971e5d015602084d11b12003453085a707ce01540028f4908d60e942ba85c703a20a1c03a86b506860d740774055808213440be85a707ce00344ef8d890072166402a8575045209ec1378213139e004c3c78057845e2c8202ac00d0a1203ba020cd89001a28a41f3804101dd010e3cd801710fd01060208039145207641f3805509a2362400689df0b32010c1d780eb0aea05d410281f700b20cc4180834300ae084413280170026016c3cd840f06ca2a9a02dc5c70726035202bc00d13be16641028039139e0a1c02b85c9093e07ca02bc057198e29ec46b86850e5232943cd83f30f1d010e28484f1008228a400689df07ce13446c480390422335c00b83a302ea1e6c198840f19b10106514800d13be00e41f384d11b12166403982ff0aea010c0a185090082064c02d80130422005c3cd840f06ca0b5202dc265139e3ca402bc2c305660de2021c3e71b120034077404180aa015c0208043040900e601b800d13be00e44e78077031a016c14380bd01220b0c6638231014625bc3c9885100763ae2060c15704022fcc0d140a38072003403b818d00b60a1c05e809100ea0e6c1618cc70596273c4ef85a507ae036c05186ed1d5a01640b680ee814703bc04d83bb0146147c06040a38bc6067c21580a281b701dc05e800d13be016c1eb809b0b4a00e44e7818d050e02441618cc700ea0eec0f38ead0dda030428f819f01b3142c07740c1895e2ac205ec077031a027418b850504b5026e3c5801710990246006805b007201dc2f385e50a7e11140c682870182052c12e407f82c2074a02dc07707c20c5c02d896f04e200e44e784af07762024187817919f62d8202dc3e100b501de00689df0b3200ac03f8091050a0f843d885a700ee2e1c2f285e7017a14fc21581ff01fe1eba03bc09b017a01dc2f184670a7e07fa03bc42b0bc21ebc21381a508b201dc2b840bd8aca0e442f1842b0f5d026e24086de81231e3c3be83d709e501fe1d6800d13be16640158039139e01fc077877d04de036c009407f850a0f8462c406f8b4e0f844d1406b898e134c3da403980d601bc13e800504f600344ef859904ca081410080910422004c04d85a50a0a07bc2c984af02f20c3c03c8039033a0dac326403987460c3c0bc84af002e1cec3c48201029e056423c836b01b21934359834303420d141c8850b007215ac24580bd0a3e0bcc27a86ff05f60ed403f839e817b053c23c815902a20e8c1878179095e005c39d8789040215341b586990d6603641a183450722142c2b5848b0a3e0bcc45f86ff05f60ed419086e700fe02f426d83390b5606ba06cc4af061e05e41b586810ba60fc467780d905a603dc67886ca8137003413e896f01dd024600689df0b3208141d083d712de01e2037c06f04fa09ec00689df0f7a1e6c00b8211074209940ed406f84fa00344ef89a3002e08441eb853301be0242035c27d001a277c3c5801704220f5c02dc96f10a100de1e78a28801b003413b89cf1b1201ac141806f006e159c113805b00a6179c2228df503fa15a4111856f03ee078429c82e5079605340928cc702ea055c53d8179042e1994302834303360c04702400d80de00dc13582230ade078400687ab0ffe05e413b82e50136273c1e5866d02ae0fec6634037801a00dc4928d8900d609dc4e78df5020e0a0c01b826b05021e8c092ca9b0ef900de01b814c820f13441e781e5026e14da01bc0371b1201ac13b89cf045e04944b78b21079d00de03781e1001a09ac3ff817904ee273c141878b006e026c3398a83027100de006806f03c2147c13587ff1d9e05e4092896f04ee0a0c01b83d70f1608bc035809b0172027c33882451a5a19040cc88be81370a0c13b878b0976273a037c5e500b60afc029809b001a24942f2805b057e014c04d806f19ae049204dc4d103bd01be0c389d904ee273c2f282bf00a6331c00687ff16c219b4463806f098e15b453d814280f30df43c9406f8bca0afc0298124801b04d418c83bb05060034092896f098e062466b84af00de0cf42858e490aea147c1ab83910916053c1f58107045e0c5445f406f813614e41a1853f0a7200340928cd70312131c16881fd049e15d403c806f049a060c2028179198e05c4477814f08f606fa127c189001a049466b82d1028609360ab824d030505c632f890b02e1026e140800d013617920c4c28106320624140800d0136179c219828105061df413587a307760c3c05c83d30d92087633a8e6c801b0a04141826b063215bc0c4804b0f6a2cbc006418986260622092c125026b09dc4e7412585021ed410e82830f26049444a836f06da2cbc135880902f200344288d89049e01aa006c809026a08bc3c98b4d0019049661c828305021ed409282df00d61e4c1dd821d170e0bdc1a1830b02f20c74268838f146e39242ba851f0a7e13c416c835f03ca2cbc196840f1ade)))) (q (q (q (ReplayFast.packedGroup 6 0x6c6c4802e808f02e409c866b076100be00d803904d6010413b89cf006e0034017878310261ffc07a8055102211442008e50805f00e40208277139e00dc0068793112e214404b80f50076015428380471129006e006803704d609dc4e7854d072e006c01c802f00ae360c40840578a9a0e5c01b800d007209ac13b89cf00362a6c017c6170f39006e13b89cf007215341cb803704d6006c02b8782803709dc4e780391bce15341cb806b00c200dc08e854d072e00e413b89cf1bce10440208281051a12a415185cb1d2a2cbc74d836313d60e9c0b18667085e189c00d802f0c0e24741f880c701d20bc400380f901ba04fc2f9406b806e104413b8071139d018601b854d072e09dc4e785091d2a2c9a020c281006e0034020824b098e01843de850912da171c17285750ada0d640e4839c80c30a0401c877d001a1efc07a8036808f12a466340419b120a0413b89cf04d61e8c01c80370a9a04941cb4037806e01d426384eb008200144e7803900d609ac0238075098e335c03f807b0ade050c2b6857500c200342a68397013e11e44b7840d0892087c66383a3068d01d602387b5001a01840208005139e01ac135854d00ea0e5c1dd809f112e0e8c4048851045e02e40eb803b163e03241ff860908a222542d4858280eb011c03a87b480bf017c1de407590a200e4035826b00f20222035c00d0b32277c001806b112d01060208077139e018402380750a9a022400680390b3206444ef839704d60d3c42887b5101200ec49e408987ae0c5a03bc039001a166413b83170a7a277a020c075008e00342cc8041139e09dc1c14047807200342cc84d30502277c2758190808301d40068599008209ac1c1404180ea2cbc0308039008e134402087ab0f460c3c03b88ec808f00e403a8175008e01043da40758072131c03589df04d60a0466b8175008e01fc13b807b00ea273a03fc4c700d6277c4b6850913ea0b942ba844f12dd01ee0ed87bc80eb01ac4ef828104d6131c030817500ea1e8c02387ab061e025403bc5df0cbd01ae01c800d0b3201ac0c8404780720034023407582ae01842a6806b072e29ac333891d016101ae26384ea80c300e44d14047879e011a02fc309067a0e4424b8d1d08b101560ab893a807f116c2334039801a0a0c27240318b320034199400f84d22022006c00f001a09f44e7400d8096003401f87b4801b003c006822f04e22022006c00d13be00e4018805500be2c2c44a84a9040224ac46b868512b1017e2bf857d00be00c401c841115d9017e052803080ab00c45938038807f0a1400740318422003c1ef83170b4e01ac4b78271101205e413e89cf045e00c4428837314f1003e007805480270b6c1a1400f80be331c01f800d001e277c009803900c202243cd403f801e166402f8cc7006200e400689df04f600141d08205040203b43ff87830ffa032c2578129199200fc1878ad915461a140a881590d363964266400f84ca268c137800d13be16644e7820500be331c1188039001e055c6208cc8801f09bc00689df0b32273c10283a100be331c0098031007201dc2638143001e216401d80971bda1894315890b0c3e33a2007c23107760eb42a685af001e19dc63089210d06244c4f388d5082601d2007c1290c4a197c34086990e463204477808b1a0e31ac6528c6d13ce12f41d58193032e104c34682ef10760dd40074077807200344ef826f0b32273c102805f198e00c4094885104622b4a03ac40304621a0c46383e911dd017e02f82c305f22e1c2f3807f00be09bc16182f90bce383c29f847b031634047794061801a277c2cc806080bf004c0188039001a277c2cc805f0252084c1d0820503b601d400289cf012e016c3138a97018e02e43ff4075882e164c66486810d06241448989ed00ea2e743ff4075882e332434189130b8a13ec27a85930d0224144f68cb30d121b743428651040204a414e8e17125a05e40bb87fd0869017e01c800d00be004e02a81090f2600344ef8013198e0154084803100ea0a9c4e784a9007216640948213165e00ac1e2885080eb11fc02ac00d01de00c401c83eb12dd004e00689df1346083c0098265002609bc00689df0b32268c10289cf0072076402e800d13be0e84084803100a90176709843d068501567a48851095e00ec0604013851a00c400689df0b32004c084831300aa078404e836f06d20e8411a818505990156020802b0f25010603c8850802700e400689df0b32004c11b8055008209ec002805d0409010600689df051a1664020878f00c3084c1434055806200e41f5831680830034143800d13be00c404d803909a601047a483a50b8e0d6421780d50739010600b806101dd00c601c800d13be16646c4803107320e3c1d48055008201d403b89cf050e084c4ea878e80ef01546c483a9001a00c41cc89df071e010403a8013046e00e426885a70652166413d8005040a0cfc02ec12312110156018838f0732331c02e8041970e17942f383430a7e112c0144031875201dc00689df00aa00c42cc8cc7008213446c48039008616bc048827b042628ec4e7873b0f121e3c014840f174603c403d872d014e024c474893f020a0602048c00d13be00e46c48055008601dc0188599198e0814553868312260fcc1084031808213446c4800d00ba00c45c385e7089602441a180a301b2) (ReplayFast.packedGroup 6 0xc568802b0092031c004405b8092011c168803f1121011e50e800315a200ac0248009012e011a024c04b0092016c50e800315a200ac449876710820034030889080b7012402d80f711221d9c42080da80b70b44061823f143a000c568802b031a012407c8017042203d4182805a81ef28740018ad100560634061823f05a20034145405b943a056c0018ad10056005c10882d100b603dc0c680c3047e0a2a02dc05b18a903e650e8c4481b728740018ad10056036c4a64049912a2874453800d1146000c00b821115a200ac02482f30606216455083d7090e169a07bc3d7078501260248a1d114e005c10880f70baa216207bc01704220ffc50e88a7001a228c0018ad10056059c21384210a9d012650e88a7001a228c00b821100062b440158049010e0ef472683d717622162024c017042200344518a27077e216402483d6817f10ac5684009802e084406180f70012384c15a89a300062b44015818d001208fc1688c1711262534342862f01ea2a5c42883db017d03d61eb855d050d00260048343064a10f2004c0f501ee002466340518f3200343cb400993460dfc299800315a200ac04b812309ba30bc48d820b041207ec33388d70d0a07740048847001a2112004ca831902025c004841500a103de50e89a281eb0aa4078834306fe151a078c42d098903b6050808f09b503ae4e789810421036606c8ad081d3161c256814881bf08040d840dd87da036e02b868281b306d451540d58006161421f859e813713641ea847901360d0a065c6ef019322bc7c040c7812e3a6a062c87700322e5c5a587ec818308043018da4817b09fc3c9401d87b2007205bc5a902ae0c8a05ace63001a224a055c61b118a228a053c0a50811027e25983ff1246027c0528b1f0d7a24fc74d856f1d660a5a051c18d165e16a4001858509ae1cb439c8ea302d616fc5b38d9d06a612e42ed8e4f0866235c2328685021a354204fc4b71db6006442c409d812e101c351409b884e298a02fc043106d007621083c080330074211803f131227d43f6801d084600fc00c805f13ea2b4443b809b078e207204dc3a3014a08c4121838b0cbd017e01f801d084627d402f835107b23b3202fc01d084600344fa8893003a108c4fa803f131200645688585134611bc151809d0b3d00fe00e842313ea00645688035003a108c4fa882f00322b4401f83d913460074006842313ea022402f8a1d0fd900fe00e842300be00fc061809b01560f0202ec4230b8d00fe00e80a30882268c00c842313ea027c1ca803f00ba033c1e0409f95a227d404f40a380322b4400e842313ea117c1ca809f9d9a00d202fc05f003a108c00c89f515a200340448585133a20ba02fc01d084627d400c89a301360f64149805e81370064568801d084627d401a409389ae1c746e2401d834e007202ec03515a1007600e805d0686143c0b4405d80322b442808533006b20bc008c01110ed0076006801d094601745278093044615d41c880348127003402e8a4f003a1eec5f884a3003200341f78893072a353a02ec01d094600642a6805d01260c44039861b072a11e40f4409399ae017400e809309460a843da83951dd5024e02e801d0946153430d87b50b9a3bac1ca82e50ae901ce25687b480bb034c111801d09461534255861b013615d442883911e75007600c8ad100e6140404985851b920a8c00e89a308f2017446d87ec813b1c7449f85450fd9007603981cf00e6024c13480c300322b44280853311b6372415182af013a1614168809f003a029436688f2813f1404299847910ed027604e809f0fd220645958afd197d027e12a80a502ae276a04ec18d0fb61b346ef8dd88137088c23b409380e600342974073801a01cc4378429189102461fe834280e701cc32b801915a216141a1842908fa27d415182ad0122268c02e89f51775024621489f508a209a43f684550d9a3762039c65711b60d0c21489f50fda0d0c21489f50cae11f4151845100e61e9459788c880e727d400c8ad104fe16144d1805d9252151200cc0730122143c276809300ba006424685e681270244287807308e10246039816880bb024419a805c8123143c02ec05d00e60d0c215842304410176039805d0856195c02e84190b8d017602e844f0bc615842e3405d8bce0174048882e80bb024c039805d002e268c098848308c50176049807300ba0f64098852708c50176039809b00ba084204dc0730a12143c7a48343013603bc2378295159d026e108846f07aa03140f9409380e6120c0808462812301cc4fa851501f901ce29c85e30a0214cc29c800d088a0244530857109c603440148073012610640e7817508f20944507832e812714042e340918a02111c2e3408b8fbe39f441b4089800620d203fc71d0e2623a4489814705ae044405b407b841a2b4201cc2af080200e423885ca80f305e40d94077899e0b7203ac6850e5201c675581c680d708c42d7832280c3082c6528683118e244c3198d7f1b36055202bc8c703d9011e0918c2480830f540d58120807310a426240378b0e1294018c207190d00be10d84768037054c1198dd8801b00c400d802f007217540208277139e09ac01b800d008e1e0c40987ff01ea01540e08810808f00bc0208277139e00dc02b804719ae00ba02bc01b007217540208277139e335c05a878a805f)) (q (ReplayFast.packedGroup 6 0x34f40324017991e0b5400c820706f5000644a8001037a000c00c80cb00320dec00b82a7063620741038c0701a5005e00f80110152268c08d8016803f02040034001912a00044d1803f0e3a23a4490803f0e321a743da801f0022000c00c8327172e2244278820b0aae1494069403f8006168c019c07301a5007e00089a3054e0c6c4d5811b1aa21a044ab881d0b6a304400c889117f2034a000c00104c62022000c01107ba02a423a80010005005e00185851201004e2b6800b8226002c04d84f107fe190c009800b0842007c1fb801910fe20dc00b8133091d005e005809b09e20ffc32180130842002c00c801f106e026c00c8859001616141ff80470fea02943348b9504fe1ef2009c4210136002c27883ff003215340098033002e190c02388950112335a009c4210016026c27883ff0032004c019c64310fd004e005809b09e20ffc00c8017007e1e6c49187810066014402f8157002601cc5be403f872a0d04005809b06c613c41ff80190132190c01f81570f7a010c2b9856f06e22aa4256809f00a21fd2021c6430032132444a403f8136002c27883ff0c86006401987f501322c7c55481d71022099c0a5809f0f79002e04d8019007e02bc07b80bb07ee108402d800b021e010a005c0af01ee00fc05d83f700b6108404d80190066036c045815104220ffc00588110fea1e6c1d181d71c95002e2c384f107fe248c3ed8781017202646e080b10d66241435f8b190922002a05dc0af0ac6157c29b803e815f041c08940538242047402940ad9012030441740ab8202049201fc363007e13fc1a18107007e026c00c854d0066036c04480ad09fe0d8c1a184210421022642c80ab01121fd2056c09b01b6161c019803f028602bc41d8757015902be04d84f10956161c50c403f8136006401f889510a221dc057803301b61fb454680a70e2502be01f887710a2006444a80af013616242d087110e3a1afc47480bb133e10cc09840bb81360d8c085807b0f6a0d0c16d8aa7105e248c02887ec815f026c0f18eeb02161ed2056c11f0fc5026e0068c4481130ffc210887f014a04f2009c4ff06c600cc009804703d60482009c05100660d8c27883ff00320e540ab8013099208442b9821908620fdc02d8121029e2d044d5879b095a370202fc3950066017c26482e30ae5017e019815700a2003402f80731125017e019815700be03f43da8019112a017c019827504be055c02883630032022416d81070685022600683ff01121bdc0e182b10f09017e00684f107fe006405688948027026c210836300be004a044c14d101d011e13a84f107fe00340448211084202bc3218047112502be00c8089042210842a940ad96fa224a044c05109e20064006854d011205242c684f107fe05546e0879a8113014427883ff003200341f780890c8612ac42c4089801a09cc3dd4051811202bc00c80ad09e20ffc0068050815b0d8c0e7807b0685022666b803f006602242b98453073602ec15582eb015a041205dc36300bf006402f4089803215bc1b1805f89d20dc2028c8950c86224a01fc4e902c900ce1b184e709320844273836300320034019803f02a6050c449403f842200fc13a803304e600343dd825f101e017c27883ff02f216542a68051013202e405886b3120a002e00582568067017c01f827504e6097c168851f09e205642c38033013202243d184ad0b3608f43894089892626aa019c03309261e0a02fc03f04e6097c273851f06c6006400688a710e6056c21080ad01b500fe273851f06c60064006805f04c609e424c803f106e229c0ad801f01b500fe02f826309ce147c1b184f107fe00341088161108e1dcc4c2886f007e022441a880f04020fc41fb80f701b6165402d817910ae0fbc37f830f0176126c37686e50caa244c5a3819d0b860bd42d5839e82c3017c0ac858704f20d8c27883ff003210c41fb816101ee016c188871482c3233400f84ad130d056627883ff02c5017e273836309e20ffc00c8343084208440b0801700be043e06d858709e2043a00bc9a3002e05620b2c3630931058e32180da82c300342a68051002e20d20adc7bd092620420acc643106d041e1fb8130820b041c082802882af13541ca898282170a440988125088e042c28841558b522dfa0a9ccd706e1054607c812882270d8c2fc40ad842202b413a825f07fe0064278814f0c861e6c40888210132044c6928b1e829f00342a68148829b229c66381c30f7502b61b1801911b20d8c14f827500320d0c1fc8421015a0a6a0a5c643112902b600380ad036e05941b84149914e01442d48e0c828f27142cf413f8476077a01ec23b007904de10e872c8207030c09240d1872a05fc26a845f020602fc0688adf1de104d606d856a8263178c56841298bce2b42092c5e515a104862f48ad0823b11145684111858a2b42084c2c715a1041e15f8ad0820b0af4568410185922b4207fc2e715a103f615c8ad081f30aec56840f78a7e2b4207ac53915a1036e0f08ad081870b0c56840b5800a0a22049c093000502ce2c484de80c3164c17e405b87c602ca024c5a90bb1011e0068f16807f0014622402b9dd602d200fc01f042100562cc80148013012c50e889300b60b440248047007e28740018ad1002e08442998009031e00ac1f2815707ae018433286051a2206e44284061943a) (ReplayFast.packedGroup 6 0xeec06f401f800e20bc00e8019112200143f680090f26224c14282710f6a2cbc4048259003e073c0f98472803f00143f685bb000e20bc00080090f26224c1388809045e01bc251801d050a2cbc00c822b0f6a0f8444882071256096433286050cb604ec0b781cf0906171c278834d03960d6c0d6845903fe044407f81f4803b001c417801d1ee2007a00ec5bb000e20bc00080050fda00243c9804f10ee0f941ec801c809f013c3da8007105e00143f680090f26014400287ed014a180400f404f800a1fb405283ad003222442dd8007105e000400f83bb162a2e5c10580c50e32275c404869d103a030c08182a907ea147c2418a32803f16ec003882f000200143f680090f26224c0068891009e048c02e887704e20f7c14288090b4e1ed425183ed04161a043438689120a1a7436e801f103a13f409388510702198c6a184f10a3e171c1248130803f224c027805d003e21da02ec007105e00143f680090f26121420880050fda029400688910cf60fb2027c893001a22442dd8007105e000400287ed00121e4c142827107c21ed4404820b009e084469b865f11ae2414342805d103a13f4169810d039e120c2e38461064a017e05f834280bb0aa42a382c11a720dfc238404f800a1fb4003882f00121e4c44983e10b7600041f2801d8a660dfc1928343003a02fc0678460800f001c02782671011013e027805d0f2600145c987ec80bb09fc003405581fe04ba027c00700730a04449403381fa0492003c0050fda0eec3da800700721e4c027803300a7168438e893f018d013e4498c39009e001c449803900a600343da80050fda0e340158389042e21da029c7b50f26019443b800d112200143f680c700aa1994428860500a60e22027c89318721ed40038893001a224410180390f2600143f68b2f009e06ec02e404f800a1fb4117800d11221ed43c988771d06091c428834f071a2d3a01cc7b5007200cc003800f000a0f443f640398506224a003c05f055e001c1bf8325068634f443b85cb00720fe4032880914d2013c40e4065800a085c3f6405f800a1fb41348809045e0abc003837f064a0d0c69e8877164200e2029c1790275001e00287ed0776001c0298e950802207402f87b514f6231c38980330b39017e00287ed1d2a2074118805304fe035c3c9405391260a0c44985c707fe014c43b80050fda1e4c04b826b10121aec69b40538f26224c003840100a6017642883db04d620241c4800d112200143f685a7045a128c03c87b480a700143f6800d112210040dd824a800f001c1a18053087a21da029c00706863a5440e85c70852013e00289d50fd9001e2e4805d000a1fb4151881d0462171c2128f0c800b001441780d3000e224c02787b500a6202413a82b10f25014e002825f105d013e0028273105d01361958890808f147c24980da808312b40208eea80632e5c256806701b6014a00bce971125001e0028277105d00160038003000a224c0068891040e00c43c9801710122ef466382d101de011c153854311f2389469e81090692191409840478172046c0068895162e0132018c00704fa224a00bc00704ca224a003c00713fa1c7447480170009001e44a800510821d9c2c4807f0b3d001602780051126017c2dd8007103a011c1308030808f001c40e804f031a017c002889310821d9c13088090b5e01a45118071094a0654396400780be013c2de8047000a224c0698457000e161c3c9811b02e6240416b84a3115e078c474821b072a0f540a2806d001603441de404f808e0014449805f05a2019403d881d054a02d402786ee80f708e4404406584c61e4c00288930f6a25446e28f9e808f0b44077826305a203bc02382790f69011e00288931012162c2cf871d11d20b4401a80051126017c108804700ca207415280d91012224416a82d703ee048c0338a770e221c4c4828913005229e42bf89328053036c0e7807b024a0d0c084802880cf06342518eeb00e60e5406d857280cb20242c588910b761d9c034803114462e2c0e284a31dd60b541ca80db1055011e023881d04220014449805f083a2e0a023c2d1006a0a9403288090186011a032c2d101de0014449858b00be21043b3827902322c543da405f800a224c16888950482224402f80ef04c609e440487b50f92162c644405f80be22541208891000a224c054879300ca1ed4130867f101101963c9811b1376224a02fc0e11129011e22e86ee80872104023880903aa039440e81cf024a01ec08481110085011e42081d5039e04c403d80ab023a010e1a18029819a00a201fc729094614aa008c105002100c644a85231011004606d81248003225400080310fda06f4008401f8552007a008c01906f6000c2c280191dea167438e88e9002200244d183d907ca038c40e88ad008e001a018c00300021614008804307aa00641f2837b007e1fb400380470062000c00883d500320f940038047172e1ed4032808700bd019621c801080bf00244d18abb11d601461368808808f0aa42508bc5010e0324354857f17123e02021c0010fda000c47e8354807f1fb4033881c8003000444a8003007e005c3428953037a006477e403f8006161401f8f6d003100fe00185851dea243418d8011007e010c078834280870dfc193403f80220f940018ef5067a33e41ec85a312a2268a00fc0f10a8e))) (q (q (ReplayFast.packedGroup 6 0x143f680070012005400c4021800e00143f688410ece1ed40158013105e00840178793018e231c01887130d46224a010c767108200143f680070f6a00ac009882f001600bc3c980970062224c3548231103a0adc010403184d6002a017c767108200143f680070f6a00ac009882f004f09a4005401387760454001400b901200143f6800b112600bc404800700a209fc009400b8026002c0038809000a1fb4006828500ba04dc3c940138016013c003400b8016202400287ed0026009c017cb930f25009e4048007001609fc02840138026224a005c007101201440008895000a1fb442087670f6a002c013889316ba019443b88910ade0e54014804108d22d2404b879280530e541ff842116ce00fc51b4027800e014400088950b5200143f688410ece0034448883100ae0a0c43b866d009a1e4a005c0050f6a001c4048001112a16a43f683bb10821d9c015800b11260ee403286a30e221c4c4ab891316ce367400ec4f70091002e3da8851000a001c4048051000222543f688410ece003444880570506189c3c9809700762bd2003c00b000e0074011c267105d00760058007000a1fb4004826d0f2500664498005000222543f683bb0b3e1c4c489871d11d221043b380711121002e40480050fda0064449800b0c0220bc00380050fda025c05e400b800a1fb400487930032224c00388410ece007443b83d90016008c03184a3004e011407d853502ea0e5406d813502160342013c841000a1fb43b380191126018c0f18f9e804700dc448400b800a1fb40048793003a21dc1ec80070046009c01780450016034429a40278046214401380191126049428f806101b5009e00c889310821d9c0008895000e06342a68069103a00143f6811100c612ac0144023800a1fb40008895000e06344208767112201d446b866f11d623b404780a102be050438f401d800a1fb400c889300022d7444a4019800e004e0098281105d004e00287ed00123002003c0050fda0eec3da8019000e03e400988930062007413480530f25007642080050fda000444a87b50026224c3b380651122006400380f9006209a43c9853b10ee00841ea83950252007405f80f701ea04bc1a184270121008600287ed012e210400088950ece019444883bb10a22e5438e893f0c121514548810d043d004e003826b0031001e00c87b50002225400287ed10821d9c404800711262d7443b801307aa01944488047072a00740108395047600f4005846c803b15bc2b8800b05b60b6402f845e802720243da80050fda001c449822f10a200743c98023002500761dd8095118e1c4c5ca401390121ed40008895000a1fb4003889316ba21dc1ec801905a2262c420876700ca2244023856f003a10845c28013068609440e74007801a224400287ed101200643da8001112a21043b380570dfa001c5978b2b162e080c03588d7103a1ca401980270a3e21dc2ab84a309d5001e3da80050fda003444887671082000444a80570cda202400c82830f26001c0218877009b0e2405c83b0808700140464007800222540068891000a1fb4404801905061e4c04a88d70e5235fc6ce88411d56130c37a84c10f6a1d9c02b86fd0cda0eec428802b008621dc27582cf000e20745438ccf088607c404184be800f15440198055000d010e20e893480331ed400287ed000222544208767105e00243c98019009a224c032889100862cbc02d802b00e60f8c1ca80db007a002c22c80ab03fd016e10083bb0b3a249c38e8713127e244c74d80e71ba1010e3b38841000a1fb40008895009a224c032889100121e4c1dd806d00861674033821500b2047402d4043809a224c0368767108200143f68001112a019444880090f261c4438e8713008619dc474893f022e372c053887702ea01bc40e82310b5e03cc298406f872a0f8c0618103025203dc07a811d017e3bc4042406d8ece210400287ed00022254032889107762144775859d0e3a1c4c38d893f12261a7c6e584a71b3a010c059830f04a5010e000889501b6010a032c94b00ae1c4a00cc82f0f6a00143f68001112a21043b3880900ca22440068893015a006440e806300e6019c10a802880cb082c03a805711ae1a0c6e58ec100ed0176000828f1129014600287ed00022254420876701aa20ba027c0050fda20241178001112a1ed45978b2b016e231c4488713001a224c0568a4316ba1a8c1ff804110ed007622c846107fa0e6c05f801d068500de01b80d2803f00143f68b2b118e2e6a00ec0f5020a049200cc00100f62252003c0fd02520bac08e807c8003001c41780050032007c075801d0b7600043f680090f26013c448805d00a220240f981230206036c074822480bb34f414c4051803e0074003882f000a00643f688410ece01440fc83bb0b3e281438e88e9127e341c09588ec80a30064003882f000a007c09187ed0776272a027c007105e0074103801f190a27f200fc01f1012224c003882f009b00143f6800904e21e4a00fc007105e224c00e80050fda00243c9822f17ae121200cc007105e00143f680090f26013c3da8051009e1ed4003882f000a007c00e801911221fb4004879310821d9c03184a3096212941f18045039e013443b8533031e0d34778835b066d013600287ed1a6e231c389804c809f001c4178005003e007400c88910fda) (ReplayFast.packedGroup 4 0x42006c007108200143f68001112a1ed400588930ece01944488003082e0eec428802b0b42148433084ef160e2c0400d871b103a15bc2d580ed0dba03f42a882eb021a0c1a005c00704d6003444880070f6a000444a8003000a1fb442087671012015c313828302721e4a003c841000a1fb41dd8001112a000c3da882f0ece0374448800d1126001c18c8123082e00947be84ef160e051c2d5834b09c1001e3b38841000a1fb4000889500060374448800d1126048c20b83bb10a200ac0bd84ef00362c040a385ab06ee03b2001c00b002a001c0008895000a1fb442087670f6a000c009889300ca224400e8793171a21dc00c80c711ae231c394871316ce1a8c1ff80408033006400287ed0002225400387b50026224c00e8793171a21dc1ea88410ece01944488395000616a41dd856f0052117c02084330d46233404e8711081613dc6ba401d8f6a009c00140138062000e00c8001112a001c2d480050fda0eec4208767105e00d400480030126135c00983d50f260194396873909462e5c5228b671d4636741ca84f1014613dc2eb843308ca04b40ff805905d100660058021002b008c0038001112a00143f683bb10821d9c00182ed16122814388871d0e26107c2058957127e244c522801500322b1425c815d1c9d00662a6801c802b)) (q (ReplayFast.packedGroup 2 0x2400380390012001400088950fda001c0018dd3017900260008895000620bc00481731125002600287ed105e00243c98285000f000444a8003000e002c00b4007800e000444a8003000a1fb400588931ba61e4c007800d000e210400287ed000222543da800b11261d9c0328891008e007c2b7802d027e) (ReplayFast.packedGroup 0 0x96))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h14 h28 h30 h31 h43 h44 h50 h58 h64 h66 h73 h92 h113 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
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
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4039,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1193,Z2330,Z3331⟩,⟨⟨(R u1 Z395 1),Z4139,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u92 Z1438 92),(R u121 (R u113 Z2532 113) 121),Z3614⟩,⟨(R u71 Z739 71),Z1750,Z2781,Z3829⟩,⟨Z940,Z2028,(R u57 Z2928 57),Z3942⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4063,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1224,Z2356,Z3425⟩,⟨⟨(R u14 Z457 14),Z4162,(R u14 Z457 14),(R u14 Z457 14)⟩,Z1528,(R Z2645 u123 123),Z3660⟩,⟨(R u14 Z773 14),(R Z1839 u44 44),Z2808,Z3868⟩,⟨(R Z995 u28 28),Z2061,(R (R (R Z3076 u28 28) u44 44) u58 58),Z3981⟩⟩,⟨⟨⟨Z185,(R Z4091 u50 50),Z185,Z185⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u43 Z2401 43),Z3465⟩,⟨(R (R Z541 u73 73) u107 107),Z1591,Z2680,Z3718⟩,⟨(R u1 Z814 1),(R u101 Z1901 101),Z2843,Z3900⟩,⟨Z1076,(R (R Z2166 u105 105) u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3999⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4118,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u92 Z1422 92),Z2463,Z3564⟩,⟨(R (R (R Z647 u69 69) u73 73) u78 78),Z1634,(R u37 Z2710 37),Z3764⟩,⟨Z892,(R u101 Z1938 101),Z2888,Z3922⟩,⟨(R u7 Z1135 7),Z2266,Z3257,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4044 u50 50),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1199,(R u14 Z2336 14),Z3339⟩,⟨⟨(R u14 Z441 14),Z4150,(R u14 Z441 14),(R u14 Z441 14)⟩,(R u92 Z1445 92),Z2579,Z3618⟩,⟨(R u71 Z749 71),(R (R Z1761 u66 66) u97 97),Z2790,Z3833⟩,⟨Z964,Z2034,(R u57 (R u43 Z3002 43) 57),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4069,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1229,Z2367,Z3434⟩,⟨⟨Z482,Z4166,Z482,Z482⟩,Z1535,Z2654,Z3666⟩,⟨Z777,Z1849,Z2815,Z3876⟩,⟨(R u92 Z1013 92),(R u57 (R u43 Z2076 43) 57),(R u57 Z3106 57),Z3985⟩⟩,⟨⟨⟨Z247,Z4099,Z247,Z247⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2418,Z3505⟩,⟨(R (R Z570 u28 28) u44 44),Z1597,Z2685,Z3724⟩,⟨(R u65 Z849 65),(R u37 Z1907 37),Z2856,Z3904⟩,⟨Z1092,(R u43 Z2183 43),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4006⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4124,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u92 Z1426 92),Z2479,Z3570⟩,⟨(R (R u14 Z675 14) u30 30),(R u92 Z1649 92),(R u113 (R u101 Z2732 101) 113),Z3789⟩,⟨Z903,(R u37 (R u7 Z1973 7) 37),Z2895,(R Z3928 u50 50)⟩,⟨(R u71 Z1165 71),(R Z2270 u107 107),(R (R Z3262 u123 123) u128 128),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4048,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1205,(R u14 Z2342 14),Z3380⟩,⟨⟨(R u14 Z447 14),(R Z4154 u50 50),(R u14 Z447 14),(R u14 Z447 14)⟩,(R (R Z1470 u30 30) u31 31),Z2604,Z3635⟩,⟨(R u14 Z761 14),Z1788,Z2794,Z3858⟩,⟨Z974,Z2051,(R u57 Z3012 57),Z3953⟩⟩,⟨⟨⟨Z156,Z4074,Z156,Z156⟩,(R u57 Z1242 57),(R Z2380 u78 78),Z3445⟩,⟨Z496,Z1544,Z2664,Z3690⟩,⟨Z802,Z1867,Z2824,Z3881⟩,⟨(R Z1044 u5 5),(R (R Z2138 u44 44) u58 58),(R u57 Z3116 57),Z3990⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4108 u50 50),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1362 u28 28) u31 31),Z2435,Z3510⟩,⟨(R u92 Z589 92),Z1606,Z2690,Z3756⟩,⟨Z865,(R u37 Z1911 37),Z2863,Z3909⟩,⟨Z1113,(R (R u43 Z2194 43) u44 44),(R (R Z3210 u122 122) u128 128),(R Z4011 u50 50)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4128,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u92 Z1430 92),(R Z2485 u128 128),Z3577⟩,⟨Z705,(R u37 (R u1 Z1677 1) 37),Z2753,Z3805⟩,⟨Z919,(R u101 (R u71 Z1999 71) 101),(R Z2909 u128 128),Z3932⟩,⟨(R u71 Z1174 71),Z2276,Z3319,Z4030⟩⟩⟩,⟨⟨⟨⟨Z88,Z4056,Z88,Z88⟩,Z1217,Z2346,Z3386⟩,⟨⟨(R u14 Z453 14),Z4158,(R u14 Z453 14),(R u14 Z453 14)⟩,(R (R Z1496 u89 89) u125 125),(R Z2618 u49 49),Z3652⟩,⟨(R u14 Z769 14),Z1818,Z2799,Z3862⟩,⟨Z986,Z2056,Z3052,Z3957⟩⟩,⟨⟨⟨Z160,Z4078,Z160,Z160⟩,(R u57 Z1250 57),(R u43 Z2388 43),Z3452⟩,⟨(R u43 Z503 43),Z1583,Z2674,Z3712⟩,⟨(R Z807 u78 78),(R u37 Z1885 37),Z2834,Z3886⟩,⟨Z1058,(R (R Z2143 u44 44) u58 58),(R u57 Z3124 57),Z3995⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4112,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1366 u28 28) u31 31),(R Z2459 u64 64),Z3524⟩,⟨(R u14 Z605 14),(R (R (R Z1630 u30 30) u31 31) u64 64),Z2696,Z3760⟩,⟨Z876,(R u101 Z1933 101),(R Z2883 u64 64),Z3916⟩,⟨Z1125,Z2262,(R (R Z3233 u31 31) u64 64),Z4015⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4135,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u92 Z1434 92),(R u121 (R u113 Z2519 113) 121),Z3591⟩,⟨(R u7 Z716 7),Z1727,Z2768,Z3824⟩,⟨Z926,Z2023,(R u57 Z2921 57),Z3936⟩,⟨Z1184,(R u101 Z2311 101),Z3324,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4040,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1195,Z2332,Z3333⟩,⟨⟨(R u1 Z396 1),(R Z4147 u50 50),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u92 Z1439 92),(R u113 (R Z2537 u97 97) 113),Z3615⟩,⟨(R u71 Z740 71),Z1752,Z2783,Z3830⟩,⟨Z945,Z2029,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4065,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1226,Z2358,Z3427⟩,⟨⟨(R u14 Z458 14),Z4163,(R u14 Z458 14),(R u14 Z458 14)⟩,Z1530,Z2647,Z3661⟩,⟨(R u14 Z774 14),(R Z1842 u44 44),Z2810,Z3873⟩,⟨(R Z996 u28 28),(R u57 (R u43 Z2067 43) 57),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3982⟩⟩,⟨⟨⟨Z186,Z4093,Z186,Z186⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2406,Z3488⟩,⟨Z546,Z1592,Z2681,Z3719⟩,⟨(R u1 Z817 1),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2847,Z3901⟩,⟨Z1080,(R (R Z2167 u105 105) u122 122),(R (R Z3183 u30 30) u58 58),Z4000⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4120 u50 50),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u92 Z1423 92),Z2472,Z3566⟩,⟨(R u14 Z653 14),(R u92 Z1637 92),(R u37 Z2716 37),Z3784⟩,⟨Z895,(R u101 Z1939 101),Z2889,Z3925⟩,⟨(R u7 Z1139 7),Z2267,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4045,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1200,(R u14 Z2339 14),Z3341⟩,⟨⟨Z443,Z4151,Z443,Z443⟩,(R u92 Z1446 92),(R Z2593 u122 122),Z3619⟩,⟨(R u71 Z751 71),(R (R Z1763 u66 66) u97 97),Z2791,Z3837⟩,⟨Z966,Z2035,(R u57 Z3003 57),Z3948⟩⟩,⟨⟨⟨Z141,Z4070,Z141,Z141⟩,Z1230,Z2369,Z3436⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u78 78),Z4167,(R (R (R Z487 u66 66) u73 73) u78 78),(R (R (R Z487 u66 66) u73 73) u78 78)⟩,Z1537,Z2655,Z3668⟩,⟨Z778,Z1855,Z2817,Z3878⟩,⟨Z1019,(R u57 (R u43 Z2080 43) 57),(R u57 Z3110 57),Z3987⟩⟩,⟨⟨⟨(R u14 Z258 14),Z4103,(R u14 Z258 14),(R u14 Z258 14)⟩,(R u92 Z1326 92),Z2424,Z3506⟩,⟨(R (R Z571 u28 28) u44 44),Z1598,Z2687,Z3752⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1908 37),Z2858,Z3905⟩,⟨(R Z1098 u30 30),(R u43 Z2188 43),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4007⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4125,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u92 Z1427 92),(R Z2482 u128 128),Z3572⟩,⟨(R (R u14 Z676 14) u30 30),(R Z1656 u128 128),(R u101 Z2736 101),Z3791⟩,⟨Z905,(R u37 (R u7 Z1974 7) 37),(R Z2906 u128 128),Z3929⟩,⟨(R u71 Z1167 71),(R Z2271 u107 107),(R (R Z3263 u123 123) u125 125),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4049,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1210,Z2343,Z3382⟩,⟨⟨Z450,(R Z4155 u50 50),Z450,Z450⟩,(R Z1472 u30 30),Z2613,Z3644⟩,⟨(R u14 Z762 14),(R (R Z1813 u97 97) u107 107),Z2795,Z3859⟩,⟨Z976,Z2053,(R u57 (R u43 Z3013 43) 57),(R Z3954 u50 50)⟩⟩,⟨⟨⟨Z157,Z4075,Z157,Z157⟩,(R u57 Z1244 57),Z2382,Z3446⟩,⟨(R u43 Z497 43),(R Z1547 u78 78),Z2665,Z3707⟩,⟨Z803,Z1868,Z2829,Z3882⟩,⟨(R Z1046 u5 5),(R (R Z2140 u44 44) u58 58),(R u57 Z3117 57),Z3992⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4109,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1363 u28 28) u31 31),Z2439,Z3512⟩,⟨Z594,(R (R (R Z1627 u28 28) u30 30) u31 31),Z2691,Z3757⟩,⟨Z866,(R u37 Z1913 37),Z2866,Z3910⟩,⟨Z1117,(R (R u43 Z2195 43) u44 44),Z3211,Z4012⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4129,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u92 Z1431 92),(R Z2486 u128 128),Z3578⟩,⟨(R u7 Z707 7),Z1712,Z2755,Z3816⟩,⟨Z921,(R u101 (R u71 Z2000 71) 101),(R Z2910 u128 128),Z3933⟩,⟨(R u71 Z1175 71),(R u37 Z2278 37),Z3321,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4058,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1221,(R u14 Z2347 14),Z3388⟩,⟨⟨Z454,Z4159,Z454,Z454⟩,(R (R Z1498 u89 89) u125 125),Z2619,Z3654⟩,⟨(R u14 Z770 14),Z1825,Z2802,Z3863⟩,⟨(R Z991 u28 28),Z2057,(R (R (R Z3073 u44 44) u58 58) u64 64),Z3958⟩⟩,⟨⟨⟨Z161,Z4079,Z161,Z161⟩,(R u57 Z1251 57),(R u43 Z2389 43),Z3454⟩,⟨(R u43 Z509 43),Z1586,Z2675,Z3713⟩,⟨(R Z808 u78 78),(R u37 (R Z1888 u5 5) 37),Z2837,Z3895⟩,⟨Z1060,Z2154,Z3158,Z3996⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4113,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u92 Z1372 92),(R (R Z2460 u44 44) u64 64),Z3531⟩,⟨(R u14 Z609 14),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2697,Z3761⟩,⟨Z878,(R u101 Z1934 101),(R Z2884 u64 64),Z3919⟩,⟨Z1127,Z2263,(R (R Z3234 u31 31) u64 64),Z4017⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4136,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u92 Z1435 92),(R u121 (R u113 Z2523 113) 121),Z3593⟩,⟨(R u7 Z723 7),Z1730,Z2773,Z3825⟩,⟨Z932,Z2024,(R u57 Z2922 57),Z3938⟩,⟨Z1187,(R u101 Z2317 101),Z3325,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4041,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1196,(R u14 Z2333 14),Z3335⟩,⟨⟨(R u1 Z398 1),Z4148,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 Z1440 92),(R u113 Z2568 113),Z3616⟩,⟨(R u71 Z745 71),Z1755,Z2784,Z3831⟩,⟨Z950,Z2030,(R u57 Z3000 57),Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4067,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1227,Z2361,Z3432⟩,⟨⟨(R u14 Z459 14),Z4164,(R u14 Z459 14),(R u14 Z459 14)⟩,Z1531,Z2652,Z3663⟩,⟨Z775,(R Z1843 u44 44),Z2811,Z3874⟩,⟨(R u92 Z1001 92),(R u57 Z2070 57),(R u92 Z3098 92),Z3983⟩⟩,⟨⟨⟨Z187,Z4095,Z187,Z187⟩,(R (R Z1312 u28 28) u58 58),Z2411,Z3500⟩,⟨Z547,Z1594,Z2682,Z3721⟩,⟨(R u1 Z823 1),Z1905,Z2850,Z3902⟩,⟨Z1083,(R (R Z2168 u105 105) u122 122),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4003⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4121 u50 50),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u92 Z1424 92),Z2474,Z3568⟩,⟨(R u14 Z656 14),(R u92 Z1643 92),(R Z2722 u49 49),Z3786⟩,⟨Z899,(R u37 (R u7 Z1962 7) 37),Z2891,Z3926⟩,⟨(R u7 Z1148 7),Z2268,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4046,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1201,Z2340,Z3351⟩,⟨⟨Z444,Z4152,Z444,Z444⟩,Z1447,Z2594,Z3620⟩,⟨Z758,Z1765,Z2792,Z3841⟩,⟨Z970,Z2048,(R u57 Z3010 57),Z3949⟩⟩,⟨⟨⟨Z153,Z4072,Z153,Z153⟩,Z1234,Z2372,Z3437⟩,⟨(R (R (R Z488 u66 66) u73 73) u78 78),Z1539,Z2656,Z3670⟩,⟨Z791,Z1865,Z2819,Z3879⟩,⟨Z1023,Z2117,(R u57 Z3111 57),Z3988⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4105,(R u14 Z264 14),(R u14 Z264 14)⟩,(R (R Z1339 u89 89) u122 122),(R Z2430 u107 107),Z3508⟩,⟨(R (R Z572 u28 28) u44 44),Z1600,Z2688,Z3753⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 Z1909 37),Z2859,Z3906⟩,⟨Z1104,(R (R u43 Z2191 43) u44 44),(R (R Z3208 u125 125) u128 128),Z4008⟩⟩,⟨⟨⟨Z360,Z4126,Z360,Z360⟩,(R u92 Z1428 92),Z2483,Z3574⟩,⟨(R (R u14 Z677 14) u30 30),(R u37 (R u1 Z1666 1) 37),(R u113 (R u101 Z2738 101) 113),Z3792⟩,⟨Z908,(R u101 (R u71 Z1988 71) 101),(R Z2907 u128 128),Z3930⟩,⟨(R u71 Z1171 71),(R Z2273 u107 107),Z3317,(R Z4028 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4053,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1212,(R u14 Z2344 14),Z3384⟩,⟨⟨(R u14 Z451 14),(R Z4156 u50 50),(R u14 Z451 14),(R u14 Z451 14)⟩,Z1476,(R Z2615 u49 49),Z3645⟩,⟨Z764,(R Z1814 u97 97),Z2796,Z3860⟩,⟨Z977,Z2054,(R u57 Z3014 57),Z3955⟩⟩,⟨⟨⟨Z158,Z4076,Z158,Z158⟩,(R u57 Z1245 57),(R u43 Z2383 43),Z3449⟩,⟨Z499,(R Z1552 u78 78),Z2666,Z3708⟩,⟨Z804,Z1869,Z2832,Z3883⟩,⟨Z1051,(R (R Z2141 u44 44) u58 58),(R u57 Z3118 57),(R Z3993 u50 50)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4110,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1364 u28 28) u31 31),(R (R Z2456 u44 44) u64 64),Z3515⟩,⟨Z599,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2692,Z3758⟩,⟨Z869,(R u37 Z1915 37),Z2872,Z3913⟩,⟨Z1120,Z2260,Z3225,Z4013⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4133,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u92 Z1432 92),(R Z2487 u128 128),Z3579⟩,⟨(R u7 Z710 7),Z1723,Z2762,Z3820⟩,⟨Z922,Z2011,(R Z2911 u128 128),Z3934⟩,⟨Z1177,(R u37 Z2291 37),Z3322,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4059 u50 50),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1222,(R u14 Z2348 14),Z3390⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,(R (R Z1499 u89 89) u125 125),(R Z2620 u49 49),Z3656⟩,⟨(R u14 Z771 14),Z1828,Z2804,Z3864⟩,⟨(R Z992 u28 28),Z2059,(R (R (R Z3074 u28 28) u58 58) u64 64),Z3959⟩⟩,⟨⟨⟨Z162,Z4085,Z162,Z162⟩,(R u57 Z1253 57),Z2392,Z3456⟩,⟨(R u43 Z512 43),Z1588,Z2678,Z3715⟩,⟨(R Z810 u78 78),(R u101 Z1891 101),Z2839,Z3896⟩,⟨(R Z1072 u69 69),(R (R Z2164 u105 105) u122 122),(R (R Z3179 u58 58) u64 64),Z3997⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4114,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2461 u44 44) u64 64),Z3545⟩,⟨(R Z625 u5 5),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2700,Z3762⟩,⟨Z881,(R u101 Z1936 101),(R Z2885 u64 64),Z3920⟩,⟨Z1128,Z2264,(R (R Z3235 u31 31) u64 64),Z4018⟩⟩,⟨⟨⟨Z386,Z4137,Z386,Z386⟩,(R u92 Z1436 92),(R u121 (R u113 Z2525 113) 121),Z3596⟩,⟨(R Z728 u31 31),(R Z1737 u50 50),(R Z2776 u50 50),Z3827⟩,⟨Z935,Z2025,(R u57 Z2924 57),Z3940⟩,⟨Z1189,(R (R Z2325 u105 105) u125 125),Z3327,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4043,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1197,Z2335,Z3337⟩,⟨⟨Z440,Z4149,Z440,Z440⟩,(R u92 Z1441 92),(R u113 Z2570 113),Z3617⟩,⟨(R u71 Z746 71),(R (R Z1760 u66 66) u97 97),Z2788,Z3832⟩,⟨Z952,Z2031,(R u57 Z3001 57),Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4068,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1228,Z2366,Z3433⟩,⟨⟨Z460,Z4165,Z460,Z460⟩,Z1533,Z2653,Z3665⟩,⟨Z776,(R Z1844 u44 44),Z2813,Z3875⟩,⟨(R u92 Z1005 92),(R u57 Z2074 57),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3984⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4097,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1313 u30 30) u58 58),Z2412,Z3501⟩,⟨(R (R Z569 u28 28) u44 44),Z1595,Z2684,Z3722⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1906 37),Z2855,Z3903⟩,⟨Z1089,(R Z2169 u122 122),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4005⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4122,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u92 Z1425 92),Z2476,Z3569⟩,⟨(R u14 Z665 14),(R u92 Z1644 92),(R u101 Z2729 101),Z3787⟩,⟨Z901,(R u37 (R u7 Z1971 7) 37),Z2892,(R Z3927 u50 50)⟩,⟨(R u71 Z1163 71),Z2269,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4047,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1202,Z2341,Z3375⟩,⟨⟨(R u14 Z446 14),(R Z4153 u50 50),(R u14 Z446 14),(R u14 Z446 14)⟩,(R (R Z1469 u30 30) u31 31),Z2601,Z3633⟩,⟨(R u14 Z759 14),(R u43 Z1773 43),Z2793,Z3854⟩,⟨Z971,Z2049,(R u57 (R u43 Z3011 43) 57),Z3951⟩⟩,⟨⟨⟨Z155,(R Z4073 u50 50),Z155,Z155⟩,(R u57 Z1239 57),(R Z2377 u78 78),Z3439⟩,⟨Z493,Z1541,Z2657,Z3689⟩,⟨Z794,Z1866,Z2821,Z3880⟩,⟨Z1027,Z2124,(R u57 Z3112 57),Z3989⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4107,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1341,(R Z2434 u107 107),Z3509⟩,⟨(R u92 Z584 92),Z1603,Z2689,Z3754⟩,⟨Z864,(R u37 Z1910 37),Z2860,Z3908⟩,⟨Z1109,(R (R u43 Z2193 43) u44 44),(R (R Z3209 u122 122) u125 125),Z4010⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4127,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u92 Z1429 92),(R Z2484 u128 128),Z3575⟩,⟨(R (R u14 Z678 14) u30 30),(R u37 (R u1 Z1672 1) 37),(R u101 Z2742 101),Z3801⟩,⟨Z917,(R u101 (R u71 Z1997 71) 101),Z2908,Z3931⟩,⟨(R u71 Z1172 71),(R Z2274 u107 107),Z3318,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4055,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1215,(R u14 Z2345 14),Z3385⟩,⟨⟨(R u14 Z452 14),(R Z4157 u50 50),(R u14 Z452 14),(R u14 Z452 14)⟩,(R (R Z1495 u89 89) u125 125),(R Z2616 u49 49),Z3649⟩,⟨Z768,(R (R Z1817 u97 97) u107 107),Z2797,Z3861⟩,⟨Z983,Z2055,(R u57 (R u43 Z3015 43) 57),Z3956⟩⟩,⟨⟨⟨Z159,Z4077,Z159,Z159⟩,(R u57 Z1248 57),Z2385,Z3451⟩,⟨(R u43 Z500 43),Z1580,Z2667,Z3710⟩,⟨(R Z805 u78 78),Z1870,Z2833,Z3885⟩,⟨Z1054,(R Z2142 u58 58),(R u57 Z3123 57),Z3994⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4111,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1365 u28 28),(R (R Z2458 u44 44) u64 64),Z3519⟩,⟨(R u14 Z602 14),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2693,Z3759⟩,⟨Z875,(R u101 Z1932 101),(R Z2881 u64 64),Z3915⟩,⟨Z1124,Z2261,(R Z3232 u64 64),Z4014⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z4134 u50 50),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u92 Z1433 92),(R u121 (R u113 Z2516 113) 121),Z3589⟩,⟨(R u7 Z714 7),Z1725,Z2767,Z3823⟩,⟨Z924,Z2022,(R u57 Z2919 57),Z3935⟩,⟨Z1182,(R u101 Z2304 101),Z3323,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4061,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1223,(R u14 Z2349 14),Z3395⟩,⟨⟨Z456,Z4161,Z456,Z456⟩,Z1527,(R u113 Z2633 113),Z3658⟩,⟨(R u14 Z772 14),Z1831,Z2806,Z3866⟩,⟨(R Z994 u28 28),Z2060,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3980⟩⟩,⟨⟨⟨Z164,Z4089,Z164,Z164⟩,Z1288,(R u43 Z2394 43),Z3458⟩,⟨Z514,Z1589,Z2679,Z3716⟩,⟨Z811,(R u101 Z1892 101),Z2841,Z3899⟩,⟨(R Z1075 u69 69),(R Z2165 u105 105),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3998⟩⟩,⟨⟨⟨Z334,Z4115,Z334,Z334⟩,(R u92 Z1421 92),Z2462,Z3563⟩,⟨(R (R (R Z646 u69 69) u73 73) u78 78),(R u92 Z1633 92),(R u37 Z2703 37),Z3763⟩,⟨(R Z887 u50 50),(R u101 Z1937 101),Z2886,Z3921⟩,⟨(R u7 Z1132 7),Z2265,(R (R Z3236 u31 31) u64 64),Z4019⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4138,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u92 Z1437 92),(R u121 (R u113 Z2529 113) 121),Z3613⟩,⟨(R u71 Z733 71),Z1749,Z2780,Z3828⟩,⟨Z938,Z2026,(R u57 Z2925 57),Z3941⟩,⟨Z1191,Z2329,Z3328,Z4038⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
