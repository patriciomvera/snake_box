import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125354526933016) (lf 57349) (lf 57349)) (lf 59927477723173) (lf 15906480269) (lf 15906676941)) (node (node (lf 2951695242168969035784) (lf 136351656640566) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 34638307680295) (lf 119311441764505) (lf 8523833451)) (node (node (lf 4228128799) (lf 117661971955796) (lf 4228128799) (lf 4228128799)) (lf 35738356211759) (lf 53332690034719) (lf 3211529)) (node (lf 15369314469) (lf 97926681115943859833552900) (lf 8781695141208057757862) (lf 3342667))) (node (node (node (lf 40133315338245) (lf 15033663584) (lf 40133315338245) (lf 40133315338245)) (lf 7449485359) (lf 12396644407632502292496) (lf 13503584176538449985582)) (node (node (lf 17044108140563) (lf 12885450816) (lf 17044108140563) (lf 17044108140563)) (lf 1107989974287310998) (lf 9150593986187708924056) (lf 68727732019293)) (node (node (lf 14966841503) (lf 138553498501216) (lf 14966841503) (lf 14966841503)) (lf 106115691405471) (lf 9371954918371161129118) (lf 3195163)) (node (lf 15503646887) (lf 126457663258823) (lf 136904835916005) (lf 3277151))) (node (node (node (lf 95118293082253) (lf 123156577386536) (lf 95118293082253) (lf 95118293082253)) (lf 26941189365801) (lf 14698586323) (lf 1007667)) (node (node (lf 117659959230615) (lf 15033172035) (lf 117659959230615) (lf 117659959230615)) (lf 16711622809) (lf 9224371956933029675162) (lf 69826438225983)) (node (lf 106113677893785) (lf 1581121) (lf 15772459235) (lf 3195179)) (node (lf 128105521160359) (lf 8560226109437932765320) (lf 16712016041) (lf 3219847))) (node (node (node (lf 1433745) (lf 125355869110316) (lf 1433745) (lf 1433745)) (lf 11879686313) (lf 47834326425623) (lf 17114783959)) (node (node (lf 102815008792731) (lf 14227767375) (lf 102815008792731) (lf 102815008792731)) (lf 137451705688234) (lf 139103053766813) (lf 2072769)) (node (lf 124256223805604) (lf 869299194036617376) (lf 1044961022799544484) (lf 3211583)) (node (lf 11745468587) (lf 1925327) (lf 59930565189677) (lf 16643981319)))) (node (node (node (node (lf 2483101701) (lf 139648178307096) (lf 2483101701) (lf 2483101701)) (lf 3984766962290204688396) (lf 647239) (lf 15906480301)) (node (node (lf 11879587985) (lf 12482797626) (lf 11879587985) (lf 11879587985)) (lf 34088551858214) (lf 119311441666201) (lf 8255135803)) (node (node (lf 4228112407) (lf 136353669906516) (lf 4228112407) (lf 4228112407)) (lf 69823350956063) (lf 69825364451415) (lf 3195149)) (node (lf 56628003282983) (lf 125908377247941) (lf 1908841) (lf 3293521))) (node (node (node (lf 22541666230281) (lf 16912711804) (lf 22541666230281) (lf 22541666230281)) (lf 4228243495) (lf 15101206729) (lf 140203773485287)) (node (node (lf 47830836387863) (lf 116561118134336) (lf 47830836387863) (lf 47830836387863)) (lf 12416639145) (lf 8255152219) (lf 68727664902236)) (node (node (lf 53328528793625) (lf 138553766936676) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117047) (lf 53332555735073) (lf 3178785)) (node (lf 26940786663433) (lf 40136939708425) (lf 15638257865) (lf 3178861))) (node (node (node (lf 112160656195725) (lf 138549740404776) (lf 112160656195725) (lf 112160656195725)) (lf 26941055115281) (lf 51132995625029) (lf 67076786634802)) (node (node (lf 2147688470) (lf 16912449603) (lf 2147688470) (lf 2147688470)) (lf 34638710399027) (lf 68725718605909) (lf 69826371108926)) (node (lf 123708011454621) (lf 35738221944865) (lf 1925347) (lf 3211569)) (node (lf 8560118009301034123428) (lf 647245) (lf 7449976939) (lf 11543085063))) (node (node (node (lf 1695919) (lf 139649520484396) (lf 1695919) (lf 1695919)) (lf 106114751733905) (lf 47834259308566) (lf 16577650871)) (node (node (lf 119859250970779) (lf 15033172047) (lf 119859250970779) (lf 119859250970779)) (lf 35738222026797) (lf 139103322218653) (lf 1144052860462039232)) (node (lf 55528088969221) (lf 811075) (lf 61029942616135) (lf 3178821)) (node (lf 129205167038635) (lf 6241787981) (lf 59930162339885) (lf 92369177608216)))) (node (node (node (node (lf 4630814725) (lf 12483526714) (lf 4630814725) (lf 4630814725)) (lf 792728653582860428) (lf 1695943) (lf 139104127393965)) (node (node (lf 5570224147) (lf 116560715481146) (lf 5570224147) (lf 5570224147)) (lf 105015777091751) (lf 119311307448473) (lf 16980598971)) (node (node (lf 10805829783) (lf 125358687682646) (lf 10805829783) (lf 10805829783)) (lf 69823216705583) (lf 105785658223678075989245982) (lf 3244303)) (node (lf 10847144907794660253702) (lf 125358554316997) (lf 66527500755017) (lf 3342675))) (node (node (node (lf 79791760533807327459983364) (lf 102265856147496) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819243183) (lf 5839167571) (lf 1958065)) (node (node (lf 84023517438318590189256710) (lf 126456722931776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115288719513) (lf 6376087579) (lf 68726725247036)) (node (node (lf 53330676293657) (lf 139653412798566) (lf 53330676293657) (lf 53330676293657)) (lf 140200551866543) (lf 53332488618016) (lf 3326241)) (node (lf 57727649128457) (lf 468418346611163204) (lf 128108608430249) (lf 3162479))) (node (node (node (lf 385041) (lf 105564659515436) (lf 385041) (lf 385041)) (lf 11215908654132681342992) (lf 50583239802948) (lf 2056419)) (node (node (lf 12416393367) (lf 116561655005256) (lf 12416393367) (lf 12416393367)) (lf 4501284810151336230954) (lf 68725718556749) (lf 2089213)) (node (lf 8265006124671624741008) (lf 292768064666468384) (lf 59930162274341) (lf 3195187)) (node (lf 8560118009301034107016) (lf 876623) (lf 8255299691) (lf 548871))) (node (node (node (lf 2214731789) (lf 109963377180726) (lf 2214731789) (lf 2214731789)) (lf 7084346957107568115856) (lf 8191327264458147414166) (lf 16712016057)) (node (node (lf 14832345243) (lf 15435874383) (lf 14832345243) (lf 14832345243)) (lf 1423172670715281452) (lf 139103053652125) (lf 3227907)) (node (lf 11611218085) (lf 55531042054213) (lf 61029808136231) (lf 3227975)) (node (lf 26941055131685) (lf 7315628109) (lf 13429788191944845393964) (lf 105563317338136)))) (node (node (node (node (lf 581639) (lf 1278031) (lf 581639) (lf 581639)) (lf 1062946280693858444) (lf 53331750395977) (lf 69826438324271)) (node (node (lf 1745049) (lf 126456320278586) (lf 1745049) (lf 1745049)) (lf 135802102669479) (lf 9150593986187843240136) (lf 16846250171)) (node (node (lf 12819095707) (lf 139652339056726) (lf 12819095707) (lf 12819095707)) (lf 96114251527134608856825886) (lf 122610245099679) (lf 3211543)) (node (lf 15503532199) (lf 98531217785703672605851654) (lf 66527500738601) (lf 3277149))) (node (node (node (lf 110512261243017) (lf 11274936360) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 5839151123) (lf 1712305)) (node (node (lf 118209782161559) (lf 13422362691) (lf 118209782161559) (lf 118209782161559)) (lf 12953526425) (lf 14967070931) (lf 139105000063196)) (node (lf 10625756967207516225552) (lf 9371810785588751548590) (lf 7181475939) (lf 3211559)) (node (lf 468400752277372936) (lf 119310502125705) (lf 136904835899593) (lf 3309935))) (node (node (node (lf 647199) (lf 13892943916) (lf 647199) (lf 647199)) (lf 106114751783081) (lf 14564368581) (lf 16712130791)) (node (node (lf 1269787) (lf 126457259802696) (lf 1269787) (lf 1269787)) (lf 4501284809600976371738) (lf 123709890978005) (lf 2089185)) (node (lf 1859749) (lf 12953575601) (lf 486444291670442020) (lf 3244349)) (node (lf 1342104577880981547) (lf 1695949) (lf 16040943787) (lf 14362001415))) (node (node (node (lf 5435957257) (lf 117659958689846) (lf 5435957257) (lf 5435957257)) (lf 1378133375436873746) (lf 9076798001593970114710) (lf 8523849851)) (node (node (lf 990879889489084556) (lf 16912449615) (lf 990879889489084556) (lf 990879889489084556)) (lf 35738356244535) (lf 9298167940976408625308) (lf 3293443)) (node (lf 15369347237) (lf 46734412128261) (lf 495453140528185382) (lf 3195211)) (node (lf 33538393350181) (lf 15906480325) (lf 139104127639781) (lf 13892780056))))) (node (node (node (node (node (lf 155653) (lf 126454038577176) (lf 155653) (lf 155653)) (lf 2213825486369090469900) (lf 8707854109071898083468) (lf 15906676909)) (node (node (lf 11879456909) (lf 138550679928886) (lf 11879456909) (lf 11879456909)) (lf 34638307680279) (lf 123709622509769) (lf 8523833435)) (node (node (lf 6375612447) (lf 123159530176596) (lf 6375612447) (lf 6375612447)) (lf 35738356211743) (lf 69825498701911) (lf 3227913)) (node (lf 15369347237) (lf 117111747322053) (lf 9076843046387410583718) (lf 3178833))) (node (node (node (lf 22541666164741) (lf 15302099044) (lf 22541666164741) (lf 22541666164741)) (lf 3154468903) (lf 14027432137) (lf 16040943847)) (node (node (lf 30238247673875) (lf 109964048269376) (lf 30238247673875) (lf 30238247673875)) (lf 1107986675685179542) (lf 1794139) (lf 68727732019261)) (node (node (lf 8191210140627843104918) (lf 139653010145376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200686117051) (lf 1843297) (lf 3244315)) (node (lf 127005875364007) (lf 126458200178887) (lf 128108608659657) (lf 3318163))) (node (node (node (lf 112710479126669) (lf 125355600674856) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622125) (lf 14698602707) (lf 811091)) (node (node (lf 1253401) (lf 15301640259) (lf 1253401) (lf 1253401)) (lf 106115288604825) (lf 1810525) (lf 69827176546398)) (node (lf 123705863938201) (lf 35738356260913) (lf 1876195) (lf 3260715)) (node (lf 101716705222793) (lf 8560262138234951729288) (lf 15638012073) (lf 10200743943))) (node (node (node (lf 1695889) (lf 126455380754476) (lf 1695889) (lf 1695889)) (lf 106114751766673) (lf 52232641372183) (lf 17114783927)) (node (node (lf 120407194837147) (lf 14228774996) (lf 120407194837147) (lf 120407194837147)) (lf 137451705688218) (lf 123709890928845) (lf 2040033)) (node (lf 1351717) (lf 565315) (lf 1062975421309026468) (lf 3277119)) (node (lf 102816082665643) (lf 128657491869900) (lf 68726792478765) (lf 16912449543)))) (node (node (node (node (lf 4630585349) (lf 11275567144) (lf 4630585349) (lf 4630585349)) (lf 3984766960640735870988) (lf 778319) (lf 139104127590605)) (node (node (lf 7674638256168252833928) (lf 109963645616186) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34088551858198) (lf 136903762043033) (lf 17114833147)) (node (node (lf 6375596055) (lf 138552693194836) (lf 6375596055) (lf 6375596055)) (lf 34638576148527) (lf 69825364418591) (lf 3326221)) (node (lf 56628540153895) (lf 116561924391109) (lf 66527500755045) (lf 3342673))) (node (node (node (lf 40133852274697) (lf 17046929534) (lf 40133852274697) (lf 40133852274697)) (lf 7449468967) (lf 14027399313) (lf 9372022478413690945710)) (node (node (lf 47832447000599) (lf 117660629778496) (lf 47832447000599) (lf 47832447000599)) (lf 12416639129) (lf 6241869851) (lf 68727664902204)) (node (node (lf 53330676293663) (lf 139653278580836) (lf 53330676293663) (lf 53330676293663)) (lf 105015911309487) (lf 53332622934096) (lf 3211553)) (node (lf 57727649128487) (lf 44535120453641) (lf 15638257833) (lf 3195245))) (node (node (node (lf 112161729937549) (lf 139649252048936) (lf 112161729937549) (lf 112161729937549)) (lf 35737416605713) (lf 50583239802948) (lf 2056439)) (node (node (lf 1677901832) (lf 17046683715) (lf 1677901832) (lf 1677901832)) (lf 34638710399003) (lf 53332555767885) (lf 17114718399)) (node (lf 106113677861009) (lf 292768064666468384) (lf 1876069) (lf 3260721)) (node (lf 8560081976655523119240) (lf 745549) (lf 7315742819) (lf 12214255623))) (node (node (node (lf 113261375897744) (lf 102266795671606) (lf 113261375897744) (lf 113261375897744)) (lf 12953460905) (lf 51682885550102) (lf 9372063017957162926262)) (node (node (lf 10805813403) (lf 15034081376) (lf 10805813403) (lf 10805813403)) (lf 68723839311931) (lf 139103053717709) (lf 3187075)) (node (lf 55528357404677) (lf 1613893) (lf 61029942616103) (lf 3227973)) (node (lf 12550791339) (lf 7315529805) (lf 68726792233005) (lf 94568200896536)))) (node (node (node (node (lf 73735) (lf 12886179904) (lf 73735) (lf 73735)) (lf 1062946280693907620) (lf 1827023) (lf 9298226494919463764140)) (node (node (lf 369322658980085779) (lf 117660227125306) (lf 369322658980085779) (lf 369322658980085779)) (lf 105015777091735) (lf 136903762026649) (lf 17114816747)) (node (node (lf 12819112095) (lf 126458199326806) (lf 12819112095) (lf 12819112095)) (lf 69823216705567) (lf 123710025195735) (lf 3260687)) (node (lf 10847144912193109417990) (lf 1630279) (lf 66527500754985) (lf 3178845))) (node (node (node (lf 79791760605864921497911300) (lf 105564391079976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11745452199) (lf 6107603027) (lf 1941737)) (node (node (lf 84023517546408279781031942) (lf 136352327729216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101717107875993) (lf 4501428942933745877018) (lf 16980599021)) (node (node (lf 53330676293649) (lf 138555109113976) (lf 53330676293649) (lf 53330676293649)) (lf 140200551866527) (lf 8302034753247350751392) (lf 3195173)) (node (lf 216195324652584968) (lf 468414498119122952) (lf 16712016101) (lf 3211631))) (node (node (node (lf 647185) (lf 11543273516) (lf 647185) (lf 647185)) (lf 97318524526761) (lf 6174711876) (lf 2056403)) (node (node (lf 119307280507017) (lf 117661166649416) (lf 119307280507017) (lf 119307280507017)) (lf 4501284810151336230938) (lf 12839366271999406669900) (lf 17114833121)) (node (lf 8265006124671490523280) (lf 35738289045536) (lf 486445941139456068) (lf 3227955)) (node (lf 1400875) (lf 876611) (lf 7449960491) (lf 13422362631))) (node (node (node (lf 5435957261) (lf 12214460470) (lf 5435957261) (lf 5435957261)) (lf 3959873587) (lf 9076798002144061571222) (lf 16711884985)) (node (node (lf 10805813389) (lf 15436734566) (lf 10805813389) (lf 10805813389)) (lf 1423205656265465914) (lf 9298167940976811344076) (lf 3252619)) (node (lf 1384613) (lf 46734143692805) (lf 495453140528414790) (lf 3260743)) (node (lf 59926672416811) (lf 6241755149) (lf 15906726117) (lf 10201096216)))) (node (node (node (node (lf 1122313) (lf 1695900) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 53331750395921) (lf 69826438291503)) (node (node (lf 1745053) (lf 136351925076026) (lf 1745053) (lf 1745053)) (lf 105015642742935) (lf 9150593986187843240088) (lf 16846119099)) (node (node (lf 14966579355) (lf 125359358771296) (lf 14966579355) (lf 14966579355)) (lf 96114251522628260181950494) (lf 140202699612319) (lf 3227927)) (node (lf 100617059377319) (lf 98531217821735768159698950) (lf 57731139051561) (lf 3342685))) (node (node (node (lf 92369178460297) (lf 13892911144) (lf 92369178460297) (lf 92369178460297)) (lf 16040583343) (lf 6107586579) (lf 1071986469257216176)) (node (node (lf 118209782210711) (lf 1695811) (lf 118209782210711) (lf 118209782210711)) (lf 16711688377) (lf 14967070875) (lf 2089087)) (node (lf 106113677910173) (lf 9371810785588751548574) (lf 7181492323) (lf 3227943)) (node (lf 468400752277356552) (lf 119310502109321) (lf 136904835899561) (lf 3342703))) (node (node (node (lf 647215) (lf 116559775957036) (lf 647215) (lf 647215)) (lf 11879702697) (lf 14832804037) (lf 16712130775)) (node (node (lf 1270064574955216914) (lf 136352864600136) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 105015911211163) (lf 123709890977949) (lf 2089153)) (node (lf 1400999) (lf 12953575585) (lf 486445941139210276) (lf 3277117)) (node (lf 1342130966160048171) (lf 1794253) (lf 9224444023324234498218) (lf 15033171975))) (node (node (node (lf 3288604689) (lf 123157516910646) (lf 3288604689) (lf 3288604689)) (lf 1515685) (lf 123709622509781) (lf 8389615723)) (node (node (lf 1302559) (lf 16913129596) (lf 1302559) (lf 1302559)) (lf 35738356244527) (lf 1826911) (lf 3326211)) (node (lf 1876133) (lf 55531042021381) (lf 495452590436827174) (lf 3244363)) (node (lf 59926672416805) (lf 13758931085) (lf 130307900350637) (lf 116558433779736))))) (node (node (node (node (node (lf 1161964988953313284) (lf 136349643374616) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 3984766962290204688420) (lf 1695823) (lf 16980484301)) (node (node (lf 11879456905) (lf 139650191573046) (lf 11879456905) (lf 11879456905)) (lf 30239992635415) (lf 123709622509721) (lf 8523833403)) (node (node (lf 2080595991) (lf 125358553464916) (lf 2080595991) (lf 2080595991)) (lf 69823350956087) (lf 53332690001951) (lf 3326217)) (node (lf 1368103) (lf 125907840344261) (lf 9076870068535266164902) (lf 3211601))) (node (node (node (lf 40133852209157) (lf 15436316774) (lf 40133852209157) (lf 40133852209157)) (lf 4228243499) (lf 15101206733) (lf 17114718439)) (node (node (lf 47830433718291) (lf 12885549120) (lf 47830433718291) (lf 47830433718291)) (lf 1107989974220062870) (lf 6376104027) (lf 68727731888189)) (node (node (lf 1318945) (lf 126459138850916) (lf 1318945) (lf 1318945)) (lf 106115691372719) (lf 53332690051153) (lf 3277083)) (node (lf 1384489) (lf 1646665) (lf 128108608659625) (lf 3342687))) (node (node (node (lf 112711552868493) (lf 126455112319016) (lf 112711552868493) (lf 112711552868493)) (lf 35737416622121) (lf 119861130461395) (lf 811059)) (node (node (lf 18143619768329) (lf 15435874371) (lf 18143619768329) (lf 18143619768329)) (lf 9150449853405433495704) (lf 53332555817045) (lf 69827176546366)) (node (lf 106113677893777) (lf 35738356260897) (lf 15772475619) (lf 3309867)) (node (lf 128105521225897) (lf 8560262142083443769480) (lf 136904835670185) (lf 1277959))) (node (node (node (lf 1433759) (lf 136350985551916) (lf 1433759) (lf 1433759)) (lf 12953460909) (lf 51682885648454) (lf 16577781975)) (node (node (lf 120409073885339) (lf 14362001487) (lf 120409073885339) (lf 120409073885339)) (lf 137451504222362) (lf 139103322218709) (lf 2040001)) (node (lf 24741763391493) (lf 581699) (lf 1062977070777794724) (lf 3326271)) (node (lf 12550774955) (lf 1679437) (lf 68726792429645) (lf 17046683655)))) (node (node (node (node (lf 2483134469) (lf 11544002604) (lf 2483134469) (lf 2483134469)) (lf 3984766962290204639244) (lf 909391) (lf 139104127590573)) (node (node (lf 1812127763) (lf 12482895930) (lf 1812127763) (lf 1812127763)) (lf 30239925518358) (lf 123709622493385) (lf 16980599019)) (node (node (lf 6375858207) (lf 139652204838996) (lf 6375858207) (lf 6375858207)) (lf 34638576148511) (lf 105784551419033653416149022) (lf 3162383)) (node (lf 56628540203047) (lf 125358017413317) (lf 57731273498697) (lf 3227987))) (node (node (node (lf 40134926016521) (lf 94569274638376) (lf 40134926016521) (lf 40134926016521)) (lf 7449600047) (lf 15101206673) (lf 1958125)) (node (node (lf 47832446984211) (lf 123158187999296) (lf 47832446984211) (lf 47832446984211)) (lf 16711622839) (lf 6376087635) (lf 68727664771132)) (node (node (lf 35736342700049) (lf 136354877866086) (lf 35736342700049) (lf 35736342700049)) (lf 105015911309471) (lf 53332622934048) (lf 3277089)) (node (lf 57727112241161) (lf 44535120437257) (lf 136904835915977) (lf 3260781))) (node (node (node (lf 139271) (lf 100067101294636) (lf 139271) (lf 139271)) (lf 35737416572945) (lf 6174711890) (lf 2023651)) (node (node (lf 17593863946248) (lf 13422420040) (lf 17593863946248) (lf 17593863946248)) (lf 67624193466427) (lf 68725987057749) (lf 9408965512754617893054)) (node (lf 123705863905425) (lf 35738289143856) (lf 59930162520133) (lf 3309873)) (node (lf 8560118005452542083208) (lf 876621) (lf 7315742763) (lf 12482723847))) (node (node (node (lf 1187857) (lf 105565330604086) (lf 1187857) (lf 1187857)) (lf 11879653521) (lf 119311441649815) (lf 2039929)) (node (node (lf 88521223397517) (lf 15301640271) (lf 88521223397517) (lf 88521223397517)) (lf 68723570860077) (lf 121510330736797) (lf 3195139)) (node (lf 1315075283132653572) (lf 46734412161093) (lf 61029808365639) (lf 3342661)) (node (lf 15772115115) (lf 6241755205) (lf 13429788191944845590604) (lf 100065759117336)))) (node (node (node (node (lf 188423) (lf 1278019) (lf 188423) (lf 188423)) (lf 1062946280693907596) (lf 1958095) (lf 1957999)) (node (node (lf 1286297) (lf 123157785346106) (lf 1286297) (lf 1286297)) (lf 135802505339063) (lf 123709622395033) (lf 17114816731)) (node (node (lf 14966595743) (lf 136353804124246) (lf 14966595743) (lf 14966595743)) (lf 69823216672815) (lf 140202833862871) (lf 3293455)) (node (lf 11745435815) (lf 56630687899719) (lf 57731273269289) (lf 3195229))) (node (node (node (lf 110511187435657) (lf 11274838056) (lf 110511187435657) (lf 110511187435657)) (lf 12819226795) (lf 5704933395) (lf 1941681)) (node (node (lf 100615985504407) (lf 138551351017536) (lf 100615985504407) (lf 100615985504407)) (lf 136901614297257) (lf 14967087323) (lf 16980599005)) (node (node (lf 10625612834976808763408) (lf 139654620758136) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 140200551833775) (lf 1859683) (lf 3309861)) (node (lf 468400752277372964) (lf 468418346611163144) (lf 15638241481) (lf 3244399))) (node (node (node (lf 385031) (lf 109962706092076) (lf 385031) (lf 385031)) (lf 106114751783085) (lf 14832804051) (lf 1859795)) (node (node (lf 14564139161) (lf 123158724870216) (lf 14564139161) (lf 14564139161)) (lf 4501284810151336165402) (lf 12839492374438441861196) (lf 2089209)) (node (lf 1368229) (lf 35738154827808) (lf 486445941139456036) (lf 3277107)) (node (lf 32438747504683) (lf 876635) (lf 4501501009324950700074) (lf 1695751))) (node (node (node (lf 2214731785) (lf 13893025846) (lf 2214731785) (lf 2214731785)) (lf 3691405331) (lf 9076770979996205891734) (lf 1121531562716496056)) (node (node (lf 14832378013) (lf 16643981391) (lf 14832378013) (lf 14832378013)) (lf 1423205656064114732) (lf 9298167940976811344028) (lf 3260675)) (node (lf 15369314469) (lf 55530236715013) (lf 495453140528414758) (lf 3342663)) (node (lf 33538124898341) (lf 14027432133) (lf 16980484331) (lf 109961363914776)))) (node (node (node (node (lf 13745036271621) (lf 14228357204) (lf 13745036271621) (lf 13745036271621)) (lf 3288719399) (lf 53331750363153) (lf 13503584176538450182222)) (node (node (lf 14228357272) (lf 138550948364346) (lf 14228357272) (lf 14228357272)) (lf 855785096552431766) (lf 9150562459341049888920) (lf 9372081034554964132026)) (node (node (lf 12819095703) (lf 126458870415456) (lf 12819095703) (lf 12819095703)) (lf 106115691405495) (lf 140202699579551) (lf 3277079)) (node (lf 127005338443943) (lf 127008023060679) (lf 66527500509225) (lf 3211615))) (node (node (node (lf 109961364504713) (lf 116559507521576) (lf 109961364504713) (lf 109961364504713)) (lf 8781505959783715651750) (lf 102157552558725185994768402) (lf 1007715)) (node (node (lf 100066162573463) (lf 14227767363) (lf 100066162573463) (lf 100066162573463)) (lf 12416524441) (lf 14698569883) (lf 69827243663455)) (node (lf 123705863954589) (lf 9371810785588751483038) (lf 13060772241828668530754) (lf 3309863)) (node (lf 101716168335525) (lf 8560262142083443769540) (lf 128108474212521) (lf 3252619))) (node (node (node (lf 9961593105864873607174) (lf 117659287601196) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12953460911) (lf 990910679573217476) (lf 16712130743)) (node (node (lf 1270064576834289691) (lf 138551887888456) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 138001528610987) (lf 139103053766869) (lf 2072825)) (node (lf 1859751) (lf 12953526449) (lf 1062977070778040516) (lf 3309885)) (node (lf 1342130966965354539) (lf 1925325) (lf 1941613) (lf 15301640199))) (node (node (node (lf 5436088337) (lf 125356540198966) (lf 5436088337) (lf 5436088337)) (lf 1507492) (lf 119311441764553) (lf 8389615707)) (node (node (lf 2214846491) (lf 17046683727) (lf 2214846491) (lf 2214846491)) (lf 35738356244511) (lf 53332690034775) (lf 3350935)) (node (lf 11611218085) (lf 97926090784102505085681668) (lf 9076870068535266394310) (lf 3260747)) (node (lf 59927477755949) (lf 15906611405) (lf 139104127639725) (lf 117657945423896))))) (node (node (node (node (node (lf 872488965) (lf 138548666662936) (lf 872488965) (lf 872488965)) (lf 3984712917445207425036) (lf 663631) (lf 16980484269)) (node (node (lf 14026940553) (lf 105565599039546) (lf 14026940553) (lf 14026940553)) (lf 34638307581975) (lf 136903762043081) (lf 8255266875)) (node (node (lf 6375596059) (lf 126458065109076) (lf 6375596059) (lf 6375596059)) (lf 69823350956079) (lf 69825498701855) (lf 3178765)) (node (lf 30239724216359) (lf 125908377215173) (lf 9076870067985174806694) (lf 3244369))) (node (node (node (lf 40134925950981) (lf 16644276344) (lf 40134925950981) (lf 40134925950981)) (lf 7449468971) (lf 14027432081) (lf 16040911023)) (node (node (lf 30238650343447) (lf 13893107776) (lf 30238650343447) (lf 30238650343447)) (lf 12953526455) (lf 6241869907) (lf 68726792364093)) (node (node (lf 35736342749209) (lf 136354743648356) (lf 35736342749209) (lf 35736342749209)) (lf 106115691372703) (lf 53332690051105) (lf 3326235)) (node (lf 22542605918217) (lf 44535120453701) (lf 16712016103) (lf 3195235))) (node (node (node (lf 112711552966797) (lf 136350717116456) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605737) (lf 1744981) (lf 679987)) (node (node (lf 17593863946248) (lf 16643981379) (lf 17593863946248) (lf 17593863946248)) (lf 1531963) (lf 68725987057755) (lf 69827176415294)) (node (lf 123705863938193) (lf 35738356162593) (lf 1892579) (lf 3178801)) (node (lf 6789194545579406164104) (lf 8560262142083443753096) (lf 1925227) (lf 11274616839))) (node (node (node (lf 1695903) (lf 138550008840236) (lf 1695903) (lf 1695903)) (lf 11879686289) (lf 51682885648406) (lf 16577781943)) (node (node (lf 119857371906203) (lf 14362992726) (lf 119857371906203) (lf 119857371906203)) (lf 1126004372998013082) (lf 123709890863261) (lf 1843393)) (node (lf 55528357437477) (lf 680003) (lf 1892455) (lf 3350935)) (node (lf 15772000427) (lf 5436448837) (lf 68726792429613) (lf 10470227992)))) (node (node (node (node (lf 4630618117) (lf 12215091254) (lf 4630618117) (lf 4630618117)) (lf 130303739076749) (lf 1712335) (lf 130307497500845)) (node (node (lf 3422740499) (lf 13893058618) (lf 3422740499) (lf 3422740499)) (lf 34088551759894) (lf 136903762026697) (lf 16980599003)) (node (node (lf 3468267126628559306774) (lf 123159664394326) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 69823216705591) (lf 105785658228184424664121374) (lf 3211535)) (node (lf 10846928735012546469894) (lf 125358554284229) (lf 57731273498665) (lf 3293523))) (node (node (node (lf 40134926082057) (lf 100066832859176) (lf 40134926082057) (lf 40134926082057)) (lf 4058562945784431853606) (lf 1728595) (lf 1958121)) (node (node (lf 47832447049751) (lf 125357211287616) (lf 47832447049751) (lf 47832447049751)) (lf 106115288719529) (lf 8255168603) (lf 563017030879117372)) (node (node (lf 53328528744465) (lf 138553901154406) (lf 53328528744465) (lf 53328528744465)) (lf 140200551866551) (lf 53332622835744) (lf 3293473)) (node (lf 26940786647049) (lf 57729796874249) (lf 136904835915945) (lf 3309933))) (node (node (node (lf 253969) (lf 102266124582956) (lf 253969) (lf 253969)) (lf 11215841098488869093392) (lf 5704925252) (lf 2023635)) (node (node (lf 2147688456) (lf 13893173320) (lf 2147688456) (lf 2147688456)) (lf 33539064487979) (lf 68725987057741) (lf 17114833145)) (node (lf 8265006124671624773784) (lf 35738289143840) (lf 55531981545509) (lf 3326257)) (node (lf 8560118009301034123400) (lf 745551) (lf 7449960547) (lf 12885426183))) (node (node (node (lf 1140957193) (lf 12214362166) (lf 1140957193) (lf 1140957193)) (lf 12953460881) (lf 9076798002144061571270) (lf 16712130777)) (node (node (lf 10537361549) (lf 15302516836) (lf 10537361549) (lf 10537361549)) (lf 68723839311917) (lf 139103053717661) (lf 3219847)) (node (lf 1315106069726666756) (lf 55530505183301) (lf 56631493189671) (lf 3211591)) (node (lf 1417261) (lf 7315497029) (lf 13429720636300764741676) (lf 102264782405656)))) (node (node (node (node (lf 319495) (lf 13423050824) (lf 319495) (lf 319495)) (lf 1062944631225090188) (lf 1712209) (lf 69826438324327)) (node (node (lf 14295474329) (lf 125356808634426) (lf 14295474329) (lf 14295474329)) (lf 101717107859607) (lf 136903761928345) (lf 17114816699)) (node (node (lf 10671579287) (lf 138552827412566) (lf 10671579287) (lf 10671579287)) (lf 69823216672799) (lf 140202699612375) (lf 3326223)) (node (lf 12282306727) (lf 98530627489893313900199942) (lf 66527500738633) (lf 3244381))) (node (node (node (lf 110512261177481) (lf 109962437656616) (lf 110512261177481) (lf 110512261177481)) (lf 16040452267) (lf 6107619411) (lf 1908913)) (node (node (lf 118208171548823) (lf 139650862661696) (lf 118208171548823) (lf 118208171548823)) (lf 12953526441) (lf 14832853147) (lf 16980484317)) (node (node (lf 10625756950164884619280) (lf 139654889193596) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 140200551833759) (lf 6913040483) (lf 3326245)) (node (lf 468396903785332744) (lf 468418346611146760) (lf 15638241449) (lf 3285391))) (node (node (node (lf 385055) (lf 11543371820) (lf 385055) (lf 385055)) (lf 11879702701) (lf 14295916741) (lf 137455464104146)) (node (node (lf 7969822190145161576584) (lf 125357748158536) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4501275802401721630746) (lf 12839492372788973043788) (lf 17114800353)) (node (lf 1400997) (lf 12953575609) (lf 468429893160960036) (lf 3195197)) (node (lf 58827831877675) (lf 12175328519692063703106) (lf 15906726059) (lf 14227767303))) (node (node (node (lf 3288473609) (lf 116560447045686) (lf 3288473609) (lf 3288473609)) (lf 3959840787) (lf 9076798002144061472918) (lf 2056315)) (node (node (lf 14832345229) (lf 16644694136) (lf 14832345229) (lf 14832345229)) (lf 1564735) (lf 9298167940976811278492) (lf 3285391)) (node (lf 1417381) (lf 55531042086981) (lf 468430992672604198) (lf 3162443)) (node (lf 59926403964965) (lf 14832738501) (lf 15906726061) (lf 10201194520)))) (node (node (node (node (lf 22541129293829) (lf 14362574934) (lf 22541129293829) (lf 22541129293829)) (lf 4228259887) (lf 12396576851988690042896) (lf 13503516619794991923246)) (node (node (lf 1237015) (lf 139650460008506) (lf 1237015) (lf 1237015)) (lf 1107989974287311014) (lf 9150593986187843141784) (lf 2072701)) (node (node (lf 14966579351) (lf 136354475212896) (lf 14966579351) (lf 14966579351)) (lf 106115691405487) (lf 8265145767599913156766) (lf 3326231)) (node (lf 127005875314855) (lf 117661570236615) (lf 15638257893) (lf 3244383))) (node (node (node (lf 1207006482650996740) (lf 117659019165736) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1450033) (lf 14430150867) (lf 1007699)) (node (node (lf 117658348617879) (lf 14362001475) (lf 117658348617879) (lf 117658348617879)) (lf 16711622825) (lf 16846119067) (lf 69827243663423)) (node (lf 106113677910169) (lf 9371810785588483047582) (lf 15504023779) (lf 3326247)) (node (lf 101716705222823) (lf 7969930299079227113608) (lf 16712016073) (lf 3187075))) (node (node (node (lf 1302673) (lf 123156845821996) (lf 1302673) (lf 1302673)) (lf 97318390276241) (lf 1761367) (lf 17114783975)) (node (node (lf 1270064576834265106) (lf 139651399532616) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 104466155389082) (lf 121510733455517) (lf 2072801)) (node (lf 1859755) (lf 12953526433) (lf 1062977070778040484) (lf 3326269)) (node (lf 1342130966965370923) (lf 1794255) (lf 68726792478821) (lf 15435874311))) (node (node (node (lf 5436219409) (lf 126456051843126) (lf 5436219409) (lf 5436219409)) (lf 1499191) (lf 136903762043093) (lf 8389615675)) (node (node (lf 2214846487) (lf 17047347326) (lf 2214846487) (lf 2214846487)) (lf 69823350956091) (lf 69825498701915) (lf 3178761)) (node (lf 125905692598437) (lf 97926681079912863791333380) (lf 9076870068535266394278) (lf 3293515)) (node (lf 33538124849165) (lf 14832738445) (lf 16980484325) (lf 123155503644696))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a2c47f89d90dde24ac305865114a2212c0c085b70abd294634588ff13b21bbc495860b150a29ec5284a858ca208fc123886903060864540c3fb0ac529463458809005e0d040d2866d0dde24ac2ce89a3058a1ad447f89d90c161a4444f86770ca2192c0dd81b902c606142b180d1019e0a9409282f714a220aa53fc59f0abd1bbe34586ef0b2e2862377c68b0dde286636e89348ddf1a2c50c884b06e2232c3f28a7f110a29bc22789a502c605a421a827d000a0a9c15586ed116e2024377802f14861c640678127016529fe50c827f14fe2a02541c4c308a52a06345866d04fa1b8453d82c494ff058c524c37114dd28663458691113e28640be88691272269c15b82a90dbe202445b888512460ba417c896694330dc43458691113e24e415b82a9057a22dc442880904e60be434588ff13b21a4444f8677089e114c3218a190bba20ac5248a4e8ef71dec1eb4a7d8432011c4154a7b812a20aa53cc5370aa529de24b867494eb149c0644a73830a06d2538c131019129be2ab8a6d8c86113a535c37108a529a605c82a094cf0dac2294a65805e033a4cdc99b1255298e2d2855e94c30e142ae4a5f8c16157a52ec197053d296e1c4856294b302544048a4914af1b8445b4a5582ca06ea529c2e906991df63cc86f787ae1bdc3be4a5186d60fec22780f90c8e036416982d905d2074c10b8868949f0d3c1a982e9047e21a4526c0470431292e329838308fa1172068c0d1013e0a9c45b8809019229260988a478dbe248a522c11701d1290e01780ca94830a8c51fc09f019128f605c82a2947714fc332839d0b46160a51cc6590b5a054a51bc18b051128d600a8017051928ce33c89de9463155431e86aa945f0b8416f869b022e039a516c4b701cd28ae15c827c9453017418d87130f6e1d8a513c0990fcd289629f83870b461582511c6230a8a15f2510c513088611ba50fc09910392876182834c9437096c03547778be615042ae426f8c4a067c2bf425d84de097403546eb8dd61ddc1eb4a198c9211242a94a1781720e7423a4a158a6e1552509c7c10dd9284617184bb0d99283e33c86aa82a70e744e086550b05053e0a7805f02a5283603b807506a5282e2e485cf0aa5282608d84bb0a41281e2188466940b0ecc03c83b0940714dc2ba4a018d0a0b424ffc6410d8d27f636f890293e30c3c145420d8c821ab200ec01d00d6007e070832d05c500760f189f08003007c00e8001041927de04a880a800300744d380010fe227d615b893893cb0e1c2ae44518866132422849af8b9a15624cfc669054100861ce8478800300744d387f900da27d4000880705de0bac3f387eb0fde05f401081e5135d00860be827d03ca2792000c01d134e002401087f5001600042de899f1001000600e89a7000226863fd86f381361f9a000c01d134e006c004806d00ea01dc01087f5001601e44ed880513ea1fe4029804f0006000422387e712720aa43f689a10fd60ba43f789fd13ee1b7c3ff849b08be02c438d86f308a60d4c297879f098a0c1428849fd8d2206042a1855f0c1617e402583e3128203944e880f893ef111c4d289f70ff926864d0893893f7150c2af49a182fa26840df815b0c0e084a4fcc77907ad27de40083f513620e7440149f580ea01dc1aa49f3873a19942c149f186560b824f7c2e9113927b649082ef10bd27ae198833300d527a62ff88ae93cf0c3c45b49e585ca194434c869b02c20f8c0df8047042126be07080ef135e01aa4f1c1e505c9278619f82e2935f094c108431f863e26ba4efc5030d8d274617182e5022627424eec32f0541083640580950fd1080e101820d0b9a077a4edc2bf1271276634689d78d1e0f8a4eac1e50425274e17b82e293a308d403549cf8a7e15724e6c17704f9272e2ff855e939305f413081d0938f198c19b82a0938b067c0e649c3830209f23b9c7b70ee527061ce866508e926fe33c89bd8bce1aaa4ddc67f0d5926e631f86ac936f192c17149b5870e15824d9c197054526c629b858b0aad01261088213080201224d7c32100d508c611889ad822601aa4d5c325053926a620784110789096612c806a934f0af449c43f5878a0f0c1fa8390934b10c422749a382f609f24d0c17d04c2072a4cfc5890b62155c29b88028e431f04390499d84c209ac42847418f821d024cdc3850ac526660be8860932f10a41e247438e4a1edc3a149958b7a0af44c9c181039926462a18560931f0c3c363498d80ba0f5c38787c10ef1262e14f82a3023a02fa249c2c1092619d24c4c43f08e9261e3488656930b045c05e4983855a19d24c0c18b0ae925fe098835292fb139c26d83e292f710fc237497980ba00cc38687bf0dfd25de05580c892eb15d4322828c8e2f1dd437ec05d0dfa1c5a4b9c041011525c62d9896a92df0dac227496d8c06060c2af496b8c06157a4b4c21902ae08524b3c131069d259604a881692c7026c40b49618156032a4afc00500ba1bb43e0870e92bb0014378c6f30de1256e00283d70de21ef43bd4959886211324abc67f0d551bee00286fd0df5255607282e492a701ec4a8c05d049e1c343df8746929f05f413e494d85b608524a5c147027a01aa4a4c5ab033e073a4a3c18b0aea25163228288928702ac234494189c213c41f1493f815e1414181893d88ce191c145493b870e117249cc17304f9) (ReplayFast.packedGroup 6 0xd0459cc2c513991d0e06d874303b528e636e8a3911392cde09880ce966b12c406d850d0e4e1e92599c0ab14852cc634286c505b2089c2e98b2f80ba1ee430f4b2d815629c251cc807165e0be41398a37125e293c48b89f10512027c0c28a3911ba2c9c5964b2f8daa24da596c6e312412cae1bf845295ef166c57b4b29872611c2593c13114c92c9653288de9647091c1748b2185f20d3258fc65508dd2c26527828905162c244494a53848e294a58ec30f04e627c458dc2890f83061c544430b86161f0258cc5310a5e13142884b1786e6114a58ac4090e2e0e6a589c80d16230ba44084b0f8b4214fc586c5611617157c1fc838a9613027c0c28a3893f3059c0dd47c184e6061c14446298cbe18a42be47bf9236166442047bd918223a43ed895e8f6f19e4552834f069a1ab408184a50a1a01ec37e87a48f63079457583e28f5b1a6c26047ab88e211cc33283a08f4f150432b47a3865e1a5c1704795863e01ac07082de896f12dc34d82e48b03160432685848ecf0bdc1918a3311fd0e8e20883a2873f10441cf43a188220e821cdc40907350e662048398872f10241cb439b86ca0e6a1ccc36507310e5e1b283968ecb1d9c3b2475f8ece1d7a3a7c7670e9d1cfe3b3873e8e6f1d9c39b47318ece1cc2393c7670e4d1c7e3b3871e8e171d9c38547058ece1c1221ec7a308790f5e3d183d680bb1e8c02e40058f460012397c7a30e5d1e263d187888deb1edc37a47918f6e1eb213cc7bd04f11d4e3de87528e771ef439d471b8f7a1c6a3b8c7bd0ee11c463e087108a7b1f0429e478f8f8227e2376c7c10dd91e363e087aa8eff1f043ca47578f821d5a384c7c10e111c363df870c8eab1efc3d8453d8f4e14f221ec78f08791d4e3c6843c8ea31e4421e43d78efe0f5a13cc75304f11c563aa82788e231d4413c405d8e2a0172386c70d00b91be6388805c800b1be400246f58dea0012544c01515111de6206877894231a6c5084979802625e20a9c66502a52aae2e18aaa92fb223c4be4a39890e28e250ac58b142927c613989f0932b00e44ca4193802e064a0c7c017031d064600b8190887b0d9c21e453d86d214f2310c40d0c41107e203841e86ff0d8c1bf461f881a187a30ec40d0c39144620585108a1b102c286450f8816143a1c0c36307010df61b1837c8067004c0194031802600c21cdc01907350e6600c8398872f00641cb4421880e1082059c015016502c600a80b0956310545584afd865e2bf254dc65d1535148620985208a3f104c28f462b882a18aa516c0f1145928262098a08960f22642c8888a960b2a343564b038cca0e742be4b0188622bfe05584668e271c4c02e4a13800a284c38c4afd8cc61a5c3664afb8c9a158a376c6ed00092be633c823095ef0dc41d94af5831606da579c1e7042508c626686a8811302241184af18a860582577c26704ae01aa576c1e505c12bae34c82e08de30dac225433b83ce058219cc0db000a1bc439140658676019419c477987ae187c3bc87c10f652ba624a84290a651d2e3a587b70e592b9e33480bb05412b9605c847095c7223c0354ae18d3207a41704adf8cf21aa256ec6030ac92b6e2858509131911de23b805c95b314ac1d3846495af1a5c33086cc8e53017409a84778e1a1efc394447188e2193c23b47338f821cca56ac665073a11da569c185031628ec43147138f6e1c4a568c4630aed25ce132814512e52b3e44a889f0a06224a4b9c42b12e525f64be8810959b10c42254acb8b6e1592564c6150d892b1e04f8466958b07b41724ac3864e0c9403548d985ee28da19bc3370b3a16444224337906e164c46c425984d2096219ac335066e01aa560c0b901ad2afe04f8122957b1ab455dc63f08952ae6218846889f316d42ae44f589f20f6c27a4ab78cf21ab255ac53f15412ace04f84fb08e52ac629f85410c552abe3348656955b07940b04aab84da073e01b81ce955316a42bf4aa7886e13f42324aa58cf21b1a3b5c7bd0ed52a8e05180ca8e071ef43814aa18cbe18942be47818f020f5a54fc2bf0ce92a762df867495370ab41504a99883a0ed24d6c2a3054208e44d64a978bb218ea54ac2eb12ad2a4e32a85869523091c1aa4a8f899a1132546c63f08992a2605380a312bd29f61b88a7894c3065c4c54a4f81560a2a520c3950aed0956131825500d51c3e387805c943314dc2b9499b8d160344377c90d0697026c41540d18d160d2c4158691113e1b8445b80d1126a09f4156888505f21acc52740d194c21a2c50c884b0dc219b41a586ef11be23fc4ec86510c961acc13e8a411056025416280d1149e0bdc152818502b606d452c886902ce266a52cc047042d293e1a5868b0dc222dc47f89d90d22227c52c8a4e94830d2c359868b1432212c37088b711fe276411f824714fa21a21a5c27b15121a2c50c884b0dc222dc348889f012a20240bb815510d21b7c4918131048e0ba43258a41110a0be41a54a898d1620aa530c68b1432212c37788df11fe276432885890b3224ac3058a6094331a2c54486910d16227c37088b705f22862545c611149928663458a1895132214543c2a912712866523868b0dc222dc348889f143221a4174834f0262269c4044a57833e0a7a50cc68b11fe2764302844702fa09844d38a4d01391bbe3458a190d161bbc52b4a858302294615b827c8ddf)) (q (ReplayFast.packedGroup 6 0x2c6e0118b1a98132de40dc4c0785ee0c3c1b082a711053016186828a9807023416b40a181420322600c27712b92fee47d83e284f309e45fd87fa97ff13ec3634bfb91221b444868bfb0d721a343478bf913fa1b8445482ff02622f641a9885b103a08fc526827b13992ff617b830f06c20a9c43b4bfb8da22434303885b17b21b844544bf991c60f8a5fbc68d0d1e2dda59dc5ff16752fd612481ba97e71a1418882410d8a08ac0da4b3b91de2cea5f8c5ff10c12fbe2ff88228c7304c41aa427981d218e413c4bed862e0c54387427984f22fae370888697d309ec5264bbf854e09f25b9c1290e47042406442798fde1c8c44786df112a04c4532888b04f216642c98897113217fc2fc853f0da6275e4eb86b884f304c4532888b019e008c5388be7111e09e412381af109e181c35c86510d1a1a3c1f1842309f2225c537836b0806011c4084279968e22343e68353060a0c1c1848b710e1e2dcc35c8677177e023c13c4b73911a22242ee86070bfe213c44b816714de0ddc5b9855497cf00a45f2c12d019d1c8e368889e8c731c8c31c8be293b31fe44ec4be38dc21fc231ccbdf0d0a0bfc3638bd90fd61f9c30386390d7208fc346868f0ff22d2e0bb8a4d07c518e630386b90d1e1a3436f87ff06a62d2c29387e708a60dac3fc827b07c6011c526863908052f865cf844d09ab2f1c26a4bdf8da220225eec1b5001206e25edc85f0306246a5ecc2ff14a52f5e11086c497ab00bc0db4b8f971e09cc4374bd3898a14b25e6c01500260332391c723179a2d0c5234bcd979a291e3688a4697a30fa45e7c3e708a52f365db8b75179a04a453280c9019e042c05080230a5e14b42658787883e25743c34bcd975a04c45e6824505f60d4a5e6c1311796033c0118a6514e22dd458d4bcb880e102c2974b1b82622edc38687130df21e0c3d0871d1796191c218843501660be458d4bcb968e2edc5e3841f0a5e1444052895c97930fbc2294ba7804600440dd47238d0a2e445ba8ba5176e1c8c17f86c70d8a2e8c5cf8b59173a186c30c8bc50a1a1e74390878f178e191c21a8ba6978f11341f6844e978b2edc21889a5089a0fb426ac6f70f3213525cecb9f0e1a1c4c3c987a10a1a10c44d2844d07da13525acc2ff17462edc5d28b750d0a2e440988b9d019e008c58e47238e462d0c5ac4bbd8e721e745dd81928e471c8c5acc6e10dbe22b2391cbb7174a2dd43428b91168e1c8c53280c9019e008c58e8bbd06221b145b182270c322f1416c864704ee113437d8b58978b2d1c04680b30e322f0e39080da977b2edc3428b910e1e2ef45dfcb910df21dc4389871d168e2efc05984310a06119432486c30ada0e625dfc70f176e10d45cc844f0c920ddc5b9c5390f1d1c8e5a38bb7174a2dd43428b9116e60c4436386c50a4e186c30c8453089a191c21a8b3101b61c8c39286f706f225725b9cb47176e2e945ba868517221c3c37c8771177e191c1398277089a113c37684cb0a4e0dcc1bd878f17621b0c30b8b72977f2e943428b9116ea1c4c38e870f0e422d1c5db8bbf086210d406d8bc10166032c01186ec97831a145c8830f146e2cc25dfcb47176e2e4422686490996149c3c785cf0d852ef613b86ec97771a141878a4f0d8e2ee65cf850c976f0d9c1b1844e976b049c17e834e97671b7c4744bb196ea1c3438987690e3a0dfc00180230166032a5d7c24505f60d325d6c6e10da222da5d5c60d0d712ea63ce850c974f036c5984ba58d0a2e5c18980c89747093409683529743049c08580c8973f10cc252844c973b0bfc3428b9102622db45388a65019e0d4c01182450e261c740598277086a02345cc86490a6e2cc2259c433098a13fc2594b9b886210d4509ca1301652e4e2588b9286271a14085831297331c3438787690dda10d4226844f07da0dfa5cbc10102061b1a5cac47702712e4e04683389723103420586c2971f0d9c1b48648971b1a1428383128a9f05a437684350c92153c22740e981d2212436e8846971720ec1f14b898c2a15fa51cc2ff0d8d03a651c80e91106201c44e89330dca22d45c286d50dc624dc49082ff12cd2e1e20f852e970b0ba45af817710cd2e0e04f82f715352e0617b836096ff1cec0c940e994721b740744b47886613142264a4585460d5c152431386261b1a27cc38509f103a60748b468da70e142d1855c81d3220444d880501d2219412386d281d3181c41386b90d1a23dc34783e30c96273402380f904f629140748a5902322df60ad82a496f715540da8535030a15fa2fcc68d0bf21ae2369c2e914a60d5417f8131126a1b4c48f4b79830a027c1524b77914e0f8a5bac0150026032a5b2cb6508e92dce1cc846496e30c1c18486f896df107c375878296db1a1417f89de96d7059c2aa4b69826220825b3c87507c52d9605d852108dd2d8e34289de96c314fc2d0855e96bf0ab413e4b5d830609f25adc4c516b3132c3c04b57883a10645a24b4d82aa09f25a5ca53139a1faa51cca3916962d325aac6f90ee20e625a9c18b0b1e2d4629b8576969f166c5244b4d92661b9445a4b4b94721b745a34b4980ba1c4c3a2872503b6036c16c4b478dc222ca5a2c4ff0a0e26325a1c029025e033a549ca9308f12d0601181b6967f10d40518092967b216459dc60507c52c8e21a844c947328e444d8b3b1646219259dca3904fe) (ReplayFast.packedGroup 6 0x2e3447088e3117a1f5c5a186fd06221b1c3628527045608840678bdd003600bc58e88d110ee25cc1538bc195860d82167cc4d171a0d0447088bd0fae2d0c02e87130e1a1c3c3a687250ed209441678905182a21dc13989f10146036c5e042cf8a72154c2a786ed06fa09dc52181f7812219220c9c8e1117a1f5c33f88a905d62ebc5da8c470d561ab437e83f103261e0426384a512061b6448682ff1549064e45482eb0cfe1aac2ee85e30b92177c42d8c39120a060c48686d9120604c41aa834f047e0bdc17c821310ee198c064809f16f904e633f82cf032604e435684cd07e2132460683410dce1b6c3ed88e9118207dc4914c0d8cfe17242ef86e70db6246c4918c150d8a0c3c43d4731861e1b1209cc1930cfe0bb435387310271300e18782d8978701745dec74d04a12ec62f7874f87ae1eba259c7810e9e1bec0098017009a015412881b8859719fc27f84b305962a9209ccc3116ea11342298433086a0fbc09c8c33174b1e041eb87af0bde0dec37d473183261a9c176867f0b92172c2ef87310dce246c5ed871e8e630f341e88b75089a114c4ac8b43086a0dac36d8731171a313460c86f917621c6c0598a428e6324ac4348c1503062b74442859f130224c20c9c67f0d561aa417684cd099213440c981398dce2edc5ba834111d21e3c3bd86db0f3a248c5d2813900a200a4067807b03721cc448d8c15185e21ea0c9c6e716ea0f4c1e8834110be1b6c1328923174a30346268029019e032c03d81b90376064c0b1891b0c063054109887b03a609cc18780a303160b645e18bbc859f19fc61f88a511421f3c16786ab0d5a13341f884c9102622b436c88b718a207de1eb87af0ef61e3c3c08ba50272014401480cf019601ec0dc81bb0e6217bc0fb81650df609dc6014c518bba178c2ef8851187a22ba167c7cf114222941768851059e1a9c39b88af0bbe17942268453086610d41bd895a989f01ec0674bbb968e25645a18a6b0f1e1e143ce841f0a6214ac09485108e6f060c38fc54314cd0b3e17688510f9e2284452867f0d52133426484d1115a1b6445b8ba5059e1e043c7877b0e3e1cdc3ce813900a200a406780cb00f606e40dd873102de000c5d3844f134a191c5dd80b28e63153c4ae8277086a192429b8bbc82731e3c3ce87810e622e9461481390622032406786c700461434052895a859f31343e788a1114a303401480cf00f601f40dc81bb02c6064c45786030a8630942af84490b6a0edc45141938a72153c2a984490c9209cc13b82cf0dda175439c8617032530365d28c0d189b0c44621c6190d8930365ca870f0df229940678023173214e46068554987f19fc1758baf0d561ab426683f1099230fc5da8c43188e30a2625c7e511962632624c7db11822632623c24d188b04b41aa4c43881a23a461c8c418db223f261fc5dd0cfe178c2e485df187230ec61f86d910d220ac61ec183187930fe410885f17b630f62a185630abe18dc2da8a4d071530ee48d86d9125530e617f86c495cf04a405380cc84ab238c17b830f10ee0a9c1b08ae704a91df63be84d2986f04141694c358052032a619c407081614aa618c36706c6112a617c273177528d651a87ca985b10cc2264a678bba1a9c5338562985714fc2d1855e98532dd45db898c984f215c3e48853131930964b78562984723b446187dd1319307607488310fd2212460e8c218dc220ca60ec84910761b7c3688841109604c417f8353183a0d3a60fc4430cad3076405823f05d220b430386b90d1a1a3c5a540218cca008260dca0d17c93066139830f0512061c34286c7173e27c40518bc117861c3a60bc95d14ab008c52a47c185121f041454c11825a1be2607cc090199302e2a1896c980f0e2c5e2c5430ac52c6e2da838a8a9f008c0b481ba84f318fc3438689178e1e02074c0e904f2201c44e854f0b1216642ce8593125e2c6c45a89290db624dc46e853f0dce24845e286850d8a2d8c30a8b03122d2f1636d8937180e18d45acc17b0abd2c6e2cc89290b2624bc29f8589163625b44334b1b85d2091c58d8bd9126d2c6e36c86391241153e13c890b113a201c2a7804f11921f8c5d289370db21b6c49088b502522e840508a65019e14b4297802307d21e1a2a7c8070a9e08fc47c88c90fc62f145a38b4316b224a458d88b50db624dc3428c070d8a08843898725182e09cc58e8bc10006036a5e2c8f90fc6248437386d9116a24dc5f382450d0a0bfc5ce86c696b308fc47c87e3168e2d0c58d88b50db624dc3428c11180e2f5a58dcb43026229c41228b5914ca2c6c067454f8a9e24a440388f911921f8c60589210dce1b6445a893717ce1a1417f86c70d8a2e7c5ce8619178a08ac5f0850d17ba10d44ae879e981723e43f18c0b116a1b6c49b86851832008c5d381bb019e114c0b2852710ce303c3634c19968623e44648b1d182f220c60ac2a71345153e40388f911921f8c60a89210dce1b6445a893717ce1a1417f86c70d8a2e7c5ce822b0c322f140da8be10a1a191c2a7879c982b23e446487e3168e2d0c60588b50db624dc3428c1106221b1411581b517ba058c58e8c13977e220a608c68511f223243f186fd0df21c3c60881691819304634288f9119229bc1bb87810a7215542f085c910ce1b14607c265180d3036600854e98172d0c0988b5914e20d4c53280cf05f6))) (q (q (ReplayFast.packedGroup 6 0x1b8c6694cd7956e227a66ac6e5110d32962668ca499a7225436e889d0dca1b54443889f199e19e46328ca494ef0b0453b4cd18c7a1aa24c8c5b31321333e1568a9e999b0bbc1a64ccb855209f2664c6330d71331e35c86510abd331623a846f023e02f2661c38b0ab933063868707007d32e63408cb8997f10c42324cbd93fe0a2265dc43f08b932e6341898c996f027c2384cb5803608fc0e34cb38d061b0a658c1af019d32be1c9846a995b191c3e04cab872a15ca654c4ef1021329e2d38898994b02644484a618552298264ec88f09ba3272651c09b1021320e1ca8c82994314fc2c14c9f813e13ec3d54c9d89d60f8a64dc02f076d32662db89ca992f21ac33f8882992b0c0c63dc12b069d2a7e1758c7a8b8b171454f4c938cb611fc4bd4a1b8dda1dbc1cb426d84da286a648c397191f1dc43bd47178aea15cc0c48716991b0324559852c8e2f1c5c1cb43c788520f1a645c6410d8931762f08c5c99130aac1514c87815202944af4c8584ea1bb2641c5951906191451b4c83831615da640c18b037131fe33c8c7d860a1b1a63dc2ef139a213a63cc5030d8531de2f38b6a98eb060c56e4c738aa6190c2254c7185a602342e6c2d105a6173406d87270f0131be26486ac98d710bc54749838cba260a62fc5cf0c9130fe2188a8e96b30c3c5b14a6d82ee2d7a165ca6d0aa504e660e81390b1216642ce8593059622443f78897113214fc445888d11121f344b6884f16b2133426484d1112a1b6444f8c3f0dce221a61fc67905de1aac2f18bfc96b314fc61f889f15be17745ac4c3f8a7e2a841ce8893159a0dac0bd856095a71bf42f585e309921e02165cc1d0272164c2ce85990b120b2c482890711a214fc4b6885b05da19fc62f42cb983a04e42c985990b1230fc1658801100614fc4b687eb05da1b6c373880918321ffa165c5990b3a164c33f86db0dce0b2c569885f0f7e235448e82ed18bf1aac2ee8c6a95a719fc2668c5f0d5a0bb442a8869182a2134139830f149e0a24569885c98bf2184495873785da2ada165c6e70b1207bc16587bf11aa24745ed860318550b2e60584cd04ca07bc36d88ed118624ac55b8adf05961cdc2e48bc917611cde33f86c505ee0c3c39b82a706c130fe09c85930b3a16642c48c1d18be30fc40088030a7e25b43f587f10cfe31bc5ec880898df1b6463287fe98db18543614c698bc62632624c8e91891318e46a839d121d30fe60e81390b3216742c98c6318d2177461f88a3116231ae0bd8c2a98d330fc4574c678cfe319626686ac98c716642ce859318be255a630c53f12d9317e17582ed115e228c45888510c06060c6154bfd988e2ff262ec53916d5316e13a864898b303fc085852c81fb0bf407e834e98af09ec10c473790fa1cdc4264c5584ee314e21a864898a308ac11081b4989b05bc0db40fd81fa0b4a61ec0ff019530e61108778985f14e42a94c0584e6029c6024b2b8c8615da0c9c7c5102a263209cc1390fde224460e819316561b9c36d8895113e30662668ab697770a1c0dc4ba5814e0322595cba506821a9c373889518322f24353888d11122eec2f181fd040206ec011802f168e1dec3b58b2a9777225c4468889109e060c5338b470a6a14fc5d8827d113217241538bba9833179c2ef85e5111a2224178875b168e1bda5ddc575031621aa5d2c6e70db6225457c889e83b32a343544193832604e444387ef112222344448c1d174a2eec44b81d9156e1ab455e889f0cf619f41f786d917622254600c2470c71076644387ef11220fc44088c0103b2178c4274bbb911a22242ef85e518022adc44f86d917762252600cc47111a22243e684cd0992225436c889f17fb2f044c6812706120d3a5e0c245060e0d325d2c1930272224460e86a7174a225c2ef85e5111a22243e6844d059e10cc21a895a974b221c1778737109d064e09c8891183a064c50786b1113e133412ac6d91129064e09c8c1d1122221c1778811109e076444b82550fde221c44688890f9a1aa426684c909a2225436c889f032621ac1828ba30d8e1b1418282cf17421f0413a86ed0df61c3c30c878083b3180c61e419384fe223444487cd17ce0b3c0c9888b03b21e043c786fb17821c3c18386c50c2a186c5d24bc1824e02820ecc88d0f9a14e45e085d50d861b141128ba103b22fce3a0870e9783185430b8ba5913225ce2d486a58cce151c0d0857e84ab18fc352844c83270dc45218a65089e03fc5cd4139983a04e43fd825503250b3e1bd816914dd095633f86e70db61ffc40484cd156e1aa417682cb04aa1fdc3e187f308a611341f784351749095633f85c90bbe1b14400830f182a1fb20c9c7f105d61fdc3e187f30cfe2ebc35586ad099a0fc426487ff0db2202417f8c39069e0d342e48b97049a263209ccc1d0cfe04e43eb88bd11c2064c37386db120624345c682cf17821ab41f884c7103a09543c0877b12e6216c5f98b430df92fce1888bf303aa059460082d084ab19fc2f185c904aa216a5e0cb8d0cfe0bb442d826504aa2ff43638b4310b609945fe85c9103a177447088bd0fae2f0402e87b90c3e2d142f28905182a21dc606c273146d2f0647088e3117a08ac1108bdd036a2c740b1887704320a9c0208bc084ab1b0c362850304aa2402167c8e1117a19fc35586a905da133c263885b103a0b3c3c0897384ca) (ReplayFast.packedGroup 6 0x32a61b38cac990f00546434adb88162b6a5a2c40b168932462058c90973700545cd4c4b91fa312a0c9c819032503a60d280e896cb19a45b24a178912285a59fc60919512bce33e8c6e94fb09d459f458d8bf62bca15ac58d14f9034e15a80d294ff14fc53f46d38a7e1b4a27cc60109f12e161758b84962b006458a4b3d8c0e2cf2697c6e31a5d2b3e2d48ace939f17fc4e74bf18c0e2fc2314c5450c5135fe42c83e29afb223c1f14d7b91ee0f8a68fc6991a3d226e584889a95e705e457943c7892a0f1a67ec029004633f2326c64d0b7226d2043c08700752e0e0c58b829af323fc1f14121824212e42904d7782ae0b926bac64d0abd32860cf8667194109a613485ae9ae70dc42274d71863a0a7a6b7c669022d324628184ff192135b633b86b8994316946504d6b92de15826b4c5dd04610cae0cd832b053d359e2a381990afd35961b882ca961706042e08543161626425a8c58d16a1355e0428d569ac7107409985309ac310742974a418b1a14dc5204d5f83a218d44fd4d5d883a0eda6adc9bf100d356628189df0c7e11926abc03d03990476151811d053d355633c86c29aa7238c40dc09b103535464828d4f8136208a6a6c19f054533760cf857f053e0a8c08e8cdc8af714dc4c686f90c2e1cec0c7857a9a970c1c6a4c61b0d89351e1b589a49a8b1a4417149cb8302272a6a1c6dd1241350617789be9a7f1e0c20f4d3d8c760f0469dc3f9072134e637286dd116934de37286d5116d34d637288b09a672fb43878d318a0e1b1a697c6e5115934b604d88129a570f6420784111a530e441de4d2790ee271604d880e8b5f00dc0e84117822e02fa236c1a1054502160e480850399034e2d78675033e0a8c069846d0a8e160a069c19f054616bc33a898b01a605cc4e24d2590360f8a691c3950a0615cc31e86c29a4323dc30285f507c5161633285b1073a16125ffc4cd151e076431f8a6718c91306217863f17fe130268fc6910d362fea68ec2350472058260fc6950cc2307a540c4011501346e2fb8af29a3319ec2ef86aa9a2f19142aa4d1382b6071a682c53912b5271615989c4993b088410e8574939f167c4e74c618b3e3182583c4f10c0a1ae209dc14502752b3e31185451605275e1358b06837b188c2a2857e82a71624584889b02a6227468989d7112e165c2c585991062226444581bd12720aa415e86df0da218b443587ef112a227c2a38b0311262b3c68241bd913206f432885450d7220444478940837b226464e86b90da2192c33b889f1a2e24e415481bd10d615fc1828ac89a2f332c43583050d8a06645c44ca984c2293264ec4c31132222c368889f19522244226863f0862224c332839d1606160c30a819f0d8a0c1443549d782a622742c48b091136327441885930b3a226444585ff0a7e1b4c4f2855d11220dac4eb84c30d6a2b342258893085e199432b49d7911e17e44eb4c9d8b12327268aca3b112532762ff81811932331c2b28541098632741b584531121344e44381530dc22272682c0ab1a0a18fc233413b827601aa583c2b70391054e2c48b091136345444381531062164c2cc8899112e14fc68941539a2a221c177884f160e1624584889b04c22a7c15482bd10d61fbc68b88970b1622640be81990396006c06580cf013e02ac0988893112a120c0a94d1785de302c4274d159612226c68a88970b3227d44184d15960e1624584889b1a2a22642c98a85106134564088a8502f620c429f8b09113628942b0827d11220dac15c84530986133409c814911292c1e2c48b091136222c58385970b3a225c418853f1a262a144434d1385de25b44274ab58b3e2ad2669ccd30d5533a66858d130d5a1ac433d85eb19d1344e26384cf19c5344603c80750a5d2cae59584649a1f038c2604d0d8c82293a584cb0910620afc13e8b0902e620c2684c30106061bf438687471a12131c2678781049e342e33d85e30d55342638687470d5a1ac433d867d131a17ac1274d078dee1e842884d0588ce11ac63c86470726185414681850ae2160444c49b9899a26e45474d0380c200f2679c61713193356267898c994f1e74287495f830e257a584cb0919a9328e15d827c970702ac1ca84690c8e0a32584cb8310d633cc653888b0dba227465188910dc622545848647151d32962188942961332945c1886b146e2c2444c4d01826233fe266852c99fb32143874cfb8c8e11a2653cca3194d33d621f847f0cb63312653ccf5048e213c65386e3112a302c36e889d11221334535889699ef177c4ad4cf5994a1b8c44a8cf512fd329e67b8ca699f30a1c0654bbb9776033267bc589194a2e0c43587cd111222340c585bf0b66222c44b802f19ea2e8c144828f036e06e413a80a702d209144af4cf5970621ac679c3050daa227a063c029018d33c61f3898c8b5b16b453b4ce999d2338a677c305146533b62dd867499d7131c674c67d0d59339e35686ab07e2131c3bd4ca58fde0b046524cd7894a1de2652c7ef0dc6225436e889d194a339c36a8cd699cf1b7444e8a9f19a9339617b812506c1338e1a68355192a0c04099898c99c319642d0867499bf0934099835499a718f42a94cd199a2154a5c1cb830dc62252667c307061226325c1c6e5110e334c3f781310dba2274667834f1706032266ec6cb04760cf266dc42f0899336604f80cc99a7)) (q (ReplayFast.packedGroup 6 0x181c6c281cb04c217741ef83e107b20124447867f0d521aac1758d25114e1b9c475809b099a238a024c17d00c60844024817d14a203bc034806705ca0b7c34b833f0d670aa44a743bb90762cf41dd88f7132206140e585dd07be0f8467688fb16761b44359818519fa067c6f78a1511e533f647f88a707be01a403383e107b221d419f8305051209cc1708d7c99db229c42c85dd11761f5420283df07c2104c1ec841505de283c3558d0b0d6223fc320867f0cfa1b646be88eb15fa133c43a8289192a338c1808b0b849626324c8c3e107b21b84542861287770eec326c6dd11f50eee37288a7057e0f841ec869f0c261b5447f885905de06044c883bb19fa060403186e311d63064471864d013200f21ddc18119da33f422c83bb16152cf642c83e107b22cf4309818111f621641f083d90c2637b445382ef1baa16dc2ee841307b2105431a81c905520af443a8a0f11fe1b646f882f705f236043664df191d6259c3fc4ded8b6e06044eb4dd59baa37b44534dd585de177445d87d5080a1ac450786ab1a1623fc33e86d90cc2198c47588e710ea24fc2678ce919ab1e3c121824b0e1d2cf66ea88f303960f7c1f08b3b167a1b845438875114e223c17c827305d2177436888ff0d0a1b7466a88f69bdf058c6654de781321fe266ac2d1069a07c450a4b3d8dc21a44170817300d2019c13e82a9166d072e1ef83e119aa2cf459d815b02ae17740e5883b02ce18cc6af88f3142a1b7447b4dd58b56357a0e5c63304fa0af40e587f8966f1b4419f41cb8dc2229c31a86df039623ac00d8b3699ab1774209841511f637546f388591bda229c1778cd510ea2bf46e84cd585de22ec3ea84051bde090c1258a0f0d621aac68588ff0cfa1b644758c9519a937be1778a1d11fe0bbc45d87d5080a1b6467488ea9bdb17746f5c6db0dce23fc6f2cde511d537a613a80a30519379e0f28dd49bcb19e46f14de19bc2238a6f1c2311aa5378604d8d24952719945494ddb8caa11e26ebc3df07c20f640a08d249bab23ec447815702b637544538dd711e618cc6af4dd79bae376a6efc7f91bbb02546924ddb907609f41538875031636e46ecc6db11fd36e61398db89baf18cc4eb4dd5911e19fc2ee82eb0d55303617c8c0c9ba702543fc4dd1941e23fa195c11d065601aa6d8c2ef155b1334358401d9b62079400e8609155936c60f2801d155a36c42fb83e29b9f058411f8a729b9b0a3c06281b89b9700bc0dc4dc983ca151c0d0817702c1370e41e89050b3224226d2cdb11b4a371c6c24da583ca00745564b7f96fe2dc2556c177042d1ec6055850c803b36c4023801d0f61296e0cc8aac842b085410885dd02c6155211dc1790c1e296a107c5fb1b8500760f28db1008e01041f1831f13d615246d286990232007419f8d1d0476083c2ed4dc78c2217f41f14dc5908220fc51988489b87183c1f14dc181e2117224bc48b092e0e7a36bc8650dae21a26dfc7e50dae1f6a6dec9350db2247a6ddc6d512552a660168a989b730c3c1444db181ca1a6c4f14da78b7a0e2a049c0a50125367e1af81389b3313340ec494d86f629ba0a4c94d06b60522648cc910ae505264a6835f029126ee0f08210829326ec43586e1110609f40a481771099052617686db129a05246cc49bb90ea253409d89bb03d60b7a4ddc0eb129b367c13286e11106369c36d88850cf22534373836110f6026c43b82310bba26ec62bc0ef18ad26ee0f282de929b369c6cf8265137621d418f804101f2253407286090bee2d9a6d3cd9f02ee36c413e4d9f909a1b844418da70db62214373887b0cf2026c43b89a31b3e08c26d3c6e11106213404d827b10ee369c36d88849b4f1aec33c86e710f613341188da70bce150c43e4db785ee2a926dac1ed1b4936ce2cb8d649b6326ec04d809505760adc4408139105d36be07280f89b5b13342294d99910a21ec3428c651b3136ae363822d0d85031e09780c69b5301743dc4d9f8bce21f24ddc9bb1b3e2134261809b0dc221dc441815f02ae1b6c6d34b1b8ac6157c1fb8b1a9b4f221455b8adf0bce299c43e49bb9b3e213407884c30dc2220c4dd886b0db60b7c4428357134621f42f38ade93770bb44dd4da58d320b926d1c5f30abd367e6cf8da30c0e325c1fe85f716ce136c43d84df10ee181c6b488829b4709946d0c0f712d1367e13280f71b3e079410a4d9f87fa17dc5b381e5096d367634d8d9581ca0b8a575c5d715d5349e18282ff10d61a444418d271b2a140c098852c9b33026c43b4d27899a349a6cac30505fe21ac34c869b16ce19446ca84f910f9365618282ff10d61a6434d8b670d22220c35d8d951b3204c41f287cb10de0c1c56f85df0a5a14c45a28d9b80f2033a6ccc4c3099a292c43b4d978e261c740594d9592320c1443c4d9392560c1443e4d918bca363e26786b09b1b047414f8161046a0cf26c5c6010be62fea158c2b1054111de23b81369b1313ec57e4d8793fe28da556c54702e22ab24fcc59b13f12e260c28b889b0b18242fb8bfa83d307a42fb86230bb5278607285170a3227826c1c0e50f592f865db8be099230d946484b9b86ce2e6a50bc669142d034e33380d29b031a5c34986951af9357e20884150b012e665db8b989a130d0c6844b9d88162e725f0c40b17c133f62db8d5e995b004c67e4b5788162d5a4afc01712bd) (ReplayFast.packedGroup 6 0x5444bf8c1d047e36824c8c03b1321275624f881b11f623ac1a0803b07be01a403383e107b221644ea82e91afa349434886b90da202543fc813114560bdc19f8353048e2a1c41d4a2b80ce28b417149d591d6127c40d88fb13aa04c453949d590b20d541a7824710761b4447f8305150e21d21ddc411082611ec1dd481b893e28ac475881b10ea2a4c177885907c20f7c1ec89d51a492c7e58f8586952722ec3ea84050db223fc33c8305143a1b1c3628a0f156e0d3c2e4822107e212945cb807b1319275624f881b10ea0d0445d84050136025447187f913aa223c33f82f905d609cc60286ab0d5a0a2c1f884c918e127560bb803b139a079416282610425206e515849f00760f7c1f083d910360bbc17588591afa26464e6827b03ca18dc10942db85220b6c0b0481b932200ec1ef83e107b2206c41d85b70b860aa447789d5137a2164692817d00c6025401e8d13042527562db88ef04c226f442c481b932223ac45d87d5080a0f7c1f083d90d561ab41f886d911fe206c47184c91a4a275442c8d0b17f9275647589910d5a18dc36c88ff07e200ec45d87d5080a27545498bfd97fa374a4eacbc113221ab41f884c311d622ec3ea840507be0f84207841307b2239c3db82ff1afa275447785df17fa1fe424281430a6527560c189d4952716242e585c90bbe23bc2da859f119e32ac4794a2b893e00ec31b8d3d152626441ef83e107b228aa549c03b093e30bc47f8637152634f441d88bb0faa101443a8c951036238c2668c65157a1ac4106867d0cf60fbc6e08ce30f020c0412686fc9ba304cc37e4dc1992a22ec3ea8411080a0d3c1a68a3702660914479898d156a17944774d3d87be0f841ec82ef05d621646be8d2b82ee2752549c5b70b8623bc467881b152533a62668371157930be291849f0d3e0d0435d86e89787062c1474a2b98ca378224fc49f14552a4e25988e2945720ec4fa88a689671334535449f914e127c37388ea893f229c67488f7096621d445386db11fe127c52887f9145602ac2c488a7096621d436d88ff0cf229443fc8a2b11ce30bc3628a931786186c11088f3037216a401788ce9787029c2c488bb080a32b45e181b6985f29443fc84b310ea162445386db11fe28ac05387d5080a0c5461781b7036a00bc01488cf0e1a16a42da874711e623bc1288cfd8bce2852617c589114e1b6c47f8a2b062a029c5e1cbc3168622ec2028a8897871f542028bdd02ca2d0c5e14a2b91761014146828f062a0c5c65680ca8ecf11842bb449f914e12cc43a83e107be0f6467e8d7d145606140c588f30b3e16a429186db11fe0f7c1f083d9185e34ac327864b0cca239c24f8c3f0ece238c1718d25071a3702695c411082a34aa617c411082a0ae461788e70cca34ae2a3858694570f7c1f083d9047e099442c8a2b031623cc2cf85a911de233c4fc802f1bbd28ae1328859047e16240da81b902c6059c47785b51456233c01787f8952710442098415146e0a2414588f3030a027c5494cfd90ea37641398411082610541878db913e22d8c51b8185013e239c54988f28967229c37388eb0966239c1ef83e107b2349404d88e3187e33a637088fa896716244538a510ff21b9c4758ce911c60a9c67e885916ba23bc37082cf11f6264411885e50bbe229c37088fb099a2c8c2c488bb080a2d1c2594cfd91c61b8447d84cd03b2179c60a88ee99d319a42088413087e25ec23c847d013e339652188ce985f19e44ef82f71bae0d82550c50313be33942964a738ff229461ef83e107b2377201dc633007523660b38a1483970dc42ad4049813e11e201dc5dd00761b6c37386e111fe379447d403b807623dc0248a510396177420883df14e6181c6c28c2f11fe23644798547154123661ef83e107b233a432086770cfe26446be887511b20b82674cde30db223aa617c3df009200ec47b8a5114e6181c6c288a711de16642ee88bb082210141f0840f07b219e46928c2f0a6e28546a5855302d20dac6f1809b11d6238c15a88cf1a56120c1e0849511ce006c3fc80cb17ce321a617c8f30bba0f7c024803b11ee294453986071b0a19e44778599114e1aa435583e107b2349435d88bb0c6a1ba4674824506860d2436386c5094a30bc2aa855b0a720fb461c4c2f87be181c6c28049007623dc52888ef0b32177445d81af0136238c2688779185e0dc446780cf1a5612543fc4ce99abe0614208840f082a06e400d809b1a7a233c0178dd294e7229c47785990bba21640b38247142a23cc5398d5e94a301242ee86030bfe216447d8deb114e0bbc6e882ef048e22ec3ea84050db223ac355899119d221d201dc0490bba0f7c1f0803b11de2cec3018d8b10b2294443a86d511fe2cf4676c6e5114d2cf612382ef1439294642c89910dca229c337c2ef0d5500ee1f083d90a9600ec36e86128b7f104420a85be8077012420883df082a181c6c2803b11e6169c2dfc6590a8e15f201dc5dd14a2197432d887511ce19bc01d88cf1706379a01dc1a50b7e026401d466f8a96177447182b5119e16fc3378d2a94a3294433c81a5167a233c2df8a770dc623ac01d823111c526a62818b008077018c247803b13512cf62088413056a238c64988e7072a29b45a9887494a31b5447f499187be0f8420983d9082a19fc33c8d7d15fa23fa1ddc66912f5012641d83bb07be)))) (q (q (q (ReplayFast.packedGroup 6 0x277c36486810d06186c6ef8de69bd703941f14de788120d4c1f48ddd048a0e543bc4de58c9634f26efc12b0266377a6f1c69105c60b8407281ed1bc32c1c1f14ddf978e32e26eec35307d214bc1268b6e9bb317fc2da855e9baf18345e24dd5854a056c1704dd3903a018c40f4dc785d6319a6e0c64905a60b5c29c82fb17e72fcc0ed4da58f361eec26b83d50c3d368629683e9098a1e3a6bec30918f535be2818cbe96ab10245aa4d5f86ca356445f4d53802a006455c87d8991f140c4ef8d59159a14ac340868307320f9c6474bab9756273c1fb8ce49a7b181c35c446d8cce11b2689c373089533b6095852c99cb0e2c4e74c9d812a209a63ac09b121131c66d587790d8530de2208d82985f348435c4bfd986e31c25a5c5a713052ce6154819f0a8e05cc6c64ac38a8e2b0a57ec6930d2a0f8a4e3c4db09ce0f8a378c4c30de1052e58a83b4816b02d44e3413f829604fc03545178a2e1c52577c26d12912b0e0d085829327065c4c94a93806a01aa539c5c9187129a62e3898c94a316ac312858089db111c27784ec94570e242b049eb8b3a166446b49e3883e14aa1c4c38907c527561c389ce93a3150c32b49919322241a4d6c1a113152646480839d156925ae34b865692970e8423744e9924613a441549418212033247fc18511f70bdc14e48f78c4a15fa479c131019923be3d2851091d714c4252851091cf05fc29f896a807700ec4a0432b80760caa00ec03b0039096601d825891c700ec6e3420f8076083a467c03b1b4904ee01d813a84db00ec13648bb80762d2a3cac03b0f290f8e01d83e2914f00ec56140898076022219ac03b0669223e01d89ea90eb00ec5774859807626b212ec03b04b920ee01d89d0863f00ec18f406b807601aa40dc03b12951fe629f860313c905d62d281751aad1f5605d82a483d3151434c81e88e631a343478d7a8e2b110c6c146f597e2180c433464d8d221ae22e0c85b175624122dfc1a901990fa629683e90a5d13b6485882909da137c5fd44ef89de13742758d24893f1a445f886b8882b130c35c44138d0a1cc2208c00b12f105b637d8774800b001439a816c881f0aa44e14405807a071a1f0c39508c90f7e11481b487b3257c14643bb86ae09f216dc29f1ade0a720a8c14106c101a62ee820680c7140c503404984e60a2201dc04900c600ec16087f8807700ec20784150092018c338863b047e1b5447f86e311d6054445382ad00d221d20a8c06305760122031c04919da018c47780490076103c20a81510b8218ec13086dd0daa216447d8d4111fd0546024864d10760b6c0a888f285b701242d385be82a3018c0a888ee8523027c23541518b1e14dc63b89cd10b1018e01d840f082a01242d9863b0dca1b5447f88a70dc623ac11f8063055a0b0443a87f900d30c144bf406380c600ec2078415009216cc31d80690dca05445ae827082a3012420a840f007616cc37288a70dc623ac36e88fb0c7608fc1ec826110b20bbc0a886390ff1069e182896682a306042b28d7514ee124c1c5406783023262024ca5100ce1054207803b009218ec0a881a711d61fe447d823f07be0f8420983d9082a099413088a70dd218e41758d7d15fa2ce20d3c8eb0ff223ec1ef83e107b221640d388a706ba1b6c47f86791a4a026c47182310bce268c47741a790b208fc09882ef06a9054652887f900ce23ec20a840f0076012431d823f11761f5420286e70db2229c47f8679034e21641778151156e0d540968127199a28745078d0b060e21d42f5898d0dfa13243cd87bb0521069e01d840f082a012431d82611076019c47d86d911fe19e437388a714a21fe411f88bb0faa10140d38151156e0d5450e8bc1141e311c1f88b9710ea1bf4387879b0f760a44264878f0bbe302c47742918a46238c26983bb091a0f5425384a511ce233c3618465072a187a0d3c03b081e1054024863b04c21b9c52887f900ce23ec47b89cd058a354c1ec83df07c21054207803b0dce229c1758d7d139a18ec130883b0822104c0d388e70cd20a4416d809f0526127c237848319c9127e3298aec85b7104c20881770cd211e415286550ca60b6c4f142918cd210442098291052e2bb43298478834f09fc37388a705d6098441d86d911fe19e411f84150862127c4678c0b11de069c35288f2834f104420785930a9e14dc32481a70372006c4b783c0834f1bd40478b2301961a9c0d38a148deb22ec3ea86f50e29127e017859d037206146af88f3072a0ecc1b5837118ea23ba0a8c40f08262adc1aa84c3024a14ca033c0490076103c20a863b0dc21b4436f88eb11fe229c11f83df07c20f64033888f05fe34944bf8dd280cf012401d840f082a18ec37086df11d6229c11f8a510ff204c41a982f70d220b8c01d8067145a1ae205ec66914d1012640d88fb0dbe206c47d849f13aa05445288875132223ac20884130da223fc05e86530c9619dc34889df111e239c02489f0817b00ec43a899111d61fe409883530da223fc1ef83e107b21ae4261852d0a6201fc69288eb0a06239c43a841100ce104c27788e31456128405e84709457162445d87d5080a16a42da85c311e623bc41d8537128e32741678a370d7a32146994991860a1b4447f415191f61b4447f88eb068200ec1ef806700c60f841ec8991111e0bfc692817704fa026c15582a90ff2) (ReplayFast.packedGroup 6 0x11b6144846d051533b62838cec82970d4c298822102952cbe1828e311ca2140c6ee8e3d127e35bc3648133072a08ac5974e4d89961de43644e3f82660d4c03f85309c7b0c142818c8f1ade1b244ff8571051104864d381209c770af44e1446d9c62113431f846d0d8a1c7411587129c63103420586c89c5b0dc42cb8e3a9c2322b45ec88950d2238fa090c1211c15264e182859315a2264a595c595072a2caa64fcc9f0d8d169e32c85a681cf0b8407382e49567361c5598bc29bbf151c4c34ddd8a060c1463e86410c7e1a043418289127e1194364852f045615c46afc61f0ef21eec20d86fc8ceb39145ec889c8903219c175884e824302640908e0c88db10c421a80b081cf046407341218242120404a881d08da140c40f865b0dba20a41608675153a16cc40b84b3104511b604a846d060a048436e8aa5105132de0c585930af225d41c98cb69407062c501412182423832648c18b1b712eae10e82210933322c144414b80fe2542090c481018611b41828095104e202c40e8121105213345198aa51c8a207c71684fb101a2094504881714d6377a090c095103a202c2368121103e140c6af4121890211b404a880b103a209c40a83050186117c71688251756208c2cc812109f6141c504881706e238c40a5880d1b7212644084121904e16644128815060a31f44ff86770c7e1a141458811013e113409084c3102e34f4718880c97570254061846d1016209c40e845f1c5a20941828c83102e16746488507029636e44088691175638f44064c91902a32426afc3051abe1b1c6c389ff0d9218fc34086830512061c6ee844c99230c1472886c9081a38423a7c5370b1613fc4d8837106ee32443628e0f0c2e1d3c724c1331c6f092c1a94c918d021af46484e358d3e28543a785dd0bd21ae43c084c31ba214b2708c3050d8e27fc36486770c7e1a0434182891bee08ac261852b0a5a112c1f38dd10f01344e0b48e3695ab06e45ee80308297061c0a58c311a2528261ce8ad5013e2822689c40b030e344c0a5c5270a4a0d4c12681a90295344e7288d631c6a1c3c1458c850c8e344a6f3c125049a0d4a6eec4cb0ef12c7e38c80b094131994147828b030a19044ff86c509f6185458f412195aa2704504812088db11b4677c095101d320e1ce86650b4614fc7208dd88e9f28544d883770e9e17c2245c6c70d9218fc34086830c3637740958e488903025441080951026122c2488481012a11b4407880b102a207c40b83050a06320c49f8d5913be27fc36486810d06379c144448b812a122c41044998d222a0c69e448b812a204c04a880b012a11b424c848b0dba203c4148cef103d37460958dd0893302542368499104e030c407881d10520c142668dfb1c8a207c4068489102e16747088a6b104a377e63088228933025441380951c9a0c142368e4f08be12641d28ddf1039393e04a8e4f103d394600a8017051d393e2448e4d01861f1440c8815102e16744c98489102e16747268e3d101a03544e64e3d904a199440e8815060a294c718881110461a446fb853f0986261c2178e3d08953936236880e9bcf061c59781331bcd2c3e32c85a1161d38ee4d88e3a9bbf377c647416d82da0e62089c113067d392e33b86c49c9304cc37e8cb916b614ac723c3e7089538d66b18c590e1e1be471a871b000602c2722c2471999390e1f8855a9c7f37dc2618e3e9c8305542c14e3f959a38f61b589ce95a3062c2c98d87178625145684993860a062c51b8d871786251c13a810b0c3602c438c871d13261bb2587c53f0b0605545874e1780f6385a718c37102ce317453585570996131431e89451c621b1271dc3710ab629ac2ab83f1098a18f429c89450ef61b14115873b032138e630a81850b01323e22f8d5f1ade277c20483990d021a0c647876f09961e3a597cc7d13fe1b243408a35081a2cba71bc37b0aad38d66188b230dd938ce430837110a938c60c387789c5f192435f8574882b10542964ddf8a0637bc6ac89ff146e377c43b4e2d8b260c147084e2b860a0bfc4354e11831628dc5e18947128a15dc13a89ff002a103430d83650a0e02c438c871d190a264e389824d17b911b653d8e1108d90fd61fa82b3132538a615989c29c4f16441ca82909c4b16441ca85030521388e01c82b30b7a264a710c4fb05ee1b1a2d3c5a70ce923fe32e829f030a2902148c29111fd387e217846488db11b47054e1d83a605826e9c10908cd23ee68881b8888b12f4222446d91f60aac04a8099104a38746e9809f08d9387605c846c8243048417148fb9c1623ec7064e1b8a6e163c63b4dff870e16d41de48fb9c0a0aac6ff8095101602542b38d53103e140c50388fb1add37fe3348dfe9c33140c2334e1780fe14ba5e9c4ff17a5097e3d9862082e305c40e3825384a6097c0354dfb8a0637ea70ac6ed0e72063a709c09510493846159893891ff119431f86430d8e23fc2bb4e0f8d8a352c30b8b449c1b02544094e0b812a2082704c0991079381e04a881c9c0b025450f4e03812a20a2700c095103d23ee04f8095055609f44128ddf02aa23ea6ffc0b9169a32226fdcc19099a37ea6fec34d069e093423b4dfb954a0d142964df99a2206ea1b3c36506ce22fc28184649bef17fc35c4df580c621726f9c07508ed37c61ca88169bdf005400c846a9bbf10241b284310a06)) (q (ReplayFast.packedGroup 6 0x209206fc36d02622f341a781210152053c34f80df0986203469e8691198e307206fc1310a6233b471f8bd31c620d3c06f86c5029629944a540df986218fc72389f281530f4c2fc84c30152037c089886509960db40988bcd0ab2236c36389df0c562452398c0b314e118ae27d89671c920ba431587311135044e33b8685160e1ae444d8d2101ca24e46a282e5055208d419f811300be012c6d7455990ca130c4c3892706e2156436389df09f624544b382e911361a44398c585185d15664c389270cee18f435c85dd0ab1037e0be8d3d167e1cc2054c3d30bf2130c4c384cb06da04c45e681a5069e38c41a980a9198e392417481fd0486037c27d85070a063784362874f1c5a2d123a7c5c70b9e1d3c3c2c55906f625e406740df8d8e1e1431e80de998f04c41a98e310986132c5e681a5198d02a61b6813106a638c41a783d30bf2130c4c384c509962f340d28da11c920ba40fe82430152141c6f08de51c5b0da406f4de58d8a140c28384fb1c6226342e385cf0e9e0dc42cb85529bc318f406f8cb8815338c42618987098a132c36486c70cee18f43408b070d7217d406f8779015238d444b40df86c6156446140a98d8e1a0433b86c91c62131426581310ef226345ad8e3501f61c9c1f180a101be03940878d4505ca027c0548235067e056c48882a90cd20a8a6d0c13106a638c41a784cb09862f34663cbcf0d8e1b14283822112a2310e50680ce979f1a7c33b89f31a7a214a2fcc36d0bf204c45e68b319c7e04c42988ced17a6252e7188c3117a2252a2fcc36d02622f341e985310832105c296850309f6358c6768e31034a1a7c1a78a6b06a630c411f8d6d05d2090c5ab8cb90b8e1b1430a85f90e9f244444b86910b0a37822fcc5ff0b6e18ea1e9c36d02621a7c09083d3108e20e43e38835069e0d4c5e98b31106e331c26184cb188613ec2838503107e2f3c7248a0d105a17e40668d3d1086027c329874f004221125e7c8350f8e20e434f8bcf1adb27cc5eb8950998f20dc1a9823f17a620d43e3883919da14c471f841712960f9c1f5844b0c7e190c36285590c2a210c2ff85b50c752cc61b6813107a62f4c1a9834f106a1f1c41c8121074a128459884c30996310c27d85070a0620fc6638e49179f0ba41218831179e2632663c353106a1f1c41c869f105a27cc69e8de50d8a194c110847312a2027c50680cc9887132c2618847106a1f1c41c86c90d8e088433b86810ef237dc71a884296630d4c41a87c710721a7c296853109f6140c20c883f16620ba4121883116ae2f3e34885850b8e2c1c5c54b3199da052c36289f38d0a1a0434182f50ebe1e02315c503122a231c32886770d8a383c30a862b12591e165e5852f0d8e107c3408da10f09252e20f87850f061e3c386868118851c5612389f887a70db40988bcb179a1a7c090896706a6091c122824d13e6130c2658bcf198e13ec28385030e261bf43ad8a9705ea17e42818131179a1a7c362861512960f4c4638865122a383c69e892d0ca218ae2d48b0287a71b140988bcb0a0e01743dc870d0f5218ac1e987148c571b140988bcb0a0e1c4c39286f90e36140c5e98b451c1e173c62a80db166209cc315494b91b622e44f588d7168a17242e785548bf337dc2fc86510ca6192c347894b0b6a13e44b68d7e9297128442a88d318c2252a663cbcb0d3e14bc20f87850f061d5c3868b8d05e92f3e593836c952f130c33b86811a7a214c5ad49f382620d4c126824517962f3467685310e1a1e0c5938bcf083d1c56461861f0be22852315c0b3019108de11b862a8d6b17d454b458589c21c521bcc6b501d10db636e81210ffe20141bc87e906da0c1454387ec86db1fa43e187f30fee0db426189871002323c49c8803055216ac0cc85470fda2cbc71687fd13e61fd21b6c7c30fe61fdc34f8e3f089a0db4323863f0862200436386c50ffa29ac3a786150fea200c2c28185033e0a243f64c8f8d3e28543a785dd1ada1b1a4c3c5ff030216dc663437982420de417b830505fe1fb43f7869105c2351473b848b889a10bc21887fd0cd2057c4c34379834a04843ff88050f861fcc3fb869f06f2130c73c8801169e1fd42458803191e16a42a387fd0cca0e7456182c51c8209f273cc7ff0bfe37dc4d1817b0a86194c33b868f058a29fc6ec89df09420e845b287fc86f32d1c3e187f30fee1a7c71f8453089a18fc32186c506da20042cc8a6b09160ddc2aa8c510b921de21b6c44d0c7e1b1c229836b19da1f0c3f987f70a96273c4018e0f1a960db41bc8b989cef130c35c87e70bea18146f5448b8e9e122a4f1c6fd168a1e2c4f14e75845215d2382c60b0d7100ce2298531019e01e45e883ad083e00cc382878a9ce713c42708b769617342c5854e719a220332737c3f10b9239b62648c489cd718643bd4e698046033a733c433086a036a6d7c4e11b5d39961bb84529cc715042af4e6189e2184435c4e5f8c2e064272ec6911a79396e0a586c49cb318fc3408be0996b033c65a83529caf1a0c27f86c69c870fb47214cd5992a33522dcc5b913f5394e1268e5299ab33546714e55992a342c5858ce29ca709146254121824229ea727c02d12bd38f61158cb8939716ac4e5438d871a32ea6eec095101932f61778c18939714fc4e54a198b162862236c3051ca238fc676846c965f0c142818b2f1979) (ReplayFast.packedGroup 6 0x37c1548e0e9bf70c241838305099a19e46fd8b4314e22c8c5c88c689b37366c0674e0f909a00744074db1889206c26cdc1af12fd32f634f83410d76048465e8e0e985f00743f7467185de0bac6d0444982c609f20d8c6bb0682111c2ac8c2f0ce206c415f82ad08920c1444141b18d760d0422385590ce206c46cbc939109106c635d8341088e156461786710362365c4e688669b2f2c246cb8a5283631aec1a084470ab230bc3388121100e06c46cbc2f7060a220c32e8b4d969a0a7a634c0151b2d2d261778a9f1272037a338c6bb0682111c71a86bb0682111c61786711692133433c8c691a02140c18282f71b362734416885d109a196c52e4d9b9a02140c098830505ee273442e884d0cb60a8404f8d2710aa00bc0664d278cb6121c54e4b49860a0ab433682ff11360bdc26686791692358c4388d2715da2134634c2ef0d592d2626681310a622f4c182887310de1f2c184830716922134182887310de1f2c0988309060e1aec6cd8d930b66302a5a4cdb107d631a2338c6bb0682111c71a86bb0682111c617866d12ce2f3c175889b0ce209f40bd86f51272037c0988bcf0cf22d24363850708162d0c4bf82451b3605dc3e44b4982ee214a37ac823003a2182338c6bb0682111c617866d12ce0bac44d8bcf057e037c35d8341088e30bc336896705d6226c5e7867110a6007440a4671899a04c429886bb0682111c6178bcd0cda19e44b382eb11361b1c283840b179e25fc11f824d048a2d246cd8671179a105c22386f5156200744114ab183062ac237ac6f510c12d2633c83eb04611bd63868783083e0e9413d85431619112661786710ab20ab444188491c6a04c40908bd31c8e2c245a484c3183a19d45a18c051052219c26582730d0a23e43f188c912fe08fc122844912521bd40c189af81e60862224c713131a1c9429c8c550c92036c22489af05b12d26139868502622f4c47c87e30a6233b44bf8247049a09144338b49181624a25a4c70d0f062c8c535841f079a2d22723c55903612ac6301896d0c76084c0f18ab0836320a400e81310362219a71ece3d0fcd38d62ac8e35185d38f61778785153d38d609088070fce306417782eb0fd600745844e119c222192716c01d105137966f287ea997b32f44034e11803a209a382c6c708161c12707c7eb1b8e37963f7801d0fcd378e017859d0375378606f88309b43209c432801d1135366e266867917a634844c68d6d8bbe1aa2690c5e50d51331e532841e991f1e143f34c2f8ab21ba25e7c2ef12cd2cc61f58530952f1f9c4e5c7ef130f0bbc3c2c01d0fd51c166768e5a8ab31b74000436d89e21c12000c00106da1f6c46088e90d3e15643c2887b060a252e4a5812d024e261c36286c7173a08ac30c82890c8e2f824c3c6410c7e39641448bc71c7a1b224a5c87b060a1f6c46088e90d3e0d4c121824b019e03240538a89173a002c63e863f089d1e1654388410f0a2f6417b88951bc620823c2c91f0fb62304474869f1082091c1a9812d024e1d3c3c2802f173a39643628d4b0c2a127c48e85890f7e3844333853f18c615f23c2c841123e06cc0dd81850b121efc2ce8593123a3844333853f18c6160a3a7c6c70e6318fc340868309ab1354546455980020db43ed869f10be156443d83050c57082c44a8685180a36e436286c7045618ac38dc12d173918ae3ed80cf0bf328345ce45598002217c105889505fe000442f820b112a1a1435988411042247c1b681210fb61a7c36286c707a60d4c092812d024e03a427084f107c6127c2c487bf0a8225b224fcc5117390f4e34286c710be1acc42087db0d3e09341228ba11739082e00e88208363091c1a9414b82ae2d7a000c6dd0001044e7188d6c81bf202c00e882c8153033c005845280d308844a8400181520db40988bcd0002037c26584c3060e0c2417f82f702622f2c03483430496091c067800702961a4417086b903a61774105406989860bfc17b813102262d0c067806f00d2052e0a58e2a822704c41aa8bcb098a132c261830706120bfc17b80cf1852001c0348e2b02a6044c0a5ca871061044e0678bcb18ba29940118b98800f001c66040698d220b8435c81d300d1037e1b680a902622f342988d9b0225000605482ff0296130c000889b1cba2192000c0a905fe0db40988bcd060e0c2434f8bcb01be06c400080b380ee033a000c69f06da04c405482ff06120c1c5e6814b09862f2c06f81b109960c141aa82f5179e1d643af876b0e362edc06480cf16b600ac68880010a0602cc04784350c92113c29c837e83631c4c4a8875b05ea0d5206fc0a905fe052c261836d01be09340148cdf0376054c2cc849e81bf0db4098814b0d3e02a417f8bcd06120c1c5e587130eb60bd41aa86fd152e2dc438d84c509960c1406480cf1852299406f81b1004614bc5cc85030a7229bc0598449029f023c324414b86da04c45e680a90d3e04c429685030a622c8c18482ff060a044c03c807f019a0d5405982f50eae1c62089c1310a5a140c5e58b2306120c145b8871b0e61037e37e878b12a200bc20f40a98152209c1b6813117a60d4c7188bcd069e02a406f81fd0486092c12388151016044c26189871046323c0a586810a721b1c2aa85070b2e1e120a5c4cb168a3932089c80b102a38c40988ced0a5a14c45988a6b0832208c65c89cb1c1e))) (q (q (ReplayFast.packedGroup 6 0xaa40ad829c9d1724e44234c8b9916293a744cab9019a00bc0148b549d0f0d145324d159132225c68a888a9d0b03fc5cb86410515041e083810513fe0a2a741ce310fbe22643428b8b0d8d395673f8b1297170d3c1a6807b17152c2e1218b0a87eb00e41fa41cb8b2e072a003c013000d26b633389ac9baf05e46eb49e39866278a585c2ef1615367e1778e548e6319e43984d5f881a357a1fac09907e933763338cdc92e306946cf406f855625c2003c06f000d34161b48d049673199c59c4139834a04e2740c2ab04f9280e2c78a0296ab00645aa48e78b3e239a4b5c66312d51fe62cf87f88477150c11d49dd8cc62772561c667158536163038d849b1717fc6c54e7f8556273273ec667125939ee34882ab05c239e60ab827c817702ec0354e77990a0a2a4a9c01b01951ede33c86c50002148c4a9834d04421eda4a9cab70992134433c8aa50d8a0d341a7850b04422c2c4a94e6f97422e7c6144e6d86aa04b4667494f857a02544a7880c9cd7069464782b31cbb002413e4e5b881e225a26ac63f09a939665ce874e940b28143634b7996f20332726cbcf113137ce0098df29c8f30444028c11193938f670188069a4313446904a3d8cd228f26f5c2ef1c7a025413e8d9582ee20325ebc3050cf228741a78bd71b29044e09381129b631c144004d9b8d1a1a3c6924d95825a25426c3c16512b91c466238bc10e221c3a6abc22b0ef1350e40f801d10b93046371800097c3091c52a8c47190e032a5e7c825003a218a5c5c10308ed2e260938c10965f0d8c1b485529613206c07c4a8d99de1fb252bcd1f1b2a2fea3d8c3050cf200042918bc1069e311c09386fd0f4a31bc6c387b1178528165e0834f020637f24fdc9a3124916be0c085b701860e940cb8d568337170c13685af033607222d7c5c304da16bc03549f38cd229724f0c2ef1c211af664e8804852318f435e829093b310941c5499780a204da4b8c669017226ca35ec6bd0ae5252e2188be0919f170c4cb457b9046205440f8371056a0e54284850b0bca28142bd4705812a208a33ac4d10f1d18ae1b283690ae5156621883e0846708cc517448b82e6211a1e9c5370b1e2daa034c66714ad00260b981771059000600483410d7604843ff806907a6111c24589210ab2058c000884111821f6c474827d0552252c43d448b87a601a400486bb068204843ff88c10fb623a41778449956e13442648ccd069e090c0938b0a87a700240008841060a2a1c43d40698012000442086bb068204843ff87db10be0f4c03486b30c5621ea034c0090d760d04000884110be04843ff83d30fb623a433c86c5091622541758bb5069a0d3c03d806887a70c14359887a822704b4387400182260d0435d8009088e19d41e98e4514a6248444a882100021a440b3844912350f4e1a086bb0242002433a891f0ffe044c0d2844710be1c14490800102c6208410589cd112a0b141e981af06a6049409c470586821aec09080090ffe044c33c88210d8a007444a82eb156e2ed45e08c471cde1aaa33ac0090cea1c146a147bd9b722e243624705848e044c66646758012350c1a086bb024200243ff8113104219e442f867502c6007458482eb0f7919d635d8341088e044c2ac87050cea002442f86bb0682111c2ac89210e0a2c2417581210ffe044c33c81770f7b2adc35584d10992177417588c10fb623a41a68bb51782311c11f898d0426177c0af897112351c161a086bb0012044c22385591242391424545bf82f627ea245c009104211b600e885e836316fc147411383621aec1a0800905fe2254184830702421ffc236885f022605940b38691123637dc2618be716461ef2236c00905fe082c44a41b180121aec1a084470ab20bfc44a81210ffe208400e811392420c2418389ed10be2adc6238d0b09a239b2004c1b1179e0024236848b02622f34098834f1c621c145db81128e0b04c44b381f906a5044e0988353019e283438284cb13e61b1c28381128e0b2a34382448b836200246cd846d86821aec0908009179e201c24581b10fd21f9c3f9816312720aa43f68b2f0ffa11b426188cf0fde1a143638527069e0ba43f58b3f13b234f2467c6910d7218142fa83e30b0a03944f082e3046a0b92236c44d0c8e11b2245c3410d7604845e781b10fce233c24587ee919f0d0435d812103622f3c40380090fce1a145c68a530d8e1b143f588cf0986149c69e83530d1a1a3c11f88e31175233e5a387f70fe61f0c0b18e3f08a611341b58011086a375c376895d10021c3c1bb8e6a8917201c34888cf0fd6059c40084499bee03c4562803a835f03dc270803b11c6079c10b4009979e06c435d834102420bfc22480090fde38ac3e682a9035e20c2004c6bb03622f3c224830505ee122c0988db11bf635143488b8b0552033c0048e4709861ae4407860515d637aa5c5c69102620bdc0d880cf0012391c26186b91016181457580e51715391e09880329bf7220c15488489b631aec0d88bcf05ee0c14224848b02622f340d7c131179604c47348309060e0bfc5328b43019e1c3c0d7875706aa2e640b382f489170d0409088070fda1a4415482e10fd2122c2618df71a7a20040b387ea997b191c2254bcf899a19e40d88cbd02622f346d88bcf0e0a366e0988d9a9b6336c465e8c1905de0c1417f8dfb1c6a20c41548e2a9c6b) (ReplayFast.packedGroup 6 0xaa42d7448b9292122a4f0ca0f156e342c1f8877c8917034c245889b108e02144138bd910ca180c0c185430b7e158c1c586371499270e2a18c24930717ac2f187808917034c499848b108e0b1c7228da08917122c4a4c0d317051e9e34c87a68917034c46d88ed12660bdc1638847005e02144f08da1048e122c0bd8543122a2c3433485891812032a245c0d311ea236c4768085060e00bc463817b0a862c342c48be0810b034c042800119e5021606989271306226c24581a501a624cc17588f50fc223b404288811a822ed45eb408593860aa4069893311da0bac0d282ff11ea1f840618bb5069e0d34096823f1a9a24b40428d031291353633c8d4116c3352c4a849c38552034c49988ed05d6069417f88f50fc2030c5da834f069a04b46c686791a8235244a8448b81a6211c0698cf301a6260c44d82ff124e24cc47688db005e166c175852311ea1f844638af30916270c22f8d4d024e04b433c8aa50d8a14343cf87a10ee21c4c1cd861916c21bda6a6c2eb069d270e47680d311b624cc175859b06e2111c01782ff018612745528ab709f6130c4e181250a66105c1db49c385d6270a245caf30cf21aac6a585e50bbe1e3c089834e810b0aa40d28d4d033e16ac05d848b010936364968d8d033e262a4c1c0d31306249a679c9091707026c4134b6186de0eca54dce1b1c21108638687830841260e49987ab9a8238422d3cc111215034e069847f98220afe3d5890a81a7034c15f847e8b4318042ae447f8dc62a6c06988ed08fe391c061898316c210fc32d8cf50742168429f85a70cae1a6434d838904f615825b0c983073e2e0c32c85a10a7e15f4720862d16c12e0e6798dc5170619e44ef8e9a99e7327c1828309060e20bc438886f0f9621e443d887f026233ca4c1c5b3130511fe3718a9b08fe23b2723c89b05d60bfc7234c938d36195a23fce7d0cf2324c23f8e9a97072354487887b17062472691c69b071133ce28183950b2a2a9c2978d23083210746794e7d88fe0e36061838c8ea3036c3938750896b02ac25a4cd98136203254dc0d3057e2a6a4e1c2ff069d0afe15f89c295371b8c06988ed1536304448185b312ce0bbc605885a95370bdc1828c1111a2240c41e8877005e2a6c0988cd89b2b0bbc4264d4f9cfa216a67dcd9d14ae36145264c9f8cf22e424b1c685193e27c2069c0d31d261eae04d882881a7034c6a78e92896b33ec52740d381a60bac44d84b505de2d2415f80de896b3a4c47684b512c61b8c04d847f087e203c40b8b69005e0c1433c86c709f633643d549638cf21b8c47fcc931d3512d60698e9305de2d7c04d8d94871b19741568b5f02aa262a069c0d3096a1b8c47689db108204c44178305069d034e749838d12c612d474988ff1696034c74cc09b101523fe47686e3055a3a7474d88ff138b0bdc4b344b591da3a4c25a86e3138a0c14723c9671d39324e4e28e951d392d9621b84669697026c41244b5896a3a4c1c6c6bb0dc611fc1c68b4b074112d625a8e930cba23b406182ad0136262c0d08824896b23b474980c30ace0e8425a8cf516ca21c4469830501562f0a5b2c8ed1d362e0c4e244b59d26258c749856707421aec25a86e3071912d64768e930b1e1b8c74c8e9b1d3a259c74f83671c8d0e3623f843f19262d941ed84b507193a7e00b8a409d3b026c4104e9b8136207a74cc40d11ca348c4744e9391da1b8c608890b120a19e4749885b14da21dc481890b0cf23a4c42d881d034e0bac74bc01d11213a5618289de9d270bbc4de4e398156322c71c828e9d07224473ec01d1039368e2a08da296ff0c1c5bf4e6b8ca61a6434d838908b92fce123824d17e5393e0138e4e9c8f165472384cf156d391e1ca8d23154e185c54c8cce9b93238c35c48ed91da02647238e0711d9363632e8e7c9a8f0fc42e648ed9c8e26823c2c3410d76199c04a880b0b56067c59c8173010a0caa1fac7851c06268c3c286790002148c6a38d8d11da1f741fa88969b1b1aec1a08d411b92199c04a880d0a8e06840bb8d8c9b93226417f82eb175e3a0a6a3c7051a82384c04a8dc910191e163e187f70fe6200c40386670f0a1fa42d5819f00d2047417b826d03921edc0be82ef0fd51e160008e930fce19e43fb87c30a4635043f5801d0fde0fd617f82eb14090a463c28e031c8e1e146a380010522268c1fa457b8b6e16fa1face470002159c6a58b9113ee01bc1d18d5307ea25942c88095103e15ec2ac42918ace19e4424806f0746245c1fa88dd0b220e5414843f5892a170c1fa4d479a8e37ac7014d478b2639ac74a8b91178200042918b5d012a203441482471c8a2a4435582f7061237cc2ee80bd037606e440f8163030a0a7c6a38afa9cd739ac74ac6791c0539ae3828b910b2600042918537003228147018e8102c626c41bb8ab71a32132473540198032005c2bb4e6b9782164c17b8309017a3a040b189b106c61e3c6a9870f049a0d5403a81ba8f0b201c3c28e95100239ac54bc2eb152d3a563c289c30fd139ae3f486790fe61fdc3e186ab0f6e179c17f8e6b0fdd1e163f3878513970bac4e547858cf21f9c3fb87c30002148c50287851d27268c400478585fe1fbc70d87849d2317942a94105820a02346344e8f855201a2208c0c901960b2c6b2812d0821353615486671a993a363488e8d05c1267e154899e9d1b)) (q (ReplayFast.packedGroup 6 0xe2e1fd838a849f2ea41e381430f0a093c424848f10ce1f8c46488f9010a3184497899307ea220a247c785049e21241238a210699093e476824f0fa219e455b8b91091d1f4612787d1078d093e476878516c2148c405882d049e0bfc00e883091db2d842918997078e2d843c288ed0fa30c143e848ed8a4620e4476830512ca20ba3e8c3f519dd123e26884c90cf2050c2a58b610a4628143e886c5091e283a4cbc679172223b24b2c2ab17051e161e3814312ca1e144cb88668f0b25943c281a516c2148c1274997857a2d72127c679049d25964b2878516c20d341258243069e1f8c46488f90a4611dc3988b9692cb1e1433c8b9116c2148c476c679156e1324268834d069e342c1258243172e04dc23b872b119f1f443c74785860a0f1c67781a505660c145c143c796c20f1c36f874b952e201a1e3cba90fee1fcc3e18b610a46201c54687e702860bfc18287ef0fda00743f583c7081e1fa2396c38514e50f1e12383070612201c3fb87f302862d842918a91141e2adc6f985dd0992260c1e385098b1216fa1e3c7f30f8606ec0b181650df610d44e1414382862aca148c4290b8618ea0a1cdb116c21b7c28488ed0522050c3c28b611c061d2c04282ef05d60f1c2cb89651bc20bbc46743c78e960bac1778523078e1cb44b28de1119f00e42e182bd012a272440643c7810a0bac1778537132e37844b284950b8600e446783c707260dac2bb89b1030a058c15e81cc932f0dc415a86a708a51d2e70185230cf239447188aa50d8a1d2c1a647b78c7a32e41bb85e90aa51426476829119de1e120a1cb610f0a1b7c6778e03010a16647188e511396148c3db8aa509f61cb44b2849502860d8c4628b2f14121a9c56688be8287148c04285990f6e38c472889cb1c8a0bac3968965092a19e43628aa509f634844cb8e4d1412142440f8893028607a44e38ae88a13148c04285990f6e38c472889cb0e5a259455284fb0cf21b1469084310a1614242ef85390c321aa46898649098632145748de70e1d265e24a84fb0a462034431814314122ba442e84db09ce14242e38d7e8e5b19e43628d21154a0dc450584510e5a30c43538b2e8e5b1b145c585099c62142428586f718721de4396899706a5272e042899306ca2d4a3dbce511c622f041a78e851bf91e165b087850dbe201c3e187f30fee1f9c4e587b6971727cc02b8778930f05f459f478596c21b7c3fb87c316c2148c40386791c8a28143f587e705d630ba148cba905211d2e1108b8a849f1b141a6834f044201ec5cb824f0e9604da148c98704fe0aac148827f07ea0aac3c24987900e1fdc3f987c311da2d8429189870fde0bac546c679140a1eda4c3c8010fce201c4c38a8c91db23b45d4c6df16c12e0e14887858f0a384a5b0c6bb0682048400087fa87eb0aac14883f4951b356c64748ed860a23b4482887d10020aac14883f50f0a24924f9cb910f1e2ea463848ed860a23b45468a2105de27ca559ce070ff5288618282f7100e242c44182ab05220fd451048ed860a2a3447689f393e61fec54ece7f10b527ce18289f305560a441fa8a9b855639724f9c2ff1bc923b618289f31ab623b44df888291db0c1417b88ed05560fd46a08a21925e3a3c42449f3937e242a47fc2ab017923b614882ab1ab51eae144828b031a2a22042c0d31706034c48480850cbb1b7c00045a78b4e24b2247c5c9176102160698b83010911262688bb0810b1124069893301a619c404285b50cf211fe2df85dd0d55112606989090002034c4848085124e24cc22484830cba123c440882708fe211c6a088651c2205f444d8b3f0f5624b4332839d159e28846bd47ab85d623b433c80d311ea1f8450e834f176a04b45b0448f8cba021422f80d3124e169c496848f0a46034c7228e1111360bac2c7853711da311c5e0834d176a02141d280d30fc223d437e87a505d619e438b8aa50c2e14345f984b105a9197604280d3124e0bdc17f8305113622042d3892d0cba211c15489f28cbb034c54d45a7873a16a4561444981a624cc22480d311da220448a80ab1a8238444f8889a8893034c224848f908e0aa47454449889211fe0698e451c22226c175847e890f1544628447f81a623b433c88f50fc2231c6238bc1176a1bf435684c909a234643c0444981a60bfc3d5889a81a7276c069438d8cba262a069c6dd01a50e0e22e81a787060f8a069c47f010a034c47680c3090e0e340d38cf5073a10fc32d848f0892202a247c09b034d11264078825060a2aca0d3c1a705d6226c1778c111a9d069e476808501a6121c371838d1822240c0d3887687870fa469f852e81a7021447680d3091e1b8c1c683c31242245c44180ab060a0a2c3208e94878719e447f438d8cba0ab454e4087870e0f0c04383bc81a7169c33c838d1822240443b86e31d2a034a1c6c38d11d902165f08449010a000448440858dbe0212604c32d10e92f862248b8297af13ec04f8dda8baf175c17247b19d3220f2224c6dd0109034e6088902810b034c04287b108922194245c5b718151126069848b110233cc49988ed060a19c447a87e1118e1122539c6010ac925265078ab707e2129453947b1810a034c2458881108e25244328cf311da24cc33888f50fc21ec4630892c9293034c423848b11020c1472289328b5f131c4c1448b81a6021424588db11da) (q (ReplayFast.packedGroup 6 0x27bc04282570002148c02180e1012623e446487e31252219c05d884904da03ac0778731150e220c1828c7d17420304035821b173a04b471b40c1973e148c46488f90e621f8c036842d01162e7401b85d711ba17a46d940bb810a00042918599048e059c0dd802901760d4c39881270e9e127c36240bb810a091c2cc8167037600a40da82cf06120c1c1a287b716e20c145bf895d019214dc21a814e8127038406c8257010a0004223867905de28b40758a090852024c416800904da170c05d884d060a31f436284fb0c2a14cc1488d3b12c102ee154819a81270214000825705de282421483a50cf2218469088530f92148c5f38093154a1b1447684fb17422e7c30a88630a6625cc241884d10ba175c5aa84b4812719e45c8834513ee032421a8b230992024a021c0010a46030447c88c90fc6010c3988db5093a0bdc3638ba10176139c07c81251036033c10d85f88177347c5fd82e509b62722021c25713de09c406087e3119223e400085230682030c07980f70e6202ec4248173052e0f94212804301f60bdc36286c70c2a2e845cf82dd05ca08d4035832d1106175c309cc1b1739175e362861b0456186414780ab13e503ee42481730002148c46488f90e621f8c16f81eb00d609f407d8dfb060a31f436284fb0246027c064828f025a265a14bcdb50d76295c71087ac817703046da80850002148c46488f90e6227bc433825712521664123816717ce31745378377052e010c05d82f70d8a1b1c6288e6e817727bc43382571252059c0428599048e06d40c28c5d034a232447c80010a4619b41a080c3136e0b7c0f5815704fa0b14152809f0176032448b834512961d3a14bc7e3119223e45fd8a5709460bdc3c783530d8a3144089427184e2100430940c193de095c06085dd15be130c1388613080203e4000814705de127440d883b03d608e43288161052e0022138c6990bad030617789ef010a09c4416867904ae00040608a091b6a127417b86c50c2a0a4404480f909b6139c6bf40c185de27bc0428271105a19e412b80010d760d0406180f301ee36d406082f7154a1b1427d86150f5a10941fd853314120a442e1896104da0cb44264961890621744e3801b12c128264308e3310aa114c2cb86a71ac9271e24183c110ba0e4c25a42dd8ca20b7413e8161038206fc31d47ad80960f8c030805f0f5a0cfc327844314c103066da8009105a00046ce82df07c607ac212804300d609f471a82a9060a31f427d85330246027c060828b0906191c504427185de1f240008db5052e09c424e82f711da218c2a38d1d1036271c07c449d9b6a367416f83e303d6139c5844297810a095c17788610b321f2433c816302b205540ab8a6f05ca0b7c719864b05ee1b1447686151552218a138c0f701e60bbc6da808517ce095c4308599059e1f2433c8b91000219b435d84470682030c14b82f7154a1b1447684fb0c2a218c2a38d1d04e2017c2168043067e14cc6bf89730f5a110c24e427185ee0694025806b04e21094196863b109a16a46548a099c66113a14bc0f305de36d40d287c90cf202143368341018636744db82df05c60f8c0ad815f03d6010c13e806b058a0a9404f80bb023e032442e834515721b1447683930c2a0a5c4314093810a166416786791a420004291830913ee024c0a749ef803a27ba247c55113ee2a9424786c4940b11446828cf70aa527de0428be70b320b3c1828309060e0d1406489cb18d127be22380c30139276603b895081272e4432286430a7214dc682809313e5123e628848e93972edc64342978c960b7413e858702460a5c16249c9846a2c22476c6790d8a2a946a58617091f19e45c880010a462f9c5d087131cde1e8426889591771095e32e825711da264c2db848e9327302c24048ed80021aec22388ed05de264c0c180df0b6e098456e8ab1085227624c9cb4905de19e4416880d0552383c2db818118fa368c27d85430b7e299c2b086010d520dac6bf84c3089e10bc6c148ed8002111c4148849081e16dc0c08883060a150c2df8b0d0ac2362c1b9836b09b60394260844e84af021432e80010a4623b412b82ef048e23e446487e3132623742ce802f1d0e06e41a98127025a1cc436286c7132f08ac5ce4993905216d41b988571b16136c0728d9d05ee13042a1817b1ad50dce32884f91a3d095e12b88ed0cba219c406867906e616d44c985dd0c0217cc3548d7f0986367417b86c709f6150c0bd8d830ac2110c1b589a510b9264e1b988578b6a16fa1b9c2570cba219c33c880d11da111c42a8e870d8e0dcc27d85dd0c0217cc3548d7f0986360c32a817b0c662c321b9c17b04ae197443386790d8e1b1442b88530f9223b453f8bcf17ce2e845cf8d4b0c2e150c4c68a6709a2076212bc8ed034a0214000866d0d760d0406181ef0c06060c5ae82c506e610a42da8ab11aea2b742af826704ae0dac32889a51a8602ec6048dd486e702144768b7503de19746308bcf0b26152c4c9882910320dcc40b4993803a23b21b9c679005e29946a583450692044c3628de303721ccc2b8816f06e60eca476c65d11da1206240896585de27ba476c0850cba111c061860318c2060c5f387d10a86302c58d85b502721e1444547d196ea000429182ff0d0a0bac363892f1742352c5ce4785824a2992247c84905d620c21face3b13ed) (ReplayFast.packedGroup 6 0x9c41488a29044a09c46858af30862117c096800101860b8c17081170296232c44287810e1600342ee85e71256113c1b5815715f637520a5c1310186117c17181170db2052c43d40e381c603e41a3812d05ee000417081d3052e232c442882b123236743348af31a1609c43c0870b001a179c495840f109607b40af8dd507c6027c27c8a4311bd0a5e07180f9068e04c409682970db22da214bc2f705c6030c14b8879022e052a14bc2f71b3a0b840e986610db2230443d8af31a1609c43c0870b001a179c48d840f108207b40af83e31baa13e404f8a4311a9038e07c8131025a049c17b800106022bcc68582711892064c62582571b3a038c1704257917e1f644c640e38cc2145436685d907c60f9461440c1800203e409880c1040a0bdc07142058d2e21a400e882a838f2bb443440e395da071a060c0f90262000406080c301c5052e3318dd481c70bdc071864b0d2e221449a82ad053e05545af40e385ee0b8c170814b04ae36f4156803f82b60b6a006c209040a003401f40c181f20c040008131025a049c060811301821bf4071829715e6260a14bcaf31a1619d4358429180020c0c58080ab0a1e2ae43ce83650f1d09c6268821a84af1b54440414b910a052c49a421b8bd61ac2108c6e3126903e60cd835501f200041258211058e2bcc68582570d6217ac10d42579a162bcc16384d104371c8c10d423d8cee1a5c355884b110a179c207892a84370c6c51488cf0ec108461818bcd15e6342c1088abd18621ac41f78b0a8423092c00084cd09a2312436c8c4a838f1b5c42f40f981f2066e10f835481f72bcc68c898d09a2179435840f98e460b1c00080f917ce2f3451480f906aa09340648e69176e2a2207cc355179a03b64ec80ce81c7231c36a88ca818336fc3f0409395e61ab43588abd186219ec1f786f6808721a436c885e807b20ac003c6d910410006049803d01820d3c093834d00f6001c32e80010a461f8c44e86850d8a08840214093807a024c060c0070cba003c01e82ff0f9a222444e8ab70992134406083091a162c2c73640c18cba001c17f889d010a00f455b84d10992130c44487cd1c560c1c184800f088e030c0608125025a04e44c688311a32396a003c65d007a001c1a780e30fc6049c1a6807b0002148c71688670486010a071c03d000e024e1a78127069a01ec32e800f0cf22adc50786c50992134411085c91851001e182865d001e001c0d280931bf624e2049c0930cba003c003830706120c1401e8ab71a16350426484d101c604b461440e39a160d545e6824b1616308c207886e812719740078007060e0c24182803d012604b40768ab7141e132426885dd01c6098469540e3909a309c2078d1910c1037e154880e801f2e4433c88f8800f037c071812d060e0c2401e8007156e342c26484d11851001e06f80e3068e04b41838309060a0b1c042865d007a000429187e311922124089805d0f721d043c687090e622e743618007079a2f1c30f84350b262954376400781f200fc0038003001e032c4d28c6881f303e42e485ed02ce080a07cc2090ba6077a071c3070612197401e8355179a2a441258849107220d455b8ad3141d037e32e80ed0cf22e44000865d058e024c076803d156e13442648a0f0cf2038c18383090a462dd461487131a32172c2e487a10d862ee421889a50c92037c1838b7517121dac07c8a430196002c1bf40f986120c14052871081db38b443340e3988e037a049c03d06aa08fc17b865d0126327c060c03d156e13441aa80cf00ee2edc5e6830706120004291873112a239a45328c6f185234645cc40939052219c570817719f5010e7188bb71cb100f60008043007a204417586df105100f600086df008612040bb803d008612040608b3f012609841a0889d05fe1a1468d8bfb01c6069406c80ef043208440e981e102be0b64035827300da220c6fd87d10c66337201ec0430126227434282ff0d8a185436384810002148c1a080c102fa098401e8125103603b40ca8cb481db069444e86850d7637ec15482731b7227c46028065149e0614051823d03a62cd416c403d80861204060817d167e0984049889d0d0a0bfc36386c50fc6000429180c31a362fec26d80f900822e8401e88831b7208ac30940c1810a010c04984810002111c061884902ee03ec0bb84db09ce36141f181e701ee085a049c0430902095c00082eb112e054c04980c102fa09840e380ed0335071e0be8b3f04c2346c1f180e301de086410885dd03c23594571888b085a053e01b808a8183024c1758043090202140008447018620c40bb814f027204f407680c0829f010c175815304ae225c16786791a4222243e68b910002130c4be8b230d52171c2478a048127021402182eb02a6095c44b86791722120400081770126098468d897d029e03cc0cdc9bb1035053e2408177167e098468d83e30946069433c825705d6225c690888902a6000429186bb0682030c07c8041007a38ac4358065154a1b1427d8ba10c2a175c0a7809f024601ac0f081950479053e5528ba10cf22e4414584110c8e1a9c226403d8552065c0e381c90b8600f2049c177088e030c418809301f704e409e80f30183206c05dc8751375024e4be8549059e348444487cd098625f459186a903ce346c50285511b9d010e32e89ef008620a4177880c8087)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c8c13bc0c9168631a2078c2f701e1089600f8001008624dc17b888505f2227c1128d448337007c36e893681e303c46a24105803e0004415801f059a09dc0008043126e034458386b909c235e4000801f05ee2a1c42581310336041444f419b95c2066a166c01f0002010c49b80d1059313a435c4277803e0004021893705ee221417c889f1a8a1934112c0f1105507ae303819b952221a2082c2fd05f604c413f801f0002246446588fd0fca0bdc1aa8a71019e027c03b899f0dfa31a4082884b04f2000c21a8277048e29946e08b9882bb14445e38b86803f1b440cd804302ba007c328864b0cee1a5c34a8693029e2fec1a2804305f212044e68dfb05ba24cc73484310592192444182fd05f6232447c834305ee07ac607802f0052237427c89290a6e321c744401f82ba066c02184310db22484414845f068a0bdc22380c3044a09fc331831b113a120416682c9139a19246fd85350cae007c36686250c5e264c49785371251007e25c801e8637198c08bc2e105c6045c5be4225808625dc441415d808623e43f1819b068a0d0c17b8001122e1984112815d0d2e1a54349814f09022fec17d82fd05f20f9444189cd1bf61b6449081eb181e00bc014870d0dfa1e0c3d2841f163107ae2c48599132624a20aec0431052010c48b819b0cc20d1402182f703d60c6c240832d0c620572196c6610d9a147443a815c8637198405441eb8086232447c82f711060be4180889d05c20b8c07080c9019e07ac0af806b0cae01b42178a890016113a16ecb8505f2220a0cdc6d10335045640686b31015007e27d851f0a5a045400f84c301d1066e0cd804305ba198c36c892102620d54064821f026209fc02188c911f20bdc04f82a11bf6337c7348c8685bb010c44180ab06060c043f182dd0a46281c38d80c885bb010c44180ab14e224820cdc6d1033509b627389208337066c17c82dd0262010c441891705ee09b41aa804310920be4441891705ee08fc123886702bb05dc51f8661054a056c0ae8213183e3612136c66104d90b76021823d8db22482112c04304231b54499419b8db20894021823d00860844368813105ee000413f80430336212451f899e833723e43f1813117ce2dcc0cd8a28844b1b54021823d0db20a5c0718224852f1f6c0988bcc847b1b4448b42258db2010c11e8bb7044908f63688882844b089402182110da204c418080431092337c5388e69151108960d283030602010c1088225047a095e2658e64847b04c40008355019e2d1c03b87130e1a26344a887a10f061784288852f083e0ebc6b24225808608440988447044a08f40c086d10b6e368c0218bfb0a86307a112c661044a08f63688928844b0f6c06181810b6e362c53f855f0aca19541c284a1074228fc23a42118da224820a7c68b0d2e22720a5c225001903e6080872281db04240868a068127239412b40438002010c0a586770126227c17d82fd05f2221407c80ed126903e6000889f05d61b8c0a740938db203e402182f70422024c17d82fd052d024e36c821104fe052c325804305ee1f3444688891b02225404983e5026213341a18153153e0aa44188c0f1cd22c8c2988029005e1e1a108c0f90296010c06182110cda19dc34f83411b0222546328481153e2044102c9870589071e0008dbc8297010c000814b040a227c17d82fd05f22214076c001113e19fc17588cb11fa1f9422380c315e61ab435584c309a2071c43480ed024a04e4359884a81db000446588fd0fca0d54076884b049a39a472986f90b9631544ae40ed834a03b2102c14b00860bdc102823d05f60bf436c82978cfe0bac331844701862bcc35686ab0986133426885dd11d223043ed81c705220d54092813904da2102148c85f10421f6c46088e9088e08fc1368841049a04e407d8bdb135d09b61548a5c847b0814331827f00861a7c17b80010f9a223436c88950262133404981530a62340427d810d0d9a18bc30a86251326226444b85370aea061411482a51452027c03c80cc812704c431c821f0126043467f4093899a000418d80930ec5081636c820504230be46e3887a840b1b640a580430d3e1f34446888910d622541808303026213342988d01040a054c10884170cda111c061849b112610c40558acd128603341b583a70726006c1df888a842313ec17b86610d9a18bc30a86251326226444b85370aea0a1c538420582621334298863915e61ab455e807f0cf633c20e3cd0b161631144c6414b808603e4000889b0cfe0bac0a5814f98ca248a0a5c001042103e602186d5113619fc17580f918ca247a07cc0010a4636f2060c26d029d010e02180c101c723a406cc131179503060008c408087000406082ef040a030417782f70002071c17b80c105de010c576880c80870bdc57682f701820bbc1a28043109a198c054ca3f1ba9010e17b80c105c6038406c804305de0d14180830301c6214c3e484cd00d601b43878a7d01521bb2071c1eb05c1010e06082ef0002081417b80c105de000457680428183030407c82f7000204c4071820515d9038e00080428183030407c8347025a049c163800101c6194433b86970d321a6c3f288cb1af20f940a58a29045208f435585e7125613e446f859d1b95052e180870f15e6342c3c740e381f20d1c098812d024e0b1c17b800101c6117c6a98af31a16) (ReplayFast.packedGroup 6 0x20ac0768a871096091412681131246034417488691a7a130c09885311cc213846bc8bd101d503b600080330086009444f82eb126e034408982e910d234f42618923026223f43f2801f110a09cc602828906a638fc10e89511cd203b2089c0010066010c012889f05d60572012c033000220ac0198001052200040198025150e212c00f8247022625fc4914025803a00cc0008885003e21a40898923026239241a98243119623f43f280c9019e2d1c05580a715121c4c386800b004a1e843c184530a22132c5c3411380660004089815d926e148c5234113800200cc02182ef052103ee4b4804100d503c628d8d0e81d72f2c00080d10b8e17f4737841480671b440788043003e111c06180330d2e1a54349848101f62fec41480eb04fe071c0898125026209b40744113939a1a54349811317f503ae41480eb139903ee02180330d2e1204078844701860bac0718d8101f61acc418815d024a04c409c84e71129057602182eb00661a5c2408d8101c62a7c00f811386a608fc3048be881f7010c0718a9f01d719b41a080c3040902a60e285be8067010c05480331052038e1758810806702a4414804305de2034019832f15d900ce078804305de203407581a501c62da4019882081d7203c40c88150cda010c00f834101860b144058b5d1746208c2cc82cf01d609d407d81270692257c6e640fb97460d4c1228a890361038e2918001007902a605487e3119223e4071827f0db2248409880fb109204c400f8353048a39a45d180c9190e04c40648a65003e0d4c1228e691746000408980a118b22e8426587870a5d044e5a38a6504ee1c4c38684350f421e0c0ae40fb8cc60aa451f89b28153010c05480e30cc609fc24082eb022620c436c889500860bac00f897f048a13345918d0102622e8c4468a7101f62e8463441138552065c4d9811d013e254c0b840fb80860bac00f8353048a39a45d1888d13960322071c0430152120400f80e311f2232444e888304e61b64490813106a603ec08988491cd203aa089c89d04e60a2410e87e311f230140f781a512a103ee098801f1885038e078866d00860d0406180e3058a2a7a071c04305d6069436c80e3112903be107856281d7007c5d187c081c704c4019c4cd08a6033c005803281531b6400e804313da02a4330866301f62cb412a40a981c6010c4f6813101e219b41a080c301520cbc44782c504aa01b413e821102b2044a054c0f10cda0d0406182e102ae09f405482c481c7010c4f68131003e000449c82a904aa0a5c071835314e2033c5a3823f00ee029c00d8211085e191c32b828902be087417082e50dfa223c07780eb0f4a022c20b852f0156144212acd951105084602189ed0262007c071835314e2033c5478bb7089e002c43382431511045e13a8004822710bc32b40fb922e0bbc42e40f18da2084402186d50ce103b646588fd110a09cc3e04043800203c40218937022e291a021c00101e2010c42580fb01da24aa07dc00101e2232c47e87e5003e0d3c1a68c47024e091407d40ed822603c400085b501da302c434411381e2000400f8043109620ac46588fd0fca111c1a7834d188e3914093823f048a21a407d892b0c06060c5268c0680872a1c02140ed800203c446588fd0fca007c12a812701d9010e07880011056232c47e87e5003e22140898255113e049c1a6804305230074434427987322ae212ac01f069d07560ea822e81e31b44078423d8bea2cea112c0370781088e579863d0a6e14ec35684490d5503c636a80f083370cbc14f40f1803e03c40cd41c79bf6365a078c0f1038e045c331801f0002030c36c88c111d21f6c4108223069e0d346238e45024e08fc122885f01f630ec5ed86030432084c02080f703ca0cd41484223950e21020f5c139024a0d3a082c6870d121352078c105044a041400f896701e2044e33f801f04e62e3c728828b0512301416982d102260d3457986ab0146088c1e881ea838f007c4b381c6844b1f8c47c88c91106044e139801f05160a24602834f069a028c10e812d02261bf4390827905a6036c73384ab089907ce0e282c483d707cc3a14105820a045c12a4105803e04140cdc34f026208f2082c01f0db204145b4834e820b007c14b80e3022e23041a7834d024e041208bc01f12cd0416021846c81e31b6443d40ed869a010e1388af31615007e0cd801f000220ac49a810501da117c021893701a2030c11280f1113e0ba443481170d6e34f208bc0d103d503c64158a8710960bdc6ce80f10bba045c57586671af224c41b686111256236443440f1905603c435c42258002010c00f893701a20b7411286b883d71ae4261895881db007c0008043126e0bdc22380c3105603b435b831b059a2a1c4258c1d024a07aa076c105003e000441580ed008624dc06888cb11fa1f9416486b90262130c27884e106aa2b3429685311af2087c27e807f07ce29a2082c001003e20ac19680010086007c49b81050d6e03441a1889f05d234f44344343803e0004021893705ee0b3216ec01f0002010c16e893683370004021819a865b007c0008043126e041418d8a87109607ac0988a46863720ac16ec2f7110a0be444f82cd9b3a2bac3028d78820b000400f8043126e034408282c90d72000400f8043126e0894543884b04fe130c1a288fd105603c444f82fb05fa)) (q (ReplayFast.packedGroup 6 0x93a1aec07507690cde18e82e08563140c2338a33013e0bdc158423789122b02110c5b513c903a641285c501d221fc47888c50fbe113415c82b710062114373891d0dc21b6c49789310cf2088444c8273180a0c2c18789f116c6196c36280a309fe18cc2e485cf0ba608c4324875105b10886370892f0db624c433c86e7123a184c370892f0dce24742fc85dd089a0aec49686db06f20d741ab82b7108a08842c48599066e24942d782e105c608dc31d842307c6039441245af8ca213e42d7422181d221fc22682b910061b9c48e86e1125e1b6c4988679056e211447888c50fbe18bc18a81871b561b1414784ff0b9208840518bdd0372256c0628b308c5f113415d892d0572200c373891d0dc224bc36d8931156e0b1c1bc8357056e21141a088f1118a1f7c317812f025220943878d9d0eae0f8c17883e50bc6060c4f1462f889a0aec49682b910061b9c48e86e1125e1b6c4988ab7056e211447888c50a6214b41f584ff0c5e2f3a318c67d098e1aa22ebc12917490de61bc86310bad196e342898e8c63171c22682b910061b9c48e80e910fe0adc42288f1118a1f7c33c863111320c2c18786c5154a18ce30f87bb09fe141c6af8779099e14c409786fc8c6311341ee83570b5e0dfa317c5e3030608042dc8b6e8c2708c430945f9899a184a226c9fb089a175e370892e889b184c22684cd0bad1136591844d08a610cc1bb837b0bf1186636284491aad17e647888c50fbe18ba2ebc6e712390de636d893085a7179c118417d8d3e0de2074c2d3054e03a444c831d02fa192c5a6417d81d22264169831d05c20a9c73c403f9cf61a446a2803f05c103a65a582d313ea241c709880302fa0b1c30c8913108a256426180e9024a032404f82d3054e09f404e813b02aa26aa0bec17d177e0b4a0bec67f02fa0bb40bb886282fb1aac0be85d7108905f61698a8502fa24942f388628baf175c2fc892c8c5f11244ad46198cd20b4c153861911320c745a646198bae24b45a589070cd20b4c15388c504fa24e44e689a302c608744228863124a0bdc1948599126229bc342837718ba1b1c3628b9f18a21de222bc2ef0bce334a077c44108ae03ba309cb4b120d17e60bb88630bb205ec49245d98b320b322ebc2d3068234d2169c8b10bae2092046c67f05d60be4139828b05a603f435586ad011a12ac6a345d7813602544838001100517162e280951005171645880010136241a2d9c30f04e619e416c86c50ba6076c3a087b30c3d16be34d869907c516b620e852a81df195407743df8d5a16bc35542cd82ce0b320b6c46708ca02940b641178b1614dc50a85530022045c3d54121824222d404d8d991151048645a85dd024221442f388af07be215c45143df916a048442885eb0bc6026c45484cd16462c5c2d9418383fa08046f14121916a026c45484cd0f9e229445081210b3a060c4578ce9059e1a8c59185ac8307026c45488b50cda268c04a84cd034a1fc4162802f162e09fc0658a8f18b22e6a090c8a30bba22d41ef85df0306179409041838b32026c16788a88243025445181210d76177404d88a9116a1f3c45288a10fe2060c1efc857115d060e2668599164628142a885b903062d1c5b741838a6204a42958b4712b2341a090c8b5013622a426685230f9e229445088b70cf204843f88b23030622bc2cc82cf1a4211242d68a050aa216e42e28c510d8a087c1ef45c5899a278c5a2812919fd16e609780290a6201fc0dd45b38f9e22944508b4712b5060e0c1854317fd16b669083711409146e2ce818b072a2cac1028aa70af21414322853b128a0a3411680ad0a35168629f8a628acb1274459451f82ca256a1c8c3fb0721147619488fe8a372a644c6870f08321bb401383b48a1f0a341448109016113a60bd8b1a89ab0c3c4b144b9815610c42348b01051a293c0c58187021a30d45aa43d984e630141ec449f8b2a372a24ecd391a5e34b4454849d097231ac24f44b98ce6273224fcd391a5e34dc70687f1093e21b469688a9135222ac32d84cd093a33141c984b90b8a0e746938833116209ec5a988af0c0616e225cc8a30742318453588ae893f29b424ecd371a7234bc409809b10a219e445484cd093a0efc457449d915216cc24dcd690b7d123e34c8d2289032734428446d8cb216b2224c67b1ad910b617f82eb084b19e455286c512920d3220ac50308d5104637983c7878e1fea0cdc66303350fce139828905a2061470e43bf8bce1aa21d7c6b1099e1dea19ac663053e2aac19a437f83da0b821a4c17711c608621a1c085121a0004404422786220b4411386c4865b16ac18dc65f11ed0b762338465015e2d52137c6630b5609ba166c5e714610b26457885102ce20ca14bc68b0d7109de24088b510a20bb4443426d9a32342c430425582f6289205fc111017d08760aa829e8423053409f8120840b0e542c88576838f0a9c14f41b1820225020b8c3f3041105762068da90c41044e180824319990096000885b1216044c43b800112160bbc0ae88910cfe1aac2ee857b004905761548663065e2972089c00110b622f43eb88e101da1b6448140ed85de04c41aa824b1a12259a075c5fb1cc50346055881e80870e242d04033833e2942012c90b0bce241200fc77b0cfa339a000c033003e0004089892302620d4c00080330086009444f82eb126e) (ReplayFast.packedGroup 6 0x10a156c2ad071914ce1778c008183017c0604383891a0e0a26fc4df186d084603082108a47148c37444a18a46128227bc52309ed13ce29184f28a43148c29044f58a4613d2050c533014105360a680a0827b04f405045138a26028226dc4db0141136626c80a088f711ec0504485890a0282241c4830141125624a80a0885310a405045158a2a0282271c4e30141139e27380a08db31b640504147828e0282373c6e701411b8e37180a089cb139405046df8dbe0282246c48d014119d630586748707194c346868f07052086317839d0b051ffe2668c328fb7167401783b48f7f0c1471847bd881210342b943af9a320eba35bc419099e14c2344c7771af1186618787bc81f303e469844b98d8214b2258cab7098e133c6be8b0a81433a74050420b85d62c82050ce0b0972082c44a86b712061ffc00088ad104223b442080a1024a04ec34489231cd223b442088e91182033c0648029013e2c7443d81a3054e26aa050c9030ffe0004456887f120e082c44a867f0d6e23b442080a103de23043df813910f6130c187872315be2a946dc830b1236179430c84b10b651ade25c88ed10821adc49189030ffe00041058895192221ec45687bf0b2602841328c15123614dc60a891b104204ec07980a103c208523dfc9030ffe0004483820b014222b4132882111da210409c84c315be17741538361064a0c9c07d420b8416028235bc9030ffe1a2600086db115912e635b891e832b18bc1ce8cc48143382c3ff80a111ce22b2050ce0b10be241c47488c11d3a240c0ca8689054e09ec43d86db1246248444a80a10a7e167c58686d70be621ac27c815b07c61a6c4aa809c8143241c35b891f1c161ffc74e89030d120a9c43d8195056e1b6c49185c50cf2210442f88e911821f6c48d87bf0bce059c69082cf18ba12e4638895b13e6040c050486b8d123a74481819504f614fc2cf8b0d0ac2197c1b589a5121d1a260ca8e0b0ffe217c4838689112a0bb4435894b0c260a7c151898b0652027c49189611082290c497865f11a9258643581950b5605cc4eb494b8d12225474e890310be241c47488c1129521ae34488951d3a240c483885f11d22304435894b90f6248443f486b832a0682344c27d02aa09f4435819512823a74481896113461a224a0c6131ae121ae4a181958d6e3a744818907123e217c43582b71296246c4a085e70b1614dc44a8d650aaa208446a81630b8609a44eb815b032a1e524a5ca8510d5250648d890710be179c176894110fd24b60bd8bc490d7217c42089071c36246c4358c1510f521ae483885f10d6177470d891b10ae252a435c85f120e1adc48f8e0b0ffe3a7448185931c36246c47488c10fb605ec5df887b031624b436d8923141e23140148023005e2e644358241062a186c0fa822e92c7305c0dc80290df124b670587ff014e2f0c18b887f8db6248a344c90f0c5e1adc48f8841120e217c48d87bf0bce21fc5b588d50d1214d4496496182c61adc48f887b1c161ffc420890710be05ec48d85e70f7e12e668b887f0971252e0c58e0b0ffe1adc48f859310be235401781b703f6127a4a4c5b51369250e0b981990b56275a4a0ca0f120d0cb62a38199065924c630a8586925f241c33c885f137a246a496c5a90fa1248633c827305da0c3c4f88a0f15e609c45fe491d845a18823e6c59f0a7e0c6a35bc9211239125e35b84970f99248674e8903000234ba483c921120e1b844564925857225c248ece0b0ffd244e2ff86d6920f208404a890691db269c47649078ffe000404d890291ef16ac2c048f188fa1972476c9f5115a1ffc473c0011d3a240a2edc54300cd0e0e27783828a8b1a342a286230bb5233e3d1815f12d508ce05589f082830504119813e918b06dc0fc81b89163079400e80e6913310fc317865690ff059c0e5486b8b26062c0da81b7048232b4544828c90c7383c4354845802a284a0a4c86d0292203a418c507172e14b2236c47d08dd021e23e8086844b170c215822481d311b407445a18b4203a212ac25501d109be13780e8865b0cb4074431b863603a2019c03301d11ef63de80e8904b288c074481b9c7203a2401cd6701d101a603480e88ff3328407447df9bbe03a23e8ce4101d11f3658780e88f83320c07447b799ca03a23d6cb3901d11eae4d680e88f1b2754074478791ce03a23b1caef01d11d4656180e88e9f1fe4074417582ea03a20f4c1e901d1008601080e88e87296c0744731942e03a2391cc6101d11c6e58180e88e232b3c07441bd837a03a236bca7f01d11b4e4e780e88d6f338407446a5956a03a2344cc6301d119d636980e88ce730ac074467192e603a2335c6a501d1199e5bd80e88c5318a40744665944a03a232fca3b01d119764e080e88347068c074419d833a03a20ccc19901d106860d080e8873b0e7407446278c4e03a2311c62301d1151e2a380e8833f067c07446598cbe03a2317c66501d1189632c80e88b5716ac07445a58b4a03a22d8c5b101d1184e33380e88b47168c07445a98b5203a22c3c58701d116062c080e88aff15fc07445838b0603a22bec57d01d1159e31280e88a8b1514074453f8a7e03a21d1c56707450e862b383a08b3f167c07445f98ace19aa2e2c4c9185901de0da8077036d16be0178af4889b04bc7384423942a00442a94379960202ac53a424f8002))) (q (q (ReplayFast.packedGroup 6 0x18bc1ce846d0b52024a2f8c3eb0be11eb641584970f1f026c486449780022eb2074c0e90582125a3c2c6130cad1dce3b987a081a70b14419866d01a50166317843f00b117f61be876b041d079e0f385fd0425040e552834d069e1294081824d080d0ebe4ae81c680eb01d420640bb82f602ea007c00f075d007e007801e8963003c2584781801e258a3bec00f12410f7e00783de8c67003c3194117801e045a046c00f0119146e007851a87b3003c1ec477b801e2dba28fc00f0a3d088e007822281db003c0764729801e281238bc00f13051c4e007895a8e1f003c4f04421801e1082386c00f199d1bf60078e4e8df3003c5c446f7801e37ca375c00f12a11b3e0078cd48ccf003c6cf4637801e32e2305c00f1a0917de0078dd08b9b003c3944477801e11da2ddc00f16b516360078d328a9b003c4af4519801e3302289c00f19c513c60078bfc89cf003c2e644bd801e321a248c00f0e2d10360078b948817003c5b84409801e2fb2203c00f13190fce0078bb087af003c3be43d1801e30a21e7c00f07ad0f2600786ea878f003c37b4385801e1e3a1bcc00f0f010d7e00786fc8693003c38942d1801e1c3a02ec00f00b90a5e007870c841f003c3bd41c7801e1be20e2c00f163905f60078a888247003c4bc4105872a35ba06ac185038d02ee4cd80d5010a1a3c346865101762a144598b770b76297a05dc0d501761a44082827d19460ae4423835f02f9041606a899b01eb02142b240d5817e1944305856307ee02ec348869f04fa035454282b906be307206ac99b0ca202fc305855f020a035454080bb0d2203d464c8832820b194406a80bb193220f206ac99b017602fc30586510ac6157c1c283f706d62a04348865304fa249408289a501ea228c44388ab01aa1fc43c2817c81ab0aac06a84d510d903d6000824f078e025407a8b12820b02fc328860b0ac60fdc4cd80bb0abe09f434889251502224445482ff14a6216c07ac637043102ee347868d0ca20e240bd80ba817f1a3434783e28177158c30583e2815319141428576800b02540d3829702ee001413e8447038a02ec04a817706f220cc24e88b3024202a430485f716ed02a624e88b3003a05dc04a80f510ea02a405f40f582ee346c45d40bf893a22cc00e821703ce0f8c0828122817707144198177012a111c07a80f30176127445982c50242372447183490c96085c044887502b61f5405f40bb81e605dc05d41c582ee0b4407981c5017704f40a380bb00d5071607a820f038a20ca168c83302ee025422382d1038a0de600e81af05950b46419801d012a136c24e813911650b2e34f8c1c855b12f425f8656841f1a3c69e41c58242159205fc49d116600740ad81e707c622ec43a81050246048435c864b02fa02fc04482a4824704f409c410589e2048427340a981ee04e2002c297012a069c00285dd015224e4154886d003a221c0bb899d1a3622ec62b8219042603cc02081e102be01ac60f8519116e0194091809f13e102a614b88ab127200142ee8095052e1fc40d3801d110e228422382a910da02a4457800f04e610c44ac844f0a9a19241bc8104815305dc05485bf178a0f6c6d34005812a0a5c3f881a7055a0012054c9a3041e02a42df81c50b1902a64d1820f015222ea002c01d110e22d433f89db116606940bb88a1133a346c59f8b770946122c45782cb116e00143d6886d04620b42002c8a10f9e0012165c48b115e0074443867f13b622cc0d288a10f9e0cb4002c3c90a6e28541658c55002200121e4c5890b16302c45742d1801e09cc1878adf09a230146dc8a4f0826196c1158bb90f3e1e7439d8e5f0f1d0ab604a8297034e05dc0d7899d1516181c5fb86b8852f02540d3844700020f1c40480f10da2201a078c0f10bba0254000801d152a1fba078c0f104c2000404a8447078e202414b8807055a0b4214bc177035e0a5a168c001012a111c40287e901e208fc00e87ef05d619fc1aa81250272130c35642ad812a000422383c70daa2022078c095000200743f78177088e0f1c4048213043229340e9815b03c2079c0af80f301ee0f8c57e80fb01e2110c35c880705d619fc1e487e90272201415687ed05f209cc16843c98cfe0bac0bb80010d661fb417c83f2834f1fac000885081b306044cc4053873a120c1de400f81b2014c36c800f11f9036602988f901b21ffc47040d981362062049c429091a144c1ce8711034e0ef202dc1670ccd01661ce846c80a72ecc029805913ea229202cc0d910bd014e41c805300b2102c20686c31081014e02985930d9d0166029863d0f79014e4208b910c7e1a14446887b092223343df859707a20f3c1e4805b00b2014c2058409080e0ec4232837101262384317843f0fbd1efe04287be90f70f44029805b07920f3c02c8c2310e705ec48947bf8dc22292248c7bf0b5212423fbc51515c91efe37088a50cb2184c47e87bf10e5124624888e5108221ec47086e1114a102c20480990fee151c06c83831c3e195a248c6e1114a210443d88e109220e7421f80990ea2065243dc6e1114a111c00081430a7e21ae0bd8dd890bf1fdc1e883cf0792016c02c8053012a064a420c6d111f91246248848d01b21fda367c6e1114a23d404286cf11f9041633f810482830d6c0a042278d0a089a374c1011d0916be2ca85ae871b005c70a404387b6) (ReplayFast.packedGroup 6 0x2bc18a874704d634441438a0708ce11ac31f8439086e31e4473876f0f660e6430f85ad1aba0f346d280110df5239e688877f0dda00446ae83990ee21ed430f83cd11d201f447348e989ae14aa3a3c5031bde117c1b38315062e0c1420482970e8e23b4474846708ca02b4143825111ea06e2474c05d0f721dfc281863f086210dc47448ed862e0c5414b87470dfe1024182850316aa0b7420a8439050e2b54128c2510dfb059437640278a0602bc1418def089a17e434f8315062e0c14476840900ba1dfc3dc86fd051a06dc056802716aa0b7447cccbf154e18fc474cc790c3e0f3447440278a0637bc22f8367004e1bb247ac3ab0b9a14ba37ec0af062a0c5c2818def11da01743dc845f06ce11342fc869f050e281c233846b0c7e10e421b8c7916aa187c1e686fc91db140c0668df88dfb02bc18a8317060a140c37e81bb019a10243bf88e98b9a239e26b852c889b17e40578315062e140c055846b089a2d545218503015602bc141828d0bf20c5418b8def089a017439e81908bf302bc28185f901560a0c233846b051a18fc2b88c788bf302bc28185f911cb062c2c988e10ece0a0e323828308cd1d9e3b3828c91c3140c321856d08c91d9e3b38e2e8bf31aec336827f08be17e4057830f060a0bdc4708bea8adb18f42b68c7891c31a446a282e102be195c470844491c72acc04c86f291c302643f889f50fd1235670487e88d93025440342c3813224120b4c91307ea201a057c50308be39441b3893d13be1b244ff80af015a18fc34186810c2a0a24232818504560e4c2b885811abe1624295816900ba0b7431b873d07da0edc37e819082d3140c4ef86831ca2117c1b386c90d0224f405789ff051208ac31f84650ae2357c29581850c2a0e4c2c08589058634440b448cd80e201cc297476d80fa14aa3acc6150b010b0e28189df0d9218fc340846507321dc43da861e827f140c3e288150b3a146c09f89df127a1b244ff86830d0202bc056828904561bf46af852b02d30edc1f68778827f117c1d2839f0f8a205428d859d16b2140c1828317062a04fc2338a070c8e18fc3218439086e0a3463c81850dfa18542c08169083a03342d683b703760fb4008871312ba1bec2e487590eda36941c086ab18ee0bc20b4c8150dfa1f1414b805d0a9a1d1c3dc861f02d2167c62e882282d309442cf81bb02d2208a09fc30510260c5418b87c5102a146c2ce8503015602b414387e704d6173414b805d06be071c29683e90e8e1ee431b8c79027e187c21885c91b4a1aac159802712b90ace0dc88c504a104fe4ef831705ee31e42818dab0f8a20541d2845f073e030c1a083e108ca119c0568287027e202c2ce826b0b9a0a5c0e3852f0e8e0eac0dc81b71b0e0942135c503019a23ea09fc615058609ac2d58581033a04fc1b040cd8a06385a015c813019a02643f3802b17c903364098085103a000412787e70286152c46682b30b2203344078305141a0fd41dac24d19010ace40986df10520bbc391880c819b204c40e8001028602143f385910566207c33480cd0172202c016824d0372061464442b3902600043f383a51be22ae404f8e29101600b412683b5037201f40c2835305ee0aac14e40cd874a0e8433480cd0fce02e415989b2919b208c6b184c3099a20a405d8bef0d7103360158001025a207421f80cd013e262423c847b09f63582065c6e7102501d606480750195225644a88689183112445685e50e2522b622486a90c7a154c68983770e2522960b48b40912b19b444a834b0685225616089cc912714fc2bf488d8f1e2eb4000887f812a202243dc859109521d62f386b090bf06046d148598dde29ec404800113ea22da108c2370172084442c4763833e04743b1425f870a097a3dfc2ef05d61efa41dce9710b519ae0d289091b860b9c3e6890c88df16446554147828e01aa200c81911510cd638b8d8e85970c7c1704025834a009211acd41120907b633c82890d8a2a940c38cd681130aa419a406185da255a02fc2fd18f5012e28a846e807703946ce869b009600ec41d8dae8077022442d82ef1216216c172805f00c20d04562803b02ae09f459b864d0c5a1774154883d0bfe332448288d90cd5012e044885b05d22244177890b0d220b940f6808910b60ba444882ef12161a44172823505ee00ec0ab864d04fa025420087fb0096017c16582a9107a091c4bf89fc85970d0459b4089803a2244175890b012a27340bb81af10be0aa4165808901e6181c10c485f86821b4403248418a7e06042d28995161920e60c585af093e0594120824902f9206615c89a28fff07b45fc47d587e217241f947bf9d06216a173c5930cda06946e1853f0b3a234427c87ff17f222a42c487bf0dbe242c3ea8a0f0bba157c40c82f7060a0bfc43b88910c261a6c156815705cd20662c485930cda06946e1853f0f7e1b7c48588a91c8a25b442d47ff9152164c33681a51b8616242ce88d10f7e10a436f890b0faa188c2f9863b047e0d3431183050ce221da3dfc66d034a370c2c487bf12161f7e2ff85be8f7f19b40d28dc30b2622a43df87d585de1c8c42d47bf8b2619b40d28dc311521f5c45e872310b619e421283070612337c1af83de8f7b0bbc17584e99a86224a05ec54309d100d601a88a7017912ee25d852089b3368c515446d8882136449d4093887e)) (q (ReplayFast.packedGroup 6 0x19a44e8437f930a11e20d3c6850c3104a634c837e806f00dc0d386e110a1041e0948317020d0d6e27889f086b3062c5a98de91435065621f8194864f168c2df411f8c5e047a01bc867006e11820e8c48d08d9043e2e88c5e820f029c0838507021d002e1be800b019d00e615e803903a1069e0d3880c85b700040a141a781360d0442d8095034d0a8e08d84ba853b112435485e506f109a632184351d221ca206cc4d10a6e154c68986a1039e1ca201bc80d012a00dc0ec84cd01b108de2c98980839f09d46294037889a00dc2e281ce806f00dc1b580c3034e36b437341cf8186069c37380b910a60fcc3e48dad151e0dec21a871281b31b9c0d340378bbe21842e485cb006e21342ee81cf01b220b44c0859f0b7d036606c8aca839f1424430403788ee0a9c01b40b989a22f2201bc6bf0b6211dc01b88690652198c10e408b8b3a2f5201bc08b013e00dc42a81cf105a02e452187ea839f16c4060c1a50011022e04585b102aa0a8a045c03710aa0b6c30986691c4a217201bc0370b620a7404f808b10ba1afc06084610862198c70c8868818300dc10e85b0811700dc32e85b0806f1afc23b832910d20c7442782f7006e2d8c42e403788ee0d6c16d86bf114e0c9c19285b108c2111c11b81cf0856022c06c818104d2030401b85c3155614dc1c883c1030a1052045c4770dc21fac334835906b6229c2d8815509e62914045809f12a5073e23b832910d20c74427868505b6229c03682f702c6118422388530f92073c416813909861b145c68b2302f621842cc82cf18a20eba279c5b108ee0ca4434831d109e118443384cd0d0a0b6c22388530f9220b409c859307fe05ec279886109461b265918d21059e11243894237952608da35fc6e708ed1976334821c8223044403540b988c2027c05c8df48b632efc23b42698b12229c15381cf04d2162c06c41cf833e16c40e7411f887e11f408f45f988f632ea2e7c5730aee08ac0c745cd868e29922dec1a10b0f151c2d488208adb16a441087aa850716c4141456b8852123412a83a31bfd035e24a80d68ad313fc3418bd31b5601c441885cc823f0e7432e897b023e148223bc44d0186069c230ccd910b511366ee87ea85b7219436a86e510d2021442842af812202ac3a941d18b7a0742060c8a706b610ac06042599ae20b6c4db41cf855e0c9c4538259039d10de1cf8586853716242c9831a81af0a6c11c806b1526035a20dc08514f502d605a82ab018602644d18142853b055414e40b5855602d453d414d870a329a037c06f1c01035e0a680d6882b0e4c2bb4409849e24020e6c4850fed065e0cb817303990f36115862086cf18f42ba404b88f610fc330804a85e70cbc6ce42838a8e06644104207830a162430a856b0c5e224a0a9c1511052032c3f380ab13e2204440a827f0cda054c1a08305096a322c1478571084a0bbc40689cd0e860b120c8c2490819054e090881282a3009c36f40cb8196269c40540cb82a2204c18280cb15a2030c04c88730285054637080cb9052030c065812110260c14177880d027e0af44058ad101321c8c0a1413f818602645ae81428243009c37340cb8186009c06586790f8a20541828425143a0d3c362861b0dd201ec23b40cd8d02317a039c3050849009e28180cd1602009c65f80731c79033601382bf1c0a26840558073082902be090881280e7140c6aa80af0506117c1b3867900e60c541878305027e01c446680cd099e131c0a884610c9215b42e783990ee2083a0a8cdef08ce0a3421c857107321dbc3ba8757070a1cfc2e985c90d560bc410386fd032104fe2818283062a0c5c5aa88e10ad215c43b3407380e6054449c813e82a3026c0398939004e140c0a8890b16021b220a8c5031bde117c1b3807302a202bc187831505e6133426384cf0f6222444d1859d02a60074482877918ba216a039c3cd004e02bc18a850305720adc09f809b08122c042ac8807099a01ca09fc13f1015102641e8b330ff50f3601386bb0cda148a0a8c0af061e0c1401382f70a0631e46aa86770c7e22d444e882905c6038412e815115fe201a0a8c2b902a10bce0578315062e0c142818adf0a5a01c429585c90b9a10640558b65080d0b762248adf00e217944f14153815e140c4724027815e0c140138c21015e0c1422689a717c501ce038843108962b6416e40718eda14b2013c44d0bf21a7c0578315062e0c142818def004e1674038840900ba2d5416e877f0f7223e2038c0270b3a117c1b385f9015e0c5418783050a060334688807318f218fc341868108ce1194143839903661dbc3a0838507d2106c038852b09860fc40a940738a06009c2ce8599015e0a0c2fc86bf05e610dc03942f388ca19241cc85cf0a7a1dba039c5031a22033405785f90b1218543a381b3062a0c3c1828073079a0fa420d861f00e214ac3d984c307e21d040a9c1df02a501ce2818d11019a02bc2fc85890c2a1d1c0d986bf08be0d9c187830518e2174c2e482f300fa01cc29684c302a51d1e0c28287195e16020a9c59902c61d1c10481530d221ae437089e88e8f16642c4874685e710c42818d11019a16742cc85890bf21a7c057830f060a14bc47480710f2e1e6c3b8875f0732105414381b302c60bcc104874797e209ac2d6c6e1115d09ae29f855e804f009c2818def08be0d9c22685f90d3e) (q (ReplayFast.packedGroup 6 0x3452135c18b01d216740c2853f0b320cd416e8589037a09ac46888d311ba010c33c86191a2a226420ac69b07c509ae29f882104aa2402074c41501d209ac1b1849d01860d0c042834a81d3062c1358363082a127404288090c4a162453b849311be03a42cd8dba882b1b94135c26b124e166c46d83630b12062c0c28c9d100a209c20a83ad1229105649a808511661b9c4d48c74875b151c41043a78eb21b12135c363126a0e9c1b18935075a19e40c5858902f609ac2ee823119e50ec626f80e509f62a946aa82f70c2a26dc2bf43ad86c624d404288b307531b8449943a7810a0e3637388b286df000435e417982f200da1b1c18b0b1206142a3831a86bb000440042078cf20c1410386c486a325b401b43358b3a16243e688d712220e742b3858085bb2464495865f11bd0af61778d0b07be19f419a851284d31ff4000890082ff05fc01b426583ca12dc27b83fd07fe085a0a5c6311a161aac358863f099e0de4385876504ca0c64028821f029509962828dd280fb01f41ae425f85de2ab42f585e319d61b3a10dc2ef19d6044c33384cf0435080e139830f140107fe34b888f0d9907c66d5807105a1063e266829d09fe36ac16e4175833e05d20a3c59b06e20b3c0a3418d859e09a20a3c269089504ae1328036821f01c46d589e28123133459186311159014e214855b142a0dac2d48052810310fc0a34057821e0e12007c5970102090c0078167031206d2007c59707620dc40078081048614dc22683530262015c1ba8363003223544d0806f012206341478289011e321458f40918fda0af4230408187620dbc1b883630a6e165c00c82030ae615d41d383a90e2a024439c82810a6209b409584d70f320f1c2f08a15031e07c40fc81ff06a6020421d82d083e30a041aa8c9504960b42095c667031d02462cb83b10a6e080c2b983a90e2a0e9c007837506de0dc41b1801904be0d4439e873b0e7e024432486ed011e07c41bc826d025604cc0e3426d84da14c20f8c53703e1024629b838d087a0e1404881f18bc2175450a81f503e2342c479846c86a3165c29b801907620d8c1b8836f001e080c2b983a704be0ea438a857506ea0d44324838d070a17842ea8a1503ea07c4685863908d9097e3bf825f070a19ec34084d70a6214ac09585f711dd0e3625684a70a550d46642818e84bf12bc254852a841313fc659420387620dd41b783630a6e165c00c820902ce317412381b513f215c401683ad082a14bc095828102ba101c28c874117b21a0c3638345040508262cb83b106c60dbc104800f06e214dc00c825f07aa0d4409581330262057427f86830d8e0d141a3846c86a30ec41a8835303f20d3a1a8c59706a20f5429b8019086e1cec234815d0d820c141c644698b2e14dc21d44378f6a102c31043519ac61074136c4a50a5d097e2cb83b106c60dbc10483710a6e006412f81f904da0e141e387b305021e64310835309ae10da136c3b106e2003c2cb836306de082412f81f906ea14dc00c85e10c2e28540ff826d0e721e74140835308760b44288835088770434181838d8a5e0e9c2e74281825604cc168426d8c2e0d8c00c877f0dda135c6b1826d068a04ac2fb81c70f4a1cec288838d0a5509b62968353021a0d7c477425f8b2e0ec41b1836f04120dc429b801904be17842cb853700320ec41b1837106de082412f85d30c2e003c1ba82810e121dfc26b8d63001a10ec095826d0a5910ee6b1801906c61bb430b835f038e1e9439d85110a5a14ac1a3838d874e173c6428e770122043a140c0190e721e74140851105a22334125813306a310746888080850304ac64a85cf074e14bc136c10d069d097e1c283c706a21ecc3cc824b0c42135c6768406841307bc2a585e71a820bbc318826d04bd003e1d8836f06c614dc2cb8019072a29042b98aa70456082470d85e70cce0bbc007873b0b9d08262cb8a410a6e0e542b9822b154e0ec41b7837106c6006423b8c5d0b2e14dc00c83b106c60dc41b783950ae62a9c520822b08ee0dd410481f9071a1414140877f0dda135c21c8d63021e09d421d428184561ce4168818f1ac604cc26b83530f2e0a04234895c871b0e541f0846b08721bb41c6893f050e39241684477870a0f1c1bc87b30f3217dc31084d7097235620fcc1fd03f22852104c597148214dc1d8837506de0d8c104824b072a15cc1158aa7003210ec49f86cf05a21bb464284698872043a21dc3950ae608ac00c85cf071a1cf421c805d08d2042c1f042098b2e290429b83950ae608ac55383b106ea0dbc1b8836300320d442f085d3041210ec1c68439021e023c234443b927e0d54099851886a30e141e383790f661e642fb862109ae0d4421bcd630e190ec629b85970032155c2a9816702d607ec10085e70bc217a41d88437026211dc1c286ed087612ec2368395154d12ee262844a88db235425d89a70fda287423644bb80de268223bc13302560064168844d069911b65ef880688c324e4417444d845a39d221bc5370b2e154c2ab8435840207ec1aa43b18bce17742cb853706ca0d8c46485570762059c0fd8201106a10d426185290da219341a8885905fe222221acc310857205404d88bc882b14dc00c8b510ae608ac5a2862102ba1ecc2808384828f11ec26a413d827a051a1f9c5470342184c33884368783240401388768723) (ReplayFast.packedGroup 6 0x164c0624171831636e40b787ad1011031609780c500ba0b440dc81b70e9a0942078c18b061a09cc29783e901e2017414b82d102ba1d343c1872107aa1a1c2e9841f01b600bc15982d682df02b40c58db9181a2eb436d80ae82670d941b4857681e300a470b8bba81a320a431884cf032502b613980ad146d00160028812815b1b64373813280f303443f3402d831601e200ac02d002901e66dc8a7a805b191411b401580f213ec0b78a03002a087c0c5828d021200b411b863d0d8624ac04c8171015a206445b40ad89f608dc31e86c3000605bc00a821f0186062c18080ad105603c401b4171921a2414182840080f3087c0018079090a32da0b7c21f000601e42428515196d04ce17c89e680f3000c13f849300f2005450188af0db2364a03cc4930266000c10f8079092a05ba03cc593031601e400188a3002a0c1436c88de82df124c09983a3000610a42da856b077a0dac4d288a90db20054182890c8267000c2c989470dce1b644558305123102b62c982ef048e2a4437b81b8805b00b400180ad0dce22d2056c0030db20054182893680f30e542bc402d80061b7a00ac593128d003605d823d0d71000e0c5859312ea18ac2bc8947002a042421283010006146c0568463001a09341a38297078500365ee81b912ba34440e340038b26251c212830105f20c1411b853b0c7a19140c58975021200542bc8a030c56087c0618003001a0bbc181400386020c140c58003068e0a040da8bdd0e6605ba001c18b005a0d2402e835f0f421c7439a877508ee143c1cb800307563132016c02d076900361238bdd03720034099802d80f200b423b8773072d00361a4805d052e1e843a287af0dfe1c1c0ef8031075611dc1a2800d0796144429583f102e100362f6800c88ef23ac2974425884a280c10f8477092622d405d89e90d72130c0bd8bc506d6026422988a88927109440c821e88ef1a7c40c80ae884b280c382821e86071aac67586ad19be0fc4203421f8606087c0c58593015625d210fc3030316164c6f489750c5615e44a3859303160054212821f014e11dc1cb876f0eea1bb41af8023189d11de10f80a7002a20e423b85cd08d511de03d8a6488d701745de4425893e2f7450d430388d61fc41818425100d0c0e0d2827f0cda11ac16287f10316164c34f82371406251c31e880106060c043a58b5d0d5a00dc1238a910372268426686f688d711ac373446d86be1e2a235c6e1100e08dc32186f308d5080610081fd036911ae54787fa88d30e7431785830e36061430a8498844f1b1472b82270ef111866dc86c5030a24c201fc32f007d10f63598036884b10445ef43df88221fc21d6c5a90e350e9e1bb8abb1a410d8e2fa860507c50d6e143867909620f7c2fb8354850f19e46a5830708490a160b389b08383273401b41bd8c0600da0d5c1e515da2bc414a81c10589048627286b881d303a4267873681d30bb418782730cfe0184675835a819b03a42cc81ab019a0d8c49581bd024222ba0dec0e90356166406683631256069433681bd0136054a0dec2db1b850336074818b0cda06141d38285019a095433541518e4600da066c0e9035610c40a8818b0b3216240c38185050e033455c8393037a1602143c0e9035619b40c5853f030a162418d81510d3e0a1429188cb116e25b401b82ef1c8a09c46858af306060a1c0a68a06850b0e9c0c5853f030a162418d80e902a206ac373802704aa30fc48640cd8cf20a1c14286c50c92033430f853d0f650e9e0c5853f030a162418d81510356117c074859d073e160446f80270c2a0e9c37388a2874f19e418286c482a3062c29f81ab01d216742c48185074e237418d815111bd0e9e0c5853f035603a43368589030a0c6c1d683a7126e009c37382550cd6000445a43ad9c7a0e9e0c5853f030a162418d81ab01d21b7c0138335911a20aa0d5c0e90b3a062c0c281ad03560b74439891685bb197c103c87311b906b62cc858913d60eb448841ab81d206140c5859d0b320cd416e81ab035a081c3de8a1c835b062c074859d030a166419a82dd0cf206b42c483a711561ff404c890109361b9a21dc5dd0b7d0e9e0c581850b1214fc317820b8afe06f631685be835b06140c580e90b3a09fc0d681bd074e082c451865f1155082e0c580e90b3a061413f81ad035606f42cc8335074e0b7410383050416391427443a78b3a166419a82dd0cf21624457837f1b260e9a0dec0c30b3219b40d281bd13d622bc48880011b86065623e8194837b16743368589087618bc32f81bd1146237400080bb0da619ac1c484dd1bed10ee45588d3122e00043c6866a86ff16644f5839d122106b60748599035a0dfc21bc6e112510dfe0c28589031603a40d689eb0b3224441ce85810c2a208432a86510c5e030c2ce833505ba09fc33c84130d8a1b0c68a82f709f60dfc17141ad830a062c074859d0b320cd416e81ad0b1214fc37084370afe185421d88dd0cf233e4362443b8b12062c29f8185086e15fc30a80e90b3a06f4370826b12da00dc2cc833505ba208427c88bf122e0f8c3be86791a2a1a6c15689d30d8910de0748589031616740c286e104d6166419a82dd0c5e245c2df86790bba0ec611886e684d716240c580e90b3a061429f896d006e166419a82dd04d618bc4698901122e13e411085dd0be601841f1881f0762))))) (q (q (q (ReplayFast.packedGroup 6 0x132426885dd18aa03f43238291089e0dac1bd892d10450a4626484d10bba20543e287130bbe208c0bd89c281fb027440980010fce205407e864909ce10c417b82f9103e23fc40740b9813a204c223824f105602e40f7c80f028f0cbc34b82ae817309e4413809d102600043f388150f8a02e406cc94f101502e62648447049e164c00a87d509a213242e483850f6603642438620813b09e441388150f8a0d04370882904da19e404e82b7054e0ae4405880f0fce164c00a8153014e324430b81ef01721ab457987d5028e014205cc81504f2209c1a086e1105209b404e82a7101e0ae43f382b710161f140538c91002a185c0f7815305e21d6c3c880b9079611442f7837100a102e640a80b9078d07be33c8adf0d56134426482f10ebe0de204ec09d0dc220a41368679076102760f78447013907be2ee86e1105209b433c8341102a1f1406189a3104614dc2f385df0bca04ac07888110dce13346d68c5506f607ba136c6db105509ae17782cc84cf11d4238865308860a8c17183210a4109960f18d2483df15a438941b389860f7427684e3077e13ac1fe83ff0d5a070413d826503f6204409583aa809f39cc40940298db6000e13c893500060e8c09888b7105600a449588591096268c1538885009e0544148802d113d013e00183a3026222dc13c8935066a24dc42c884b005224ac4d182a7110a232c3f2834b121a1334053859f08760762014c87b04f224d419a8937074620ac014834b03dd00a62cc88cb0fca00a42f380910f1d00a646587e50522227c33f809b121a1334364400387aa000c0278279126a0e8c42c884b099e14c41f583e7036624ac2cc8cd080071bbc13c8935074600a442c884b0002125c45b8937099a19ec22486a9125617240bd815100062efc442404f8746216442588cb0fca013c37784971cd224dc2668b230e2506ce01488591096099c2da8b24809f0e8c0278885066a24dc263852d09fa24640d981ef8b8a24320d9c66910b2212c21f8a65191a11f446f404f805209e442c80c304fe013c49b86e1023f0b140e0404f89460e8c42c884b098e18c4136852d0bba13f4027892b14ca24640148279126a0e8c42c884b11961f9446f8051023e1c444868d79000222dc415812b008e07ba028c59906b2062c452404f80520e8c13c893510b2212c2a581510bde000c3d487af0eaa1e243108051198d00a613c893507462164425840112560cd449b882b07d200a467586310306177442b88de805321644258937078622dc4d182a7110a115420d88cb0fca083c1e387a108ba013c01480c70156028c288851f182e33fc13581b288bb232c442885910961f9422e81871bd2147c0d980230e2511764658379110a1f945d2835e88370924120842508350fa61f284cf0d6e17ac1f485310d52237c03084fb07ce18fc2da889f089624341c384df0d1111562f1867b04621e3a212cceb03fa18c220dc8cb0fca312c5738023035237a438944018802179c1ea440184f20e8c1ea8859109624d42cc88cb0fca024437743a39056026c1d143c385de2a421d1c90d00021b9c45b427987460f0a052c0a504f10f5619a893687470b0436a83a30cda021440486e30dba24dc336808510b214cc42542bd8bee0af21d1c6d50dca0f5424e4397900e000448543438fea000446842c18daa0e8c0e082c1057619b41a18005072d0fee436887700021fb21eac66d08350f0e372849c87470e8c15d81c087470e8c6964345888211541a243a38daa19b41d143b58ca60d921aec35d115d0eae175881281cf079407343a3810a22521cbc343115106ae329845d07c61a741fc83fb03ca085a01bc1ab006d09961328036803b007401b41ef92d200da0f3c1e7006d04fe09f8036804b07bc0124369891600da1b2c8b1006d094e129803681df03bc01b43498e8600da0f4c1e9006d0d1e3a78036868b372401b40c5818a00da13bc1ef04ed0b260f782c881f703ec01b40eb81d600da0d7c1af006d0cee7308036861b375c01b43018f0e00da16bcc57006d085610a8036855f2bb401b423b847600da133cc0b006d098e5ae803684c322ec01b425195c200da11eca59006d0106020803683c3078401b423784ce00da116c5fb006d07960f28036842f085c01b4047808e00da022c045006d087e30780368433184401b4213842600da0fdc219006d078e304803683bf181c01b41d58c1a00da0bbc177006d071e13080368377098c01b40a9946e2f0c04f8b290151007e2668449074e33a43588abd19be2bcc00f877b0aa20dec1c287030a620a040188245037506c617785d882e300a45fa416598a209040c4844d03a9051e0a3837101b1029e0c585931bd200540b880a7036e01dc628802302fa2f0c1468c850361029e0c58de902ca1bb43b780a7128a0a3c2bb80ab072d029e0c58de902ca1bb411681b1051a029c0be82490f0106c611687610ede000432282730aee0e5c58086c1021a0c620b8c18b005e16bc41c849f02ca2f0c124824112ba06c40e3416f805e022c0dc88c503f61aaa078cd2b006d03162a4833a80af078c01b402d82de00b42c9818b026602b41398a37061a09fc51a828d1b720c2c606801502de20246f48171126e19fc06280f100ae149435485c902ba00a403f8bba80af02ac23b853104da1e7c3ce84cf099a0abc02b40c58316) (ReplayFast.packedGroup 6 0x150c0bd80990ac6157c07787e706d60e1c22d84590b12205c01b881105fe0da434286c709f6202c0178b2714ca0edc09284170141011650786790d8a2a9425287d4806f05ec131848f006e195a01ec01b0a86007c40e866302f603bc11d8afd0cad006e00d880f102600f400f881d102a1f1404c80450fce202c07685db1051006e409803d003e207404c87e70262033c00d804510160aa42db8196808b00f400f881d01321f9c409817b0a862c9c4a48816807b204c36f882905de007c40a803d156e1c3c02284a518fe203a024c01f103a194433b86950d261aac1c485dd02f6158a022c8130dbe20a4177801f103a001c40a8ab70e1e130c25284a7154a0bfc408804908f639ac0224049803e207440f856b07c2205a022c43f072100c63098076800f204c00f881d04f2209c0188547000e202c15485ab065a203c41580b5060a054c401881f0c2a392c44c40078092151c13c88270062007c40e8813008a001c41486d10d2220ac44c881f02a6203c1f986230c5a13b43264007803e20543e282ef1c8a342c003880f05561f9c2998c470db220ac38783cb019501164088b110162011441480b905fe2a54407882b0bce06843e688228093151c13c8031003e2074409817701aa202c06b87e7058a0684062816103ca2044024882909da077c36886b90dbe20ac33b8b2705fe017c40b40d7803e287a06ac54705520d242d5832d101e204441580b5034d012640880e30091032e33c8287156e0c24386805d094a1ee430f86c281730bbc00340b190222c4402282ff017101de05a880e80bf1b1c27d801f103a016440f89df07060482018c0310381012640a842d10562ebc0a888231a3201241a6824d0db219fc3568a9507e2017c675819280932054216882b0cfe1ab454a83f1175e1f1417e86d919d6337c20340319272202c0188812808b091c1a64031848e09e4413801f103a026413e87e702c6151c6f18155102e09e441385a90ada208418d80b1101d001e1e18247102a1f1450e811310560af4003401f808a204c00087e7003e0124018882a8093111c1fa82da8063007c405803106590116018801f1286202a00fc01f008a208c13680490062167c29f8077105219e460a880f016a1864408820b0b3e056c16f82e1097e1a64692809d8c0216fa024c03102a2167c03b8829009220ac04e880f063a20441768c670dcd027603b88290cf20bdc13c88270d8a1854018853f088e02d40a9857f0afa207c0aa839d1619012617b87cd06460ca40c288110092203a022c01f0dce007c02280771052133440a87c50db620ac33c8831031e01dc41484cd04f2209c2cc88150f8a0b3c59186fa808b01dc2598828803f09e44138077105200c42238813013a208c16d8599105619642b3826b003e038c0f486970db213d40658d25008a223c0ff82e305c2046c02b806a808b078c11b8427008a18ec20185a9071d032e409809d104601dc4148279104e00c422382db10561664135801f01c61b642668449074e00043f380cb101e0eac2b38659102a1f142518a11041e0f3c1c282f70ee21d143dc8e3f0c3a25641cd80d50502064c1a9853118b21dec14781a915ed0356122818703ba08ba00fc077105209e4413809d1046111c16d882b102a1f1436c85990002007a04ec0010fce01dc4148031088e20543e2853f02a20bbc6858e45078609c412782f7020220ac3528393013a0e941cf88ff0db2097c407409d806220ac2b3807710522bcc40a8817075a207c2188465160a13340a64077888e02742a586d110560b6c03b40b584f2209c32c862f016320ac0a9881e813b00c4439882280ef1b84409403f80da01dc45380d48063027440980010fce269c06b809d102602d441480010fce111c018880f01621f9c155803f04fa20ac0bd814281633954409403184f2209c04e88131016035c05a8829102a1f1460680d9146e19040188247048a093436882f510561d5c2c686de8063062c2c98bdd037228dc642872b0e321c0413a8bc300020d4c50680ff026e00c428d80b081b3027440980b510520c1405c40d7813a204c05a8829088e093c05cc6d1105502d605c8d990169032e15580d8816b09e4413809d102600043f380b5103e035c40780cb0079035e05a881f013a204c00087e70556035c17780e301b304fc0a3882a81af027440980010fce09e441380d701b2162c2c988231c46202a06cc09d1026111c127882b01722a543558811033627740c2809f06ce281c30a8d8881af02744098447049e02e440a88171be2156455c86b10d562bcc08584d10cf6053205ac09d102600043f38447016a0e8406b880f055607346f5824f1055035e04e88130172205c54a8811056a208c00087e7090a07bc07e83f4816b027440980010fce121405c80b5101e2a5440880d705de07bc07e80d883df13ec28a8c7f105503f613c8827002a18542c980a905ee0c1456b882a81af02744098447049e00f205ac2ab016a23fc06b8a3c8173027440980010fce02e417780e3129e202c13c8827088e20543e2822310460b6c07e81ef1055088e0bd871e81fb164c35386a30a6e344c0e785c5118102e6582809d1026111c12785dd04f2209c00087e7102a134426480b90bce178c41183850f6603f440781130c4200542bd880a81fb05ec74040b9902a088c35080b91022)) (q (ReplayFast.packedGroup 6 0x6e15b81c0802b2f140f2848f059606ec109400b80160bb44088007003e207404c87e7150a202c40a854302f625245df8817101e290c03c88390b3e226434d84d88017007c40e80150bba002c2a18220801700542ee801f103a205c005882b156e02643f3854302f616fc2b185890b6e0dac405802f14ca14a41db400b8016207c0248661003e207421f89d0802b001c507826c801709e44138d0b19d6205422f800b102e0e7c00a8a0f0d561ac4415863d099e0f3c3dc86a5040a0f3423740158016205c13c88271a1633ac00388150bd60054407801b0cf2140c63882a71c4d006e1368006802b09e4413800702a609b2005c45f04f2209c6858ceb000e0d0400f881d102a002c407815301321f9c03c801b099e0f3c3dc802300c209cc00a828d101606146f64023902a09e44138ceb1a16001c1a0800b101e054c00f881d01321f9c22f80790036133c1e787b9150a202c00a86ab0296343200ac5dd064e2f0c48e801480371ab4358820d0c7e19fc38b8a4f051a119c3b2810d04520c62005cc15000f204c00d8823005620ac0118d4110521b7c4098279104e00ac41580230036208c00385370b16007c3e2800f01ae1f9c09880370016108c02e81f90486092c6be8123019d01763e28279104e007c40980070036208c011802b1056035c3f38037101604c41a9830501be24e2005c81301ae1f9c0988279104e008c00d8823000e003c00f85e900ba002c21a89b080bb006c41180230bc217a43e28279104e007c4098007005620ac06b87e7006e202c0988d41105220543b483c90d0613fc72b80c918fa28e417b809f101e3a3440840378262003c29b858b02ce2dac123828512fe05c42f4800b0ed6102a015c8130046006c4118037005600f61778874806f00f401b805d0986008c13c88270036208c00385370b16204c00f881d102a1f141e9855308460dac1f6804b0bf20f5c26983a5103e1e5c6f8846f0e7625742e785d10872316a02ec02304f2209c00d8823000e14dc2c58813003e205400785550aa605ac025c3ed06fa17f43b5879709ae0bbc685403d8952008c40980370da219bc41440378046006c41185e700571b44414402384f2209c40980371052008c00f881d0036208c00387c5007a179406b87e700ee012c40786bb0cf210f46a5880b00ba204405882f70612094405a847b091a207c40b8df10fb600ac21040b5816a1a6c15740b5803e20740e08d25036609ec0d583648163007c40e805d102202c406b8077101e10f44058813006e20a43f3804b000e19e46a5801b104600f42f285df0382008c40a87c517461b1c27d8adb103e19a423d847305260794517405d81ae01dc407843d1016204c01b88290fce012c00386791a96006c411803d0bca177c40a87c507560172058c01f103a035c03b880f087a202c409803710521f9c02580070cf2352c00d8823007a17942ef88150f8a11041da881101c6017617f8103156d012e41580371052006c411803d0bca177c13c88271026008c00f881d000e14dc2c588150f8a030c03b880f087a198c40580b11022038c33f8c470d5a2ed45d783d700ba057425284a709561d1450c857503b60e4c0c282d500960bdc40f8ac7054902c64678441076901de01b8829007a17740e082791026205413f808d058a20440e380f0807b070413c8827102600dc414801b1046001c40a87c5152a204406b87e703ca00f441586970f460abc40782c505ee223c0d2806d022d00f600f881d102609e441380371052006c411800701ae1f9c29b858b0aa60dac2118023102a1f1433c8d4b0d52130c1f685f9103e054c407843d10162f9c25e8a4301920df43b586f8806f1b7c011c2791026007c40e8007004620a40e0809904f61f9c09880cf006e203c16285d7007a13bc03b864d0d72204433b8d9b13360be46a583e50826395c30b8a0d032501de01181df105100f60f381bf018900de00f881d004620a401b81c104f6045401e84ed0d1a03142a482990cad00f6409801f103a02643f38b27102e008c414803d0d22366c4cd881114962db440f403d804620a40ef86b8806f194c1a24023803e20745138813026200dc071801b1046001c29b88150192033c0f2803d04fe10f44058be7004601dc3d1882a80ef19e407c8d4b097a211404781f6807b204c01b80e303ca09e44138131019e070413d80c30036208c00388150f8a203c16281a5007a1a6c15782e505ee04645068253022e017e2ee8212807b204c01b80e30d3e09e407386970a4500de00f881d144e205401b801b1046204c13c88271a3200f435080070a6e162c3e2813112ce18e4064844d02120c0c05986ea807b204c00f881d0d5619dc33f881101320abc4e287e6806f1ac4409801f103a177404c87e702621ab41aa867f047e03c4408401b803600dc0ea8829003e207410f822d1a4a11042ee881302f6150c54a88110d36098c0f289d1055e0b940b082f7052a347408c8185101e0cfc02f828e806f006c00f881d04f200f401b88110132098c07881f30b7d00de01b8279104e204c01e880f0036001c016827305f2202c145817f00bf007c40e809900f203bc2a1823b15fa198432b403784f2209c01e880f0036007c40e882b0a86054c40f817b013210fc2b1855f006e0e1c22c84d5102100f600d8813003e207413c803d1056) (ReplayFast.packedGroup 6 0x19b44d1869b01ca0b946ce82c502b60bdc3098ac90afd021e48b8027110501ce2c980230b3a000c2c486e700e6021c05b80970b7d02de370817b1826164c06680271b72245c44e862f08860dcc4e840978bba14fc57c862d075a24040138c1510ed021e29f84f90b7e17742f98bf91b162be400140738dc2000c46e809d0cf2234429f8d691985010e26d80068047166400688af0dce000c2cc800d115e167446b85930cda16240d28023002a370c021887d019a009c1bf843700db21f401389111b72225c31781070cf208c40368469051e2f5c363406d8e22001c43e82f7062a36741f1854707ca1774317871b10421f4430a862702b608f410487950bc601b41e840438b32167446b8593008616f44884043854e030c22f87aa806f21f401381951221008e0068599115e10dc001800d0b3222bc40082b90b3a235c2c9803712220dfc0d6862f0912008c0c2887d1b72225c1338141013e02dc147825d170100de013887d0c260ac421882c2801b000c0428599001a000c1a0801501710036001800d006e02142c982550b2616741034037810a0d0406a400d8006025c00180850b2614fc01b8613001a117c2ce858900e622e41cf882500860f8c2208c9301c501ce19385dd068e0bbc5074037801a000c04285930b3a021c29f807310e21f2c43780d1012e0c9c1a384f90be600dc5b340d1810a167443885930682220c36980bb06d60e1c1738acd098637da039c087001a000c0398085004e03442c9834104aa0356173800101a7002c20840d18b3a1b7c46e407380060c1400680cd010e01cc2088099012f02142c9834105ce093c1778150810f003400180850b320d0405c887d1b26033406f807381560a3a006c003010a16642c9859d0682021c06980cd060a034400680b911ae10fc478809f051d003600180850b2614fc04380d301a218bc2ce8589001a01cc1ce87d10cc901ce0018073012e036c46e40978a7e0c1406a800712ce025c2084073917214fc00186df11ba0354039400d810a164c29f83050b3216741a0858905ce093c06c800d0dbe035a006c8b90fa60544006825f11b9036629f846881a302142cc85930b3a0d04469891101b20b9c20487bd122e1b4c05d8df706d6130c65e80d081b31e341a38b3d122d021e00180850b32164c2ce8589010e234c3ec8911117e14fc06c89170f7a10241c389e5068e1ddc30083e3006f00dc0e840d9800602142c98599010e244429f859d10d6234a043c003010a164c2cc859d010e1a7c06c80db85ba05544894087800602142c985990b3a021c06cc5bd11ad021e00180850b2616240d280d9087e036c1ce8731010d036e00180d9087e02142c9853f0c2616742c488b911ba1e1406d80e3885a222a06fc0990821036e3d380430829036604285930a7e16741a0858905ce093c2de80d791ba0356177835081a7000c04285990b2616741a0858910e221e443e862f073a14fc3e087d1110626d4173824f05d60bbc43140d1819a0c14144400d8da61edc1ed83f70019033e32786550d0a1182065c397116903260eb8712818b0a7c15081a3022102e645782db120902d62c58593108502c629c85e10aa902be4198001107902b609e800681270d0c451408184d222aa03cc87712161f5c45e821a80ef087c5fc405d91660166057883280930214459403584f2211a018c2730a1a1e74390838501b6174c601402b90921fa40188003006a09ec015882f01a6041c4218679106a001c04d883d099a08c459185dd0bce04ac10981d31bc219e4139830f1806395c06d8727053900ae153802b106500de177835a806b001c2a1809b04f62ffc41e403180621b6c419403180561fa2011c51d0cd2008a015c0010f61008e01a8210803f0f0c08982470579000e003800310fd005604d800680170254003c0070092202a003c007002a0d5c0054015802a0702005c015006e204401580310016017400a8037102207a4003812b0a8e03c415682648017007c40e8279104e008c415880f02a6207c21f800b10462d4c1c9805900ee261423c8989054611ea03bc015006e204402ec1e505bd016615c80068063005401b88110c960aba015c0150056001a00ac015006e20440058823000e01244058e1b00620164407831d054e08745df405984f2209c0058823003e207400a80231056012440585990bce059c2ad836b01321f9c0b88c770c8a19e43548e431c363174261869f102a054c0f6881f062a0c5c06885f8806f00dc00ac015000d01264fa8006806f09e441380231056001c00f881d006e012417681c1054e0adc407880b02a602b440f80930101012640a800b10461a14003801f156e1aac68c89bf07e20f5c0e084a5054e196c4074037902a002c411802310561a1400380491a3236444df803703820304153880b101e32441878273044d0126011882b04f2209c5c687c5102a002c4118007003e207417681c1054e0adc15c880f10161f9c0a9865b082627c46488599061616cc051881f09f613fc02c86330672205c1ba8a0a806f002c411802310561a1400386ab137e17740958bbf0426203c0e9820280570a9c0e040238db6001a005c0070016005637088288017002c37380068017008c0bd800b003e20740038015001606f2011c811001609e4413800700463054407802d02a1008e00580071016))) (q (q (ReplayFast.packedGroup 6 0xe198800281bf0ccc00140db865e000a06cc6db0005035632c800281a7198c00140d18d2e000a062c83103e102fe6f7816c817b16a4068407596ea01d2059c0190921027618a8baa812b13441d34025804a05d2044c27901a9020e30980c480ff10cc25d4079863a096203bc6790d8901ce154876280df164c1bf400d85360032025c5b710bd01161608e10807716d4396403985b6003a019c00f1151009603787f908be0e7a00fc279100900763428c5106221b12007c04510ee09e4484807f0072003c448802d107a0be44d387fb0066242c3df8966801f01fc019800f1216011443b803b000622f43eb801d107a007c0de817b01050076019800f1c761fec012801c808b00ec001804b028e012c13c8909008a20f403f800f112201cc48587bf0cfe06f400386ad098605ec04a81390ff603cc31c823f03f501ce025800f0a9600ec001868b0b82001c0bd81ae8097011441e807f048e012c31c8ab28097003c01d800305d21efc448890b029e001c3d182f306da1ffa022c40f001d009601d8025000500e6022800f0a7e00ec0018659007201dc32b804b00f221dc19780730342197a039c44505c5012e29f865900960ab403940798076000c0078045007201dc03c890b117a1f5c10d86d880f314fc32c86570b4619d403c84451a8a0b94365815b0afd01e62d18659073a18a45fc844313a101de4488039008a003c29f803b00061a940a886d10db226441c98965121619fc356807904de1e1441e842f08ca149c548404b82f2168c33980eb00ed00e6007804b107a169401d800306021b4401280390ff5012e468800f0a7e00ec001804b0d4a167c3db839f1986242c2ee85f30f7e2a543588bf91122130c28b800680b7159c001404b84f224242ce805b0096003c01d8003030a1f3202dc00f048e0542025c00f036a058c30086d6808b003c01d80030d261a545fc859f0139003e00782791211003e0228905001e20f401981b11215003e00780450076000c01980790db100ce01d80118da2000a007c0450076000c007806f0ff61b44012400f8076000c22f800f033e00cc044839e801f2414022803b000622f42c5807f001e016c17785e708ae28c401e8ceb0022012a03fc03b01ad01160228ab280cb0b0448440458076000c022805b8da2242a022c007107600ec00186d905d6259c17589050076000c36c8131117a1f5c17e82fb0c7234646758d910166101a01dc045007608d4042803b0f7e034c2a586790d3e19b435d88bd0fae0d04291805b107a003414386ab0bba311c35683f1008a091c7228a550612102c210876b0702215c64d88d0808b00ec0428d4f0089016e01d87bf0cf216dc23f40398302150c2df8b0d0c6a00e201dc90b0dbe0194448890b000e036420b805b107a1a4404287d7017e269c49c8411160e0aa40988877017a2414083835312ce08fc03f8bab00761bac1b183e303f215142d586b4817f016c05f883c81b30194448890b017a050c36f81310a6214bc26184fb0a06193448083630b0a001a05fc305150e21da02dc90b13fa036c032889112161aec0068085017a050c48286910fae04c44bf82f7060e0c2418282e110ee016c06c80bf02ce079202dc6bb001a1a44298852f0986140c3268cc9120217740ef862d0cd2236402d40d9964e2f9c06c40db80ca224448586bb001a02f40a189050d221f5c1238245049a27f40ef81310d72130c6768531052e1e0c6588cc7017f0f9c1f5855a817b0194448890b0d2217fc05e8df680cb242c04280db05d201942088143134e2a7441e80df10ed019606d82e9000e0b1c48580bf107a10f449c88770d760b1c1a0843d00ca030434281c703be084c0fd8c7d09f607844f882d701e62afc07d40db85fe036c4b380d281bf00b443940db93fa242a05fc90b11220bfc06d8891000e0ba435d800d12160bfc34288bd0fae27f40ef813114721b145c68e57174625fc30a823f048a0a5c1af82d10f261ea405f8531082e18ec06f859f0b6a185c5ab88d081bf1eec48581df117a241406f86b9067613841f185c7070a17c430f83e714f1037e346868f04c102fe26184d70d720f9405f40db92ce27f2022c89105fe1a1417586ad0986011406181eb008a224417582ff117a1f5c1a78287025a049c375834c808b224434282eb0d5a0bfc45e81430a96011200ec01d000d035e36c800281a310a436c863b18da000a04dc341000e026c04a835c816f13442f586a88137026c48240838d2e079415780f1042e020c447407383ca0b92011c62704721602006c279004601cc7088003004609e400688b3016e249c1d48679002a24242f386e701aa1aa2039c023016e09e4493858f002a242400688b300e6000c44d80d101ae220415383a9000e036c06f82f70b4e28cc48a40df854e0d8409582ed1831036e309813b028a0c9406240d988da107a06bc0231136000c0668db881ab13341d440d1804609e4006838c817314fc3c240b784f2003401185650dce14242ee800300460054484800d0aca1b8457c8932812f0bb444d407384f2236c2cd89268047005401185930b3a00342c480731146025c2f985be812f025c05b87df116902de33681a50d3e017204bc53f09f22ddc1a88003034a1b7c45a800709b6002c04b88a11152221c09c877d027a21b431381a30c2615fa04bc6790a7e) (ReplayFast.packedGroup 6 0x28427d80cf1b6e01a2067c001088e030c1fd8b01006d02f62e180010006111c21480c30552042c1fd84c301de34a41de83c507f2070c31d80bd0c4e13ec05680a080af027c001800d00021f3c4508279009202c433c85e70a6e26fc50a8adf03ea05ac26484d100ae1c4c0e780cf10d9027e00386e7013d02c6003800302261b9c05240198b1614dc00c818b02660142036c6e11215008e01180e280d70e740104007800e01b405880d101a601ac1a080030cf200342f3866d002a370c45e87d7107a2b7c0b384c7099e33f4030889101f2317408d8149054e06844a040d393ea02c2068c06d11c502c607d806d800601b4003c0b1000e032637082be800f000c05880070dc223243f1806b01a2044c00689430a8e21240b38599020629bc46e837b06ee16a45a38c5d070a1c4c3b783991ade245c2de882101e60522003c0c9001a034405880c3000e058c0b3802b04f9001e006806b0006162c5a388c90a6e0064089894d000e052415388c900322efc543815502ae21240b880db113a0cdc3258d70800f00340018007020e034a064c6e1016303ec0018113116a01ac06880c9029202c4001800d150e20cc08188a30b5216f43a888ab072635ba058c0cf00d602c400640db8d0a2e340b28c55075d02c650a85e9168e02c2067c16319960b22058c58b0a6e1f3c45080b1129a285438985dd1646130c35c864d0cee315444340c981f60324419800d00060b2413f80c30cda0b1401388ab0f9e22840538b4f0c5e228c07785a904fa05643e840c981f6003406485ab019e05ac0018027115618bc00681070f9e22845a382570506151c45181a71b66178406d40cf8192000c006802701ba22aa010c30f0cb627c4067802081bb0a0c45185971491032600680030b16001c29b81070f9e22845a380d302d60324443869101b61a0430b86c505ee0b842f081d300ad036e1e387130e4a037453e40c98d0a09cc1878c5513e2032407f40d380060034058894d078e1c4c3928a7d039e1a1406e40d1813e002c3708806813f000c04ac00b07bd0216187830b0826395c3bc406b84f233cc001806b00db19e4169800c80d7000c0428565003f1b8400f40578c2e1752003c4cb0bd2001a022c045113500ae15b802a807b0b3c1858371005e2a8c6ae817d07b1007e13c893280070364008800301ae003400f800b00ae0bbc2f38aad01f5007e01e801f0006035c006800b002a22d42f38033099a1ac445a87f104ee01ac43680d30552036c52e406b81a213342f388a10f9e08c404d863f11460254225858b06d603bc04f8225033a056c03580df02320b9201bc2831155000e0088002800f0ddc6394003806e01b471e8037007a035c00a803301c2177406081c71b8e002c3f781fb000e000a070cd99006502d60fd8213000e056c20240998cda030c08f403d802200f2045c2ab090101be0178b79011500f601e806d01c100f601e86f3013200f603780e10066035c00680b510921fa401e8a9a816b038401980d7001a02d407881b11b8e002c08b87ee816b038401980d7001a03c405a803d899a00f2037c0e1001a00cc06b80f1099a00f408b800b00dd038607080d6822f034407e40f18016032a070c49d00b9037e06882e0816b0b0435e4095812a179c5918c7308921aa41bd867d0e25026e2f38db2811b0014019406f8fe61fb404687ee80db000407d4057802a0e5a00fc00b003e03ea01bc00501f5000e001805700d500a610c80f0801b0034494809b0b5900366d8809b115e00a413c8927013622bc00682a710fa037c15b80e1016a210c06689eb0b12030c013806f00da00da070c09b115e003415b8843054e21f407080df0052045c3ee809b001a22bc153887d04f2249c07080df056e210c0148107024e027409280c317ba2e9c0c58dad006f00dc4824127813622bc00680df056e2d0c4214125801a026c45782a710fa037c15b884301c200a408388c30fba235c0178015120a133458b8aa3024204bc20e85308243153404e81b8822f230c37a8b43022d027604e846a822f071444b40e184f2249c04d88af001a0a9c43e82b71086230c3ee811701c217ac2f186e7020e046c67581830245046e107811b0482061c6f48c168237046c52a8120824719e426384ff021d048620387130146031a08dc249084a101a08bc09b01b222ba070c09b115e1b9c33c82311aa1003613c892711861f7406f827d02b205dc0b981551086003400a8905099a36b42e28b2303b22c141f781fd0bc6295438940df81361b9c457405781a2037c070400381a2000c02b40e181c20b8a087c831021d040e2ce810280af015c1704115800e0c7c1574113802a00e2088c411001f0004007410d9106324444e410987be0004084401f84f2007c00088b2821700e4084cadf1169025e04b893282070dc40b38a6e820308ac505877881ff1a1416c8b930d8d029636f88b4813f016c47b4053893a22cc45087cf0b32059c16780b10dbe22d463b85e715be386c04a81cb0992228c1c2860b00a61dbc05288aa804313ec04f802081fb07941b280e505c903ee00a803281ef00bc61e8a6481e706146f440f1808e07ea077c393073a32944554075862a01d2020caab0655001e020800681db03dc00340eb828a001a023c047000d0396072800681c3038400340e78d76148a071c6bb0679)) (q (ReplayFast.packedGroup 6 0xbc1d940858d360212012c2a90049000e05c8002807700ec00140918722000a045c819000500960128002810b2744001408382d2000a03fc0bb000501e66fb80028097012c00140739082000a038c5a1000501b6339800280d7167c001406987ea000a033cda300050196586800280c716fc001405f861a000a02bcd8b000501565ff800280a7268c001405180ce000a026c6d30005011e5338002808b13e40014041982a000a01fc5f3000500f62b08002807305ec00140318b6a000a013c6010005008e2ae80028043157c001401d8ac6000a00dc543000500662a08002802f0d440014013837a000a006c5b7000500262ff8002800f0604001400582a2000e00480fb000600242154003802a0024001869f00d9000e02980150026001400c80c3001221dc001883d005624e2001c0090026030c0028003020e009c48087d70cda0d04003800d0b32005c0c580511406127c1d2861b08d6385c25084fb0d8202a200bc341000a00243eb890b001a166400180271202005c26384cf00362244139841300d636e4042810111a2174c1ba8030803700240038d4e80330054004800700c9005e006800500062b7c22480170bca021200bc0030cf20014003800d0d5a2b7c22482f10bca1d6c3ab8071078d004e4718009800e004c22380170012000c01c88b50f9e228400680050036166400c827f003a0b3c01088870d0a2e34011853718aa1bb401e8845018e0b441888d48807b000c2238039002e2284009800d000a002400d8007116a008444386850b321f3c01182cf0a6e315437686fb0a0631e401e80c48047000c009800d000a111c004801b002e00e400388b5114200740108887171a1a142cc8023007e228c1b8802f00fe2bdc6ae83b707362c5420c87710622083c50586c4807f000c2238039002e008c45585bd0031008e0018017088e00e40038009116a004c4508005003600740068021110e1a142cc82cf0862140c0318dab017e12f41b8802f1ab9008634880fc803b00640038003088e00e400b803e8033001c0048003088e005c009801b034a026404a40178012005c37088c8802f002400e86e1000e006413f80030026003400284470012006c2cc812b0016201c16782a7004222743428b8d004614dc62a86fb0082211412b8b471686290c00b83788083000c0028c79154200f630b85ba8047000c009800d000a111c004801b0032002c40382a7004222745c68599059e09fc01188dd14862e6c6b94023854e01a2010c007001204ac009800d088e006c2cc831d004201e41b080eb010614dc0ad82148033002400c801d8dc21f8a00cc6e10026001422380090036000c01c8149004e00342cc8917003a006444e810d007a01ac46e40198012000c2238039000a006c009800d020e166416780070256009c48b802104ae2d1c5a18023003223742d480451bd2182c0204045830a061c2a688210c6e14d40e7403f81160f7a00ec0091c79004e00382c10025005e30b80b28027000c22380390aca0ea4004c007058200240d2869f0006111c01c800500ba002c0228005099a003400180091862166456f85e50bbe19e43568447007200fc00e8013002e013402a81b7056615443a4807f070900760048005099a00340018c310b322b7c2f285df0cf21ab42238039000e12cc0238123021e16e414e8b450ebe0074178403f80060014266800d001230c43e186790b322b7c2f285df0966043c28187fd00be19a46d685511062015c35684470072001c178801d007e278a02fc05f00110116029804480d316f43d54053854e001c0e040458fc2231c440800900a6033400380031b720112029c00d00d217942ef8009000a13341678b2300a501c627f80c480d3002400280910019002622380090009017e0028003001a19e4266883118621ab456f85e50bbe111c01c80070292015c1788c910109015e00284cd0006111c01c875b0eba0f1c39784ff17a601c409a4005800a00543738032808f16642a8818d089d00163738005000501060f28214806327c4187831301fd00860238020800b001c00a8039000900a61198c0513e2196c20980a30061008e00685990006001c04e854f005e290c05181208043347c08a40098036008c0038029008200844178009177d00860068003096620dc3e38835000e009c02b883f073a00846f04057800619e40068537046236b42ef85e506f6048c0e787128083006c014800b000e04ac26680030082030415b8adf0bba02d2029cb470e2501062e18007025603044eb80030cf2001c0ad805f046100a600d8023000619b434f80e68037000c01c801b1842212200dc0070036001c4ce88b503be03040fd802917ee03b435c4023800600e40114035896a0e4c40d40238aca27d401a4007800e1b9c07d827900060124011809f01620034000809b1145008e07d8057013e111c001800d000e000402980af0b86028405682a90c2601a40cf8073023a01041dc8022815b027c00080070142120c4558003001a111c02980af00ae170c06183fb019e02ac28580ef00ea206a050c00301621a7c00685e7013e02f405680a0817b030c2618108815b001c058869f001a179c0018679013e111c0008053015e015c05e85c3015a096c0ce81730391028600380b10d3e00342f380030cf2027c223800100a602bc02b80bd0852) (q (ReplayFast.packedGroup 5 0x201c05380c8800b001437088dc803b1b844fa884880231b9c005801100a60aec00a8909011209ec00d803703b10046000802b06820524009818b004a165433c8011099a05bc4d04013803600e40028015002604ac00e402b81161a7c0158052804b001400a802511a1007604a801c800b1b8413c86e700160012008c0010b262adc1008ade800b004401a8933005e001444d80970cfe00c426686af0bba018a002c0390062019c01d80051af500d600080250fc62324403802f13ea212405380411105008600d8020805f004c016c03100c5009601c802380360152008c0151212242c00880230082224445e887701d20362011c001002222440208877005a00ac0e04011800a00e40298357025200ec5fc40058d360042000c27900020054484805b00820012001c2410321000600a800500020104019807f000610bc03f804d0de201e2000c00b005e035c00280250082005406580330a8e017426680010e962ab42ee8abd06d6008a017c00b000a0054088804101960f7c3e78049004a00d402b80930b3a19e4309854700d6005c0b781850b0615fc1c98615005e01dc1b582f7045200f40b1803e80af16a4338862d00c50096309819f004a0aa42c3898a80930054002804100c1011e05787e8807f378c037807b172e1032008c0e505c635dc1dd400580221b7c008800501ad00de0238b04800b004400286e700160b140294035906602bc0348410800b001400a890b000e06944fa88b50002020a002c011002a27d400289a707f5001600280070b5600542a38065002a00cc03885dd0b56283c17789a707be00dc0558b01006a142c03a4011807e004402b403f80ae00fc370804880af00fc00a890900ae016e1b788b280af036401f893300ae00542a3806b0072019202bc03f00ae022c40240578cf200fc4408015121226a448a8d6900d900fe01f801100ae00540398033007e01740028087110620bc1778247069a0bdc02d815b01be0212043c00500ae01cc02e80150016021a02dc0d50a8e016c035857e810f00cc00080cb0fe61f0c12f405780e616ac0038057002a00cc2a380210195021664b8c64804701ac0114073807e0362010c03d00420dac2ee84cd157608c201fc01500e600cc01f807f009a01e41b58a8280e71b8401f406180660444065867900ba08c42ee807080af00540cc8072807f00fc00a83c10132021a01fc09b007e220c317854700d6015c0d38443010a227201fc09b0bba18bc00a85470cf208c40358017004e00fc0308bf91122110c6494071800e01c204dc06b00c502662a3803900a902561c581fa80db18bc2a385a9073a1f44036402f8b3a) (ReplayFast.packedGroup 4 0x16001400a8003001e001c0008bdf0195001e003800500060054007869f0e9626e401940038002000c06b40078002035a001c005002a00cc0008005093a000c5d6805c800700140068bad000e008445a4001800a000400a8111114200cc07a8011008e1f3c1ef8009014a004c05385930cf2005c049816f0312299407b8a430006103452a807d17360e542b78649011e211200bc001000a005408888a1006603d400880470f9e0f7c00480a50026029c1fd86df0062006c01c8063007a011403385dd06d60f8c507844f134a09dc21780810d360242009c00501190046002800d0022012c00a81110012029433c803307be02dc00983e3004e018a009c0050086128c00388a1199621b401488870d36039417282e302be0bdc01e84c112dd004600d80168013000400280150222228401980f5003a011c3e783df003e029c1fd8011019601fc00980790032130c00480930046020466d8aae804704140004009801200b200fc005002a00cc00880cb00fe01e4261845306d6017a00ec005002a0044065801b00a1004e002807f009e01e2008c005002a044407a869f00b2001400a8033000e008a002c04101b2022c0088013000a007a009c6e1110500160088013000200740c580050b2204cc00086e10fc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h14 h28 h44 h56 h58 h59 h64 h74 h81 h90 h94 h120 h122 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u17 := (R u81 Z811 81)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u89 := (R u121 (R u90 (R u81 Z1270 81) 90) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3954,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1094,(R u101 Z1941 101),(R u120 Z2791 120)⟩,⟨⟨(R Z360 u136 136),Z4047,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1352,Z2253,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z713 7),Z4132,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1558,Z2386,Z3352⟩,⟨(R u90 Z905 90),Z1737,Z2643,Z3670⟩⟩,⟨⟨⟨Z154,(R Z3973 u14 14),Z154,Z154⟩,(R u7 Z1139 7),(R Z2035 u56 56),(R Z2830 u56 56)⟩,⟨⟨Z494,Z4065,Z494,Z494⟩,(R Z1390 u89 89),Z2275,Z3166⟩,⟨⟨(R u71 Z751 71),Z4151,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1582,Z2432,Z3443⟩,⟨(R u81 Z958 81),(R (R Z1814 u67 67) u97 97),Z2675,Z3754⟩⟩,⟨⟨⟨Z287,Z3992,Z287,Z287⟩,Z1183,(R u121 Z2096 121),(R u57 Z2925 57)⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z4089,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,(R u90 Z1436 90),Z2325,Z3231⟩,⟨Z796,Z1606,(R u121 Z2519 121),Z3519⟩,⟨Z1005,Z1867,(R u120 Z2691 120),Z3868⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4011,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u120 Z1221 120),Z2185,(R u121 Z3037 121)⟩,⟨⟨Z628,Z4114,Z628,Z628⟩,(R (R Z1495 u89 89) u94 94),Z2365,(R u128 (R u120 Z3305 120) 128)⟩,⟨(R (R u81 Z859 81) u89 89),(R Z1653 u94 94),(R Z2591 u122 122),Z3608⟩,⟨(R u81 Z1050 81),(R u101 Z1896 101),Z2760,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3959,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1100 u150 150),(R u37 (R u7 Z1971 7) 37),(R u120 Z2795 120)⟩,⟨⟨(R u71 Z368 71),Z4051,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2258,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z722 7),Z4137,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1563,Z2394,Z3373⟩,⟨Z924,Z1755,Z2647,Z3694⟩⟩,⟨⟨⟨Z158,(R Z3978 u14 14),Z158,Z158⟩,(R u7 Z1146 7),(R u120 Z2054 120),Z2843⟩,⟨⟨Z500,Z4070,Z500,Z500⟩,(R u90 Z1422 90),(R u37 Z2284 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z765,Z4156,Z765,Z765⟩,Z1586,Z2450,Z3469⟩,⟨Z976,Z1822,(R u120 Z2679 120),Z3810⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3997,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1194,Z2122,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z4099,(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,Z1448,Z2335,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z800,Z1620,(R u121 (R u81 Z2532 81) 121),Z3546⟩,⟨Z1018,(R u37 Z1873 37),(R u37 Z2703 37),Z3901⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4016,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1225,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4118,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1502,Z2371,(R u128 Z3313 128)⟩,⟨Z880,(R u37 (R u1 Z1678 1) 37),Z2600,Z3632⟩,⟨Z1058,(R u37 Z1907 37),Z2772,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3964 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1123 u94 94),(R u101 (R u71 Z1997 71) 101),Z2799⟩,⟨⟨(R u1 Z402 1),Z4056,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1372,Z2264,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z736 71),Z4141,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1568,Z2408,Z3385⟩,⟨(R Z940 u17 17),(R (R Z1763 u66 66) u97 97),Z2655,Z3706⟩⟩,⟨⟨⟨Z163,Z3983,Z163,Z163⟩,(R u71 Z1163 71),(R u57 Z2067 57),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z515,Z4074,Z515,Z515⟩,Z1426,(R u37 Z2291 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨Z777,Z4161,Z777,Z777⟩,Z1594,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3475⟩,⟨Z989,(R (R Z1839 u44 44) u164 164),Z2683,Z3818⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4002,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1206 u56 56),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨⟨(R u74 Z575 74),Z4105,(R u74 Z575 74),(R u74 Z575 74)⟩,(R Z1469 u157 157),Z2346,(R u128 (R u120 Z3292 120) 128)⟩,⟨Z809,(R (R Z1630 u64 64) u160 160),Z2560,Z3555⟩,⟨Z1022,(R u37 Z1880 37),(R u37 Z2714 37),Z3911⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4038,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1229,Z2218,(R u128 Z3096 128)⟩,⟨⟨(R u74 Z685 74),Z4122,(R u74 Z685 74),(R u74 Z685 74)⟩,(R (R Z1521 u14 14) u26 26),Z2375,Z3321⟩,⟨(R u81 Z891 81),Z1726,Z2613,Z3645⟩,⟨Z1077,(R u37 Z1913 37),(R Z2777 u56 56),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3969 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1128 u94 94),Z2022,Z2821⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4060,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1376,Z2270,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z745 71),Z4146,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1577,Z2421,Z3424⟩,⟨(R u81 Z947 81),Z1788,Z2662,Z3746⟩⟩,⟨⟨⟨Z187,Z3988,Z187,Z187⟩,(R u71 Z1172 71),(R u57 Z2080 57),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z529,Z4079,Z529,Z529⟩,(R u90 Z1432 90),(R u101 Z2313 101),(R (R Z3209 u94 94) u122 122)⟩,⟨(R Z782 u14 14),Z1601,(R u57 Z2493 57),Z3500⟩,⟨(R (R Z995 u28 28) u148 148),Z1853,Z2687,Z3824⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4007,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1213,(R u74 Z2158 74),(R u121 Z3027 121)⟩,⟨⟨Z599,Z4109,Z599,Z599⟩,(R Z1473 u157 157),Z2356,(R u128 (R u120 Z3298 120) 128)⟩,⟨(R u81 (R u65 Z847 65) 81),(R u128 Z1641 128),(R (R Z2566 u58 58) u178 178),Z3601⟩,⟨(R (R Z1044 u5 5) u17 17),(R u101 Z1889 101),(R u101 Z2742 101),Z3923⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4042,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1256 u17 17) u26 26),Z2222,(R u57 Z3106 57)⟩,⟨⟨(R Z702 u94 94),Z4128,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1554,Z2381,Z3325⟩,⟨(R u81 Z897 81),Z1730,(R (R Z2619 u59 59) u179 179),Z3663⟩,⟨Z1087,(R u101 Z1937 101),Z2784,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3955,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1097 u150 150),Z1957,(R u120 Z2792 120)⟩,⟨⟨(R u71 Z363 71),Z4048,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1353,Z2254,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z714 7),Z4133,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1559,Z2388,Z3353⟩,⟨(R u90 Z908 90),Z1749,Z2644,Z3689⟩⟩,⟨⟨⟨Z155,(R Z3974 u14 14),Z155,Z155⟩,(R u7 Z1141 7),(R u120 Z2049 120),(R u120 Z2833 120)⟩,⟨⟨Z496,Z4067,Z496,Z496⟩,(R Z1391 u89 89),Z2276,Z3167⟩,⟨⟨Z754,Z4152,Z754,Z754⟩,Z1583,Z2435,Z3445⟩,⟨Z961,(R (R Z1817 u67 67) u97 97),Z2676,Z3756⟩⟩,⟨⟨⟨Z288,Z3993,Z288,Z288⟩,Z1184,(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨⟨Z546,Z4091,Z546,Z546⟩,Z1437,Z2329,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z797,Z1608,(R u121 (R u81 Z2523 81) 121),Z3522⟩,⟨Z1013,Z1868,(R u120 Z2692 120),Z3895⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4012,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1222,Z2188,(R u121 Z3038 121)⟩,⟨⟨Z629,Z4115,Z629,Z629⟩,(R (R Z1496 u89 89) u94 94),Z2366,(R u128 (R u120 Z3307 120) 128)⟩,⟨Z864,(R u37 (R u1 Z1666 1) 37),(R Z2592 u122 122),Z3610⟩,⟨Z1051,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2762,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3960 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1101 u150 150),(R u37 (R u7 Z1973 7) 37),Z2796⟩,⟨⟨Z386,Z4053,Z386,Z386⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2259,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z723 7),Z4138,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1564,Z2401,Z3380⟩,⟨Z926,(R (R Z1760 u66 66) u97 97),Z2649,Z3696⟩⟩,⟨⟨⟨Z159,(R Z3979 u14 14),Z159,Z159⟩,(R u7 Z1148 7),(R u120 Z2056 120),Z2858⟩,⟨⟨Z503,Z4071,Z503,Z503⟩,(R u90 Z1423 90),(R u37 Z2285 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z768,Z4157,Z768,Z768⟩,Z1590,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3470⟩,⟨Z977,Z1825,(R u120 Z2680 120),Z3811⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3998,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1196,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z4101,(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,Z1450,Z2340,(R u128 Z3246 128)⟩,⟨Z801,(R (R Z1627 u28 28) u160 160),Z2541,Z3548⟩,⟨Z1019,(R u37 Z1875 37),(R u37 Z2706 37),Z3905⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4034,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u120 Z1226 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3050⟩,⟨⟨(R u74 Z679 74),Z4119,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1504,Z2372,Z3318⟩,⟨Z883,Z1712,Z2601,Z3635⟩,⟨(R u81 Z1060 81),(R u37 Z1908 37),Z2773,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3965 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1124 u94 94),(R u101 (R u71 Z1999 71) 101),Z2804⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4057,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,Z1373,Z2265,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z739 71),Z4142,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1569,Z2409,Z3386⟩,⟨(R Z943 u17 17),Z1765,Z2656,Z3742⟩⟩,⟨⟨⟨Z164,Z3984,Z164,Z164⟩,(R u71 Z1167 71),(R u57 Z2070 57),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z519,Z4076,Z519,Z519⟩,Z1428,(R Z2299 u173 173),(R u128 Z3186 128)⟩,⟨⟨Z778,Z4165,Z778,Z778⟩,Z1595,Z2483,Z3489⟩,⟨(R (R Z991 u28 28) u148 148),(R (R Z1842 u44 44) u164 164),(R u120 Z2684 120),Z3820⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4003,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1209,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨⟨Z581,Z4106,Z581,Z581⟩,(R Z1470 u157 157),(R Z2351 u14 14),(R u128 Z3293 128)⟩,⟨Z810,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3557⟩,⟨Z1023,(R u37 Z1883 37),(R u37 Z2716 37),Z3915⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4039,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 Z1248 57),Z2219,(R u128 Z3097 128)⟩,⟨⟨(R u74 Z689 74),Z4123,(R u74 Z689 74),(R u74 Z689 74)⟩,(R (R Z1523 u14 14) u26 26),Z2376,Z3322⟩,⟨(R u90 (R u81 Z892 81) 90),Z1727,(R (R Z2615 u59 59) u179 179),Z3647⟩,⟨Z1080,(R u37 Z1914 37),(R u120 Z2780 120),Z3946⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3970 u14 14),Z141,Z141⟩,Z1129,Z2026,Z2824⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4062,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1384,Z2272,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z746 71),Z4147,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1579,Z2424,Z3425⟩,⟨Z948,Z1791,Z2663,Z3749⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3989,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u71 Z1175 71),(R u57 Z2083 57),(R u120 Z2908 120)⟩,⟨⟨Z538,Z4082,Z538,Z538⟩,(R u90 Z1433 90),(R u101 Z2317 101),Z3211⟩,⟨Z787,Z1602,(R u57 Z2499 57),Z3501⟩,⟨(R (R Z996 u28 28) u148 148),Z1859,Z2688,Z3825⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4008,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u120 Z1215 120),(R u74 Z2161 74),(R u121 Z3028 121)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4111,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1487,Z2359,(R u128 (R u120 Z3299 120) 128)⟩,⟨(R u81 (R u65 Z849 65) 81),(R u128 Z1642 128),(R (R Z2567 u58 58) u178 178),Z3602⟩,⟨(R (R Z1046 u5 5) u17 17),(R u101 Z1891 101),Z2748,Z3925⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4043,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u90 (R u74 Z1328 74) 90),Z2250,(R u57 Z3110 57)⟩,⟨⟨Z705,Z4129,Z705,Z705⟩,Z1555,Z2382,Z3327⟩,⟨(R u90 (R u81 Z899 81) 90),Z1732,(R (R Z2620 u59 59) u179 179),Z3665⟩,⟨Z1089,(R u101 Z1938 101),Z2786,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3957,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R Z1098 u150 150),Z1958,(R u120 Z2793 120)⟩,⟨⟨(R u71 Z366 71),Z4049,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1355,Z2256,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z716 7),Z4134,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1560,Z2389,Z3359⟩,⟨Z917,Z1750,Z2645,Z3690⟩⟩,⟨⟨⟨Z156,(R Z3975 u14 14),Z156,Z156⟩,(R u7 Z1143 7),(R u120 Z2051 120),(R u120 Z2837 120)⟩,⟨⟨Z497,Z4068,Z497,Z497⟩,(R Z1393 u89 89),(R u37 Z2278 37),Z3168⟩,⟨⟨Z758,Z4153,Z758,Z758⟩,Z1584,Z2437,Z3446⟩,⟨Z970,Z1818,Z2677,Z3757⟩⟩,⟨⟨⟨Z289,Z3994,Z289,Z289⟩,Z1187,(R (R Z2112 u73 73) u97 97),(R u57 Z2927 57)⟩,⟨⟨Z551,Z4093,Z551,Z551⟩,Z1445,Z2330,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z798,Z1609,(R u121 Z2525 121),Z3524⟩,⟨Z1014,Z1869,Z2693,(R Z3897 u14 14)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4014,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u120 Z1223 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨⟨Z635,Z4116,Z635,Z635⟩,(R (R Z1498 u89 89) u94 94),Z2367,(R u128 (R u120 Z3308 120) 128)⟩,⟨Z876,(R u37 (R u1 Z1672 1) 37),(R Z2593 u122 122),Z3612⟩,⟨(R u81 Z1054 81),Z1905,Z2770,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3961 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1102 u150 150),(R u37 (R u7 Z1974 7) 37),Z2797⟩,⟨⟨(R u1 Z398 1),Z4054,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2260,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z725 7),Z4139,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1565,Z2404,Z3382⟩,⟨Z935,(R (R Z1761 u66 66) u97 97),Z2650,Z3701⟩⟩,⟨⟨⟨Z160,Z3980,Z160,Z160⟩,(R u7 Z1149 7),(R u120 Z2057 120),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z509,Z4072,Z509,Z509⟩,(R u90 Z1424 90),(R u37 Z2287 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨Z775,Z4159,Z775,Z775⟩,Z1591,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3472⟩,⟨Z980,Z1831,Z2681,Z3814⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4000,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1199,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4103,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1451,Z2341,Z3263⟩,⟨Z802,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2547,Z3550⟩,⟨Z1020,(R u37 Z1876 37),(R u37 Z2710 37),Z3907⟩⟩,⟨⟨⟨Z334,Z4035,Z334,Z334⟩,(R u120 Z1227 120),Z2205,Z3052⟩,⟨⟨Z680,Z4120,Z680,Z680⟩,Z1509,Z2373,Z3319⟩,⟨(R (R Z885 u17 17) u26 26),Z1723,Z2606,Z3641⟩,⟨(R u81 Z1067 81),(R u37 Z1910 37),(R Z2774 u56 56),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3966 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1126 u94 94),(R u101 (R u71 Z2000 71) 101),Z2806⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4058,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1374,Z2267,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z740 71),Z4144,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1571,Z2414,Z3388⟩,⟨(R u81 Z944 81),Z1773,Z2657,Z3743⟩⟩,⟨⟨⟨Z185,Z3985,Z185,Z185⟩,(R u71 Z1169 71),(R u57 Z2074 57),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z525,Z4077,Z525,Z525⟩,Z1429,(R u101 Z2304 101),(R u128 Z3187 128)⟩,⟨⟨(R Z779 u14 14),Z4166,(R Z779 u14 14),(R Z779 u14 14)⟩,Z1597,Z2488,Z3495⟩,⟨(R (R Z992 u28 28) u148 148),(R (R Z1843 u44 44) u164 164),(R u120 Z2685 120),Z3821⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4005,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1210,(R u74 Z2150 74),(R u121 Z2942 121)⟩,⟨⟨(R u74 Z588 74),Z4107,(R u74 Z588 74),(R u74 Z588 74)⟩,(R Z1471 u157 157),(R Z2353 u14 14),(R u128 (R u120 Z3295 120) 128)⟩,⟨(R u81 (R u65 Z840 65) 81),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3559⟩,⟨Z1025,(R u37 Z1885 37),(R Z2722 u181 181),Z3918⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4040,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1251 57),Z2220,(R Z3102 u122 122)⟩,⟨⟨(R u74 Z691 74),Z4126,(R u74 Z691 74),(R u74 Z691 74)⟩,(R (R Z1525 u14 14) u26 26),Z2378,Z3323⟩,⟨(R u81 Z894 81),Z1728,(R (R Z2616 u59 59) u179 179),Z3651⟩,⟨Z1081,(R u101 Z1932 101),(R u120 Z2781 120),Z3948⟩⟩⟩,⟨⟨⟨⟨Z152,(R Z3971 u14 14),Z152,Z152⟩,(R u7 Z1135 7),Z2029,(R Z2827 u56 56)⟩,⟨⟨(R u74 (R (R Z488 u66 66) u73 73) 74),Z4063,(R u74 (R (R Z488 u66 66) u73 73) 74),(R u74 (R (R Z488 u66 66) u73 73) 74)⟩,(R Z1388 u89 89),Z2273,Z3155⟩,⟨⟨(R u71 Z748 71),Z4148,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1580,Z2427,Z3427⟩,⟨Z950,Z1799,Z2667,Z3752⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3990,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1177,Z2086,(R u57 Z2923 57)⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z4085,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,(R u90 Z1434 90),(R u101 Z2320 101),Z3225⟩,⟨Z788,Z1603,(R Z2511 u17 17),Z3505⟩,⟨Z998,Z1865,Z2689,Z3854⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4009,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u120 Z1217 120),(R Z2164 u122 122),(R u121 Z3029 121)⟩,⟨⟨(R (R Z623 u5 5) u14 14),Z4112,(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,Z1488,Z2361,(R u128 (R u120 Z3301 120) 128)⟩,⟨(R u81 (R u65 Z853 65) 81),(R u128 Z1650 128),(R Z2588 u122 122),Z3603⟩,⟨(R (R Z1048 u5 5) u17 17),(R u101 Z1892 101),Z2753,Z3927⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4044,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2251,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z707 7),Z4130,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1556,Z2383,Z3328⟩,⟨(R u90 Z901 90),Z1734,Z2641,Z3666⟩,⟨Z1091,(R u101 Z1939 101),Z2788,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3958,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1099 u150 150),(R u37 (R u7 Z1962 7) 37),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z367 71),Z4050,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1358,Z2257,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z720 7),Z4135,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1562,Z2392,Z3372⟩,⟨Z922,Z1752,Z2646,Z3691⟩⟩,⟨⟨⟨Z157,(R Z3977 u14 14),Z157,Z157⟩,(R u7 Z1145 7),(R u120 Z2053 120),(R u120 Z2839 120)⟩,⟨⟨Z499,Z4069,Z499,Z499⟩,(R u90 Z1421 90),(R u37 Z2281 37),Z3178⟩,⟨⟨Z764,Z4155,Z764,Z764⟩,Z1585,Z2439,Z3449⟩,⟨Z973,Z1819,(R u120 Z2678 120),Z3767⟩⟩,⟨⟨⟨Z293,Z3996,Z293,Z293⟩,Z1193,Z2117,(R u57 Z2928 57)⟩,⟨⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z4097,(R (R (R Z567 u10 10) u28 28) u140 140),(R (R (R Z567 u10 10) u28 28) u140 140)⟩,Z1447,Z2332,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z799,Z1614,(R u121 (R u81 Z2529 81) 121),Z3545⟩,⟨Z1017,Z1870,Z2700,Z3899⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4015,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u120 Z1224 120),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4117,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R Z1499 u89 89),Z2370,(R u128 (R u120 Z3310 120) 128)⟩,⟨Z877,(R u37 (R u1 Z1677 1) 37),Z2594,Z3613⟩,⟨(R u81 Z1056 81),(R u37 Z1906 37),Z2771,(R Z3939 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3963 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1121,(R u101 (R u71 Z1988 71) 101),Z2798⟩,⟨⟨(R u1 Z401 1),Z4055,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2263,(R u121 Z3137 121)⟩,⟨⟨(R Z728 u143 143),Z4140,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1566,Z2406,Z3384⟩,⟨(R Z938 u17 17),(R (R Z1762 u66 66) u97 97),Z2651,Z3704⟩⟩,⟨⟨⟨Z161,Z3982,Z161,Z161⟩,(R Z1151 u151 151),Z2064,(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z512,Z4073,Z512,Z512⟩,Z1425,(R u37 Z2290 37),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨Z776,Z4160,Z776,Z776⟩,Z1592,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3473⟩,⟨Z982,Z1837,Z2682,Z3816⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4001,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1205 u56 56),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z4104,(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,Z1452,Z2343,(R u128 Z3291 128)⟩,⟨Z807,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2551,Z3551⟩,⟨Z1021,(R u37 Z1879 37),(R u37 Z2712 37),Z3909⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4036,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u120 Z1228 120),Z2217,(R u128 Z3084 128)⟩,⟨⟨(R u74 Z683 74),Z4121,(R u74 Z683 74),(R u74 Z683 74)⟩,Z1515,Z2374,Z3320⟩,⟨(R (R Z889 u17 17) u26 26),Z1724,Z2610,Z3644⟩,⟨Z1076,(R u37 Z1911 37),(R Z2776 u56 56),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3968 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1127 u94 94),Z2011,Z2817⟩,⟨⟨(R u74 Z479 74),Z4059,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1375,Z2269,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z742 71),Z4145,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1572,Z2420,Z3390⟩,⟨(R u81 Z945 81),Z1787,Z2661,Z3745⟩⟩,⟨⟨⟨Z186,Z3987,Z186,Z186⟩,(R u71 Z1171 71),(R u57 Z2076 57),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z526,Z4078,Z526,Z526⟩,(R u90 Z1431 90),(R u101 Z2311 101),(R u128 Z3198 128)⟩,⟨⟨(R Z780 u14 14),Z4167,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1598,(R u57 Z2490 57),Z3496⟩,⟨(R (R Z994 u28 28) u148 148),(R (R Z1844 u44 44) u164 164),(R u120 Z2686 120),Z3823⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4006,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u120 Z1212 120),(R u74 Z2152 74),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨Z597,Z4108,Z597,Z597⟩,(R Z1472 u157 157),(R Z2354 u14 14),(R u128 Z3296 128)⟩,⟨(R u81 (R u65 Z843 65) 81),(R u128 Z1639 128),(R (R Z2565 u58 58) u178 178),Z3599⟩,⟨Z1032,(R u37 (R Z1888 u5 5) 37),(R u101 Z2736 101),Z3921⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4041,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1254 57),Z2221,Z3105⟩,⟨⟨(R u74 Z696 74),Z4127,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1553,Z2379,Z3324⟩,⟨(R u90 (R u81 Z895 81) 90),Z1729,(R (R Z2618 u59 59) u179 179),Z3661⟩,⟨Z1083,(R u101 Z1936 101),(R u120 Z2783 120),Z3949⟩⟩⟩,⟨⟨⟨⟨Z153,(R Z3972 u14 14),Z153,Z153⟩,(R u7 Z1137 7),(R Z2034 u56 56),(R Z2829 u56 56)⟩,⟨⟨Z493,Z4064,Z493,Z493⟩,(R Z1389 u89 89),Z2274,Z3158⟩,⟨⟨(R u71 Z749 71),Z4150,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1581,Z2430,Z3430⟩,⟨Z952,(R (R Z1813 u67 67) u97 97),(R u120 Z2674 120),Z3753⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3991,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1182,(R u121 Z2093 121),(R u57 Z2924 57)⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z4087,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,(R u90 Z1435 90),(R u101 Z2322 101),Z3226⟩,⟨Z790,Z1604,(R u121 Z2516 121),Z3506⟩,⟨Z1001,Z1866,(R u120 Z2690 120),Z3866⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4010,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1220,Z2170,(R u121 Z3036 121)⟩,⟨⟨(R (R Z624 u5 5) u14 14),Z4113,(R (R Z624 u5 5) u14 14),(R (R Z624 u5 5) u14 14)⟩,(R (R Z1494 u89 89) u94 94),Z2362,(R u128 (R u120 Z3304 120) 128)⟩,⟨(R u81 (R u65 Z856 65) 81),(R u128 Z1651 128),(R Z2589 u122 122),Z3604⟩,⟨(R (R Z1049 u5 5) u17 17),(R u101 Z1895 101),Z2758,Z3929⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4045,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1341,Z2252,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z710 7),Z4131,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1557,Z2385,Z3351⟩,⟨Z903,Z1735,Z2642,Z3668⟩,⟨Z1093,(R u101 Z1940 101),(R u120 Z2790 120),Z3953⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
