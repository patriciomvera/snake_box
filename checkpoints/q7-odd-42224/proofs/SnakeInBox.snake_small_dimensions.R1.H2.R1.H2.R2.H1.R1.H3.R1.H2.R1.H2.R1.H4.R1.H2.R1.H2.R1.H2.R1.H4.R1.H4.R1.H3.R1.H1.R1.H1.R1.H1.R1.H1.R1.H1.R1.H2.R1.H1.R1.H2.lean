import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2446897 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3375457) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 126459138850916) (lf 55528088969251) (lf 55528088969251)) (lf 5436448781) (lf 62129722712165)) (node (node (lf 9961593105864873607174) (lf 1695751) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944579064430763) (lf 972894631594852500) (lf 141303419347121)) (node (node (lf 117110136283283) (lf 1753128) (lf 117110136283283) (lf 117110136283283)) (lf 3959840803) (lf 121510733455517) (lf 140754468946156)) (node (node (lf 1286173) (lf 589891) (lf 1286173) (lf 1286173)) (lf 17248428193) (lf 13134550210374361710628) (lf 3359011))) (node (node (node (lf 78582687194285503361908741) (lf 3457383) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125905692565637) (lf 778319) (lf 132507057873125)) (node (node (lf 3288604689) (lf 16912449543) (lf 3288604689) (lf 3288604689)) (lf 130303739076749) (lf 53332287234073) (lf 1007667)) (node (node (lf 10256524826167014998022) (lf 123156845821996) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 99517749035156) (lf 9298154428528259072156) (lf 141303956250849)) (node (node (lf 4228128799) (lf 2031683) (lf 4228128799) (lf 4228128799)) (lf 55530505183301) (lf 61029808136231) (lf 3178801))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (lf 100617059360931) (lf 132506252353741) (lf 9298240007368016167116)) (node (node (lf 1812127763) (lf 125354526933016) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 6107586587) (lf 140754200363224)) (node (node (lf 1677893641) (lf 125356405981236) (lf 1677893641) (lf 1677893641)) (lf 3691323417) (lf 53332555735073) (lf 3490053)) (node (node (lf 1318945) (lf 1753167) (lf 1318945) (lf 1318945)) (lf 1630279) (lf 1071983720075411622) (lf 3547567))) (node (node (node (lf 24740957921293) (lf 10201653272) (lf 24740957921293) (lf 24740957921293)) (lf 1400875) (lf 1744981) (lf 1076488969238724782)) (node (node (lf 46732801122323) (lf 123155772080156) (lf 46732801122323) (lf 46732801122323)) (lf 62125695672337) (lf 68725718605909) (lf 16980599003)) (node (node (lf 32437673631771) (lf 131953610063926) (lf 32437673631771) (lf 32437673631771)) (lf 4228341815) (lf 1859683) (lf 3211543)) (node (node (lf 15100813457) (lf 125358553464916) (lf 15100813457) (lf 15100813457)) (lf 876611) (lf 131957033582820) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 24741763391493) (lf 131956831289446) (lf 24741763391493) (lf 24741763391493)) (lf 14832771277) (lf 59930565189677)) (node (node (lf 1302663) (lf 1753095) (lf 1302663) (lf 1302663)) (lf 59926403964965) (lf 122610110881943) (lf 9445818464107210014928)) (node (node (lf 99516071190661) (lf 16107044904) (lf 99516071190661) (lf 99516071190661)) (lf 12148170915) (lf 123709890928797) (lf 7449862207)) (node (node (lf 10478164982626875768844) (lf 14227767363) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 140750240481440) (lf 128108474425541) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3375473) (lf 13221568645) (lf 13221568645)) (lf 1026915284114751620) (lf 1827023) (lf 130307900350637)) (node (node (lf 9731940489) (lf 94568200896536) (lf 9731940489) (lf 9731940489)) (lf 1062946280693907596) (lf 136904298930391) (lf 13651140118577370775602)) (node (node (lf 100615985504407) (lf 16644407340) (lf 100615985504407) (lf 100615985504407)) (lf 4228309031) (lf 6510338079) (lf 1157563659344281824)) (node (node (lf 6375596055) (lf 647240) (lf 6375596055) (lf 6375596055)) (lf 55531042086981) (lf 108203214755541699262988326) (lf 3506485))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (lf 819750800901554310) (lf 1008921229322190992) (lf 1957999)) (node (node (lf 14161191059) (lf 138548666662936) (lf 14161191059) (lf 14161191059)) (lf 12819226795) (lf 16846135515) (lf 140754200363224)) (node (node (lf 88520954929301) (lf 138550545711156) (lf 88520954929301) (lf 88520954929301)) (lf 11584834533905444192282) (lf 12986944728738332016672) (lf 3178765)) (node (node (lf 53328528777233) (lf 15301640271) (lf 53328528777233) (lf 53328528777233)) (lf 1035941177349128326) (lf 57731273498665) (lf 3227975))) (node (node (node (lf 9887797112474236461060) (lf 1105960) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 58827831894059) (lf 12544200349672429731860) (lf 13577312605488510992464)) (node (node (lf 46730922074117) (lf 16644276252) (lf 46730922074117) (lf 46730922074117)) (lf 132503030849709) (lf 68725987057749) (lf 1135045110511911098)) (node (node (lf 50031738707987) (lf 13087752250) (lf 50031738707987) (lf 50031738707987)) (lf 4228309023) (lf 7181492323) (lf 3490073)) (node (node (lf 87650737709102135901454371) (lf 138552693194836) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1679555) (lf 7315742763) (lf 3244369)))) (node (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 55528088969221) (lf 138554572243056) (lf 55528088969221) (lf 55528088969221)) (lf 15906480325) (lf 62129722662957)) (node (node (lf 1695919) (lf 15301640199) (lf 1695919) (lf 1695919)) (lf 11068532859376786292748) (lf 999917878962176150) (lf 9445818464106941382832)) (node (node (lf 117108525670533) (lf 100067101294636) (lf 117108525670533) (lf 117108525670533)) (lf 12282388627) (lf 139103053717709) (lf 1720442135247568958)) (node (node (lf 121506840682645) (lf 15033172035) (lf 121506840682645) (lf 121506840682645)) (lf 680003) (lf 128108474179749) (lf 3506473))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (lf 25841275035683) (lf 62127843418185) (lf 132507057823917)) (node (node (lf 10805715081) (lf 10201096216) (lf 10805715081) (lf 10805715081)) (lf 3288719399) (lf 123709622493337) (lf 1859795)) (node (node (lf 118209782145171) (lf 12080144436) (lf 118209782145171) (lf 118209782145171)) (lf 100617327796375) (lf 1008928926708908190) (lf 3252619)) (node (node (lf 12819112095) (lf 15033172040) (lf 12819112095) (lf 12819112095)) (lf 97926681079912863791333380) (lf 131407277777063) (lf 3211577))) (node (node (node (lf 40134926016521) (lf 3359103) (lf 40134926016521) (lf 40134926016521)) (lf 57727649128487) (lf 5704933395) (lf 62129856897071)) (node (node (lf 12013756563) (lf 100066027552796) (lf 12013756563) (lf 12013756563)) (lf 16040583343) (lf 14967070875) (lf 8389615707)) (node (node (lf 88520954912905) (lf 12214403126) (lf 88520954912905) (lf 88520954912905)) (lf 11585104749883086422042) (lf 141302345474265) (lf 3162383)) (node (node (lf 10805829785) (lf 16107044943) (lf 10805829785) (lf 10805829785)) (lf 99135754527527676485877828) (lf 62129454227529) (lf 3408201))) (node (node (node (lf 112711552868493) (lf 12080701492) (lf 112711552868493) (lf 112711552868493)) (lf 102815948431523) (lf 121510599237843) (lf 13577312604388730732592)) (node (node (lf 46732801187861) (lf 12214255656) (lf 46732801187861) (lf 46732801187861)) (lf 132503030833297) (lf 68725718556749) (lf 208915598884956)) (node (node (lf 102814874558611) (lf 116560715481146) (lf 102814874558611) (lf 102814874558611)) (lf 12819325087) (lf 15369789603) (lf 3244315)) (node (node (lf 15235063971) (lf 16107880560) (lf 15235063971) (lf 15235063971)) (lf 1925327) (lf 15906726115) (lf 3424597)))) (node (node (node (node (lf 4630585349) (lf 3539301) (lf 4630585349) (lf 4630585349)) (lf 125905692565667) (lf 15906480269) (lf 68726792429645)) (node (node (lf 5435957261) (lf 16107044871) (lf 5435957261) (lf 5435957261)) (lf 95119232770189) (lf 1777753) (lf 974931)) (node (node (lf 7822230220957885309074) (lf 11543314476) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1387137825643986964) (lf 9298167940976811344076) (lf 17249050873)) (node (node (lf 990879889489084556) (lf 15435874371) (lf 990879889489084556) (lf 990879889489084556)) (lf 1728707) (lf 1044961022799544484) (lf 3326251))) (node (node (node (lf 73735) (lf 3424627) (lf 73735) (lf 73735)) (lf 56628540153895) (lf 62127843385361) (lf 139104127590605)) (node (node (lf 14027071633) (lf 13892780056) (lf 14027071633) (lf 14027071633)) (lf 4228243495) (lf 1008925627905638552) (lf 974951)) (node (node (lf 7896026202252887867526) (lf 13893009460) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 100617260679318) (lf 53332690051161) (lf 3350935)) (node (node (lf 14966579355) (lf 2031688) (lf 14966579355) (lf 14966579355)) (lf 125907840311429) (lf 1071984270166999238) (lf 3473723))) (node (node (node (lf 79174032212100) (lf 3473791) (lf 79174032212100) (lf 79174032212100)) (lf 7046766629) (lf 14698602707) (lf 132507192090799)) (node (node (lf 15944596496403) (lf 10469572636) (lf 15944596496403) (lf 15944596496403)) (lf 62125695688749) (lf 1810525) (lf 1007675)) (node (node (lf 972861642219094152) (lf 14362787894) (lf 972861642219094152) (lf 972861642219094152)) (lf 1126004372998078618) (lf 9445746397716005191840) (lf 3293455)) (node (node (lf 10805813393) (lf 16912449615) (lf 10805813393) (lf 10805813393)) (lf 99135754527527676485861384) (lf 132506789404901) (lf 3195211))) (node (node (node (lf 918828892453707908) (lf 12483354682) (lf 918828892453707908) (lf 918828892453707908)) (lf 129205167055019) (lf 119311307415701) (lf 141303419363561)) (node (node (lf 99516071190675) (lf 589864) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 123709890978005) (lf 141304224768221)) (node (node (lf 120409073868947) (lf 126456320278586) (lf 120409073868947) (lf 120409073868947)) (lf 105015911309471) (lf 1876069) (lf 3522845)) (node (node (lf 8338730055520019054755) (lf 126458870415456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1053962173398220994) (lf 16040943787) (lf 3359067))))) (node (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 55528357404707) (lf 131956697071716) (lf 55528357404707) (lf 55528357404707)) (lf 7315497029) (lf 68727060930667)) (node (node (lf 1187975) (lf 1695879) (lf 1187975) (lf 1187975)) (lf 1053944579064422562) (lf 990909030104334484) (lf 132507057660081)) (node (node (lf 86321931657349) (lf 15033172008) (lf 86321931657349) (lf 86321931657349)) (lf 3959840787) (lf 139103053766813) (lf 140754468946140)) (node (node (lf 18143888236557) (lf 1597512) (lf 18143888236557) (lf 18143888236557)) (lf 12752126112) (lf 13134568224772871192612) (lf 3457315))) (node (node (node (lf 9463472261) (lf 3359083) (lf 9463472261) (lf 9463472261)) (lf 125906229436549) (lf 909391) (lf 139104396091627)) (node (node (lf 5436088337) (lf 16912539772) (lf 5436088337) (lf 5436088337)) (lf 792728653582860428) (lf 123709622509781) (lf 811091)) (node (node (lf 10256632915856606773254) (lf 125355869110316) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 99517749035156) (lf 9298167940976408625308) (lf 17249018097)) (node (node (lf 6375612447) (lf 2031811) (lf 6375612447) (lf 6375612447)) (lf 55531042054213) (lf 65427854647335) (lf 3375413))) (node (node (node (lf 1237127) (lf 3375485) (lf 1237127) (lf 1237127)) (lf 127005338427555) (lf 132505178579089) (lf 8855504637150434525356)) (node (node (lf 10134659219) (lf 126454038577176) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 104576584825608357357961242) (lf 17181909224)) (node (node (lf 2214797321) (lf 126455917625396) (lf 2214797321) (lf 2214797321)) (lf 3557105689) (lf 12986944728738600517712) (lf 3514795)) (node (node (lf 53328528793625) (lf 1753295) (lf 53328528793625) (lf 53328528793625)) (lf 12027628456416746422278) (lf 1908841) (lf 3178821))) (node (node (node (lf 42334217707533) (lf 10469212167) (lf 42334217707533) (lf 42334217707533)) (lf 32438747504683) (lf 46734814781461) (lf 1974385)) (node (node (lf 15944596496389) (lf 125354795368476) (lf 15944596496389) (lf 15944596496389)) (lf 62125695639569) (lf 51133398294557) (lf 16980598971)) (node (node (lf 32437539397651) (lf 16644489270) (lf 32437539397651) (lf 32437539397651)) (lf 4228341807) (lf 6913040483) (lf 3277079)) (node (node (lf 8264866511433774596240) (lf 126458065109076) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 876635) (lf 136355549880550) (lf 3440973)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 16644882534) (lf 55528357437477) (lf 55528357437477)) (lf 15906513101) (lf 68726792478765)) (node (node (lf 1433735) (lf 1753223) (lf 1433735) (lf 1433735)) (lf 11068262641749675245580) (lf 119311441649815) (lf 9445818464107210014896)) (node (node (lf 117108257235077) (lf 2031656) (lf 117108257235077) (lf 117108257235077)) (lf 12148170899) (lf 139103322218701) (lf 1720442135784570974)) (node (node (lf 88521223397525) (lf 14228676692) (lf 88521223397525) (lf 88521223397525)) (lf 17181311136) (lf 128108474425509) (lf 3375401))) (node (node (node (lf 10000375941) (lf 3408241) (lf 10000375941) (lf 10000375941)) (lf 1026919682161262724) (lf 1958095) (lf 139104127639725)) (node (node (lf 10805715085) (lf 98966247473176) (lf 10805715085) (lf 10805715085)) (lf 1062944631225090188) (lf 123709622509721) (lf 2056419)) (node (node (lf 118208171548823) (lf 138550008840236) (lf 118208171548823) (lf 118208171548823)) (lf 93696104730988573316399126) (lf 6376087583) (lf 3162371)) (node (node (lf 6375858207) (lf 1695816) (lf 6375858207) (lf 6375858207)) (lf 55530505150469) (lf 108203214782563847118569510) (lf 3522869))) (node (node (node (lf 40133315338245) (lf 3473789) (lf 40133315338245) (lf 40133315338245)) (lf 1035923583015338118) (lf 1080978823360118928) (lf 62129856929895)) (node (node (lf 10403111059) (lf 10469310492) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 14832853147) (lf 2056315)) (node (node (lf 84122774184073) (lf 102266795671606) (lf 84122774184073) (lf 84122774184073)) (lf 11585104751532957909034) (lf 12986944727638820388896) (lf 3195149)) (node (node (lf 53328528744465) (lf 15302516836) (lf 53328528744465) (lf 53328528744465)) (lf 40136939708425) (lf 62129454243913) (lf 3260743))) (node (node (node (lf 9887797121270329483268) (lf 11543085063) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10994736874783114616866) (lf 12544182333624451366932) (lf 13577312605488510992432)) (node (node (lf 46732801155093) (lf 138548935098396) (lf 46732801155093) (lf 46732801155093)) (lf 16174686383) (lf 53332555767837) (lf 2072701)) (node (node (lf 10404368998033204142098) (lf 12482838586) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11732412989545260630046) (lf 6913024035) (lf 3522841)) (node (node (lf 11208532131) (lf 15034138720) (lf 11208532131) (lf 11208532131)) (lf 1794253) (lf 7449960491) (lf 3342673)))) (node (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 16913465468) (lf 55528894341157) (lf 55528894341157)) (lf 13758931085) (lf 68727060930637)) (node (node (lf 927837191354318982) (lf 15301927012) (lf 927837191354318982) (lf 927837191354318982)) (lf 11068532857727317475340) (lf 972895731106496662) (lf 9445818463007429755056)) (node (node (lf 117110136348821) (lf 102266124582956) (lf 117110136348821) (lf 117110136348821)) (lf 12550824099) (lf 121510330736797) (lf 1720439936224313406)) (node (node (lf 720662262378037388) (lf 15033983072) (lf 720662262378037388) (lf 720662262378037388)) (lf 811075) (lf 130307497435301) (lf 3522857))) (node (node (node (lf 13221666949) (lf 3506545) (lf 13221666949) (lf 13221666949)) (lf 30239321546787) (lf 62128917192781) (lf 139104396091597)) (node (node (lf 11879456905) (lf 13087473688) (lf 11879456905) (lf 11879456905)) (lf 4228259887) (lf 136903762026649) (lf 1859763)) (node (node (lf 118209782210711) (lf 13087703092) (lf 118209782210711) (lf 118209782210711)) (lf 105015642742935) (lf 1008928926440472734) (lf 3285391)) (node (node (lf 14966595743) (lf 15301640264) (lf 14966595743) (lf 14966595743)) (lf 97926681115943859833552900) (lf 128108608413863) (lf 3359035))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (lf 3288670245) (lf 14430150867) (lf 7584210991)) (node (node (lf 14161240211) (lf 102265050841116) (lf 14161240211) (lf 14161240211)) (lf 8781505959783715651750) (lf 14698569883) (lf 8389615675)) (node (node (lf 119307817394325) (lf 12214460470) (lf 119307817394325) (lf 119307817394325)) (lf 138001528610971) (lf 123709890961569) (lf 3211535)) (node (node (lf 15100813471) (lf 16107823216) (lf 15100813471) (lf 15100813471)) (lf 99135754491495030974873608) (lf 62129454227497) (lf 3424585))) (node (node (node (lf 95118293049477) (lf 12214255623) (lf 95118293049477) (lf 95118293049477)) (lf 129204227498147) (lf 119311307530437) (lf 141303419363565)) (node (node (lf 46732801122309) (lf 12482723880) (lf 46732801122309) (lf 46732801122309)) (lf 16174686353) (lf 68725718556701) (lf 1711436586065690716)) (node (node (lf 120407060603027) (lf 14362820666) (lf 120407060603027) (lf 120407060603027)) (lf 12819292335) (lf 15772475619) (lf 3326235)) (node (node (lf 11476983971) (lf 2031830) (lf 11476983971) (lf 11476983971)) (lf 1794243) (lf 16846266603) (lf 3473749)))) (node (node (node (node (lf 1409392645) (lf 3359079) (lf 1409392645) (lf 1409392645)) (lf 125906229436579) (lf 1695823) (lf 68726792429613)) (node (node (lf 2214731785) (lf 16107233392) (lf 2214731785) (lf 2214731785)) (lf 130303739125925) (lf 53332287332425) (lf 974899)) (node (node (lf 7822230218758660702340) (lf 13892943916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 99517816152213) (lf 8265136760400524181660) (lf 141304224686305)) (node (node (lf 990878240020267148) (lf 15436636262) (lf 990878240020267148) (lf 990878240020267148)) (lf 1859779) (lf 1062975421309026468) (lf 3440941))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (lf 56628540203047) (lf 62128917192721) (lf 139104127590573)) (node (node (lf 14027202705) (lf 116558433779736) (lf 14027202705) (lf 14027202705)) (lf 7449468967) (lf 1117015867454570648) (lf 974903)) (node (node (lf 7896026205551422750854) (lf 116560312827956) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 104465886920854) (lf 53332690051153) (lf 3391749)) (node (node (lf 12819095703) (lf 16912449608) (lf 12819095703) (lf 12819095703)) (lf 125908377182341) (lf 1071984270166999206) (lf 3522875))) (node (node (node (lf 83572078723204) (lf 3506559) (lf 83572078723204) (lf 83572078723204)) (lf 3288670217) (lf 14430134419) (lf 132507192058031)) (node (node (lf 46730922074131) (lf 13892812828) (lf 46730922074131) (lf 46730922074131)) (lf 62125695688745) (lf 53332555817045) (lf 8255266875)) (node (node (lf 972865490711134344) (lf 123157516910646) (lf 972865490711134344) (lf 972865490711134344)) (lf 1126004372998013082) (lf 9445746397716005126304) (lf 3326223)) (node (node (lf 15100813469) (lf 16913129596) (lf 15100813469) (lf 15100813469)) (lf 647245) (lf 136904835916005) (lf 3244363))) (node (node (node (lf 647185) (lf 1597575) (lf 647185) (lf 647185)) (lf 129205167022243) (lf 121510330671253) (lf 132507192074417)) (node (node (lf 117108257235091) (lf 647208) (lf 117108257235091) (lf 117108257235091)) (lf 3959857203) (lf 139103322218715) (lf 139105067180253)) (node (node (lf 981871590655615122) (lf 131953878499386) (lf 981871590655615122) (lf 981871590655615122)) (lf 860289795624386718) (lf 59930162520101) (lf 3178785)) (node (node (lf 1351717) (lf 131956428636256) (lf 1351717) (lf 1351717)) (lf 1679437) (lf 16846250155) (lf 3490139))))) (node (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 16644866148) (lf 55528894275619) (lf 55528894275619)) (lf 5167947789) (lf 62129722712109)) (node (node (lf 1302673) (lf 14227767303) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 990910679573102740) (lf 141303419314353)) (node (node (lf 99516339658901) (lf 15301640232) (lf 99516339658901) (lf 99516339658901)) (lf 12282405043) (lf 123709890928845) (lf 139105000063196)) (node (node (lf 15944730714125) (lf 1695811) (lf 15944730714125) (lf 15944730714125)) (lf 17181425840) (lf 13134568226422339960868) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3539307) (lf 10000343173) (lf 10000343173)) (lf 810742502000967812) (lf 1712335) (lf 132507057873069)) (node (node (lf 5436219409) (lf 85772107743256) (lf 5436219409) (lf 5436219409)) (lf 1062946280693907620) (lf 136903762043093) (lf 811059)) (node (node (lf 100615582834835) (lf 126455380754476) (lf 100615582834835) (lf 100615582834835)) (lf 12148048020) (lf 1826911) (lf 17249018081)) (node (node (lf 4228112411) (lf 16912449603) (lf 4228112411) (lf 4228112411)) (lf 46734143692805) (lf 108203214782563847118798918) (lf 3424565))) (node (node (node (lf 1368199) (lf 3391869) (lf 1368199) (lf 1368199)) (lf 127005875298467) (lf 132506252353681) (lf 9298240007368015970476)) (node (node (lf 10403094675) (lf 131951596797976) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 14967087323) (lf 17181909208)) (node (node (lf 5972959257) (lf 131953475846196) (lf 5972959257) (lf 5972959257)) (lf 171527438139416) (lf 12986944728738600517664) (lf 3522821)) (node (node (lf 18143888220177) (lf 15033172047) (lf 18143888220177) (lf 18143888220177)) (lf 12027736546106338197510) (lf 62129454243941) (lf 3227973))) (node (node (node (lf 24740957888517) (lf 10470088732) (lf 24740957888517) (lf 24740957888517)) (lf 32438613270563) (lf 51132995510293) (lf 62129856946257)) (node (node (lf 29139004497941) (lf 126454307012636) (lf 29139004497941) (lf 29139004497941)) (lf 11215841098488869093392) (lf 68725718605853) (lf 16846250171)) (node (node (lf 50029725442067) (lf 138550679928886) (lf 50029725442067) (lf 50029725442067)) (lf 4228341791) (lf 7181475939) (lf 3326231)) (node (node (lf 1335331) (lf 131955623329876) (lf 1335331) (lf 1335331)) (lf 12175328519692063703106) (lf 136355549880548) (lf 3457357)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (node (lf 29139809902597) (lf 138553901154406) (lf 29139809902597) (lf 29139809902597)) (lf 14027432077) (lf 68727060930661)) (node (node (lf 1433759) (lf 15033171975) (lf 1433759) (lf 1433759)) (lf 11068532859376786292772) (lf 118211661586583) (lf 8892402629997261095088)) (node (node (lf 117110136316053) (lf 16912449576) (lf 117110136316053) (lf 117110136316053)) (lf 12550856883) (lf 123709890863261) (lf 1720442135784570942)) (node (node (lf 121506840682651) (lf 1753155) (lf 121506840682651) (lf 121506840682651)) (lf 565315) (lf 130307497681061) (lf 3408169))) (node (node (node (lf 11074117765) (lf 3441009) (lf 11074117765) (lf 11074117765)) (lf 1026919682631049348) (lf 1712209) (lf 139104396091621)) (node (node (lf 11879456909) (lf 100065759117336) (lf 11879456909) (lf 11879456909)) (lf 1062946280693858444) (lf 136903762043033) (lf 2056403)) (node (node (lf 118209782161559) (lf 100067638165556) (lf 118209782161559) (lf 118209782161559)) (lf 105015642841255) (lf 123710025195679) (lf 3195139)) (node (node (lf 10805829787) (lf 14227767368) (lf 10805829787) (lf 10805829787)) (lf 55531042021381) (lf 128108608643271) (lf 3359031))) (node (node (node (lf 40134925950981) (lf 3506557) (lf 40134925950981) (lf 40134925950981)) (lf 2751782949) (lf 1728595) (lf 7584211051)) (node (node (lf 12013723795) (lf 94568469331996) (lf 12013723795) (lf 12013723795)) (lf 12819226791) (lf 14967070931) (lf 1024123)) (node (node (lf 119307280507029) (lf 12214362166) (lf 119307280507029) (lf 119307280507029)) (lf 11585104751532957909018) (lf 123710025212121) (lf 3244301)) (node (node (lf 10625473221738958618640) (lf 15435874383) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 48933703852103) (lf 62129454243881) (lf 3342663))) (node (node (node (lf 95118293082253) (lf 11543830572) (lf 95118293082253) (lf 95118293082253)) (lf 10994736881380318601250) (lf 12544200348022960848916) (lf 111225344864161882050265136)) (node (node (lf 29139004465157) (lf 11543085096) (lf 29139004465157) (lf 29139004465157)) (lf 11879686289) (lf 68725987057741) (lf 1711436586065690716)) (node (node (lf 10404369013426501148690) (lf 12482895930) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12819325111) (lf 15504023779) (lf 3162395)) (node (node (lf 11476967587) (lf 15302574180) (lf 11476967587) (lf 11476967587)) (lf 1925325) (lf 109412288176133265261609002) (lf 3375445)))) (node (node (node (node (lf 873787397950718084) (lf 3457381) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894275589) (lf 15906611405) (lf 68727060930605)) (node (node (lf 1187857) (lf 15435874311) (lf 1187857) (lf 1187857)) (lf 11068532859376786243596) (lf 999917878962077846) (lf 1007735)) (node (node (lf 117110136283269) (lf 11543273516) (lf 117110136283269) (lf 117110136283269)) (lf 12550824083) (lf 139103053717661) (lf 141304224751857)) (node (node (lf 8117288054694580748428) (lf 15301640259) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1614019) (lf 1062977070778040516) (lf 3195179))) (node (node (node (lf 13221798021) (lf 3539313) (lf 13221798021) (lf 13221798021)) (lf 56627600613411) (lf 62128917192777) (lf 139104396091565)) (node (node (lf 14026940553) (lf 10201137176) (lf 14026940553) (lf 14026940553)) (lf 7449485359) (lf 136904298930329) (lf 1728691)) (node (node (lf 6715326495144419672198) (lf 12080185396) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104465887019174) (lf 1004422578034032798) (lf 3293443)) (node (node (lf 10671579287) (lf 15435874376) (lf 10671579287) (lf 10671579287)) (lf 125908377247941) (lf 127008828350631) (lf 3391803))) (node (node (node (lf 84122371432581) (lf 3408255) (lf 84122371432581) (lf 84122371432581)) (lf 26940786647049) (lf 14698586323) (lf 7449960551)) (node (node (lf 7748434236364146507923) (lf 10469531676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 16846119067) (lf 1007723)) (node (node (lf 720660063086346376) (lf 13893025846) (lf 720660063086346376) (lf 720660063086346376)) (lf 855786745484361882) (lf 9445746397716005191888) (lf 3244303)) (node (node (lf 88521223381137) (lf 2031695) (lf 88521223381137) (lf 88521223381137)) (lf 99135754527523827993837576) (lf 57731139051561) (lf 3457353))) (node (node (node (lf 112711552966797) (lf 12214919222) (lf 112711552966797) (lf 112711552966797)) (lf 129205167038635) (lf 121510599237829) (lf 132507192107217)) (node (node (lf 83418980732527781374738436) (lf 548904) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1080961229026328720) (lf 68725718491165) (lf 208915598770268)) (node (node (lf 120409073885339) (lf 123157785346106) (lf 120409073885339) (lf 120409073885339)) (lf 12819292319) (lf 15504007331) (lf 3440925)) (node (node (lf 12013854883) (lf 16913186940) (lf 12013854883) (lf 12013854883)) (lf 1925315) (lf 15906726059) (lf 3490133)))) (node (node (node (node (lf 4630618117) (lf 3408231) (lf 4630618117) (lf 4630618117)) (lf 99517413499013) (lf 663631) (lf 59930162339885)) (node (node (lf 3288473609) (lf 2031623) (lf 3288473609) (lf 3288473609)) (lf 97318390243469) (lf 53332287332377) (lf 1007715)) (node (node (lf 7822230220957885309060) (lf 116559775957036) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12148162724) (lf 9298167940976811344028) (lf 17249050865)) (node (node (lf 990879889489035404) (lf 16107044931) (lf 990879889489035404) (lf 990879889489035404)) (lf 1613893) (lf 1062977070777794724) (lf 3457325))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (lf 88859811084653856798556166) (lf 101553310987325458780586000) (lf 130307497500845)) (node (node (lf 7674638256168252833928) (lf 14362542104) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449600047) (lf 1794139) (lf 7986798647)) (node (node (lf 1253401) (lf 14362771508) (lf 1253401) (lf 1253401)) (lf 3691421737) (lf 53332690018385) (lf 3449251)) (node (node (lf 14966579351) (lf 14227767375) (lf 14966579351) (lf 14966579351)) (lf 954875284410613892) (lf 1044962122311188646) (lf 3211583))) (node (node (node (lf 83572548509830) (lf 3539327) (lf 83572548509830) (lf 83572548509830)) (lf 7046766601) (lf 14698569875) (lf 1080995317913796814)) (node (node (lf 29139004465171) (lf 116558702215196) (lf 29139004465171) (lf 29139004465171)) (lf 26941055115281) (lf 68725987057755) (lf 8255135803)) (node (node (lf 972865490711117960) (lf 125356540198966) (lf 972865490711117960) (lf 972865490711117960)) (lf 1126002723126591642) (lf 9445746397715736690848) (lf 3490065)) (node (node (lf 10805780625) (lf 14363033684) (lf 10805780625) (lf 10805780625)) (lf 745551) (lf 136905372803303) (lf 3260747))) (node (node (node (lf 647199) (lf 589831) (lf 647199) (lf 647199)) (lf 837765199746654370) (lf 990910679573217476) (lf 132507057856721)) (node (node (lf 99516339626131) (lf 1695784) (lf 99516339626131) (lf 99516339626131)) (lf 3959873587) (lf 123709890977949) (lf 141304224653533)) (node (node (lf 981886983952629915) (lf 16644522042) (lf 981886983952629915) (lf 981886983952629915)) (lf 17248542897) (lf 13134568226422340206660) (lf 3211553)) (node (node (lf 24741763391523) (lf 16644833376) (lf 24741763391523) (lf 24741763391523)) (lf 5436448837) (lf 9224444023324234498218) (lf 3277149))))) (node (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 138553766936676) (lf 29140078370853) (lf 29140078370853)) (lf 100344827939109294114897932) (lf 68726792478821)) (node (node (lf 1433745) (lf 14228185172) (lf 1433745) (lf 1433745)) (lf 59926672416811) (lf 119311441748119) (lf 132506789224625)) (node (node (lf 117108525703317) (lf 15435874344) (lf 117108525703317) (lf 117108525703317)) (lf 12550840499) (lf 139103322218709) (lf 140754468831452)) (node (node (lf 10478164982626875818004) (lf 1695939) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 17181425824) (lf 130307766132963) (lf 3227943))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (lf 1026919682631049378) (lf 1695943) (lf 139104127639781)) (node (node (lf 82209907429036952849055752) (lf 10200875032) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8707655931444491223180) (lf 119311441764505) (lf 679987)) (node (node (lf 118207768879251) (lf 131952938975276) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 6510338139) (lf 17248952545)) (node (node (lf 6375596059) (lf 16913031292) (lf 6375596059) (lf 6375596059)) (lf 55530236715013) (lf 108203214782563847118798886) (lf 3473717))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (lf 127005875364007) (lf 1080987069898670284) (lf 9298226494919463764140)) (node (node (lf 12013707411) (lf 16644243480) (lf 12013707411) (lf 12013707411)) (lf 11745452199) (lf 14832853203) (lf 16712007896)) (node (node (lf 84628054144109948558278664) (lf 16644472884) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1531963) (lf 12986944728738600452128) (lf 3547567)) (node (node (lf 53328528777241) (lf 15034081376) (lf 53328528777241) (lf 53328528777241)) (lf 963883583311200390) (lf 57731273498697) (lf 3211591))) (node (node (node (lf 42334217805837) (lf 327687) (lf 42334217805837) (lf 42334217805837)) (lf 58827831877675) (lf 12544200349672429731908) (lf 62129856716849)) (node (node (lf 46731190542357) (lf 131951865233436) (lf 46731190542357) (lf 46731190542357)) (lf 11879702701) (lf 53332555767885) (lf 16846119099)) (node (node (lf 50031738724379) (lf 12482797626) (lf 50031738724379) (lf 50031738724379)) (lf 4228309039) (lf 6778806307) (lf 3408153)) (node (node (lf 2885984291) (lf 16644735060) (lf 2885984291) (lf 2885984291)) (lf 1695949) (lf 1925227) (lf 3490125)))) (node (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 16644964464) (lf 55528894308389) (lf 55528894308389)) (lf 14832738501) (lf 62129722662989)) (node (node (lf 1695903) (lf 15033491552) (lf 1695903) (lf 1695903)) (lf 90673421184014633310388236) (lf 999917878962176198) (lf 9445818464107209818288)) (node (node (lf 99516339626117) (lf 98967589650476) (lf 99516339626117) (lf 99516339626117)) (lf 12282388643) (lf 139103322218653) (lf 1720442135784439870)) (node (node (lf 121506572230805) (lf 1753283) (lf 121506572230805) (lf 121506572230805)) (lf 581699) (lf 130307766132901) (lf 3457321))) (node (node (node (lf 13221601413) (lf 3457393) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 53331750395977) (lf 132507057823949)) (node (node (lf 14026940557) (lf 102264782405656) (lf 14026940557) (lf 14026940557)) (lf 1433647) (lf 136904298930389) (lf 2056371)) (node (node (lf 100615985488019) (lf 102266661453876) (lf 100615985488019) (lf 100615985488019)) (lf 105015642841239) (lf 123710025162911) (lf 3227907)) (node (node (lf 10805829783) (lf 1753160) (lf 10805829783) (lf 10805829783)) (lf 97926090784102505085681668) (lf 128108608643239) (lf 3522871))) (node (node (node (lf 40133852274697) (lf 3539325) (lf 40133852274697) (lf 40133852274697)) (lf 3288670247) (lf 6107603027) (lf 7584211047)) (node (node (lf 14161207443) (lf 98966515908636) (lf 14161207443) (lf 14161207443)) (lf 16040452263) (lf 16846151899) (lf 8389615723)) (node (node (lf 119307817394327) (lf 13087719478) (lf 119307817394327) (lf 119307817394327)) (lf 11585104751532957843482) (lf 141302345490593) (lf 3326221)) (node (node (lf 10805829789) (lf 15436734566) (lf 10805829789) (lf 10805829789)) (lf 44535120437257) (lf 57731273269289) (lf 3375433))) (node (node (node (lf 112710479126669) (lf 12080021511) (lf 112710479126669) (lf 112710479126669)) (lf 102816082665643) (lf 12544200349672429617172) (lf 13577312605488242360368)) (node (node (lf 46731190509573) (lf 12080021544) (lf 46731190509573) (lf 46731190509573)) (lf 16174686381) (lf 68725987057693) (lf 208915598884972)) (node (node (lf 102815008792731) (lf 13893058618) (lf 102815008792731) (lf 102815008792731)) (lf 12819325103) (lf 15772459235) (lf 3195163)) (node (node (lf 12013838499) (lf 15436791910) (lf 12013838499) (lf 12013838499)) (lf 1794255) (lf 16040960235) (lf 3391829)))) (node (node (node (node (lf 1089541) (lf 3506533) (lf 1089541) (lf 1089541)) (lf 99517413499043) (lf 14832738445) (lf 62129722466349)) (node (node (lf 2214731789) (lf 15436144742) (lf 2214731789) (lf 2214731789)) (lf 130304007577771) (lf 999917328870719638) (lf 974947)) (node (node (lf 7822122132367603810436) (lf 13087637548) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482805) (lf 139103053652125) (lf 141304224751841)) (node (node (lf 990879889489084564) (lf 15302418532) (lf 990879889489084564) (lf 990879889489084564)) (lf 1630403) (lf 1062977070778040484) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 3359091) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628003282983) (lf 53331750363153) (lf 132507057627309)) (node (node (lf 11879587985) (lf 10201194520) (lf 11879587985) (lf 11879587985)) (lf 7449468971) (lf 1117015867454570708) (lf 137454121795762)) (node (node (lf 7895918115861830975622) (lf 12080242740) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465887019158) (lf 1843297) (lf 3326211)) (node (node (lf 12819095707) (lf 16107044936) (lf 12819095707) (lf 12819095707)) (lf 117111747289221) (lf 131407143297191) (lf 3440955))) (node (node (node (lf 684626317392527492) (lf 3441023) (lf 684626317392527492) (lf 684626317392527492)) (lf 2751766537) (lf 14295916691) (lf 132507192090855)) (node (node (lf 1220629) (lf 13087506460) (lf 1220629) (lf 1220629)) (lf 26941189365801) (lf 9224371956933029675162) (lf 1007707)) (node (node (lf 972865490711134356) (lf 116560447045686) (lf 972865490711134356) (lf 972865490711134356)) (lf 1126004372998078634) (lf 8302034753247350751392) (lf 3260687)) (node (node (lf 10805813401) (lf 2031823) (lf 10805813401) (lf 10805813401)) (lf 99135754527527676485877768) (lf 62129453998121) (lf 3490121))) (node (node (node (lf 918828891648401540) (lf 12482723847) (lf 918828891648401540) (lf 918828891648401540)) (lf 102816082649251) (lf 121510599237781) (lf 132507192107185)) (node (node (lf 86321931657363) (lf 1597480) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 105181121531399715726917660) (lf 141304224768237)) (node (node (lf 120407194820755) (lf 125356808634426) (lf 120407194820755) (lf 120407194820755)) (lf 105015911309487) (lf 15772442787) (lf 3490077)) (node (node (lf 12013887651) (lf 125359358771296) (lf 12013887651) (lf 12013887651)) (lf 1925339) (lf 16846282987) (lf 3539285)))) (node (node (node (node (lf 4630683653) (lf 3424615) (lf 4630683653) (lf 4630683653)) (lf 125906229502117) (lf 647239) (lf 68726792233005)) (node (node (lf 5435957257) (lf 2031751) (lf 5435957257) (lf 5435957257)) (lf 130304007577765) (lf 48933972287513) (lf 1007699)) (node (node (lf 1237015) (lf 14362705964) (lf 1237015) (lf 1237015)) (lf 12148162708) (lf 9298167940976811278492) (lf 17249050849)) (node (node (lf 2214846487) (lf 16107724912) (lf 2214846487) (lf 2214846487)) (lf 46734412161093) (lf 1892455) (lf 3522861))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (lf 88859811120685952352403462) (lf 101553901283135817486237712) (lf 139104127393965)) (node (node (lf 1204243) (lf 123155503644696) (lf 1204243) (lf 1204243)) (lf 11879702699) (lf 6376104027) (lf 141303956185305)) (node (node (lf 2214797333) (lf 123157382692916) (lf 2214797333) (lf 2214797333)) (lf 3691421721) (lf 53332689952801) (lf 3482023)) (node (node (lf 14966841503) (lf 14228774996) (lf 14966841503) (lf 14966841503)) (lf 1026932878448541828) (lf 1071984270166769830) (lf 3350935))) (node (node (node (lf 1155085) (lf 10200743943) (lf 1155085) (lf 1155085)) (lf 89464347790445215167578120) (lf 8043744303020015894674) (lf 1080995317913600174)) (node (node (lf 46731190509587) (lf 14362574876) (lf 46731190509587) (lf 46731190509587)) (lf 62125695672361) (lf 53332555816989) (lf 16980599019)) (node (node (lf 1269787) (lf 126456051843126) (lf 1269787) (lf 1269787)) (lf 1564735) (lf 9445746396616225063072) (lf 3178773)) (node (node (lf 15100813465) (lf 123159530176596) (lf 15100813465) (lf 15100813465)) (lf 876623) (lf 136905372803301) (lf 3293515))) (node (node (node (lf 647215) (lf 1105992) (lf 647215) (lf 647215)) (lf 1053937981860438178) (lf 990910679573217428) (lf 132507057856689)) (node (node (lf 117108525670547) (lf 14227767336) (lf 117108525670547) (lf 117108525670547)) (lf 3691405331) (lf 139103053766869) (lf 1153060609606910172)) (node (node (lf 981886983952621714) (lf 138550948364346) (lf 981886983952621714) (lf 981886983952621714)) (lf 17248542881) (lf 13134568226422340206628) (lf 3277089)) (node (node (lf 29139809902627) (lf 138553498501216) (lf 29139809902627) (lf 29139809902627)) (lf 7315529805) (lf 1941613) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p2446897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e7e20484150d1d2e7617984450d1d2e6e23184668ef702040e68751107e1dea413c087010a0dea3abc6cd0de10d6e413875686ab0d6c35783549733083c4914b978c6e1a3a290c1810a41118e35184630b012e560148598970f2e1c1a645bf8856109c2df4b93825a055a5c8c35f0c921c325c7c4c7098a123a5c6c37506e6024a5c5c213040e24125c4c42b084a1a425c3c15f03252e1630d861514052e0e0138154970310d433845238ada16e228ec52307d614725bfc56d0ade19825bec2fb06312dee42486ec96f31b3438741d580da07540ce472b907e1cac00047c590761f125bbc6cd0dd90546249849508b214c202bc0b1004a054402b4b758da613bc37847e18fc20f925b9c43707ad2a7619c8337059a2a725b8c45b01a92dbe1908b6d8d6a12025b5c6a10d4a1bcc5b4c8150afd2d9e2b4856b14312d96274846896c71a7c2344b3987462ce25b0c525092d2d7e3798b5d8fe211a25adc72516b312a43624b578dde2d5652e86708f430bb4173809285cb0b943d0808096a720542be4b3d838e152a558c6ed102b2ac440a4aa189422cf23b4caa10ed11dae30686ee8e8f1d1c3b547538ea602025a8c5630b492d3e086831e969b044c18f4b4b837205fa3c7c07505551cfe39f878e857f0afc1404a278d5e003c0618a2706720b3419b4b49881610243834b4786be0e1a5a2c6af06392d0e10f83229683104c2cd4b3f8bb2165a59ec4350a952cee09883388fb71f6c1f247ef8fde2caa59cc5630af92c6e36f86ab0d8616e42de87151635095e12b8318966f04b42494b35874617442c247a581961e92599c4ad0d8d2cc60788b2f89d62caa596c5810d4611aa595c49b074611ba594c35f06692c9e25686c4964b0e742374b23896a1b12590c7190e0d2c7e0eb819c963b04b419b4b1b859e197a58cc06f03312c5e1a6829506be2c5616a83828fbb075c383841903391cce1f287330fb91e960da817e8e7b1e943d3873d0e7e212440a8b138de61a742bf4b118cde0f4432483c10b812c3e1828338961b175c21a83d6961704b419c4b098da60d8435d8acd0ddd2c1e2e185850426083c4764b05810e0bb41bd8388960715fc34e86ee95a70d5c1aa86e7036a05ea568cad10e02103c5694b018bbe2bfe39186c295f713fc57d422d861a0db41ac4227844e001c116475f818a132c0bd40f5800203d4395883f0ebd2bf61da847c95f711542414af98252024a51eca3d0f652bde085848095eb0bcc175809295e702dc162809295e3158c2bf4aef90821cb2576c43b0ce12bae36686ee95d30bec18c87f50ddd2b9e2f7865f05a20b2c1ab4ad18e0e1c0c311863315a11c4e0dc84d10a61027e1ea809f07a11c4638986950e212b9636c834a95c71a6c350870e95c3251c1078a048fe321241bbc83d0fe109be137837695bf193c3344add8d561c1256dc5710b2d1f663ec83e486ef0ddc1ab4ad9860a0c7a56bc27106b92b56083851508a611fa553c36f154d293644f89a3149a0c7a519ca3313712b4e36f8ad18dc20fe2567c5150e052b363878acb90a2210a564c4e90a952b1e38c86c2958b0db419b4a1f8ac6287a51dca3b08d52b0e51d83189583193c2d34abf8ada165255ec21706452aee10b831c8f971d8c41387ca95731b3430d86ee956f13cc55ac6d30de12ace38a86c295370a5454d86ee956320c44254aaf89662ab638c86c49557077c25a815a9553160440a873f0f4e0c6250fca1f0b012a9e1b88092954b205441887f295470dcc19d47778eee2a86405884c953f0b0c54ec1b101251de63a387789537212c3cec8310f392a663388585152f20ac408c84710212a56184831c952718d43804a9188aa11fa547c4f30de51dbe420876e94c329843d24a8382022a0a530c83d0f351fbe2a58a610fdd2a3618580f9063d2a2e31d87008f2b21043ca4a898dc60c1c1ae4a87860e0c724c5c98b00292a1644389bf01252a0e22b80d4902720f4409496992d221e400a4a8192121c8c4854a7f92921c644a34a7d8bb61b0253dc70b14f321444004a778b1e0c7253ac6b30b3129ce2b8859894e312943624a6f86c21c3a325c6510c9629b604083e50ea621043ec4a6b866a0ce40dd813694d31ac4239859894cf176c3614809901620222c8c6bf0b221202532c4b30d8d298e2a28845908a2986423880294bf114c2494a5d945e20aa52dc66b0e162966428882894af0c2c080831e903f20f440f47af8e8e1eba52ac5c30d8d2146429885094a704541924a51860a0cda527c6e30d6d293618583090029292e327866a949314943854a478a2a1c12522c4a50d8d290e22a86b6948308e42d347ab8e8e1eaa51fc453091d20de35486f1106e28f6429884294771d0c3d44a39906e1aa23e6c11306451d6e26c86ec8e731f3404087390eb528de0368092946b13bc2a24a33895a26ba3faca1710911d0e3a187f494630ab415481ed050528be4238844945b12cc3624a2b8d7a158c10582390afe169c514c80f1037214c40d47ad90a61eb2513c0150496030c19c4a25800a003c1144a238312061c032816302c2288600080810e5a21043a9474d8312061c03581630e9a1cc6000872f8e621cba50fc7a7143b20c440a4a1b908e1fba50cc00107ca1cbc41d87da942f1cf43d24a158da61bba3d0c751107e1e821fac3f5002908ee11d86510b4d) (ReplayFast.packedGroup 6 0x19c454b8b3498570b7c5fb88a8985307ec18e4c278bfe1c1a612c64d0f81308e2b687830fbe19c433785ff0c9216542dc8c21873a0f041e84c1f8d72193c3864bf597ea30761a088c898371af411c85c9182d30663e9882c982f158c2d44c158baa0e8c59640d181ae039c47580d1033a00b41924bcd979a1b124cfc38b133e0e1a5ecc00917b12fd65fa8c0c9827275c38386230c662f2c608c6e10e05303e31a8706979700245e54bdf93ae2fa45ef4c0d8682231a605c5270a5229b2604c5d713712fd61a08bf4980f09942b581e8980b0b74030829497a726fc5f48bd29807246c493863317c700245f14c0180221f9a5ffc45108d12ff649c87070e06188c31986e117f7004c008800910152fe653f893916421c0c5f4862b0c7e1b84009801110152fde38387030d5e0e2c14f831c97eb0c9c38c8bdd13452fce38387030d961b7c370834d02be065c0cc802b0832004408d4bdd91722f72150cabb17e20c7c192819d0d5e0a843824bf1821e03f44114bef8c222cd2068c197063e0344184882e97bb2fa45ee4bed861603f418f4beb886629b25ddc5d517750006000879704d52fa638187070dbe1b8431f800897cf1c545f2c5dd0d852f8e00880130fc52f86428870c97bf1c0c38386df0dc218fc5e54bdd8e061c1c36f86e10c7e2f6e009801110492f66009801112d12f5e00980110ff12f5602984a116192f4e38187070dbe1b8431f8865802621925e8c8bf095222f239ac0ef00ca0e9402682090e692f3e4ff8bcd895227d25e5c0130022208a510c263144128ae3088a2a97930e942374bc785be19c25e2c41f0e720f125d1c5db0ada2ba62cc859708220ef2513c26515c9269e2ee86c093471c643838ac7070e0e2c33f899f85860dec4cdc08505e9029e0308437014d265e0da80cb0275264e03682a2931f0db41c187a102522f0a320c3bb006a1904156498b84e22ecc0094987862a2e8c00849838ade1ada4a7c31506260fca499c917175a0aa42098482922f1054208848290db1b9c436835886f305bc1bc835491ef0b9c17688b291af2414306890891672a9c049816f06a921ee26586e710f6223e189835c910f05740aa84a70275220e35a848290ff232c10788e290f71b9c1f9886d062a0d72436c17907e52196008883a90a71ad41898847872a120a420c2a9054618943188013001208aa41fc00b144d20f63698ae8802b226c00a4831911e20c2417c8a3105d209643088249047227c411482190ea2082405c871101520ee443898a8fff222c3ff47fb912e1fea3fcc8650ff11f9e44987e68fcb21a43f247e390da1f8a3ecc87f0fb10fe644183f8872f011c1cb483985a22f121e3c427078d0f2621383c88f7f220c3df43c5883e0f121e1c41f07850f161c783c487870e3c1e143f990f60fe2009c01307f1002600483f8802300441fc4015933e0052418c993002920be4d38014904b22cc00a482393460052410c94f0029202e49980148fff263c00a47fb933600523fcc8d700291f9e4cb80148fcb23dc00a47e3922e00523ecc98300291efe4c3801487e70fcc00a4397872e00521ccc39900290fa61f48014872b0e5400a439b8736005239bc7bf0e6d1e663df87988ee71efc3b947658f7e1d923a7c7bf0e9d0f963ff83e481031ffc04040018ffe00023c3c83b0f0d1f2641d87c88f8321043ec472d90821cb23a5c8410e951d1641f87448edb20fc3b640218f8200823c9c7c10f251e7e3e0879e8d5320f435447d3907a1f4a39ac8470e691ed642387b48ebb202c3ae475590161d52053c80b014d1cee405873a8faf202c3eb475990621d623a8c8310ea11f7e418882e8fab20c4410478390621f522f6c8530bd9130e42984c283d3214c0f446a990721aa22f6c8230bd91e0641285ec89871fe4261475d8ff6130a203c7e3080d1d663f284068eab1f9c20343e58fbe0f920f4c78103d11d463c181e8814f1d7405340818eb202023a2c75101011d063aa808080431d14010473b8e82008239ac73b0041000639a80008e6f1cdc0004bc58bde19cc32f4a278022289a582c08516092d9e1c98b6695a30e545684ae788562b9a515c5c914551f7628b87dc97870c3419b423b8d7a08ea137c30d04dd08fe01e823e847b00f411e443f883a10fa1d8c38d07610ece1c683b2875f0e341d743c5807e0f121e1c03f078510f620e843c824700ec0914121807604825bfc42b16fd2bce2158af295770c2455d43bd872a0ef202cc04100b10176020805c889710942254449884a1122223c425088d04de02181368277010c09d4135808604d2125c0450495092602282488a6310a4298445f8732117a1dfc395077d1976215865c8cbf10ac32f4535885214d2299c4290a650f1e1cb83c68cc310ac33043c9872e0f2209cc0430271016e020805a80af010402b475f831e1d7a389c4290e252f063278bbf8ac6169a5decb630de10d6e1ad808095df000457787608e5b1cb40004bbb87460f525dcc6690ce219341718a6c84e709cc15247bb8f821eea3d9c8530f652a7e05b8a9e976f04c419b4a3990a628e2174c2f105d2024a5dac27106ad2ece37283568ee309cc0fc472f82d600043978770976314942474baf82660cda5d6c415082e0aa25d5cb5d0de12ea60968494974f1e940ab4ba5861a2e8e372827506ad2e86453820f1181)) (q (ReplayFast.packedGroup 6 0x3f44664ca5883a10842a14ca386162082650c391071a119a64fc41d084619a2642c567190932764e48995112229b264dcbf90dc218e44514c998e061c1c31986230dc2228a627c38b189e0e1a64bc5710b35268e52d89a30c1e1f0264ac9db00260024008882e90cb26fc4324bdb8dc21b7c45c800917b5324e31686fe9803323c6004c918c6a18fc6464c8f8c5a18e4646c9d30026002400880149803280c4e58633002600246004c8b845e169a644c6df0dc22fea643c36906ce1d4a642c2010afd320e07e810f12d12f6e45c86df0dc22f6a640c1c90a9530963388c2508761d4a63fc0fd021e209263ec921043e27da63dc4db0a8931e620e84230cdd1ff61cc839b0d6d1cce20e84210a9113de21984e70a85138e39987fd09ed12fe227816709c612fc2614c7786be307a63ac63b0e0912fe22784bf08d131ce22784db0a4e130a577caef0245068e0d081a30e1d31c621184210e1531be1c883931471123636c8529091931ae100856708c628e2612c6710cd610cc6124c698db20d8c56ec6530e19268e52d858507521f02150cadd0b350346068890d0542242a451c8fd11450a8615088f10e32268c453833f11dd310e0878c2f843a0c925fbc7150d86177c1828707186a1c0c18f86350c4618cc3708031002608a2150c8f305422fdc4774bf58a522f1250fc60f0fb50a8647f82a1114d228e004801300221f92150c2fb01d623f443487190d86170c62c88ed0542242458085dd120a2e2c47c89070746287c18c42a18e321b141508541920612a448042a18e3231a417d87190d8621a447e8c5911da23e421a85c301d60a84414883510a21eac18c8b8b14ce241c36c8c2e854319c43378611120a299c327890681a32fd4150896513d223245098c4314220d0c4a488a313b6034439186c316021b142e185dd140e12644dd8a0d18ce0e8c02985630b02206440b87470fae1d0c1ec846f13ea12a44ff8541028e047c528838b189f0dd457a4c4392ca310c4f48c6b1192313c634c2d50715313e06886c509321b0c2e18c4f140e299c6348a0d11d626ec3278bcf184f071c2758435184d313e6338c4f179d31b61af870c989f12642e18c4e98d70c144648c6b05be24ac0688725186a0c7c4ff821f043a085c24e8a07105e03f447581c709d626ec21a87ee98d72324068872513fe12746358a0718d223ac0e384eb1376175c21a854b100e1f7c337864f141a176c6114c6b91921c944ff849d0ba6319c627c9bb00a60e8c21a83d90fa2286c4088c4e98d30c1461a831f0446086c07e882e98cf07ec61a4c4391920d0c4a44a778bae2e02150cbf514ee0a846214c658686231a631c6b91415318632786b90e15310e4638b198686251a52dc6010aca15fa3c8c44f09b611a22c6c64d0c0219aa246c3650e1d0a8615087030dbe275c3708bcb12c60c143838bdf0c720c7c18e80310452163400781168543258c182897d13ae231c4f3871f0e3a0c7c18e89fd141e07ec01886d9093a0a8449482df091a1b7c3708bcb0b1a23a408b81c709d6030c19c822f181226e4029843504be152c40487908b1b0c1444f89d717e207ac19a8339171a1e9458c448d860a0c7418f848d0e09135e2e6864f14b512360188305091a045c00780c90452163435b448d8bfe07ec182889f17e203f40f8821b03d629ac35b8a05066a0ce42e9835f107212342e08a0b183e158c621885485431c7c4fe849d060a0c7c18e80310e3a283c44f89d715760a8410f882311d2281406181c709d6174c26b86df0dc21bdc41f8339066e2f2c123837d171a317e0388a3089af0c1418f831d00622aec41180c50192087c50281fb13fa275c38285ff0c5618fc5e584d70a4a151440186b7102215842bf4c5d94b219aa5fcc6df0c4e1c1253bcbf514ee22ec4ab8bf7068624ea432c00910c92fde38c8bf694ef2fd453b834317f1316e0b1835098b30e2c1c383750f41315e2e089ce989f127c60a4bd780122f5a5ccc207173130fe61f849297f32fd438c8bf9189e2ff44a24c558ac617242bf4c518e6e1faa627cbf7189d30a640887d097ef1b0c5fb870718523142629c6330dc231125fcc71917ea314c5fc86c30b861b1448787070e061b846268941127a082c254893f126a0e8c54c4c53989e198c5fb8c518d860c143838703186a0c7c36f86e10b1e00c432182290832003c0f5811706721e940cc4c4f925a268e5fb89a2989b18e43138bfb92722fea625c20b0afd312619a83390376311e0618136988b2554009800900222082621c8110afd310616681eb049530fe0998531091d309e613866e987b0b341254c3b8ada176c2cb4c39801e001c08b4c378db2307a61ac30506392d1e2dc85bd059e197a53bc8af14ee2d1c45e4c3381c203cc50c4bf38bbe1b0a5a3c71905f60c5c45c8bdd11521b1436182070952170c45f88b5186623041d18a99118a177446185630b02203c40c87b30f560c6407888a5168e2fca54cc2df0c2210d454c4c338d86170c5ee88a90bbe299c46288c305be10d436c864f0cde30c64148851185f2d1c60f4c2d87461602615c4db09ce1f8253bc8ad0e3229dc45e4a4b902220ac5254a7791561b0c53b88c50e0e30a633f838a952f10dc2178c0a94ef1b1445a84a9117e1b0c2e18305086a30ac54b88c114ee1c1a613c8331012152a54bcc271852) (ReplayFast.packedGroup 6 0xf626c6c8f312d625cc229897f0d9a198c43c887712ee17843068bf509b213bc23e847f11a6044407f83bf172e25a41f583ed0aea1ba435b4b578c1a17445ab4d8b873e0f426bec8450de92fde3928bf70d8e25cc096896f10f235d46be85b306720cec188830f06fe2e344b4805502b5362637688450a85357626c84ef08fe041c4694b518b8a1ae43278b50978317145e04d218e4a25d46ae88af093225ac24d897112e6114c0968d210d8e12446be8d6306ea14c42ed83eb098a361e1df847c9abb1c946ae89749a4312644ba896f10f204b46ba86c71a420f226c2c8150de9360e3588b369b0313bc3ab4a738bbe29ca6bfc64f1a3135f6256896f10f22d6c1e48d749af71e841c24d79886a15226bbc493091e06f406181349aeb125424981510d6a06fc5d74d73987635666ac85948e931d143a480689ae300cc1f583be9ad71b546b54d6f87a2169440d87ce943f350c1e846018f92180450f4d6d88a611f26b5c6d714d935a66058bc507420f426b3c105063d35962b986b69ac7042c2408d61805205626afc6d70e15348624c896b0942126c4578971025a34842d9833a9abb12844b54beb88762faa6adc6a30b052dfe3498689058a2dfa62ac20f18a930ce26d84e71865356601a83bc9aaf2fdc4574d55886a175c3374d538c2219aa69fc6e109fe1c0a69cc6c517ef12b44b94bd992e61c645ec8b27115d2f6638c86c514e212644b58bf70bfe2f6268acb450e012f664b88d3912ee0e8c09e8ac70b861c6468a897511e60d041a18053129624bc6a78c3515b21c1c3808bd90062136408b8b2b107e1fcc2ee87831aa534e609e8ac70e3234e25fbc71912d629c44b8813d158e34fc5fb89771a7323cc1a08343129624bc69c858b0d5a1c025fbc7190d8a12645fb4d3f8e321b144b58a7112e212645638d3f12ee2fde1d18ac70b8634544ba896f11e60d041a18053129624bc6a78c3503f61614697881709b21f5c5fb8d5387b210d44bd4d3f9a7e161c47986e108b20d041a186b712960c144974d51902620b456f4bd992de1c1c38085030a2e2f623f7c4a1086a047607381c709d61fba08cc119000a04726a7c0d701d62b644974d4d8dbe1c0269ccc351a72086c6414d4b8afa352655284669a2b1c5c68a4bd98dbe2f626a3c101022a25a26a2c62d0e022b4435585949a730c7c18583091a720c9261ecc3d14a1350e3c188069a83086411083f49a7f25bc313863917b134d61908b6f06160c2469a4d3d8ada16f269dc6b508fd34e611189689a6f014c1ec4d3587760e52699c94b0da625925aec0e709e62d7455b4d31894a28fa2d4c69908a216a439687c7078534be1d185d516562a942c24d29858e34a25dac313176934a60f9827e979b34a43928bcc9a5b00c408b4d2b860a0cd2562c30d15892f365e68d288e73169c2d282370e720f0a694cd2912ca0d044864d2993fe243469484eb038e039c1a18949060a26ec508849d00a610d42a58801101a200c42887471436051c595811f140e0cdc2ed835f06da283461b897e9a5313ac07385c30bba177c4868a0d1376281c2b18b2b07461fcc1a08343143a25944a48c6798ce1602693c1af0269349623f8033077d348e066813a95f32e3419a8337048e2be20d4c609035134860968a5e972f0c3c188839485e30bc42218b969a3f32d410f83250d660c2c184859b006625a268ec6cd09d22fd266ac435093e014c3068cd507461a742be8c2907b1346e3858a590cd134665758d1794ba19aa68acb5912e5344e182831f186a085c65e4d118e463412687cd030c36343650e884b0ddd342e3778d0994ba19a2635c49b08de1e441cf8a6c88c7126c27486f11092204c1bb8843074617545958cfd19f6119c30c86070d4e1a6422884630fc231ac1088736998b039c2798cc5156d341e3fa8ab49a0b0bbc1c54d038c36312a680c5bd0b7233fe167824899fb0e8c2ea87738afa1a8c23345e986960d342f4816b0ee61f8267dc44f09c2330c3784cf9892e123c09a86bf03760e1a67bc61519eb0b7c5ab4cf385b631a452c866e94f729ec2a14a75843e29d465a4cf1863e0c941858309043e088c3f14cef93f22d6c4f7458b860a176c61a8ad90446162c08b883f0d6d33b648f8b5b124133ae4668bed0fc53306472810f198133a6468810f1041339e08787d899cb12742748cc50dd9338e182832099c3107420f8c7918320f5a66fc7830fe5337655b884519ad336e18583091045336624e843b03962b2266bc49f086a071c564464b8ce219ac21d84330c95335624e860d0ba6014c1d18cd297eb10d42eb86ed1092212c42687d30fbe202458686710cd2150c16d82e30c9e2fd2668c4e90dda21241bb881319a1334e27484350dda0f643e9884899a30c1461a831f03f6035c2bf86a316c9333e1bb88130b0a15f40fd86a3064a035c2354ccd893a2d92665c45d06161ada664ca2f0de1331e0b38c72998b21241bb846e998721241bb84669983239407e87fa997f114423541a98aca312a0cfc19f0352151265ec10f01fa20ea65dc7db0ace1cc256ec7c1190e2b745364cb98fb61f241e14cb78aea09142dd4cb5843e0c72596c81114360eb41088b2c99670d843864cb1889e119a657c64d0e1932b61c18baf0f4132ae47080fd021e20c2654c6130dd9329e1828ad9063a088c10f821b0fc6))) (q (q (ReplayFast.packedGroup 6 0x2b325e0c6b91781361e39189fa96af1c8c4f2454f8622153a566c6ed0d722b322a7cb8d0a9e024a584c11f0382051a3b4c769028d2b464ac833f12792b3632788431036190246bc72313e11e2617e8361065519062b185c50b4d16b645e89dd093a27aa2a7c12f066d14f61c8838d08d906d63168ad10e021aac2cd4137836a04da134c7db04d21d02204c3750a6109de42587df108621442e2864f15be14f4385408189320204363890a819b0c3c1228338810323e46e7849910d2153c4858a810e4a240c24d88ff08a602040668a5f1ac612441e485ad0d6e133c298808503a208f602c815a819b020422988f10d761c6448686cd0e461c9417c812b024e0334085847f09021364207839d077600a4017890511ae08f2066c1270256114c48688690fca033457588d718ce15c41e486b71a62133c298414b820e355a066c1270fca04ac22988f9120610d448686cd0b8621a447e8843109e212442588510f56204c3ef80cd091e0f246e68c670b5a241446b86b70ce20b543208785090211f406b81490296041c28f83ed082e102418c86e9017a07ec049827703f11e162e1839d077e2c1c2c28413082207ec156464187d613246c340cd8a4a14c438584cf0c9e1adc2ba89068103114c47886bb0e322434366872512061c8c4348dd1023e033409580811a62149429884c51aae042c083894f119623cc5ba83611599020638c890d0d9a1c94481872311e2170c47c88690792167c633890511ae02041cb810b08fe120426c840f073a00a4017823d8dda221c424838103ae204c28f8b0707ee1902040c6bb086a1b3417c886711f6079418988f306c22d5c5758d0b16120ad4421864d0a521eb43d9832b15ca08f43c287890f2a0204170826a9ba3114c4348a5f1ac612441e4852518ce235c5848367062a0c4c3f24dcf914e242c25087251205153e47c854f025a126443488fd067237346ba87251215153e09684990d6a0c3c1888b3709220e5c6b188ff0936240c2a7802582ae00940ad4dcd8b660f226e5c7a9142e1d0c4248bbc9b930c3c1cb4dc7800a003c1154dc581e2039445d4bd7808e0f1a59dc3111675236e46d8bd696371c1c38286bf1635370e4eb86270c722f2a6e0c9d70c66188c5e54dbf85920b340fc4dbd811e02441bd4b4188322d026ddc21b152936e6488820711e136de5b186ec9b6b11ac6d9c6a30af9137e26f85270a8936c621a85429977159465d4daf825a129c52f4dad81ae0c625b4cb69157136ae26f85270a851cae39587c3075d36a6159854b0a8a02940d587408f0f1e1c3a042b1856a0ac42d34da78bb22afa6d2c20f0b09368628b86330e09367e15682a30c4a0a0a6cdc1d91b35367632b85730b7525f61b3897c9b37073c0494d958d3e1bca1b3c36711e535762e186c29aaf114c252847e9a9f28bc27487569a8f180c6054cdf8b8a25aa641c72503b60e2a62ec60d15d530a60de813498330e741ec8c290b0925a6184830b12d12fde24e84e90a892f66166824894f31c3c53c854496ab131429842018c0e080450c4b5398ba1c3242dc67118320f621b3c36710b60d044a5496b983e193c62e436792d60d9c479497f90a2307a4b9cc2907a1259e37a86a316a521de0eb810702ad0d9e4578973095a1b145fb88af190625d44b984ad0d8e2f644bf8cdf06ce25dc2e1885b129621dc4b3896d086a18345aa86f505aa0b8c16d88431092212c426885110261f7c40486690c9a1aec6a78c0b1a8d353e1d082530b0909561e982550b09351e5bc854706be25ee0e0838286cf2f644bf8973095a320c4ba8cdf0d8e170c42d894b10ee259c4b685db0bbe25e41b3897a9a731b343768a5d15bd0d9e32786cd086a1af43788d0b1086212c301861310a21f7c60f870b1aaa0d9c1718c0a99bf13a44b884531ab9320e3928d3898cf176c363485b90b61b146ab8d9f10b636544978c8317e625dc36185dd12f2158c4b585c30d8a2f644bf8973094a25c41d18d4f09d22cac3f98a1d18cd320e4b5897b17b225fc64189770d9a366c45788f310b6365449786c30b862f644bf8d9d12ea10d466a897119ee244c56c8c35042e351a641c97b1b2a24bc6d0821b043e244c6ca892f060a337c4698c83063d337e47982df19bd368e21a8b549b43365461a892e99bf337c42d86c30b861b145ec897f1b4225c42578975086a13bc5aa4da199be216c36185c317b225fc2798b55086a367e4ba8d9d96b625ca66fcd9519be24ba6cdc85b1a71365e16f8b5495e318341078af09af707640e78b8d1af52d565aa86f49b2b36546cb8d569b330e140ec8b8c9b2f0d0c4794d9590b61b126c9c81310922baa6c8c473172e1ada6c7c5cd0ca219ba6c6c6530c9a29b2531ca630de1211642286f09a4310d42e58ade9a3f17d41414a35838e28d266fcbd912fe17fc30a860d1226347c4bb485b90b62fde391897a90b7216c4b8896b17b225fc366872512ea2fdc4578d2110ee259c4b6887912ee23cc2eb8343038624bc2ff86151a3e244a669ccdf07b1070e21a84e90d9a1bb4424884b109a0ddc3ef88090cd233642a586530c9a04fc0e18c6a90f318341d185d119ca0504669485b92e61c944ba84a50d8e25ac21a85c308a62f644bf86cd17ee22bc690887911e6014c6c685db12f20f2432786b9147e30fc29284c50e1611f442d839d0fae) (ReplayFast.packedGroup 6 0x2024334854b0c9a194c0e58d68828724140a085d1086a128429b87850fa6240425284530286308423e4785920a174421a84a10a6e20b44808a71148a12942298d5702861c6423e83c1121a0e7401983d10c1a1f44338881105aa1e120a1c4a508a6355c61f8d7108f9050648385d1027a23f44348435094214dc47f80eb10f2047448688cb158e1c6436284b9028220144168cd30286136458d87030bfe1b8c33880d105aa36620a1c4a10286152a669c3a30782373424583d106721f443578a1b0e0613645954c8b823e051a5e9cbd3123930663088d511c5d08b61b686e304592fd632786cd175f18346854a6b9c0629aa592c13f1c6217444828e290b861b1c71885cb04a604fc25085370cc604f44348907158e15b448683c7148a23fc07584e910b6122c56283671b962ad40fd88490b320ddc592485b8ada16e45a383ed0bde35ca1e3c56d09720f1c2dc8b470bee17bc2ca83bb1b211d6e5c68baf0125094e477813f86861d6c49e83431c5204fc56389490c2a243c2ff82530d9a21c471885d700a610d42508a45127613a45fa839d0b2a216c2b683c897eb13a421a84a107b21f443e98a1b100a380242dc8710b3a16540f882210ada0e6c4a18e1b0d7238823adc343027e2b1c4a4886f126224dc71885d7094224f452281c31275094e09f8343158e2524718894110f224ec522893c827f322c129813f1c721b1209fc25319160d0c7188053094238a42ed86c512861d6c679813f061a0d9a3adc2e305b638ea129c75b19160d0c7188053094238a435f885b18ce250443c893b127a114c129485b8d9a24e443884350a6e198c2f0894307921ae4327893d1aea04c442d86b10b12123c61f8525098a29ec23e84e91275216e43785d7086a216c2268453127613a468e85ff0c2a243c5fa839d0b360864110880a97eb334c233485b8d9a21c429b86b7091e30fc1878525098a0fcc53d84e912760eec23e475b99160d0c4388e290a6e1ab46a386bf04a60f2449e848f099e30fa129c6cd1c62175c1a18053086a1284633894110f2183449d825310b619c41ce882b08fa28bc3ad42538c1a1b3443785d7086a094c5fa84d9183211f26a3c6af19160d0c718805309421b1409f82e305b638ec4a18a671a8d38ee366886f126224dc21a86b90c9e24f4538893b09d2347453d86030c26302a09fcc8b068638c42eb8435094238a4679836706da0cd41178e390bb6250c35c864f1aaa24f4414882b106629c440d8a1b101224ec2d38ac90d4604fc5b24e39868638c46a3c94110f238e2679c5d700a61284679894314ce25043068e3c99e721bc49889370bae014c21a84a10d72193c6aa8cf3127a20a4416883314e221443e988091276383c1ec839f19b2351c68e4c8b868638c42eb8053086a1284714866314fe25243628c8b1286299c4a08e410d5e1b7c64486e31c76390c19a82471c8a18fc1c28387016e0bd2722c4a11c7e233c08e8e389c8724e4438837306ea2e3471e85ff0c22243c3d08c5e9c7724e443882d505be38ec4878373171a18fc62f4e41868629fc7148e311292322c4a18a6712821b1449c88710bae014c21a84a11c6e38f416f890f18b21c0c3808d7b082a18ac4678bfb023a13fc49d4e3d886a38f442d422d861a08b4065c0cb066d38f61d18e399276129449e4c8b8bae198c2cf86b90c9e178449e8a71127638f4365869d0db238e41b3882906da0c3440d8c8b066938f632785d7086a128471e86e11912313471f88cf038e13ac613854b1c7620041af897e9c7f145c3834e3d8c9e175c2508e391052214460f835f1c76309c46787030e02140c6264e3b85aa0e1271cc5d7086a19a471bc5ff0e0138d619a8e338d6a123a718c8f9068624d2717c2130c22373a716c947067e258a715c6cd183e353e6a788549c53389c496834111dd389e19f834311e121e625086cd10f138964828941067a2572300c0e7165d05061d184350ba21f4c1bb881307b20f440a0838f083e0f146da87910c01388e275854a95972b2c61b4e218c9e149453d4c178b8e305a70fc2670bd9387630d87729c37116c09884969c33171c2b18c2c9c2f1b1c25288bc9c2b10dc1ec4e1387420e9c50c4e11867206ec19a4e0980660ef20a1c3a3028604fc7044e0d9c1a2322707c6cd0e15383619f89649beb238c0878df49c170e8c21a8e0999a62caa6fdc3ed1bf535f625084351af91dce379884906ee204c3b94e0784260c626c2c4e91b0a2ce2702c48108fe103c1df4e038086011419c4e01959204fc2374d7d838e13bc6be854a9bff171c2b183a306ee204c595858101ae07ec1904df18c1a34346e94de99be22eaa66fc49d05f6337a09bc61515d5032e065813699bf03ac2748de88c831ae4327860d0b8a337c335835f10520cd440d822f0c8137f630684e90cd6297652e86ec99bf1b343068cde9bf70fdc28d4df98c1a3462689cd131239375607384f31ba937de07384f3175537d63f380fd11c537ce3068d931ba537c63538de89b97372c5be4def8e461c645084ded8e46280a6f5c723141137a66e583189bcf0e0c1698d9a9bcb1c644f44de386c230da6f0c7230029377e23f847d02020e526eec8491571376e164827e9bb31eac5be4dd786da0e126eac6cd16bd374e3068dce9ba31aec64387530a521c3a6e7c5630b8a15fa566c60d0d9a)) (q (ReplayFast.packedGroup 6 0x7b42ce8cf312b910366b8895510ea1b646518911031a0b5457a88f114e60e1c0db819900be00ac03b84130832103433d896519e625745bf896299e7186c1058a9a96ff177c5bf8594994706340cb8ca3036e29cc1c34ca390ea255457a8d7090432a9c0b78af5070519ee38e8e3e8cb3086c19145f98c461c1a0c6c87512aa17e4679892d031a1c9c28681db0cb22bd417782f31a3a0e1a32cc18d03b61c9c1c5418d91e2256c6cc86cd14e6258c0c689571b32254c439894d17e62574157c46312a109f61848ca284f31c3c15e870a831b29cc284895b1b2233cc4968d990dd617e426c887512aa09f40e081cf1b3607640c68af5055e196413c8d33064a0e1418f8a5705921acc35a8309104200d4240867b0d5e17f233dc4990bce21cc4a685ff0dea21344048a630a962a5c4a8427d9b2233cc49685f91a0e258c688838b063e1acc357830706121b0c13e867f0cf617f268ec1b7064a064c01680769a0f0bac1c54cf39a9a29cc68e8d990bf213644ab896319e6341c36484ad12b133ce47886eb10ea25542e185df12a225741d18343115a0e2c1c38af505de33cc1b88911093234cc70e4d73896a1b223b9c61b07461dca6a6ca7312c628b46834279954e09e41aa4d1d83ae341e71388ac973b286c5178db68bf317e4539c72312c517e66d3892d1b0a34744b280d71b72258c1fb83ed12ca369c4968d731b0a244406b84d90bf2146408880ff08f620840f6827b14e6252c6a6895c8bf335cc2fc85f5173a369c6c2819110ea25541c38aa71a0e252a6dcc4d91b22255c6dc89629b9713f42868c449b731d5c42788490f560ddc6dc83190d4e11a46d4c4990d89369e6c2891101ae13646d34d739b0a244406b84d91ae6369e087811301fa208468e896312ca0c244ab8dbb063a25740fd88f10c36369c4ad8d2f12a1369e3938b5912b135ce6c2887512aa35cc17582f31166252c6838d999a3a2592683c92d1b72035c26c8d0716f9353630d82130fe9223e372888e96ef186c5bb4d1d8e3a140c28b8d1d1a9a31126c8c5130a02311268ec4151a391fd63698b7d0fea1bca6c7c0fd042e20826c6c35f0695361e68889629b0b0bbc6b9c1911ae3258c391838a9ad31b9c0ba8358976717d45d94d518a061c0a6a3c71d0e061c046d08d1d8a06188c6224cfb8c461c02679c15d02ae01040dd8af482470d6c3b1812299ab01b41544cd38ffa0fd41f986e8998f08340ff87309973085c10e882e993f2f34475413588a628fc6bb81bd1c0a001409a4c958c6e189464a4add8d6216522d4c6bb15b90e461c885a884ef1ae413b4a9984162a62635c49b19710e3e2e88cd4827f0e3c09f4179801605e256ecc7115b92ee664f8bb88a7b14f4635464b98f2192a2d4c6a30b511cce3998da8984f127c6134a998bae2a6265ec38d1c2532e62e88e0a952f108454b4c9b8b8e36125f5c4231b191b7620e8bea89af1ae426b44bf8dba12fa605c421181504fe210813e823b127c08e454f8016153a578c5cd15e11cae1c6872a814f0724053498b8626262a54ece031539326616d8d8e99231b4467d4c8f8dba331a603c71d1931214e1808c06862b0c54429483f800a20fa139c62904e505e637381789673171c59c47898d761e2259fc56d167d31ce36b8c72978b00fc5e24c03982e300a645c7251b0d31fe3168da6987f044c65e4c21820a31fa60bc62b19212fd63138c8e97c71c746074bcb92362f8a592c9d717952c6e0228dcc92d30c1c4b443c9808e0f22139c21904e52c660f9824a95271c545494b09898a14d2521ca39101d21e640d8c1684eb09d41ae486d8c561c020acc13b02b502c60ab8159016201623dec9e708a627ca23ac62b0e0d11c61b7835d03da09fa1e5c305063e0ce406b8c8a82f305e418a800f000a0fdc4368ddb06b900de01b836b9632242a158c31110450a8631d82ac84a703ac0e5c3a308d5070e1b6830d066904fe2938cb880bb0eec2cd82a10ade13fc2888008806f38a429b8663027a38c4250813f04a623ec434886711ea00dc592805d121a072c48385db18ce0f1c52288ff10b603ac27481c3091617fc5628c3b06ce07ec6e541cb806e21a429b859f079224040e588ff094a114c116cd31045a131461f41cb81d6072a116ca45094a114c6988c3f08fa133c2c483bb172e290a0e5c9010c9e1ae401b805d121a1b3447e88f510ce21a447d843509420c9c2748e2b038629ec30186150c26149c29488ed0f821ef411681cb0a9508b64008803100e206c50d8a2f0fbe11a455a866f0d460ac41b541cb86be07040e58cad18160c341b1836680bb21a456387190bb6241c1e4890114e223fc075805d0e0e326c381414386da0e1a02ec901086a128426c805d0a96071c46585170a06228c0a0c6df0c4e1c0202ec64f0d7210d42508801101a200c403881b10a21d1c50d87df08de11a4337844d0d3e1a8c16a8c1f14f616941af852507960e245848496806f10d433189050ba200dc2cf8bf50bc22b1c4864037920a04f447e88f510ce21a447d84350942241c0a0814309b21e1448687190a2a13fc2888a710d8a232c451822d08ee11d423881c701ca1b7c2b983670a961adc17d880d061e0c443d587790fca0c640c481fb1716017c476803718b202c402e47858ba210d425086cd0c1a1bb46c488491096213429487d30fbe) (ReplayFast.packedGroup 6 0xd4c1b782711a22003447b82a3042e3534138800d11ee320c1a9436f9906242a1a9cd850d9a0b4c0068535000e003c1388d1111ee0a8c10b894f1b0a1bac1b7819d0236263c420835312c2251419e890886a70b4c0068535000e003c1388d1111ee0a8c10b894f1b0a1bac1b7819d0236263c06b81990626155c0fd82a90bfe22cc2ba844708160e2c1c1835f154e20e42dd8353017a170c1e986b7089a199c2f38d8e8ccf278449d895714b6159417c86bb1485179e27486ed10920ddc4098b6514b6126c4d9444785a6003429a8007001e09c468888f70546085c4a78d850dd60dbc0ce811b131e21040fd82a90bfe22cc2ba85570026262c2f385ef06be2a9c1e9844701790f4e04a80d7009216ec2e085c3078225341e9890511fe240c47c84e918d50f4e3338ddb07a5199e5da893e87a721543e88e1d0cce384c58683d309360e3444289e112ae0e8435d867b0e1d38764158671086a384e49a8e0b867a254215dc2bb056a097a4a6cd8f1bb620ac3358669086610d44a682db11f1376e51786ed09d2278449d8ddb11fd253642a894c9bb7204419e899312ae0e8c4a8494d8e1a1c4435d84210a52149c439894d14d9363e49f8903176b0cf44ad436f975a1462169c00d000e253c13888f71a220a8c10b88410aae14d44598d8503b6075c6cd836f05a62ed44c586490d960fec6ed8d8f127e314e62989029b1f363c700c037114d363e15181fb055217fc700885f118222ec45885d309d237f43768843109221444098a5b1b1e19ec34b870a9c030d0c4a0893b071e24d26edc9451b9b369c4844d85801a001c4a782711a2236dc6838d85054624340f582171292070c6e5c33d12c936e640d885116a231841e08bb0858b0b1432f4db784e2003468888f70551369e1a188c498a70d0c45f49339942038439645358626314c4998da70a6a251c1b68ce892670c4c29a8c53128e003413888f70a6a2ed40068007129e09c4356898b1b4e24cc0838c649a230034003894f00ea34444c54da78a6a242a6ccc64f1bf1363e15482a30bfe07ec2bf4d87921635364a38ce9867a258a573cae112151e3e5028a0f0c1a284a29ac00d000e253c138831319d212bc3c786ad06ae34442ab8c531b0e1ac42848d4d0a6a363a2abc21916fe0aaa29ac31304e20d5c1ae81b7001a14d45738a9f0586155c05d809295cf09c418982a9054607ac5734d8f895e3662674c31318a609c40068007129e33a408384b30f1e1ac4356835706ba34446c38d8f05520a8c5bf81eb09662b9c6ccc5e10d8d363e0db8a9f0586024c059815c9b0f0c4c138835706ba06dc688800d000e253c174884099d30034003894f19d2262c5da827106aa1ab40b787a11266062c1c14ce999d23616006827111ed35c62f086c29a9b114c252878e9a6710d43388d1d8cc62dcc2e8890496ff18a45bf4ce99a220c4c6298271001a001c4a78ce900b60aa415188410b1e07ac0f885e11a66004c553840b010e366c05e4ae78d6e2b9c68e4d4797ae1702699c6e50bde1adc68ec5c108a62f5a688c00d00da2a9a683c63f0c56004a674c6c3000e016c138800d0e460dfc553806d017a0aa4651c40b088d210615486371081314e10b87cc96ff18f4009488f911e28dc50085cd140528de2e485d31411223e48289090b8a241a3c7c271001a001c4a7831316fe1e3c10c85711b7e314c1da80130c52223c15581b7146d314e2b8821908fa166c289862900251e3e5bf8271001a001c4a78e050f1e11f4289818f111e004a3c7c2710626003400383bf0822103c209878f055207c454f819906a61ada5bfc271001a001c4a7898b06aa144c03a816f08fa10443d082a896e72dcc2e985d713652dce50185d5136d264e3068584916707ac0f98243132622ca596c4ad17ad2b5e38084150e05066e0288b7280ef065c0cd80ab00ed29ce183831e933f13fc2888c44929f05d4373894f15ad20860748b2c8d0b036c5ff467b85c60b6c60545f98dae149c38586650a850abe0c68961030217e44ab8a5702260abc18f830704fa087411180351222257444188f10ba6142428a895b12ca34cc67b843512a117e60c0887512aa2fb41578685063e043c67488f11b1e07b46dd81f10bf2267c33d895b14e61b943738dcb188a20841aa819900de2a9a410c35310420e1a539c95b06ba05d423086b708be2d6c4b1499f9b36062c1b783548bf306045f68685063e33a46dd895d11e206344b082af021e363c488899f03b617e44ad499f831a25840c08bed055e1a1418f88f1020a22b40878d8f122233a46dd895d133e174c30880d714e612744b1871912ca34cc2748d0f0d462d7a539c95b10431c944b1468583022fb4157818d060e0c6c13e821d005a1a144ad81db033a064c27e817f011a02140db82f507051a160c08bed055e09f4478821d044619ee0c68961122225742fcc951081b0e8c54c42af864a0c741848ce8831b21d44aa840d03b607644ad867b06fe2a9c4a586d9031a25944b1895912a621cc4a68a711602255c4ae82af11e106360c687070bf2314c6a346818776220a33dc40d10ea25540e78af514e60e12206cd87081a0bcc6b8427b84f6223a2cec4e908dd10366518911031a21d44aa840d12962a9c4108383070e06641aa82d505d61c74340868500be00ac03b88f112ca0fb420986cd04fe)))) (q (q (q (ReplayFast.packedGroup 6 0x2a760478d9a9513023c6a24a4b811e2be2521c08f1959276e0478c4e93af023c62c4009811e0022008c08f0021274e0478be8930f023c4c347a1811e1e82009c08f0025263e047898e939f023c5c649cb811e2a7a174c08f05d1271e0478a9c82a3023c0a849c3811e2bd24dfc08f154d024e047809293571a6434a84e90849262e0c9819d099605fa4c2c20f0c1a15fa4bfc5250e2123f647e896f8686242a4aac1c312f9253e23e803308fd253627f85111649246e50e857c91fb0d0c35c88fd120d0a5e14b8ccc91fb23f41a1891a91fb0d0c4808b5b11f924e618b8036923724242ee8afe91fb0d0c18b8037120523de2ed890491b717544dc48b9899e1ada3c3c8d70f0e27ba459ca7113e122061bf83368f7f1b7c3708b24878f15b42ed8c67148a111c1e380450b791e1e5f289f08e431a5c39047678ba615fa390c6110ba6312a333cbcf1425197624f89b88b7f11fc0198b968b5b1c6438045a3887632022c8c035077d148e253852288e310d42e584e91a7110ae2e28d98811f023c47e4429895a1252047c08f13ad109e30a86ee883711c41ac43ef83ae0e0a11fc787047d09fe0828ad883e7184c33d408f811e24e41a1833d117225540f989c283ef2dac18c41f3884e10a42568ba8812304342598a651a6a164410d822308ae0e62047c3ef083625540f9871913b61b341828091186a2b64018808f04fe36ec12581f6811f07ec04784270856272c1148df103d607c462b43ef8836255456c8c35060a07cc38c89db0d9a1c944e3808f084e10a465a83ef13962a340808e1b0ba618344df85ad19a1106e19381f30e32276c0478427012210ac20d86b306120c2c12487bf0b82273c2ab891b06820fbc45c85a182120c9220dc1f30e32276c3668725138e023c33189851102106c2d089cf04fe272c5b989ab086a118c67b89bf12360c7452b83ee8b4307cc38c89db0d9a023c2ab891b196a0c744e581fb1be1155e32785cd05be185468c41f391ee07cc4aa8341116510961d1860d08ce0a5e3f886ec83e7155c49c808f084e10a44e18d311c3626fc4d581f31396103448d83ef186907ce56c8c351b7607ca13fc5db04fd023e4eb808f138e2d6c4e1408f93a6275c2158425011e1c8c34488fd0b7e272c34782ef1236082c2ee89cf0ac626ac16a85c3084e10a414b88b90942014c4e18d31137e0e8c1a185811272203c40c881710a21e4c3eb825f07aa08bc11c85a30b42255418281c3066a25bc1af86d90e190a5e4e989d70e460a5a2dfc9d7011e274c212842b0bbe1c8c3444535860e359a1f8c11315b10fbe10b821d0f7d0f9e61a8d2d15b1023e04789d683e700c43df408f93a6023c58089ca811f23f40f985ff13a60fc41f385790a6a191c38a85bf0cfe17744e789ab07de19743628499060a15e4213808f085230d418f8031045207ac19c814d071622e462381c100a634c41e589bf0ece204459c465d9272155e1a188b287df25542ab89550e2a0fbc047838b070a0d0445c8a8d03ae05ec5448dbc8b7f15e41f883e71566191a29ac8fd0bfe274c21383ef0856305c64a8535139e17742dc85bf0ac215d433381fb0cba2baa29ac5ff13561b3421384290a6a10942148b3911b6204c4e388490e421bb426c85550952270a47bc9c716b2270a46dc4e90c6f2ac459c45358a6a26fa291c10d1a6909fe213842b0a4507de19c80c30f7d07ce1f7809107e207cc60b828104fe34a40fb81ed11fa070c4aa833d0c6d22ce45c8297964e270a0f9c9d307e20f9c0f982970c8e0fc4048827f1a5223f40e189551b76155e19e89388a6b34c44e1429793b6274c0f985350bfe0a6c14b86310d9a272c213842911fa275c2ab88131092270c69889bf0dda0fbc1f883e709e613a446d8c83138d155e62a8a87127114d64e983f107ce273c2ab8647052e14d45c4872313ad199e366809111fa092461a8939041e1bbc32ec849102615fc2ea89aa8aaf0fc431885d91a5216fa0f9c26101220fc44b78283050207dc0f681f30cba155c4e7465d8c6218dc4ed82fb13961b4c2ff88fd067a31544aa880f0f66363419a4637863a24e22abc5bf0a6b17744eb4447948a2f5a194cb350ba2204c41684350cd10b4e169832886f319ac3278a0a865309c4194800d1a22111c1bc855707da197429a46259496373a2abc2e90c6e0aa229ac36d0a690ca622383ed1b0a0034003894f04e234442ab88f705520a8c2ff863703f6085c32e853506be0ca44b0866712b90ca61948e25067a25144a1864f1b9e1af43668be1101d14d61388d11001a23dc15181eb1bcd0ca64478905120e23c448486cd0d72158c3278dcf101e206c42885a706521c32223cdb71a2209c40068007129e262c1af8d850aae111c29a890511ee0b4c151890703f6189229acd1104e2003429a8217116514d66888271001a14d40fd88b391ee0a8a29ac447001a001c4a78d1104e2262c1af8d850a6a155c47b82d306da3894333833d128e24ec4a18c83047224fc2748acc8ccf257c312cdd30d9a25fc40745e7874626d2223c00d000e253c00986251a2209c44c5890911ee0db41518961042e102e19e894487a7174c10883ad13250dbe3d38a17143a21245814353848a0cd2169c5351a2209c40068007129e003c47b82a3042e0b4c1a9836d131e262c08d8bad03390d4e138800d11ee) (ReplayFast.packedGroup 6 0x2cc1c544098ada27cc096889f13ce1ef468884a70dc211d424885bf0811079e0a581e718c5053e0ee81d1029e024c123833a86fb0ac41a9882285070ef403a840f033909a61dd82210b35079e47e814b118e227c44e89a113aa1a6434d86bb12c627cc0968d9312fa0a0c25581df0e3e11d40ab802514260d7c4e780d70562025419c89b91216091441180fb01ee279c4748ab709e6210c42788490f661eac1bb8ae516fa11b40f3820d073e09a2141c8fd0296231c35d896313e6364c4be812d113e1a6434a869b13fa16d424c84a713ce26e41418a130e5213a43ab8bab1086212406b80f10f660ddc4748db703ae28140aa856d0bb20df4525833701520d7c5c3437d8fba0ac2141c14b11fa231c4f985b51372129c4f3849913fa1aec4b1812d113e0c5c38e8a0f086a20e42b6828300460dd44e7837f06fa1c4c158805502aa00cc0158031017a328c2cd47138ada04b419c85b3048a1c4c35b84970dc214c2389c89f08b2116c1cc8dc300aa055401980310b35008e0a589fd11fa231c35d896313e604b444f833706761ad415882470b66125c2928713078e23f40a588c70d76258c4f9812d0d321e1c2a18803143611a406b80f102aa23a401181929073052c38e8a0f086a23f446386bb12c627cc09683170d2e28141d185d107720dfc41c881715ce160241cc6990fae1d0c1ec846b0092035c0aa43b98296281447e88c70d76258c4f9812d062e0cdc158890b15c230b440b87431b6e2cc43c381d711d10a0e38e8a0f0d76258c4f98d93025a15b44b9837306fa20e435786df0dc21bdc19c8b25157e165c12283b90826089414182a892e725cc48548398ada04b444f89cf06fe26ac158832d00aa16ec0aa883900662afa4d5c56d025a227c19c86b7048a116422d83991b86015455f803302a925ce35d896313e604b444f833b048e0f1c35d896313e604b419b82b10bae15b421a87870fba1fcc58a8c228fbb1a642338469073a035c5c185988f0f136427588e90206067401181548b6b052c47e88c70d76258c4f9812d153e11d41ba837f004a0ac419c85b5048a208c22d8491117214c223ac89f066e0cec1588247004a0f1e0ee81d10125052e47e814b078e36346a243c791fa299c1e38a710d8a12a425688bf118222ec45a8475119213a46db87f3143a229c5d08c2c88eb23f453383c70d8a12b44608a71117622d41d184a9117e126434c8ac70bba229c5d088c5185a2a6440b88a90e86119c26c8bdc878f23f445e8a2d078e1b1425a8a6708ea167c3c3447593ea27ac4d589dc878f23f445e8a2d14ce2b1c36285c30bba126425a89eb13e21a6434b89dd13da26bc48083a3041e10342c0891f102e1d0c6db8b3108d6136446f80d708ea1c0c3ee86e11929052e47e8725029635146ba8d7b1b35052e47e87190e461c941e3814b150212b425288c512e62322540c8bd13ea27ac25989dd11ae26ae4f689ab135d052e1e388fd0e321c8c39286951a72052c4628a1113f622644e8899d14061aec4b08d8515022d5c23189b692e7230445f88bb135622d20a5cd39078e1c6439286c70b8625cc6568e3902961aec4ad414b829632b271cc725025a2a7c58d8b0b0676341c1bf8024995b23f44608cad114d052e35d814a9b3312044c2c0291c09052e34a895d029623c43068ab11309364e0968ac492e71b1c2e188fd121a232450389ff13761aec107843512ca361409689e9153e30b424d83a3078225ca69cc8d70e3227d41e386c70b8624044f68cad930a2c363068d92878f23f438c87230e4a176c6338499078e12b452288c9116a216c45d83c1114e22fc46285d709d232b421a8783161a096c61143c798ce176c6cc88bd078e34e2717c62f0c422c92715cd2d11d12b562538ad49c4300444124cad8d321a5442587f3195a1bb270ec0090022004c3f34b8991962e244764b7b89d22dea69ec5db1a79384e07b882284d31a5434d834d0696058c0b381610e6209a26f8c0bb0d1534464f387bd1a22129c35b848102160ac2688c9e70f7a0eec6884de7848a16f26edc98318ad26ae24d89aa9b93277424d89ae9b7b01540ae4cad88ce17fc6564d179a2e1bba6dbc6990746126c2334d9b8d721aec4af414b89b213a42778957029623426ccc6bb12b1363e35d88ac985b1a5c61645bf8a0e16fc6b686df0dc2315a616c5d5185936160968d85148936365938d749987330c3ab4d8588a636bc6b185b31a0e2c2a6bdc4ad025a0f2454f4d758d7227ba6a2c6b9118534e6596885a878f319c25983c69a6b0ac45db88229a5b140c28b8b249a53189c2cd4d1185621ada683c3111b9132b61ce8abe992b002400880130ffd16fe283845309461adc2df8d6c99070044004801310613206216868e98b300241124c5787760ed41fc801100260e52627c011002600243fd49858d2e2612614c5710d6d2fa63818ad709fe2c925f0c24514d50ac618782b0852f13a414b4bb58086011c2494b998086011419d4aa7954e275a129cb39154a094a5c6c9df0a1e23725c5c7030c56140c4324b898a0618ac4514b7f83d60922129c49f04a504d6229813509252d965c58b9911d92d66614848e85a717ec0fc408f811e0b4a57cc08f1a0d2bd60478b7e9083023c420405d811e01720dac08f0369153e047854e8eb7023c3ad4aa7811e35ea54fc08f1ae9)) (q (ReplayFast.packedGroup 6 0x2efa544c71d15112e662eb8db68e231c446b549738baa25ca312c5c50c49290e5cc8a4299471ae46514cbb872632ea41cc1bb1071110e22984429833171460c42e980060ba273fc3051cfd2efe2e48bbe8b670c3c2d94b89882a2e226c2c4ad1b090d4e18783529d4b1b8c2d64d738e4a35ca6cdc4131b3509f6182827c9d471a8c236463d8b2e2ba431e862900113a8631a873e9d3f127c1d185d11b6a15f406d80e919753a763718d65150d2eb647580fd17593a6e1c683930af931e66388a5918f13a661838cb49d2f00c400a4e838b9a3a0a74ac12d13dd34362e88d0c925f1e244974db39b6611b2749c12d13e5384e70988e896471c5c5914e91843a085c4114d0d8746183468689929d1f2a346884e8d8f0e0c7a745c5cf12153a2610d822300293a1e2cf85790bc1293e5278a8714e6032401883989d0b18546bf4e83841618443124c4b8ac6172462544c1826222f20b6c4c108a205b2740c8ed043a085c3f24adb84362b6a73fcc3514a22b6419a8031018607ac4184bad975a23aa73ec02f07792fc65f888e89ab724a46ad88e89c9f393c23741238076048a710ce2110050ba611082e89cf7116c09884909ab7023c5f84bad821e20ba5cfc3a31ab61bb220bc51b05972eb420b8b9f059628c2736c5171cd939e63f788f89cdf39bc0094d639212232c38a8d629cef03f408780148b070e4c1c68583132939d62ea88fc9c7300dc4a24d8d8e2a363471c4c3d818630f459d46f98df20342739cb3b022d397e38a8e5f17b639c628b8e6f8c661c1a15cc2b90b4d39b631c87049cd7114451c4e6990921d5a42dcc9310b631fa733c343120539961d4846e9cc7139c219854a9cc3145c28181e69cbf1c546d0cda10e061c04281862303cd397628b863f0e09396e59589b89cb31b5c293870e9caf042411183249cab0c2c07c83209ca72a344184d298ade34a2728c1b30a6134966928d6c9ab7212440983771ab6119a727c0d7064939361d189b8997f038465f4711884610843884e4b8fbe19ba724c60d0ba61bb440a8da496ab355c1e48d31092606f45aa4e478b3e0f22722c21d0ffd38f61ab8e3d06b9390e20886429c8313fc62b47d58faa16aa651c64f1945362e5e28d8a9ad72fac6b5870c97ff03845ff4e3d836e05ea617c109185d38ee23189b492e7126c4b94d8d9b1a2ff25d1cbd7174538e638a8da10e061c04281862317f51b7636e866e9bcf1c546f34e21945e1d5a5dfc239177d35261088d489c0b086c11187fa9bcf177c5444db7886a2ee26cdc02f077d2e8e2ed8ba29b1b145c6444d7b8b9e26e267fc5bd0b7207ac67f4d75844620c26b2c58f0e01293e1838a4e9ac71c0c56b87010a06188c451491b8fe61a7448d4ba38ada34042de800703d62e8a6a4c3ad0b01351649183a3123134e6111821b0fc93446111821b104532b670280350901328e40d88510b4e1a746304c7b831e0d72631c009077917f62b785fc953f04b454f4c4189a6117a619c5630b92340a5f0c52718f52f7635a8d07166d2e6e32a85a6908f0e644234b0f94a231045874b878ac60e8c6a48580970707ac5874b71895a27aa174c63105d20ab258cc4ad12012c5647484b311b92bde1868357066a0b1e1638b1895cf12cc551c4ad13b92a064c581b7032528ee10e883090b7103c42d49ab8a62125a4b9c3a31022286c107858111fa30542b28567186523f61d1881114362e6c595485b98fe18b41de8035167d20e604281b102aa1f7601380588f0f03e408488228e7f1b8c3804713894e27ca34dc5db10b516fe36f8d648b6f15d46f345b59182103445445b3801e2f8223ac0231279110e09684a71b5e358c1cb44098a22079a1dcc0330b3108fe037819c83cf00240098e2082b700f411f414b878e091c55140b587762bda011c14b18c6052c0118a1303ce23f4463889f0d321a5434d86bb12c627cc0968d93081225f405a8499094e12ac4f389fd09d22ad45d5884301ae1ecc0aa815b06be273c1a6805502be0ac419c824516e2208a0adc409070d02d60a58023142623f446386bb12c627cc6c9897d025a10240f3889f113a26844ea86990d2a1a6c23a815b004a055c1af89cf016602d415880d7121626e419c8245104602fc07d845b01ee279c59b849111d216dc2d9852509e61a445078ab71086213c42487b310a21eac1bb834d0e222df423681670c9a331c1cf87da850f185c03382948047079c47e814b118e227c34c869b0d76258c4f9812d0812275c0118929140a084c14384990956129c4fe89e713720e8c1dc89cf0b6a28ec18c4287842623f40a588c70d76258c4f98d9312fa04b420486970d3611d40ad802502ae0d7c02482b101ae242c19c8319137208bc3d187a70baa1ecc39f8a1d0afe2b94143825e8813227c0ee89cf029e11d2011c14b11fa231c35d8963081211840f384430046283a221c89f0c5a31fc2ec8b3f006a0ac41de8a4b08860bcc3494023829623f446381e70d76258c4f985bf025a227c01189cf0b6a1c4c48545b581ae16d40aa4713829623f446389f303ce1aec4b185bf1372175c44f89d712520b7c1038023139e0dd425589fd086a1264204812d0d321a6c18c87a90f4e1d0c61184690e261e1c1584023829623f446389f3137212ac4fe843509321aec4b18409004625ca2dfc12d113e11d40ad89cf0b6b) (ReplayFast.packedGroup 6 0xde64f181811186045c061837919de282a1bcc1c706f13c8e357831f1d2a257c4728105118633061a089068df31bac37c405780ae3a544af86af063e0e0448383411416230c0a986c480af1abc18f8e95182e07040b78979063a00c406b81fb12be27344cc8895070a33047028f130ff6280449281e5120e015c2f38a0d0682282c4618d671556043447289f913c613ac71a4cc18d5e0c7c74a8c17001e03e452b8cc11186278c0e086cb0d5a05ec4fc83791e4328342f3c71914150de624e84eb14c627bc2928ee282df1abc18f816f01f2241c0d6c8c303173a541a0895e82f71c94505416f8dc6283437386af063a0c7c01880d703f61b2c44b8e051e261fec500892503da186c1aa8f23118605ec5a6818b02de278c1c3838313860b54504888f0bce1614672881313f220b4392837882f705ec0468085035a3c82791c6af063a0c7c01887fb03da0d5478986e7020a05ec046808503a23c861c3838305ea3c663918a0a9df3082c77c4e9594163c643928e9513f13c667908305063a0c7c01886c51e323c8c0c0811701862c3a791c6c3060a0c7c18e889711ca330472e8dbb139e07644ed85e09d2b3c844f18305063e1c643918deb141a1b3474a88e5198209fc6dd88c31402223c24e860d19a13a56182831d1e463a545874f2383021c645068deb1e42278c182831d063e00c4461811701862b144bc8cdd13693c86182831d063e00c406b81fb139a266444a8b4d14ae04344728f130ff6230c49281e51b7607ac4838a0114d629c467787190386283477c89789e3f12b44f74ae386ca2b8a78eca7113dd3c6e4098f0c9e330c1418e831f029a2c3a78bc32502121fea78ac325063a0c246604f13843a085c3fd4a3d869a28f43774f118d5e359a787cbf907762bec004404980920f6264bc10703392bd657a8c969de328bc408820b1de13c3630685d10af92c4e4088a2f16252d2e2688b4a94c3081c16f831914c20a52785c45b024e124a784c4ef1d592fa66098be90dbe2532783c38b070a07744df4a218db20d34572816102c62882048c0911a4e1c8c551caa30d8908f6012823c9a4f1c8c5164cb3867a2402048c09113c9102e619861b1561024645984b31212024463388d708a636144b08cb3021a102a659c909195a0c94205489b821a055a048c72511ae0f2425989091136291454f85e10122102c4b04139818604e260bc1490186349a5e4c9930b02158c50443f987f2004c0048011072a0e6423e46518c3a0a542028584877f1ab437086df0906245c00483be8b5712b458586b5166d08de32882370b55269e36c8cb2904313cc376884d01ce1d0c23740db8baa20844088a1b1cea305406d8c1681d303a45e44135826a12944d383c8957b0c2455e4f0583622a02781c43519ed0b6e17182db14d9311e0488a2c8d9f1b3c30386ec8fd31f143f44bbd943628bc5de4987987e2372387c08f11510c56047807500da01cc4df8847062a35a44c341a786ca0d340d3870e881313fc20441b58e3a06d25cfc61b173d0d8e1828c4718910ade1b1834b056e1c3257cc7070e061b8457c40c7818a031c13a4f018632204c35287669dff0fac1fb86429dfb1b8c3814efb894a35b277cc1c709de38d630d86d30de6213c3bc879f180a288c16bc26305ae0a32323c3eb07ee191a5a8c81b10a22f045a88c1f18c208bc1e0835f0a4a38d277bc5d51a053bd638c89289de71b8c370817e9de3186c5814eef8446086c1cc4e5d83d607bc19a462f8c5e1a4a5c5ce5d17161c02776c47315b921e643c87ce976f0c445db4eeb8c1a2782774c60d1af92fa667d8be89dcf277c675c4a513d532ee0878cea982f139c26d84651975300e60b8c030c46249a772c6ed0d3a1d9a3f8c60d0fe1324625c86c48fe3127c1d185d1192215f434e86a30ed61fc42784ee38792125a770c213166939962738e6492970be417d894a98032fd460086231405311e623824a90a70fe44294db7889e11a2429c0111b6d07f60fe823510a53b7e27581869dab0d0c4804e7f9cfe256a3aec6d109c21d72638cc710d9a276265dccbb0b01289e1808a269cfb1b840084cb18dca3b52100ccb119761604100857c84eb1b9413a4413882639f26accd590b2d3b7636f8e1c996313846584eaf9d5e1c1a76dc1eb18913b661828bed14d530f60078c3c988f0c14624808d059a311c5284ae38db205842948ae306993b5e08a87fe9dab17d41ae4eb58d5a1b7c3708eb49da72b5c38087030c4613fc64a4ed1822a0404411461f8c3e182c3f04ecf89c2113c5d54ecd84262da25dac115020220c2116c453176a08b2765c6e70d6d3b2676389070bae26d2763c5cb0b9a23e26efc5251a6132e665c892a929f253c6ef45498a92350c1eb4ec5860e2d3209ac4a502693b0e192831d061230fa5b4c61b16d13b060618ad89d7f0eec08584849d7b193c2e585a49d7736bc4f94eb98ada176459f85950b6e3ade01a83948b1311f42c486b69d6b315c23e4dbd821636f2759c9431b0a24f2758c0ff02222092757c63317b53ab630a86f49d5700a40ae4ea994e222f2753c6190af93a7e58e89f29d0727d409688c89883034c6204db78012004c3fe43b987722ba2278c60d093e10942788e9e8ebb113c3ae4db38752183c6d9493381e624ca6b5c2df1d0523f624d88fc970f171c5c34bbf8d7a))) (q (q (ReplayFast.packedGroup 6 0x15b42ed859881073bac4f2403b80762bba02bc8d1031a2582023c52903461512022c7230d7e26d2021cb37025a12ac4d5404196b2124a006c6a10d4e2d7a005c4e90ba20e8c30689670d11000e0208003001a002c3ff889f008e010c2528a5e8083000c006800b0fca0104045808901062a1402b87d9077a10a444f8089008e003400180430016011441287ff095a0542022c00d0006002c44f8719105e1b34214883109d216ac35d8de1086a126c044804700860e3c3f380450ffe193c53d81510a4a1afc24b8add0bfe29746904057801a000c005886100ae20922cfcb270ffd015e44f80570d8a227a02bc4ad0ffd0116449804500ad05a62cf81688ff7167c3fd4a6f8b3e35c2533cbe500ad292e2cf8b0e86c7167c1b14a378b3e3b8a506c59f1879282e75c805690b7216c02b48978b3e225a504c59f15ed280667f805693f32e8c02b469b8d36015a4f7cbe700ad033606680568b7f16fc02b45b38b66015a0a5c14b00ad0df61be8056829f053c02b45b78b6e015a4f1cd4700ad27366c2805686a70d4c02b48f791ee015a163c59f058d26d65a3805693332afc02b49799b3a015a4afcb3f00ad250e63f8056924b319c02b491b9a02015a483ca4b00ad239661d8056918732dc02b488b9846015a41fc59f107d21d6588805690e329f402b42438486015a123c24700ad091612280568cb7196c02b45b18b62015a32bc65700ad15d62ba80568bc3167c2f045db8bb6015a125c59f049517062e080568b7716ec02b45bd8b7a015a2dcc5b900ad16be2d780568ae715cc02b456d8ada015a2ecc5d900ad17762ee80568bc7167c2f1486994ce015a022c89f008e011469e48618b560d0443446898746126c27484251236119a020c04110d110a644f8b5b111501061f5868910c2227c04480470082010c55585310852222a344c3410b55188631086888cc313846db45ab911621d402380450cc221842d5889e8cc31984438834310d1198643a800304fa380a213c0c51695015e02b8a0a87931b4c213416985a2198202bccef02d2015c4a183c912be0cf448343c994163c7c1e48537153e27ba44bc45316a909be371898f04de0f1a44ac09b0a950d5e1b6830d06ad223e42688171dc9221e4018aa08ff7070c562836d061a263c163812503ae2b4a3cac4e915691d7e1c5838705da26fa368c6d11d9d0dc630a8d9684db1b8c38c870282d3230c0b48a0900ae00da0b4cf1906e225e402b894302d2239417d826d120e083c1a188c3141626d451689e3030703c45618b3082d3282c3af8a0d1ce205a40c187028ebf3c744f1837112f21b4c483826d139a266444a8e3a84671d740ec8a9d137e08ca3aec38707160bcc4df43718ebe015c4a1889713860dc44838387035e2f0c3ae475f80ae250c4838dd70ebb0cf44af41838e02140c0c1474b86da0fba2f3c453094e11fa26ec2fb06a109b61368a0088370c2c54143b98da2137437643798c2a2f1a175c6d914dd0a3e043808d03c509b65808a0a83170c9418e86b30771060e3118c4e80af3a544af8cc100ad05a637086df189d05661838a73150e0dc43af8cb1083501a60e2818880af230c0b480571d2a225c546818b124a241c505815913f209b41bf8deb030601a44f1426d9186282c13686c4835b17fc697415983be1c945ad8d73096a0e2c161815901260bd40df86870ab9056604280b302b1060e74a810d064a0c7c18487fb004e20e444341698306280202bc057140205a44618183951a060a02bc057124a05a4461818b951a2aec7898f1682d3062c4834057920e015c0d64069881a26d202bc05700d2278c4838897078e075c47281df13f209b414781690d8a282a0b4ca0905be3a544af85e702d22832147c2eb1e320e12136cf1f141508ce175838480d3225c52b8069064a0c7c35a83091d6e12044f784a5141505ee2b3823304ca07a2034c9071d2a257c086826c80af015c4e68999112a0e1c0348907051e07941848dbb15760c7c18e8b4d1402249406b810d03da2394461835702f625e2147ca57112e1fec08a8325063e381475b86b51402120c24084d90aa227e450589cd133222546f58719096628344618785136901a61c1838713c601a45008379051e241a1bcca0111ca3c545f68e04851f0b542f38a0d09e6282c3928deb13f20a3c30a89b51d92368a147ce9512be249465a830b030609b61a088c280d3278c1c383830bce28340348a0b05aa3a544af87250e4637ac4fc890702d3183427986cd0dda212c3ef88491026210c428884d139a266444a8a3707a632146fe858d0ce2194c21d84331ba2302c39687c102ca1d72034c57913c60e1c1c182d50bce283474a895f139a266444a88e514161c943918deb1e2a2fb44fc860d03f63c4c27486cd124a1bb4421884f1092212c42688510f3e204c3ef8907111e06a41e98c85179237f433883a90ca610ec6e88c0b0e961e5439687c10eba01a40b4826d051d060e7028dbb1e2d05be2758b3c80af05bc02b838707060b544838f2312f21abc18e831f0062035c4e68999112a060c52b810d1c0a3c4c3fd88c3140224940f2817b8bce283477c817b13f1060e79189790d5e0c7c18e86cb0d5a3c844f18e9512be0bf401880d703f627344cc8895156e13cc42187b306f22a347028f130ff6280449281e519e638d40c183610699) (ReplayFast.packedGroup 6 0x16ac4ba86d3041e0a3a19dc9fd120602e449f833d12b60d0c45f815b07aa1e8417682e705de074409483750a9e16ac19d833712ea07d43698831049600942598b2d1362277c4fd80b9127e240c1ea869b13ee083c686446d874611b43518f0c8ddf06bc5e146e9821a0c820adc15b127e02e44fe43fd96760dcc12543af87fa0ebc3f4843c8ccb0f541af836d12ea2b2c575464585822dfa2f9c1dd1125056e4fe8c5302b6314c49085f313ee2dc41ea86150d8e24942e186448be724842f9895b18a626c42e8821307aa18543668df315d63434424884b13be204c3ef8a65139a2c1c4818bd706f20f3c53446459afe0b7c48145f3867a240a2eac925165a1a6a178c56d0d6d0aee094823c818b1cf418c40b9817222fc062831d064a042433240c5817222fc0b489df12062a341ea81fb018a19944188d67063e36ec55d88e101ae27dc49084f30c3626c41d185d50b0a205c40987431092365423640c583f602e445f816913be0f540848223043a0c7c4fb8921060e186c1b386d305761b0c36285c3093226c41d18ccf1092031215dc0b9117e05a44ef83d519160a3e68689b082d32a3408684b3063e0c9435a8309139612020adcc8b1585031e36685cd0c2a0b7c3278b52818b1bbc1ea40b9817227dc06285db02b6062c0ad89df018e039c1ea84f3017227dc6dd80c50d9a249424c8b010ada176c15d89030dd607ec111821f18fa1994418861505be0c7c0648821173a1adc1ce878d133226c42f980530bae191412f834107d608bc4ad81c30dd1031e05c89f71b76238454e8bed1ae903164818b47017227dc6dd8ad9186a292c01880c3106102e60ad89df07aa02e43b98c8a8173056c4ef89030fe20f5409e8aab12422aec51d88e109e602e45438c35063a0c944ad8665047200ac56689fb1a0a0bbc1478d9e8173056c4ef83d50fe21b3455589211476238427981fb017227ec3068ab11ba502e60ad87f11556248410e8665063e2aec41880c5147604f468282ef051e0e140d88093017228341bd80c702d20bc43478c8305361b9c1ae4a0d941a324251dcabb03022fb451d8a9c9557240c3f883d51866204c6ee47f187aa056c4ef82bb0ee71fc44d842bb93f6322c533422d89e61dca0adc15b045a27dc55589031ad6248415d831f15762ed2555cc8b1555056e0ad892105762aec55f42bb8576240a0adc90302b60aee1828b4682b733ac48186c70bba27ec16f822d13ee082c4d8805307aa18342e189c5157e0794778878d1056215412f83790cd61b3455c8b69068208bc21c82bb10861a9434b895b0386056c3d981a706cd2afe675822d176a0c84656845313d529a616f860d1de2345c687878d0c92158456e825e949f115c4e78a68949311e4190422d88c23b9c11689ea93ff0b7c742422d924a391c116466586120c2c41843d593fa27fc38c8ac307a9105e1058bee87ab27f44ff87190d8a2b4c49f88bf12060f5461a8b4687ab22fc58789b113fa27fc38c84b90d86240c5aa80530b86293c47089df01ce126455f84d903f600c408b80c301922d644fb8a250746105c23789fb0fda1fcc4288783143a0f641ea8c2d0b022cd433283c10d3a292424b4b598e3221a451b84c51ca214c40df838696ab2b4c49f8ad9168f0d044ad4b0f99d627f255fcb4713fe2b4c49f89fd0e321c1c38186e10dbe320c31986af063a2b1c2c786c5063e2afc0a68a6f019a2c3a55fc9ff15a624fc4fe87190e0e1c0c357831d158e163c36f8abf149e2cfe18e831f00621c64512822907ce07ac5388a6a949f2b4c49f89fd13fe1c640c0890317da2a7459f87030e0e1abc37086df1e220c7c64188bf195610640f5834112b639fc70883731de6293a59fcb3f168f256c4ff89fd0e32240c36289eb095a0d0445f4b3f93fe145c2818c8313fa1c64569893f0dbe1c042f8851503022a745f686c515b20c1435b8cab08be121c5c14aef95de2c460e8818c829330d456c80311622289411483e70292033220bcdfb0c6a0bbc380873f0dc2105a588c5d915112c3e569893f0212394a569cad313f92c365138a2095f315d418786b695ef391c6d74af397ae16f2577c87b070a0dcc1e34add845e1702569c9ff0e32399c45f8ac3964e27aa55fcaf913a62c8438188310c7e39f2555c4611dce1b12553c24511862e4419a47f1911a27144c887f0953b0c9418e830919551fc658687f0950b2d6c49f49d79542350c5ea4897821a179a116c4a508a608b444b89d71aed2a0e1c382c1035e02dc0494a7d8ebe270c0e887a084e304245468014811f003c138808f1c79293e4b381989417114c35b426f941e02444624003800609ba3fdc0030ff51d7e001875e93b7000c5534233800608ca3aec0030eb9275e0018c46939f000c777431580060c524e5c0031d6d270e0018f06937f000c505494f8006253a4d5c003149d211e0018846878f000c1e3414b8006052a0a7c003029d148e0018522931f000c669475b80061d6a4b3c0031539241e0018b96913f000c6a048938006241a3fec0030ff921ee00189da90c3000c4eb47a180061e821cac00307290e6e001839a87e7000c1f943f580060fd21ccc00307311a26001887a87d3000c1f445ab8006263a214c003139d0e3e00189ca8347000c579418d8006270a0a8c003137d024e001809281172f7409680248113)) (q (ReplayFast.packedGroup 6 0x163c35f87068ee71b7c37086f70b1e1abc20f8bfb0ee61c1c4a6831f08ee1b123b9c7190f7d1bde36f86e118ae1aac2ca86f70d86370a210c6e10dbe1ab401880090a22120a20fc6df0dc2315c18b841f084219964b786648d2b0dac4634665918e1b7c4a687131d69108636f86e118ae0c5c2ed84210686228c2888efb1201134e26984d5868623fa269c317084222ec4f387191545108637086df18ae108438c8a2d0812133677d88bc88431084211c71d17d1108636f86e118ae178c20fc6e10dbe1aac2ca85990c7218ec20ec01318b10f7e56c883f07cd0f76577887a87b701ec49185d310d6351448c8053086a036c3e883d88677174c668407f899a22e203ec4d309aa1ada03dc9d500f626f419d89d9135201fc03e895309d2126c3ea407d9b5201f42e189a900f626f419d89d9083e107447d83db09d2329440287d313820f5c5938053116d01fe03f895307b725cc362407f8d2a26a419d89d900f626f4274849b108a329203ec9a90676276403d89bd0d86254c274849b194a200c517807d0d2a1bc203ec6c30676276436689a900f626f419d89d90842108c20e895309d2126c53d407b938226a44ea8665126e20c403d84a102d222da03dc9d5094a114c4d48665126e20c420f841d00f6043453285e70902170c26c839d143e329203dc8b711f62754252807b1352014c52a89a90676276420f841d0f760f5a03dc9d507be0f741ed807f00fa01ec4ad8c9d0d72176c3b9495b8d7227544ad87738ee627524adc69506762764211841d0b8617745d789d0906320c44a9c72513a920c638a89d48e7b114c6924715895e1b1219dc33b13821c7c4ea854989521b121eac50b0e0d0cee47d83d50676270420f89d50e2a274438c8b27116e26a45ea87cf10a215242108c608e2b27542a489c10e2a26a45f986c514e2272424c89bd0d721cf21eac5490b9e26a219dc9d50a921a7434a83d5103a286c4e0869f0d96152419d89370db225b438c870314e629c436284d901ae26f424c84688a93152441889370842108c20e89d50e320c7461a8a87158e299c357895312da170c4e887010d761b642ff8d1a8a93256c4d48421083e10740fd89d50e321b145638a6711f612642e189d112e625d44de8a2d116e014c670854905aa07041c549758846107c20e83a306520f442ff8b210fa2136473a4973895227024adc3df00f601fc1ed83dd00fa32744ea893f8e3221a2490c5070e0515562aa855f03660784348c093031a196c348488f8c1a223a481c6d314790ade36c82b6834f1b640d348e1906225ca0bdc20302f5031e35c80c6917f075c64b42378b9a08da446c6111dc1215e35c8ebc8ddf06c437747298d76269a175c6bb05d515762838b8c8a6f14dc39444b78a6e12da0f1c53703c5147e29b851e8a3714dc28d45198a6e146225dc537097512e629b84b8889314dc22445318a6e14c2299c5370a65147629b851c8173157405c455b8ab602e22acc559017115562aa80b88abf157c05c41e183c202e20e9c1d3017113f627e80b889f713ec05c44f989f202e22a9c5530171077e0ef80b88947128c05c44ab895602e2222c445017114be29780b88a5b14b405c4441888202e2282c5050171143628680b88a17142c05c45098a1202e2287c50f017115362a680b88e4f1c9c05c45518aa202e2258c4b10171141e28380b8896b12d405c471b8e3602e2392c725017112a625480b8895f12bc05c41db83b602e238bc71701711c7e38f80b8906319944ea47f181162c2a3ddc42108461eea332c8fb0cca0d0c45b46658cca0cec3f889d10bba1c8c36484ad13811fc647d833b0046198c3f889c90c1a174c2108423083a1b3468d47f18bb61fa653285d48fab3294400885118e10cee3ea833b1392158c4ea84210846008c47d85c907aa207c42b8e0f0ccb19944ec433b86761f5645b834311f50cee4ea8423083e008c47d8b0113a2173419d89d90d9a1fa463c8859049e1f5219dc9d511f60cf44a98e4716460cec4e047e98dd631c23ddc7cf10a2383a3b9ca4513811cf6211841f083a158c2e383a31add199638c89d5164e27021eac41f08461692147c5b9136a17bc4cc415b9de6024c05b8198829f083c6f940b9920627f405c893f068622fc0a787231585053e4fe8903017224fc19e895b068622fc0ad89fb051e075c1e388e1029e277c332897503861fec123414f87aa27f405c893f12060d0c45f828f03ae23844fd84f301e2053c4fb820f0c1a174c062cb6b0189053e48189fd017224fc19e895b068622fc14781dd08521cf40a789248e7b27f448180b9127e0cf44ad8343117e391c4f5833b895a2a7a147c33b051e0e0a332c9fd017224fc481833d12b60d0c45f8a650e7a19944fb473d8b860f5405c893f05f61b4c011890302b60a144e28991111a083c3068c5d06de2df4421884901da03743d98851102626c415b899314b632140008cbd02ce1372147c3d513fa240c05c893f067a256c1a188bf13f60a3c39e89f7041e37cc4e689ea8e7b240c4fe80b9127e0d0c45f833d12b62994332c5db1c8e36bc4f5428f920627f405c893f13f60f5419e895b067610a41af8343117e056c2d5897505f61b4c4ef828f13ee17543328c1f0bfe217442a87bb145e0d2c55b826119aa2382147c90313fa02e449f833d12b60f541a188bf02b6) (q (ReplayFast.packedGroup 6 0x198c49c83850716024445d81b9130b0dcc2148c3515b21b144b381e1006220fc73984b8927323fc49d87230cc6063449c887b12ae02441a088ba92730e3c0e881af117629440dc48b7837222ea3e2c2c901251a463af838503c20542332c4a917ad0aee04282ba8c430434656815d130a2dba2c7c1db10f5134e39381e103a61a4206cc16301b2061a20fc3050d6d107632b8620836b04645fc8e6d002106ce3e287348233010c2c781b5083e1b8436f86ad0d5e0464111821b043e10744518719063e1b144348b011c8e06ca20ec1b50232086c10f82230086163c20f86e10dbe1b2c35686af0e320c7c4348b010d8a1c1c72381b3002232345e587d905be107428d84b5022d1076327850f032230c46aa41b387d20f5454680c30972125c29881bf084206cc1c141b98682255a08cc043083e046449d81b909a6176a0dccac700850466021858f0dc21b7c38c8b211bce199408c88a31212142c49c87d5114d04662c780431642107c35581190b2a103c6ac41198cca1b8c0218367083a379c2c78b210e3206d4110821903f6107c37086df0d961ab435785c30bb6391c1a188b7138a268c59388251cc204640dc833d1159271638c850b17b6269e25a86c49347136424d89a311be145c64a49a385f6008c07883190f461ea440d88510e8611a44f886a30c9e169c3948c1f045e2ca44ac48b78e32269a0dcc1311c3603540dc85308ccb010c6f3858f16421c6464489450a1624f4593803711551076021858f036a1b8436f86eb083a199453f890f11de38fc4678ac7126a170c2ef85db128a0b7c45b8831115522de327893d184e2a12332c6df0dc206d420e878b0b1e1aac4d189cb0b2a010c2ed85df083e1c6437183670b1e06d40fd86cb0d5e38fc45b82fb0686269c3e780f106321e8c33289b08f9f1f3c45246658d8a19944e0c8c5137b2c9c4f8466585f6214416f864f137a355460f8729106a0d7c3d5831901e219944528b1d11bd26f625a8bd09347010c38c89a3116f2c0445b49a380861c644d18343136322a44d4cb27123d21c643884a913f1268e0da80430e321b7c370841d0f16268c1a189a7916a2c9c4d749a38b1e010c38c8e3f0dc60d9c0da81eb05f6008c0fd86cb0d5e0d0c19e886916021b1424c89a3164e12d44ac88df09d60cd4078835f08520c6404a87a30f521ecc6378743111211bc1d2807a9347173c46288a5115a0b7c32780f114d60c6425487a7086a392a03dc07b16190b6e03d82da933701ec77c499180f6288206dc07b01b5138e03d84e2840301ec100461f80f6187a4bac07b143113c603d84f0824701ec091477b80f61dea172c07b05c925ce03d8cbc92db01ec615478580f61e124adc07b1ba11d2603d87488a7b01ec29e473980f61ce2231c07b08c5254e03d8c24929b01ec64347e180f629b23edc07b13450f9603d83e48f8301ec3e0475380f61f821adc07b06b51d1603d87528e8301ec3a2473580f61f6a37cc07b0e8108fe03d8b66823701ec51140439216046c632811b121633a402181b50d5e3a4c037411b8e6a251a037c339066e0dcc41f40438e6a251c2c787bf07aa2534485841f0e6a06d40fd86e10dc61ab435786ab12fa279c4dc82fb093608fc03788e909d60c643d48743068611bc46389f3073a2c2c0218b1b0b2901be37086df0dc61abc3758d2d1c7e254c018811b112601bc4ad411b8dc61abc37c811b018622024adc08503b203440cc80f702fd254e1a18953118d08fe36f86af01ae03ac07888c711d2224c0eb8d2d047d254e44981d7047d253639a8d86926f33a448548fb98ca242a021cb1d06ea010a41fc1eb04951e2e002800f04490f5638f83d48f0307842144735937224dc47d81b5043e086c0fd86e312fa34443df890b12522a341fd88c70f7601ec4858a8d118e014c24f80bf113a26842e186cb0d5e2b6406b80c3107e2fc419b83390bb20d7c214822f141e025416f825f0f161e343c987b314361cd45138b0d0d4a12fc50c82670c9a18143c04937883e279a47dc1b50436163c20f86e10dbe1b8c35786ab0dd616544e58011151a103c38380d106fe0c7c0618337121622e646387bb8682258a2c7c6df0dc206d42c7863900221eec6268ac71a211eee0da86e10dbe18e400480130c760c5c11241b58dc21b7c3dd81b50e3222e431c88a306862f6c5938c949173107c0da87190dc21b7c355859b0e0e103c63148b792121f544538939108b150436247d5964e24023e7cb2711bd17a61a188a4836b1b8c4be87bb0d5e242c0da835f06c2258c1a18e9f118d095e19b812506f906d63df86ab0dc2370c2cd89b90b2e170c207839d16820fec3dd841f121622744d089e70dc625f436581b50e0e283c2f1871f04ae035c07580f1118e2c7c474425780f6126c0118783197e0bec3c8846f09d6095c3e787d30f66214441681a718d217a45cc4257886a0bec01186f707b221743d582568f071fb43f988510f061bda3ddc6eb0f762d1453f89470faa20c6593893c8fab38a445547bb986a1b8436f86ab189a2fec4a3859b081e2c823b9ca8512791bde634848d086a0f441ec80511789199646880f112ad1086046899a883f1b8436f86af0d56315c210859b083e0c7462644218dbe1b8462b86ad08421dcc28884830dee199410d810107d1199633289468def1dcc2888eb50dee) (ReplayFast.packedGroup 6 0x167449180d719e12c8e0898bed169a3b0c0f789cb11052c7e59181f69637247458d8928921f176c4cc43db87b623b23f1c6010fe6287470c8b3903f617fc68a41a3870a0e2c41381a287b70f6c5a0890f12522ca40fb813d138a2cfa1edcb41121e24a459489230dd62c7c45481f717da23b448c84a1168a035c089810f123a1f8c184831d03f60f6c49389fd1c32205c3a18b2b09b21c0c38386e118052d160fb88a91682243c476891909422ca43758b1f063e0c9435781fb159e1c046a8891d07b6300a5a0c8ed068607da594c1f711da2ca459fc34112212ca647689290dd62c7c0fb86c3147e2c8e1a1890e947f04646b28c34938b0c1459f49a9921e233465d8ad8915333b449441f7925226a439289a915ee249c58f81f7123a22a44768929138a248c2ea86cd09d2245443586b90c9e28fc30986031232126c21a8a7b161f19ec6aa8cc9105528fe36686ed10961f7c6908918938b26a458f81f7123a2bdc5878926936309b47528415138926a64d8892883ef22a40fb89a9125107de4548af7124e2c7c0fb8929147e05a4487442b8d9a1dac42587df1086214440d860d0c9e1ae42b1842b1a4212341718738947f2c8c39284b31c8e247c51f8a5f0bce06f45c78530964723b4591833d12212c8e4e6891e963f3bd44954af78e4624a20fbc107119a043448780d7125212cc476872509de360442787ab067a244453285c315ee24944918b650c1a07da57bcaf7123d2c6e538891e961f002c48c44c398ba210c42788490f3e204c2614b0d80ca0184583c2fd00f52bbe01b88c695bb14946c44ad396fa1ea43a18e5a9597084c5544ac387462aa2169c57705a61ada55fc1c70ed23602116c49f04591a8631c862700210d3e0b381610fc10d261a486a1069d2ac622280bc95571b346f44a9f812a01ea54ec3f507e60fa428f83f8950b1c943624a6d8e4e283a534c4f317792966019890694ab12b44f64a4b8562224a51ec65f13c528ee22b83988abb1b8c2ae87029447134c2ad454581461dec2a2470f915e22943878eb091e723cc4658ec511fd288608a8f0e8147028c2a24a1f8ada165a2a1c26704c61f82051c0a30a85286639381df07110b2638e8ea0811b0bbc6cf82a3010e023416483850706078c3934a0d925a0abe15788d093fb1c8c53346918e4a1a424b8c0ef075a3a8c6a446cf8d9e3214376869d0afa35241d48974916f15b42dd46ef8d6a0c2c02043af904e078a162c7df143a16141d78670837336ec16240b7816e1bbc0dc88bb058b2a3472b883a837323fc16281b88ddf36ec05b42c593ce2a8c05b82c50d86176c61a8ad91b76162c111836308b6045a162cad91b7630fa154c87b1bae1bbc0c640b7816e279a0d1c1b103c5054e28586fe816f135415489e7141a27a447f80b702a60c7418f8a25006208a40f581f10d8a068c45d8117116e0d044ab85b3019a10a4245848703b217042df82c5071522de53789e683472a8c4f34153816e23fc50689e913ce0aa435986af060a0c24362870115ae255c32185ef068222ec5378b2d17b2170205bc9fd12e227844f288ff0ba60aa448e82df141a27a44f38611070a0e1c21081c1016e068c17a82c10db2054c35986af060a1b14381870115ae255c26c85530c860d841fb896b0a3617040eb83c1135a275c45d415393ce0e141548387016e0bd416088ff063e1b146958153116d27f650689e913ce0aa41838ea50dc627f456b8bb30c85194656f8a59186d130e42887b30d9a184410582df0ba633dc6878cf30e4206a464286510b0a346435286a3013231a400e81a717d61d244c889fb09ca1c242614a0d855224744f089e513ce1b0c4d685c30d9a184447f8cf5086a15244ee49fd855227a4371873f02b21c0a4fdc16302ce25d24f5c0b703c5271632183f70a350aa615489e68f8b2f5c2dc42a989aa0aa42ff8abb0f8a27e461f89c513d2020c10f8cb50d660c2c2cd8033022d271655d87c513f222ec15485ff13d61c0436f86e10d5e219418e821d13b220ec4ab80c310c2277c17689c685530aa447f4903854a0e2a154c9e7157627e445d87c5120627ac1a08957060a1b0c4308c35043a20ec06480c314a20ce44e3838f06e620fc2d780ab083e0aa42fd8a308f8b2aec19289c5063d0a9615682a501561f124efc3ed070a0dcc62f84288f8b06c43e249c5843a0c2c41d4903920627a44e289fb117618fc31588650dc21c0c26384fb171627ac55d89df10760c2c18e831f053e030c1c583850362078c043882706721adc41f85ae93bf087461a89de93f71b0c4f349c5957627e2481c9e7120618c44f289c5117636ec4fc49c5843e3b0c46e86c5138a27de6be89ac920727844fb89e513ce2aec4fd883b002e087461a831d1d86255c17b88dd0d86170c4f589710da60a14442898918ba0d8435d88431092240c3d988511026058c1a582b70e52193447f8c85000127ee4fb89e513c227ac4b88885017e0c2c5f6831d11ba07ec14f88ff070a174c1af8c5d1092204c4c9857f14b632144d686a512e6059c48149f9985e2a3441d49f789aa279a4f5ca7d117627544efc95713b30d0447f49d586da1d7c1c286ef0f4127460e981e10125010e0218c929393021c22449c589522772360c4a90d811356331809109a9268e19e895689ab24e426a88ba927323fc49d872314ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ae4391886f14e224ec06d881d0d1e07dc2168649177e169c49689db119e180412687f3143a3862347c831115614cc4a288ef10b6250449a884704161aec4a4442d926a216c4a085c7127a14cc4a2872314e224ec1d188ef106222ac02984a110de036c3e883d9085a0bbc34785ff0c6a2ce44a488130d9a2dea06dc4a11022036c59c81fb041617fc0fb82ef12060e1242ec879177520c629989450e4620c242dc53316022512405c11910b51ebe43081f68a671dcc12ac037115614cc49e84ad04aa391c78589290d9a23bc498893b1a62114c6d78a5f0a4a074405a892d023e3184298880b0472217426787af122224ba498c9350a66193c35c89290d9a10d4498886f093613a453d84710c26180c5874533925200dc4558663126a259c29984b312761754005894092cf24a401b88ab126a21a45168941001624ea494c037125222aa239c4730d7e15b41dd80450b72241c2fb89828a672494299428f8ada0a3a495c5ef0b71244e2ed8912924f13a4376442587461b3430684250dda1a8c78d8848924718345c0470985de07da35dce19102e1d0c3008d8d119d14ce392825511561c8c71c42559282095449a86c514fe1c8c4a28725001624ec30686cd12463aca12ac8310e4a24d44a0883114fe1c8c4a2800b1276249c47783eb127a1b3449686bb126a002c49d84350c1a174412a8453092204ac29984d90dda212c42687df101219a45c0870905aa25ec2a3453388a611fc6b68c17073a2a640fb87a107050fae0e885330a620fac262873c83a302140e881bd0479249e493892994fe20c2493c35f125a250449a88310e4a1c8c4a286bb11de24f412ac00b12761834366893110de095442a8a2f0dda136427785e7020e233a12ac4350c1a1744366870d16f2194c29285270a5234c41e089270ce22ee41d084ed0dda21243e9881304a9249e5bc85290a4e1b343868653105620b451787d30dda13b429c819b0e21248e4a289351a4224f441484531b7108463a282110e591b3e2ff873e877313a450d8811145e1a141dc86ce9243193c3358c1f117f0b541af8384908f1b3424d84e904162e7a402c6cd0fda0ddc4288849100a1c34376854b0c9217fc64047cd870e0e2c41381bb0586024a3e2c1df0e3e0e1a355c7250e29164639287c48aeb237400588d88977152446f446791be0ece2548aac83670e340d983b287c724044538daf11fd0b062938d5e857f136c23342bd88a2113c4ba42b9857a0ae2113c6d9069a289c4fd41b59be211220b9c575048a278a03bc2e115d9002600486eb11fe279c6f280b712760d0c55188ba8013002403b8719057e041c56786e10dbe1454383831702e618cc5ed8343114505ce38c82bf01fe044456786df0a2a1b5c3838643044e0fa203bc1b511f5004e71688c68013002403b85150582004c57d8483110612143568453169a291c25d8c4d02e50b06089810706d622aa009c07700262d344a34013801201dc3578a470582251c00985911d85069617d83e304ce1b6c26e834b034a1cba0b9c1070a2a22fc6cd8883169e251a03bc3bf0a2a1c6436b8707159e0afc36f81130c86104477d893c80270464523851517f239b40898a21002601dc62b859302e61f3418488468abb128446343bf8a2a1c745fe8113057d06d656a89f2802714547878bf915f6120c0da801307310b0628a84110832245c24288bf12410afe28a86d70e0e0efc56742278a2a1c6456787070dbe1b84009863308321abc35586d704da089c2ae82bf084207e4160815a8abb0e2c1c28dbf12cd0fe650589f284f3084c2c240098a2a060438f81db04f2157435686df0dc2248c009801107f200242578822924714543838b49122e10642ad80ff16960662490c453097515ce35585730e022b5c321491f8a7619a248ec4ef1679246622b84530275245622984a308fd24462b883130d6d23b649087070d5a1b7c721847c84033a9c10040a58cd6029433442ff85fe39aa3e2c1db07151b5e08c870285e3046417841d38e4e0e1c0e9838488072a0c1c241af835e024a0e9c1d303190ffe20183ff07b10f6e2f287c4814b029417242798e3e2482051c5270dae2f8413c80a3008e1dea0fbc3db122207dc1a088ec922715b42dc89b5140217bc47248cd84722bc45148bc0915306f4298486b958a25f21edc915123a0f6c1f8891287b724a448a891d10d62bdc49383db125622a40fb88cd09de071c48c84a1086a3ba45508d7d1246200440285ff10a21f4c48f85db133223b41ce85d71a6d247e1ed892b10d624a43668af7124e247c7238ddf18c124561ed892b0d9a22a427486f1109a2024489891910d62bdc49383db125622a40fb800b19ae329c491491390d62bdc49388a9006e07da435c8ed163e23b4435892712522c6c53388a907b624ac2748b011232248c48a8911060a0aa46ff891310922dd458d886b124e24a40fb813d14ce23b448a8911060a0c5c23089a9063a2ca643d8ac1930a397248ac34103ed21ae48c88ed12522c7c5948b1b1a8a21a41cf83a5167e175c0fb88a9086a12846788dbb10d605bc65d88cc90d722a41ed892b09d207dc48a886b1002200c40d8a1b173a1a143c884690c0608fc34c8975046b08d45604b3f96522c7c58d80d719e23512594cb1f0bae07dc02988a9086a12841ed892b07b21f4450d8b1b0016) (ReplayFast.packedGroup 6 0x1eac424820516f90af63708d50842b283c303857b0cfe21241bb8215057a280a2bdc9bd141d146628c81f6840b08142bd8a8e8cff36046f74607941e27c43928b26857b2cc44db4215941e08545078dcd09e603c44de872513e212b44928909136e0cf4723849b12c211a42268b36842b37bc33f89c0840b0ddc42487ed040a085401186d305f62a3c51c86070c320af233fc3431211039650782130bfe186c5088def1d4a25f434488e70cfe1eac5be80f101ca233c51688c48d1338fc38086df0dc2323233fca0f0c3628441098909155a12644db867f119e12cc6d3467f90321fdc0788c1485470a8c0fb46598daa32ba2f8cd61016113360dc8a8d1b7613341dd83948b6b02dc49d456995ea07da266c10d16de273c24044098ef6398a1ffc3090cb1079e01081e708122b5a0f3c3ff0b6a13340f3840902810ffe010856909fe10241ff45b5804215a62048702899b0f7c010840915ae1c040f386230bde17c44638aad03461b0c23b8a710bc20c945eb85c116fe1914166838488131c6446343ff918e068e45a83df0d860ffc46280210e021c0c49e88bb03463984313886d0b6a229a0d1c8b507be1b0c1ff8021127a22ec17781a31d3a0a6a0d1c3df115a22bc1b0893d118a363c36185c3155a126401087010bfe24b421a8651127e229c4608eff0746068c3c18e4e87ff00843808703127a2a4c72f867f070a0e2c0d88159075d068e1ef80211aa21c0449e829f03450bbe3818ad70a350a6e54389b11d4a09b410e863f05361a2428d4135886a066c17183ff0ce1008646386df004223142b488bb0812046446082ef03ee184437b88a507be22b437188af06c22f6c1fd8d8f0d96217c45888a70ba6082c4a08585073a1332010c3df02321c7401088bb118e04d445e4021927a1bdc45284eb05de07dc37188af07be22b417e836117b60fec08c88c10d5e217c45888a7041622d424d83a310c234bc23786090fda1fdc3d98b0d044e0134010486181ae03c418f88aa8def0bbc5ed80090ad2231438e8e708ad3046446082ef03ee24f4453840d11690bbe3718bdb0dbe0b2c4628569114d0b2e31f871d05de0b2c5f1456997b618fc36f893d116a15a424d855d1176102459045698232230435788bd0ad207ec107831d115515a62b48aad118d15a608c8bdb0c7e1b8c45783df1b1e15a456388c68ad323042e9893d0cc617842f28b21094a136445d8e7507461f4442a86f687bf24f446388a70e320f7c55689fd127e126446288c1129222d443086af0dc62f6c49888bb097210342b481f70bfe277c17382ed0eb524c638c8ea890c3231c38c83df13fa231455688b5127e25244608499114e38dc2b485879d5222ea2b4c93d086a1c6459a840d102e07dc40489db10c222940e08e2287bf231c2b48aad0d862c042e188c1129222d42b185870dc62f6c45786331c7e22941ef88ab05f624c445d8dc5158524c675488c687bf2f6c3198e3f15b224d423b83de8b0f15a446388b516022524460893d152622f453888bb1262205c3a18da1114a271459888aa8ad3391c4bd88c1118e1b0c08c86c5127a15a436b814115ae1c0425c8e6103ce161c26384c5092e1adc099832f070a27ac1c3497b918e3a1c36149799db60d8a4b3c2df1aa525260fd8ba1186a22aa4a3c611178d1dfe21a835b18161f843bf8d791b5607324a2c4290709250617e880f10321ecc428879f069a069c15b8b0d02ce1c441708294927b231c38b8532926b3abc38149319602230470c88b4925f0bec565492d89b21c0a494c5ff0c2a166c10fc21f03ed244655d81f68e73303c0fb463198ea07da2b4c6d70282102215ac63103ed08de33882b50cd104fe2e6864f086a10ec21985290e7215a4605813f046d00be110859b005e0a82481c4ab03be114c31043ff878a2f143e3805107fe1f0236ec60305b61b72477ca8d1b763a2413883248087250c0218e411015236e539897c919f13544f2487991b62812437cc131425216e36f8cfa8a1713ec2858b2489a71c9c26986930ab614b40c648319812283a3e6ce2f133225e462b47738446336a3afc9e50bae26b210cc21903ed1aee45a85d711891a3e46c85d711cd171e6dd8a8d0f0e154e68883248a3b26b427489ba8a33046454544ed867a036a225c34111690a7646081bf801622d20dbc285157606dc39281bf02d2295c14e821d1d020fa41fa83f3104a147c1f883411b210a7652b8461064a3b0c2e341bf957614745f68c430a3106de0db81bf053a14742a986c4853b2aec0ed8bed03220c9410e8518837f2aec2308a5714e206fc7228ec2837f29c452b8abb1dae295c55d8325043a0fa41f9851f0e2906de682886107161d7c1c38b050f4206fc0db84ed14e20a743478505095e112c05c468f94ae2aec2e38e450649171e08a847715390a76089829c89db0e1c1c587a1036e2aec276851d17da0a74087851987d20fcc28c44ed90c213b42a4856b12b10a76192829d032515ae1a0890089db0e1c1c5875f0ad61474276456b8f422aec5f68c211e0a0a7419244ed8ebe1f3458284ed0a67152445e44ed896a08f20d9c0db128d027e2768ca8803310d43e087e10f8e0f1404f83d7013a006404d8923159206ca216c2fd06c22b9211ac56b0469036e299894513fa1dcc49e8831115614cc4a288ef10b625042b189350b8e)) (q (ReplayFast.packedGroup 6 0x2c4a840078e32085c3918437122206dc0208007053e0b2c1828c35126a087408e882f01862b1444080d0823b127408e860d001623e4366833a823b1f9c6fa89b3018633744354041800e085c00082cb115a22ec38c83f311920c1449a829c800f1c64000829f01f2001c4b28cb91869001e000829f021209f407c8217059624d41778911023a27e2000c2170596001c000897d13522a1c488821d0e461c6421b8041151a27e4417811d8d121f9a020c8bb053a2322000c001000e0a7c10b87230e32244421b8c21008227e4546882f072e0e643fc8ab710861ffc42884ad17620baa020c911042e209445d88c906161b3418e893503f6230468688b480030bf40038327053e085c00b8033043a043c084802b114a22ec42f88b10e3223243698ab7108621243d9885110260fcc3318d8f06c22b9415b834d186e1964453826102c602240008b73055623042ff8c84800f085c08e8041043a2a1c4be800707e71c6417740078c0e0b2c1f9849d053e0474020800701ae1c6437784e90da6183400586bf19ca2e744c0887d0d32113c1d4880310aa0d8466c804718d21c42377c6d50fde2eb235fc6d30c1a0a5a303c327023a01041f98607043a001c14f82cb1bea37b438c8a87140e25f466e89b28c0f087418e829f0066087404482cb093a043c003813d01ae085c35985990b361afc72385ff0c761bbc177847d09d22e7440188df19ae26ba1f9c29f023a010410e8033027a0c9c10b83f313c224d404486b30b321afc72386ef13b90fce10b829f023a010408788dd059615e439188cf1bca020c4fb411d842e276408e830b063a0d04303411d853e03f416583f31bde1b5421a811d10771c6447546d58e3226ea1f9c5790596127414f80fd0616035c10b86eb09d20bbc331860d00162e744c0887d11b2200c42a831d038e33645fb8e6303f614a429386cd11f216a43768b73102a296a177c723086d010609e8327053e085c1658117122230fc1ca8397073212746f08719105e13a43ff80410d7e24ec3ec84250fcd0a7e18f830b064a08744da829f104a09f41a087e4853f26d4192821d19e20c7c18587e707e61abc10b82cb0daa1c64177870103ae0a7c1c546d5907620bc3448de10b3d1a2600587d88c0f087c482456b910615ac2414217842e1c641c78a710c0e13fc2888c948c0f085c38c891114ae29c449687fe842f1a2410e82170b1606dc52b86068d132a540db831d14ae0c9435a81150c0f253c25287fe8b7f0454080898e8b17087410b8a3a8ad726d4191821d14751226306843688fb23245e68bac85971c943628725096a0b2c2a4856b11790b2e39285490d8a12d44ac87250a920b2c56c4411868225621c7c6df10d90d8e4968b210e06045c31f862b1cf90b2e4888725060a1ebc1b186d5189109fe10b89ca84e3104420a847c82b7274c72a414d941e28446f7814d11ce181c0ad81ad118a075c29a838704970e2c41382c305e906b64848a0f029a239c0ad82ca827304e460b848b090e122467c415b97da1a241828ad904fe1b1461a8e771cba07ac0f8842906e60dd419c8ed903b2121c1c586b7015a1bec0ad414d88c2283c484818109d6162c501829b11da25841828c3515b207ec06b814d07ce30e44e280c301921ebc19c8337071e271c16680ab049616fc4db81ad10c1053656c86c5029a09c453780cc91db283c4e083411211162e0c08461141e242447786d70232231417784c7158e162c165c34112c107de16581f6805f00bc0fb41b7836e07da142c28511d928861428efe8ae70a142b94009850a0022150c2a103ed1a4634881f693b7276c0fb426984d207da4fcc9f903ed0b2616481f694133a840fb49d593aa07da046c08d03ed0a9615281f688430a1421049eb94fa07da4efcc2f03ed023e04781f6938b0a144e2478b850a1e2a0a4c28502910566142815890db21b40fb4003800607da3fdc7fb03ed191e142864693a70a145124315862a07da2bbc57703ed26d655e81f684eb09d40fb463d8c7a07da4d8ce9103ed26a674c81f685d30ba40fb4983952607da141c28303ed25ee5a181f6908321040fb427384e607da0bcc28502f125266cf81f6913f227c0fb49419a0a07da49dca7503ed24d665a81f69263290c0fb492d93a607da3d0c7a103ed24765f181f6915f2f7c0fb45ab8b5607da455cba503ed07560ea81f680db01b40fb4299853207da173c2e703ed01e61428078853f0a7c0fb462b8c5607da314c62903ed190e142864280e701cc0fb4229850a08a2112c28504490bd614282f485030a141404861946207da155c2ab03ed0a9e15381f680eb01d40fb407180e207da31fc63f03ed0ab615681f68c6b18d40fb463b8c7607da10bc21703ed087610e81f6844308840fb42ed85da07da21bc9e5121228442bd88ab086e25844778341118910de455886112fa2b644f889b7093613a43ab884906ee210c3d986cd01ae16745d583a50d4e22ba091c053123a2afc21b8122915f0c1465a81f7133a226461a8dbb1d1239dc5db88e706be2a7c21448ab8f06280a430c36d158a2a1c5398e5d01863a5a3c1c9b70d9a24244ce889908c51dc65018909108e26da2bdc57b141d1bde1b681c308062b1236ac24713a119fe1b68a088aef15dc3b84607857a300c344457b8e4a15244f842058da613cc23787f706ee) (ReplayFast.packedGroup 6 0x23aa14dc0070a8109f658087230d8a001c25489ec800f001c5808905000e09f414d8b010cc6233c01c88c10cc61c8c14f88e30682257409cc13904650a7e15e8c010e0238fc76e429d80720d04460429b800e2c04503427d8e4629c44fa80070cc61c8c13e87071822300213ec0070cc6144427f8c011602387436f87230e0108ce1a180da807f1c8c5f98904800f001c01f8723042f13540dbca71120100fe003890d0cc6001c01f81b701b627bc23085790e4600e460382171ac61f8c47c421780021abc36f86e10df60c7c18e88a313a600c471f8116836f1c8c0db82c913060e3c37081f7114506de07589ef0ac61c8c1098ab30b8623e41d18e19125e205c1b3874304661804465403f800e00e445340078e4600e400388c9004236844f78983114a082c45a85871c32205c3a181e71662036a003c723007e06dc53889bb042e0d0c39188d913de00e406d8341141a30d456c887b1582001a10bc579007206041a180db0002271405541b7807e26ba09cc181000200e457f89c5179900fe2508343007e04e44fa81b7077e237a0dbc723007212e4362413981b6000410589fd00a61c8c53889390682386450688190e8e04e20bdcb29186904e64fe8723007221ec0e089850796100c528403f868627f406d8723030200fc53886c312721f8c64f403f868627f406d80010af21c8c4fa87e309aa3b4c35786df0dc20c7c18e86c5022a11dc737822880732c04391803f027200e4084897d04fa03e4331821701b605ec384838b03ae06da10bc001164e085c533427d964e27b210bc6630c36024464d89ae836f02443ca884906ee0cf447c8b31119505ee10986630da6024419e84e911f2126c5cf41098212270c17981508073349c59389ed164e04e401f80391966036a01ccb271202198c46789ef164e372435e8039135e00041058b2713de386440b874302f61abc788831f11be035c597417b8416386440b874310321e7c40787b3131a1c0c3808ad709b217fc3118b871656325435380d71aa229cc46f897d01de05ec1b08c05132104e625a81df0d9204e41c541ad964e25620d1c085037608f209cc1df031a1a1c0e880b8823b25744a8884712c904261c38b11138500fe39186c5095a0f744ac4039807e00e401e885d10f903e659389f481bf0f7c456408d858e20fc153404188a2037c234402b98de1fb46504001853e0004488802b021203e42cf402b823a0a7c48880411842085c00080b701ae0b2c452802b104a0c2c18e81fb116a2cbc3f98a1d1c3227f40d188c500162322015c29f12220104610811d042e000405b82cb043a00ac543808d118a068c0df88c8823b01044888217000202dc14f82cb023a1acc35786b506160c1c18286c50d8625f424c81b70346230409c8825035a2324580886900661b4c46288b5097224a421a8add146d06de000811d053e0c2c48881090b3d04760208911053e0c7449a821d118203e43f3404f9b9e189440782d510a231dc1c240418002013c02087af0239010610b829f1222013c003813d00820f9c08ec951068223e2020c29f009e0c2c06188f9008202144e380ab86822542020c0410af2047400086c3036e178414f80c90596085c488804f000e0a6c09e8363071e1b1425c87a103c60e1404380ab104e218459d86fb0b5e107a0dbc2cb009e04744db887d1302000436185c30082085c05b849d027a244414f80d708fa1474366860d052e2e746728cd10d32113c401882b10aa0ea44a8804719b216a42c688bf0cb1047602782cb027a085c00086c509721b0c05b8911053e035c4fe870912820e140e0835f130a305c0db847d0a3a04720dbc38f141224744c181f703221b8428d411d8d721274366880514f23334292844d146d013e00086c3008204f44888217016e0a7c06b82cb009e0c7435781ad165604743f989fd0e12250450e8b39070a17fc15241ad89b213a4381847c823b013c18e86af00021b0c02082cb042e02dc24e813d12220a7c06b811d035a1c043818c6b0fde014c5c4411d88fa109421b404f8082085c00080b707461b0c2e1813d12220a7c06b82cb03f6087408e81b7165623f43f9880310aa28742c085850ac21a5c1c98565009e122423e404f893a26ac0d6897d18d636c4634860f0072013c60541b7859604f410b80010d8a12e43618911016e0a7c26c84e908fa09b41b1870301a2276c5f681cf057a1ab460b83970a62125a08ec041042e000405b83a30d860b2c24e813d12220a7c06b89fd1c32205c3a18b2b0b3a136439c847c8083085c000813d036e04744fe8709128224141c28985008104760db800104fa25f44ea811c84fb085c00080b7036e26cc165829f122237d4275849d01ae280c0e38aa11006286c237839f101a1d1c40088510302265409e86c509721b0c64785e111ee014c4eb8341028e0f041e2895d023e1f1c18283e7066e1f0470d835f0c9a25fa0dbc2cb027a085c00086c509721b0c05b8911053e087c58089350a3226a44348c350d6a0c2c23e843712fa04e43698a370a4a353c630411d920a01061a0895c800f2fb467340018082085c00082cb0e461c6421b800712ae37946898305186a237449a81fb11fe071c27789e1111e202455089ac800f1c6410b8723086e010400082cb062e001c4b28a0d023a2a1c4be8cdd12a10476165821f12ba))) (q (q (ReplayFast.packedGroup 6 0x75c0ae875709b23afc0ea805884ef34844d74049924a173432786b911122634366827700921bb4421884b10361f7c09f8668809313bc1df853b0a7200e41ce8adf020e075c4d7882d02ba1f4c02442779112263430a86130c0619ec13b8d810072041c43b81d70eae13640cb819d15220c543d242778b9a193c35c88431096206c3ef813f0cdd00f632786b90d9a18342b185c5007a15f4407881310a22124416870b123e1bb201ec3c70b8a158c306864f0d721b341ce838d077e1bb456688431096213413b803d103621443ef8809008e16943858c1f058219a432583c30a7e1f2439943c78ac618343668d21105620445178f0d0dda0e741dfc4d909de12141ccc10700710d8e08c863086a7142401c4345884e156a065c93101950cee16f861514ed0cc621a8370865f13cc07880c4850f0b7c103828683b7076c01c427d941209f2175c6151af90b2e4c58a8108420e0a164c7250a9100e601c88e8858f128c73d41518e4e05440e942bd861230a2155c2b512bd0aa606b8465064a07ec4c9429d8ada046461a8ad9083e03244e7429b8f5e0f1c1b982e7070900e6003829b053a1b0c2f0803911d60a6c36286c3000e239c15488cb11be12b4452834111a228fc01b42a98072119c475429d853621a4471829d11ba00e447588d91196001c47382a901b60004206846685530a6c46583430f9d0a7614d88cb053a28b42f480da853b0a6c51688a500020c5c434803911d6232c1a089c514190a6e41d80398536238c14e8925054e001c473803901b6000430a88cb05be1b3414788dd124e212c3ef88d90d1e2e02147c869124a176c0038447051e244a153c007095e199434d429d853a12ec392829d800e239c01c80db0002185446582df0d9a135c29288df11b2391c2388d3111b90a6e00388e70072036c00088cb1ad600e406d829d114a236414d800711ce1c94005816911b90a7646c813d0536232c00388e70af200e406d800111aa218c1a08a0d0e4a0c14005878515320c7418f88dd09b20e744e980311df616cc3fc429b919600e406d8001000e239c46a886311b20a6c4528341141a1bdc261836685371b1400388e7134e002c58a4039800e239c14e88e3119621fc366829b0072237468688d8853b232c14e829b11be12b45938e470e4a0a9419e812d11a10a96249849508b20744298429f896a2a120f9c60303e50a762ed80070fd20a6a147c473051d0a6e4528343119509562b6892510d2011449588e482f33a940bc86a083bb18343b588150ecd04a62e888f8803f183436286c70e4a170c56c82550252213c42487ab102615fc00f86a5107a381c4be81a18b560c342f941298d8a1c9450a897d061a070c5628893048a04a409281dd02ba16ac02a81a11e121fe200fc6c70b8618342bf85610d3a007c0eb815702ba0aec092812d17ae068419783310b82192468b82d507dd06860eb8893016602a43a5898a803f1b1c2e1860d0afe159c4c9801f0af2160c19386c50e4a2b6412a813d0342219c46580dd0e5a1ec41a241a18d8e170c306857f0ace1a5c2b08993003e0e742bc858314b61b1439286eb16060a6c421884b109a13bc06e80f110a21f7c404829d086a248c1d08669046e0b8c324829f110a1cc44b9867b0df239640d08546853f1b1439289cd090a12045eb86b508aa115c2e088930a3e09140ee8dbd07d10a761ce887d135a1cac25983fb0902121422a851e853715d401cc20f08c20cf44748b1511a200e451688e70e4a1c64475860d0536035c08580fb107a2a74469836d06a635ac3fd429b91d228b438c88eb0072239c2308b15053613642f388de85371b34724839d0902114c46f427d8c6a1c0436f800703ee1efa129c9c90d19085e105861b162505ee10c856882030c2c080897a82d71104317413982d61dbc3a2403f86c225f2003c7230272152401f80390cc604e458088c10e4629c446788b110be001c366827d08c6229a09cc039117a00fe391817b09aa29c401f8ed501b500fe0bd84d5007e13645918007027200fc277872302f6135453888de807f001c01f80010c3627f436686ed1092204c6198723042e05ee4fe8007007e04e4366827d09d205ec06d80010c3618da0bdc4e901d62cac1bb8e68807f27f413e8139000e198c39180390d72094c1938b01007e27b453888cf0686036c154829b12fa14a40918ad902f637d2091c4e909421e5442483770d0a2134404884310a21ecc36680e71bee048c35382b6853704e400386630e46094c58089ed14e2233c274827d09421b3453181c110f5094e01f8b01053a2572116ca490b3104e609c84d50e461c52102c33d12b104e657f87230bbe04e42a489ec827317742e1827d093e001c1d1822d068603ac47a886704a61c2409c8691119608144be425381d6158c1d182130c362aa43538252845b09f42e180070d9a1c8c06d80010a9208b44808341141a163c46f415182a207843ae427d84fa2c044d9427d84fa00e471888b484fb001c00089fd157221244098c3311f104e63848590800f1c8c36280070952240414d8663000e12bc467827d00720a7c09c83df119104e62bc8138853f001c2548039053e104449e429f800e2f3a14dc00709520a6c4fa800704fa0a7c01c893d06860d04506429f8af21c8c01c829f127a0d0c06d80010b1e271214fc7230b1e) (ReplayFast.packedGroup 6 0x13640d5890d00120eba0d5cb13110d066e003800102f605244828a5712120b8416c8169114e1c64392890d18ba213c3bc811b064a0c7c35a83091396120425289008237219c47a80d70226045401c87e5038e13bc0f2811a82f7000409a8007121204fc48681b70e4a05244828c5d10961f7c69988f88293295c6dd8d3914a61f9209fc719036d04d600389090bfe1854308890d120a04642d6411d8032229a083c125016103e6164890081cb035c0828b2f0071021613e814910f500f61d1831915521ea435187430395007e5078019803e006401e80e51916001c04287831421039659380f8814b001c10a8039010a284405286c90b86075c2bc82ed016602ec072877102ba157c06b84d9018903e601e8082814b12b40414085800e1c644de403d807a1c6400f8019007a021405280db00022c9c4d7840d1201029659389af003e006401e87d5010a103414d8b27040902861f28796810b1c5c4d3403d853e0064042801f001626bc14f8019010a007c01e80db166612b4306800b09d2170c47c820f065e00e40eb80c5020e035c5c94085921a007c00c803d01b6372c14f801f003200f406d88a1134a24344dd88e10fa2174c1d1849b086a0f441e089f5095a04b4152403d853e0004308803d0d9a249c42587df1092204c4218851001628cc2bc898110fa26bc36385c311f20f4c16f8379035232144b38721098610ec219865312fa302c6c9853516f2047401c8369129a254c396816518e500f600089bb081a243200cc019095a27b400c803d151a12b46dd8e570ffd00f600c84ad000e27c401e80db003212b423a808513da1c6425a801f095a118400385d50232146432785cd05be081c519898d11123554414883510661ecc40d88510f5608d4160833d12b2028433f897c814310d417d81a718d20c6407980f101c21cdc39881a512da1d4c37c839f0c2e018c3aa4085807a007c00c84ad096a118400380850baa27d4274864f09321d5c425884d1466263444487df101234846aa81f31b61021652a8018807b2c6400cca85003e00f4274800708c204f404285d5140626cc44889951a3a241424d80a10ca6193405286150002036c011875710961f7c30986cd1086212442688510fa6202402385f90031029624d843509d21b343768d891092212c29485270fa61f7c5dc81351b15028621a84e90d9a028468486ec8143126c21a84e90d9a18543098603000206cc0118a7b0a52149c33d87c10cde1f1c3be882b105a20cc1e28a2f0fa620240cd8d81039a2b22042c01f007a13a435c8e47010a1b1c2e180a10c9e02944c0887d11f20a94096895104721d5c421884b1036214465187df058214a409f86691932184c36e40a58c9e3c2c35c84e90d9a126c23884350bfe18543098a7b0002149429380db091e38cc5d486b1089a1ab422c80a51122257417c86b90d9a330c5d58837074a038411f40a589d2330c1ce859b02f608843fe40a19c8e007c01e8085000e1bac2308909086e0a9406d812d067a2582042c00713e226bc2308dc90d7213a4366864f08e210d42e586150c26180c53d898d111214a47108ac90eae210c42588510fbe307c33782b30cf60284172403d955a00f2041c00713e100f6503803d0e4a03e201ec0071422007c23085d51c8e26ec09e89f51e160a94486811f1d06259427682390c9e172c00082df1aaa20a43d68ca30f1214944be848f139e2a1a00fc085003e05a406d401f803e06ac04284b3010600f4052857907d604f44fa845309223a0c6e541ab955e0212052c085155e02142598083003e281c4928e4713ea114c59b8dca8123265c1ae83550376348a042c01f0109020e00f8083010b37945514083955e243400fcae7003d02060d580a4803f007c392803d154501262af8b09017100f63928a2c803f007c5168aa3003f00f45ab801f12fa020402488ff010226244428007124a27840418c5d135a10d42e9820f0046210c424884b109a214440987df1012296c6d2892307420b5433d8b7906be0e0c0e081d703aa151a040c0db0002133429a89e1007213bc75688ff10960b7c2e987df124626b200fc03d16ae2624442801f01b6000447f84c30372278200fc03d11fe007c4f08925009300f447f8e4713ba0a9409689a2803f00f45ab88850c1a174c107836f067a10ac5be895701ae007a01ec007027a09bc0248277027a183401e8a650b8605a406d8081139a2f5c1f1820f0122007a040c16901b629942e1860d0d9a09dc376884910263a6c426880910961f7c04281c1020e10d44918d0b0a8e152c294852703a2020448040858af205a406d8a650b861b3413b860d0dda2134404884b0fbe212440987d307d6210c011860d1d3621443668107086a248c685823705aa0e0c1af8b791cb214a40e8886712020214698808105ca0f0444a83d683a30cf46d282e310e60e845f541079c1623e2048c0d70189021630686cd086a342c326890110ce3a6c13c82e101020e846058db0809301240488007148a02142f089cd02d23892042c6cd124a391c698852503a231842988855171e28bc0428d81007102160838085090909de26c83bf010a07562778038810b041c0eb887702ba11fc548802900b2021405980a9123206543a587a480931b3446b890113da24940248c6110aa216451787df04ee18546c08039020e)) (q (ReplayFast.packedGroup 6 0x2662061c6cd12c630d46dd8ad9015e344406b8bf10f0e030c24d84eb118e2b146fb8a69157e25f434c8803033e048a093c0430b860c9c67483410366231c5468d110315044e7478a86815f1c9c43d878103a501fe1f880388087078c02181b5051e20c203ec62904d1010e0f185c3000e35ec2b68043143e26641dd812700fe195c62b80af120e044c10c839500fa27ca089c00703661e2c11289bf03d62f5c58588fa815f001c0938d4c80ff04bc4cc83b50776287c2b685b90b762f5c0f58113072a0894483870914161a3422480af00fa315c2fd884080fb04c4229807d00fe035423c8e7a825f26641dd8a1f0ada1c9c097868b0e1208940f585ba825f1c9c4cc83bb143e15b432d865713a2315c22a84f909a61114049852d0ab2128c23c8bd71402241c4df812f00fa0352093c1e30b86001c6bd8043143e15b410d8d111da2049c0e084f9122a134c5eb84450b72196c0498177083604bc50041c18e4e266450f856d000e315c3e686570d1616e40c6864517ae14bc163412783c6001c6bd85c30086287c10d8ed113320eec51d8cdb1a2215b409381ab0d6e01f450084c908362f5c245847e83573b4456c4127800e287c10d8ed113320ed462b87cd0cae2b64089c64504a62dfa021c1e3000e35ec2b680430b8617fc15a8e2f024e1c9c33981ef0b3207d40e0822d035611544dc8a0b00fe132444b88c70aba014c08941c188aa15b400381b3040e0cf44b181c10b721adc4be8bd7099207c20f7c56d0b2607bc0d9833d12c6230c2dc820517ad07be22a856d0446086c66d8ed10906132435b41ed83c22ac2093c1e3000e38bc22a82b50bfe35ec2b689b90086170c0f68bd703de1adc03f86e7099225f40938237112e231c029823f0aba08b4089c47f0922035c089811f007213bc0e387690de908fe51184a30cea253c2ac85bb0486274211bc2b50bfe06cc10381f1800e20f406b85e711f5049e4be85ff0dd607ec2c9848301ae049c0f841ef83c635ec2b685c30d5e07d42cc81ef040a332c688420588aa06cc11280310902129c47d41f583c60eec4838cdb1a9907ce14a828d00ce150a0f6c0071c5e11542ff856d0b7216f433b81ed03f6164c50081eb038225f40f9832d070907ce22a80070d6e132424180d71da207c641e81b283db15b42dc865b0b7a001c71784550dd616641dd81ed120e07042db807f131e386c4f941ed800e09240fa896319d20d040d986e9118d078e5b9800710f106d62e78ec7136d010e02185c3036a175c4dc86d50d8506d65078def0d85010e2e180071af6284c38e8179128618b402183b50cae06d420e412784360c6c2df40b1824e02c2092c45d00fa035409284c083ab1664190839d01ae16720e8c5030071071613f858b090107061868eca8373140401c410b821636f40ae889300522db20dbc52f0125059e2828afc81430d2c1a6826b02ce02820bcc71b02f21b8427d8702835f12ac0d5c00713e5066e132826712e905ee19a8337048e06ba025c3a30db20a2430e8227023603bc025873a82f31c6c42d80071b820f5459241698366052600388fa826b1594304857e82370d2c1a68263069d026e04d877a81f31acc0138b9480d3242c027c0071211005e08980388017242c004c00911fe001c484800b12fa1b6400b83091b760c7448281fb009e0524486404f8e32002447f80171b762414184831f01ae0c740f581f103f6002c4be86d9000204d4003890910ce23d40278aad158e12642e188f917de0e8c40788171026240442887d70e8620b41648e6508d61e4419484350d32194c3268875091a0b843f0401780d2243438c801701f2046c36140f9800e242400c88a700d2243400b80f903f61c64005800911fe000448289d3045200c4016831f0d5e23e438187ef17de136401c8817059620240e08aa0823704646b2401780d2243438c831d186a0c9417b86af061623c406b8aad158e1c0c3f2849909b2005c0878039001625f400085c306c21c6436c8019114e002447f8135000e242443388f5023601ec3db87b90f6a0ddc3ef885508de248447c83a311ed046e2e18007121200040e2806105c206244b5877511f223dc1d18cce80d3002c4be8019114e002447f80071212000443388f50792210c42787b30ef2046c18e8c35064a0bdc18588f101ae1f941b08017021e289c01c84f313222c34034411b800e2424005897d0db2002447f81fb0236088c48281499a1a23e208dc00911fe0004005897d000e24241e4884d1012006445387e517da00e408d890080170064453800911fe000409a8007121229cc543803100161f941148bed02f200e448684f30dea2134480880902370b2466b88f880172a1c53983070032002447f8c391b7607b4482811b0016243477e86e318f5002e00488ff1b762414003890911f2002c07c411b800e242438c8725121a002c47c4009800204d4003890908c205a44538009068e23cc0db87190e4a24346be88f8801305a44538007121200044be817b05aa0b641708a570292066c1c2838b0012044c08a80390fca0c2418e81eb0356243438a8f090eee046a0d5c1b1000e06ac0f184af0a0e0a120d5ca711892209a004c007000225f40bd82d503360e2c0e08385036205244828a5702d2229c230813512120c9418f8ad903f61ad418487150d86272c2e1848311f2) (ReplayFast.packedGroup 6 0xb9c4e84093851e241404980010322034452b8017063e0c9418489cb110613640f440d193c2024c5038905000e00045c28a030d9a034449341918126281c0038a030002241478480d190961f7c19d89b2812707bc049828f0e320004003819114420b3408b86af01a10b3638c8a7113d9064638c80010e021c1c357831f022e11dc55640d18e062b5c0c040938e32024c182830b061225746fa87e7064a009c01689050682230459381d702aa265c01c40938e32001c5018001063e0c740828df503d6241416f809303a20a8c0c781911c3a0e1c1c586df04f61084161870112ee17fc6ae835f0db20dec4b586c518920ce42438af881270c7c4828719002e041446086eb1dfa03440e781d901260d044ae837304590a3e16489ec84e30c1408b423b820a0c920e9ca0f140a17444dc417d8032284a092c073020604ba06ac12502fa03520d7c1af047506f62518270835f366c09741a388f6382208dc361160e0eac08d415b800e198c32e8242827715b420f40b9800e242c3938179062610540ef831b064e0cf40d9825d023e02e4262854d04d2148444d815b037a240c09d411f83be074c1c5828f031902e619381df0e4e10540bc811f04d21484258810d0172226c0ae86831b320e240d18918823f05e40038a130e4e04244be86d304ba077c48585ff09b2191c37988430f5a06bc05c867d0cea1a0c2228389047a068c08f8093059a1e2411c88b68637001c4b183158e4e0f72189c007118e0b76003890b000e0d040578962851f041441c8324822f0c7418f89d30062045a053c05105ba029a042c277010907de4b1890b0686231c0e4c0d7035311844f987bd094e04b42f884808307084c0c14085810a0396003890a810b0c4c07286e10e3a202c0bc86eb000e078c0d485b5093607dc0e480ef01ce06cc4d0889d140a0214463827d0746258c08482050416333c4be87b70f360d846028b0683ef1c7437581d1051d07260bc871d0b6a13ac0bc871d000e281413e820b040a34ba0d4c71d000e06a2072c71d10b603920d4c343118e0cf41ee896281cb001c0fb8b250e3a02dc18b800710161bac33183fb0c662b5c180830f0e7e1abc365831312fa0214485896301ca06261a0824281cb001c5028179063e03943f687f70fe61ecc3bc8a1d01ae1c7413e8007140a22744d0817907ba1e1c485896303ca078c0d482fd06c206240e4811a8627198c12841f78cc609440d9800713ce001c38e880b140a001c592871d000e0c4c0fb89eb11f50c4e0bc871d0c660c3c59887f70f5603c41098b7d0e3a25f40848148861f0a8c383430189b21c1a17bc3990bcd0b962ed892b121d08ee1cc83530909020632788431096206c42887df047631840408c1e85c70f24784801711b50b862fb865e84e3114c138873c85b322a4249427582e209d2167c6b718820d62165cad9186a0c144bc41938ada176c00385bd0b72246c167865f0bde2b6a0c0c1810a35045e0c0811680f3060403c417d830205f201cc193007106660cc8038832b065401c4197832e00e2163c50f00710afe2868038856713f401c41cf839e00e2036c06d007101ce0398038831f063c01c4103820600e2088c1110071043e08780388323064401c41d983b200e20ebc1d700710ab628a803881ef03dc01c40ff81fe00e207ec0fd00710416082803880eb01d401c42a58a2600e2151c517007105d60ba803882e305c401c41a587c2069214fc30f154d02160038084824b0c4409240fb800a03ea14ac727144500be31d802e83e3126c73a41b189d607c2093c007024d030e36d80c2834706c40d142558bb60952147c00710dd0a262e98946846b1ae411a4285889e0afa141c6bd148105be24e816e84ff001c60941f787da07da047c313011d09de003842281d3127c074426f8002356a083c6df020d01f62b7807c845713ec1154269800e38ba133c001136109960038dc084bb00040bb42598ada278a083c6270bf903ee07d810684a719bc33584350c2a26ea128c9b9000e26da124c89d000e2262099c1330a5e1242121c8c7000e231211bc9a1000e26720c4c187046e062211fc00718c908de03289fa845b0c146958403066d08ae38f8c10840b17fc30d8701142507d6275849b068603c416f820700460bec5be87a30f521e9c3d98851191e20243ce87df15c60adc4a985a3050e18143bf41f181ce071c0c4409d813a38520f7c019140907a65038a05000e280c5b98331136504e615b81390699070611582a31a3e0ab20dac20b0ace09941808c8503d20944146419f8df21f8439882670606316a0cecd69007105de488878713be2932097c19d007102ae6dd8e8c8087010c0f140858366284c055871d0109049e27584e9007202ae0558a128187182470f40ab8e3a216c38e8d2d1825010e02185c30186001c00c81b50ebe1a6c5eb812f0d7612741a180db00022b1c36186c7086e049c24585d70c2a0b7c36684e910fa2604493884f10921e7c1bb8685015625f41a0825912a20a54146826704ca2b6406b8ce50cc2101400e897481572b14055412f8e4a1b02093c6d50bae37ba061c5c31062049c0218d7b04b20974061412381520552061ca891426258c2b689e71372030c0d988fb07ba1c9c24d84e9155627cc06b80f1025a00e40a580cd02aa048c5ca8ae88247009c11282b50506)))) (q (q (q (ReplayFast.packedGroup 6 0x27cc6c9897c815b024c4dc8015081a077c38f833d12c6050c1c3838b085202ec05681988187205c40986530c9a1f5c3a18809105a0f441428077078a2f143e3852909ee1f0202cca13012626e44f383a3002a198c0e989a10c22193c2b18b39101e205c409881b0e8620b442b8bc11a4208bc4f9890b05be28ac336896308620f340e1897d0186016456c830501ae2c2c0e5846f022e113c27140599372024c4f380150c222ce4407881b102620b43278a2b12c627cc5e0822f1a4206cc02c88fb03b612ac3f840d99bca02da060c0150cc60cb416886df0cbd029638f81df04961f1202cc01505be024c10586110366279c07880490f360a34130889d13423534077897d0dc60d5a024ca171e01009e01b8014803f10640cc4015802a007c2bd4015803e0b7400f8727000e005446381df014a279c258810d1136057448186210d6a0c840e78027143201640dd8048814b007c00a8727023e001c052800b0086024c105861b09e62ddc42488131c9a1612052c01f042a05e42bd406785fa0d8421681730e51012e08280171175007e00a8093046e092400f8243009624241058067038e029430d84ef01b236044be884f10922134539877910262024128812901ae014c2508135190a16140c38abf09be03044b940a5809600545078317029a37bc45985b480cf00540258909003e090c03386eb014a10da033ca0f062e08540a68def0b6a027400b86af063d012e00f8243049208dc00a8093000e012c366806709de039420580ff13ce042419780d912fa038e0e18a73048a3b4206cc0931572213c3cf861b0416301442488130ef2210c42887b309de071c0da8ae301b2266c071872d05ae1d12084c01f04860d0407240ff89de024c55c884910260ddc003861b02b5019e003801f04860054034806713ce029600b8ad906820cba033c06900ce012e00f8243002a085413b871d009601a41a08271065d012e13f8007030a1b7c715401f803e0054003804b042a0294485832f01fe279c08681a8814b07640258215012613bc36686f11092204c427879f10861ecc30d8007002a092411b80690416010c602858516d604d403389e7021a236c08d809280cf024c00380a4809707640038249046e0054049890b0e3a02141a7820b02120f742b186b90b92049c4be832f05fa0d840f1849b1c3207c44078817103a1f443d9828300ce10b458686550095078e09e890b04720d8417e86d90d72024c2b181e3101e1eb43d9881b05fe0cac1a68c1b02c20f0c3e5812083c71b64049890b0b921ae42b1820b1896352409a861d040a089c35787b7063e207c354878703ca0e420ecc265002905ce2f5822682230e141c581d9085102fe38e83dc802b06cc08881b311f6283c0d98015017e242c0b9831503930cf419741738126186c10984ef02e6078c5b541738126360442787ab067a0cbc0b989e70686231c0e48e0682e713bc049861b042603c469789b8817f06cc05f8111868e013a05fc0bf042a06cc50789e7010a242c11f833d065e03d67238eba81df024c1098c5501de376440c40ef81ba03b417d86d90126084c62a880f10321ecc0fe879f05261cc4602826300f60d9437c40bf842a00540d98461017e001c1018dcc817f024c50781790366005404280ef137100560d98069068e04440d9801500d223ec0498ab9109e1eac19e832f1092204c619884310a2279c50786cd0c36008c1248237027a075c1cc825103c63bdc6d283dd190a1a941d38e0701ea02fc389810b02ae208c096829f0cf205ca088c1b300d204441a3c3430032090a088c1b3002a01a4507833d065e03fc0ed872710f503fe04980a5908e26e200ac215068e0cbc052834f000e37bc4678a2d013a1b0c53882ad0d5a1b7c38386430bc2245c2d9811101fe00521a7ca0f04ee279a052c34f068e0cbc04981b30426001c6f78dcd0126075c1c3838b014a10a21a7c347065e08540d98a0f0e3a0f7447d434780d20cd619e81b28167233c4f34091964e024405942a5802e0a941db856a86130c9452b826685230744432426583ae041418f8a73064a0c241148027005a0554097803909961e9210aca13000e2842101c007042a233a0cfc0fd021e0fd20c2c70104fe074413240ef842613ac0c186a706690276156870280cf0e8c27585631672352c4078819102e204c34f844f08a21ecc3cf8743165e03bc033819b06a20d2c149818502c20ae41018291013a067a033c067085e101a149c293030a0d421a2c1031c250b3631f82cc866f1c045c48702866b126c5c3432f92c6001c4b04199858e04bc1a28198865b1c0456b85ef0c850c7639f8ad70c850126222804882b726e40ad8cfc86370c4c10a82428627083c2e9860d065d0bd60c888ac85cf000412e88c6859b18ac45142c38126078c12883a31d461602147c93d119108064088a1b0d4611446a482008253024c0f181291211024e04982c3051e2812161ca05000e00645018037118106be1a984b1073206ba13dc35f085202542048710831f1f7c69040b3800e075c4e1838705860bd40598155020603dc0c7827b07e907be163870682b31b8c77e81590e7d03463d7878101a107a652b8229139600c4441831e8153077c214836d015200e409782b30aa22e9a0e7c0b30fb9024e0498a0483231ebc0e781d90f422512068c385070e) (ReplayFast.packedGroup 6 0xacc592827504ce0c9203ac49f0746174c0844073825e065c03a807302e205d4592808f1045042650d8811040213c2077c36d061a13cc00a809313aa03940e1822f13e62b3403b40ed8e4a0342071c1b30002284c38f838f0a1622ba06ec21d021e0c8a056c0931782093c32040a181ba0054176838306be19645bc809518d21b3404980ad014214ac181821116d5037627a84e5015b31a400a809505da0e0c1af86590e221d4c0b0879904d60d2203bc93103c205ea024c0e303be06bc071801903be12c403b8015015a0124507831500ee00540718019015a12c407781b303be0724024c6cd002a03bc0d98023003222744d08ae1012637cc3068c5d03ba210c42486a50ace33a43d98851009216ac08580ed01ba25f4525873118d2069c04a86f881df043454681c50649038e00a80e30366000407f80ef12c503fe0008ad912223b42077c01505ce0d0403b40e58e4a29b2071c6ab11f5023e372808e815b284c38f87150a0e22ba052c001121501de355890a80cf34ec52c8d6c80b32e3c01ec2d9091d007e00f806900163802018c01f002a024c034890b121a23fc45387191cf20e3c19b86e1059a0c3c451402785460a4200fc0191215006e4dc8dc9164e1b544dc40158126005402c80270416007c36680310e4a006c0d98715016e343402c80310079006e02c80310e4a009c00a8093003e1b342e982df04161844766833d0d4a0e4c2b38aeb19e633dc778836f0e2a0c64424884b080202643c6801b102609e4033888d079e22144ab825f098608bc4aa406790fa0b1421e80e118a100c600a801f0d9a024c01385d31e0601dc0338027002a024c00f8d6b10fa26044a884c312fa2a1c0e18a73006209141144077802a007c3668093004e174c02c803719ee10d400c88b480cf005400f802700b20cf40d9806700320b8c42587df0676112a033c093004e00542e9801f0d9a3c0c0498027002a174c00f833d03661b3437582df0416184443e8981135a14742618927111e085c4be884310921d0c415885514e6204c03b825301ae340c1e98c850ca61a8c4ad8ccd0fb61cb445a8c7302ca099200fc0150126009c2e982df041601640568725014a019c0d982c900321b1414784af01b2038c029841710321e4c12f822f003e25941828c4914d6274c671401f80b2019c0d980ad0e4a1b1425780190592029400f8117060a2562071c059015a1c9403381b30d8a12bc00c80a513762544138801e81bf0d0c1ef40c186820a3a033c067015b005404980270ba60b7c10580590c22029405680df0032038c21a8289105220d4415882d10a21e4c40887d30e420304464896500a62f5412f822f1a56070c1af842912fa0254328848d18d22f12060c093004e005421a8289106a1e4c02c80190ba60b7c10586630e3229c45eb80e50ae6079c029825f045e1704060822d12b10396165895881c7016406f8019015a029400a802705be024c10586110daa254431286c514e230d456c85b308ee07a206fc059015a029400a802705be024c10586110cc60364312840d13761b544a88aad186a2b642b9822d006203041148245019a17042458bd6815b029400a8059003202b4061c037119102b600a803701bd02960138059014a06cc00c834103ce2322052c33d004f002c013403d859226ba013c059012600540d9803d0d9a009c392871511f2029447f403d921a016409f803c812300dc45a402780b2006401388a6807b06cc01e8067818601641d980191daa24f201ec1b3007a02b44dd403d83660054049803d11f223fc4468aa5166100f602c8719002a00f40d980670126184447c843511fe23c44468813105a19c416a8110807b06cc01e80908187016439286670d89024602c833f00320a3a00fc0590e4a005433181db058e07bc13687030dbe007c321403d83660be4049803d11f2060c47f403d836623e4056809110ce00f2056c093002a10d460c8067042618444d289e907462234194849b0185024602c8327002a198c38c86e31d4a09b418e85f50122380201ec8f5036623e44be83610db2005417c80670126084c0118027015a27a4446849b101e00f43d9885101c203cc0d38a27069a396439740ad80b22ab458c88a680cf198c0944059802a024c4d0889d00b2019c4858d6b098625f405681b301ca038c4b140e5802a024c033890b113a2684261897d015a06cc02c8307169e3032056c89d1342019c00a80931216130c4be82df1ad6198c0e98ecd1bf233a447d85610c92364c1ed406780b2284c033871f0a0e1c1c0de89f280cf005448582df00b226e433181d30126184421a8671106a1d1c05681b300ce258c1828c3515b22d3c00b8ed1118e15740f58053038e0f2a033c0ad0366024c4dc80150cc6074c485820b0c2210d416f8671105620442c283a7074220a442887b300b222744d08c0d021a0994539806712f902b604980150c2226e421a866303a6242c16f8671105a082c02c833d03ee012200fcb49003d01664dc80150126279c02c86cd1216082c68640a58426343202cc9e713720054331809314260164485840d0bca1c7c05681b3014a258c61a8ad9045a274c01880c11186208a052c015012626e42068663064e303438f80a502b21f12056c9b9002a024c4f3890b082e20643d5840d0416284c1a1828f015a03c45be8ce90177)) (q (ReplayFast.packedGroup 6 0x23e018801501fe06cc1a1808080ef005438c80771a7e0e3c5388c948103242c00c804f002a229c47c8081121a1c6403b8d3f071e228a040c00f00923ba40494077802a18fc2888b20806301dc0248081006200dc197408180ee06cc19e807703660cfc08e890a80ef005400082e700d71eec4854021894e04b407d80cd0885003e00780210092006c00a89e70166000401b40218042005407f81b300d601da03ac0070251008600a800f004202940248075006e015a03ac015001e0084052833f036501ce0dc8b248043003c010801500d606cc00b830880d70d0c0074021803601244ab8341003d003e0108073004201ac00788c900921b3400d88bb0126231c121860d116a348445e8829094a2d42007c021002a01240c881d70b5601d400c83990a6e2b64384838306e610a41ba806d025e00e40dc817f000a003c0e0407580d6006c47f801b13d2005404982e70366053c0594021804201ac03a808f119222b4366809310be158c00a82e70366231c12188cd0c1a171404086ed142a13643878d571179023e00c801505ce00c419a890a80eb006c4ab89e90036012400a809305ce06cc05988cd003d01ae035807500e701cc1ef407580d601d404788c9114e024c121860d002a0b9c0d9820f0136035c41e870e8137231c00a824305ce06cc366809300a3014445e408f802a01240c881d70732068400c8ad90a6e1c241c1837308520dd4036812f007206e43d2817f019a371c4a440758036009e03a88ba8043009c03988c70e32008404e4073804e0ab400c82f713e5009e375801b002a279c6f28bd3071e009a035c077002a0b9c0d9833d0061014625284531aae120426c839d1c9100c64b180191159006e00a8051000e000406d801b0032373200dc04908c201ac018801500a2000406d834300a2005400d80730e320a6c1ef401b802a014400080db011e03c4024846100d600c4049820f013625f45be87a90e860284598801b11690286049804908c201ac018801500a2000406d820f0ba6023c078809b12fa2df43d38a1d14b6008c3d1885118d2252c3d981a70f5220243a18c8f0db213ac0158e650b461f8419e88728137118402880730e32005400080db011e03c402484eb012601ac018820f13d61b3c69788b4811f0124230806b00620054028800101b60d0c00a8051011e064438c8072813305f4464408f809211840358031002a014400080db0686023c02880730e3206b4456408f802a014400080db08c20124035833d006101ce028806b00322322028c06b142600540288a0f0e3a09f2028c051009201cc04987ef137101ce00a8073036624445f8831f064a0c2c13340738092118403580310686014600a82e703660144078804909d61184035803115c2231c509809300e6000c569897c80e701ac00a82e7036601242308ce900610146230801505ce06cc024806b006222744d0809300a223844dc40518092118403580310126231c509801505ce06cc67480bf141e174c001897d004622744d087d110562154246807309b6139c4dc849b074610d41ec825b00a22fac6aa407380d6284c463801508c20b9c0d98049006233a4001897d0046215424680bf141e31a440187d10126174c44e89b909360e8c21a854b01360f62035c01500ee01ac00080db0686024c0248073037e090a039c01900d701cc03b804909d21b34049801513422274463849d011e039c05080af0cc6118c3788a69109e2124401877906ee05bc0d8846f013210fc3f5874f075a01aa057c073118e012404780e709d2024c05780a1093a22744d080770d9a1bac50785370f1e0d0c2e98297077206cc34c844f1006215402385a3045a2fac636408f811e02be03b8073117102b618284290eb60904695408f811e06cc00a8ad912222fc2050c0490d9a024c30c83a919c9023e03988c7068601da039c07300ef007c0244073802a09740d98ae1113a268402484e90d9a024c23186f113e628cc42787ab067a258c6c9812d12fa2df406b80f103ae055a024c073009223fc024807313ce01dc45d8015000208ca03bc04900e601d600c89e680e70054039800100ea01dc07680db051e38341d98ad080ef01d400a80730002036c04986cd00ee013c306808f01e213cc547884906ee204c23688f8811f1c9400081911c52229a03bc075002a01cc00080db0e4a001c049833d06860c6c17a4075803201ce00a80cb00e623ec071407392161b3437580cb118e22744d08093002a0d041b58963015e0c140688a0f0f1e174c03984f301ce03bc376897d13e6210c42788490f66206c428877906ee204c0568971190a36cc03b842906fe0254050874d0d3205145ae40738196231c1a0896306d600540398075011d032e00a81df04ba06cc0658a130e3e1ebc49b40cb9216005412e81b303be024c5708ce90b5625f4065819101e213cc1898b7d0f521e9c3a18a1d0585032e00a825d15c21b3404980e51a1a26e2047c8c70d9a1bac04980af0f1e1bb44248377102626e424f8cfc80eb231c3758093015e283c3c785d300ea1fb440782a913720e8c24f8db480eb25f446388511372127c0498015015e283c18284e109b222744d088c70d9a076c4dc85e500a601d43e88bbb0782023c61b89f306be24c2047c3050b6e2fc4097819700da10a4065407383b60c1c1378073057e) (ReplayFast.packedGroup 6 0x3c4f388fb012a03c42798315141e18543fa80ba812b06cc50980a9019e23ec080890b040e26e4011800f13ce2274069835f06da10a44be80950d9a0bec05c8a0f0c2a175c16f8aeb19ee2d4c41e8a9b108610c432980f30f6621440d387488173040421481df0236043c39382f3088a1a4c05c8173026e0a545eb84d10b6e16f41a2833302460652069c0cf0366034c47d40cf8202242c0d98a13137202a400789e709d2126c1038023113a25bc46386cd0eae033c5558843109a0d7c1b6842901e203843d98851101239644be8095008e0bec09c40cf820200d400789e7093613a448582071556035c07881d7019d03e62eb8330819f040448580df13e604b407c8b1c8153033c50981b30046003c080890b13ce268444e8695034225f417d86d3015203c427980d306be10a404a87571086213c3d988510f560adc0d3834d16fa1be40b18cc681a704040ef803513e6009609684ab004902a6080831502360644069842906e601b40548103068a0ac412281570aee2c2c51e40a983be02a4097855102b9034e080819103be00d41c181250f42154415d40cf942606cc34a8101034225f436982fb1372003c4f3849b09d2008c44e8757108621243d9885106ee0adc2468bff019e0d7c214870d1cb22b9404a85eb027203c429e40cf8d2a04040d0897d142606cc011800f13ce13a43ab884310a2123417d87b3056e2134404884b0fbe21241bb89f3025a052c4dc849b1216268444e803502f6062c50785370bae10d40c883891b5603c42d182d512a6180c29e40cb801e04b425580cd004a041a064c119001e046c1868d9306da0b3a021c16f001e046c0148077096e0ef47048eaa8023053c15181d102de03fc0ad800f000a0c4400883bd0252032c06780d301920ce444080390b62010a09bc12d095604dc043823c81f303e40aa4153861a0db40ce401b820a006a09bc9d1095604da049c1190126054a0bac71f02320b1c381415f8e3e056a09dc09b064904d618580fd02e904ae0b2823a823f131c0c04117824e38aa080c9631b0e056408088c6820f0ef411280ca81ff046407f870482030d0448540ff801e046c08b840f01f5037e00789e709d2170c0878331141d028619d861514b9017e0cb812f02be017c58b408f872e2802024c09b0b41010e14c8106805304643808705001e046c03b8413081e0ef40d1813500520e043d0812b02a900860598a8d0fca037c2d0400f801e006401080490232010c4f940499b0e05640074043801e046c6d784a708a6282c05a8d06804f046401340358562095a010c1930042003a009c5371b020642007c013001e01240848e16801f0424003811b0d86111c36381850b72011402183f70bde003c07f8035120e040202ec1c9009d012600980491c4e036a024c109000e01243638447023e010c09d40278126028442940138026009c1ef818706d5009e47d80268027064c08c811b002601740d783f880bb27cc08c811b08a6282c0c18cdb1da2023c02e8afb0161064e49b8026826f1c9c08785550ab211140db40278236009c00380db021201243638305023e111c02186b6809304242238192804f009c509403182362cec5794027804e06cc1828b4f0092231c50781ab0b663b4467181fb0061010e08d85bd0b72091c1704031835600c4182814d05be185402181371a32213c3248793035226e4117805304bd06ae182814d0236114c0d58099048a07e416980ad150e021c140400f85ca003a09dc13b001d02ae055800e835f1dcc007416782ce003a0c9c193001d03e607c800e8227044c0074107820e003a0d6c1d5001d06a612c800e83330a9c007418b8556003a0c3c29d001d05ae0b5800e830b09540074183857a003a0bdc221001d05d64bd800e82e709a40074171913e003a0b7c63b001d059610f800e82b7146400741598b8e003a017c02f001d055e10c800e829f0d8c007414d926a003a0a2c8ef001d050e438800e82831b5c007413f947e003a09ac2a1001d04a6178800e824f050400741198232003a08fca4f001d047649f800e823715b400741179332003a088c18b001d043e2ec800e8217239400741098bb6003a044c089001d04066ed800e81ff3bb400740fb9ab2003a077c63d001d03b62c4800e81cb0ba400740e39a22003a06fcd39001d0346574800e819734a400740b5816a003a062c523001d02fe139800e80bb017400740b39b76003a058cdc3001d02be5fa800e814b222c00740a18c4e003a04ec599001d026e111800e8133086c0074015802a0ec2049c639001d023e1dd800e81031654007407d8b2e003a03bc59b001d01d62b8800e80e715bc007406b856a003a028c62d001d012600785d9060a24d42b684610f7a06ac10d8245118607e41698a870cb60a02018cc35001e295c69c4027836601ac463810d0035007e25380b08037003c5468552802f003c00b83ff020225ec411807d0d020a9403940158af2003e00a801b001e279c00080db0092007c1a18026801f014403b80510032003c0498015006203fc0d98081041e023c04982431be60262028c00f002a00c407f81b301020d0c07a88c6801f00c4040801501fe06cc04d801901be00c404d80750032024c00a80ff03660204107800f0092023c12180990c1a1b3427780c501ae014204dc031011e231c010c02113e5))) (q (q (ReplayFast.packedGroup 6 0xc545074003800a01142308013113a26840d989b90076198c2e5843513e6010400189371216364c2f1820705be25f436c81f50052075c01786fd1c5601cc0234003800a26e44f984350c9e198c24d84610d72391c0b7814f09b224dc001812d0bc625f402386d90d622d8453d404781f6103c040404195de00ee00280451372126c0d989a1113a004c35c8a0f0e3a01440ad803b06021cfc078897d05f61b644858e8b040e2df43d187a90f66206c64781fd0e8601042378469073e0e94351819b0e621374053834b02c20ae437c4013800a011435c889d1342284c0d989b90d9a13a424d80470cc6193c2e5843508e2010c53d86130c0614a429389370026242c42582db1c95011e00280451372126c50984e90d9a06cc4d0889d0d72283c02987571086213c424884b109a27cc3d988510f560ddc404804717fe052409e89371b26242c4be820705f607f415b8b7d01e203cc49980a3034a151439b874512ea2a5c30f839f00c61d62029c005141e01144dc849b142613a436681b31342227435c806b00aa1d5c421884913e6206c1bb8bff126e364c029890b1d1625f40788c8f15562eac2ce824d041a07fc351839f173625d202ac169141d014e0028d930e12075c1c1842906e60dd40368861011a039405f8b3b07e901164f38d870d2a03d400240438c2a342a01dc1190e061c040e880ae807300141fe8d34806b00142ab890a805b001417e82390d7a1b4c277875706c2210c42787ad0f6621440fe8c8f0f3e1e24571834d056e058c09087610ec61d94396835b0c3e0824602402b8596001200ecde30009003e09a86b300ea03741cd4005800a04740028109001e046c36186c700760014084802d0d8e12640cc8007001e10dc000802b006613ac00a88c91376071c21a8aa1100e002c16f85d70149005627580010d9a3c2430a8843109e213442887791012005445a80a10015005627585a30d9a039c0e38df7104235f40d88a351cc63b7c34c801d002a21f429487c30eda1d04634816c806727a44d682eb117500b60028109001e046c36186c70076001408486c70932066406d802b001e371401c803509d600146c08aab109207ec1bb8089073a1672015c02d0056001408486c30d8e046c61a8ad9016600c404d819f006500ae0028109001e046c36186c7005600ee59685b9008a0fb42f780fa8057001408486c30e4a036c0158039006a13a401d8243116a03e4453403b868600dc034403980720012015c005005a0424361872501b600ec015803581860852015c00502121b0c392800f0d8e12e4021836705f6126401184e90d9a00d40fd815702f62ad466f802b10862134121885f104a1ecc428880918d22edc0d380a304f5010e00281090d8e1b0c08d836d11562b142458044806b001408486c30d9a1c9427486c709320224085839d0bfe1bb442483770b3a03ac12188b5114e10d42eb80348077001408486c30e4a00e60078007117600dc4f24035800a04243638499001e046c044810b030a03bc1ce85ff0782054c1e883670fa228bc50a402d805a0014084800f023602cc08880310136023a019c397008900c618580fd063d00b6002800f006200b4392814280630064002402d800a036c02e8037001b22b419e88a6800b04040028187000a040418280ab14261b3401a897d000a0404182814d0022003c4f384f31372242c4d0889d118e039c24f802d141e185416f85d715d637544108b9d001a33dc68b86d110861a641cf885508722fac3d981a6805b00140808305029a0044016810f0e4e00cc04d80e300b600c412389d10a9e111417980bd02d601e2019c0050202003c08d8ce301a200cc04e4035800a2a1c04d800502020db45628ec106f900b650989b9000a0404182814d0022003c4f3849b09d2242c4d083270236360406f8843109e21244f987b310a21d1c1bb8041035a026404d80e31a6a116c098835f06da0dd44be8ae3144e00b4463878701a900b624d80e7038e014c074803b028d004661a8ad901fa038a002c011012a00140bc81011216003c507817506d6231c4f381b301e20b7c10381191342227438f80c912fa0bec5be87a30f4e1ecc3ce802d0dfe17fc0588a61180a12f4032807b06ca07ca016c10100220254002836b118e1c7c04981df0a16032c4f94005836604044858011040e025400789e7134222740428a0f05be1a54064897d05f6001407884eb16fa26e43d187a90f4e126c3d987430f3a12fc5b1804108d211bc14386a3074a066c146828b06a21814030816113f614f41188750800b004408080950d2a03244be890b010a283c16f81b3040e046400781d70db226e42eb8435005e074400280f702060d14158824515f22c2c22f4005812a06cc00780110202242c1038085141e0b7c34a80c912fa075c01486d91372175c21a802f0546074471586fd000a10a44f9812d019a055402a8106800b075c04a810101920214008800f023600d41c18005084205fc01c8413005a01da017c2fb02321c142ff8671105220d43d987ab0f3e36b402f4029822e0502008c09502be02540b78101001e053c34a81a1002200a41588a4b0252021c176811f07da01c443040298202056c0b7800f023600bc0bd83810f4200a425b82ba8023053c08081d71c560a8c0088171008502560678a13036602a4080890b040e) (ReplayFast.packedGroup 5 0x4c19880050036000c000800b000e0074723803d13e1004e002800300020c14009814c803b0014375800300020c140a68557086d0056002801b0002391c00a803d003e22f400e800300020c140a682eb11ad007e0028e470002006c0228015800a006c00e86eb00060004182814d05de00cc30a8471002a127445a401d800a1bac0018001060a053403f803105de30d456c80b30c2a026c4c384710fb1006e0008003186a27cc00bc0010006026404d803901c500360598031105e2eb409d4001801a00040be8001000605640248719151a02cc2cf4001800a005c327800d0006006c4b182af12a222b44b280010e32172c08c8703024e2b5c478899f188a0b7c06c8c270455006e00b800d0046030400285cd0472193c35c800308963074606800105be02cc6aa8829103621442d3801d0ac226ac4be400d800a000c0118017001a00640bb811312c600fc063400d800a008c00b85cd000600344b189ff00010036011800d0682231c16488bc802f000c00b800f80320562006c005001a008c2e7800f003613bc01283310046006c007823704920cbc00c8025027a000c089897d003e00b44f3401f93e6000c230810d0f7a129c06280b5003e038a00dc0050006003c0118317141a04ac082831f064a026c4b483610036031c0038144801f001400680230b9e003c2778017086a0dc4011800300021eec173401780460624197400f800a003401186cd000600a4007861508e20abc050834109b2231c45e88bb0096355a007c0050cc6000c375800102ca003c29b85e300fa17fc2388017016d00a6011818900ad009612e80028047002c001400d800a000c47c800d04ba004e2ab8250801b254422588f88007003400c8002801b000c00687250a66000c00680db0e4a0d0c422400d800a000c06d802f008210d42e58013004600dc46483df0019008e002864f0d9a010a009c005005e01042e584350c9e004c00180db004600ec01b88b110be232445d86cd0052126c274847114f6180c45385290a4e19ec3e087351aaa1df4414882b1066286c517880917fe36045648025198e073402683a501e6025c39d4037806e00ba020c091005f000c06d80071b4e013a009c0051c8e000c009803d005e0102022c03d135d01060028e470006004c041803d9a62114c2528a45007a0164267806701d900ee38c815a8027001400180071c8e004c4f8802f806e22f2014c0050d9a027c309818f10950096002864f1036214411a82c112e9004e22984a500b235dc23f400380061a546c38013000a391c75d80050cc6178c4f9800503be391c255812d011600946c1806f01a1004e34a8d870006)) (q (ReplayFast.packedGroup 3 0x283a00ac9f30006002c000815112fa26e448588c7134222740068305029a005c67180d70026279c00286cd1bee331455b86d10d4611441d2839f1086066c0fe89750caa182c2f640138002000c00b8ce300160c140a6845309463b4408a813302ce02b402d818d00f207b2008c00b00060004182814d0e4e00d4507400d80020044001400b8016006400181590017000c000801b0026002c361813f119227d40068a71179a02da005c0050026006c0018001060a053472387190daa37bc46489f50c9e172c01e80d9001a309c16f800a801b003400140138002006c0038003060a053400a86c30016170c00e807f09de) (q (ReplayFast.packedGroup 2 0x2c0018001060a0464380822b004d001e00582c9000a1c7c5094005800a0004001800b000e0c140a680210012155c2bd4009800e00040058314800f0014005800300020c140a6800d000e15ec2ab8008801b000c4dc8011001a231c00b8015093e02dc00989f2802f0014000890b0b9e000c182814d13fe) (ReplayFast.packedGroup 0 0x3001e0004001802b000a002c16480071426)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446897 : (runProg 6 (evenMask 217) (s2446897,get4 s2446897 0) p2446897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h43 h58 h60 h63 h64 h84 h92 h94 h96 h100 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446897 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3758,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z4153,Z868,Z868⟩,(R u37 Z1909 37),Z2754⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3918,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1073 u69 69),(R Z2167 u122 122),Z2900⟩,⟨⟨Z476,(R (R Z3991 u43 43) u84 84),Z476,Z476⟩,(R u57 Z1253 57),Z2362,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z652,(R Z4079 u100 100),Z652,Z652⟩,(R u96 Z1652 96),(R Z2565 u58 58),Z3477⟩⟩,⟨⟨⟨Z61,Z3789,Z61,Z61⟩,Z909,(R u37 (R u7 Z1973 7) 37),Z2780⟩,⟨⟨(R u7 Z342 7),Z3935,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1121,Z2241,(R u57 Z2925 57)⟩,⟨⟨(R Z515 u43 43),Z4010,(R Z515 u43 43),(R Z515 u43 43)⟩,(R (R Z1338 u92 92) u122 122),Z2380,Z3307⟩,⟨⟨(R u7 Z713 7),(R Z4097 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1724,Z2613,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z954,Z2051,Z2800⟩,⟨⟨(R u1 Z398 1),Z3954,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1161 71),(R u37 Z2294 37),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u28 Z560 28),Z4028,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u28 Z1402 28),Z2450,Z3336⟩,⟨⟨Z758,(R Z4116 u43 43),Z758,Z758⟩,Z1765,(R Z2646 u123 123),Z3620⟩⟩,⟨⟨⟨Z261,Z3896,Z261,Z261⟩,Z1023,Z2117,(R Z2858 u127 127)⟩,⟨⟨Z450,Z3973,Z450,Z450⟩,Z1198,Z2335,(R u121 Z3137 121)⟩,⟨⟨Z602,Z4046,Z602,Z602⟩,(R u63 Z1566 63),Z2488,Z3424⟩,⟨⟨(R u96 Z804 96),Z4134,(R u96 Z804 96),(R u96 Z804 96)⟩,(R u37 Z1883 37),(R (R Z2696 u84 84) u100 100),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,Z4158,Z876,Z876⟩,(R u101 Z1933 101),Z2760⟩,⟨⟨(R u71 Z327 71),(R Z3923 u43 43),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1083,Z2203,Z2906⟩,⟨⟨Z480,(R Z3995 u84 84),Z480,Z480⟩,(R u121 Z1270 121),Z2368,(R u63 Z3231 63)⟩,⟨⟨(R Z678 u30 30),Z4085,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u96 (R Z1657 u92 92) 96),Z2570,Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z913 u84 84),(R u101 (R u71 Z1999 71) 101),Z2786⟩,⟨⟨(R u71 Z361 71),Z3941,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1126 u94 94),Z2255,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z525,(R Z4014 u60 60),Z525,Z525⟩,(R u28 Z1346 28),(R u63 Z2392 63),(R Z3311 u127 127)⟩,⟨⟨(R u7 Z723 7),(R Z4103 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1729,Z2618,Z3569⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,(R Z964 u84 84),(R Z2059 u100 100),Z2806⟩,⟨⟨(R u65 Z422 65),Z3958,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1169 71),(R u101 Z2310 101),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z573,Z4032,Z573,Z573⟩,(R Z1468 u30 30),(R Z2460 u64 64),Z3372⟩,⟨⟨Z773,Z4120,Z773,Z773⟩,(R Z1814 u100 100),Z2651,Z3645⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3900 u84 84),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1038,(R Z2140 u58 58),(R Z2880 u64 64)⟩,⟨⟨Z455,(R Z3977 u60 60),Z455,Z455⟩,Z1212,Z2341,(R Z3155 u127 127)⟩,⟨⟨Z618,Z4052,Z618,Z618⟩,(R u63 Z1572 63),(R u57 Z2499 57),Z3437⟩,⟨⟨Z833,Z4138,Z833,Z833⟩,(R u101 Z1890 101),(R u37 Z2710 37),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z880,Z4163,Z880,Z880⟩,(R u101 Z1937 101),Z2766⟩,⟨⟨(R u71 Z332 71),Z3927,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1100 u30 30),(R Z2219 u123 123),Z2910⟩,⟨⟨Z484,Z4000,Z484,Z484⟩,(R u121 Z1277 121),Z2372,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z691,Z4089,Z691,Z691⟩,(R u37 (R u1 Z1677 1) 37),Z2583,Z3514⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,Z918,Z2023,Z2792⟩,⟨⟨(R u71 Z365 71),Z3946,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1135 7),Z2262,(R u121 Z2942 121)⟩,⟨⟨Z535,Z4020,Z535,Z535⟩,Z1381,(R Z2432 u127 127),Z3322⟩,⟨⟨(R u71 Z739 71),(R Z4107 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1735,Z2627,Z3582⟩⟩,⟨⟨⟨Z160,Z3880,Z160,Z160⟩,Z977,(R u57 Z2074 57),Z2813⟩,⟨⟨(R u65 Z430 65),Z3963,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1175 71),(R u101 Z2317 101),(R u57 Z3111 57)⟩,⟨⟨Z583,(R Z4038 u100 100),Z583,Z583⟩,(R Z1472 u30 30),Z2473,Z3382⟩,⟨⟨(R u96 Z790 96),Z4124,(R u96 Z790 96),(R u96 Z790 96)⟩,Z1839,Z2659,Z3653⟩⟩,⟨⟨⟨Z289,Z3904,Z289,Z289⟩,Z1054,Z2144,(R Z2885 u64 64)⟩,⟨⟨Z459,(R Z3982 u84 84),Z459,Z459⟩,Z1224,Z2346,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z631,Z4056,Z631,Z631⟩,(R u96 Z1582 96),(R u121 Z2523 121),Z3445⟩,⟨⟨(R u65 Z847 65),(R Z4143 u43 43),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u101 Z1896 101),(R u101 Z2732 101),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3783,(R u1 Z39 1),(R u1 Z39 1)⟩,Z897,(R u101 Z1941 101),Z2770⟩,⟨⟨(R u7 Z338 7),Z3931,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1108,Z2223,(R u57 Z2921 57)⟩,⟨⟨Z489,(R Z4005 u100 100),Z489,Z489⟩,(R (R Z1313 u30 30) u58 58),Z2376,(R u96 Z3303 96)⟩,⟨⟨(R Z702 u94 94),Z4093,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2591 u122 122),Z3525⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z926,Z2030,Z2796⟩,⟨⟨(R u71 Z369 71),Z3950,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1146 7),(R Z2271 u100 100),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z543,Z4024,Z543,Z543⟩,(R (R Z1391 u92 92) u123 123),Z2436,Z3328⟩,⟨⟨(R u71 Z746 71),(R (R Z4111 u60 60) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1757,(R Z2641 u123 123),Z3594⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3884,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u28 Z985 28),(R u121 Z2102 121),Z2836⟩,⟨⟨Z441,(R Z3968 u100 100),Z441,Z441⟩,Z1186,Z2329,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z596 u92 92),(R Z4042 u43 43),(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1496 u94 94),Z2484,Z3388⟩,⟨⟨(R u96 Z798 96),Z4128,(R u96 Z798 96),(R u96 Z798 96)⟩,Z1844,Z2674,Z3663⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3908,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1064,Z2158,Z2890⟩,⟨⟨Z469,(R (R Z3987 u84 84) u100 100),Z469,Z469⟩,(R u57 Z1239 57),Z2356,Z3187⟩,⟨⟨Z644,Z4060,Z644,Z644⟩,Z1591,Z2541,Z3458⟩,⟨⟨Z859,Z4148,Z859,Z859⟩,(R u101 (R Z1904 u69 69) 101),(R u101 Z2742 101),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z871,Z4154,Z871,Z871⟩,(R u37 Z1911 37),Z2755⟩,⟨⟨(R u71 Z319 71),Z3920,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1075 u69 69),(R Z2168 u122 122),Z2901⟩,⟨⟨Z477,(R Z3992 u84 84),Z477,Z477⟩,(R u57 Z1254 57),Z2365,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z654,(R Z4080 u100 100),Z654,Z654⟩,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z2566 u58 58),Z3483⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3801,(R u65 Z62 65),(R u65 Z62 65)⟩,Z910,(R u37 (R u7 Z1974 7) 37),Z2781⟩,⟨⟨(R u7 Z343 7),Z3936,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1123 u94 94),Z2250,(R u57 Z2926 57)⟩,⟨⟨(R Z519 u43 43),Z4011,(R Z519 u43 43),(R Z519 u43 43)⟩,(R (R Z1339 u94 94) u122 122),Z2381,(R u96 Z3308 96)⟩,⟨⟨(R u7 Z714 7),(R Z4098 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1726,Z2614,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3873,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z956,Z2053,Z2802⟩,⟨⟨(R u65 Z415 65),Z3955,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1163 71),Z2299,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u28 Z563 28),Z4029,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u28 Z1408 28),(R Z2456 u64 64),Z3337⟩,⟨⟨Z765,(R Z4117 u43 43),Z765,Z765⟩,(R Z1787 u43 43),Z2647,Z3632⟩⟩,⟨⟨⟨Z263,Z3897,Z263,Z263⟩,Z1025,Z2126,Z2859⟩,⟨⟨Z451,Z3974,Z451,Z451⟩,Z1201,Z2336,(R u121 Z3138 121)⟩,⟨⟨Z605,(R Z4047 u60 60),Z605,Z605⟩,(R u63 Z1568 63),(R u57 Z2490 57),Z3427⟩,⟨⟨Z806,Z4135,Z806,Z806⟩,(R u37 Z1885 37),(R (R Z2698 u84 84) u100 100),Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z877,(R Z4159 u60 60),Z877,Z877⟩,(R u101 Z1934 101),Z2762⟩,⟨⟨(R u71 Z328 71),(R Z3924 u43 43),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1097 u30 30),Z2205,Z2907⟩,⟨⟨Z481,(R (R Z3996 u60 60) u84 84),Z481,Z481⟩,(R u121 Z1271 121),Z2369,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z679,Z4086,Z679,Z679⟩,(R u96 (R (R Z1658 u92 92) u94 94) 96),Z2571,Z3508⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z914 u84 84),(R u101 (R u71 Z2000 71) 101),Z2788⟩,⟨⟨(R u71 Z362 71),Z3942,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1127 u94 94),Z2256,(R u121 Z2939 121)⟩,⟨⟨Z526,Z4015,Z526,Z526⟩,Z1367,(R u63 Z2398 63),Z3317⟩,⟨⟨(R u7 Z725 7),(R Z4104 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1731,Z2619,Z3570⟩⟩,⟨⟨⟨Z154,Z3877,Z154,Z154⟩,(R Z966 u84 84),(R Z2060 u100 100),Z2807⟩,⟨⟨(R u65 Z424 65),(R Z3960 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1171 71),(R u101 Z2311 101),Z3105⟩,⟨⟨Z574,Z4034,Z574,Z574⟩,(R Z1469 u30 30),(R Z2461 u64 64),Z3373⟩,⟨⟨Z776,Z4121,Z776,Z776⟩,Z1822,Z2653,Z3647⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3901,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1046 u5 5),(R Z2141 u58 58),(R Z2881 u64 64)⟩,⟨⟨Z456,Z3978,Z456,Z456⟩,(R u96 Z1217 96),Z2342,Z3158⟩,⟨⟨(R Z621 u5 5),(R Z4053 u100 100),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1574 u32 32),(R u57 Z2503 57),Z3439⟩,⟨⟨(R u65 Z840 65),(R Z4140 u43 43),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u101 Z1891 101),(R u37 Z2716 37),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,(R Z4165 u60 60),Z882,Z882⟩,(R u101 Z1938 101),Z2767⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3928,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1101 u30 30),(R Z2220 u123 123),Z2911⟩,⟨⟨Z485,Z4001,Z485,Z485⟩,(R u121 Z1279 121),Z2373,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R Z699 u94 94),Z4090,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u37 (R u1 Z1678 1) 37),Z2586,Z3515⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3831,(R u65 Z70 65),(R u65 Z70 65)⟩,Z919,Z2025,Z2793⟩,⟨⟨(R u71 Z366 71),Z3947,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1137 7),Z2265,(R u121 Z2943 121)⟩,⟨⟨Z538,Z4021,Z538,Z538⟩,Z1384,(R Z2433 u127 127),Z3324⟩,⟨⟨(R u71 Z740 71),(R Z4108 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1737,Z2630,Z3589⟩⟩,⟨⟨⟨Z161,Z3881,Z161,Z161⟩,(R u28 Z981 28),(R u121 Z2093 121),(R u63 Z2815 63)⟩,⟨⟨(R u65 Z431 65),Z3964,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1177,(R u101 Z2320 101),(R u57 Z3112 57)⟩,⟨⟨Z585,Z4039,Z585,Z585⟩,Z1489,Z2474,Z3384⟩,⟨⟨(R u96 Z794 96),Z4125,(R u96 Z794 96),(R u96 Z794 96)⟩,Z1841,Z2660,Z3654⟩⟩,⟨⟨⟨Z290,Z3905,Z290,Z290⟩,Z1056,Z2145,Z2887⟩,⟨⟨Z460,(R Z3983 u84 84),Z460,Z460⟩,(R u96 Z1228 96),Z2348,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z632,(R Z4057 u43 43),Z632,Z632⟩,(R u96 Z1584 96),(R u121 Z2525 121),Z3449⟩,⟨⟨(R u65 Z849 65),(R (R Z4144 u43 43) u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 Z1898 101),(R u101 Z2734 101),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3784,(R u1 Z40 1),(R u1 Z40 1)⟩,Z899,Z1958,Z2771⟩,⟨⟨(R u7 Z339 7),Z3932,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1109,Z2234,(R u57 Z2922 57)⟩,⟨⟨Z490,Z4007,Z490,Z490⟩,Z1322,Z2377,Z3304⟩,⟨⟨(R Z703 u94 94),Z4094,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2592 u122 122),Z3530⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z935,Z2031,Z2797⟩,⟨⟨(R u71 Z370 71),Z3951,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1148 7),(R Z2274 u100 100),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z545,Z4025,Z545,Z545⟩,(R (R Z1392 u92 92) u123 123),Z2437,Z3330⟩,⟨⟨(R u71 Z748 71),(R Z4112 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1758,(R Z2642 u123 123),Z3596⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3885,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R u28 Z987 28),(R u121 Z2106 121),Z2839⟩,⟨⟨Z444,Z3970,Z444,Z444⟩,Z1189,Z2330,(R u57 Z3123 57)⟩,⟨⟨(R Z597 u92 92),Z4043,(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1497 u94 94),Z2485,Z3390⟩,⟨⟨(R u96 Z800 96),Z4129,(R u96 Z800 96),(R u96 Z800 96)⟩,(R u37 Z1873 37),Z2675,Z3665⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3914,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1067,Z2161,Z2892⟩,⟨⟨Z470,(R Z3988 u84 84),Z470,Z470⟩,(R u57 Z1242 57),Z2358,Z3192⟩,⟨⟨(R Z647 u69 69),Z4061,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1605 u127 127),Z2548,Z3469⟩,⟨⟨Z864,Z4149,Z864,Z864⟩,Z1905,(R u101 Z2746 101),Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,(R Z4155 u60 60),Z873,Z873⟩,(R u37 Z1912 37),Z2757⟩,⟨⟨(R u71 Z320 71),Z3921,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,(R Z2169 u122 122),Z2903⟩,⟨⟨Z478,(R Z3993 u84 84),Z478,Z478⟩,(R u121 Z1265 121),Z2366,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z657,Z4082,Z657,Z657⟩,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R Z2567 u58 58),Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3809,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z911 u84 84),(R u101 (R u71 Z1988 71) 101),Z2783⟩,⟨⟨(R u7 Z344 7),Z3939,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1124 u94 94),Z2252,(R u57 Z2927 57)⟩,⟨⟨Z522,Z4012,Z522,Z522⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2382,(R u96 Z3309 96)⟩,⟨⟨(R u7 Z719 7),Z4099,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1727,Z2615,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3874,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z958,Z2057,Z2803⟩,⟨⟨(R u65 Z418 65),Z3956,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1165 71),(R u101 Z2304 101),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u28 Z565 28),Z4030,(R u28 Z565 28),(R u28 Z565 28)⟩,(R (R (R u28 Z1419 28) u32 32) u60 60),(R Z2458 u64 64),Z3338⟩,⟨⟨Z769,Z4118,Z769,Z769⟩,(R Z1791 u43 43),Z2648,Z3635⟩⟩,⟨⟨⟨Z264,Z3898,Z264,Z264⟩,Z1028,Z2135,Z2862⟩,⟨⟨Z452,Z3975,Z452,Z452⟩,(R Z1203 u32 32),Z2339,(R u121 Z3149 121)⟩,⟨⟨Z606,Z4048,Z606,Z606⟩,(R u63 Z1569 63),(R u57 Z2493 57),Z3430⟩,⟨⟨Z811,Z4136,Z811,Z811⟩,(R u37 (R Z1888 u5 5) 37),(R (R Z2699 u84 84) u100 100),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z4160,Z878,Z878⟩,(R u101 Z1935 101),Z2764⟩,⟨⟨(R u71 Z330 71),Z3925,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1098 u30 30),Z2211,Z2908⟩,⟨⟨Z482,(R Z3997 u84 84),Z482,Z482⟩,(R u121 Z1274 121),Z2370,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z682,(R Z4087 u43 43),Z682,Z682⟩,(R u37 (R u1 Z1666 1) 37),Z2574,Z3509⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3828,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z916 u84 84),Z2011,Z2790⟩,⟨⟨(R u71 Z363 71),Z3943,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1128 u94 94),Z2259,(R u121 Z2940 121)⟩,⟨⟨Z529,Z4017,Z529,Z529⟩,Z1378,Z2412,Z3319⟩,⟨⟨(R u71 Z733 71),(R Z4105 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1732,Z2623,Z3572⟩⟩,⟨⟨⟨Z157,Z3878,Z157,Z157⟩,(R u28 Z972 28),Z2064,(R u63 Z2808 63)⟩,⟨⟨(R u65 Z427 65),Z3961,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1172 71),(R u101 Z2313 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z576,Z4036,Z576,Z576⟩,(R Z1470 u30 30),Z2462,Z3375⟩,⟨⟨(R Z779 u32 32),Z4122,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1823,Z2654,Z3651⟩⟩,⟨⟨⟨Z287,Z3902,Z287,Z287⟩,(R Z1049 u5 5),(R Z2142 u58 58),Z2882⟩,⟨⟨Z457,(R Z3980 u84 84),Z457,Z457⟩,(R u96 Z1222 96),Z2343,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z625 u5 5),Z4054,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u96 Z1580 96),(R u121 Z2516 121),Z3441⟩,⟨⟨(R u65 Z843 65),(R Z4141 u43 43),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u101 Z1892 101),Z2722,Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3780,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z884,(R u101 Z1939 101),Z2768⟩,⟨⟨Z334,Z3929,Z334,Z334⟩,(R Z1102 u30 30),(R Z2221 u123 123),(R u57 Z2919 57)⟩,⟨⟨Z486,Z4003,Z486,Z486⟩,(R u121 Z1280 121),Z2374,Z3301⟩,⟨⟨Z700,Z4091,Z700,Z700⟩,(R u101 (R u65 Z1692 65) 101),(R Z2588 u122 122),Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3832,(R u65 Z71 65),(R u65 Z71 65)⟩,Z921,Z2028,Z2794⟩,⟨⟨(R u71 Z367 71),(R Z3948 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1139 7),Z2268,(R u121 Z2944 121)⟩,⟨⟨Z540,(R Z4022 u100 100),Z540,Z540⟩,(R (R Z1389 u92 92) u123 123),(R Z2434 u127 127),Z3325⟩,⟨⟨(R u71 Z742 71),(R Z4109 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1755,Z2636,Z3591⟩⟩,⟨⟨⟨Z178,Z3882,Z178,Z178⟩,Z982,(R u121 Z2096 121),(R u63 Z2817 63)⟩,⟨⟨Z436,Z3966,Z436,Z436⟩,Z1182,(R u101 Z2322 101),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R Z593 u92 92),Z4040,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1494 u94 94),Z2482,Z3385⟩,⟨⟨Z795,(R Z4126 u60 60),Z795,Z795⟩,Z1842,Z2663,Z3656⟩⟩,⟨⟨⟨Z293,Z3906,Z293,Z293⟩,Z1058,Z2154,Z2888⟩,⟨⟨Z462,(R Z3985 u84 84),Z462,Z462⟩,(R Z1231 u84 84),Z2349,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z635,Z4058,Z635,Z635⟩,(R u96 Z1585 96),(R u121 Z2529 121),Z3454⟩,⟨⟨(R u65 Z851 65),(R Z4145 u43 43),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u101 Z1899 101),(R u101 Z2736 101),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3786,(R u1 Z42 1),(R u1 Z42 1)⟩,Z907,(R u37 (R u7 Z1962 7) 37),Z2772⟩,⟨⟨(R u7 Z340 7),(R Z3933 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1114,Z2236,(R u57 Z2923 57)⟩,⟨⟨Z492,Z4008,Z492,Z492⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2378,(R u96 Z3305 96)⟩,⟨⟨(R Z704 u94 94),Z4095,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1712,(R Z2593 u122 122),Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z940,Z2033,Z2798⟩,⟨⟨Z386,(R Z3952 u43 43),Z386,Z386⟩,(R u7 Z1149 7),Z2276,(R u57 Z3014 57)⟩,⟨⟨Z546,(R Z4026 u43 43),Z546,Z546⟩,(R u28 Z1396 28),Z2440,Z3333⟩,⟨⟨(R u71 Z749 71),Z4114,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1760 u100 100),(R Z2644 u123 123),Z3608⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3886,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,(R u28 Z990 28),(R u121 Z2109 121),(R Z2853 u127 127)⟩,⟨⟨Z446,Z3971,Z446,Z446⟩,Z1194,Z2332,(R u57 Z3124 57)⟩,⟨⟨(R Z598 u92 92),Z4044,(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1498 u94 94),Z2486,Z3397⟩,⟨⟨(R u96 Z801 96),(R Z4132 u43 43),(R u96 Z801 96),(R u96 Z801 96)⟩,(R u37 Z1879 37),Z2678,Z3666⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3915 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1070 u69 69),(R Z2164 u122 122),Z2897⟩,⟨⟨Z472,(R Z3989 u84 84),Z472,Z472⟩,(R u57 Z1248 57),Z2359,Z3198⟩,⟨⟨(R Z649 u69 69),(R Z4062 u60 60),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u96 Z1641 96),(R Z2562 u58 58),Z3470⟩,⟨⟨Z865,(R Z4150 u60 60),Z865,Z865⟩,(R u37 Z1906 37),Z2748,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z4156,Z875,Z875⟩,Z1931,Z2758⟩,⟨⟨(R u71 Z321 71),Z3922,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1080,Z2200,Z2904⟩,⟨⟨Z479,(R Z3994 u84 84),Z479,Z479⟩,(R u121 Z1268 121),Z2367,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R Z675 u30 30),Z4084,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u96 (R (R Z1655 u92 92) u94 94) 96),Z2568,Z3501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z912 u84 84),(R u101 (R u71 Z1997 71) 101),Z2784⟩,⟨⟨Z360,(R Z3940 u84 84),Z360,Z360⟩,Z1125,Z2253,(R u57 Z2928 57)⟩,⟨⟨Z523,Z4013,Z523,Z523⟩,Z1341,(R u63 Z2385 63),(R u96 Z3310 96)⟩,⟨⟨(R u7 Z720 7),Z4100,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1728,Z2616,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z961,(R Z2058 u100 100),Z2804⟩,⟨⟨(R u65 Z421 65),(R Z3957 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1167 71),(R u101 Z2307 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z568,(R Z4031 u60 60),Z568,Z568⟩,Z1447,(R Z2459 u64 64),Z3339⟩,⟨⟨Z771,Z4119,Z771,Z771⟩,(R Z1813 u100 100),Z2650,Z3644⟩⟩,⟨⟨⟨Z267,(R Z3899 u84 84),Z267,Z267⟩,Z1032,(R Z2138 u58 58),Z2869⟩,⟨⟨Z453,Z3976,Z453,Z453⟩,(R u96 Z1210 96),Z2340,(R u121 Z3150 121)⟩,⟨⟨Z609,Z4051,Z609,Z609⟩,(R u63 Z1571 63),(R u57 Z2497 57),Z3433⟩,⟨⟨(R u1 Z817 1),(R Z4137 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u101 Z1889 101),Z2700,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z879,(R Z4162 u60 60),Z879,Z879⟩,(R u101 Z1936 101),Z2765⟩,⟨⟨(R u71 Z331 71),Z3926,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1099,(R Z2217 u123 123),Z2909⟩,⟨⟨Z483,Z3999,Z483,Z483⟩,(R u121 Z1276 121),Z2371,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z685,(R Z4088 u43 43),Z685,Z685⟩,(R u37 (R u1 Z1672 1) 37),Z2580,Z3512⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R u65 Z68 65),(R u65 Z68 65)⟩,Z917,Z2022,Z2791⟩,⟨⟨(R u71 Z364 71),Z3944,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1129,Z2261,(R u121 Z2941 121)⟩,⟨⟨Z531,Z4018,Z531,Z531⟩,Z1379,Z2415,Z3321⟩,⟨⟨(R u71 Z736 71),(R (R Z4106 u43 43) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1734,Z2624,Z3579⟩⟩,⟨⟨⟨Z159,Z3879,Z159,Z159⟩,(R u28 Z975 28),(R u57 Z2070 57),(R u63 Z2811 63)⟩,⟨⟨(R u65 Z428 65),Z3962,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1174 71),(R u101 Z2316 101),(R u57 Z3110 57)⟩,⟨⟨Z579,Z4037,Z579,Z579⟩,(R Z1471 u30 30),Z2471,Z3380⟩,⟨⟨(R u96 Z787 96),Z4123,(R u96 Z787 96),(R u96 Z787 96)⟩,Z1831,Z2657,Z3652⟩⟩,⟨⟨⟨Z288,Z3903,Z288,Z288⟩,Z1051,(R Z2143 u58 58),(R Z2884 u64 64)⟩,⟨⟨Z458,(R Z3981 u84 84),Z458,Z458⟩,(R u96 Z1223 96),Z2345,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z628,Z4055,Z628,Z628⟩,(R u96 Z1581 96),(R u121 Z2519 121),Z3443⟩,⟨⟨(R u65 Z845 65),(R Z4142 u43 43),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u101 Z1895 101),(R u101 Z2729 101),Z3708⟩⟩⟩,⟨⟨⟨⟨Z35,Z3782,Z35,Z35⟩,Z895,(R u101 Z1940 101),Z2769⟩,⟨⟨(R u7 Z336 7),Z3930,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1106,(R Z2222 u123 123),(R u57 Z2920 57)⟩,⟨⟨Z488,Z4004,Z488,Z488⟩,Z1288,Z2375,Z3302⟩,⟨⟨(R Z701 u94 94),Z4092,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2589 u122 122),Z3524⟩⟩,⟨⟨⟨Z87,Z3833,Z87,Z87⟩,Z924,Z2029,Z2795⟩,⟨⟨(R u71 Z368 71),Z3949,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1145 7),(R Z2270 u100 100),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z541,Z4023,Z541,Z541⟩,(R (R Z1390 u92 92) u123 123),Z2435,Z3327⟩,⟨⟨(R u71 Z745 71),(R Z4110 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1756,Z2639,Z3593⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3883,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u28 Z984 28),(R u121 Z2100 121),Z2833⟩,⟨⟨Z440,Z3967,Z440,Z440⟩,Z1183,Z2325,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z595 u92 92),Z4041,(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1495 u94 94),Z2483,Z3386⟩,⟨⟨(R u96 Z796 96),(R Z4127 u60 60),(R u96 Z796 96),(R u96 Z796 96)⟩,Z1843,Z2666,Z3658⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3907,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1060,Z2156,Z2889⟩,⟨⟨Z467,(R Z3986 u84 84),Z467,Z467⟩,Z1235,Z2353,Z3186⟩,⟨⟨Z638,Z4059,Z638,Z638⟩,Z1590,(R u121 Z2532 121),Z3456⟩,⟨⟨(R u65 Z854 65),Z4147,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u101 Z1901 101),(R u101 Z2740 101),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3787,(R u1 Z44 1),(R u1 Z44 1)⟩,Z908,(R u37 (R u7 Z1971 7) 37),Z2773⟩,⟨⟨(R u7 Z341 7),(R Z3934 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1115,Z2238,(R u57 Z2924 57)⟩,⟨⟨Z493,(R Z4009 u43 43),Z493,Z493⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2379,(R u96 Z3306 96)⟩,⟨⟨(R u7 Z710 7),Z4096,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1723,Z2594,Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z943,Z2034,Z2799⟩,⟨⟨Z387,Z3953,Z387,Z387⟩,(R u71 Z1158 71),(R u37 Z2278 37),Z3095⟩,⟨⟨(R u28 Z558 28),Z4027,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u28 Z1397 28),Z2444,Z3335⟩,⟨⟨(R u71 Z751 71),Z4115,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1761 u100 100),(R Z2645 u123 123),Z3613⟩⟩,⟨⟨⟨Z247,Z3895,Z247,Z247⟩,Z993,Z2112,(R Z2856 u127 127)⟩,⟨⟨Z447,(R Z3972 u43 43),Z447,Z447⟩,Z1195,Z2333,(R u121 Z3136 121)⟩,⟨⟨Z599,Z4045,Z599,Z599⟩,Z1553,Z2487,Z3412⟩,⟨⟨(R u96 Z803 96),Z4133,(R u96 Z803 96),(R u96 Z803 96)⟩,(R u37 Z1880 37),Z2684,Z3668⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3916 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1072 u69 69),(R Z2166 u122 122),Z2898⟩,⟨⟨Z473,(R Z3990 u84 84),Z473,Z473⟩,(R u57 Z1251 57),Z2361,(R Z3205 u122 122)⟩,⟨⟨(R Z651 u69 69),Z4063,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u96 Z1642 96),(R Z2563 u58 58),Z3472⟩,⟨⟨Z866,Z4151,Z866,Z866⟩,(R u37 Z1908 37),Z2753,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446897 ok2446897)
