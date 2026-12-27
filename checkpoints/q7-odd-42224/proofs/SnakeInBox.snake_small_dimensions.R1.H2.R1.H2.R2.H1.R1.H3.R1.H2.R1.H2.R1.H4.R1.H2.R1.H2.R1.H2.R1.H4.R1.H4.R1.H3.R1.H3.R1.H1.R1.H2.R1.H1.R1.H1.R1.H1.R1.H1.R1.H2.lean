import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2480019 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178761) (lf 155653) (lf 155653)) (lf 106113677910173) (lf 1581121) (lf 123709890896033)) (node (node (lf 3288473613) (lf 3162443) (lf 3288473613) (lf 3288473613)) (lf 56628540153895) (lf 110514274869385) (lf 7047274537)) (node (node (lf 99516339626117) (lf 123156577386536) (lf 99516339626117) (lf 99516339626117)) (lf 7449468967) (lf 14295916691) (lf 140203773485231)) (node (node (lf 120407194837147) (lf 139653278580836) (lf 120407194837147) (lf 120407194837147)) (lf 279253416822489110) (lf 16846119067) (lf 16577650871))) (node (node (node (lf 9463472261) (lf 3277077) (lf 9463472261) (lf 9463472261)) (lf 8265006124671624773776) (lf 1153027620231119024) (lf 15772459235)) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (lf 819750800968704162) (lf 745549) (lf 1049465172316979368)) (node (node (lf 10256632915856673923090) (lf 105565330604086) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1369121227842846736) (lf 121510330671253) (lf 17248886993)) (node (lf 88521223348365) (lf 9076653869361651826838) (lf 139103053717661) (lf 68727664902204))) (node (node (node (lf 40133852274697) (lf 3260709) (lf 40133852274697) (lf 40133852274697)) (lf 29139809902627) (lf 117111747322053) (lf 468429893160960036)) (node (node (lf 1220629) (lf 85772107743256) (lf 1220629) (lf 1220629)) (lf 97318121824393) (lf 14832738501) (lf 1639370194860933196)) (node (node (lf 13745439023113) (lf 2064508) (lf 13745439023113) (lf 13745439023113)) (lf 11879653521) (lf 9076798002144061571270) (lf 1007667)) (node (lf 6375858207) (lf 864792845361676440) (lf 52232909938719) (lf 572024230804963390))) (node (node (node (lf 900812294115631236) (lf 3309875) (lf 900812294115631236) (lf 900812294115631236)) (lf 12148088997) (lf 179227241136199) (lf 4353900032388126785574)) (node (node (lf 46732801122309) (lf 105563585773596) (lf 46732801122309) (lf 46732801122309)) (lf 11476967565) (lf 14027432081) (lf 15906676941)) (node (node (lf 88520954912905) (lf 117661971955796) (lf 88520954912905) (lf 88520954912905)) (lf 33538661720085) (lf 1008925627905638600) (lf 2023543)) (node (lf 35736342749209) (lf 69823216672799) (lf 1144037465621446814) (lf 141304358772929)))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1204357) (lf 1204357)) (lf 123708011454623) (lf 35738221944865) (lf 9445746397716005191888)) (node (node (lf 3288604689) (lf 3293515) (lf 3288604689) (lf 3288604689)) (lf 10846928735012546469922) (lf 119311039013061) (lf 57731139051561)) (node (node (lf 6641530511650192507012) (lf 139649252048936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819243183) (lf 1744981) (lf 17248936173)) (node (lf 119857371898002) (lf 531458844581478422) (lf 123709890977949) (lf 8389615707))) (node (node (node (lf 10000375941) (lf 3277079) (lf 10000375941) (lf 10000375941)) (lf 3422855203) (lf 1153027619828400288) (lf 15772442787)) (node (node (lf 1812127763) (lf 3244397) (lf 1812127763) (lf 1812127763)) (lf 1035927981531652258) (lf 1794253) (lf 7449960547)) (node (node (lf 118207768879251) (lf 123157516910646) (lf 118207768879251) (lf 118207768879251)) (lf 1450159) (lf 990909030104334484) (lf 1153052362330144976)) (node (lf 990879889489084564) (lf 101717107974297) (lf 9298167940976811344028) (lf 141304224768221))) (node (node (node (lf 9740205143287027277828) (lf 3227943) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 55528894308389) (lf 125907571875973) (lf 1062977070778040484)) (node (node (lf 29139004465171) (lf 1245208) (lf 29139004465171) (lf 29139004465171)) (lf 6789194545579406164104) (lf 14832738445) (lf 1941739)) (node (node (lf 17593863946260) (lf 117660629778496) (lf 17593863946260) (lf 17593863946260)) (lf 3557187619) (lf 9076798002144061472918) (lf 549504032302579762)) (node (lf 12819112095) (lf 68723570810909) (lf 12913288357382577635358) (lf 140203773386943))) (node (node (node (lf 10537246853) (lf 3277117) (lf 10537246853) (lf 10537246853)) (lf 125906229469349) (lf 15436792007) (lf 131407143297191)) (node (node (lf 86321931657363) (lf 123155772080156) (lf 86321931657363) (lf 86321931657363)) (lf 129754184630436) (lf 15101206673) (lf 69826438324271)) (node (node (lf 119309428072601) (lf 139652204838996) (lf 119309428072601) (lf 119309428072601)) (lf 32988905898004) (lf 1008925627771322520) (lf 974903)) (node (lf 35736342732825) (lf 106115691372719) (lf 6510329936) (lf 17248821441)))) (node (node (node (node (lf 1089541) (lf 3211535) (lf 1089541) (lf 1089541)) (lf 106113677893777) (lf 35738154827808) (lf 9445746396616225063072)) (node (node (lf 14026940557) (lf 3244369) (lf 14026940557) (lf 14026940557)) (lf 100616656707747) (lf 119311039013001) (lf 128108608659625)) (node (node (lf 17044108140563) (lf 109963242962996) (lf 17044108140563) (lf 17044108140563)) (lf 16040452267) (lf 46734747664404) (lf 16040927441)) (node (lf 144131132739452940) (lf 105015642841255) (lf 123709890928845) (lf 16980599019))) (node (node (node (lf 13221666949) (lf 3326235) (lf 13221666949) (lf 13221666949)) (lf 11208532131) (lf 55531042054213) (lf 59930162520133)) (node (node (lf 10134659219) (lf 3244399) (lf 10134659219) (lf 10134659219)) (lf 26940786663433) (lf 1679437) (lf 16846266603)) (node (node (lf 100615985488019) (lf 139650191573046) (lf 100615985488019) (lf 100615985488019)) (lf 12953460905) (lf 47834326425623) (lf 1153052362061512880)) (node (lf 1302559) (lf 106115288703145) (lf 1826911) (lf 139105000063196))) (node (node (node (lf 110511187370117) (lf 3309867) (lf 110511187370117) (lf 110511187370117)) (lf 10773348921001831055364) (lf 1026937276964864197) (lf 1062977070777794724)) (node (node (lf 29139004497941) (lf 117657945423896) (lf 29139004497941) (lf 29139004497941)) (lf 8560118009301034123400) (lf 53331750395977) (lf 16980484325)) (node (node (lf 88520954929301) (lf 138551351017536) (lf 88520954929301) (lf 88520954929301)) (lf 11289650596080848748562) (lf 119311441764505) (lf 2023603)) (node (lf 14966579355) (lf 1423205656064065564) (lf 140202833862871) (lf 9445881521099197104318))) (node (node (node (lf 385041) (lf 3350935) (lf 385041) (lf 385041)) (lf 15369281669) (lf 44535120453641) (lf 9076843046387410583718)) (node (node (lf 117108525670547) (lf 139648446742556) (lf 117108525670547) (lf 117108525670547)) (lf 129754184581260) (lf 6107603027) (lf 16040943847)) (node (node (lf 7969822190145161576596) (lf 138552827412566) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101167217918100) (lf 14967087323) (lf 7986798679)) (node (lf 53330676293661) (lf 140200686117023) (lf 123710025212113) (lf 3195139)))) (node (node (node (node (lf 2483134469) (lf 3326223) (lf 2483134469) (lf 2483134469)) (lf 123705863905425) (lf 141300197744817) (lf 6778806307)) (node (node (lf 11879587985) (lf 3162463) (lf 11879587985) (lf 11879587985)) (lf 127005875314855) (lf 8560226109437932765320) (lf 15638241481)) (node (node (lf 47830836387863) (lf 126455917625396) (lf 47830836387863) (lf 47830836387863)) (lf 8781505959783715651750) (lf 121510330785941) (lf 16040730801)) (node (lf 88521223397517) (lf 7010591510958326464662) (lf 123709890863261) (lf 1144052860663447770))) (node (node (node (lf 22541666164741) (lf 3293473) (lf 22541666164741) (lf 22541666164741)) (lf 12013854883) (lf 55531042021381) (lf 57731139018789)) (node (node (lf 12013723795) (lf 3342703) (lf 12013723795) (lf 12013723795)) (lf 468400752277372936) (lf 14027432133) (lf 9224444023324234498218)) (node (node (lf 963857191877664914) (lf 1753174) (lf 963857191877664914) (lf 963857191877664914)) (lf 1581233) (lf 531472590289027094) (lf 974931)) (node (lf 2080595991) (lf 864792845495992488) (lf 69825498701911) (lf 69827243663423))) (node (node (node (lf 110512261177481) (lf 3244337) (lf 110512261177481) (lf 110512261177481)) (lf 125905424130211) (lf 1630279) (lf 61029808365607)) (node (node (lf 46732801155093) (lf 92369446043676) (lf 46732801155093) (lf 46732801155093)) (lf 11745452195) (lf 123709085556937) (lf 2072813)) (node (node (lf 88520954929289) (lf 125357748158536) (lf 88520954929289) (lf 88520954929289)) (lf 12282388643) (lf 123709622493385) (lf 1859795)) (node (lf 8191210140627843104918) (lf 69823350956087) (lf 122610245099679) (lf 141304359002337))) (node (node (node (lf 1433745) (lf 3162439) (lf 1433745) (lf 1433745)) (lf 30239321546787) (lf 468414498119122952) (lf 7047274597)) (node (node (lf 117108525703317) (lf 105564391079976) (lf 117108525703317) (lf 117108525703317)) (lf 7449485359) (lf 6107586579) (lf 16040911023)) (node (node (lf 1269787) (lf 138553498501216) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 14967070931) (lf 17114783959)) (node (lf 53330676293649) (lf 1144019871287656622) (lf 123710025113761) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 286725) (lf 286725)) (lf 123705863954589) (lf 35738356260913) (lf 141302345474209)) (node (node (lf 2214731785) (lf 3195211) (lf 2214731785) (lf 2214731785)) (lf 30239724199971) (lf 114912455614601) (lf 57731273269289)) (node (node (lf 117108525670533) (lf 125355600674856) (lf 117108525670533) (lf 117108525670533)) (lf 7449600047) (lf 14698602707) (lf 140203773452463)) (node (node (lf 120407060603027) (lf 138553901154406) (lf 120407060603027) (lf 120407060603027)) (lf 531458844581576742) (lf 9224371956933029675162) (lf 2056315))) (node (node (node (lf 10000343173) (lf 3162391) (lf 10000343173) (lf 10000343173)) (lf 8265006124671624741008) (lf 1153027620231119008) (lf 15369789603)) (node (node (lf 1543675923) (lf 3342687) (lf 1543675923) (lf 1543675923)) (lf 1035923583082487970) (lf 876621) (lf 1925227)) (node (node (lf 10256777031044749778962) (lf 109963377180726) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1369129474381430800) (lf 990910679573217476) (lf 17248886961)) (node (lf 121506840682637) (lf 9076653868811560468630) (lf 139103053652125) (lf 8389607484))) (node (node (node (lf 40134926016521) (lf 3309861) (lf 40134926016521) (lf 40134926016521)) (lf 55528088969251) (lf 125907840344261) (lf 486445941139210276)) (node (node (lf 15944596496403) (lf 92369177608216) (lf 15944596496403) (lf 15944596496403)) (lf 101716168335497) (lf 15906480325) (lf 1639378441399517260)) (node (node (lf 18143619768329) (lf 2080894) (lf 18143619768329) (lf 18143619768329)) (lf 12953460881) (lf 8191327264458147414166) (lf 811091)) (node (lf 3468267126628559306774) (lf 35738221977629) (lf 69825364418591) (lf 572024230268092478))) (node (node (node (lf 1207006482650996740) (lf 3178813) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 11342749829) (lf 127008023060679) (lf 4353927054535982366758)) (node (node (lf 83417800140907063963435012) (lf 109961632350236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879620749) (lf 15101206729) (lf 16980484301)) (node (node (lf 119307280490633) (lf 125358553464916) (lf 119307280490633) (lf 119307280490633)) (lf 32988906012708) (lf 1008925627905638552) (lf 1040503)) (node (lf 53328528793625) (lf 11732417495893667069982) (lf 1144036915530088606) (lf 17249050849)))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 1335429) (lf 1335429)) (lf 88521223381137) (lf 35738289143856) (lf 9445746397716005191840)) (node (node (lf 5436088337) (lf 3342667) (lf 5436088337) (lf 5436088337)) (lf 10847144907794660253730) (lf 114912455598217) (lf 7047028777)) (node (node (lf 7822122132367603810436) (lf 100067638165556) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040468655) (lf 46734814781461) (lf 16040960209)) (node (lf 1286173) (lf 4353710854812276670486) (lf 139103053766869) (lf 8523833451))) (node (node (node (lf 11074117765) (lf 3326231) (lf 11074117765) (lf 11074117765)) (lf 3422871587) (lf 1613893) (lf 1053968771944571042)) (node (node (lf 3422740499) (lf 3260781) (lf 3422740499) (lf 3422740499)) (lf 1384489) (lf 1925325) (lf 4501501009324950700074)) (node (node (lf 100615985504407) (lf 125356540198966) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783081) (lf 990910679573102740) (lf 1153052362330144944)) (node (lf 990879889489084556) (lf 106115288719529) (lf 9298167940976811278492) (lf 1153060609606910172))) (node (node (node (lf 9740205152083120300036) (lf 3309863) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 55528088969221) (lf 125908377247941) (lf 8707908163813707907236)) (node (node (lf 46731190509587) (lf 105563317338136) (lf 46731190509587) (lf 46731190509587)) (lf 8560118009301034123428) (lf 15906480269) (lf 139104127639781)) (node (node (lf 13745371906056) (lf 123158187999296) (lf 13745371906056) (lf 13745371906056)) (lf 3557187603) (lf 9076798001593970114710) (lf 2056439)) (node (lf 14966595743) (lf 1423172670715232284) (lf 123710025195735) (lf 9445881521099734106334))) (node (node (node (lf 112710479093893) (lf 3309885) (lf 112710479093893) (lf 112710479093893)) (lf 125905424130181) (lf 1646665) (lf 9076870068535266394310)) (node (node (lf 99516071190675) (lf 125354795368476) (lf 99516071190675) (lf 99516071190675)) (lf 1062946280492531852) (lf 1008921229187940496) (lf 69826438291503)) (node (node (lf 119309428007049) (lf 123159664394326) (lf 119309428007049) (lf 119309428007049)) (lf 101716973740197) (lf 1794139) (lf 8523800679)) (node (lf 53328528777241) (lf 106115691372703) (lf 6510329888) (lf 1157564759124213952)))) (node (node (node (node (lf 1409359877) (lf 3244303) (lf 1409359877) (lf 1409359877)) (lf 123705863938193) (lf 106115691389105) (lf 1859683)) (node (node (lf 10805715081) (lf 3342673) (lf 10805715081) (lf 10805715081)) (lf 127004935774371) (lf 128107668906121) (lf 15638257865)) (node (node (lf 30238247673875) (lf 116560312827956) (lf 30238247673875) (lf 30238247673875)) (lf 12819226791) (lf 5704810516) (lf 16040927409)) (node (lf 270233571774644236) (lf 100617327796375) (lf 139103322218709) (lf 16980599003))) (node (node (node (lf 13221798021) (lf 3178785) (lf 13221798021) (lf 13221798021)) (lf 11476967587) (lf 46734143692805) (lf 59930162520101)) (node (node (lf 10403094675) (lf 3260783) (lf 10403094675) (lf 10403094675)) (lf 26940786647049) (lf 5436448837) (lf 15906726059)) (node (node (lf 118209782145171) (lf 1572928) (lf 118209782145171) (lf 118209782145171)) (lf 11879653521) (lf 52232641372183) (lf 1153051262549885104)) (node (lf 2214846487) (lf 106115288703129) (lf 53332690034775) (lf 140754468831452))) (node (node (node (lf 110512261111941) (lf 3326251) (lf 110512261111941) (lf 110512261111941)) (lf 10773348927598900822020) (lf 954875284611965060) (lf 1892455)) (node (node (lf 46731190542357) (lf 125354526933016) (lf 46731190542357) (lf 46731190542357)) (lf 8560118009301034107016) (lf 53331750395921) (lf 15906676941)) (node (node (lf 84122774184073) (lf 139650862661696) (lf 84122774184073) (lf 84122774184073)) (lf 12282405043) (lf 123709622509769) (lf 2056419)) (node (lf 12819095703) (lf 1564735) (lf 123710025162911) (lf 9445881518900173848766))) (node (node (node (lf 385055) (lf 3178821) (lf 385055) (lf 385055)) (lf 125906229436549) (lf 44535120437257) (lf 9076870068535266164902)) (node (node (lf 117110136283283) (lf 98967321215016) (lf 117110136283283) (lf 117110136283283)) (lf 1433647) (lf 5704933395) (lf 17114718443)) (node (node (lf 7969822186296669536392) (lf 139652339056726) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 828761849185206420) (lf 14832853203) (lf 7986798647)) (node (lf 35736342700049) (lf 140200551833775) (lf 123710025212065) (lf 3227907)))) (node (node (node (node (lf 2483200005) (lf 3178773) (lf 2483200005) (lf 2483200005)) (lf 123708011454617) (lf 141300197744801) (lf 7181492323)) (node (node (lf 14027071633) (lf 3211615) (lf 14027071633) (lf 14027071633)) (lf 100617059360931) (lf 8560262138234951729288) (lf 15638241449)) (node (node (lf 47832447000599) (lf 138550545711156) (lf 47832447000599) (lf 47832447000599)) (lf 1450033) (lf 121510599237829) (lf 17248919785)) (node (lf 121506840682651) (lf 9076653869361651925158) (lf 139103322218653) (lf 2072701))) (node (node (node (lf 40133852209157) (lf 3326241) (lf 40133852209157) (lf 40133852209157)) (lf 15235080355) (lf 11953868503918762827780) (lf 59930162274341)) (node (node (lf 12013756563) (lf 3252619) (lf 12013756563) (lf 12013756563)) (lf 468400752277356552) (lf 14832771277) (lf 1941613)) (node (node (lf 963870386419851410) (lf 1835104) (lf 963870386419851410) (lf 963870386419851410)) (lf 1450129) (lf 531476438915268630) (lf 974899)) (node (lf 6375596059) (lf 864792845495992472) (lf 53332690001951) (lf 69826438225983))) (node (node (node (lf 110512261243017) (lf 3260721) (lf 110512261243017) (lf 110512261243017)) (lf 12148056227) (lf 56630687899719) (lf 61029808136231)) (node (node (lf 29139004465157) (lf 98966515908636) (lf 29139004465157) (lf 29139004465157)) (lf 15772016811) (lf 14027432137) (lf 1941709)) (node (node (lf 119307817394327) (lf 126457259802696) (lf 119307817394327) (lf 119307817394327)) (lf 12282388627) (lf 123709622493337) (lf 1859763)) (node (lf 1318945) (lf 69823350956079) (lf 140202699579551) (lf 141304359002305))) (node (node (node (lf 1433759) (lf 3211591) (lf 1433759) (lf 1433759)) (lf 56627600613411) (lf 468418346611163144) (lf 57731273498697)) (node (node (lf 99516071190661) (lf 109962437656616) (lf 99516071190661) (lf 99516071190661)) (lf 4228243499) (lf 12470404365078758055954) (lf 17114718383)) (node (node (lf 1270064574955225115) (lf 139653010145376) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 34638307680279) (lf 16846151899) (lf 17114783927)) (node (lf 87045020344130017658339344) (lf 1144019871287656606) (lf 123709890961617) (lf 3293443))))) (node (node (node (node (node (lf 286739) (lf 3227913) (lf 286739) (lf 286739)) (lf 106113677910169) (lf 35738356260897) (lf 123709622460577)) (node (node (lf 3288473609) (lf 3244363) (lf 3288473609) (lf 3288473609)) (lf 56628540137507) (lf 119310502125705) (lf 7047258185)) (node (node (lf 117110136348821) (lf 126455112319016) (lf 117110136348821) (lf 117110136348821)) (lf 11879702699) (lf 14430134419) (lf 1144045712696983726)) (node (node (lf 86871888846994) (lf 139653412798566) (lf 86871888846994) (lf 86871888846994)) (lf 531458844581576726) (lf 123709890978005) (lf 8523849851))) (node (node (node (lf 11074084997) (lf 3211543) (lf 11074084997) (lf 11074084997)) (lf 1335331) (lf 1153027620231053472) (lf 15772475619)) (node (node (lf 1812111379) (lf 3178861) (lf 1812111379) (lf 1812111379)) (lf 1035927981128999074) (lf 876635) (lf 7449976939)) (node (node (lf 10256777044239291965458) (lf 116560447045686) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11879702697) (lf 990910679573217428) (lf 15638077617)) (node (lf 121506572181645) (lf 106115288719541) (lf 9298167940976811344076) (lf 8389492796))) (node (node (node (lf 40134926082057) (lf 3326245) (lf 40134926082057) (lf 40134926082057)) (lf 55528894275619) (lf 125908377215173) (lf 130307497435301)) (node (node (lf 29138736029715) (lf 98966247473176) (lf 29138736029715) (lf 29138736029715)) (lf 97318121808009) (lf 13758931085) (lf 15906726117)) (node (node (lf 18143619751945) (lf 109964048269376) (lf 18143619751945) (lf 18143619751945)) (lf 1466419) (lf 9076798002144061571222) (lf 811059)) (node (lf 10805829787) (lf 68723839311925) (lf 12913153249393756520478) (lf 572022031244836926))) (node (node (node (lf 10537279629) (lf 3195197) (lf 10537279629) (lf 10537279629)) (lf 15369314469) (lf 14362935495) (lf 128108608643239)) (node (node (lf 83418980732527781374738436) (lf 116558702215196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 15906152589) (lf 123709085524113) (lf 1957999)) (node (node (lf 119309428007061) (lf 126458065109076) (lf 119309428007061) (lf 119309428007061)) (lf 32988906012692) (lf 977398781112287384) (lf 974951)) (node (lf 53330676293663) (lf 11732696719620923834398) (lf 1843297) (lf 17249050817)))) (node (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (lf 106113677893785) (lf 35738289143840) (lf 9445746397716005126304)) (node (node (lf 5436219409) (lf 3178833) (lf 5436219409) (lf 5436219409)) (lf 10847144912193109418018) (lf 128107668906181) (lf 15638257893)) (node (node (lf 7822230218758660702340) (lf 1474612) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11745452199) (lf 5704925252) (lf 16040960177)) (node (lf 33537319477275) (lf 105015777091763) (lf 121510733455517) (lf 8523833435))) (node (node (node (lf 13221601413) (lf 3195163) (lf 13221601413) (lf 13221601413)) (lf 3422904355) (lf 46734412161093) (lf 1876069)) (node (node (lf 5570224147) (lf 3309933) (lf 5570224147) (lf 5570224147)) (lf 26940786663461) (lf 1925339) (lf 16040960235)) (node (node (lf 118208171548823) (lf 126456051843126) (lf 118208171548823) (lf 118208171548823)) (lf 11879702697) (lf 1761367) (lf 1071986469257216176)) (node (lf 990878240020267148) (lf 106115288719513) (lf 9298154428528259072156) (lf 140754468946156))) (node (node (node (lf 92918464454789) (lf 3326247) (lf 92918464454789) (lf 92918464454789)) (lf 55528894275589) (lf 117111747289221) (lf 1044961022799544484)) (node (node (lf 46732801122323) (lf 109961363914776) (lf 46732801122323) (lf 46732801122323)) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 15906726117)) (node (node (lf 17593863946248) (lf 125357211287616) (lf 17593863946248) (lf 17593863946248)) (lf 3691405347) (lf 123709622509781) (lf 2023651)) (node (lf 10671579287) (lf 1423205656265465908) (lf 140202833862875) (lf 9445881521099734106302))) (node (node (node (lf 13758603405) (lf 3326269) (lf 13758603405) (lf 13758603405)) (lf 12148056197) (lf 44535120453701) (lf 9076870068535266394278)) (node (node (lf 117108257235091) (lf 126454307012636) (lf 117108257235091) (lf 117108257235091)) (lf 129754184630412) (lf 1728595) (lf 1648378493627318318)) (node (node (lf 6789122479188201341064) (lf 125358687682646) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973625493) (lf 6376087579) (lf 8523800663)) (node (lf 35736342732817) (lf 140200686117047) (lf 53332622835744) (lf 3162371)))) (node (node (node (node (lf 2483101701) (lf 3260687) (lf 2483101701) (lf 2483101701)) (lf 123708011454621) (lf 106115691389089) (lf 6913040483)) (node (node (lf 11879456905) (lf 3227987) (lf 11879456905) (lf 11879456905)) (lf 100617059377319) (lf 8560262142083443769540) (lf 15638257833)) (node (node (lf 47830433718291) (lf 117659824472116) (lf 47830433718291) (lf 47830433718291)) (lf 16040452263) (lf 119311307530437) (lf 17248936145)) (node (lf 270231922305826828) (lf 105015642742935) (lf 123709890928797) (lf 17114816747))) (node (node (node (lf 7231862348606289805445) (lf 3211553) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15235063971) (lf 55530236715013) (lf 55531981545509)) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (lf 468400752277372964) (lf 7315529805) (lf 16040943843)) (node (node (lf 118209782210711) (lf 1638472) (lf 118209782210711) (lf 118209782210711)) (lf 1450153) (lf 531476438915366982) (lf 1007735)) (node (lf 4228128799) (lf 101716973658265) (lf 69825498701915) (lf 2089087))) (node (node (node (lf 92919001391241) (lf 3178801) (lf 92919001391241) (lf 92919001391241)) (lf 11342749859) (lf 1026932878649892996) (lf 61029942616135)) (node (node (lf 29138736029701) (lf 138548666662936) (lf 29138736029701) (lf 29138736029701)) (lf 1400875) (lf 53331750363153) (lf 1941733)) (node (node (lf 101715094462613) (lf 116561655005256) (lf 101715094462613) (lf 101715094462613)) (lf 12148170915) (lf 123709622509721) (lf 2056403)) (node (lf 14966579351) (lf 35738356211759) (lf 140202833862815) (lf 9408965512754617893054))) (node (node (node (lf 148437157003280) (lf 3227973) (lf 148437157003280) (lf 148437157003280)) (lf 8412526037914533249156) (lf 468418346611163204) (lf 9076870067985174806694)) (node (node (lf 86321931657349) (lf 100066832859176) (lf 86321931657349) (lf 86321931657349)) (lf 3288719399) (lf 6107619411) (lf 16040943791)) (node (node (lf 7969822190145161576584) (lf 125359358771296) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 99517749035156) (lf 16846135515) (lf 7986667575)) (node (lf 53328528744465) (lf 140200551833759) (lf 123710025179345) (lf 3252619)))) (node (node (node (node (lf 4630683653) (lf 3195157) (lf 4630683653) (lf 4630683653)) (lf 123708011454609) (lf 141300197695649) (lf 6913024035)) (node (node (lf 14027202705) (lf 3244383) (lf 14027202705) (lf 14027202705)) (lf 127005875298467) (lf 8560262142083443769480) (lf 128108474212521)) (node (node (lf 47832446984211) (lf 139650057355316) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622121) (lf 121510599237781) (lf 15906709681)) (node (lf 86322065875085) (lf 9076653869361651925142) (lf 139103053717709) (lf 68727732019261))) (node (node (node (lf 40134925950981) (lf 3178789) (lf 40134925950981) (lf 40134925950981)) (lf 8338730055520019054755) (lf 11953940561512800755716) (lf 486445941139456068)) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (lf 97318121824421) (lf 15906513101) (lf 68726792478821)) (node (node (lf 1253401) (lf 1867876) (lf 1253401) (lf 1253401)) (lf 106114751733905) (lf 119311441748167) (lf 1007715)) (node (lf 4228112407) (lf 833265998702641304) (lf 69825498701855) (lf 572024230805094494))) (node (node (node (lf 756688309946753156) (lf 3309873) (lf 756688309946753156) (lf 756688309946753156)) (lf 15369281699) (lf 179226167279687) (lf 4353927054535982596166)) (node (node (lf 46731190509573) (lf 100066027552796) (lf 46731190509573) (lf 46731190509573)) (lf 15771984035) (lf 15101206733) (lf 139104127590605)) (node (node (lf 119307280507017) (lf 138551887888456) (lf 119307280507017) (lf 119307280507017)) (lf 1482805) (lf 119311307448473) (lf 1728691)) (node (lf 18144022470681) (lf 69823350956063) (lf 1008928926708973726) (lf 17249067233))) (node (node (node (lf 11678236816) (lf 3227975) (lf 11678236816) (lf 11678236816)) (lf 30239724216359) (lf 468418346611146760) (lf 57731273498665)) (node (node (lf 117108257235077) (lf 116559507521576) (lf 117108257235077) (lf 117108257235077)) (lf 7449468971) (lf 14430150867) (lf 140203773485287)) (node (node (lf 1270064574955216914) (lf 126459138850916) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 30239992635415) (lf 14967070875) (lf 16577781975)) (node (lf 87046200935750735069642768) (lf 1144019871287591070) (lf 141302345474265) (lf 3326211))))) (node (node (node (node (node (lf 141839281831940) (lf 3260681) (lf 141839281831940) (lf 141839281831940)) (lf 123705863954585) (lf 35738356162593) (lf 141302345441441)) (node (node (lf 5435957257) (lf 3260747) (lf 5435957257) (lf 5435957257)) (lf 56628540203047) (lf 128106595147913) (lf 7047258153)) (node (node (lf 117110136283269) (lf 138549740404776) (lf 117110136283269) (lf 117110136283269)) (lf 11879702695) (lf 981902380739747986) (lf 16040960233)) (node (node (lf 119857371906203) (lf 139654889193596) (lf 119857371906203) (lf 119857371906203)) (lf 531454995955236886) (lf 139103322218715) (lf 8389615723))) (node (node (node (lf 13221568645) (lf 3227927) (lf 13221568645) (lf 13221568645)) (lf 2617548835) (lf 9445602264933327044768) (lf 15504007331)) (node (node (lf 3422724115) (lf 3195245) (lf 3422724115) (lf 3422724115)) (lf 1035927981531660455) (lf 181426532859980) (lf 7315742819)) (node (node (lf 100615582834835) (lf 117659958689846) (lf 100615582834835) (lf 100615582834835)) (lf 12953460911) (lf 972894631594852500) (lf 17248690353)) (node (lf 720662262378037388) (lf 101717107974313) (lf 8265136760400524181660) (lf 141304224768237))) (node (node (node (lf 9740061028098951421956) (lf 3211559) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 29139809902597) (lf 117111478853765) (lf 1062977070778040516)) (node (node (lf 46730922074131) (lf 100065759117336) (lf 46730922074131) (lf 46730922074131)) (lf 101716168319113) (lf 15906611405) (lf 16980484331)) (node (node (lf 144128933447761928) (lf 116561118134336) (lf 144128933447761928) (lf 144128933447761928)) (lf 3691421747) (lf 9076770979996205891734) (lf 679987)) (node (lf 10805829783) (lf 68723839311901) (lf 12913288357932669026334) (lf 140204578693311))) (node (node (node (lf 112710479126669) (lf 3244349) (lf 112710479126669) (lf 112710479126669)) (lf 99517145063557) (lf 15436677319) (lf 128108608413863)) (node (node (lf 83418980840614172431630340) (lf 117658213859356) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 96768433094796) (lf 14027399313) (lf 69826438324327)) (node (node (lf 101715631349897) (lf 138552693194836) (lf 101715631349897) (lf 101715631349897)) (lf 29140413874196) (lf 1008925627905540248) (lf 974935)) (node (lf 18143888220177) (lf 11732696719070564040734) (lf 53332689952801) (lf 141304224555201)))) (node (node (node (node (lf 10872832132) (lf 3162383) (lf 10872832132) (lf 10872832132)) (lf 123705863938201) (lf 35738289045536) (lf 9445746397715736690848)) (node (node (lf 10805715085) (lf 3211601) (lf 10805715085) (lf 10805715085)) (lf 96218610196643) (lf 128106595131529) (lf 128108608659657)) (node (node (lf 1237015) (lf 105565196386356) (lf 1237015) (lf 1237015)) (lf 12819226795) (lf 5704925204) (lf 17248936169)) (node (lf 33537319477269) (lf 105015777091751) (lf 139103053766813) (lf 17114833147))) (node (node (node (lf 11074183301) (lf 3277083) (lf 11074183301) (lf 11074183301)) (lf 3615787041520735256611) (lf 55530505183301) (lf 59930430972003)) (node (node (lf 3025491222364862709779) (lf 3211631) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 22542605918217) (lf 15705260236) (lf 15906726115)) (node (node (lf 118209782161559) (lf 138550679928886) (lf 118209782161559) (lf 118209782161559)) (lf 12953460911) (lf 52232641470487) (lf 1153052362329948336)) (node (lf 990879889489035404) (lf 101717107875993) (lf 9298167940976408625308) (lf 140754468946140))) (node (node (node (lf 92919001325701) (lf 3195179) (lf 92919001325701) (lf 92919001325701)) (lf 10773132748219717271556) (lf 125908377182341) (lf 1062975421309026468)) (node (node (lf 15944596496389) (lf 116558433779736) (lf 15944596496389) (lf 15944596496389)) (lf 8560118005452542083208) (lf 1712209) (lf 16980484331)) (node (node (lf 17593863929864) (lf 126456722931776) (lf 17593863929864) (lf 17593863929864)) (lf 3691405331) (lf 119311441764553) (lf 2023635)) (node (lf 12819095707) (lf 1423205656265465884) (lf 123710025195679) (lf 9445881521099733975230))) (node (node (node (lf 918820095555379332) (lf 3277119) (lf 918820095555379332) (lf 918820095555379332)) (lf 15369412773) (lf 40136939708425) (lf 8781695141208057757862)) (node (node (lf 99516339626131) (lf 138548935098396) (lf 99516339626131) (lf 99516339626131)) (lf 129753781928076) (lf 5839167571) (lf 1648386740300103726)) (node (node (lf 7969714099905612644488) (lf 126458199326806) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101167217918116) (lf 549490837693284378) (lf 8523800631)) (node (lf 53328528777233) (lf 140200686117039) (lf 6510215200) (lf 3187075)))) (node (node (node (node (lf 4630585349) (lf 3293455) (lf 4630585349) (lf 4630585349)) (lf 106113677861009) (lf 141300197744825) (lf 7181475939)) (node (node (lf 14026940553) (lf 3277139) (lf 14026940553) (lf 14026940553)) (lf 127005338443943) (lf 7969930299079227113608) (lf 128108608430249)) (node (node (lf 30238650343447) (lf 125356405981236) (lf 30238650343447) (lf 30238650343447)) (lf 16040583343) (lf 121510330785989) (lf 17248936113)) (node (lf 270233571774595084) (lf 135802505322663) (lf 139103322218701) (lf 17114816731))) (node (node (node (lf 1122313) (lf 3277089) (lf 1122313) (lf 1122313)) (lf 11476983971) (lf 55531042086981) (lf 59930430971941)) (node (node (lf 10403111059) (lf 3309935) (lf 10403111059) (lf 10403111059)) (lf 468396903785332744) (lf 7315497029) (lf 16040943787)) (node (node (lf 819742003801809042) (lf 1736788) (lf 819742003801809042) (lf 819742003801809042)) (lf 12953460881) (lf 531476438915366934) (lf 974947)) (node (lf 6375612447) (lf 106115288604825) (lf 53332690034719) (lf 69827243663455))) (node (node (node (lf 110511187435657) (lf 3211569) (lf 110511187435657) (lf 110511187435657)) (lf 99517145063587) (lf 1026937276964839556) (lf 61029808365639)) (node (node (lf 46730922074117) (lf 139648178307096) (lf 46730922074117) (lf 46730922074117)) (lf 163834346455083) (lf 1513254010118275088) (lf 16980484301)) (node (node (lf 119307280507029) (lf 117661166649416) (lf 119307280507029) (lf 119307280507029)) (lf 12148170899) (lf 119311441666201) (lf 2056371)) (node (lf 14966841503) (lf 35738356211743) (lf 140202699612375) (lf 17249067261))) (node (node (node (lf 1302673) (lf 3342661) (lf 1302673) (lf 1302673)) (lf 1368103) (lf 360328107062231048) (lf 1908841)) (node (node (lf 99516339658901) (lf 1376296) (lf 99516339658901) (lf 99516339658901)) (lf 4228259887) (lf 5839151123) (lf 17114718439)) (node (node (lf 7969822190145161560200) (lf 126458870415456) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167217803412) (lf 14832853147) (lf 17114783975)) (node (lf 53330676293657) (lf 864796144030826654) (lf 123710025179297) (lf 3260675)))) (node (node (node (node (lf 4630814725) (lf 3227925) (lf 4630814725) (lf 4630814725)) (lf 7084274890716363292816) (lf 869299194036617376) (lf 15504023779)) (node (node (lf 7674638256168252833928) (lf 3277151) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 127005875364007) (lf 8560262142083443753096) (lf 15638012073)) (node (node (lf 47832447049751) (lf 1490998) (lf 47832447049751) (lf 47832447049751)) (lf 35737416572945) (lf 119311307415701) (lf 17248919761)) (node (lf 121506572230797) (lf 9076626847213796245654) (lf 121510330736797) (lf 8389607532))) (node (node (node (lf 22541666230281) (lf 3195173) (lf 22541666230281) (lf 22541666230281)) (lf 1351717) (lf 11953940565911115702276) (lf 486445941139456036)) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 92919941079177) (lf 14027432077) (lf 68726792429645)) (node (node (lf 18143619768341) (lf 1884262) (lf 18143619768341) (lf 18143619768341)) (lf 12953460905) (lf 122610110881991) (lf 1007699)) (node (lf 6375596055) (lf 864792845495894168) (lf 69825364451415) (lf 572024230805094462))) (node (node (node (lf 900803498022609028) (lf 3227955) (lf 900803498022609028) (lf 900803498022609028)) (lf 125906229436579) (lf 179227241021511) (lf 4353927054535982596134)) (node (node (lf 46732801187861) (lf 1277980) (lf 46732801187861) (lf 46732801187861)) (lf 128654538793122) (lf 123709085556881) (lf 16980484325)) (node (node (lf 119309428007063) (lf 139651399532616) (lf 119309428007063) (lf 119309428007063)) (lf 29140480991253) (lf 123709622395033) (lf 1126035161941164210)) (node (lf 35736342749213) (lf 69823216672815) (lf 1144037465621479582) (lf 17249067201))) (node (node (node (lf 1187857) (lf 3342663) (lf 1187857) (lf 1187857)) (lf 56628003282983) (lf 128106595147973) (lf 7047274569)) (node (node (lf 117110136316053) (lf 117659019165736) (lf 117110136316053) (lf 117110136316053)) (lf 4228243495) (lf 14698586323) (lf 131407411994799)) (node (node (lf 87421711769747) (lf 138553766936676) (lf 87421711769747) (lf 87421711769747)) (lf 34638307581975) (lf 14698569883) (lf 16577781943)) (node (lf 88521357631641) (lf 1144019320927797406) (lf 141302345474257) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2480019 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4c1ff4b8d89de143a5c5c26f06e92e26262864e970f09bc1b74b858d1a19225c1c0d316c92e06099839e96ff1da44984885910a129a5bec1e908192dee277850c96f3185431e4b778eaa1d2c5bac12f0a8d2dce13b82b496e307dc0a44b41816e2d025b7c0df16d52db632087430a212dae218851296d304bc1ce4b6787a60e6a5b2c1eb16c12d8e215851296c301140a74b5f8f1e250a5aec20d035d2d6e3b2898496a30c6c5a84b59847e0d9a5abc6910c912d5606c851096a703641b34b5183b610425a7c15905912d3634f873295fb2ae43c8875515f92d2e148839a910f112c32747f9894e1fe44434b4980da0bc25a3c2810cc12d163aa84410a9e148a5a1c30d046e0b7a5a0c1cd03112cfe022814a967b11243264b3b8e7a18fa58ccb1904d60b3c324864d0986009c22949f9840e27e259cc12f073e05c40ba802310c52cde097839e966b187c3be84630d1e19c24ecc77313b1277e210842907e2277a599c76d0f0a2afa598c67d05020ad2597c2810d060ada596caf30f5a130455c4b1d8b162c72595c4c70d6612ba594c07507ce2c9e40a88b510dd2c9613582ce9647072c590c09900f9039600380e50fda22f440d4b1f84e209740074b1d89fe14a258dc61f088a1a3c3264b1984d6113c3264b178ba2119258ac6c70de21ca2589c6f10c4a19aa588c5cb0a061502587c12b00f92c360ed840c96170cb403e4b098daa09943244b078d8a18843234b0581fa149a581c051088e126a580c7530f992bf64dc8afc95ff0fb43e64a878f1e2a1a57ec4410a450cbe1a1832f00f92206273807c86170264185807c8fdf1fbc44084a695f7185431f4af9917e1fc257bc4690d2e119257ac7850f412bce3d98af18f5e1b1c36b8ab695df118c54287590ce12bb60428083081d2bae35286a90c792ba60e8857d0bbd2b9e277853695cb11e4043847495c703643e2c3650e8e14423e1c7c50e6a1f0a570c73b0e821f0256fc6fb065a1cc253ec21b14f92b763a087a295b7176c03e4ad98ba601f256bc32b083e2b5618982d095a711143234ad18f020e72567c6230c912b3644184a695970d4c1b84ac98fb22b1e2e887790f9d218e1ac8a0e9047208c3f7886307a12b1607c8ac38b4213f429247ff9056129c3ff888a958326dc48f4abf8b721f0255ec7590a492aee26c861095731e4455bc793095d2ad62cd820f1567138c2af861094ff1f6453f4ab187de0fc403e4aaf85a208c41694aad85220e7a555c29500f92aa61e288d4954f0cd413282d2954b09641674aa38c3e191a550c3c306d12a7e12d8374953b09bc54b4a9b8eca1d9c482846311fd2a6612d836e952f1b443244a95866a1b643994a9387b21efa548c261066a0b4a547c08508212a3626184c10f552a2e14c82ce95131e3c3d54a878dee1f32542c4630efa151a541c6f90e592a0650c836e94ff1e3c5134a7b876229ea53ec7e7085129ee198826105a529e6222864c94ef0a441ac839e94eb0fb43bd87cc94e7185433c864094e30d4c1b74a69852a29a41f48a6f8ea20e82536c30914d7072403e4a6987d20e62533c32b052a0b42532c32b00f9169e3c985a694c709640074a6184ae0dba52fc35506dd297627f852494b7127424d84b908ad29663d687b30f2226e252bc7590c4628f42934a5589de1442529c6d50672138c3f4873294a30f1c3d24a4f8ef21512416c8bf105929361ab8a4b81d60dc2524c33104c20ec41644a478dbe1eb2522c2650d3a0b32521c55d01da05ca427c8bf109d29061da83b7121d28fe2718610947b03b40074a3b8a0202fa51cc94d043625d251bc8fb0d36256251ac3b3076a23e2519c33f0e6128c603a84a7102222fc44145ab895a16aa517c39b073e074c09c4a2d8856149a515c7590a2a1932514c5950a49289e3d687af144b1b3c4dc4a238b421eba510c5930a49287e27e8546943b0d5c0798370943707c42f54a1986ae285e1aa800e942b16e42f54a1383d21042508c5b10f79283e1ad800e941b13f42a24a0b8b421ec2504c1cf0b05281e2c18a05839e0fda501c2810cbd28062cc8589095d27fe27e854093fb1aec3d049fb81da140429249f9843201f24fbc68112b527d610b842893e70c6c389870d056a08fc32449f180ea012c40788bd100127be082837493db1dcc32f8745070d27ae04b82cc93d30ed41bb49e790fe206603a87ff10312796102821700f9278e032809e93c308dc15449df842201f24eec3390849276e104821d00f92766140838293af10ac28849d58daa09bc32449918ee626424e9c24906c5274617882ed04660b7a4e7c591095d27360fb840c939703dc1b849c989d218324e3c06505e127160f8840c93870ec421049c18d360d0416980970e651fd600380750fe222fc40847f3800e1fd43f949bf8db21eb24dec5030a9526ee1a383649373162c2ce84ae936f0d1c1b349b58b2e12ba4d9c4371363001c25387f3117622124d7c5930f5526b627483410e6126ae1db84289353037c1b249a780ea0c8440788bd10a9269617889a384c209bc35049a184c20dba4cfc7950f2e12ba4cec213040601f24cdc2150849266633c868712b60a6447d499784ae099c00749958d2a0a641684993926a24f449b84310a192646140865f0e8a0e0a4c7c775023614e24c6c11f0b760f5c4c5c5370e8e0e124c4c4450a45) (ReplayFast.packedGroup 6 0x131c4e84c83821e00dc0b74c7d8ed2247a1f2c3e5164f2c9c03a4815916a2052611c37f0a712ffe59a893e95af14cc330471b8b52069c2bb85a50956131c17689d1061a0c4433646ff8dfe1c6c01b8ad706720d7463e869f0d260ef462087df08412b5e5ff86ff0e3600dc1e98ad715622dfc48f88c91276250c1a38383070a03645e787850f7e26dc28981f50602089c00f8bbe95af0f4c5ff86ff0e361e6c28485a906720d741088059077a10a43ef8c688e372ffc37f879b0a1216a41ae833918462b5c64183bd0842107c0d1833918fa1c6c178823f176e321606c88c899071a7c63e4bfb8dee2c045fd4c7d9192247c06c89b70a1e144c11f873f08561e7c35d863b0ca224f263dc0c1034a2edc287823f0e7e0bc463ac6bb0f3d2b5e19c8ad707a62ac4634cb7f08d61aa4640869308c61df448f8943068e0e0c3c287bf04ee1b943394ad78d3e2b5a611c3390422278a56bc3d315622b5c5bfc76316fd2b5e464891f01b20d1c1c189b704ee08fc16646ff97fe2b5c02b805b18ea00dc3cd8509186a04f42358339084a1f7c37f86a91846310648f88f7128624fc3c28c170d020a043cf8b3b056e1aec49e823f06c21a6462085128d53247c4a18c6f12720d1c3c287bd09de1e7c3a486a918d12b5e2848bff15ae31f43cd85090b5230d419c89e318ea10943ef8c7b18461e6c2848c35067216a44f18c75027a10943ef86ff0f3614242d4891f11ee250c49f83470f0a1a04140879f16760e1c35d893d021e05bc07481a5163e0bc263ac13d0f3614241e98c751902308e3498c229903247c47b893f18ff0d1c4ec4c758a1231d263ec79b0a122ffc2d48c350672278c09e855718ea10943ef8c7b98f231ec33b8699123e2cec49e4c7b927624e463784ef16f617a429a842b099e116424c4c798ece1da44934c7595621e6c37f8c6d18df24ec4a18c638b7224e24f1c4e713c52b5e3cd8c350b520cfc34f83b705a62abc56b8c63083d31ae1a3838298c7098c00780e902da074c05b807d00ca069a5ffc50918c62ffc637835d077a31d410a8c7718d6302263bc3c911bd31d619c8c738fd210a2638c6db0e5d31be19c84e30fd21e6c09e8c350abe1bfc30785b1084a31b61e98c0512852ffe3f484e306721a7c39986c909c61a7c5ff4c6b81be03644604bff8e661aec5ff8c6698d313bc5bd87490a1e12dc31880e10d8210f443a88a898c7318c1a387e909c60ce462d8c6906ca0f246334c698fd2138c19c8c5b01be319e50088de98cb1a4c37b873098c71fa4271833918b6280446e8c6187922fd262fc4ef01be143a62ec1db084916b60c585ac98b71bcc364872e98b3037c4dd4c57868e274a62ac0d90a1d314e558807d064e1092628c0d91719313e01b849c989b118c2a04c4b8e5a19b4624c3290541311e1e48364988b09241b34c418856194259dc769068e310459d89b70a26143c31d8c438e7e1e7a620c7a5184218ec1b14b3b86c230fc59d850d0f3a18c43a44c3f8e86142c3204c3d8252151259cc3c91351192e132861f0c952b66097854492630e741cd812b1555235e34d86508dff1d843b187670ed22d6c46b897312621a4c61a85571846118c09786ff075a2ce42a48057053e2b6261dc7310e6630e62638c378d5a12ba61ac20d043616a2619c3d30dca1efa611c5570efa118c61885a5178715cc2b8854096b71d8c5ad46ff8abe1df42318b11186212745e184af0be2139437f8c230a9130c626084bb092928463be84630c3e19ac2a486e5142130be1e9810f074130b61f583e900f930ae215849493ef27dc345867f120927de4fb88fa98532ac42ea87d094cb0cf45324c2787e60fd403e4c25825e05d2611c12d00f91f4e02a809e8fa31f4c3a587d098431e8c60fc73f0a193076277853898372b741b145af8d32191a2d4c5af095216a2592c0531649306639d8364982f1e143d14c15821e1512609c61f17f5304619f8426981f043c2d88544981b0d04605c05905a1302656e8364980f13d42d98534980b1e143e04c0380ca082c0d74c01917a1fb40034875917621d25ffc3c90f492ff602d82d0900b22ec4024b3b8a1e1e943cf836116752fee3bb86f70cd529a61d58a6897f3151c2a485030bbd2fde198842082c3024c011816100bd2fd606f8bb506c92fce36c82f097e31684294852b09fa159a5f7c3b106ed2fb61e289529117222c2534beb81a20d925f4c6bb0f612f9e1a3838697cb16842924be3823605325f0ca1906e12f7e26a847a94d70e7c1ce831314d512162a284850a952f761cc82bf06e52f6e293875d06e92f663ac867497af0f4c1d14bd586e61d742934bd381a2053a5e8c0c1029d2f3e06c814e979b03d4074800e979713bc5e4c4310a212f1e02d849a978b186c30e89b09787118c588866b0c4a12ba5dccbb917831cfc2874bbf822e044c3fa4bbd849226da5ddc43116f12ee6289879f08561aec3274bb786ce2ed63a3850e976709244c04a2f852228ba5d8c11b0eea0e125d7c45b0cc12eb60f585ee9023204403a4bab8c2a19725d4c0ff06e12e9e0828370974b02cc0c44ba38a5203041b24ba181a20d9a5cec75517392e7e3aa852302ca14a25cec6110972148a5cdc1d103112e6626b8075111a22f44074b978dc62d225cac29907352e4e0f884109723003416f4b8f857a0ec421489c30392)) (q (ReplayFast.packedGroup 6 0x1940d581af018202cc5db810d047e29b602682c893c71da41a3838304ee336446480d919ad1c7e06081a88d5324cc35483ad083e30b403283e9034606ac1f58c0301d2062425689d10d7610a438f86d513c61f4c64c46a9926629b421287e90d51216e14082b68e03021c15d46a9926629b420f83b7084a068c66d86a91946247c47b8b3b127a1c0406080e901ea05940aa850f171a003c58f84ed12720ba452782d915b51c060d781a900da01a44cf8c4100fa33841748b1f030612bc31087010d711aa649d893314da10945bf81a3083e0edc66d813d1566247c47b8943195a03040d781a900da01a459d893d188201f4670885b05d21a2c3408b1f126a1aa449f80b7017a155c5424c41830205fc257800f163e284616e82e890b72dfc48f893314da107c1db88f7167624f40d1813d084a336c4a18cad018206bc034806d03521e14559885b08d61a64354855719c20ba458f80b702de284401b8c4099c30b6c16c8cdf895e060c007485b923e23dc59d893d182e32b41b080cd09d624d4652885b0df2337a59dc687167532b647b8bb70a1e09242778cad1279336e3ef8cda994701dc0328c0303560304074816502aa06242bf857d149e32065c6893898db1b9432f4ab380ca300c17880c1047e2eda536c933034632045368ab1194633843f48ab316fe0f4c48f894311ee24d41a387850d160e144ec8c6d0f7e24fc2d886e50c1618343958555099e1a3449c893d0a6610c423a4ce194da2ac466d4c9991ee24f449a82490d0e10c43214c81834624cc6518a6d156231a61e981a3128632dc35d8cd300da2dfc4a187850f7e1b9465b86bb123e32046348c9909d624f466fc68d0e59328e5368ab1076e10a46518cdd8fd224ea66dc6bb19b332dc4a14ca3876e2dfc1e985e5123e250c1a38785196e1aec1c1838518da1efc13b810f18de1b94669806d19ae03040b88557126a13ac6518cd50e59335e5db8513047e18ec1658cd58d3624f2669c1ab05da073c18783fe94db01e403b8065180606ac06080e9031212b44e886bb1885026604c8a6c99a3188c11e4ccf8ea619b2666c7450c7d332e099839c8fdb001c12887ed117a20f2664c74506cd310e621850e998f0cec194807c93c7015c4f148af85ba08f21fdc6e10d9a12ba1fcc3fb00f60fe2441c4a70dda220c45f88ae998b15a423387bd0b6215020d1c1a30a91330e3c08135073933063ab87ce98f7131c26482ec986b0f24604499b8eae0e6a0d1c1a3186a266c4994b2b825e150a4cdc33916561fa44cd4b2b8b1230b40328c7b119203645db823f05e22cac1734c7b985a019410a8589075a10a42fe8c7b034e2d040b845ff8e5617fc3964cb78f0a1e7a643c0d906c930d64998339034624cc3cd8509190e32dc660878511ee1e7c35d8cc3186a0eb420f4cc38f36142446480d9176e143c289823f049213b4277842b169224f449c85a50ca21e042b886990d1a119c2b48540998332f41088201128601f43bd87df0df61f344cf8cbf8976131c3974cbd884a32ee3ef8942997303646044cb78a121e6c1d5841f03b630d4108820100fa29a408788c9196b03640a44c87990e30b258bc0d9176d280636a86508dff13c43a4423984721d7a0d1ca0103461bfc58b854899671fa434d8bb9877a10a258bc9350316232463380d9176e144c11f8431127a18845dc4a01923e1bfc49a893303461bfc19c87690a9216646308c67068e1e6c2848c3518f632d41db8a010fc2267c4cd83d30706320413b87770c4a1bf43e58b170ce928063b4879b0a1230d42a48c6118ce1a8c4a18a01196532d620f842907a617f4645cc8b070932ce3c28347027a14243f4899b08520f4c1db8385070630143df88f7190206fc140827d0dca1bb439588b10d1a22ec4c98827196313bc2798122995f2edc2878247048213cc27889b09957170c2df8a3094031aec3cf873f0f0a14342188a010d9a2602653cc3f0a1932962778b7b0b7232a20d1cc7d03451c6e3ef86f70e55068e4998339034516a6311864e83471bfc49a891f194624f43cd85090b5224cc1ae871b119203645db850f0a2608fc39f842b0f3e1aec1788651034632941de841f07a61a346404ca591920364289842b176e08fc287873f0f3e1aec46b4c95992a01d238dc6ff126624d448f8ca3127a329447b879b0a1230d42d4813d194e1094655852d0d1631ec3ef86d51286305c65680cd06c2216c30f868d0efa1c6c264806908a6191a42dc8f7123e0d1c49f8c8107c20f7c42d4cad91ee247c1a38bb70a1e144c11f8247048213cc2158651000e1a343f8893f190222fc14083e1104a048c1c34cab927624e42778b7b19521f7c6374ca98bd211b429a4ca78dfe24d448f8ca3127a0d1c49983d3190e2ac46408383128631b430f82770f0a1efc63786e50efa1a343364ca58f36142461a8347076e099420f83d3070609dc34d82ca99471a1459d4ca18c3e1df433a4c9f818205ba64ec279045d326e372867490b70a041c38b2f056a010c0918323105222d442d4c9996761a1c34288fa992f01d40fd8c95901e22f44194c938daa09943284c918dca1caa37fc6ff1265152663088de8a87150c3a78548991f0f2460b483f917e20fa646c77d08c61522645c10f02e132263f78872990f1e6c28485a900f2084419b806518f6069c2bb85a50956) (ReplayFast.packedGroup 6 0x3041128279069a0e1c0a082b700d208fc6adcd5b001d35be121863e9adb0d4c1d2836e9a97078c5ccc1bd029108a64648d6b0452243406c8d530fc624ec0fb814f00722e641ed83dd1a4222f41b382411a6d2e660a780391aa6103c18e82b306ce22f45708d3d0ff508a64648d6b0452030406988df035e1b643d887910f2601b42574ab790ca0f42114c7630fc624ec0fb8b61126a08a43438681127a24fc36886cb0c3e34ac409cab70f6108a60fb8b61029e00e45b88d5304520c7436c87b10f221e4c25784b10bd617bc69e8b988453043c1ae840f07a60f641ed83dd1a42247c1a986d90f621d2c3c183a31a9609dc055881304520ad26a9c03f1aa535ae3eb89429ad3096c5a484ae9acf0ad400a82b89acb03bc6b1c101001d358615d8145081d357e02282b69abb18743304d5b86ae0dd26acc353074a0dc26abc4d70bdd35561ba837706a60efa6a9c1f3029d35463eb87e312f5353e25985129a9b00e40a7489f896e144a2e2cd2d102a227c5c685c49a971fec43e88151052352c09284ef0b7214d43a487bd0cae117a6a5c0051a6d352619182b49a8f09bc4ba4d458fca1f5c4a94d438dbe1ec26a0c89b0b8934fe18f81f3081d34f60f08d3b837e052269cc4f10b6a15ba46bc4ef09e6235c0924d37902234043f84d35836a06dc3e04d338486186461f8748993709dc64d4d3184da0dda146c849051934be26785ec9a5b13c42874417873e105c1d145af888616ba695c4430d1e191a365c7910d961ec2694c42908460fac1974d2784ee043c1d14d2589de345268bcd170a8d348e22c86e50cd534861ed83dd0ff5347e26b87ef1119347636e86cb095d346e087814a9a3310c423e4d17826a177c2a04d1581a6143a689c42b0c81344626a84d11a112afe3b68abe9a1f1fec43e845e9a1b1dcc140867d0c2a1982685c68908622db2684c5b50b7a28c2683c03f1a0b07d40a74d0380720ada057c4f3022602ba680c4f30a1d33fe37186cf095d33f6432881099f721c449c471f82f21c7a67cc075116e1bb267bc35701de0dc267ac5450a0612ba679c1af035603bc0c44cf188c619ac677c7590a8133b637184ae99d309f46744ceb8b6217aa674c279177d339e219851293cf279c2304ce58d7618fa671c7770dfa19aa670c7550a49336627487dd0c210b0e13b8387021e05bc1618170914720644514cd78dfa189435c4c9f868e229c1b2810f193d2c2e1998b0a99330cc41db841e98e70ce464c4c0d8a8615143be8466959b18843af48bf80ae139c04f48bd86920d2c3f948bb898e130c29448178b6a16e444587f9102e1ff430c8748916b1d5429348b38eba14a2455c8d9049223aa453c347070919be337874d0ce5228660087f3107a221435f825091331b2425748718eea31ca3fec8710ff921b6438886c90a721c4429484d90e22132422c871108920ee438883a906321c4418482b90e220aa404c8711011129e45084a680eb228403a40079142001a41cc8a110711fde45a87f6912f22d44594895916a22aa420c8b51081201e45a8806902722ec40944fb917613ea424c8bb1091209e45d8826903f22ec40f487d917621f2444c8bf15991fc645f87f090f322fc4534865917e219240ec8bf1039202e45f880a901f22f44074861917a226242fc8bd10f113ee44a84fa902f225c27d44a79112129a1a8c86106a1204e42f835080eb205c03a480f901e01d23fdc81300e9001e3fd80068fef1fdc00347fd8ffa001a498c3af126126363ba898c973b16445ce4aef8efa2bba581c69f1819192e348864a95f715745814aa78cf22bea54fc355153d2a6634d8aa694cf0eac5334a538d32294a4ccc685133127861aa8a988a930c344f0410d821a152266ac3ed0fbe109a669c6150cbd331649f8cbd8cfe24d2659c7350f4532be5e087a2995b1f842e8860a99471df4231866a98e713bc08d8536978f118c5e34af99052205640a807491af001c57c88248d531d8c4a1410d91ae24cc0d186a902192e961a58349048e1fca593c4f30e910f8e59383e28d531fa421283eb185a01944e481ab035e15f45d2410d91ae1aa449981a3021a1d8c559c94307da1f7c212410d9566043465e87b50a1223244a188f701b22edc2878cd90f0a144c11f824909da13bc35d842b096e24f449c8caf0ca21e0435286990d1a3312086c50906ba0fb46168cd900ca1aec0d581af05e202cc017810c95670eac20f83ed15652b6e08d838691af247c46b86a912660d7456d83bd18e52b6e46b86a91266068c56d893319331fa42124c698d7632da59dc11b12711fc63f8800695b714241ae8b3b15620fc41f78065035606bc0598189021a12b4005826315b52cee1e98c73082e2cea620c5b118092cee3b489430f0a1efc60285b10c1a138c372835d119224d406c8513196e10c435d893d19661caa4f1c05f0591235e354893306ba247c4f1841f077a232406c8bb70a1e144c11f873f08561e7c35d88d69567232406c8cd9176e144c35d823f0856235e31d88d71279278e0d189330d522cec66c86bb19a601946348b3b13c6105c5594b3b8a120d7455883f107de01940d581af018202cc5db8189021a08fc256800b15b70b7c1734ab38ed20f4c4a18cd90f0a1efc37286bb119203645db85130c76335439549e387a61da41a3838304ee14241ae89e31562))) (q (q (ReplayFast.packedGroup 6 0x30406980c71116237c3fe81af035208940328de102fe314a194c337138d044649b8dbb11920ca439f88530a1e05e4610801d0f121e1c25b888b018e1ff411280c101a6237c0d481af0fde22343c28943126637346e780651bc224f40bf807d05e60444518893b03c23662429cdbb02f21e921a8c4f30a210ca66dd87a302f3232449b8d331b7605e4194873f0f0a143c4a180c101a6031c06b88df035e06a446f840106ba01941e58c5310ce05fc3f982251bc10ca646489371b66247c3b48339084a0f4c19488df01a6079c2878513171a1d1c49c8daf070627645b6843304ee24fc49e8b3512690ca649b88c9080236cc48f8339084a0f4c3b4835d03160f2c43488950f3e0ca438f86c10ff20d4431684f11276264c6398d7d1882250a38fc6bf096e379c49e43518802062c1e58869112a1b0438f8dd1128603046c5432989461af45b14179919224dc6dd81790e7e1e1c3c4879d0a1e143406080c701ae373c49e8d6f136505e66dd8933078e237c46489371a66376449d8329127a380435e86bf0d76214c06080c701ae06bc0d4806d00ca05e41a88cdf1bc205fc03e8cc705b61bd4174872f047e138c61f89928653373c4eb8d64822320c446f8933119224dc6998da1123e0ca412d8d550182044411289d70ffa2db449e4111869e04440bd80ae8653359466f81af1aaa1b2419486f30f2a0b8c17084e30e56335c4d14da18ef636846b28cdf035e1bcc3ca8065184e1f324ebc25b001624dc36a862313aa193c4eb869908a613bc25484dd00da24e430685d319e533ee2d885d119f536863bd8da11392183461384dd133e1f3a6d0c77b06aa00342e885d51b4204e41f9829b0745376649983c711be23240fb85ef0f3e133c25a86bb1bb224f435e88530182031c06b81af035201b4032817906a2337c6f0817f00fa331c37a872e86a30d74112825b06a20efc1bb4e018f3e36ea6ffc42308520cdc5584dfd836606fc2f54dfb87a627726c5cd8b035d37e618082f9056937de12982b69beb0be44414c7398e60fbc5588da1139137ce3a186609b5b30046d64df18de61e543e54def910a18643f943298c1a316c1948da09a6736ec49b88c91a6624346f6cd39126637ae19c810c9a7303641e28c089a67232449b8dbb1a6634e43ef8de9982e250a6b8c37f057134e66b8840106ba1fa43ef893b12861d8c69c893d16c612dc6f3c51304de379a5b1c93d04de379c5b18d2d0c261d6c30f88ad06de24fc35283a51bd134e63ce86bd0d7e1c7c0698b8303d6079c6968d1f0bdd1c7e46f83cb10d21fe4696871f1a7137a632f8281123d379e06080d306ea237c1ab83551bc135c66b887a49b1b1f8449d4d7188020d743cf87350e7e143c06080d3018e035c6ac88df123e06bc6b887f310ce0f2a699cd8d1266232449b8dbb1a66379c3d18c210f0e1e2425b88ac9bcf373435e86bf182e1e8c61089430f121f74444893b111e07dc6cc4de5863a0f6c2054d339b1a24cc46489371b761e6c1e3879d11be376449e86bd0d7e214c06081af00ca01a402e8d33077e0ddc12d8de11bc70d5c1b84d33818206bc034806d08ae06a40bc8065126e035c063893d0d7624cc1ae8351044a090c30c8cdf1bc230fc320817f132610c4663807d05e61bd46f189430fd61d8c2718d330e5a08ac34982b5127e0c7c20186610f8211646f285bf092e154c49c4de5910a21f451885c308b9378e3ee877b0f2a309c49d87d503ee33aa1a8c3790ffa001c44583510ad613c4257850d0ade18c42d887490ec21d8c4a186f30f2a309c3ea48539aa6143c2898b6d0e8e1d0c27884f30c76222c42987fd044a35946f081af035205fc032807d05e628c416b81e1045e053c0a482b1037a103a6ecc933078e237c1378d55018237646b24d8d9b7636343d24dcb8fba24ea6c6cdbb126e24cc46483c711be372c49e8d6f0f3e1cf439f87870f1218f4287801d086e36326e5c6d504de35540808d650c4627546e5864e822307840884de19aca003c03481ae99bf35940d781a900d201b466f4ddf8efe189c14e866c9bbb0dbc1bb835706aa358a5b6c43904962db26edc2410fe122b636084a7115937663118b629baf28641ba4dd58112053a6e9c4f10a1937466968b8d1a0e2dac444888f1136135c2f785e903c617226e7c26f1aa91ba637487be9b9b0c7c0f984109b971c8c34c8b4908a537264ba87dd1301371e0f18117029937166b288e89b87011423d4dc1874a0d4c5c34dbf82820ada6b7c6191add2d8e35d8b630c9d36f630f868f0c91275e6aa864f0182275a6ddc22911ed36e61f68ac69b6f0f4c2064db58a061d7a114c229128136ce1d28d289b6321541914daf870633a41c24dad907a094a6d5c75706e936a61f683a50845369e0f987fa9a4f349c0a64da588ba19826d1c69908a536862ea85cd00fa01946794d9f8072092c15d4d9d80d200d26cdc1e10819366621b84311aad365e3468d958c3e27526c9c1eb0291364618082b89b1f01b42664d279a4e0ae26c6c0c7136104460638111029108a611489369b17019455848138d96204a6c4c2db05d108a61148af29b0f10ac3274d858da21eaa6c1c4dd0c19079e01f81e7029d360636e84ae9aff1d9c5734d7d89c618326bdc1f7082135e63b4890a9aef2d7c3d74229845235d63f289329ae70f841ef88109ae3) (ReplayFast.packedGroup 6 0x153c24881c7126e29ec086890c94a71ddc3ef899f15621f324dec7850b7226f40ed85ec948b0cfc3988cdb0e5926f655f83d3083e32641d588c91dba247a3f4c33f08021b9437886f90dee250c3c287bd0f7e16c41e989bd148a1fa43848c6f13a21df42318a53083e0ec4486810d126e153c4ff4a53883a023c03e8201038e31dc2a5890d0eba2682522c94318d21cca4dec5b10dee1be4378871509b6138c2738425095e31bc03e81c70efa118c4de448b990219dc529893f0d0223dc19f86d504ca2a0c50082e90d6e0c4438282df0fbe08dc399848b14892a0e19f86d504ca1cb450082e909160b3454c83ab0a91294e200861f0672294c36a89d512762b4c486893718ee04340ed8201042217bc03e84cf150533063f484e30e61324630f8b3518a6328a640c677126a3314342868b127a23dc584c61f16112bfe4ea8e10910319dc3428e2512791aae6328ef111010b5647b83c312660cc41a38a25126e034c70589b7047e091436c82e90a1e144c16a873f0e8613cc2788431086e18ec3fe888b126a1aac34f8c908617250451289370ef60fb457f8cc10f9e0c2c6d48425075a243419788c90bb603646404cc18ef62bfc1f687cf06160eac47b8cc11df225041d2890d075a232477eca25162e24da77dc5a3095d3be60e5830b074a243477d8c7699831dec57f830b074a243477e8ef912810c2e1f6877b08461084660830a9dfb0924523893c9df31dec57f83ed18ee27741008ef89df70fb419784251df3084477bc6fb00f9304e3468c129d4f3a9c3d04ef588c60462779c5d10fba1f2a778c6f70eee1f2c0eb87cc9ddf021c04185ec9ddb37cc29a4eeb8e5e1f4427485d500f930a622d85348e270d0c197871318512b8e2188ae29dd3076c0a74ee797de0dbc7478a189dcb0d1c1b14edd82363b72771c3350e553b8611383629dbf0f541eb89a69dbb1dbc29b853b19be1d1c22c86e5070e09dc32d8edb8cde24fa59dcb3b02993b661a38bb09daf116c29d4ed583ea0532769c27d04f21fd2768c23f0c993b2e3b9811b08b63b2a767c1f70bd53b366ec88109d970e1c3a385389d931d6c6b283749d8f1af412189b09d8b1dcc08d845b18393b0e0a58ec1818e035c3f84d719ae2053275fcdd9070d3af62598a309d770a0475cc3d90ede31aa759c3471d66102a75bc61f0c460aa275ac7890f453ace1c182ad06c522d645a899e9d630f4c0ed841e9d5f102c2088e1707aa07e45184ead863e07e42084eab83b605b2754c5bb0b6628c2753c73d0c793a9606883689d470da41b180d511793a8640887fb0fe222f406283649d3f33341b14cc1838e072c6604e6f985a39ba74ece7d0c793a6e2188cc89d3308fc1b44e9787b60f745184e95888e3a4e280800e974b0da45d283649d231a8c4d84c2f881a30bc0a64e8f804600bc1674e8d84c601a4745c2f11d130b9c35982de9d0f07ac2f54e85917a3482741c0c11c053a0605181209cff209c0904e7d8e7a1e7a73dc26d001d39e62dc85bb165139de3ac874d16e939d608781db02e92f5607f8bd4998333041ce4e7386b21dfc14e83a29ce308fc1ba4b018eee1bdc3ee8b010ce939be19784209cdb1ec43a986489593250c5af8ac89cd710c449e4e6987861032733c0fb001d39962d885ec9cc7150c2a38bf90eba075c6614e6188b6198a720ce410c8d39563c58e549cbf243472ec2491279396e27785349cb309dc14c891f0ede0f6457083829caf13f42914e558f1a28c255bcab71021394e08785429ca300dc18d82c89c9f18943af4e4d81fa149c01381729c97162c2924e498f1a1ef2723c447160939160688b649c870acc0a74e418066114a71fc45b0cb938f63fe88769c771e4c2c587ae9c7316e42f44e3783ee103a717c7b30f5a163c2d18e2e9c6b0cf42144e338b1e12ba664c0d9199138c62778509132526d63d687b30f261e444da4e2f8f2212ba716c0fd147938ae0798a59820e003a512ca59144a2bca714c7930f5d389e3dd85ec945f0d541d38a2e968f116c5a34e258da21eb459687530c8d388e2cb87b29c43187c3384e1f8eba149270ecc6f0bd5191629486450f61386e34d8a969c3315742934e1787ae38560f2840c9c270e1c1c187f7037a20a40914e11878a2432707c313062a1f32706c7f110f61172705c24d06cd38163b7834707b20e12664c24919923812704c45d1c0f21f44424e0584921902701c149181e17aa700c5850b9a182a45ac8b5098233826f6c039019e053a6f3c7410f7d378e1d68c2d07360e7414f8b0e9bc30d4c1d4839e82331e040978a1e822b046408a87f49bb30d341a787f0968f1a0c5a3874513b12d1e3b98b4689c30cec2708c709ba311146dd864c9b9f17444ff4dbb8eb2149a6d0c281057136663c28d9587b21dbc3e04d8b878a0f1c4868d3391be3774136825b001e348e6b28de299bf1db42dc87bc99af1db429a8d230f7931ce19c842898a70c541504c4184de28025b1c63d0e8614324ebc62313a9271e0f48b609347358c46e489581de0dd2429c1f50bdd1c7e277876d0b72143c29b813f0bd5044608886770d0e1a0449b88c9127a24fc6ca890d01b22edc289823f085628020bcc1f70bde143425984d6822336ec49b8111121a37b44644111919234cc6dd8179022224dc3d287a30e7e1e143c3878912863084287871f003a)) (q (ReplayFast.packedGroup 6 0x232442e8a53011a021423e847b0856116c49c89a90aa2149a529c62f0d0a1d9431a8a52901b18d4126824507860d941a588bd0fe2203442c8ac9085e2f24408806303be065a5e4c1ed0102065a564ca53011a021423e48138eca0f0c20681df03da18d43fd87f3117a2bfa31ac2f905ea197a1afc24911ee0934122823f126a0f0c49f881306362b2406480d106be001c3fb87f30fe223244258829179210340ef81f103da24ec408863505ea31ac34a891f05320ebc1654bc9927e23dc17b828b17921ddc3bf888112852f2617b83d3119224d4342831b047e2f2448f876907b20f5c1c389430ff6048c04680850a5a11f423286950c762fec3d287d712812f2614c83af07420e6c164812706b22e3e027800e95930f0c1b28345068e22f448f82990efe2b2446481e9029210340878bd695930d1c48f877f05320d141e18b8f075e0f4c1cf82c9081a04ac02a81df03da01f417987fa9027092447b881312822b241e1840b08220d941e981e9171e2322564c249049a09141e180c90f4a1af475a88a090270f0c3428b931276092447b824d048a18bc20881e903da232420583d3159224e440989370ab6164c5c7836501820324670852b0fe610ac690863d12861aec3ec87aa971f0d141a3891f05321dfc1d7839a959315544d483d307862c5449b85930a4a03045648e8506c92c561e180df151f10c43e249a989da13f449b80df179118d63b087670ed21d8c49c891f1286155414c83af025e17441cf875d149d18be1e187450c3226a431789350d0a2cd41b283630192034406d86350fe2200c23e804703da2a3a317c615127e0f0c3178697166a23da317c62f1282185449f874507862c5449d81f1166a23dc1e1840d08220d941b183d30636034411f88c900b60b4c1d7891f07b2250c543c7d70eee2a1a59ac74513a52c56271862f1282185449f87e3166a2e3c58a84ae971f18bc4a087e30dae388a59ac62f12821f8c3c985870db21eaa4d4c62f13522502317c73d07861e843178631166926a630c8745078626a449b8b8f03e20d9420880c901b602343f9840d06c6216417b8a5293531d141e189a8971f24ec3f18a24966b1d141b186331d4d2bfe064836495df0d8c3a28640952b09143f94a938f1e2a0e3eb87ae94a7092419049e98d1a2a8a409c0df179517662d186d70f6112ee10885d889331bc43128ca289231bc4312866c891719dc24587610eca1d9c3b48763127e24e448f89430dee124430f893d0d0a1a1c49a88f708c60a6433744918cee328c336893505321a2c47b448b8cee122c4a08491102624f434286790d0e23dc36c893f09321d4c3ad86250f5a1ec44dc87e30fae24dc49d894310be237c1e181f1121a17bc1308375099e03045e084ba90bf163c77d4499927e24d424c87b30f621f5c3ab87830f261e444a184af09b612ec19a806d0e5a1be44e845a7866a2d2225dc8df07860cd4486872d04c20dbc37283a714a512662d384bb09920cd417884991529169e42f8a251c5e1eb44da85a690bf24fc49a87e30fae250c24c885f126e2a0c28780c113d2237c2c784af0de2328c49c8c6f1cb214d422c866e93d30f0c68a890d13d2232242fc7e312761f5c4dc85a10de2237c65181f11c3912663eb87e3093224dc2d088df078609844864499928624ec49f8935150614342158437093224e463785eb0bd214d40fc84d708be217c44644998efa118c65186710e2a0afc24c4a838e7e13bc49c877d08c6328c33886e50532294e3df888187b2247a409c4910916250433b888111ee1a04345893f126a1b44712861f1b7a34ac5698647126e10ac22488130f522dec286893909da1df459a875f0462218c64848818cee1b44440890d04d2386c73686510eb618844dc842b06ea24dc060851291031b441e188df04ca0cd45a48e1b1cda188471944918916250433b893314a623dc248893f0cf22202529c6770d0e220649e86398fca3892248c9330916250424882770532247c440890d18d60f4c31c893d04ca187c33b8a968c7324cc4a087e5067e10841db88c90c72289449b463981b226dc31c8512910319dc1d8888117de0dbc50c8023067e0b4a440c299052e09a415e893d0d0a24d43f28b8f0f1e1aaa248c9330916250433b8491121a29143f28880948b0ec47734881876219dc4cb835706e20304075833f11920b4421480371dd11fa64cb82571a451246499848b128219dc198849104ca098c49e8685126a1f9436c8a9509b6139c579872b0de21be425789d10b1e01ba248c9330662122c4a0867705960b341d583b7006e247c464834709220e1c1c2814d02960bfc1e981db036a034421283cf0fce21a449d81f51029124633b833105960edc46483ab123e0b34087811b12721f9454a8881126a124457745d9840201f2245c677091624cc2ec88f70d021a1c49f893d0c3e2bfa2ecc48b12660f1c46f8e11190219dc13083351b160e9c1da891f1192176449e86790fd224fa4dec78515251fa613087e905260d541668375006e03040a5814f021e046c0fb89391276154c57747e984c235941ba8a191d1a014c14b82cc8bb30f1c46f8e1115fe275c764448b990219dc245893d0cf21a1c49f88f7067e10043f48cc11276291426784db09ce294c4a189bd12721df42318ca30cde1d643128297095e01f42ec85410a96) (q (ReplayFast.packedGroup 6 0x1aec3d24435886a09343204f4383ae15e42ef4f418e9a1922710c2990efe388279fc33d1dfd3cf62a58e6309fa15a2536c26314d938262dc85b51c112c9634e8b249e7703c40074e218d22388279cc75d0726152a533ca67052a0cac79c802505953ce603c805f14cd3cde6168cc300f9396672c805f059d3cd62d187b29e671d742a04f3181a62daa149c627052619b2797c5050266152a796c4d503f217ba795c4d50bd92ebe33d8615175d3ca626a847c885f10bc21a89b09e4f16e455f873f0a69074e1cf81d307353c963c287bc9e4710a421083ef09753c86283875e82730d6c09c4f1f8b12160a78ec501132e1d741b94f1b8b3e16342574f198a4e149426084549e2f0a541f9839a9e2b0b2c01282d09e27098c1694b4b86b22d2a6f9cdf30a713c463b583db0dd61efa787c0531e1b09ac1694f0b801e29861aa8a609e13118c24d4f078a4a3c16079800e8adb15b40be4f0386b630b403e813107393c0602d82d29dff01641694b2d8da22cb43d687530c9d3bf60fb8b609df7035401d814e944315345104ef98b9a1e5c3e74ee9991e241a773c359053a0e7a76ec171004605d2764c00b05453a9e01384569d370d640074e918d123a6a742c009001a09d272cc2cb012a0b3a719c0df01a2233a5c0c3c907862542537c35b1701298e1358a62873329bc1cc4e2f88b61db42dc865d0e7a1ef2339c77d0d2e118c3394e23861e0c4c11e4b898f2e1de46da44cb89962e2252fc25f14bd378e1ab83b3149528fe2ac8a3e9aeb1b245084bdb888e2f6a545c249069603141b3430b8f0e1af43d042d58a221d0c31e411999b6250454582ab023224cc6f18d7511920c2c48f87e505a929f62da85ea861735d44648a7d127607ac0688de30916053c01b8149021e2a2c08c89330662336c1d5830b12861d8c71189351c5e24fc30a8e33047e0b2413b866108e217ba719c119126635d44648cdb12821f9477e4e2f85321dfc164839f047e0d141b34e23823224cc66d8a8b075638bc4a0430b92821f6c3c7830a9aeb2a2c08c893319b625041db8d751c4638be19887e50db21a7c39984e7185a1082716c299127d388e08c893319b6250449a8bd716de24da6bac1191266336c4a0891f1aea0d1c3b48a8b023224cc1db813d0662037c2898b8d136e10c421c823f048a24d4287805b09e60b2413b8e129c3b33fc3d84e1b852624fa6f7c6171bdd0e861db833d065630b403e812b0741378e08c893317ea24dc66d8bd71281373e0938a429b5304bc3c08551143d35d65eb89369a970f240688c089a47085c6164ce59dca247a1afc77706bd29f653e894119b70f24648c62f048a0934648836501921fcc660c7a50d7e1af464fceb5110932461e48adc97d31d043d04a7d94fa2fa44644a7d823224cc54583b7066229f25f4c11912661f9c0688be9048a0934512893715e6165c2c3850f0a2612bc27984f1086e3a425f4c367144a1d1c287893695172a2c47b4bd78fca28925e5c18f0bdd26be67289ae97931dfc6f14b1597d218fa545c2490c5e25045458937162a289245ac4b711692c56124862f128204646ba4a8b81be2eda45acc0110e610ea317c3c918350d7e38183ef0f99046608c82c3926e051e1e18bf4823304641e1835f047e0924122824d11ee18bc49f8697028e23242ae805b162a26a448f834706ca030406487f3151624ec0f889a9123e385c206841107a60f641ea831b12861fec166877700fe0a5c161807d03961bdc45a87d495170d7c122824d078608fc12488f70c5e24fc08c8697028e232402d89a9123e2c542ae8bcb161a327a4d4c3af1515204e2318dce828f03441e1836506be092447b862f127e0f0c0f4840d08220c6c1e980d102321a5c11f8345068e247c14c877f07460b340878037028d18be1af824911ee0934122823f023211ac31783c30eca19e44d4893b10262f2c46480d103d20d94208834b0c6a1fc44018bc900963a840de814690270f0c409840a9797016c2ac8bd7123e0ebc64882c9064a2c2c4fc8bca99230ebc14a829113f238b40bb4bd780b60f0c1a383d707b20f541b28943018203243f987fb03da104418d84e30d3e1f741668adf13f20b0a4d4c35f049223dc1268245047e04641e181f1081a10445eb88c900b607c41e184110636103417b8c910d3e0f0c16983af123e385c1a389a90ff532460f88c81811a17ba5ebc2f703e20f0c0688d4b029e02147504bcb875e04ac0ba4b158aba1d9c3b489391dea247a564c3af132920360bb81c702e50d7e08c846b0c5e0f0c1b18369068a0d1c1a4834b01a2036c48f8c01119221cc1af86770d0e19e447b893f075e0a6402d877f073e0b440958b0a86bf1424320863f096e10ea08cc80d023224d4342862f07860d8c1b4864106920d2c06080df01a2036c21587f3126e23241af893b03e2294e206885d85ee17bc2f5808d03821fea406c119126a1a1431783c3172624ec1b183690c82030406f80d1085624dc464835f8ab614ac2c98add1281046649a86850c5e0924122824d06be194c2338b15126e20341e18b9312761d94208840b03be07a40f688c90ab6217448f81191272116c32e866106060a24424c8490ff521761e1834710ba26a61b280c90fe52176208840b03be07b41ea87fa901b2c5449b8765049a0914342862f101a030406480d1000e) (ReplayFast.packedGroup 6 0x2ece0fb854f09fa1d842228e830a4d0e4e3b486670cd2153c27e873b0ec2118c54289ff021e175c58a8bb3072630bc4ba8249201616845d088e887271e3c3b0894d12420924805859d095e1bf4312867507261d7a617c1f715852ece33b868712562a1c37b83950cdd2b0e27e8737029203040688ac30a4e23ac4558d12962b118c27e90070d1e167467184ae8cd31e3c39b87650ece25bc334896d04921a1c62280d111ce168458a46698c5a1a3c30f8ffb15a5199e09e835d07821d8c39d89090cce17943348bb312d240bc06c8c2f0ec62d6c6a88bf18d1a38925d9c7630cce2ecc4c38bed19652ece3b1876712e6153427e8b5b16fe1d842c98a211cb203045af88630ebe401430f8bb28cd31d8c39d8bf112d203643348c2f97da0d92334c7630ece25cc2a98b5b08c62dfc3b08b5f1ffe19a421589810d0e33225f8c7610ec61d9c4b98b5b08c6154c588855308c612647ff897b888212ba333c7630ece25cc4a98b7f027a1cec3b0897b03ee199c617895f0ad21a2c0228efd029a3bec06080d111e22fc45f6841106c63734206831d048206f47504bf1821e2fc4215847908b233ac79e4c2f8ec61d9c4b98b5b0a9e25a406c8c4513021a3c592c61f1da119a624c89e90c3e16bc22484af10c636d2333c76312a625ec0fb876712e62d6c5bf8761164a257c34580451dfa05345e780c101a2043c4b488f11cc62b0c22c87eb17da11ec2088c2f099e0c6c33386690e612c963b1895312f607dc3b3897316b62dfc3b084631cc6043c5928cb512d12c963b1876712e62d6c2318b7f0ec213f44ff8b250ae226244c08249201540ce61387cf0f9a176c77b5031920e40c44ae502fa05e257a818c97f1d22259a817c90913023a444b4502d837a0532815c2f71d4140a613b83d30731409e11882a0a04b1e54257502392b623b40688b60a0431e3c51145178eb2145c327501f8b2a407627e9006a037187c36a8ad2a033260c1e2894e9f4f3e9c4975017834e06bc2bb8188a02b23d449590031249404e5748544a0232e0447783c511c12fb65f68986a01f03645b84a638d22298a72cc52300621492531c61f14c62c6472c500d812e0274168457b8af61d7a805c73b0a4a03041b35009883a106c1ce50078a9e2622622c73b1889401639d8366a007092439d8b52a003255c4b08e9112d93ffe34984e309293ff6222852a9ff71b7c4b64f1b92ce3c6c4774ed18e721cec06c8b5506ce10ac76849f1802e27c27fcc3310219001e0038843049d3fde11387f49feb040403481ac9d4b0f247524ff3831e17aa010c1a7004201827f8c0ff1f95036e06d83689fdf3b042e24fed81ee3f2a7f5c0cd06c93fa615581109fcf3da44424fe584be09cc7494fe38b72286a7f0c0fb06ed3f7e30c822e9fbb08dc1504bd383d62f4a7edc10f0a753f661a983a906e53f2e1a98fca9faf1cf432f4b698f022da27eac59b0f653f4e1ec89c5878627127e8c08d14613f3e02488050ff53f361e989cc99df33bc33a4fcb87520dc27e4c1f910313f1e2188c209f8b0a041c04f8784c63e1a298c5310cc13f0e0828d589d6316e455f8eb10bd53f0612482b69f7f028c1c34fbd869e044c1c34fbb8b361eba5b9c23d06362dca1c4c97d049224621c0c3890e760e027dcc1a3128d3ede1e28c169f6b1dfc14e8e7302aa0e6a7d9c4311245025604a805c9f631d1439b8382981f303c3e04faf819a1fc2146c28d1a413eb63c187be9f57028c7694fa9878a1da47594fa7878a2482443c25d0dc2221a554c40f03ee102c55488c49f4b096c4f74fa3888e040c2934fa18f5a131c3d74bdf80862f7a2d5c4ab0b553e7e1e18411081a0da41b1831f1a42036e06d88bc9f3b035c5b64f9b818e34027ccce7d188618fc7cbc0c1047e0dda7cac215022135de2cd8d7693470ddc1b7835513453e4e03682ec9f230b641734f8f889e22ca380c08d0e0112f639884bd0e553e3618782e69f171a1416ac43105a93e2612f837497df09845f74f8780d20bc27c2c7c106061ef27c1c86d07953e0603a88b69eff08fc6fc4f7d85b60bb26d1c64f0c9213046d146c58d8a19227bdc25b001d3de60e78188987b141461e4f77849222827bac0a302493dce40a882902493a8e1e28ea29ee33dac12483c50e820d8a7b7c6bf0f493db6022814c9ed70f143d14f69848e09043f9435f8eee19bc33587530c4e29d41af82a09ecf0eb41ce4c95992a07f27b2c25b1cf53d8e57089d89ec30d1c3b98281070d383e70783a29ebf1b6c44c4f5d9b76191a7adc3b700aa05b27acc03f1da93ce60208bde815f031c0574a2189fa2882775c7dd1dd53c9e3b68f2693171dd44c54b098d1a2c22389c7230e253a360058e8c9a2f0f0c7524a2f801a28ba592c7811a2d2c665928b1894cf0eac53345a78db6169a5fdc77717f502be1a780ae94231b345084a6d866629b25ddc7511e7119ee33d8bba9e1f1a747874f178ef63c5a779c7791de52dd63c08b74970b187c5c2489586ae2252695c61f1a5516be36985ae94df1e045374f2f8f023cba24cc693093127a636889e89eaf1f945794ce38c4a338a508c25d14213d5611b82a29d9b00fc01c8ecc9ea7099c1b94f51901a04ea7a7c09300c13d3604b805c9e9711142934f49899e17ba7a3c6cf0f59364e08d8d929bb70d941b180db1bb53b2e1408eca9e8b))))) (q (q (q (ReplayFast.packedGroup 6 0x1d8477c8389158e1e5445543898ece0e244b04111804a0d7c0c287e1017204441f683ef0ed231e42e889db0c16153480a4111804a0d7c0c280b90726044426fc0d9126d044609e802506be02e40c2876507261f8426f85d10fa23114088897c89bf1d9c4b6900312c10e4e3f087611df20e242e88ac70fa21e541c984ae87131d9c3b287e10ec23be463c896f12da137c2578c450182034447382150712119461787550dee2fec58088bb0e260a7c77543938eaa17443f0854d0cd20e4c38189da89bf1e5451f418581720d7c3b1873b1302092426f81850b2a2e8447844df8ec602e44c0900312d106163b1876712e6153434382490e760d9c39b80c11a2614aa05cc0bb06be009420086a90fc21da405c87950f2e06143e383ed07e20fbc63c84af00fa276c33484df124a068c30641858d5202e43cb879501760d7c0128401030a068c455c9cf126d0616012835f0d521f8467185d10fa202e43cb87950eca04f40c2893f02231c0c08841858a9a2a6c72b40b98ed200941af86a90fc202ec200813d0ec206140d188ab158e0fb405c48ab8ece252c2c88960830b00941af86a9027a22ac284818507de04464ed8110830b02ec012835f0d5222ac06c81850a121d9c3f0813d158e3e5447348ab8ed204f43b088ab07da31e405cc92509fa02e2455c7e1158e338a26ccd1b0a950e4e2a0860909b2119a09bc5030b0502e62a685d1149e1f8456383ed07e20fbc09b89db017232b47008acd139d0e262c885591575061639d8c4681770d7c0128761017606143f087650ece1da41c9892f130625c41f685d1158e3be43e887550f2a1c0c25789db0cd20e2481846698a9a2e721c9c7690fc21e3c1c985d114fe2b1c1f683f107de24ac4928e9113b601f449184e50aa6183a1c9c7670e7625b4124868707262d4c4b043938f1e1f8439b89ae830b00941af80bb0ec61cec4c389810ece09244b9818516a625a20c2c59309fa153480540bb87262ecc3f087690ece19a43f087690eca1d847dd88ab1296174456387cb07da0fc4496861f0dfa12bc2c385031712160c05d818492971f843b387650ec231e44b783ed14ea3be466448ab8b2e2c52334c92f1b7225c21c9c763130e1f9c5af8a4686bf19a449b86a918ca1e3c3b2873b06be252c1c98bd318ee352c455836297a71aa46328bb38f1e25024a5ccb513050e4e3548c650f2a1e5c54d835f0f1e252c63b83931765252e3b3897912e223bc5e98037008a2574347854f1e110d7e3548c650eca252c1af897d0d0e35121afc94b0d5231941af8d17127a35163aa87370492311432080c1085614a42cf899e9a2f1a2c343895886bf0d7c671c7671271252e3b2893f0d52319409e894b17671e543cb8a9b0ea6009467189350fbe0fec0228bb299c719dc36a864699931bf42574cb59a9623b2632c765127e1aa43b4891f17e200921afc35f0049313626b85e8985f2fc463c494b8ece252c49c4bf18fbe1bdc53a4b158dba2a2251fc6fd14e925de311875e9027112c370865086bf1f7c23186f70d260d7a012c8f7004a24ca333c4e316290e262a98c4c804b19a404a8024821313842574095878a32ca012c7690ece1d941c48667027a0d743b087dd004a02540848967130625c44bf84fd0a9a1bdc1248ef31a2e1e5478d900a82131d943b0878f12ee1d9c0849000812b1f743b387650ec202544b3898312e2156440940958eca1d843c7809512ef17444bb40958ece1d944b08c7912de15642c98a8709c628fc1f98c6516461822012c7dd004a02542e88bf112ce24bc4c184fd0a9a187c34686f7149e1f441ca866c97e317443c789778f9625dc37b896492ef1e3c084c5930f5d02562328c1312dd00963ee80950aa600944bb8964812b25842ac8025888a138c34c849f092a009423484fd0ba2407c2938a4f004602c4084402596363194012809497671bdc3468c130e521164267847a962b1bdc349872894470f141b246698e7231521c4c3890cd127f6643893692ef25842318c128cd31ce462a8936871323dc499866907121cd436b8f6b0e76274c4bf4669871224ec33386691265252e27e84450d1e153c231849b092a3e8c7a646698eca19a44c19019196519a64a587690a121d8430f866909fa1b5c4fe8cb312ba25dc022875f17a61e5478d49fd89fa07dc3b48761144625746a589fd0ebe2e243ca8c1901822b0e2948a9b889612ba511c7670eca1cec345804508220d9418f831d018214a4206814d085606f44f3847893fb248c471835906b6003c22781030a5125de497835906b6003c22782710daa193a4a5c7670eca11144828983203225bc27e854f0a4e030460449058d1e406a36bc3c512810e4e39a868f0c3e27f4569438991ee199c3c7835d0dae0e4c3b2894f0712345c3eb8a2311d90e4e36b83930cce1e3c3b2894f12ee07dc3eb8d850b42408a36bc6670dae24144ba894b0492345c47487d72041241633383930ece1e3c3b18761120a25244a280451a8a1bdc3e585d719fe2a242d08bd311c124163c7876103ee1f5c37b8ceb0f951b5e3eb8bf08cd3119460943938cce1d841c988f912021d943b38a9b03ee241447f84fd0a9e151c2a0810f0bae2c54561867719c612bc3eb86f70dae136c39443938cce0d7433484fd0a9e1d941c9894f12ee2ecc4be8389201631142d080d111d9) (ReplayFast.packedGroup 6 0x2fee0a38515982e23ba06dc0db06c50136010890d17e224dc46f8119127a27a428a804c97e3051c46f4beb973e350a5e9cb6b1712032c06e82430fe52e863fd8d21063a103a5cfc9e909820a7a05cc5b91e5a17a42f584d1081207942028abf1e4e1f0c72a84711b2100860108b5916aa250a010c0b9126e03e42d08b9f13021dfc3ab8793155a00845a081a8973f05a44c0806b8b4203e40d787910f2601ac5cf8a9b098a11524c0c5a10a7b1b643d840b98a12158429e891d1212257c3458739130202e45f689870f4630843d287870f1210b445640b98efe02e258ac8f71a2e2c5449a4b9d8bbe152a29ec5090ac204bc29e816501d203d40078b258efe3b9a29ec53d16b5191647983c5120d14f659281690a12158409786451ce614f458cc00d0f221e4c7bc8acc8a7b0a741ac86270ac21dfc3af85030a7a33fc38986750e1e1eb2322cb2502d214242b0812f0efe2c641ad85050c8a02fc0c184af0b4601b40d74b19964a05a447b8b19001e01ae3c98791095e168c03581ae971310c46538b6a886710cc2864b7f83ca17aa592cb2516b72d545acce110222246a5aacc1712812c962848561025e00843ab88f7163324d4284868b0bb20a7c58c481b9802206a58cc90d162b24f439cc2490862329c685429f93d21b442298033170900863bf8aad073e0e740b6829f07fa01dc0e7802082bb0ebc14c877f0d2a19c43ad839f03a6057439c4b0592da3f8c4754b0191fe3f8c46c4af79f0a220c3de4aad82b62ab256fc0f5001d11460d780350b461142566c85f03512aee0b48aad841629aa552c505026602fc5748f2e95130d6c2828133202602fa322c7911c9d01364f486d10a3e146c5c286450d960132389c6270e251d865fc854303a2072c0d346a9948605cc07e886306bf2ab400740258eca24fc3b48025123d011e23c8ae5008d009601286a90ec2338c0978a8906be0ebc14c8a6f073e0d640078a6d94da309a54bc12f0aa23934007433d8eb60a6419e886286bf0d7c47b4a89804a338c1af812f13fa23da53fc61f0d221f821afcc7d0d520d7c1f680250ece1d8449c812f1ece1d5c1af8bf10d510d7e544835f14fd2a261af873b06c608fc541c6d517090d7e08886a906be293e36c8a4e94ff1cec72e836294eb025c3964a4f8fae1eb251fc6cd0c9d009601288c881732d7c05c4a2980aa30b205cc61f0d1a02e41ac829d0ebe14f43384a218b0e12ba29fc3af053214fc51040b98c3e1b444f48b5f170a00cc05c800e9443218c1cf49fd875e0a641cc49db90c6273e2278b04935f0a641d049ad9ed210b4442499b898216924a5c44f04e2193a498c527004e3c62455c6951dc51f861328a968f8f05c40bb812d00aa01f23c7c20b00f91ce65858994813b027439547378dbe193a389c29d0ce11aae61389308ce70a44552422180f20882334c05700f914fe02783af05320e641cf81851d1e0d0604c816c867b1a4458c4139809e3b740b98099005e0b22026c793153500963b08025009a14fc3b287690d521f8409c8341125a17441f683ab0f9e1d5c19e41398ed21d84012853f0d52013409e81390fc21744334891e82731f843b0813918f10cf678b8f3713b60cf466a413985320fb41d5866907320e6c2ea81388cd30a641f683ab13361f3a29fc73b0a7e19a43b286730cd21d943b4892d009a2d6c1a085d1004a1d842a684fd13fe151423381350fba1a7c2718b0b0c12161461d4673990e2592334c53f0e7619a43398769190e2492339c66916fe14fc026876914fe32cc49746698a7e1aac334802505321bdc3b08025009a19cc34a87128ce71d9c33947038cea2bdc33646698d5619a429f8025053201343818cb3009a1cec1b284fd0a9a03040688a2911dd1c0e38184650d2a1bdc33747038dee1a5c3b0866d0ea61f743814713999e3bca381c4e31de226b456f807c8d5719a429f87631966261a334c53f0e7619a435589fc8173218c05c46738e7619ca355ca7f009919ce64389608cd31d8c29f873b0cd21d8c3b38973009a28840608c188cd3321c4b4453f822201343b189430fb235dc1c9c93307130f0c46f404d8eca013449f435f8f1e044636b8932812b251c1e28966809b1da448f8095009a24dc1af86a9184e009414c869700b20442026c769123e338c04a893706be1d8401282990d2e118c338875b074604d409986270d5219cc381800f00fa0134088c33302210d7e39c835f16aa39ac49a435f804a1a44592411181b2009439d8b590599025604a811086831d943b3896e812b1da404a86a9123e00943b0829907da0eac1cd875717e1061614c8f1510c50256499809512661d94354802506be06144c187d706821b6454443418eca1cec2d08beb11d9061601286a906be1da40c28929125e3f345434185804a1aa41c484fd0d2a1bdc1af876105321244336866f0ea60d044bc81f7183203040688185081a14941e9853f0fa90d063eb903306821b6439543898d2a1bdc3b38c7912e20a643c787d7150e19bc77883f308ca2c2c355435f8ed21d943b083c3123e24fc14c86950dee124433681850ea62a0c4a041858a1226e478d41118eca24fa05dca9b0c9902e6282875e804b23dc01284010ec20d7c05d80b9030a1f8408887650ed2068c1c483ed18f224b449285d10b0a273c3ca86fd0f950e2620081a30fc2)) (q (ReplayFast.packedGroup 6 0x55c03583af1d06158407c85a11d1e3b441ad8a3b02fe3b8a768c3af01f23a3c768816d03fe3b8e555893512720f4c22d8f269da30ebc01b804f001e29dc3a78529085624d449c8cc51d23116c23c4e8f80aa082c0b64e838aa224da3c7c1ff0f1d3a06617891a82af055c735c9ad1281055e0ab8e6b0aae043c6318d7f127139fe2848a15157539ae035815700b6155c1d7893918de13bc28785eb01823aaa555caab07312fc650d88de82af00840358157155b2fc44864aa59d5610323dbc73d0f6e197a1afc919028e23b20abc5090ac204bc1d7815701d203d474d878106bd055e284856108ce04bc3c083af06821d741ad83590a96003c574804f00d205b40d681ff02ad0d060978781075e0e7c5568aa505220d02733c45b150501ae0358e0787520d4c6a2c3711a2703ac07d8cc993c2003a4c2c985182d311636a8cc705e102560878ae680d701ac04a890f12a62544529c111182d24260458c96812b24ec0358379012a31148088cc9121223c40f88b9315fe036c5294cc999923ba446c4cc997f631e42ae8551027a381c6328c170b7223bc689895c98f323946478966812b01ac04a8bed1239306673f8d2097db246c4d6ce11182d26166678c04812b01ac04a890912e7191460c409580d6062c0108379027a26b463c809517da26144b989690d0233242ae895f08b614d429c8bdf0b7604844148815063a09fc20583030cc5025603589ad004231e404a855d1a8a260c80c8c169a8b062c09e8fb71a89395e77782ba9a8b25c44ae85b908b63c9c29a8cc9199f10142f5409592ce025460b4c7999662fb44c389730f4630243a087870f122dec63c87a4935b154449b855700d6333c5f6898712be1e8c60487410f0e1e2461080cd135a0d8a667c06b19673edc4a04b019caa1d22035c06b126526060ff81a682af163c2ef406b927601ac097810f0042055c4c0891d121226144b988f10786051c57f8b9312d20c7c18e855d12be036c22d87fb0b7614ea4c0c15700d604bc580806b025e043c010898106f20084035812f02ae376c2ae8ccf1c0d055e0ab89429303246448a85b90a7635fc22d89130aba24420abc06b025e043c659806b02b6055c097802106f216844c081a90f262d02659c93918de35fc49b406b80d624ea11ac3c315fe036c6f28cb280d7250c0108379046a01ac3ab88f71cae260609e89811a8901ae11a806b160201ac11a802106f2395e6ed855d1c0e16e46678e4d9436236a667c5b91c9a0f7409e88df07862e4c18f8cce9c9b16e47938e258bd607c470ac8ed08b6238a703c91511ce32d60f883c315fe2e4c20680db1969344e0f78cce980713bc2dc87c30dd6344a55dc91511ce051c4b0406b9c2a168407c855d1806381c55d81af00d201840b6806b0a79385611a802106f204f46a2cd4512722c6449b4e078e9614f26a2c9390b722afc3e1893f126e1cfc3758d7f1a2717ac0f281f9102a143c4148e8096330f742dc8b8d1afe17ac74081f9159b209c69043138da21a64324423580421e042a8855708ce08d418987570eba0d642a58ddb159a0e64151807b0bbe163c29e4acd83ae177c2c7890d126e350c58a43138aa2376c3c08235073e00841ce8313054608ec1188f550aae119c1fe81d70a961d5435742358042155c23385510f0205940b482350eba0d6c1ac854b1bb62ba46a281a6846b15446ed8d1302d20594010855708ce15443c08acd046a0e8c118823704761aba566c7550f22381a357c75f0a0633fc3d887ad05d2217c38b86b8846b1e041c78b19046a1abc1fe81d7039e152c5668759115d1abe18783091c460ba43ac86af1c0f152c5748acc9c031b7c2d4423584ba08d43af84ed1325344e2a88d131bb724346dccbf1126d36d60f8840d1b230e4c4864d1382ca00842ab8467154a05a40b287811a263516034800e9a27342c80b83a300f60a8a685d017039e069a67cc25f04e6003a66ac3c70f45008666a802099c70f1c28a4cd599aa055c7e54cd587522c944d48fca8a2b10340f88514935303ac7334333821e35fa0aec353139500864998021066624341c98cd5135205725b3c11912791c0e2dc82990efe2afc3de83d30dca0e6c3ad870293530ebc14c877f00b61a5c4d482d1047e0c6c1b1840b068a2d9a66ac3af05321dfc0978a6f13fa0e7c59283d3068a10341b281db01820d065c7816c866700841a08333126e15740aec46502b90cce1d782990efe14242b0805b0d2e26a41688263064a0ccc43181d300f90d061d78299025e29bc4fe8b25001e098c07a804f06820b22667caff01b6333c7c287fa83df07bc7954ccf95fe1d0439f83651bb614dc4128e8099931d1c27b836506c6091c12080e4804324cc010893a996732cc208840d196b0c7c6904cb383be07b43fd40db9ed2036a57fc34b15fd32b620787c30f820c7463ec78b19f131e606684b71fce0d8a632c3dd1c290486740812101560d92541c5b91cb50086010855d126e155c235865306f204f449c8c6f1505311e2dc8abf1e4e2dec2f4878b0f1a117c2598e06950713bc6bf8535009b117c43f882b0bd613bc0f28e810a1d00861bc8021009a2a0c622c91d1236236c617c3c7182d2a0e8088a831212257c47881f10bd62e4c20681c11e5a0c745944a839506306660b89069507145464781f11f3e08fc1248a8312fd) (ReplayFast.packedGroup 6 0x290e09784fd14862a5a591c3af00b604bc0ba8221075e016c0978175073a0e643ae8863052a15145918f0e901b01341d7802108ce055449c89db101a24f24edc5b91c9920361d783fd101a1d744ed480d8b723894087839d07a63c9c4e28e1487fb0d7c6dc83fc8ec301340108761101a24f2028c3af025e014453b8ade901b0ebc02d8ae70d3a19cc00780f5101a2f32573c12701d205ca3b0c04d075e008423381550ec225b44be89590b722b2e33f8aad88b60d023b0c04d075e008409082650d362a642d38a01009e114a1a0cfdb068105560978e62809b013449d412181f21b0a026c93311ee048402680eb01f605521c6c8ed185e260a0aac3a9199101365ad838d0242055409e890d009a03e411a88de86bf0d7c4b2438d824205541c680f901fa03b4431800f0ec22a266da88de8ec30f4c7da893e871b04bc09080c102aa00846ed80f501d2003c49f8e7307a6243449b8bc10f8216c4646838c890313bc6548b7a824323dc7e58121031607c46c8841118ca379418f890d01b61fea090c8df16b612044868155004204f4361804d926e0de40268c651bca3ab46378939102a2b9c4148120809b24dc637893915ce2a0c3b0846b00991d8624580b9126912065ad8021158a24dc4868ddb004204bc0aa8781151224fc1c68a8508c632343b08f4300d239cc007438d962a2c7c36f8b84847b32d4740415582aa24ea06dcaff01b505560aa893280a31e040978e6317f205cc028846682ab0e340aa80c101fe03e446f8d9111ee08f4486415582aa12045658b5a89030e342848653004212045bb4483888a1a6424a438d955a0554241893706f204f41c644838906344c5f9891289070084689812f090534be4b88c2f11cd33d64a0898512712ab60aa8aad15962432556c155126e0d74329802106f204f45568cf5071b0e3449c4cf5825e3b245fc817300a301444314bf98f0204bc58cc17302e2024c5354155926605541d48b19121a2fce47b80c1126e03e41c9823d11bd2c661d48b1912191206097848096332c640888b54963305540108b19025e2dde49b86c3154d2c660aa8653004224dc3618481154f237c452cfe3127112063c08a1f09fa119c2a285250a4e15c424085df039605ba361c5a119c214f2326c08d0bd908f60f8840d06d20d941a58b93063e3da46904155926608f40aa83a90a120084241c13d1bb603d4074800f121a0d6406083791f6e250447b8681071a24e43c0848307a60e8c13b8231046e1b6417482ef0636069415a87b304921c8c736893c89072f043e085b10a8a13b4287423d847a24ca23fc31f0ff508f611e8379027a0e362dc8d7f1632300a11ec939047a0ea4486423d87522ab4010847f154e00843298ec90d8601444318bf302ce120c3c08a89025e08f43298781025e00dc7db807b00423b241d1827705463d5411d838d0902193449e86af8c2a19e4330438d8f022dd45bb8503091e22943578907049225fa11ec781071a0e3c0eb85450eb2003c11e82dd19ea01b46854bf38042194c76486c300a2059c2418781151204bc3348863001e0a6c1d18e230eb2121457485df0ae206a2361c4830042194c7648781151204bc1d4850902de076c0ff820b00fa1b0c007886305360e8c71187590c4615142d885df0952115c697849e8d872d6c0348cc717e5120e01086531d921e04544812f0d8600dc0288bf91b3a120c431800f04620e8c0eb85450a0608fc7db88f712821a0415d8cff06360974396893d0dca2eaa6cec12f0f022dd42a1875d001e3d0c11883a297f30144097878100422fe4334848310c6003c14d83a306120c5c7db89410db21cb2361c6531d921e04544812f02de076c0ff820b00fa08fc3c08d9d10c6003c14d83a307a61034245825d0d8624f26cec0331e92127a553c653025e1e0422c8b751cee2fe42a1875d0a0601ec0ff8f4302de0e8c01b8277054608c42478aa7114b229437fc8f70cfa24f2247c3fb0c9111fe01086531d921e04544812f08fe00dc028848f090e2dd473b85430eba140c0078f43074609dc11886770dfe2294553ce5d11ed229615b88f68dff0fec327447f8042194c7648781151204bc0b781db03fe082c5fc845900fa11fc431800f05360e8c1e98099061e19dc20681110db21a64174893d047e1b0e361843914e511fe3c08bf908fe116433b8ef11b3a004411f86c38c2a3edc553865d14e61b9c21b86c31152229445e87ef0f1a1bfa778c78117f211fc6ce827112793b26097878108ce2dd45fc85430eba01ec03b81ff1e8605bc1d18ec900c13bae27b80a30a713ba61138660804300844a14ee784aa2c2c16449858b7226121fec9151222399c4894221839208841fe4325801e013c0ab832504c60a541644ed1932e0dba010c02112752f365858f0e908f1fc4423828880d7265c1bb4021804201ac1d78fcb14c226a21a0c5350e7e1d0c3e090290cc10086010893282af013c07a8e8f02da07fc03e402196b6055c0108341021e04bc5e68ed09c4b3b8c712853a9dc7286c4734ed198de24fc741c9351dae24e21a0c15706822f362ae89368683055c03580211da20d042dc83af1d0625bc48a895711ce19fc0f883c3081a0f4c1ed87bb073209dc32f861b1a2217ba1a0ced10b620084233806b18de0ebc3c0854b14ee1d745e683409da3008449f8bf10042))) (q (q (ReplayFast.packedGroup 6 0x25143458739129a31fc601894e853300844b286530532155c65a8925122625846cec5b918d62634664c5eb04fa33160fc8bcc996b155c5f5c46b0ca6311c49c4299853224da58acf2d1bfa279c23c8475056213442078e550bce1f0214cc9650ac21df4010891f162a345c345891118060a6258ac02112ca247c58a818b027a312c488891b0f0a1e7c60287bf10421aec2da86a5122e22b43468b8509622fac5514c4b82223aca58ac02112ca247c2b0877d189624446018b149897062c09e8c4b194b2c5463ec917104310c45c48b6b0a1a090c12584f30fee20840714c4b92ca15843be80210c3e1a344f486d1053e192425c85d90f061efc372825d1895300e30f8c6b04ee1a3414f866d0bb21b947d64965804204f4601846b0aae290c6298aa712c931e6259850c98a72a9c6234a43948625ba601c9f70042247c2b0852d027a2dda5f5c27108a52dde3f0893e960b3cb46fe88110ff62d6c413800102451146228893a95ff10dc5bd4afb8ce219ac1188c5295af0a043408f631f8a3ec456b49db97161d5c5f5474f87b20a044ec8f631f8a26441a6834f037e1bac091882510521d3c3f8445188a224ca326c0890c99207e2dc8abf15c21f0c3c5838304fa1bb2228c45111ed19be40f80e288a3276c329802108a214b42dc856108d619bc1ec83dd07b624945418d0f03f217aa337c4510a5a15844ed80210cdd266e1c18385023a3b4a44bcb050a1d19be2358653188e24942dc8d950e821cfc1c185350f8609dc22c86e50d2619ba228c0211102276c01083b9112e2bec49c836b02d605a40b285571432266c034845095f70dac1aa83570eb605ac0b4816515f61a3c59e800e95f71d5c5f5899b1431225e4ed802107722bfc57d8165027a225c5bb896112da1a1c756840d03ca37941ba87fb153e204411f826d104e003c0508c0296ef194c0b285571a2e3794206840b18ca07e44f38b7712aa20445e685e708f600f41588c199bb20e0a5e6cd9518fa1f0a44bcafb0ca605940c5813d179a15844b0896d08d60dd4343835d047e2fe418f831d112e09b412d85bd001e1fec40880a1104e300e09183850e8a37645fdc4390c812fe6343840f056a0aec0f281f904fa1fec402804900262db25e6c1650aae2f325f9c43108ea11e42f3840f05662e225f2cc051281266e03481af034e00d42bb899a979b24dc5bbc3751a2e24d411f8b891279225e6ca87c3180a1e2c6fc83d110d2225c3764b5b8fe2376427983850146143a591c26d06e92c1657085eb07060e140f281f91f552bfe0b28b8a95f7059449389250aae248c5c5892b0d162b7e7388b8893b700844ed852d0ac211ac56f894f12ca24b41ec8c4695cf09f44414adf95be24ca3dcc7490f72197a56fc02113b604f456f4abb8b7223d447e83d915752b7e2dc8881154e23d447e8abb9b2a1d041c18a830cb61f0a553c5b9157e2b8439f89d90a6e300c49249db927e00844ed8a43128a155c4a44a43827a290c2ab892711fe292e34083d90fc1290e49188fb07b227dc3f049db93b624ca381c8810e05283e60b892e93b7008409e88f70d0622043f0891e901b33e41ba47e1850227647e28991069e2b8437585bd024620944148dd90e9f205418f8d668e070d144ec891e8ce73c64019852686830d0400743fd8036089c072435f8d0e092459a836306d2190431f83490696007445a405186920d2c07240218042250a026ce931e310086026802100a20d4c1d78a4b009e0ebc7854021804201341d7805106be0d4c768435f81d6049c0b9434185223b9a028c93b126601445ad42999f6e2572110d01117f631e2028c93300420134028822105321dfc1d789390b721c0c39f8537021e27f453b839f0272283a110c2990efe0ebc0978a6f13fa29dc09c800e82ab258c48b814711d50146339815500a21e04026802106be0ff42dc84690442286c47642218b720ebc33c834108b63f8c471805b0e9e049c095869f16162bec110474f80b60ebc0ba86af83b617aa1fec6af00a10d7e0aa80510f022aec1af80510f02055402683af07fa016c55d85b9004239fc73a8d7e8e9b016c3a7467382aa01443c08469009a0084339874d00b62c143a7c4450d3a126a3a6c7810e9a276c48a474d8f020de409e874d12de256c47685b903de07c41e18e2515fe319460c840c8e9b0ebc35785b91fc6238c70a867f068119ce0aa80510f0211a402683af00422aec58283fd00b61a7424d86730892003c093817503b639fc1afcfe311c90556028874f00420d7c0aa804d0e9a016c1d780210d5e16e449b8d7f021e05cc3b0c0c117191d3649f804d075e19e435785b90682116c49a46af8f0224e20aac05102aa1d34026893d0d3a1f820aac02100a21d3c0aa835f81f22f920aac0510f0205544b2896f194a256a0aac781127224dc733893480a301440aa8aa684432abc0074155809a0ebc028812f0042203402d8175044209dc3b08a771486055422c86af06bd0886110839880a30134406805b075e0084573805102420ebc02d8ae7127216e449b8d7f021e29dc56f8172955b046446f480d809a0ebc010846702aa0ebc49c85b9127e24d46628aac8ec301340108761101a2c8c2348b0500b60ebc34e8673093a126c224800f10c6049c0ba809b14d52c8e02d83af004204bc53b8b2311d6290c48b814712c5) (ReplayFast.packedGroup 6 0x111448483d912ba1a2c7028eb904fa2c5244bcfa7141d1c0e05c8021028e2b1438188f51fa62362381c14701720084562889706ba1c0a44bc23511b91f860668d008a2b03ec6984481825a150a219c3d912110e3614086810cc627b422c8e52817302e449942218502334a05cc021017207c411088f507b2103c50d85ef0b7a08f414fc2f505f2379c1c1423d811a269a110c0b905320f640c5813d053e08f41108ce312cd08861ec81f1031630bc410840f143617bc18e85bd0b7220645258893071a279c6cb822112fd08f649b814701720a641ec81f1027a20842078a1b0bde0c742d885bd0b722064525889313ce1204110897d047a23b44b6423d83e2208450d85ef081e0c7440c889313ce08844088959086608f460c42218d0e2fcc11044818172286c637814701720a641ec8a1b0b620a7c4ed8b8b04de030428989a90856380214fc0b905320f640c58a888443135c21b84b516c502e646f829907b2008428a829f0a2a33d449b851501720a64010813d0442318c1ec87c10e7a1cfc240896d0d0e229444b44818902314a110c0f7027a08842dc8a4b12de238c3f089568a2b145447b49db8ea2276a110c3d90f822b843e1873f0f161e341c183010bd217ac28684b30442222a521c4590cc124b652d8033093522961258bfa8a2b145449b47398e821d141a6834f199a1efc32086a5085d145629680b901ee0a641ec8147027a292c28a88a50e7224fc2d8877d13b623b449649db868a1d7460a8384925b16d42968a4b07b2345c496895d12b21e143cf86bf0f7e1af444187ef1bea01c413e880112b70ae46b38048925b16f42d883d90a5a10cc1c183810e820d3c08787bf0246150c414845917be0dd47bf8814914b04f42968a4b07b224b4452893f0b6223b2496c52d01ee04f439c893511c716f41ec843307060d145c5473987b22f9228ac13d053214b452580b907b2051c28a8739114a16c447188ed88c6203464648e38a5a292c49f48a587b22b843e18383070a1b9449f8277021e1df42318bd915092036087892c8e7324d468b813d0a5a03dc39c85bd07b210cc1c1834515be24f2219c27d04f210ca39ccd950e7e264a28ac021027a14b4525814711c603dc4ed851488673cb45828811070a37643a384328a2b04f42968a4b08ce256c28a85b10a862294094880c8a2b0f6428a40b985320f6401088ed01720a7e47e88ff0b722aec2408c46817323b414c8021027a0a7c05c8cf4853f0f644b089130b7226345538cc918d502e614c88ed027a0a7c05c8d1714861ce463e4a9d86020e0a39cc3d918fe31ac39c827d12da16e44c68cc514290a7e1ec8021027a11ac5f58c53149625ba05cc90d07b23acc63f80b918061d2c14f40b993ee25bc05c895a91db23b44b988ed05322a7448d8b59182d2a761ec8c4a91db23dc14c852d07b2051c09e8a4b11da24fc3be8463125a043c6468a850b621d6457087c319360e0a496c77d07020e1413b874115c21efc2d886e519dd23b649b829911da04f44968a4387b224444ac8eb318d609245de8bf9019a038418f84091da616f42f5492d9a2e04f465248ed827a14b4525802111da238e471893e91db14b452583d911da1a2c5bb877d18062432476c3d91222256c3be8c02853f176414f48e388c61df4347861f15f60c4a452c7511e650a66010891e828f24ec4998021028e15442ae8299114a237446c88e711c60f642dc8b471969051e0a3893a90430c7c0f6840e8fc31a3c30f8a9c828f051c49945158f823d8c57087c30bd21e2c3c6838309a22b9a11ec0dd19cd051e0a388f6844307947e44147853200840a38221104208f41ec892f078e283a11ec1f1047a04f428a840f078e0c7c4b3892f143616f42dc8ba112e2155c4ae868b0fc22f4c1c68d9712fd208609e88dd11b6239447783d9130a34bc2ab88e30d161f84410838d1b2e23aa0a3c299028e0f64010813d11da14b42dc856108d6314c50d88e491db0a640a383d9004223b42b0896111ce11ac0f88a43081e3b8c2f7869306360c7c18e85bd099e206436c88930e5a135c37284b3183e1efa476c557028e0f6447681f1081e0c7c18e892d12aa286c2f785bd1032204444984d71a9e03740658ed3183124b60a383d9027a24b4476868b0fc232840a383d90aae24b456181f1081e0c7c49b893d14362f4c2de8ba09587276c49f48ed8aae051c09e88e30d161d3c4768557125a04f45618ca182ca344a561c8e30d1623941ae89db104223aa496c1470e070f6454441478042249446e81f1028e242c50d85bd0b72249c2ab89230d163cb45d08bd312561c0c0b280eb01f6297c00747038042155c4ed8b8b0e0624b214cc93b12660a642a88021158632846ccc8f511fe241c2dc8d989943247c65085b907b22b5c65ac98d15c233241c14ca18aa224e2561c0210532154448f85a1127216e429e87831b291b2e6a186cb0eaa1e4c561494f805a1152484c3c51d650a6649d88f7053224ca228c5eb121217a214cc021110211444a7829892cb0dc41bb83551cf5253e07b881f86e20ddc1368a188533008409e82991242243c4a38c7f129e11ac2ab89491506117c43e88b1103d253e635827d04ee31fc4a788a7128e062c2b089450efa1a2c39c894d12ca25443c2879f180a1efc6fe86a50dca344465085ef08b22f7c64b4965928e)) (q (ReplayFast.packedGroup 6 0x2ada11ec84104792b9e63d84c9197e0c4618889d0959b0d4c1d38a611b8a0dc2117c22f12752b0e1a983a706e1268623b847d0cfe1182411c48b057502ae0558748845f1fdc561879b0d9608ba1e8c353074e2682117c3dd07b207dc7cd85eb0bde16e411780d30292053c0928087159908be0fb85eb0b7217bc7cd83dd07b208bc043808d029a10444118124845f07dc2f585b90bde3e6c1ed83dd07b2348440a80751022209c4348851024a0f445b8814d08223b044d38ae70562128c25982d70a1a1d1c3a1822e95cf206444989a7008a135a561c7f70f361b2c55bc1f714fa2adc42085ef12fa034c2898d4f029e11cc5614adf8f2233b255bc1f70bde21044be840f081a2b143df82f9156d2b1639f8c7915892b5e1308374958b1e2c3c683d110da222a561c4d7111e2234444880f0f161ba255dc5bd156d2a9e289814f002e012a3d4cc2b0a1908a63d48228951303646968f9b1fcd2a0e40c8d091126313252dc2ff0cbd292e372872c8097144c2f7814f010e353c23984d70096202444946cb8d9624ca507ceef029927be69b8005142a04924f3c0370599272e5cf8d84938b10dc289490986963faa11ec23d0f7d1b2e365893a91af053c728840e900f021400a8ea08fef008446446cb8d96008440383d91d721fdc0fb88c88fef21043fb48078042210436588c9126e07dc5e7900f01b23e6c58b8b8d0bde00540438513024a11cc414880700951b2e01086cb10822324440893703ee3e6c4be8b171ed22e823facf9b1ed22c5a365c3790d951c0e3c685b50f811b2e0108841119224dc58b900f18aa091c12088d684a3006c45380a304a11b0e18e8a308cb335bc30c879d0e9114be07d827306ed11fe7f0800e87fb111458d8fe50a4d0a660218ed2804300844a14251881610341288c6a81b7104406d847e85071e141ec8283114e14bc6024283868e0f643a48eb90cb21efa128c2f501123fda010c021127504861ab80eb06e502e627f8e4a804324cc12880b90bb204845f680210242247c08886c282430a0c12880ff01720ed41fe80210242247c1ec829900b62c340bb42998506094405c83fd0042048448f82990d96237a090c5d902423642365c1f107b210321fec3fd04a21544010891f0e0624e22ecc0ff076a24246a243fd91be02e4128855d05060a662d080f9076a1b2c1bb829906e10a0e141890c8533099c3ab88b30bb21152141c28305320944284813d07f91b0e1a383d906ca3ae47028c65081a102c77280a303f20bd4113801b0fe90a0e361829904a20e4c56282828d870a64128855105050ff61ec834706ca3ae470289c51dca028c1fe4283927216e41ec8eb90d86263479387c303f2196c141406b8f0a01ac66a88dc80d701ac49749a381820dda035c9a31f6e01ac48549a3876a3edc4854251926e094449949838cf22eaa4c0c685171125be113828a84a3094440680b884a3094448647f7881e1fdc2f748418b7a2dfa11ec40f0bde0be411e47f785ea08f2128c2991d72094449c83d90b721b0c4b7898d15061f0c0fc845b05070c045e642518a5a0a6405c813d04a221041ec8eb91c0a1f846fe81230fee20a4141881512fb07e4640840e9083038442089b692e7038470547e994821fa4487406b81ee33dc035496f87b216e46238a830f862b8432d838286a303dc1da835112130ddc1338a1886a30ed44e540cd819a0d423fbc7f7105237f40914841849a24f2128ceb91c0a0f641a382ab0c5a2424113896f06ca385c07080cd02460944420882892df0d843f08dfd0a26048c00f8b5b1049242675c8e0507b20d1c155836701c203346fe8123104a20a47d78283102a07e420788e3847a17ba45cc255001d22561328f40901b0ed43f4c9a104c23f8450c474f91ba1fa446e8cf713451ce61ec868115ae1d3a05cc0b9127515be341845b1dd90ab660788a6828f13d42b740b99266008415680b9028e36622d5c1f108670f1c2064147828e04f4471893907b216aa0a3c92f124e220459940b9855a02e40a38299086623fc09088d90e0707c4361c5b907b236543a0873f0f161e341c1898d0a6a1f0c2f683010cb6134e37688831172134c40c443385320f6415684330172051c09e88e30e061ce407f86c28e73237c0f88821127231bc4c68cac8e070f6448a85ab8b7232d2156c8f70e0602e42198147004213f409e891f07b2238c406818b03e230bc48d898301fe1df429285270b561304257856b0ae215042a28463021e25743458d9707020e14207897f055a1ce2406cbed11be225407f84fd027a238c1ec893f101a3c6407f84fd0a4a1634136806913de276c57489810bbd203654284631019225607f84fd139e09bc5c58895142d1c0e47b80210172051c09e891f07b2238c381890903e22b1427e840f06362a2407f85250a4e162c2ce893f19fe26e424c8673129e0bc2484c91f07b213f44e78ac5151203fc50c8b8a912f162c54d4703958a237a219c0210e0624246cc813d112e0f6447184331b3a25c2484c0210172051c48488f507b204844e288d89213051c05c890907b225bc4e288de92df051c09080b89213008411a812111b91b2e2d086ca91c70f6456b8a4a8e0700841ae80b9028e1c0c4b984fd0a5a225c471843306ba25fc1248b591dc9238e1ec813d1496238c07c90111d65238e1ec85270856) (q (ReplayFast.packedGroup 6 0xf741ed840502922e347b9474f847e29ca37acb9f0ec604942008b5900e6312a0aec15d0dea2d622dfc3c70b7d17163b181250bca354c69e85c48deb057437a8c6b0e721a6c47b473993ae27546b288de8deb057463582ab0a12100409e86d504de355406088df0202359431189d71b461a647f4893503b62d820aec76302ba0492229c4c508a50d460358b5502ba35120f6ce410c91057636887e3136901c61da869f1a8101ae49b893d1a8a0d443f18c7d11be1bd40ae8071037601ac37a815d00e207b22e1c91908c624521a8c06b0dea057403888c91a8a31942e18739120e23bc1a88b588e73170c54b88f68b87170c483876311de2dfc1a8891a8b8717943c28763180a1efc55a840a8b7f0f0c48d41ed8ec6102c20681ed03be0a7c4d3406b8dea057403888c91a8a23d42df88dd00d627e449188330e9d01ae497806b11e916fe61787b7125d01ce3f18c7c80e3351446487b718ca247c4a085e50ec61a1c39c8073126a157c60285b1127e23b449c85e50ec61ce460287850f7e1c7c411807080e71d8c3c287bf0e3e30142188aeb1ba61d8c3df807300e316fc2e187f91bea220c41b8071081d1ce63b1873880e734dc039888297db09842d348338d0a10c406688330a2614341b08c3e906717944194aa181be2a82419c40b081a2bbc0448245049a3004419885503fa01cc190415d82ba1edc6a24b518d3e1cc20aec8c91966057255ac2f9036d05765f683a902b91bd649b888118f20f4c6a288c90dea24f448687e3023231f446f49f98fc62ad237acd311c623fb446f8bc70fc60ea469787b509c6157c6a685970b0e2e3425780c10d8e27e403d86f50bc61cbc5a8860e9a9b1f8c5794d458ec61ed42008021024a233a6a0c05b152131e663c8e6a9a6f22246a08af698f3220446483a918f134c646489391a5f0d4c1d48b689a270e0c1c28287050a2efa680c261077d33de0f4843299eb1d643138cc899e3253c2944cef8da6191a5d2c3c517491b2e01286ca974b3a8c7b480c517493316662852499db040c0d74ce78a023c62671ca1d1ec933364a7852a999339647834cc59cb23cea65ac7bb0cbd32b627a8536994b1afc74b4ca189ba1b6c6c746c58c421b1264dc44f19352f9618f8be4993703f42954c958c3e1a345c286470e263236019800e851b0f6c1464c7d8db23f5214cc03d053131ee02d804f1e3131e663c894084e703ec139837298f330bc1a9836f11bd05760ae88c898df19fc33c895898d70f1c4a0415d98ca057446f4c6598ca1e144a04c6599aa2502631c6bf0c7931564b8812f11a9314e017800e95a30e9c568474f92160ed43a74c4b8726236a623c1b31a6a1d041c241bb973e232440688f6837306ec0dc8ae1070930561e8890c978f381c5cf41b7881a102c04481b684a30d84128438d8ee60e3229fc77f0a7d08863b982208d571dec3554bab8d2e2f1a5cfc4011829036e1e180da855b0094156499b8eea266a476c76f11d915be3b8856e952f0f1c5d547b78fc62e7a141c76d05051cd627e8a968d231dec819453f8d2214fa33ec7350f6d088633e8220935f1dfc4d74bc78aae2f1a5f3c02517cd30ae3ef8dfe96b70d6c5ad4ac58ee22b1260cc55d1c8d2ebe3b88bae982b062c6c84c0f8a9e3bd2333c7dd0ccd300e10b8f5a910f188c44348a7804a229a5fdc02518d508be3c0822e96b310045ac47138efe1c4a5fcc3551f49253e262894e861b0c347ee4bf386960d925f5c13500f92f960f6841097b307a47344bd39bb20e125e6c1e901a605225bfce05081a26ec5bf8ee4975710045ac8ba186a2237a59bc781166d26160f08984973f1b644da41b7836e32525cac1e11b4d27be47780ef13dd2e2602282b896ff06cc1284b778d3e2c2c5a3829505952d6e098817f017d2d1e34f8b0b1dfe01f2582c77d19e101c603881fc959f1e143df49f98abe27e40b88177025619a2562c4ef185126b63bf8b94930b07cc408423d84be2b3a092c93b0f6a100428486cb121a1ed420085090d9626144d68b47024a07dc2068b0501a608f456285ee960b07dc5e0823c824b04944d68b4708021ed4010823f0556355406081f71c8638da4f7cd6311dd26b6092823f0f6a100401089ad119222041a983a713de23da538c92f074e241a4f7c375018207dc55d83dd07b60f645b88d071a42209c4f749ad847e29c44404985930a26b2229c02d08a526163c28b4703ee261411e878503ee1f0465b87bf1c6e25f42f786a5063a12d4684498588021ed40108125047e2c145a3898511ee0e9c440498588020aac6aa80c107ba0f6c1ec89851a0e2dc47cd8f72968f1ed420087f6962b268c2894b059b16305a092c7b508021424092436f86de0dc467b802f1ef52ba60d082f093ab2e2c3ad89d49577035c6a64ab78daa1cca117c50502661512092c0210d9608bc4868125156e250460b8881074e362a55bc2ab119207dc5748ab6824b00841178abb024a2322449c0450d160aea092c8f7024a2502411c6bd0f3d1c7e35f879e824b1e140fb8c170f3e100c38f8f9b0bde12d4092803f104504961ed83dd07b2348440c8827112604947b684d695770084365822f0fd623240fb8b05157630bc55b4b05920e2ba63c2823c9577273471b831b063e0c740fb8ae90f7e1b945828ae915761f02582c79f0d763d243974ae98f0a) (ReplayFast.packedGroup 6 0x1f3c3e685b1150e1bec1998353073a0e8c1d3823a86df1f5c02e8b5f07a6141c1b7811b0a861ebc7d087ad0b1e35fc2d88c370fa1150e2778d1511bd0dbe02e8b5f09de24a40fb8d150bd623742d8836f0fa1141e02e8d770a0e046c5e688de8a0f349446e436f8f5e1eb4356885e84770a8c006823b0ebe15e428342f394e20dba04ac7950f2e12bc3bd87670fba0b542d885d5012a0d4c179450b8ef614b428481a10fba01e403b821309d21f3c3e68ef90b621bcc37b84af0b32019c66c856500b235fc08783a3054608ec0068f2080e701cc4a044b18de612ba243c8ef0b3225e21f3c93907a601cc1f38bb30ef224ec4a081f70fae33ac3e743e797661f7456389711f421eb454986c7144101ce69c8072833b06d45cc4073921a01744a183e7090e0de40ce874b0eae1d4c1e9805d133e24ec03984b103ee100c2458d8b074e23dc6938abb1f3617ac2f7803f008a070426b8b29126a224417f85af0fe60ad4121893c890f067409e87830802267c3d183c71b16237c1fccbed077d0f9e1f3819d07a605763ee87570f2a1e0c3a5899f02ba24e466a88df05aa16c42ea8d7f021e0bce1d18b4305e505764cf833b02ba237a1f3c19d07a61f743c1891f133e335446f833b127221c42d882d486771f742e882d589ba166416a42f38db6331c7c942d58fa2183437d899c854b26742cc89c8833b01740ce8942833f23a41a985090636067c480831f1fd204944ba8d4715d22e2a0cfc8e906a60e9c5a58ad11f0e04cc007419d833e1dec1a9837907a601740ce893b03ee01cc1e3848b0bde3b3c2d881c10f9e1f5438786e50dee1ce449f893d0eca185432f827705fe0e8c594810f010e0532039c1f71af60bdc03981c10bd501ce02e8072833b067c3bd83d3033a0a9417982f705aa0f1c46f87dd03421f3477c806506761bcc4e883198db612ba16ac77b05a90b8e6bf813f17190b867f488f685ab142409e87dd03422b1c3e787cd1df201dc27489390b621bdc3798a13033224fc63384af0822237c22d806703b624d47f4805911ed06761e981bd038235fc0ce8938854b067c3bd83d300ba0de4594807f03410a363bd87cf0b6217546bf807d021e383a0d0c7dd0f9e1f342ea8ef6833f067c48f893b07aa0f5c3b481f70bde3b3c0d083c709160a34147c4cf0a1204f42b1893909de046c5bd898f029a10ac2368459006e125c49a428d91be16c41eb83d300ba14b43bc87cf0faa1c3c38487170dca1bdc37d86f30e7224fc4e8893d00da1854257865f0ad60dfc14285c916e23b0444d41a183ee17bc6bd8eb50f46308404687871d79067e0cf83d3123e24e40ae88df10e216c43ee87cf0fa21ddc37d86f3127e319c7628935133a35f20cfc3d3033b1f745634059961601620ccc7671cb506060808b2282ff0e9c1bb415d99aa1cfc68a407387ce01cc43741259d6a0c2c7b78a3081570b5c7ef40739d6a1e8c3d28c210f0e12dc3fc405d80e6250402e8c1680e71d8c3db812480bb1d8c09287b718d6237c3b1812500e625043b186f502ba049449e848b00ba02ac130833502fe06040cc82a4830309842d383351aea12bc0c0819b0182067417882e70d760b6416a807d126a13a402cc059013d066e1aa8ad682ff1bd405582610b4e0cd402e817f18d20bc20bfc06900ca003c0c1817f00fa12bc3648d88815701743b186f5024a142409e88f70336096c0558fe904060664146419b8ec6122c0ae893d11ee3e7402e87850e3e1bd409281a1047e09b400780a1016e060c0bf8cc7106e10ac0cf819b0332267465084af0d923df20cfc763024a057449e87850e3e122c7ce8837086224d4271805d0a1204f47f48c67033e1e7c35186c90c620bb428582db0d6e30143df807d0bfe1cbc2d88df900fe027c2fe8cab090e150c49c41a18dea359420088ec81571d8c245815d127a3e7402e87850e3e0494633819f1f361e7c36488370c620bc431d850b063630143df8d611bf2171202ec48b02ba24f43b187850dea049402e825b06aa02ac19a8d7518ce0dd414781a1054b3e444ce428f8ec61bd412d8355066a0dd406087850f6a100409e81ab00ca0a94440891f07f230143df85b10dca0b8408781d900fa0b64147831885c31d8c5da8384854b002c1d3829105920b2c34f805e81570d5412d8509027a23dc54f80ab1fd2080c0d0828d933a331c7c840ab98ce18a47ce871f18ce3e6c3cf82dd1aea20dc31d8b7280bb1d8c37a81251aca01741308dd7066a3fd47c386c918cd017637a8d650ec61e140ae893d0e3e122c09287b5080204f447b8f9d051a003c0508837085610c449a84e311da08fc17181db0426080c4ce805d198e02ac60287bf0b621b943cf86bb0e5a1cbc48c86930c060fe415281ad05c20c6248cc4e30e5a1cbc3498607092e08bc23440ab9f3a1e14201850b056a0aec30c803f01550b8e11f8763024a057449e87850e3e23dc2458f9d014220dc218893509c610ac284813d1fd2069c172806505c61e7c02e86310a1630143df85b10dca17fc39786930bfa24fc24b845908d23434117891e91db04f46aa428d84da3552055c3dd07b6204469083d90ec63b0414687f30292185427980aa90670e9c5bb450b8ec61e1438f86871f3a20dc201883305760ad4285803f0e92348411587f2906f374c6f786411d8e18f2419cd5307b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31406a838704f20a043f8887b08be14e43a1863f116a1902333c11b09de14e44388387176209e4140827d0382343c22f803f1d8621ea32cc683171118c61408fc504420e1c1818ecc8c331e1c411460389ce1cc22ffc77d09fa1d7c1aa8cc88bfb3a5429545c58b7214ea2e0c7e5165916de0698d928b5f14dc29a811f1a1d169e34d8ab6814f029c3a4428d896a0a322ccc1f7078e35ec17b8eb50f4a1e8c74385ef096a1e1c0e08fd08ae7338c6b6456b8f0a0f1c5f28eb5194a1e822b4cf5102e5158e01983748a870d4c1d38f528a1733e458d45078a0239ea264cb5b001d12c6539893c891b1e54727446384d21a6c16943f98432279401043e78ece116c33f866086430d4c1d2839a85c706d4816428f9f021bba115c3d71b35074e3698732830313fc257417986b6332a0aec69f04ca11145004125953633ba039c24d1529017602e894300ba01cc5af8a4e822b0f4447b40c799fe1eb2039c941012a031c5ac8509027a035c4cf811507a223dc03981db03ee3fa405bc599127501ce04a80c716b21d5c3cb8795133e045406b806d0302362c3a58073080204f4207831b0db62d244e882ed1ad20db403c807b061e2d0c007815d0746088c05b81a6822b025406b8d8b080204f41fc40c7812a031c4a080d7878e237a063c941012a2d6406b83530ef60de4039848b022a23dc0638d3f127607dc71b8abb1f360c7409280c1171624f40bc814d1bfa074c40784ef16f622341f34179863a3e6c76782b3008a30fc0bc850d1122223c44684370fe6203c6b785b70d7a22220e9cdfd1ee504960398e37063a3e6c7678d3f16e22e3469e8f72818f02545ac80d70ef6045447b818b0a1204f406381db1fd2319c3ee828f1be224e42d882e2822b0d4c13083a706ee03046b2829114ee074c0878ee7006e052a063c09509162d6406b83530ef601cc284813d081e0c6c09288f71a7e0c743ee828f127213bc3b38b8d0182031c5c5893d022a35bc30c86590d7608ac4c984e30cce1cbc636893e822b1d9c55d87f1022a21ec408814d1afe30742e082b1008a16c422f8aff0f962f14636428f8fba1dec0c585d11de62b1c6f886fb07ea319c03e82131fd104960398261074e0ddc0608d650522235a06bc09516b2250404a8401027a035c1df8d8a81af247c3b480730a120aac1308125127607dc767840f12fa17bc2d88aa7051e030406b87790642043c1ba813d068a1d744ed8d130a9615a41fbc463127d049613082ab123e01cc1fb81250ea21de43bb818106ea24e449f848d0182046c52a8ec503c207cc1c0814b050e27c2092c91f07ee100426481db123e33ec1308509027a1f7409284b10a8615cc2fe44c9923e0fdc1308073081e0c6c24680691f1a3a32258c18b0fba169c6f887cb095e319c37d8a06891b286448f840106ea03040a4811b127204963ee812487ef09841fb87510ef20dd43b0893887ef33ec3ee87ce87cf10c40bc43218ed20e045e982f510ae0c8219dce7d0c7d025604a83e685e719ec4ae4095812a07a428342d59f6624aa0d0c347123d025604a8073139a24ea04ac05d012a1f646bb88de812b250404a81a0854b123439941a1997224320cfc7fb174a269a09bc73d0f4504962e887791de61bec1fb899d039e16bc2a1409580e604dc09288ef0ad60d4c1bc82f3033e25c4039813d06f20d4c17985090fba103420581db063602541fa8c2705aa3fa42748589034102561a980950a15067e0398509027a15ac2e8877b0fba0cec1f98c27133a3fa41528602824b04dc0398563024a103420581e103e6067c25884c8833f01cc20681f303c2102c0cf84b1863a3ad45bd87a30f4a12dc146c7871461067e14687dd033d0a361e888d8833f01cc205831b081a076c0cf83f50bfe309c16a85cd09d2068662d84ae833f01cc20681db02ba1dec77c8353051a1f3403b85c5096104962b183530ef601cc02e813d034225ac47484c90c6210342058dcd03c20c6c18e81251b92351c36a8b8b05e201940d28c27033d18c64748073081a102c6e681e106360c7409289751a8e1b541788b4900ca267c34844c9959a24020d0c35300e6142409e81a111ce1744206840b03b607840f9831b0fba0f4446c831d024a23ac36a8d9704de2e2c26482e905e200a40378091021601e462d8b9083431f740d042d5895217120d0c77b03420fcc16a8c27133a0a944e486038b1240942a145ff87e61dec613899d139216242a187830f450b562e8893883431dec77c81a10fa20b5425841a18ef63be42ea815d0f9a06843798213095e17162cc806719e504de09b85c5125e046c0398d7f17620e04206840b069a0bd40f081f303ee3fbc4c245c5826e01cc02e840d08163ad40f081f303ee171448f45fd9afa159430545c5823621c41c085c705ea228a19dc779158e3be419d90248b5f140c78f450780e6103209bc073026e267c4e6893911be24ec2e8840d03b61f74283456b939a25e209bc073080224e42b1893b081a076c3ee8ef3026e2b1c18b8a04826f1de42e887cb11be1bcc2838c67026e12ba2b1c0731399132626e87330c1a183c26485531349150e3e586f3095e141e2cc8d8280e701cc1f3c05d12850dbe54686dd154501ce03980d9171a0f9a199c015009508ee1ba8d0106e101ce1f38073121a0dbc3bd805d16be14b41e985090fae) (ReplayFast.packedGroup 6 0x24ea2f9c5f3127517c62f8893a8ba7174c49d45d58baa24ea2e7c5cf127517362e6893a8ba3174449d44dd89ba24ea2c8c5911275165e2cb893a8b2b165449d420f841e24ea109c2131275166e2cd893a8ab7156c49d45938b2624ea3f1c7e312751f663ec893a842b085449d47d78fce24ea2acc559127500863eb87e3004119c63be83f70ce11fde13288d88f4f1a2c6e14727867e2dfa38bc1f7078a1e943d185ef15fe1e2425a88ac8d9713442f74021804224ca119cf8507c5008649d87f7004208cc47883c1878603444ba423380420e4c3fb8021100e237a010cbcd1282250c47686cb0b4224ec01280210fee07dc1ae8af30a7a1d4c3ab874b0f221e4c3d384af00da08cc18d83350e46331c38b8727081e0f0433584cd07a62204661844108c923b636585a1004a0084579853d0ea61e443c987a7095e01b411983350e461c9c47b8125099a24f42158249096108ce03685a1172e0bb44e8823300f201ec11188ed1e7606ba3fbc0250fed2f364998fb7128526764ce88ac972b09247524859811221645ca832288df11bc5394b2f888a157452b446f965e11bc6864bc9849218ba5e2cc750c9d2ece1d985149737222413d887b1b492d3e3ef8b9a9453279414a8b4f14d1268e4d18cae932b28a44ca49c38662270a5d5c091012e0bac5a182cc84a30d1c0128ee506ca09441c24b9f8d3e3c025cec69914f1095e12b8e1b0d2a291259ec69d16792e6e6158421042e2ac25ccc307204d2e461a983a914d2300c4f28c2d17ba05b25c4c7571ecd2c0e71683ab067e2c0c61688a2970b188c0074b7f876e2ff2515c4451ba228ac2944b778eee1bdc3e6450b8c3e1d7a1fec50b01e60ff25b9c1d708452c865908205840a0cba07dc26d01f52dc61fb886e96af1d643274b558da229c2139c3a906a609ca5a5c6f70f952d2634a8eda9663153c5074b2d93ca05d2592c6270efe0d643af46a98d52119c6d44b239c5a1dfc0c28995073e00dc68d4b21963a348c2104a299452228a58ec3ad1a5110661db841914ca2816095839884a3281412841c788460c1c0e38b2096370a041a38025070e31fc0de8b311f820bdc0428fce9627378c00743a38efe0e8a588c45d1ab92c262de8d350bd52c162a7854095ff0c2c46e8add0adb1e8c3d2836313ae1e241228f76815302a42b64afb8f022dd40978555173924fe34a877f1c5a19c246cc8d9127d17fe2ff893e891b123449f48a3914624fa285c50b127d0dbe1b7893e95932b2449f4ae999ea24fa568cb13127d2b36582893e958f325449f4293852624fa4d6c9ad127d2aee710893e94ff29fc49f43fd87fa24fa4e5c9cb127d2ade57d893e956b303c49f4aa3964a24fa4d7c9af127d0cf619e893e830b061449f48ab915624fa4fec9fd127d1c4e389893e952b2eac49f453f8a7e24fa482c905127d298e531893e9527365c49f4a8d961224fa543cca3127d2a16551893e8933126449f4491892224fa538cb85127d27a64f4893e94b3304c49f4a5599ae24fa527cbc9127d28fe695893e944336f449f471b8e3624fa4fbcddf127d194e32989f68c97192c49f4a13963624fa507ca85127d0a5e14b893e853b0a7449f46f98df224fa37ec6fd127d1bc6378893e8c4f189c49f47778eee24fa3bec77d127d1a5634a893e8d2f1a5c49f46a18ca61a823bfc77f127d1a3e347893e8d271a4c49f45498ca61522153c653054d0a8e32982a28553194c15446758cea24fa336c66d127d19c6338893e8cd719ac49f46f78dee24fa332c665127d18ae329862a8c4b189449f461f8c3e24fa234c65308d11c16329870488cf194c2334995932a24fa346c68d127d281e19f869b0e6528160d9840c93f30ad404282b690b7011442d49f184de188451f49db83ea283a4ebc0d51c15275608b81e3029127261e18806936b0f2462b40b3816613123e2c0b91c39056e4f2815b14d11d362ae874c81c303843e2801f06d1269602d83b705a5267603988849327155c6124985809e3c324bccab90f5912ee3ef8339097525d61b2834906d207dc0a4814f081a10440de8085002a40aa07dc0fb06e925be34c8ad292d71e243cf47258d6e0ba225dc42509761bec395872f0fa216c4267872518ba17b2439c11703ba0522430ca5906ed1ba63b480d3029e05242898d2d178217ac5d68473010e045c00b84b3087a21cc430880f0fde17241ef86e888ff378c4f08f6508fd25964f08a1d001e041c4b242298f3608a2494c42908460fac53245998b3216aa48cc3af024e0d6c74786aa92030cbc03e80651d120ca2476c06919d90d4606883c91375025604a835091d72c7429487551c3923a61fd85a8900f07a40688bd906ca10441ee83db06920da4403814e894b129436048e78d322752244c1f5007e17bc04682ba854b1494294848905491f7634587670502116c2b783e7180e198c2dd87450c3a186c7d88387060604743ee448d8eee1232096c12d02dd23760628bf291b3187c5ab46a980b615441d78781025e1aa246bc045179d140e01285030a822c442eb8020898b15f45cd4457805a131422b48a38d2a06144d6486f8a0a04a42a3482387da34ba3eecbdf1462204426887f1007a11ea3dbc387070606f40914761888a3a643274739855e25ba37ac5b11dad1b1e0208ed48d2303446c9445f82361da43438249177a)) (q (ReplayFast.packedGroup 6 0xaec5e98947901e36c23dcc639023e0f7c1f083d90b721da408d837b0a6e14ec4ed83870e7e13dc22c8d0f101e09dc66f88550dca3b6c33b87b9008a3b4c59f801b16951ee62dc811b0ed214ec22c811f06f60e1c13b86390a6e1cfc66f86e51db60f7c1f089db00ea22dc42587430516089c33b86ed0d4a18fc3468695120518e608f85b90ed218e408d837b0a6e14ec1c3873f0cb6337a31cc11f0b721da431c878d85021a043a6853106f71d1c1bd85368a6314c41c3474d8b721d0c32b85348a6314c43dc46578e7a195c66f4639823e0f641e985b911ee232449983b7067e1f94357842684d319dc33f86790f1a09a431c890684d319e449e8677197a09a4464463991f218e4481426980b609a43a682d3067e251a3c6c913118a23cc488874d122d1e2e5d088c8823f16e43b4898b157e1f0c570811f0e7e1e343c583830a6a0c0432d84d30bd130ae64b85ea97a716e43264b1187b20942428c31f1b4118f61d5833f0c7a3374210463d99ba30aa253c24701aa26da17dc11b022e1fec5df887d16210b5e6ec8bd30706044c13c87f0845b186431e86bf094e22144d88851136608b413c82d705f60e0a5b6c0dd16d926ce3f98def04860d3464e463d8c3235bc3cf873d0c7a22944d94c1d8496340a53cc3471f82320c1c34a6189c6083c2af8610943b1a7453c46a78d4e1a9452649978762218650e8a61132e2182575ccdd18e52b9622d861508622b1460e8baf0cba2b940df830115d60a3a4c2c69f09c6127a196c993025e0fe453542cf8d2a38b4248427384d20ed4005804f130a09cc167832d05512e46075812717212d6e09380e91d1e2d6c03e401f803e00741b44c5b92123ad43d18c210f4a2b743c384b718af26741b147ab8b261eaa52fce171d5a1fec18e83d50815293633f8e3e8a5f0ecc52f8a4d0a5e003a25cc64709721ca2625c5cd0bfd311e2d88a1b0ba130de2dc8aca985730b410e88d8985309841d38e2d0d2a0cd41654b4d866a2d32613c4cf1cc90c3e17882e9011e07260e4830e86230c441764c258efa0fdc5e1416182c210a2609c5530c112c165828cf6981f0a04340811b13d9300e3b18c0497fb331c3974bf38412087403e4bed80ce36125eec4e90c1d2f3603c84ea96ff08542124b4b86460aea187c30f00f92c8634f8b7e963b2c2c3984b05878e0c2c2b54ae98b0e165c257405780ae30b45b44ac189c61a4c2a983f7145a2f34308849d18623a9a516ccdd043a082459040bb8d8a02ea4dcc4ff0b0a2622460c445203a2c1c11447c1945a29ca3c1c067148d1c8e10e8343084917fe3bb8b4a89971df427e8b048983322421d430781fe2a7a118cae90bfd08a62c880df8b0a12ba033c0671266019c2658b5f0f221e4c257825f004224dc04a83930b462bca033c7930f2212bc58e825f0dbe130411f84cb00ce037c1148e33118203644724229976e24da06fc23f0e961d5c79a822903b6037c118810f20122b02118c1491191037e642893680cf132c12f84c117ba019c58e82ab09821d2c3ab83ad01be04bc26586df0e462d7c0338b1d055624e42dc8b5f0ed613043c1874b0eae1f041e9839b04620c1c01084208997132c48640df875a0e7c7b383e90461019e265890d15722fb412f84c1047e1d5c49b8bb701b2037c46485a3149e019c4dc4bed8f261e4425784cb121a097c2608bdd926e068411f836701b2037c2d1806d137108c611882a2972f13743084b5d957638b45378464963b23dc13284c09373030406f8b5d11911c8e3eb8b968dbb087461644cb84de130206fc93701be237a260c75315721b74324864f09821ecc265872305e1097e3c987910ea62a6c12f8d1d0c9d097e55c859d0f221e4c54d8bdd0eaa14a412f89b91639097e12f8f04963b2ae42ce87910f262a6c3aa8529018208fc4868369163a0e4a5eec7930f221d5401784af0b3a14a258ec0f1163d26e63c889b90f261e446c087e50f6524a64948b1c86fb1d141be86608af71d141be83e68af315e42bd457f8afe16043af4bd980ba23225e6c3f70aa61252569c4dd0b2218221fec55907f91a3e347861f15a52c161fb8b048137182c04d8608972f165c3d94b738b0e17cc5b985e296ff138c3994b718ec61ef224dc49d093612e42574b238b261eba590c07d065e1be439847738abe086c30846318ee618c2374c1eb0dd12bfe34a8b2295fb1dcc6894acb8ed62b2a2d7c7750b5d2a5e2008dea945310047fc41b5836a311a42dc68310b50496254812483731dbc0dc4995876e28a249dc3b7132924a61d68b208edb1dc461445c58eda171202cc07700b11c9e34f87268ae70e942b948ed8aae2dc246cc3ab1251201e3cd8a968fd7156457e43f980f20fe23f3c69b192500863f280208bcb17943f545618bca1582111c5e5044516962f285a48acf17942b344eb8bca13aa2efc5e50bbd17762f285dc8bc317942f0460f8c1e24ea306c60d1275182e305893a8c13182449d46118c2224ea10cc2191275087610e893a8407080c49d4207840e24ea104c2091275172e2e5893a8b13162449d45878b0e24ea2c2c5851275086e10d893a8bef17dc49d454d8a9a24ea303c607127515562aa893a8aa7154c49d455f8abe24ea2fac5f512751806300893a8bf717ec49d46058c0a24ea274c4e9127517e62fc893a89cb139449d44e389c6) (ReplayFast.packedGroup 6 0x2cdc14a8157027200641e981cf057a10340bcc1f111bd055600c81551272076c0e78175857a36da0aac019127204bc1d781751dba016c02a8863166e0a54716817900f904e600c89390f0204bc1d785550272218c59b82951c5a0554535807d065605e60eb84671655055602a821902e904e649c855500321e0409783af1dba04e410c839114d5006649c8781025e0ebc5b4875d0032155443185451dba174c10c8aaa803324e409789fd075e0e6414a827716d21e040bc8d2f039e29dc00c86150eca19e43308459177616c450d8155001e055c46d4155803224e409789fd0cf218543b283af073209dc0e786a90c5a2da43ae866108b22dd42ab893502aa2eec2d8813d00d60af44a18a8f0bb6030455580551d5617aa0aac939075e04bc4fe8399039e34bc35482950f0205e453b800f1226055c13188e480330b0449c812f13fa1aa41d78399052a2da43ad8d2f039e016c4c9878f10c600640aa42c1839e24e409789fd075e0e6414a8b690f0205e453b8467177616c45f88157001d073e05a8932830f0ebc097850516b602fc79781cf0afa061a15ec3af0f0204bc53b82bd058602d448783af0f0204bc53b80b505820e4a161c2ab022a0ebc3c0812f14ee24341c482c184aa0c9215fc021137d0af64d48ac284c724e435482c281c30d6c07086ab128509561ad83af166e141414a8b5a82db0f9c5d7861d0fd9038649a876500aa049c05083af055609541fc816d018203b4074896911e20f0c550836501c22a3c1a487ec84ab015405082ab04c6030407680e904aa0e24316893706d20d941a480e10fd9098e093835b075e1dec1ce83d3123205b41c48b0c84ab03a4556893c82b3013c78940b5816a095416283af057e05641604255816a0ebc15e8255025e1e04537839714ee314a12ac255016a098c093841884ab0af412a85090e4e158431e42bd816a0ebc14a82bd13ca0b4c14a89e504aa0e5c46c85af052a279405a82bd080204343f289408b5f02d40178291121a2e4400743a187d62812131c3af0741095649b82630b5e003c12a80b48b5f049c0768396883322e4131c26301690e865348b2c872f0ebc53489e502d90afe05a83af057e015461683988657016c2af8174816b02d446c832b13290e563b28df285a70e5420f42c180aa0e8205ac0b505a60a544f283af072e05d402a82c1074330b420f439785a60a544f283af02560e54532841e85a70ebc20c82c900aa30b42e2415b8b623cba05accdd0bd216bc0ad83a1075e0cfc64c8b4f185a0fac02a82c905a60a441ca83970d361c840b687d3005228f42338561001e02d47978afb095a18ac2bc45e9875e0cfc5cf43a1875e0e8419882c9132a0e4420f43a18ea217a416083a08bd3015461683af0b8b265420f45af935e24ea29dc69d145514d67498cc48a6312dc25a847489ef0864103807c89eb01742848b5f00ce01aa272c21909ca183a269c2f5134d128e3138e1b0ce10dfe2ac84e30c210a663d084b7087d09a6271872883df019c6a1411f841a237a00ac5b9028e063409e8015191e047c1ec83e107be11420ccc6d514e1005600a8940831b23243b481470b7206647928c8f023e06341344199828e1da400a811f07be0f842dc852d11aa046c438869113b62f9c29b853b12ce01d4276873f109622dc66f82690cb611ac2b381990a4a03044db87390295066678d86a30dd9051e2dc8147002a066414c8940828f07bc4868147002a25041bf84a31192046c14c85c48947237c49b8935174e15743ae8fa314310dfe2dc811f07b20054486814712821da4792826912660dee1d988c885331da42dc8f25023e051c045837a84d316e408d89db06f614ea0f7c769002a16e40f7811f07c216e43b4890d07be022c407888d0bd607ac2f484f50a5a051c00a83d906f6171429a8c0706fe1d0c26b84a3096a134c65b8469053219844a888d5076609a21bdc5b906f60f7c1f08d0f0e9a195432d853089eb1da42dc811f06f60f7c1f084ef033213dc286808b0bd2195c2598b00828f00544a084f5023e0f7c1f085b90ed2051c79244f589ea00540c6894089eb00542dc876903df3c944a0418d823e0f7c1f083d90b721da465b85eb011617a43528c9709a2046c6568a30828f1e142dc85eb182e07bc65b85e9031a1a94268814714610cae19589e48533047c2dc87690f19005600a88f7023e0f6449985b9023e0f4c1ec87b9002a13d41db829889ef022c277850d195216ba27ac8cb11861f9419f86af08490f3651a88cb0762230a14cc8f712661f945fb401984d62cf200ac639023e0f7c1f085b9002a1a2c00c880f00ea16bc44688b70e7e337c37684a3189900662dc80191c71065630f8648802b005414c40e78d4a1bb200ac5b90ed21ee431c879b023e0054045c5e90033022c2f540158b720f7c1f083d91ae6203c42a8801002a14dc29a837f06460ae423885e8802b01d445b880f10aa219441687fb0b721cfc27b84f519be3da4191817d0dda128c615801505723b4c00d8019079a065200ac4f7105a13d40be8f6909de219440e880b002a039c1e68063032920061f083df101e215440083d91a1e17141bf832312b50a6608f83df07c20f644c5880f10aa352408f83df07c216e43b4898b0c720dfc29b853b09ee0a64687498b8b722f4c72b4299823e0f7c1f083d90532))) (q (q (ReplayFast.packedGroup 6 0x27b40de87690cc6088408b813d00020f540de82810d021da4129847f102a2064414887f0bde1edc22e80a308e226ec20182b884a71da420484051ace297c1b284e70fe500061ea82810002101c0f282b51ace20fc1294001850211fc40a8075103220a4421887f0bde1edc22e800108e237da23fc851010e17ba189c03709450a6649d868113220a044f681bd062608fc14c85c112650c4e15a89f905ee251a14cc31305310d861d9847e86272504189893318ee24ec36a868113220f4c08b8769041a12ec54b8943002a3c942d88937127215441c643139276106430e873d0e8a184c140868113221da408b813d053226ec27380130fe220943db87dd0f461da44dd84e7104a1edc00a8363047e0f4c36a8361062625444ae84bb12de23bc62c896686271704189894486c3261c2e08952853324cc49d81170a5e243208bc8c9181e0a6449d82810d021da47de89ed0832198c4c881170c2618744b482f712ee1174022885b047e1b541b08d871e510d8617b811712b63bf44a34299919222e449d862d05021a043b48fbd13da106433189910e7a1874340828112d20bdc08b829908ba21ec43f87f1103200e40098dd485330bdc08b82810d02216c14c895b128e101c5b04299808a02240468b6108fa004c3fe8c0110ee20f412980d906c20a6245cc93b131622e44a0498b8d020a0446487691316259c02e8951083233743a1861d1f7a264433183d312d20c6c68a8b7f11dd262e49d80670fc6291a45cc59300ce22e24c1c591095d1ad63f186d10d32138c5f687330e522ba435a89f292ef21ec43f87f11032004c68349698cb2359c706495b828204fc0098d7105ee2efa49dc2211279247600984e701c924662738e1291e30d5c0798b8a91cb0d547c448db8e420f8a46cc6e30fca0ce45738f5691a7252c58f8e9306b61d7a19ec9e11c5505560aa833c8e3f1c7c3d98af10e3f165c5748ab91e8d12e6346839d8da612e20e3c1c7073910de21b8c1f0e3d22e63f18d84912b164c3d8481d8eca260a2dec4e31039070e34d889483731a7413289a4836b16f41f08dfd037206d40e148978ae2183a3e9c9e917da225c3e9477389c61dca45accdd145a1ccc30685cf065d21e67a58ffd09fe131c257487180ba234a04bc731097a13ac8068079012e215655782a8909f11646864487895e165c243484b8eca3f5a19ec33d1359211e22d87690e7a1cfc61183e6903b13dc3074811922e1a14488480f8a4e10ac74e40e3971a2dec00e80e290033e1404588108fa7019c4e5478f96ba38b453143819da60e043c783868d1301143448d188f73022c7c28a828f1f37646b9478d866210a221fcc89087d1d3e2a689fe8e7323fc4618da911f907e62da8e4883cb07940fc88108e430c0c52d46af904a1eda04ec09d09d505ce0b88f4f02e509663aa87910f2625ec29441cf84b2073a0c6c18d11a1051e485814712291aae29486ab0a550b4e3c082d28d5713f42b3404b83d603641a386e9177a275c025443b83c60f8421d413b8a0213f409d42d78d0e1da414082211a1a3ef422e887b05ae1fc46ec830304860e1c4fc82fa8d53111c08385268d230cd434f872a87331fc41cc468b96ae2e8a156c4fd0efa0ab233ec08d1a3d19c627e854d0a49196e2ac89b88caf0f5454e40ab868e2f9c5fd81bd10221fec42787f100e602aa204c409080e094232ac1f1081e1034576808d1796053a21dc117037216f40e140178876007400b814e8c730174035462b8eaa1fac0338cf08bfb13f42a88c0c8bd31a143b480151a120f7c2da87bf110a0c04375887d1f7a0e0c230834d0fe610bc01d84788ba718643cf86bf1115171642487388ac714a445d856308a916be2d8876c8ac31e1c3c488848a7f1d0c279850b98c620da009c01300360ada273c34f1f7d128e18d82b888331da43408a0287fb0d3c59343f990f220421cccd731b5d0e5e3458d5e8727019c285439199ba0e2621183890841071e0e3842087130824197434b83b62f3a195c42b0e9d0556716869702a90c9666e8b20861312dc25a847c85a70d644bb42c588ba0a2632e866106020a22161c8dd108e0d2477042c186c62bbc74f83490696007c45a42bd96be2c8a135c5930ab217f466442638dd609fc1ed8f110cfa1f0a12ac6970945073e3118a1c839b138c2ac83fd08d2120a0c3c4ef0b7229520bcc0ad023613ea0baccdd17e6109a02cc4e700b1055e0e6858282ab0eac1f58c2d14ca302a09cc335173d03861d483531631013e33c8cd280330ebc09e8939025e1e0453b82bd039e00641e981550aae154407084671c5a14fc5378b371bc201ac0078345009e04e448e8939025e1e040aa855701c2119c71683af14ee29bc0078a6d003104e61b280c11549038649c81550aa204e400c835b075e29bc14a818701d60304716812f0f02098c2a585b10aae0f4c0e782bd02ae05d40708ae106c905d648980951239055e09c893900320d6c1d78a6f052a061c0758e2d04aa05542a88557039e1ed407089370582236a09cc939025e1e041d78a77001e24e40978139039e0ebc135815702f205d2135c939009e05542a88019039e0ebc09e829507e60c24164826b00d6250a0bac1cf127205d400c42c1839e24e415e81550aa20254097878104c6152c623894284c724e43ae85050f020ebc0978a77001e) (ReplayFast.packedGroup 6 0xefe3b4871e867b08ec1df833c8277198c286824b0a7d018603080770275085610a88de890f046447b83b11219117e20083b7146a23ca1fdc5910c190f961fd894a87c71d5441343498d760ba2199c1e1033d0ca64dd828112390c8e3ec87aa860713f459841b9866206e212ac25511da003a17dc33303b6043215dc68700ba0aea0fec7e51eae1ea419c86d915ce25e20d9c79b0f5e1eb42c386cf090d012614086811ace0ae44ec8dd9106a2094401834f1f8a01742078aed036607f402487dd02450be619a8b2085af09041a48362856f33743b942b586ae0bc4014800e85070364683423389aa0e5c44982f5128d02ae0128b0904661c0c2da81f90606200404580750fe20f8c45b80ab050a1bb2119c885117a009458488891002267458b881681fb03f44e78c190a4e19cc4a782f0841b2a5c10688c8817b1c0c2da823281231b643d68a25126e13d43c8879312662364257403981220de41558943027a1f7c19c80390dee0ad479183bd056e0fc455883ef082a1384032828306da0dac0d781a71a1615dc05e848d095d0ade3ef8b7709761b6c4cf42b58dee1f7c15a8ab10fa216c474388de856b1bdc27088df1d0e16c44cf85fe85071bdc3ef84e106720aac108832913be240436483bd17f2267c2578fe90ae217fa01cc33912861f7c2008001050600e415a42838dca0a04155846b008a19643508dc705f2251c39884bd00fe13aa01cc7690d02000419c89430fbe0b5c1ae86e50502100401c89d9070e0f4c0de8303084a1f441f281db0b620a0a01cc2811f7a1d141a686610072371c15c82f912ee251c22e811b1eb100e614087450cc20d343a38fbd00720acc6d68969023614dc7e281c10c610ad634082810ed237e415b89f9056a00e419182fb1d7e215a16bc379121a24f40d08e5f16a6117c16b409192861b5404884010fbe0ce438d800105021b94397872b099e1a6449a80450cb2371c17c8853128d1c6e346871a897f2f3439640919266250c048879b121a04445d28a5e81230de4155813d152609bc00086e501220efc4998ddd0b32237a048c26f0daa1f7c19c872f0e560bc425f80910d3213aa460c33f07562bfa45cc10712961d6c5c546d3837e172216bc68705ae0a0460e41d389ba074a0cec2f716c2053c0ce8041134d120e2ac84e30d321114241865b11822c1c25784690da628fa017c6d51402191c7ae802f14ad22be19a826510261b542d38bab09d513ee27d888490ab235402e89668d071a0c71f462990aa0b4216ec62905ba1ae243cc69b0d8921de33c8c2890e31a1c2188836819713cc065850e908724cc1d98bb317c11cde1378736907f2484492805d118d1fee3fd8962907b07d46b948299166141c294482789fe146470e4819820e09b45ed481584da096c7494507953e141c1ba47ff86da1ff6136825b1d2619ca3fdc87112991ea63c88f468f070d5c73d477984b6323238fc06b13b2195c1eb828e845b0f1c5b68caf01963ad411646b58cc63e5c2894663994e144a15dc619086e3f1c3d28c211d5a3ad464f8d1f0c7610e444488050bde0794024831d057517463eb871e817302e42e8404b802a012a2e8c7ad0f661e4457445c1874e21822cdc0ff158514ce31488ae866703645db8333179d14be06c8bc089e30c041818bfa84a70a041298bbc893b0974474447f9242006447c441984de03fc222831313e221e4327438d876614541838b1281132e34696850f196220a44138815113a17240454083992e020c04482b8850700fc3268d70822f13c43ff8cb080d7045c000806b0aaa1da420c838d0e7a16c42e887bd1285081e2e88942839b1d1430e8e1281731ebc2c38cfe80d724ec49c8001022e02e42af806a81731da43408281040d01ae035893908d200042718699039a12542158b7b126d01ae486806b08d202e40008117027a0a043b48c7f08320f4c30e8283078a252410d8cdd13b90a0e1a383631376091c48c40b9817211fc141402780c2009c6dd894a8507045c00087690d020a04730849d128a086c14184a39bf631fa24ec6810502212c7b5428399ba372c4a2828312bd11fe00081170abe138c2418c7f083208841e9873d1ed6253466e8001022e253451c89dc8173106430a80b886271d6460c8b2e817311fc18980b912c511fe00082810d021da466e8dcb1ec21064331873d0a661ef423f895286271da434082811cc2000408b86d5017225542af84e30d321274189873281731da43408c7f07a610641a382811cc2000408b8b3908fe02e410d89dc88ff0f1409b40b983462384530894480d711a4000811705021a043b4806b12e239844ae855f09c608844bf84830172259a238c21b08130ecc57540b989de39844ae855f09c61a643d4406b85021da4204806b1d7602e449c8681040f398449a40b99272000434080b905021ad4110894c8173000408b87e30ee6164c2cd88df18be24da035c409044200043f1811705021a043b487830f6a1f8c09e896d122e39844ac855f09c602e40358a39129a184430783b316e502e6271855f0fc6164c07f837f0c1202e410385e28813000414cc7e316be26fa129c24900262c6a08ec7791285000614086810ed227b420c8663132206f430e829907aa000408e853304a6101c2f542539ace0ae43f98eef0ff5000634089910532106430e87450502)) (q (ReplayFast.packedGroup 6 0x237a074c0e911bd03c607888de81df03bc46f40f781ee237a2cfc59f11bd168e2d188de8307060c46f45e58f6a17921ffc7b507fd1b5e3da87988bbf1ed42ef45e18f6a1782361c7b50e09178e3da85e28d4f1f544a146a58f96250a345c7cf12851a0e3e689428ccf1f444a145d58baa250a331cd8d128518e637e894287e30fc44a143ef87de250a1f9c3f312850fd61fa89428baf175c4a145db8bb6250a1f6c3ed1285173637d89428b8f1bcc4a145bd8dee250a2d3c7c9128516563ed89428b1b1ddc4a145878f2e250a2c1c795128515b63bd89428a87153c5064537961220020dac76f036913d63ba866689cb1dc4572417586b605d214fc3df053d13262558ae6833b00240ce419f833e1e3a25cc7670d4d123e3b5874c891b1dc452644778ee21a0a0b8c3af02e1015e1d480568833157420c43e58c3e12e21e0c55f0b790e8612e848e84e71a6c139437d8e760df21b4c2610e950a6e12e829a82ab0eac0aa4325867e0c92187c55f09c9026604c830e86670cd42d343239d263c1a190c0b514cd06563108194859f161c23b41c38daa070a161c3ad07410ace083854284bf1dfc16742258efa23b20f9c639126d025604a893681af165406b87a483c30f0c772419f80322aec2968464833b03b43314043808621420a0c05d07ca24da09bc30b1c2e0c8206ac13701aa250209bc3c100ba24dc09e825f064503561e1814111ba25d406a80c11a96237c3cd805d126e0f04316813d08021b5409b8677033e1a040ce823f0fda19443628649044a11142278a9b0ea61d6400786530b1a29740c188af0ace160c2eb85e4833b0f0c0a081f71af606744e6419f87820f0c0a081f71af627340cc823f033904de1e1814103ee35ec4e68137033b3a8c42e4137878604dc1e1814103ee35ec64083c3028200944ba80d5078208fc0cc8d7b139a0bdc0cf83d705c60acc16187170cbe1e1c35287a08283009402e893707820f0c246814114460da44dd8745047e066433f819d0822102c0f981e10e42305c594419d891a009402e89370782050451183c306d208fc0cc867f0e8a18d40ce81f3066506761e183c100ba24dc0a0848d033a1032246c48d126912962e68942891b0f0c02e8937091a0f042ac89891ffa1d64060876114461aec5f4448d8b2a123460443c196ce24f42b688df00ba24dc4a085a109490c8e46486d91416237c1e083231392250a250cbd9126d0f0e36b83c311be0d74250885f094b008457944a18f221b3c50583ba86433dbc75a86c2838f0e941a981c7064111de3eb8e28824b12ac09243c5861225021ddc309128224dc48684f5057d0c26708893718b624320f2c38305ea0792148c8cf1a96244a028c36900a20d8a090c3b504c204820b6c3350d2a0562051c04516c205340518f72828b372c4a1414181a2237c06283c5090620d42ca84650282051409f829107760c2423b816d1d6a26743c387a282db2e9425a816c88ef0f143d2416d82da24d2184c1e1004a15b41e28c170f4a22a444e84770b8e0c242b087a286131e8c39f853712ae19fc1844477894212921ddc3c518350a461e28a591bd105060128483106a11941e28411081a0bdc0a0814d010a067c1ee81c112863a0c52c4141878a103409e840106ba120c41a841105ee0c6c06888df018206f40a0819f00fe373404686d50d1610ac227805f123211dc34d826515320b3432483bb052a0a443ac84c900f911de47f88fb08b611da48cca8d11ed1a2e3f388f682db1b5406280d5078a21f475187f3117a08fc1138a7102da2684215868a9203153c27e869309960fdc50785b1021e17b40a684cf189d15b62b683c515b915b61e2830b11ba15b245ac33f19ba1f0a401c02114491c8e66e872284eb09d4745474b86620b9a04ec09d0e51141e3ae85068e33149470f85068dbb13fc2ad85850a4906be0d788de8d871b0c75745cf99ba2b020d4c1a911bd172e2a985cb0c1d147e1d28cdd1b661b741c8420d827a083463b422f9f86237a0cac6cd129505d609984fd0afe15e405f851f045d04c666e8a85089e065430f86f90de22fcc54d84ff0b0a22d4274871900fa173c305855b0a9a147c23281750efe218c56381310afe02fa0bacab7077a1d2c4018174897f2e6425f9026902b0c3435c458f8b1e237a070c0e11fb2049c3bcc779102a149a036c06d11bd23be3c28cde91d31f744ae48e18b1a237a46cca4906622d0c17348578b2a30bc46f461d8c3a3ba241ac0c101a212ec3384827924a249c69288c685b70b6c35c48258e661cbc35086f89047172c609481781a6034448948038b9e28223f1c77d08c91f7e49b863912651f763f180908fb3034c28947c3843626aa3d5c8f900ba23f2000c1b500021eac3dd8c7e8f5711447c286eb0e7a1c843e147a9921e3ee44a84773996e254238dc6f90e351c7e0128d788e371d443ad82970d2a19b2082c10511bd1bb626a85e88cc7049c0b9463189fa153c7a5449d888a196c24e405786a6208c3c080568bff03045b5457788621ad224dcc4b128512662ab805b0d3e12643be83f70a06126a196c6130c2a24fa063cab9018d015e02b832c841f083c46f40f981f2237a29ac53511bd02e65af80b88a7f090413c89b71b7e2f9a12ac77d04a912ee2ca88de82e313dc0bb817100aa2c3a246c0d111bd0a6e14d82d919a1) (q (ReplayFast.packedGroup 6 0x2352172c1a3122a349446242d5987207560a284c703aa14641d241d5803a051416a85710aea16142c4849b0cce1a942ed84690ea20b940ea8937061e2dec5c6842b018208ec271855f0c1e125c0b38370861f007416a85850b1205142b8866705ca075449b86bb0fba1ea42df8c5f0f4a246a0eac01d05aa15d40a285710cce176c391816303aa0fc4394832f061e2ee2172c6bb0fba25c44b082e51292068c0ea891485cb1f745288970850b07a425d416397e60fbc172401d8daa131c35d87dd02c6124c2d68963003a1ab402784af122e31842c4401d898e16b428c816312c625643ee86bb0926051435d83a512da1d9c5c684ef16f6007421685f3158a116c2d885391dd6199c2ed83d3125615ec1c182850fe615843cf45f3828a131c24d88988b5b051426385ad18de1a1468b85bd0a321b4447d45ad926a058c2d68431126d16b635d8b63126d124e4ae897f12ce11c6342843116c50e96103811d0d490e3e103811d0e9d0b9666e85f30c4e2fca0eac6bb03aa1f743cc83ef047332dc4a041d587a6013c3918413082a08e439488f70472013c66e84e30e620ecc1d28163126e075426386c9095e15c42ba85890b96183c35284930ea2027c172837501821d944138281176a0e0a11cc16309c6337411c85cb1ebd0b56263889883ab1b2426384af02c624dc30082d50d1a1f7423881d50d76162465b88d512fe25740698f8a83ab337426381d5095e15d424d41d58b1a180416a86950e3a058c66e804f098e1f7425686b10e2e16b434181d5071e1e5a300ccdd009e138c349870685ab0b541d9867b19ba058c02784c70d761f7419c8731099e180427485fb0d92109439482390efa32dc46a890712ba1e9c257845917850b5666e804f05aa1c1e19c873085ab337416a467b99ba013c1d8833f0e620b563008c7282c71b2426380de809f1ab411486ad098e12bc49b85890cf6013c0b183b307620e94200870b0e121b9435d87730e0e034c65b85cd17e61c345c689270b96144c36a82d48e1b01ac47b4707879a01ac463467b809e058c1d983b1074a1c2c35687090e0e1b9426386bb0fba235425782a70b0a16242de8a2d126e08e406985cb12ba3e2c36a897e82c7013c35686e5098e1f740b183a9076a037c33d8951054e16f436a81f28cf71ab4263870d02c61c2402783b507521c2c26386bb0fba16b42b886f915ea173427b860f0daa19ea3b9c6bb0f911be61e3893285e71aec528404f809e147c027835302c62ea437c86d502c61f743568709098e1aec49b81f30b9a16f43b9897f1ebe15c41e082f28ee71e941e3870d8b1212ba37cc6d50d5a131c35d87dd12a212bc4a68585126e32dc2de86791f31058e3ee86ad098e1aec25785850b1224cc5288854809f1b5438686ad0e0e131c35d87dd02c61be43da8277062a1e642578585126e20fc3fd876917b21b944a88cb7009e16f237cc1630daa1ab437284c70d761f7437c8799095e161449b883f0ff61dcc47c895100d61f2665b85bc8ee71b9402e81f3118608842de46f98dca1f7437c87730b99058e38687070dca1aec3ee8163062a1be42e687b50ee732dc15341638e1a1c1c27b81630ee61ed613082ca8ee711c436a870b0d5a1c2426386bb0cf6183c2b884ae8cf71f74372855b0aaa157c49b87730b7a194c3da806b124619ec49547b5920623fc27288fa854f241c035892e82c711c436a86ad098e1aec3ee8163054e12bc2de85850ee707cc3b9416389ee1c2c3848707098e1f741308a9106ee03fc07b8163112e16b23cccbf315d5015618b86c30c5201543944797842a10a2339c0ff1e3a19cc5ea472987e20fbc03e47238d3e138c66e8a328da31a542c686a50d0617c40eb8b1c8d73146424d84ae8bb705142ed46658d2a38b416546278b9a199a2edc56d0d49136e66e892887ff15b41f6868a847324dc1d987dd07fe1aec65b823901a623521ffc4c70b122262150c07900ee0ffc3914239996e2e344b841d583fa163465d85bd0472136c65f87310a321a0c35283ef0ae217c481382a103aa169226dc5bd197616341978c4907e2189c34186670cd6161c2c185db095e119426d84c70e5108e62de8cbb04720ce465f4239847214662c38583095d08e633285bd1976163418686a50ae212bc36486b883ab0d5411c851906e9055e0ea81568473189c11c45a386721caa181c3030b46132a1b7c7dd00ce1f4c368868d06de1bc404e4795876e047c214478f834e0bc474281888c071a4c301477b87560cfc45147778b7a2d222a1c4fd0a9a04741038543181906ae03281aa8eeb01940d742698d2609a23b8c94f035d1dbe2c98ce119fe22523b0c0f10206003a3a6c8e114b91d2e07c84bb0a5510fe35982f0807710fc518803b003a34122a3c5470b4707542ef458f8b46163a39dc0d915122eda38bc6250c721a9433a820708c91c16032809e8dfb01b4178458f8b1e12ba37dc60b0136080c03e46f78be217d2379cb0b16a117d63648bfc843f15642fa872f0e661a842de418b8316087a085c18b021501be0c5806e834f069c46f41ab8356237a0d6c1ad11bd080e10188de8427084c46f40b7816e237a2c4c58911bd07fe0ff88de8403080446f406580ca237a0d2c1a511bd01a603488de81eb03d446f41038206237a080c10111bd084610888de8417082c46f45a18b42) (ReplayFast.packedGroup 6 0x17342fa856386322ff2259c563096517f66a88b22836717f44a08b5f1aa206ca2fec5fd126e181e25d820f028a0dfc1354601828a138c30786110baa129405b82d5095e171c5fe45fd91ee083c0a285fd0abe138c308860f05aa17546638bfd0b9a19a4382807c8bfb24f449a84310d0e04ea285c74309e6229428544bd897a0e8a027c04f0c110f062ea83c08b4b0fdc6128c310b4917ee21485f388460fc419745e386620eac20f426b8976156c07c826a8bb3129425745c98dc61bf22dbc3310f2916b625283fe8b3b0cbc4fa42f385e618422c5c5a70c1915ee306804f0e5d13560fa84d50bdd15d676982b9053f0a7c4a345718f0a16d407345618dca01ac2de4545820a124c25d88290ab21dc229ec4c5035101b62cf806d035d09e613c89b08a731da456d44ef9a5208041088e6e89a7084403e44c7843a38d2260c4f717ba01f21cdc3f3073512ce03e8cc7104911ce6b5809088bb11cc22e44b187863ea45fd84d308150bb64998fb704cd00ae17682e9005601ba240c4dd18e1073610a89dc80271a0414084e7002611cc22e81cd0cc111ce43d887f1bb220ac3db40e796121ee203acb0909fa287c2a285b10f7a3e140458075150622dc235846701cd11b61f6856d0d05111e310825d11a50e8e2c687290a320e8a21fc5550baa12021aac0f706ed050634c84451881041e49e8a19020e2fbc136875d0672050447b8039196e005430c86bb0d7e0bc4034802d175a3a1c29389390a9e24d43c286ec82830ce43ae85850b220b5466e84af05e20ba401686b70a4e17ec39740fd840e1a2a008c05d126e07141aa8357001e111c3ad8011089e050439b88e10b0a02162cc894080230714223805d126e1d5c008879b0b3a162c07e84af0d9e35ac3d64011838a04f41aa8357001e09b4200805d126e38ac0428d55002225043cf83c70d7601a419a82f0850b10fc1734011838a0d4c1aa8357001e02142238011123e250439f828500ba24dc3c287870f121e7449e848b01ae3a742f785eb09661304239846d111205344c7889b0da50216223828500ba24dc0e283530eae1d4425883d31102104417b89410f461e2448f822b127a02142c28591095e05142e38682850b017449b81f7050912c622389cd00ba24dc5be84ba888f07141aa840100ba24dc715813d06ae22cc646844705563552223c1c511ee017449b835506ae003c7158f8f127a22cc22389350d0a253c646842b066a0d541788e8b0d762de438d449b88ba2072042c30b1ede2224518889b0c9a02145f185c8881f163431c8583102a19d21f1c66b074a11921eec3431976109a1d1c5bd19761a0a1b6c3ed0cc6109a07ac06901ea06ba0e3c56d07da071a1afc8d512e231542fe433d8b6e1ba2195cccd035d099e13389408583014421a82c084cf03f4133426b8ee21d2a133c90d100607ca118c7af0f6638ec56f422381f21f120e2c0d5121906ee25984c0835b0f0c588410f921a23dc1e1835e81fb2504118810f01fa07cc0d681050b4207141118b230a0e14a4292894f0375088e3ab87550ac507162d088950f66338431581bb8c0e06ba0d6c1f3020a16840d688c903761ec43ab875519c206fe1b8852902d21dc20ddc1f30b4206ec27f8cfe8377041429485251176253c22a81af006605a41bb41ad83ee04f40f981050b421004207831b1052253c0d781ad038a088c03c86d90f621e444e84115923e005449c40fd821e08c44a081f3022a208449a827b0a0e1f740f8840d081e0c6c18e86d9037623247e5891f002a24e42a880fd1e3106ee0f882ab080204f46f6804516c235540a68ff3047e06fc2dc839719d2028a08ac7dd03e21d8c206840f022a06ec48f865508760a7c4d3410f84622504133888104d607cc49a88f7021e09ee07f842d1191043e1a983d306ea3f2c11f88c903d201146f6839711262d840a68277063e030c08783a31a4209ec3f9426b87b20f741ed81f3020a22041a98fcb06e20dd4464823f126a23dc3ee889303ee1ffc18f85670a5a028a133c3d1110108c611883d1128208c413387dd03e61d8c49e86150cf221841da88c903ee2204207863504d6168408282590a7909ae43083b511920aac48f843b03ee103c32a89a684cf1f740f983d104ce17644644267910207dc34b840f0636218413380c11c560db40a78e1b13cd099e0fb840f063604f434b87630802099c0cd800f06ae08ea133c05304ce0b341ba8277068a0e0c48f4231928208c40f987eb112a1aec2c98559127a09ac2008719103238ac1f18a190a460cf42158b250dfe2de2118c94104d623240fb8a1503e608c43c88793095e16745a28938846307cc19589390a9e08c46128302865724f413581f31272153c27e832b0d522862195c4010a9e13f419580c109fa23240fb8401067a1e04701426b83e6157407f8a9f1f962064283826b001e38641ab842b06ea08fc48f80150962089449c432b9aaa0cac2934493820a12ec38c44918a9e1f04480442d8182271c08243739eca0dca187c00919cd0bce16a860f0e5e15c42f185a6831f063c0a642e58d2a2d243f18490809f31a402742d5809e1aec65b81d58fba2502027c7dd028a00740ea85cd05aa15c42c285890782013c1798854809f05140ea85cd003a0b542b883c10b1216143ee804f09c61ea40b185cb126e0b944b8891b18a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3f6675866681d318541408d0d07fa1172071c98d13360d341a7881b01c5031e1e2893281733ab409b409f8b2e031a020c041013e198c05c40b3823a03f204fc09f01d20104331893d02ae02cc1c441578cc602de1988228813f027c020872901d2198c49e84c701670aac243409f813e0104394821d01d20fc453283ef0cc6019405984e90c4a183416a89d0816729943e18065043a13a402c82f30c1a12ec2b2409f80821ca433180e9098e0104074893d0556121c02080e9094a1ca410e83f114ca019405985f1016e027c1638170816701940d580b3035d03a64a088f701d2010410483390082198c0ab83ff0b06161c1f68667038e24f41148119095e17342de86db09ba2fcc30687330c1e16443508937102e154c10ccb8d12290826020866302ae071c486893d008203a40ab866307da17541978b950451055e020866302ae082433385cd17e62772104c6630baa1294197842517e617e4313415780820fc40ab8728821313a425285a70211055e020821d065e198c0ab891e82e30a14257412b82560b0c15183591ecd058e33188f51186026e2b683ed075a086c04d40e981d201043318219118e0fb40e38339045208ac1048bf302e2058c2e6846d0cce1d542c385830bee17e429184af09862ff2115c0410cc60fb44ee4229842a109210fc5c704510866020866304320e241d6891e84330fb448f40e9808203a4464866304360ecc2fd418b8b222e5a0b2c21b0cc60fc40b2872881d3193407441718cc6086c5f988cf118a173462f8667040e23420b2c4e90432081c17941578ac213a427085f50bb215ea074c04101d2198c0ab837b0711055e33183f1065e0dec3cb40e9808223dc10a866313ba08541bc866307e21ca41f7832f08520ef40708589016e158427485f5095d038603281af035603a40b284c50df5026e1b6832f0baa04ac5c483fe8083087c1098041126605c410f80e102ae04f40e28145013604f4130817f123d055e49981710022035409e821f01c2037e486804f87a208ea020c941126605c410f80e1027a01042ac818b066a051402780df0c0a055a020c13d0556062c1e381e919ee08ac20883d5126a269c0a2809b00822cea0c5c3790022035409e823b121905c646480e10736062c486821f127a0a644978119075e156c07c84bb02e2387c15942999266087c49e81b30c0d062e4a0890d126624f40c58607043d08ee082823a843f0a6410f42f98b7a1a54398421f843e0b8e250893284a30f0c128421f927a03844998941043e05142aa8207126e0cd402788070999086610c8bdc809f138c0278b20843f051449b805d119224dc1718941043e0f1c7e38f4505f224d210fcba1121a0f0c1858465043e19e44cc8776843f00643d286bb043e139449a42e385c62502185c20f0abe1802171c30b078e0b8c13083b513450b8e18583c71f8e0b8c33c862b1222317c4ab42e3866a3f1c17187a512221aec590430b861619e410f86c90db61ae2185cba1121a0b8e1e1890906163ad43d286bb0d7e0be410f83f309ca0b8c49143f3924e0b8e4ce81e0856715b4171417f856605fc2b68a2f1e090e6e40680e085c70a541cd42bd804a0d1c5d8853902360f4c13b86670dea2d22158c94508622c5206ec2ab086203743ec88ca81bb1a142188b7b027a11fc3b484710a1a144c6e980cb0d7a1afc3a380dd187e228444482270d5d087e2de88aa840703dc51a837681c3038447b41b3878e32420c5c3c713763dbc0f080c900e63ad4185888481c303840c58d511281062e0708203057a2502070c145127a06cc49980e107ea15b410f87650b7a0fcc0c5421f9266038449e81b3078e1a1c1fa88c903d2104418f831d0ada3dbc20683d31d6a0c2c0c586e50b7a185432f8a3105620b8a0c5c0e1040606cc34186670a32175410f8591172e13840c543f5878e3dbc5f28eb5061623240f48411063a115c48f40df8ab2138c2058ad301be18221f9c3f307ea01f42748109094a158a205c4a51306055a070c20301c2150c20543c1878212ba2a1c0ff0ab61c642c98940881724f407081b30fba046448d40e1840624cc0d9893d0caa05142ad80e1123e03fc1e38be51d6a0c2c2b0840b063a3dbc22bc5431461102e1e3868706163ad45f284110816077c1ea845714621d5435f880e81c303fc2b680e08cab06cc326c93d0c73046448646359792242a2a1c1df07ae10ca22bcbe50822102c0ef83d307aa1a0c147806b0b19080e499893700ba23240a2820301722502101c93d126e24cc0d983c70d0e150c2af84e3040618ac3b286150f4a1aec6638bfd0dca173427b865d0cd201f422c849708ae22fa315c5bd1e8a09a22a1c3c7099b3f1c49a415786fe138c0e5818b094a023c08485c7095e25ec36d84cc8137081c2a184fd0a9a2b4c31284af0b0e16140ab860b0136062a312c5830b8e0e92084c5f50211158e2ed86670b0e160c1fa8562843f17542528cc71ebe087a302c5c70baa1bda2fec755074912ce07f871887831894207420380f60f020d9c4b311f206cc46180d511e6080c3d544b3836624cc5ec8937040624f45ec82c185822432101c14504050b0634383c30492035459a82c084272d7c2fe42038976041438c862b0a8a141c54f8d550c0a080c1098783096518ae25d814506fe138c2ac82030426182403e84a50c4f) (ReplayFast.packedGroup 6 0xec419f879682cf03fc78e8c7a827f034c0f58aa681c7230c057c257001d02a63fc89b1105e05ec057408f9f7a044c14586c7109100ce49e8679102209540cb8033152902263b183470a7e129c1cc4063860604fc265405981e2003a020c687175a07ac2f58ded16ca341c0a48dfd01121afc26b888f101620b403180a90321004e0098059008232ec0be404181c60104047819b0072004a0a1c1050b3e1134414413f91c215f40d4408f8026016465d808f11ed04ae1d888f681c7004c02c88c9076632ec07140fd886204ea049c401079a024c46188cf020a2fba049cba10256338c47e4059921a024c02c8d4b0335016600981830082024c49e8013027a016415583bd027e076c1008211083a01f41f685cd01f904fe19c8ab280b332ec02c81db0402084420a807d0b9a199c2d885ed099e04fc1d588f6827f0844100807d0b9a0ce465d872f0db617d420a8667027a247c1de84af02ce1bcc2eb8469126a0af449c4059867232ec21283d307da1ca447b891f034201fc03288a713ae016457e893505f21a14267813f0285059e34a81688127066c009893d0356059c48682490c5e024c46441839976057e19c815e812732ec0494167919224f431c890d002632ec49e81ab03361a1c00983ad0492068408f833b127a06ac12483670182004c15586bb13ba004c39483ef0826060c03284ad13a1037e12486870325029605280df00f611b40b38666835719340d541bb8b9a1caa0d5c0130356232400983b711ed06ae65d809302be0cc4461419b88e62502049c15f023e17ca047c26106620ec44e184290e520264047809306d21acc46c41978d2e26920a1c34713ae26dc4ea814302962f9c45386c705fe17120a1c2450236044c3f8887b0bde11840a1847a827f04fc2f7419388de094a0c1c01307e21ca419780650f1d05f60e3891e82d7080426941698b7a32ec1008211065e12f20b3c7570b0e2da42ee415f884210a410887288257100410140e381c61084102842281c70fc42ce872881bf1734052c3ad07da15b44f283dd025601f2040cad50c5101764598ad6804b038c4a2401388e625044998041004a017449b801101aa04f4009859901bd00964a089330026010449e816702be2324342802502d2066c1558a510d7a1afc1e38eb5111620c41e38eb503e216ac70b84111dbe02040cb8193014a05f20b4c3c702d22942012cba1121a1a1433c8677078600940b4c637183500961e180250f421d041b1823f02d100961e180250a120cd40f0823f049a09144dd80e50b1a16f414980a109ce09dc5c782cc82bf059c464816b0556057c66d81830337243413080ff00e23f644914183878e07c420885ab05ee385c471415f974224341e18add06c608fc0af8169923e24d41d7813882bf05a45d0890d0d7e1af4155802507862b7475a888904a23abc76f815f190105ae46482ab03062e840b5418383e20f1c5c985ab0bd63cb417b81718382269a0b5c169121a3cb435f86bd07861e8c56e873d06c610d411f863b02d6330419a82ab100a011c48f83af0032116c332416b87863ad470b84b107aa28c20b4c8c914a22e8470887a482cf24dc1e281670d7a1afc1ae81690f1607c41e38b930bde3ad433e416988623f1c4c08b6b0a1a374c1e3801b09e619bc4424167878a23245288ba082bf101c0f241579f3224da0a8c59f029b2384257413785e20ba403280690a92278a096c19b1ab503ee5578c8c81c712644a440a380e20ac2009c47311ee250400989330146166402040a3802624cc02e89370082004449e813d038a041411d850706ea08fc05181f70d0e0cec35f86bd126a17bc2f584890922347c2d98938814700441ba823f06f20dc40fb813d08d601141cb88930ffe053417a831f0ace14b46fe80a2811325ac2f7861903763a7201ac1eb0bde18640698b83086e34b40f38d1e802723dc4a088c901c600d47f88012806b232407189330026010449e8035078e022201ac93d008200d404440b9860e03fc28387190a5215744a780b9035e1e0c0b48354817303fc38c855d0a0e06fa044c0b9123d00d607f893d0082141c3438d8b123e02243ad834506d628640348c19126a00d43a68719101e24c42cf86bb0d7a3cb425782f1077e103c663846503fe04b201ac16902d606bc28d80348113247c18380ff0a0e24f4343837501f608fc00780a1026e1aec0a889350aba38643a6842b088212bc32085830111054649e846b08de0c3c0b4855102be01b42328a3b03060f0209bc63f1ade190c4b5880f0c2e10bc2ae893481c724cc49e8f711219031e66d890e8113184c30a858d0ebd004e47b80c71266004c020893d128224dc18488c903b617bc21b83530ada0ea40448a6b02a23f2a063c9411266004c49e8937008223240ed86870bde133c48f813b057610ac21889351b1605a40b3849f092e213c34940898c3201fc10583c71d6a3f1c68f4013802624cc4648e070775012603288be8027031c49988f7127a24dc0208941123e0d7434387690ac210dc30c822d119203dc15d813b087210c449a801307a60f541eb8403080a17ac2f7804900d60a041478087057101262d880f70b1a1a4c09b86a712721d4c6d58ea90cda08fc13b89f8802724d42b0876912fa038c49c813700923f14009831d1bfa022209bc5570d2608942d2853d1599)) (q (ReplayFast.packedGroup 6 0x3ea063c6f90f4501c6009805b003224f4015811900e2215c063802b06ba016c009812d825a305a038c013127a01c425980c715ea3dbc35e8de517ca3ad449e8013146215ac0ef84328233006402d80fb8026232449e8b05015300ac4994071927a0f1c25980c680b703ec015c05b005612ec15b804c80b7016c26d802a80b7016c00c893d0056156c0388635136a00ac2ad890d00e303fc1d98de30ef20dda02dc93d005604641c680a8805704dc09c8071027e004c2b9833919ba016c27182a10b0a164416a872f0056054e35b84ae827f24f409b8639027101c609b8071020f15cc48640719192247c083854d003201c409f893512720114029811b031d04fe083854d003210040f38873027e046c59f8934827f04fc4ab41078c9a0064038840102ae041c0a987fd06e9055e38c81538182079c4398935027f24f434380130ec60a7c6cf8045167e044c2ba4139921a08542a24137927a04640bd893d023204e446484bb0672085400c8935026e33740608229035e01946164139927a00641558119067208541ae83bd19ba10a209bc93d04920d9c49e868704921d14449839716c210d417a88bd10b104b637c84931219044640c832281f7004c071c267126503761e4890c81631f5c579407180e22502054c91b00e31f5c2c9823080b7156440c817b19ba0ce41bf832317e6087412d82d905ce0ba436d806e80a7305c009401991ee004c02982ed01520064038890c80330064054855b066a075402d80ff04c20ed433981671e3a14944a78a9105920b5417585490d29016e486893d19b60136107826a803302a42ad8335075e006434f805b0272373c07d8984803302a400c852d075e166c2ad8053066a075449e8465065a24cc48680b10d2a1dfc5648e2d02da1c4c0c2839f02a60132058c3c3075e006409e8013127a24d456581b3175e123418087bb036d02be372849a8153004c02988c903aa02a405789330022013e0278933110233da054c053015102be051890c81533054051c8c901aa24ca029c8b500a501ce36486f11155014e02989971219014e0ea88c900a618f448f405380261d8c66e8351097602dc10a83d3180a3b642d8860b0a9a24e2023c34700261e1449e87630c2a1d2465b86190d7e15c407388851c1205e440e87bb0709009649b8007800e23da011c6850aed001e039802500261e1449e81f3000e011c01184311f8e2dac6e980c10ba62fbc43688c51e620f2a011c01303e600940398007008e008c02989110146248a029c3390d3e02a40578b03121609841d88a7b00a62a02057c0130f0a1d8c49e879f0d761af435f80e71c12207437286eb0e5a342426788528153231446380a384c235b2011c0470672004c1bc8023122223345f78261076232dc09f86bb026e040407780ae8047011c011813f127a004c65b86bd086e305c3c2876300f715c403d40238d3e004c00a8379067223144688bef04c20ec453d8023148a028c071877d052e141405881908147004c3c2854906921e7a023c33900670bec464400780e6009400987850ec624f409e83b7016a028c01989350d0a10c44c0879f0d6a18cc35e86bf12162c245bd8b6b0a1a374c1fe801b0e8e045c2e98889000e202443d8537044e011c1c58cb508c100ce05a83b70672004c3b1893d00e21a7c02d87270272242c0ac8aaf04ee00540078915044a155c0198615148624b2051c0130103083460b4073804a004c3c2893d03e623e419a808111920bec487807308623f1c06e8dd300f73e0c2e9407384c2004c0f98335010223243cd85e5127a2514039892118520e9c43b883302ae01ec35d869105d21adc361407380261d8c49e8cb700e610dc35d86bd03ea15c444486911ae61b945674081927a02044878a4104c2028a040c79b127a0434040894502223f1a040c1db00261e6c2f28073802632dc2f786bb099e2d32012c025126d012e5e185470a81009600981f3004a012c48381fd11f1012e49e8335010211ac02580a903fa235448d80731e622fbc13086bb13de040417882e9046e019402f8a48809724f452087e90096246c2ff8bee81030cd404080a9019b07f44a040a9866a254448788c90db20984178813f0b9201a455c812d034a1ec2040ca410fd2012c4ae80711235012e36c817c804b23dc00981f3004a012c040893d119203645b54081927a10c404080b5123d02065bd847e8097009400981f3066a012c04088c9027e247c1d5819709dd020619a8951128a232436c802101b204fc3488081176d012e02580b503fa24ba025c013127a25444a2892108fe1b64010805b0d3e0ebc2dc869115920b44372867904ee212c5b84025802607cc49e834712e600942188b6f13020334122804b0fe6219c46483cf15c501ce238893c809724f45b78933032e16da012c347127a004c4b981f30ec6009446480d90096321c21d89b7138a34b412283cf015214bc433861707fa01ca040c7b30b1e08fc3924025802600540f98081004a0edc0fe816d12e209544ae40818026005419a8193076e0de419a893500b61a7c0408421032f00844a04193927a19e430a80130ec607cc4a8894512921b64010805b0d3e155c34886e5103a197c22c8277125a0b320c8cb47090a072c0eb841e82fb3d5c3f284c90b6e2fdc3c68217039200aa0bdccdd042a12ec1bf416999ba) (ReplayFast.packedGroup 6 0x11640a582f10a9600dc03481350681000e30a8003086a0b12023c009001a011c47b40638032004c03180e6808f011c12f815080c723ec00c80130b6216e426588fe808f0eac277877b118230b420d80c10ee900ae083800c804b006400985b50e0617ac1e981db0bc500364a08401001a00ac0048401123e008e011834700261e1449e8763003218543a48007008e275c21d8cb70c3200d435f81131f7a13e436382871461008e49e801300320d1c4eb843b0ec6008c0128035927a004c00c8785196e186435f80aa804b006400980050226023c1ef88a6804724f40098019068e275c3c28763196e186435f80ab0ae203140898889029220f4453400d880200ac0098009127a006434382491516247c244808880132324011811f075a02d402680f91ab20ce420f83e9185a0fac03281af034e23840c48009001a09d2011c8c90046001c01a40239192009402680130ed6001c00c811f01f2008c049891f002a01c40318347120e25c41db8c990aa20f4c645407181f2047c479845f122a154427e8c7b02ed018e0098785127a1dac30a83470e9224f400c8013002a047c0038cb70c321afc47b8c9907a60e1438180ad09f5008e026802501f21004011893d01be247a01ac035126d0096012804d1192047c1d680b501f2356419c841f07d230b41f58065035e069c4708b4103122a8c7428e8a804b009402688c9006b168408f80f9035e00d44a788ea806b03e42d0855d04b2088a012c8c9006a247c0098019002a009449c811f01f201b400c80130aa2018c19588e1095e1bc447b82e5076e0a5c3e34025804a006202bc8e10a5100d64648035127a1a1c00c80130ec61004003811f00ae259c4978971071a03e42a884fd0efa018c48d895d06560d1c02589d314f206d422c83cf04fa2f7c67e4057806a247c02b84010057004c3c280190ec624f43d18cb70c320f2c35f886910ca00ac3fc4057927a004c00c8687009a03e43c2811f0802015c23589390aa213f43be82ad0f3e0cac02583e107be1af435f845908a22f7c6844057927a004c3b180190f0a1e7c35e86bf01ce16c449a84cb127101360038936806b00640098015123d001e009850903e624cc0fe80071281008e421890c800f008c0038019127a013401a88c8809b23240038019127a004c3b18687196e1afc35e87850f4614240f9873b01fa01ea015c5b50a6d008e00380130a1207cc0118932800f14240038018804704f400c80130f0a24f43b18687196e1e8c35e86bf1612015c0158b6d019624a402683b300461ad448f863b00e1013600c80130ec624f4065868716da323c3c28b09196e1afc35e87a3121603f402680718116027a015c013027a14240f9811f1bd600aa02bc0130ec624f400c8785196e1afc35e86bb067201c41d68eb100fe18e4011893900ae24d203fc3ad0032004c3b18785161224f409e850903e6047c20f83d3185a1c0c03f80650ba61fbc178883b111a08fc0fd89811aad01c6009813d0f0a1e8c106802b123e00640098763127a032c3438b6d0f0a1e8c1068b09196e1afc35e813d002a027c060807107660ddc011823f011501c649e813d00261e1403880fd01d1027e696850f0e8e045c13c8386811700640098ff3179616d43808d1e80e3006449e80130f0a245407e80e7027624442d8842b0b861a4c2ab84950e2a2b32015c01900261d8c49e878516121e8c65b86bf0d7a14240f983cb0032004c28481f310d221ac3fc88390b6a29f404581fa803300640158936809b1a1c12586330c76142c41b80a70a2100ae009804d0055016e136810106e901360ea805b042a2a5c02d8215009a1024486404d83aa004c49e804d00b608543b180191fd20b5419c8cdd04520f4c56786e50e5e133c27188c90d1224d2026c013003207cc499807100b608540268099952e2432038c05b042a013449e80710fba0ce466e89070f86232406c87dd18a22dac4b888e90aa6138c34f86110b9630ea026c04d00b605a447b405b803224dc026893d002603ec32680990d0e027c19c8cdd0a3e32dc35d86bf16da016c46380af119a032c43840af89c61cbc39986e504421a4a02dc09f127a0264343801316da32dc35f86bd0f0a1d8c0698d251f3634b45b58def00b634dc57b81dd1a75027e49e80990d0e0aac32680fb009a004c3b188c901a63e740f3809f08d61f7419c8cdd0a3e138c4978873015e3d7c05882d5104625c2058c4f502360d3c1c040af8e661cbc34986e5054d027e07d88c901a624f40268b6b12ba02bc3eb82cf013d02be058895c81330264026864d01f6004c00c81f3015e230c1e6810e815f026423581370026013449e801901a632dc35d86bd0d7e3494696833919ba138c19288ff11121cbc2e7887b015d026607d81370c9a0134009893d196e1aec66e809911863cc447d4137809a04662e88940821f0e443cc83170e45026613083310762270c04c842881f719341b0804c81531b945fe40718fba246a02dcb8d1a5a2e6c4d8404d802600ae3ef801980e212ec01580b9003224f405482ab0a120134235810e805703ec08c85590152004c01588c90022006402d893d0d0e0aac03884bb0f36041411d85071aaa20a411f826d085629cc32084550efe184c25484ab0dae1d7a08cc071092603ee49e801900e202a428482c080e3016c00c80710ab6))) (q (q (ReplayFast.packedGroup 6 0x120c00141e585a6000a0efca070005077643c800283af22e400141d391e2000a0e8cbc5000500be0178002839f074c00141cb8c62000a0e4c49d0005071e39b800283870a6c0014027804e000a0dfc271000506e61328002836f06e400141b58626000a0d9cb8b000506be20c800283571b7c00141a984de000a0d2ca7f0005067e3258002833b070c001419b8fee000a0ccc94b0005065e1f280028327204c00141918742000a0c7c25d000506264f88002830b07bc001417d970e000a0bdcf4b000505e60e7800282ef0e4c001416d8d1e000a0b4c1990005019e033800282cf0e74001415d84e6000a0acc65b0005055e29d800282ab25bc0014151973a000a0a6cb550005052e30f80028293288400141439426000a09fcbff000504ee482800282731a340014137951a000a09acac7000504c62318002825f0ccc001412791ce000a08dc5a90005045e362800282271f9c001410f82ba000a083c1ed0005040664d800281fb08f400140fb988a000a074c9cf0005039e28b800281c72a6c00140df9422000a069c8870005033e58f8002818f001445640c59b82000a061ca01000502f654c80028177001451b40b98d9a000a058c699000502be2248002815b001421e40ab800a1b02053c6e10005027e22580028127113c001408f8c8e000a045c6490005021e327800280ff1944001407b8c46000a03ac621000501ce36a800280e31a6c00140698886000a031c4450005017634e800280a72704001404d83a2177a021c0030efe187c3468125120a1b54232894b158e218c56880ed024e28ec2bf84ae8083198c2c385ac806b000c0aa83ab033d00ae001858d0c3e1a3436a85bd0332049425f866c804b000c13781051aa9008e48680199526000a00bc003020a2e2c47888e5001e06547c781430299004e001848319ba1a3436a833902621caa003c0030c3e1a34092858d0b7a32ec1d185190cda19ac35280790686180c81384650bae02ea002c62d000700140098003185e099a002c007000a24da004c0b5075a154455a812f033a2a8c39a4005800a002407f8842801b323c4a04005800a2d9c0014005809a24cc002893d000615cc31c4005800e24dc4998bd7000900263268002800b250400980030f0a031c001801900261e1449e8007000a233c492891303d632dc2f786bd0d7e3a1c53e80090dda347c47e808717a22fba002c013127a001465b86bd0d7e008c00680171186265c4624017927a19e400987630032000c3c281eb0bde17ac53e86ed0ba6211444288750032000c0f5893d0c2a001c0098e091a3e005c33080870c82089c0a780cf049d0016009893d000a32dc35e86bf00472324004c93d0032004c0018763182e1a1c3c2800703d601046f685ef14fa2c2406189b1048608cc0454005800600640098785127a00240f580050bde32dc26886bd1d0e1bb4006c90b132e23d2004c8c3118a2fbc12b8e2a800b000c00c80130f0a1d8c49e81eb0bde32dc25a86bd1d0e285403185b1132e0012001c003002600243cd80e2801300ac0018025001200d41e180528013000c012800d06f2001c49b80350046002446480f900a63f2c7084023801a001c49b80430006009449e8023006a1af435d80130f0a00642f2800d000e24dc46481f71e2217ac2f784cf1a2201742e088f680bb23cc5a68910804700d40018025127a1afc35e80130f0a00341bc80190ec6001c49b877f004600244648ff100a601742028069122a1544097807480d3006450a801280bb004c3c28019157e300c48a85b109fa154456c4009802600640fb8a150bd616d400483db063a38da021c8f70b362432011c00d121a30a447b400d800e000c49b8013001a1e6c2d0826715e6008436c890f0f6202e43ab823a801b00ac49e800d0cf2000c01286bd0d7e008c499891f0026098c00c893d07b234347b18d0900863822011c003004a004c0118047982e0f0c49940238026000c01188c9004a24f435f86bd001a1e1400c88f7006a2e8448583d918063c444be8d088047000c012800d00261e1400c8007126e04f401180351e22004411d890b07b210ec554897d134d00d60018932801b004c0018025196e000c0068933004a247c49e86bf0d7a004c3b180190d0e0f6456787031bea220c442865704fa0bf41a78d6713650036006802b8026000c65b8024801b000c01280130032179435d800d1192294c0018025002600642f2876311ee22ac5d086e5121e26f448540258026099c4a8400d8d76000c49e86bd0d7e008c00688f7127a1a14009878500321d8c45586e5159e23bc5b881f9110a21f42308f390bd23a5c490402381aa008c490400d8d7623dc003893700e605440098763000e24dc00c8073066a22ac37288ef1e4a16c400281050a0e0174152894f0621000e0038937000616847ab400380062502004c93d00261d8c00c87850f3e1afc58486190ba628c44158f591eea341a001c007126e004c3c2800900321d8c49e800d06f210040018687004a0924545879f0c322c2424480350d7e02f45188d9f05ea3072012c22f1219001648a84cb1221000e006802b008e23dc49e8013003200243c2840106f21e7c35f86bb0c3218543b1867906720eac0128eb10ba622144448939109a21f429b84fd0f0216c40018035117a028400280c50e920d9c14480ad047e) (ReplayFast.packedGroup 6 0x2c4396872b099e389c65d404980120eb408f8339083e0124616405b80b6047c04c405b823e24dc031855d01f206d40bd806d0e9a140406780a08013016c004405d865e06ec03e405b813a00fa021c09d0eb601ec02d800e807f01cc05880fd015d002601f80091282010c235890d0fc2232447b80d9162e310c289889f048e090471e80ac8087017419881b907560b2c79f8295185a05ac2f1403f801200ce019802b921a247c464802b11ed00ce4a0833105561004019890c8013002449b402b800e1d9434084a70a7e0a040358c7f1ec23ef42788bbf0fe600fc0fa885d0571002600b80091282010c3b0802a808f001c3b2848f11b62cca015c063002a167c470802b0ada006425780b90b0607bc043402b996e1aec257807502a90026004890d0056010e03d818f02a100ae4648761000e072c48f88f7034224e41408538803301d425740158a521d6427f8e930332065418c400982f201740dc8193022e12bc470876102ad001e00c80090356001c00a806707761eb4010890e802b07f4004c009002a381c00a8009000e12840628932802b001c0138015005600d6006890c805700ac004890d1282047c2008043034603d41d684010efe04341938337149e3c0c74d402b8056005400384a1011e00d44a88c8f121d00d604780470012029c4a080350f0a1d8c0038c8f118a2444479881716c2076c04440a7811e00244a08c8f0f0a1d8c0038913118a32dc35d8d2501d9023e00384a11266011c10a890d1282001c0218a2900ff12840534047808e01fc0218941000e1284047890d034624d447b88c9008a0d2c7f4407f8ec6001c004804716061a4c23584a10efe052c49b89410f0a1e7c0c386bb00fe03bc0d188f711921fd47f480d91122076c683889f1aad03be349814b122a170c54387130dca003c0ad87bc81db1a4c0a589150b862a1c38986e50f7a16c479780af801e01fe05781bf00fd01a61488966801300243ee8068813b0d5c07781b280d300644868069128202740038c61124902761e48c59008501860398060811f32dc35d808e80d3002403480ed02720272076c5bd028a01cc1344069800e01a400480ed0086250410a8a9681db1c7c004891b0f0a0854044c13919ba0ce4039842518661caa034c069000e022448740d599ba138c19c80730e65029e0d182e0813b02740a585bd028a059c28c409d8b1a052c2de814507c502265ac809480d324cc1e1809480130064004802b800e009e1dd89328013002400ac5bd027232ec03985a280130064003806900560eec4878921002a25240d58027001101a60fe802b80560064023c007078a2544529890e805700640154043800e24da015c115008600ac7af8007008e023c4868941126e305c3f0848b1192247c47b82830111011e3be802b02961a4c543804703720cc40cf82e900d2054a047c00703720cc402b819e804f066c013402b8056010e48680071282323c08f8a97126d00ae01586bb047100ae2548043033612a4013802a80c3030c02bc45305e1011e0a5869307ee04fc55b830d06720ba2021c137028e00ac0038149047e068426f83668057052c0038139020d009e3be814b0d260fdc55b814880470404292856900c205ca003c14b000e028c0d5816d121a002601081f2800f001c004858d029616f409c812500e605a44fb866b0a3206640f7808f001d004e25285850c1500264a08047004e004c00480428027232401180d51266008c1ae80130056015c04e80ed0efe052c0a1818f037e3a4c05c80a701e2161c25740f18ebe0d6c067409d82da03b202bc02b00ae019c04e80d306b20a740c7853303022c9204ec14b035606643bf8e93001e0d6c0bb405780ae2322047c77f029605b4047813b08c9015e01180d500ae24cc1ae801280af232401180d51266015c4a0404d86b613f40a681331e5e013405f405798d2015a03bc09302061aaa02bc0231a96015c01580770ace11943bf814b027204945688135095e03c43a640778056008c02b80770139053600788e101e205d4355409d8efe052c09c812502d20274047818f0de2323409dc17501c501de0a5819910c600d43bf813902d2023c11f818f191a23dc0998935072e09dc20b40579282050c0df818f02da02e40538056805701dc0038213035606940b6802a8123165404840a38356066405181c681db16340a58cbb0b7a04e40cb8519013a1a943358f5f0bae119203bc0ed00ed04de0c688c681db06ac0338895029a06a411f88c9035605b40d2890d01da23d44918e45025316840c240ed936e061406885a0814706ac03381d30f62003c2908a9e800f247c011800702d208fc0f08932800f009c0b481b9000d028644c8086804f008c01380a1125e06b44a840a1804e011e023802280ef008c0518027804e2502009c1370025009e0508023123e0d740a5813b00e605a409b8199031e004c0078c8f002a047c49c80ed0aa21df40948c3d0e9a05bc2ef8077004d015e7498063095e003c64780f100ad0286011835d026e004c050877d022902860b4818f0272052c039808f191a02841ae8137002608fc09d8ab708b2068448f88c906c6122c47b893517be02220fbc27b1aa9000e75b800283e70dbc0014141970a000a01dc14100050016002803a83df111c00141ed800a0cf2092c125000506560ca800283cf)) (q (ReplayFast.packedGroup 6 0x1c004821b0cc6119c006800507e21ca41978013021213a4020857a8027001c00283f1065e0f4c00683c918fe00740b28c590ab623f2002c007001a0f24004821b0cc6119c009803712460ce401a86e5008216c41038005124d01062e68041124e317c492855b043e182a020c555087e130201ac0730cce1cbc25285d5006900de003806b0dca199c25285d51ebe2ff401ac4e909ba01f428c84af00ea0b6a009c01d043604f4331816300e6316447e855b0026062c25785c70b06065416e8667001e18144fd400d803a086c331840102be247c01a872907de03840d184bb001a23f200ec21b0cc601c41db801d182100ce003867f0eca116c1ca837d07060f9c1e987430b5e199a015c0911281000e00081190056000c005803300020fb401ac663039900ae0058001006601042b683ed0056231400380091222011433184671ebe0ce41148035122a349422d89130f4e133c39786e50b8e173400284af17e616c41fd4035871e081c05988170eaa1362019c0090002002c01582ab0cc60ef401a80070012198c233815f07920684672836501a2032471988cd118e00cc1c782810c360f9c49c4035800e2444462890b05023b2c2b08659122a0e9418d84810a31007619f866300121ca427481df0e6200742c5402b8002002c47b80730cc601c4097819d037213a4394805d0baa1a2c3a9808a8017002c00081188017002c4868001000e1e143b28cdd067200d40398cdd07a60fac61687bf09d202a2005c90d0016000466e833900560f4c01acc8f045100ae0038c7f123d002e000800b006a323c01b400b800e002448888f30cfe002c0154037800e1f74004895d120e19fc005c007067201cc66e8071022604bc0dc872b039e10ac26784e908fa00dc05e82cd0756152418a82a905d6002c0374035800223dc015ccdd025e13a403885b7016e30b402340039a962322000c00300020242006c0071976128a001c0010006003400383ed075a02d465d80a4801b0004001890d005600344a08001079230243d18add01921e1c1b1891f11ee00ce0038f6900d622c427886ee801b001c65d8009076e01c419f800d012e17344f2402b921a001c48f81a1023e32ec0068339084a0f4c4ec88f6801b001c65d8009076e01c419f8427012e171c02a400380120004001850900660034015890d00b231840298e4511a900ce0198003801200d40008003121a014c0348cbb0096017a029c95d1a962332025c07300120eac03881b9025e014c0c984ea806b0004001802b87da32ec0398339084a076c0b585cd0e5e309c33340038012000401a804b00d200ac65d83390006017e02c8e45119101664838d4b1185000e0398071037204bc0c9872b011613ac2e6800313d500ae48d88c512162eb465d803900e600aa025c00103060ef403880478106003201ac00912aa24444ae88cd1246352c01c88fb0176020a015c4cf03be23ca000c1fd000200ac4868081128100ae48680010a12003402689410a1201fc46488f703b6235a006c00900550016003876d0e8611da000c1fd126e0004002800700120eb42338da9001a00d4647895d186e25c201ac0070012119c6d483ad027a047c19c841f07a60fac2f0803512ba30dc1af4035966624e2006c007122230dc48a4005801a24340048089000e000400680090ca623dc01a804b1192001c3b58009008e25744b88f1b008a116c7488e2f142a38e43518c070dd6078c2688004808f001c1bc876b08021e14584804d000e24e422d8f39008d01360048934809700242b3807306720de403b853500f60d640c780d301be070c4e88087095e0194215874d00fa03040d888c9000e00242008d07009625744b880451d21012e0238938806b001c004807308ce13f43c08059006a167c470804b003214740cc804d001d01663c084fd00e60ce402f4035801201dc02c803480bf01ec1ac818f03ca037c0e182f10dae05ac03285810af230b403e8beb03b100d6003878109fa119c03b86ab001e027c431804d02663cbc00c857d017d0036004800d00570cfc030400d8012000405a83ab00e20cfc19080070372044c05e807303ba024c02f86c314e900060fe80350056003448680070ed60024329813d0802247c00088f6805700340154089991e257446a8e45120d0036006893680c306e40388060801b24340068089121a0cfc038811f076e247c64c83d317f609dc0dc82ca8113243400680710107001c19f800900e6044c0dc82f101260ba4032854900be0b32024c1ab0146074c0eb8140801307f402480091281016e2ae80630105002602d836100b6002404480dd01322fd449b409992261e8c3d28c210f0e1e24047c4b7018d02260da80dd00c61e9435d8087047e18bc4864083816200ba036c18f0235016e02d806d11920024062808880db00ec02dc94100b60024036806301062314317823f0162030a041cd4b121901b6034808300da2312041cd4b102e086202dc94100b6031404180091192022649b81ed123d020e02d80091192072c07980c10a9e13f4354806303d6380c08e8cb703521aec08d800e80b7002402d890d1c6630d2036c3c91c6632ba02dc0090396030461a890c80130024024c0b101a900260048361000e002409e8401036e012402d891b120e24bc1538681050231fc7b084f1037a020c37280730672) (q (ReplayFast.packedGroup 6 0xc1e387a519aa1e1c75a808f002d00060008019007e004c09340058002008400a89e10046003a001c001035200341ba875d0ea2010c04e8a9f00e600fc0438011000610ac17780fb05e20c1401382df034e12b42628b410a9624e45bd8004801b03dc006402783fe0032012c0cb0009008e28a800c800f098c00340038006114a010c1210019007e0018094803b2f1c006401b9f8a001a00cc653000d005e6108004802b0ed4006401381d60032008c467000d002600e81228003000c0008026800b24dc001c0030fba00340038011000600140d78467071e3fc40048145123e001c1408561126a00cc49c40119282003400080050006156c1ae812c80130034008800580061f744a0800d000a03e400585bf01823024486400580061f740068007000a000c36e800b03ce119c00484bb0b2216fc486801511d208d425781450026005c4974015801a001c486800309760b5400286dd0016156c42b814517ca18bc56e87a3047e1e1c07383bf0a4e038c3028025123d0026006800303ce001415586dd0ab627ec0808ce10a56387c55e800f01c6002400686c90006156c0e1819105ba13dc38787110c21002600083b90011001600680030dba156c3b78007003a002c001850903ce119c00288f3120e191432988fb003223d439c800708b6002c00180150976035c6048add1d6a032425c853118ad0066003800b0006079c47d88f308ce06b4128838f006223fa002c00d00061b740388004802f18140124015801a001c00186dd0ab614ac29280e309da1db42d88c170049002600680030ab627ec3388022800b0034001855b005e06e40ee80e28007000c0248018800700340038003002e1d9402d8073002a07c448683c30822103418e8005001a001c1e181f108ce00244ae80db1c2e07040de892f1b523b5c4b84015800e003400e8467002e1a043b280090a1203e4094891b12ba0f0c16b8029125e36a44b8801b004210ac00f801500a23c6c11f8075010d0086003801d08b611d423c85e7007a15bc1578050802b01b400a401b800e00743b283c30d020b5c0148ead0822103418e8e790bd5000e00080090006254200cc0091281005e00b80051219005e003800d0002016c233800900e6246c483895d00e2067408981b90116027c00c802d12e215442814009801a001c004801b0016005c1e38c1715ba1e8c75687871fe20efc48f401b801a0024008c0ff11ee001c006812102ba0ed450b837280130034000800901f203043cd80110036243c5c08c08803707c41e38b93086629442f785eb1d5a1e8c75a831d03820a32008c00d001203e400d800a8013001c3b280090d02002c015801103e20f1c3d1843317ca29442f586cb0e7a1e1c39081c107f202aa008c0090042001c340802b08b62f7c00580351c22001c3d180110e7e16ec3b640358f0a2ccc2dc8ccf0f450086005890d1f6e008449c40098016002400dc3c703e216ac20885ef011a0bdc0b885ea8013002c004801d000e00843cd85090eca24e4015867f08b600b447986450f461d04511836300363bac30e80e4805b001c22d867f00e601c419a8113037210ac04584750c26133c525848c8057003402d89348043001c006805b08ce01cc08e84fd0aa203a4437874d0a4e003c07185c70b060b72004c0010f36179401080091f6e23ca010c001001223e200ec13d001b002c00684a08023001c3d1873d0f0e12341f3827f051d0036464800d00922504016800d004206a40058011003a24d447b842d06e90076003800b005600b400e800d004233dc233838f035205fc49a8007078e24e448f8031908e1e8a016c8c9001a01240158085001500ae0068105001606cc00888c880530ca400340258b8e160c2ed402180c605642ac81c90312260c088401d80020b8c000800b119200740f38021001a00940f480290182053c47b8045126900a600881b2804300740ea80011192002c008800d07a2013a00ec001001a0084014801d035200ec024895d03ee241a00ec00100920072014c00100420034024895080430004464800d0016166401280010f3600762f28008801b23240e2800b800224ca004c00700e201cc097811303720cd4087809f03ba1cac27580790d85001603382be80070004033890f0042289a000c001018a003400280030055001648f80070006001403582810dca002c331804d0066000c464800710b608fc004893880170014001803911910016001800511ed0026039833905d20bc40038cbb0012119c1c7862508a6046c04382df0ea60fbc059400599760cfc00083b1026200041d8800902c22fba001c0cd123e000c003800b00d61b94002800103523374150807306721cbc17884dd00de00b401480870eb606ca002c00d009a000c002891f000e1dac3c28b0900d6232400386e70dd607ac26a86cb14fa28c2001c001008606a4004801700e60ce4001400580020d84002400d86c20002002c785000204ac00281a902fa207c3ad8357001a042c01881d0801b2594000400b800204ac00081a900e60ce44f0817d056a207a002cd330001000e02b8086800300040058003000a198c04d40058002000c0058005000e198c004846711d2007400680130fba24ba009c007050201ac37280330026081c08e85550bfa1502009c7dd12e100363ee8906800b0004001800b121a) (ReplayFast.packedGroup 1 0x14001800b000200343ee8473003e009450d88410b7223dc00e8007123e220400d897d15f20022006c9410016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480019 : (runProg 6 (evenMask 217) (s2480019,get4 s2480019 0) p2480019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h28 h29 h44 h46 h58 h60 h64 h93 h94 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u86 := (R (R (R Z4001 u22 22) u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2480019 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,(R u1 Z5 1),(R u1 Z5 1)⟩,Z787,Z1606,Z2476⟩,⟨⟨(R u7 Z337 7),Z3661,(R u7 Z337 7),(R u7 Z337 7)⟩,Z926,Z1848,(R u60 Z2656 60)⟩,⟨⟨Z483,Z3992,Z483,Z483⟩,(R u7 Z1148 7),(R u121 Z2100 121),Z2847⟩,⟨⟨Z629,Z4157,Z629,Z629⟩,(R (R Z1362 u28 28) u155 155),(R u101 Z2322 101),(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3417,(R u65 Z62 65),(R u65 Z62 65)⟩,Z808,(R Z1654 u94 94),(R u121 Z2519 121)⟩,⟨⟨Z387,Z3756,Z387,Z387⟩,(R Z964 u67 67),(R u37 Z1875 37),(R Z2697 u124 124)⟩,⟨⟨(R Z514 u3 3),Z4035,(R Z514 u3 3),(R Z514 u3 3)⟩,(R (R Z1205 u22 22) u56 56),Z2161,(R u120 Z2902 120)⟩,⟨Z689,Z1392,Z2374,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z159,Z3493,Z159,Z159⟩,Z866,Z1749,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z440,Z3939,Z440,Z440⟩,Z1002,(R u101 Z1936 101),(R (R Z2776 u22 22) u56 56)⟩,⟨⟨Z548,(R (R Z4063 u29 29) u93 93),Z548,Z548⟩,(R u120 Z1227 120),Z2217,(R u57 Z2925 57)⟩,⟨(R u7 Z725 7),(R Z1446 u124 124),Z2395,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3560,(R Z190 u67 67),(R Z190 u67 67)⟩,(R u86 Z901 86),(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2618 u179 179)⟩,⟨⟨Z460,Z3965,Z460,Z460⟩,(R u86 Z1108 86),(R u120 Z2053 120),(R u86 Z2798 86)⟩,⟨⟨Z583,Z4132,Z583,Z583⟩,Z1305,(R Z2270 u124 124),Z2999⟩,⟨Z764,Z1572,(R Z2433 u103 103),Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R u65 Z21 65),(R u65 Z21 65)⟩,Z794,Z1620,Z2482⟩,⟨⟨(R u7 Z342 7),Z3668,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z938 u3 3),Z1855,Z2663⟩,⟨⟨Z487,Z3998,Z487,Z487⟩,(R u71 Z1163 71),Z2117,(R u120 Z2887 120)⟩,⟨(R (R Z651 u69 69) u93 93),(R (R Z1366 u28 28) u155 155),Z2359,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3427,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z819 1),(R Z1658 u94 94),(R u121 Z2532 121)⟩,⟨⟨(R u1 Z398 1),Z3813,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z969 u67 67),(R u101 Z1891 101),(R u37 Z2712 37)⟩,⟨⟨Z523,Z4043,Z523,Z523⟩,(R u120 (R u86 Z1212 86) 120),(R Z2168 u122 122),(R u120 Z2906 120)⟩,⟨(R Z701 u94 94),Z1423,Z2378,Z3187⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3501,(R Z163 u3 3),(R Z163 u3 3)⟩,Z879,Z1754,(R Z2589 u122 122)⟩,⟨⟨Z446,(R (R Z3944 u29 29) u93 93),Z446,Z446⟩,Z1017,(R u101 Z1940 101),(R u120 (R u86 Z2783 86) 120)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4071,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u57 Z1244 57),Z2221,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z739 71),Z1519,(R Z2408 u39 39),Z3257⟩⟩,⟨⟨⟨(R u86 Z290 86),Z3602,(R u86 Z290 86),(R u86 Z290 86)⟩,Z905,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2639⟩,⟨⟨Z467,Z3973,Z467,Z467⟩,(R (R u86 Z1124 86) u94 94),(R u120 Z2057 120),Z2821⟩,⟨⟨Z591,Z4139,Z591,Z591⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2275 u124 124),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z770,Z1584,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3384,Z35,Z35⟩,Z798,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2487⟩,⟨⟨(R u71 Z364 71),Z3691,(R u71 Z364 71),(R u71 Z364 71)⟩,Z945,Z1862,Z2677⟩,⟨⟨Z494,Z4022,Z494,Z494⟩,(R u71 Z1171 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2891 120)⟩,⟨(R (R Z674 u46 46) u142 142),Z1378,Z2366,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3449,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z840 65),Z1726,Z2547⟩,⟨⟨(R u65 Z415 65),Z3821,(R u65 Z415 65),(R u65 Z415 65)⟩,Z976,Z1905,(R u101 Z2734 101)⟩,⟨⟨Z531,Z4049,Z531,Z531⟩,(R u86 Z1219 86),Z2185,(R u120 Z2910 120)⟩,⟨Z705,Z1431,Z2382,(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨Z182,Z3524,Z182,Z182⟩,(R Z887 u22 22),(R Z1759 u97 97),(R Z2593 u122 122)⟩,⟨⟨Z452,Z3952,Z452,Z452⟩,Z1021,Z2022,(R u120 Z2790 120)⟩,⟨⟨Z573,Z4077,Z573,Z573⟩,(R Z1256 u29 29),Z2253,(R u121 Z2938 121)⟩,⟨(R u71 Z746 71),(R (R Z1525 u22 22) u29 29),Z2414,Z3261⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3613,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u86 Z909 86),Z1825,Z2644⟩,⟨⟨Z473,Z3979,Z473,Z473⟩,(R (R u86 Z1128 86) u94 94),(R u57 Z2070 57),(R u120 Z2833 120)⟩,⟨⟨Z595,Z4145,Z595,Z595⟩,(R (R Z1337 u94 94) u122 122),(R u101 Z2304 101),(R u57 Z3013 57)⟩,⟨Z774,Z1589,Z2463,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3390,(R u1 Z41 1),(R u1 Z41 1)⟩,Z802,Z1641,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z368 71),Z3750,(R u71 Z368 71),(R u71 Z368 71)⟩,Z952,Z1867,(R u120 Z2685 120)⟩,⟨⟨Z500,Z4029,Z500,Z500⟩,Z1177,Z2150,(R u120 Z2895 120)⟩,⟨Z680,Z1388,Z2370,(R Z3155 u93 93)⟩⟩,⟨⟨⟨Z155,Z3473,Z155,Z155⟩,(R u65 Z851 65),Z1732,Z2557⟩,⟨⟨(R u65 Z427 65),Z3825,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1932 101),Z2748⟩,⟨⟨(R Z541 u67 67),(R (R Z4057 u29 29) u93 93),(R Z541 u67 67),(R Z541 u67 67)⟩,(R u120 (R u86 Z1223 86) 120),(R (R Z2194 u44 44) u171 171),(R u57 Z2921 57)⟩,⟨(R u7 Z716 7),(R Z1442 u124 124),Z2388,Z3226⟩⟩,⟨⟨⟨Z186,Z3547,Z186,Z186⟩,Z894,Z1765,Z2607⟩,⟨⟨Z456,Z3960,Z456,Z456⟩,(R u86 Z1050 86),Z2048,(R u120 (R u86 Z2794 86) 120)⟩,⟨⟨Z577,Z4108,Z577,Z577⟩,(R u121 Z1276 121),Z2260,(R u121 Z2942 121)⟩,⟨Z754,Z1560,Z2421,Z3293⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3642,(R u71 Z321 71),(R u71 Z321 71)⟩,Z919,(R (R Z1842 u44 44) u164 164),(R u60 Z2649 60)⟩,⟨⟨Z479,Z3984,Z479,Z479⟩,(R u7 Z1139 7),(R u57 Z2083 57),(R u120 Z2839 120)⟩,⟨⟨Z599,Z4151,Z599,Z599⟩,Z1341,(R u101 Z2313 101),(R u121 Z3037 121)⟩,⟨Z778,(R Z1601 u93 93),Z2470,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,(R u1 Z6 1),(R u1 Z6 1)⟩,Z788,Z1608,Z2477⟩,⟨⟨(R u7 Z339 7),Z3663,(R u7 Z339 7),(R u7 Z339 7)⟩,Z928,Z1851,Z2657⟩,⟨⟨Z484,Z3993,Z484,Z484⟩,(R u7 Z1149 7),(R u121 Z2102 121),Z2850⟩,⟨⟨Z632,Z4160,Z632,Z632⟩,(R (R Z1363 u28 28) u155 155),Z2325,Z3105⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3422,(R u65 Z63 65),(R u65 Z63 65)⟩,Z809,(R Z1655 u94 94),(R u121 Z2523 121)⟩,⟨⟨(R u1 Z389 1),Z3757,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z966 u67 67),(R u37 Z1876 37),Z2700⟩,⟨⟨(R Z515 u3 3),Z4038,(R Z515 u3 3),(R Z515 u3 3)⟩,(R (R Z1206 u22 22) u56 56),(R Z2164 u122 122),(R u120 Z2903 120)⟩,⟨Z693,Z1393,Z2375,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z160,Z3495,Z160,Z160⟩,Z868,Z1750,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z441,Z3940,Z441,Z441⟩,Z1004,(R u101 Z1937 101),(R (R Z2777 u22 22) u56 56)⟩,⟨⟨Z551,(R (R Z4064 u29 29) u93 93),Z551,Z551⟩,(R u120 Z1228 120),Z2218,(R u57 Z2926 57)⟩,⟨(R Z728 u143 143),Z1512,Z2401,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3598,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u86 Z902 86),Z1799,(R Z2619 u179 179)⟩,⟨⟨Z461,Z3968,Z461,Z461⟩,(R u86 Z1114 86),(R u120 Z2054 120),(R u86 Z2799 86)⟩,⟨⟨Z587,Z4134,Z587,Z587⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2272 u124 124),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z765,(R Z1574 u29 29),(R Z2434 u103 103),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R u65 Z22 65),(R u65 Z22 65)⟩,Z795,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2484⟩,⟨⟨(R u7 Z343 7),Z3670,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z940 u3 3),Z1857,(R u60 Z2667 60)⟩,⟨⟨Z488,Z4017,Z488,Z488⟩,(R u71 Z1165 71),Z2126,(R u120 Z2888 120)⟩,⟨Z652,(R Z1367 u155 155),Z2361,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3430,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u1 Z825 1),Z1712,(R Z2537 u97 97)⟩,⟨⟨(R u1 Z401 1),Z3814,(R u1 Z401 1),(R u1 Z401 1)⟩,Z970,(R u101 Z1892 101),(R Z2722 u181 181)⟩,⟨⟨Z525,Z4044,Z525,Z525⟩,Z1213,(R Z2169 u122 122),(R u120 Z2907 120)⟩,⟨(R Z702 u94 94),Z1425,Z2379,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3505,(R Z164 u3 3),(R Z164 u3 3)⟩,Z880,Z1755,Z2590⟩,⟨⟨Z447,Z3945,Z447,Z447⟩,Z1018,(R u101 Z1941 101),Z2784⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4072,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u57 Z1245 57),Z2222,(R u121 Z2935 121)⟩,⟨(R u71 Z740 71),(R (R Z1521 u22 22) u29 29),Z2409,Z3258⟩⟩,⟨⟨⟨Z291,Z3603,Z291,Z291⟩,Z906,Z1818,Z2641⟩,⟨⟨Z469,Z3974,Z469,Z469⟩,(R u86 Z1125 86),(R Z2059 u103 103),Z2824⟩,⟨⟨Z592,Z4140,Z592,Z592⟩,Z1316,Z2276,(R u57 Z3010 57)⟩,⟨Z771,Z1585,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3385,(R u1 Z37 1),(R u1 Z37 1)⟩,Z799,Z1637,Z2488⟩,⟨⟨(R u71 Z365 71),Z3696,(R u71 Z365 71),(R u71 Z365 71)⟩,Z947,Z1864,(R u120 Z2679 120)⟩,⟨⟨Z496,Z4025,Z496,Z496⟩,(R u71 Z1172 71),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u120 Z2892 120)⟩,⟨(R (R Z676 u46 46) u142 142),Z1381,Z2367,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3469,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z843 65),Z1727,Z2548⟩,⟨⟨(R u65 Z418 65),Z3822,(R u65 Z418 65),(R u65 Z418 65)⟩,Z982,(R u37 Z1906 37),(R u101 Z2736 101)⟩,⟨⟨Z535,(R (R Z4050 u29 29) u93 93),Z535,Z535⟩,(R u86 Z1220 86),Z2188,(R u120 Z2911 120)⟩,⟨(R u7 Z710 7),Z1432,Z2383,(R (R Z3210 u94 94) u122 122)⟩⟩,⟨⟨⟨Z183,Z3525,Z183,Z183⟩,(R Z889 u22 22),(R Z1760 u97 97),Z2594⟩,⟨⟨Z453,Z3954,Z453,Z453⟩,Z1022,Z2026,(R u120 Z2791 120)⟩,⟨⟨Z574,Z4078,Z574,Z574⟩,(R u121 Z1265 121),Z2254,(R u121 Z2939 121)⟩,⟨(R u71 Z748 71),Z1553,Z2415,Z3262⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3632,(R u7 Z314 7),(R u7 Z314 7)⟩,Z910,Z1831,Z2645⟩,⟨⟨Z476,Z3981,Z476,Z476⟩,Z1129,(R u57 Z2074 57),(R u120 Z2834 120)⟩,⟨⟨Z596,Z4146,Z596,Z596⟩,(R Z1338 u122 122),(R u101 Z2307 101),(R u57 Z3014 57)⟩,⟨Z775,Z1597,Z2465,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3412,(R u1 Z43 1),(R u1 Z43 1)⟩,Z803,Z1642,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z369 71),Z3752,(R u71 Z369 71),(R u71 Z369 71)⟩,Z954,Z1868,(R u120 Z2686 120)⟩,⟨⟨Z503,Z4032,Z503,Z503⟩,Z1182,Z2154,(R u120 Z2896 120)⟩,⟨Z682,Z1389,Z2371,Z3158⟩⟩,⟨⟨⟨Z156,Z3475,Z156,Z156⟩,(R u65 Z853 65),(R Z1734 u33 33),Z2560⟩,⟨⟨(R u65 Z430 65),Z3854,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1933 101),Z2753⟩,⟨⟨(R Z545 u67 67),(R (R Z4058 u29 29) u93 93),(R Z545 u67 67),(R Z545 u67 67)⟩,(R u120 (R u86 Z1224 86) 120),(R (R Z2195 u44 44) u171 171),(R u57 Z2922 57)⟩,⟨(R u7 Z720 7),(R Z1443 u124 124),Z2389,Z3231⟩⟩,⟨⟨⟨Z187,Z3548,Z187,Z187⟩,(R u86 Z895 86),Z1773,Z2613⟩,⟨⟨Z457,Z3962,Z457,Z457⟩,(R u86 Z1053 86),(R u120 Z2049 120),(R u120 (R u86 Z2795 86) 120)⟩,⟨⟨Z579,Z4109,Z579,Z579⟩,(R u121 Z1277 121),Z2262,(R u121 Z2943 121)⟩,⟨Z758,Z1562,Z2427,Z3294⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3644,(R u71 Z330 71),(R u71 Z330 71)⟩,Z921,(R (R Z1843 u44 44) u164 164),Z2650⟩,⟨⟨Z480,Z3987,Z480,Z480⟩,(R u7 Z1143 7),(R Z2086 u33 33),(R u120 Z2841 120)⟩,⟨⟨(R (R Z623 u5 5) u29 29),Z4152,(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,Z1353,(R u101 Z2316 101),(R u121 Z3038 121)⟩,⟨Z779,(R Z1602 u93 93),Z2472,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3353,(R u1 Z15 1),(R u1 Z15 1)⟩,Z790,Z1609,Z2479⟩,⟨⟨(R u7 Z340 7),Z3665,(R u7 Z340 7),(R u7 Z340 7)⟩,Z932,Z1853,(R u60 Z2661 60)⟩,⟨⟨Z485,Z3994,Z485,Z485⟩,(R u71 Z1158 71),(R u121 Z2106 121),(R Z2858 u103 103)⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z4161,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R (R Z1364 u28 28) u155 155),Z2356,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3424,(R u65 Z64 65),(R u65 Z64 65)⟩,Z811,(R Z1656 u94 94),(R u121 Z2525 121)⟩,⟨⟨(R u1 Z392 1),Z3810,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z967 u67 67),(R u37 Z1885 37),(R u37 Z2703 37)⟩,⟨⟨(R Z519 u3 3),Z4041,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u86 Z1209 86),(R Z2166 u122 122),(R u120 Z2904 120)⟩,⟨Z696,Z1421,Z2376,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z161,Z3496,Z161,Z161⟩,Z873,Z1752,Z2586⟩,⟨⟨Z443,Z3942,Z443,Z443⟩,Z1008,(R u101 Z1938 101),(R u120 Z2780 120)⟩,⟨⟨Z557,Z4067,Z557,Z557⟩,Z1235,Z2219,(R u57 Z2927 57)⟩,⟨(R u71 Z733 71),Z1513,(R Z2404 u39 39),(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u86 Z287 86),Z3599,(R u86 Z287 86),(R u86 Z287 86)⟩,(R u86 Z903 86),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2624⟩,⟨⟨Z462,Z3971,Z462,Z462⟩,(R u86 Z1121 86),Z2055,Z2806⟩,⟨⟨Z588,Z4135,Z588,Z588⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2273 u124 124),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z768,(R Z1577 u29 29),Z2435,(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,Z796,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2485⟩,⟨⟨(R u7 Z344 7),Z3689,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z943 u3 3),Z1858,(R u120 Z2674 120)⟩,⟨⟨Z490,(R (R Z4018 u29 29) u93 93),Z490,Z490⟩,(R u71 Z1167 71),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u120 Z2889 120)⟩,⟨Z655,Z1368,Z2362,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3443,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z828 1),Z1723,Z2541⟩,⟨⟨(R u1 Z402 1),Z3816,(R u1 Z402 1),(R u1 Z402 1)⟩,Z971,(R u101 Z1901 101),(R u101 Z2729 101)⟩,⟨⟨Z526,Z4045,Z526,Z526⟩,(R u120 Z1215 120),Z2170,(R u120 Z2908 120)⟩,⟨(R Z703 u94 94),Z1426,Z2380,(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨⟨Z179,Z3506,Z179,Z179⟩,Z884,Z1756,(R Z2591 u122 122)⟩,⟨⟨Z450,Z3948,Z450,Z450⟩,Z1019,Z1957,(R u86 Z2786 86)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4073,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u57 Z1250 57),Z2250,(R u121 Z2936 121)⟩,⟨(R u71 Z742 71),(R (R Z1522 u22 22) u29 29),Z2411,Z3259⟩⟩,⟨⟨⟨(R u86 Z293 86),Z3604,(R u86 Z293 86),(R u86 Z293 86)⟩,(R u86 Z907 86),Z1819,Z2642⟩,⟨⟨Z470,Z3975,Z470,Z470⟩,(R (R u86 Z1126 86) u94 94),Z2064,(R (R Z2829 u39 39) u56 56)⟩,⟨⟨Z593,Z4141,Z593,Z593⟩,Z1328,(R u37 Z2291 37),(R u57 Z3011 57)⟩,⟨Z772,Z1586,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3386,(R u1 Z38 1),(R u1 Z38 1)⟩,Z800,Z1638,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z366 71),Z3701,(R u71 Z366 71),(R u71 Z366 71)⟩,Z948,Z1865,(R u120 Z2680 120)⟩,⟨⟨Z497,Z4026,Z497,Z497⟩,(R u71 Z1174 71),Z2145,(R u120 Z2893 120)⟩,⟨(R (R Z677 u46 46) u142 142),Z1384,Z2368,(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z87,Z3470,Z87,Z87⟩,(R u65 Z847 65),Z1728,Z2551⟩,⟨⟨(R u65 Z422 65),Z3823,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1908 37),(R u101 Z2738 101)⟩,⟨⟨Z538,(R (R Z4053 u29 29) u93 93),Z538,Z538⟩,(R u120 (R u86 Z1221 86) 120),(R (R Z2191 u44 44) u171 171),(R u57 Z2919 57)⟩,⟨(R u7 Z713 7),Z1434,Z2385,Z3211⟩⟩,⟨⟨⟨Z184,Z3545,Z184,Z184⟩,(R u86 Z891 86),(R Z1761 u97 97),Z2600⟩,⟨⟨Z454,Z3958,Z454,Z454⟩,Z1023,Z2029,(R u120 (R u86 Z2792 86) 120)⟩,⟨⟨Z575,Z4105,Z575,Z575⟩,(R u121 Z1270 121),Z2256,(R u121 Z2940 121)⟩,⟨(R u71 Z749 71),Z1558,Z2418,Z3263⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3635,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z914,(R (R Z1839 u44 44) u164 164),Z2646⟩,⟨⟨Z477,Z3982,Z477,Z477⟩,(R u7 Z1135 7),(R u57 Z2076 57),(R u120 Z2836 120)⟩,⟨⟨Z597,Z4147,Z597,Z597⟩,(R (R Z1339 u94 94) u122 122),(R u101 Z2310 101),(R u57 Z3015 57)⟩,⟨Z776,Z1598,Z2466,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3413,(R u1 Z44 1),(R u1 Z44 1)⟩,Z804,Z1651,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z370 71),Z3753,(R u71 Z370 71),(R u71 Z370 71)⟩,Z958,Z1869,Z2689⟩,⟨⟨Z509,Z4033,Z509,Z509⟩,Z1187,Z2156,(R u120 Z2898 120)⟩,⟨Z683,Z1390,Z2372,Z3167⟩⟩,⟨⟨⟨Z157,Z3488,Z157,Z157⟩,Z859,(R Z1735 u33 33),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u65 Z431 65),Z3866,(R u65 Z431 65),(R u65 Z431 65)⟩,Z997,(R u101 Z1934 101),Z2758⟩,⟨⟨Z546,(R (R Z4059 u29 29) u93 93),Z546,Z546⟩,Z1225,Z2198,(R u57 Z2923 57)⟩,⟨(R u7 Z722 7),(R Z1444 u124 124),Z2392,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3550,(R Z188 u67 67),(R Z188 u67 67)⟩,(R u86 Z897 86),(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2615 u179 179)⟩,⟨⟨Z458,Z3963,Z458,Z458⟩,(R u86 Z1056 86),(R u120 Z2051 120),Z2796⟩,⟨⟨Z581,Z4112,Z581,Z581⟩,Z1288,Z2264,(R u121 Z2944 121)⟩,⟨Z759,Z1563,(R Z2430 u103 103),(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3645,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z922,(R (R Z1844 u44 44) u164 164),Z2651⟩,⟨⟨Z481,Z3990,Z481,Z481⟩,(R u7 Z1145 7),(R u121 Z2093 121),Z2843⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z4153,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,Z1355,(R u101 Z2317 101),(R u121 Z3039 121)⟩,⟨Z780,(R Z1603 u93 93),Z2473,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3355,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z791,Z1614,Z2480⟩,⟨⟨(R u7 Z341 7),Z3666,(R u7 Z341 7),(R u7 Z341 7)⟩,Z935,Z1854,(R u60 Z2662 60)⟩,⟨⟨Z486,Z3997,Z486,Z486⟩,(R u71 Z1161 71),(R Z2112 u97 97),(R u120 Z2886 120)⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z4167,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R (R Z1365 u28 28) u155 155),Z2358,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3425,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z814 1),Z1657,(R u121 Z2529 121)⟩,⟨⟨(R u1 Z395 1),Z3811,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z968 u67 67),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u37 Z2706 37)⟩,⟨⟨Z522,Z4042,Z522,Z522⟩,(R u86 Z1210 86),(R Z2167 u122 122),(R u120 Z2905 120)⟩,⟨(R Z699 u94 94),Z1422,Z2377,Z3186⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3500,(R Z162 u3 3),(R Z162 u3 3)⟩,Z878,Z1753,(R Z2588 u122 122)⟩,⟨⟨Z444,Z3943,Z444,Z444⟩,Z1010,(R u101 Z1939 101),(R u120 Z2781 120)⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4070,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,(R u57 Z1239 57),Z2220,(R u57 Z2928 57)⟩,⟨(R u71 Z736 71),Z1516,(R Z2406 u39 39),Z3253⟩⟩,⟨⟨⟨Z288,Z3601,Z288,Z288⟩,Z904,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2630⟩,⟨⟨Z464,Z3972,Z464,Z464⟩,(R (R u86 Z1123 86) u94 94),(R u120 Z2056 120),Z2817⟩,⟨⟨Z589,Z4138,Z589,Z589⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2274 u124 124),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z769,(R Z1579 u29 29),Z2444,Z3306⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3382,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z797,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2486⟩,⟨⟨(R u71 Z362 71),Z3690,(R u71 Z362 71),(R u71 Z362 71)⟩,Z944,Z1860,Z2676⟩,⟨⟨Z493,Z4019,Z493,Z493⟩,(R u71 Z1169 71),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u120 Z2890 120)⟩,⟨Z664,Z1372,Z2365,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3446,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z833 u145 145),Z1724,Z2542⟩,⟨⟨(R Z410 u137 137),Z3820,(R Z410 u137 137),(R Z410 u137 137)⟩,Z973,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2732 101)⟩,⟨⟨Z529,Z4048,Z529,Z529⟩,(R u120 Z1217 120),Z2183,(R u120 Z2909 120)⟩,⟨(R Z704 u94 94),Z1428,Z2381,(R (R Z3207 u94 94) u122 122)⟩⟩,⟨⟨⟨Z181,Z3519,Z181,Z181⟩,(R Z885 u22 22),Z1758,(R Z2592 u122 122)⟩,⟨⟨Z451,Z3951,Z451,Z451⟩,Z1020,Z2011,(R u86 Z2788 86)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4074,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u57 Z1251 57),Z2251,(R u121 Z2937 121)⟩,⟨(R u71 Z745 71),(R (R Z1524 u22 22) u29 29),Z2412,Z3260⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3610,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u86 Z908 86),Z1822,Z2643⟩,⟨⟨Z472,Z3978,Z472,Z472⟩,(R (R u86 Z1127 86) u94 94),(R u57 Z2067 57),(R (R Z2830 u39 39) u56 56)⟩,⟨⟨Z594,Z4142,Z594,Z594⟩,(R (R Z1336 u94 94) u122 122),(R (R Z2299 u46 46) u173 173),(R u57 Z3012 57)⟩,⟨Z773,Z1588,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3388,(R u1 Z39 1),(R u1 Z39 1)⟩,Z801,Z1639,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z367 71),Z3703,(R u71 Z367 71),(R u71 Z367 71)⟩,Z950,Z1866,Z2683⟩,⟨⟨Z499,Z4028,Z499,Z499⟩,(R u71 Z1175 71),Z2148,(R u120 Z2894 120)⟩,⟨(R (R Z678 u46 46) u142 142),Z1385,Z2369,(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z141,Z3472,Z141,Z141⟩,(R u65 Z849 65),Z1729,Z2554⟩,⟨⟨(R u65 Z424 65),Z3824,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1911 37),(R u101 Z2742 101)⟩,⟨⟨(R Z540 u67 67),(R (R Z4056 u29 29) u93 93),(R Z540 u67 67),(R Z540 u67 67)⟩,(R u86 Z1222 86),(R (R Z2193 u44 44) u171 171),(R u57 Z2920 57)⟩,⟨(R u7 Z714 7),Z1437,Z2386,Z3225⟩⟩,⟨⟨⟨Z185,Z3546,Z185,Z185⟩,Z892,(R Z1763 u97 97),Z2606⟩,⟨⟨Z455,Z3959,Z455,Z455⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R (R Z2034 u39 39) u56 56),(R u120 Z2793 120)⟩,⟨⟨Z576,Z4106,Z576,Z576⟩,(R u121 Z1271 121),Z2258,(R u121 Z2941 121)⟩,⟨(R u71 Z751 71),Z1559,Z2420,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3641,(R u71 Z320 71),(R u71 Z320 71)⟩,Z917,(R (R Z1840 u44 44) u164 164),Z2647⟩,⟨⟨Z478,(R (R Z3983 u29 29) u93 93),Z478,Z478⟩,(R u7 Z1137 7),(R u57 Z2080 57),(R u120 Z2837 120)⟩,⟨⟨Z598,Z4148,Z598,Z598⟩,(R (R Z1340 u94 94) u122 122),(R u101 Z2311 101),(R u121 Z3036 121)⟩,⟨Z777,(R Z1600 u93 93),Z2468,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3415,(R u1 Z45 1),(R u1 Z45 1)⟩,Z805,(R Z1653 u94 94),(R u121 Z2516 121)⟩,⟨⟨Z386,Z3754,Z386,Z386⟩,Z961,Z1870,(R u120 Z2692 120)⟩,⟨⟨Z512,(R (R Z4034 u29 29) u93 93),Z512,Z512⟩,Z1199,Z2158,(R u120 Z2899 120)⟩,⟨Z687,Z1391,Z2373,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z158,Z3489,Z158,Z158⟩,Z864,(R Z1737 u33 33),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z436,Z3868,Z436,Z436⟩,Z999,(R u101 Z1935 101),Z2770⟩,⟨⟨Z547,(R (R Z4060 u29 29) u93 93),Z547,Z547⟩,(R u120 Z1226 120),Z2201,(R u57 Z2924 57)⟩,⟨(R u7 Z723 7),(R Z1445 u124 124),Z2394,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3557,(R Z189 u67 67),(R Z189 u67 67)⟩,Z899,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2616 u179 179)⟩,⟨⟨Z459,(R (R Z3964 u29 29) u93 93),Z459,Z459⟩,(R (R Z1075 u69 69) u93 93),Z2052,(R u86 Z2797 86)⟩,⟨⟨Z582,Z4113,Z582,Z582⟩,Z1296,Z2267,(R (R u121 Z2945 121) u122 122)⟩,⟨Z761,Z1571,(R Z2432 u103 103),(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z334,Z3651,Z334,Z334⟩,Z924,Z1847,(R u60 Z2655 60)⟩,⟨⟨Z482,Z3991,Z482,Z482⟩,(R u7 Z1146 7),(R u121 Z2096 121),Z2845⟩,⟨⟨Z626,Z4156,Z626,Z626⟩,Z1358,(R u101 Z2320 101),(R u121 Z3040 121)⟩,⟨Z785,(R Z1605 u93 93),Z2475,Z3328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480019 ok2480019)
