import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2480901 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13422878792) (lf 155653) (lf 155653)) (lf 29139809902597) (lf 1646665) (lf 1908841)) (node (node (lf 112711552966797) (lf 98967589650476) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034123428) (lf 1712209) (lf 16040960233)) (node (node (lf 47830433718291) (lf 15436636262) (lf 47830433718291) (lf 47830433718291)) (lf 106114751733905) (lf 123709622509721) (lf 8523833451)) (node (lf 1319071) (lf 1423172670111186972) (lf 436900846807679008) (lf 3277107))) (node (node (node (lf 4630814725) (lf 85772107743256) (lf 4630814725) (lf 4630814725)) (lf 125905692598437) (lf 128107668906121) (lf 128108608430249)) (node (node (lf 1302663) (lf 12080144436) (lf 1302663) (lf 1302663)) (lf 7315267629) (lf 5839167571) (lf 974947)) (node (node (lf 6715326495144419672198) (lf 15034081376) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282388643) (lf 16846151899) (lf 69827176546398)) (node (lf 53328528777233) (lf 17114259615) (lf 6778806307) (lf 3162443))) (node (node (node (lf 1237127) (lf 139648178307096) (lf 1237127) (lf 1237127)) (lf 56628540137507) (lf 1794255) (lf 9224444023324234498218)) (node (node (lf 11879456909) (lf 13893025846) (lf 11879456909) (lf 11879456909)) (lf 3288719399) (lf 52232641372183) (lf 2023651)) (node (node (lf 14564139161) (lf 125359358771296) (lf 14564139161) (lf 14564139161)) (lf 531454995955236886) (lf 123709890977949) (lf 3260675)) (node (lf 123705863938201) (lf 680003) (lf 486445941139456068) (lf 3342687))) (node (node (node (lf 110511187370117) (lf 139648446742556) (lf 110511187370117) (lf 110511187370117)) (lf 8486322024707362447494) (lf 14832738501) (lf 1067481769849749676)) (node (node (lf 14161240211) (lf 126456722931776) (lf 14161240211) (lf 14161240211)) (lf 26941055115281) (lf 6510288983) (lf 8523800679)) (node (lf 10537361549) (lf 864792845495992472) (lf 105785658223678075989245982) (lf 3326231)) (node (lf 11208532131) (lf 125907840344261) (lf 4353927054535982596166) (lf 10469212167)))) (node (node (node (node (lf 1204357) (lf 688135) (lf 1204357) (lf 1204357)) (lf 55528357404677) (lf 3837319128084159971396) (lf 7047274569)) (node (node (lf 253969) (lf 13087637548) (lf 253969) (lf 253969)) (lf 8560118009301034107016) (lf 12396576851988690042896) (lf 16040927441)) (node (node (lf 47832446984211) (lf 13893173320) (lf 47832446984211) (lf 47832446984211)) (lf 7084346957107568115856) (lf 123159866687640) (lf 2089211)) (node (lf 1302679) (lf 2089153) (lf 141302345474265) (lf 3309885))) (node (node (node (lf 13221568645) (lf 100065759117336) (lf 13221568645) (lf 13221568645)) (lf 99517413499013) (lf 8560262138234951729288) (lf 15638012073)) (node (node (lf 1695919) (lf 13893009460) (lf 1695919) (lf 1695919)) (lf 130304007577771) (lf 14698602707) (lf 1007699)) (node (node (lf 48380659310614) (lf 15436734566) (lf 48380659310614) (lf 48380659310614)) (lf 1482805) (lf 1810525) (lf 17114718431)) (node (lf 53330676293657) (lf 4362469408) (lf 15772459235) (lf 3293515))) (node (node (node (lf 22541666164741) (lf 100066027552796) (lf 22541666164741) (lf 22541666164741)) (lf 88859811120685952352403462) (lf 1925339) (lf 7315742765)) (node (node (lf 11879587985) (lf 125356540198966) (lf 11879587985) (lf 11879587985)) (lf 11879702695) (lf 4353854988144777674774) (lf 2056403)) (node (node (lf 1270064574955225115) (lf 139653278580836) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 12282290327) (lf 121510666272924) (lf 3350935)) (node (lf 106113677861009) (lf 1728707) (lf 486445941139210276) (lf 3260781))) (node (node (node (lf 110512261177481) (lf 105564391079976) (lf 110512261177481) (lf 110512261177481)) (lf 57727112241189) (lf 14832738445) (lf 69826438291503)) (node (node (lf 10537345157) (lf 1695811) (lf 10537345157) (lf 10537345157)) (lf 97318524526761) (lf 5973401625) (lf 7986798647)) (node (lf 14832378013) (lf 1400987) (lf 140202833862871) (lf 3277089)) (node (lf 12013854883) (lf 918844288368394372) (lf 4353927053985891008550) (lf 11543085063)))) (node (node (node (node (lf 1335431) (lf 15033171975) (lf 1335431) (lf 1335431)) (lf 95119098552483) (lf 3837319128084159954952) (lf 7047258153)) (node (node (lf 385055) (lf 11543412780) (lf 385055) (lf 385055)) (lf 15772000427) (lf 123709085556881) (lf 17248886961)) (node (node (lf 84023517546408279781031942) (lf 125357748158536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405347) (lf 6376104027) (lf 1007725)) (node (lf 18144022470681) (lf 17114341551) (lf 8302034753247350751392) (lf 3195205))) (node (node (node (lf 1613957) (lf 109961363914776) (lf 1613957) (lf 1613957)) (lf 8412526037914533249156) (lf 745549) (lf 7315742819)) (node (node (lf 3288473609) (lf 125356405981236) (lf 3288473609) (lf 3288473609)) (lf 97318390243469) (lf 51132995625029) (lf 679987)) (node (node (lf 10805780631) (lf 15033172052) (lf 10805780631) (lf 10805780631)) (lf 16443187381) (lf 6241869909) (lf 141304358772929)) (node (lf 87046201075363972919820304) (lf 17248559281) (lf 15772442787) (lf 3342673))) (node (node (node (lf 40133852274697) (lf 109961632350236) (lf 40133852274697) (lf 40133852274697)) (lf 127005338443943) (lf 6241787981) (lf 13429720636300764741676)) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (lf 1433771) (lf 9076770979996205891734) (lf 9224480056518695862450)) (node (lf 14698127515) (lf 101717107974297) (lf 69825498701915) (lf 3162383)) (node (lf 8265006124671624741008) (lf 55530505183301) (lf 9003056068993060733092) (lf 3285391))) (node (node (node (lf 7379454317793297612932) (lf 11274936360) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 216195324652584968) (lf 663631) (lf 16040943847)) (node (node (lf 85772108710020) (lf 1597524) (lf 85772108710020) (lf 85772108710020)) (lf 11879702697) (lf 5973385289) (lf 17114783927)) (node (lf 2214846487) (lf 4362510365) (lf 8265145767599913156766) (lf 3309861)) (node (lf 24741763391523) (lf 56630687899719) (lf 135805726941351) (lf 12214255623)))) (node (node (node (node (lf 873787397950718084) (lf 15435874311) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565667) (lf 128107668906183) (lf 128108608659657)) (node (node (lf 1187975) (lf 126455380754476) (lf 1187975) (lf 1187975)) (lf 1417261) (lf 14027399313) (lf 1153052362329948336)) (node (node (lf 118208171548823) (lf 1695828) (lf 118208171548823) (lf 118208171548823)) (lf 1482931) (lf 14832853203) (lf 2089087)) (node (lf 53330676293663) (lf 2089143) (lf 9445746396616225063072) (lf 3227975))) (node (node (node (lf 188423) (lf 117657945423896) (lf 188423) (lf 188423)) (lf 30239724216359) (lf 1695949) (lf 15906726115)) (node (node (lf 5436219409) (lf 12214362166) (lf 5436219409) (lf 5436219409)) (lf 1062946280693907620) (lf 48384216547396) (lf 2007267)) (node (node (lf 119307280507017) (lf 123159664394326) (lf 119307280507017) (lf 119307280507017)) (lf 30239992635415) (lf 6510321741) (lf 3187075)) (node (lf 123705863954585) (lf 1153027619828400288) (lf 59930162520101) (lf 3211615))) (node (node (node (lf 79791760533807327459983364) (lf 117658213859356) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127005875298467) (lf 7315628109) (lf 15906676941)) (node (node (lf 1237139) (lf 12885590080) (lf 1237139) (lf 1237139)) (lf 1958063) (lf 53332287348821) (lf 1040503)) (node (lf 981871590655615122) (lf 106115288703145) (lf 69825364451415) (lf 3293455)) (node (lf 2886000675) (lf 55531042086981) (lf 61029942616103) (lf 3187075))) (node (node (node (lf 112710479126669) (lf 123156577386536) (lf 112710479126669) (lf 112710479126669)) (lf 468400752277372936) (lf 1712335) (lf 17114718383)) (node (node (lf 98966516727940) (lf 15033983072) (lf 98966516727940) (lf 98966516727940)) (lf 11879686313) (lf 53332287234073) (lf 2056315)) (node (lf 6375596055) (lf 532509) (lf 53332690051153) (lf 3309867)) (node (lf 55528894275619) (lf 127008023060679) (lf 8781695141208057757862) (lf 1597447))))) (node (node (node (node (node (lf 286725) (lf 1695751) (lf 286725) (lf 286725)) (lf 55528894308389) (lf 40136939708425) (lf 7047274597)) (node (node (lf 918820095555379332) (lf 100067101294636) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560081976655523119240) (lf 53331750395977) (lf 17248936173)) (node (node (lf 30238650343447) (lf 17046683715) (lf 30238650343447) (lf 30238650343447)) (lf 12953460905) (lf 119311441666201) (lf 8523833435)) (node (lf 14966595743) (lf 1581239) (lf 436899747296051232) (lf 3195197))) (node (node (node (lf 306264566675865605) (lf 92369177608216) (lf 306264566675865605) (lf 306264566675865605)) (lf 99517145063557) (lf 8560262142083443769540) (lf 15638241481)) (node (node (lf 1433735) (lf 13087703092) (lf 1433735) (lf 1433735)) (lf 7315234853) (lf 6107603027) (lf 974931)) (node (node (lf 7895918115861830975622) (lf 15301640271) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282388627) (lf 14967070875) (lf 69826908110942)) (node (lf 53330676293661) (lf 1144019870683611294) (lf 6913024035) (lf 3195211))) (node (node (node (lf 1368199) (lf 92369446043676) (lf 1368199) (lf 1368199)) (lf 56628540203047) (lf 1925327) (lf 1941613)) (node (node (lf 14026940557) (lf 12214501430) (lf 14026940557) (lf 14026940557)) (lf 7449485359) (lf 4353854988144777773126) (lf 2023635)) (node (node (lf 101715631349897) (lf 126458870415456) (lf 101715631349897) (lf 101715631349897)) (lf 64874877337622) (lf 123709890863261) (lf 3285391)) (node (lf 106113677893777) (lf 811075) (lf 486445941139456036) (lf 3195235))) (node (node (node (lf 110512261111941) (lf 94569274638376) (lf 110512261111941) (lf 110512261111941)) (lf 8486322024707295297670) (lf 15906480325) (lf 1957999)) (node (node (lf 10537345171) (lf 139650862661696) (lf 10537345171) (lf 10537345171)) (lf 35737416572945) (lf 53332287348761) (lf 8523800663)) (node (lf 14832345243) (lf 833265998702641304) (lf 123710025195735) (lf 3277083)) (node (lf 11476967587) (lf 112713432342661) (lf 4353927054535982596134) (lf 10470088732)))) (node (node (node (node (lf 1335429) (lf 1106004) (lf 1335429) (lf 1335429)) (lf 55528894275589) (lf 3246987285079943315464) (lf 7047274537)) (node (node (lf 385041) (lf 109962706092076) (lf 385041) (lf 385041)) (lf 1342130966025822242) (lf 12396644407632502292496) (lf 17248919785)) (node (node (lf 47832447049751) (lf 13422461000) (lf 47832447049751) (lf 47832447049751)) (lf 3691421747) (lf 119311374549144) (lf 2056427)) (node (lf 14966579351) (lf 12953510063) (lf 141302345474257) (lf 3326269))) (node (node (node (lf 1155205) (lf 105563317338136) (lf 1155205) (lf 1155205)) (lf 125906229502117) (lf 8560262142083443769480) (lf 1049465172316979368)) (node (node (lf 927837191354318982) (lf 12080283700) (lf 927837191354318982) (lf 927837191354318982)) (lf 95119232770189) (lf 14430134419) (lf 1007667)) (node (node (lf 48380189523976) (lf 17046683727) (lf 48380189523976) (lf 48380189523976)) (lf 3557179428) (lf 53332555817045) (lf 9445881521099734106334)) (node (lf 53330676293649) (lf 12953526449) (lf 15369789603) (lf 3342667))) (node (node (node (lf 40133852209157) (lf 105563585773596) (lf 40133852209157) (lf 40133852209157)) (lf 100616656707747) (lf 1053962173398220994) (lf 7315693645)) (node (node (lf 14027071633) (lf 126456051843126) (lf 14027071633) (lf 14027071633)) (lf 1450159) (lf 9076798002144061571270) (lf 1859795)) (node (node (lf 10671595675) (lf 139653412798566) (lf 10671595675) (lf 10671595675)) (lf 9076626847213796245654) (lf 123160135041180) (lf 3178761)) (node (lf 123705863905425) (lf 1859779) (lf 9003074085041039229124) (lf 3211631))) (node (node (node (lf 110512261243017) (lf 11274838056) (lf 110512261243017) (lf 110512261243017)) (lf 26940786663433) (lf 15906480269) (lf 13503584176538450182222)) (node (node (lf 12147990681) (lf 1597519) (lf 12147990681) (lf 12147990681)) (lf 106114751783085) (lf 53332287332425) (lf 7986667575)) (node (lf 14832345229) (lf 2056363) (lf 123710025162911) (lf 3293473)) (node (lf 15235113123) (lf 1026930679425286276) (lf 131407143526599) (lf 11543830572)))) (node (node (node (node (lf 1335443) (lf 15033491552) (lf 1335443) (lf 1335443)) (lf 99517145063587) (lf 114912455614661) (lf 57731139051561)) (node (node (lf 647199) (lf 117659287601196) (lf 647199) (lf 647199)) (lf 11745452195) (lf 14027432081) (lf 1153052362330144976)) (node (node (lf 100615582834835) (lf 126457259802696) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 6241869907) (lf 1007709)) (node (lf 53328528793629) (lf 17114341535) (lf 9445746397716005191840) (lf 3227973))) (node (node (node (lf 13221798021) (lf 10201194520) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 745551) (lf 7449960547)) (node (node (lf 5435957257) (lf 126455917625396) (lf 5435957257) (lf 5435957257)) (lf 130304007577741) (lf 51133264076869) (lf 549504032302579762)) (node (node (lf 10268893321) (lf 15301640276) (lf 10268893321) (lf 10268893321)) (lf 16443154597) (lf 53332555767885) (lf 17248821441)) (node (lf 106113677910173) (lf 17248559265) (lf 8634112179769926238370) (lf 3227987))) (node (node (node (lf 40134926016521) (lf 10469629980) (lf 40134926016521) (lf 40134926016521)) (lf 127005875314855) (lf 7315529805) (lf 15906726117)) (node (node (lf 3422740499) (lf 109964048269376) (lf 3422740499) (lf 3422740499)) (lf 16040452267) (lf 9076798002144061472918) (lf 16443547829)) (node (lf 10671579283) (lf 106115288719529) (lf 69825498701911) (lf 3211535)) (node (lf 1335331) (lf 55531042054213) (lf 9003074083391570215076) (lf 3309935))) (node (node (node (lf 24740957888517) (lf 13892911144) (lf 24740957888517) (lf 24740957888517)) (lf 468400752277372964) (lf 647239) (lf 17114718443)) (node (node (lf 98966516727954) (lf 14362001475) (lf 98966516727954) (lf 98966516727954)) (lf 12953460911) (lf 48933972287513) (lf 16577781975)) (node (lf 6375612447) (lf 532533) (lf 9371954918371161129118) (lf 3211559)) (node (lf 29139809902627) (lf 98530627489893313900199942) (lf 131407143297191) (lf 12214919222)))) (node (node (node (node (lf 1089541) (lf 15436144742) (lf 1089541) (lf 1089541)) (lf 125906229436579) (lf 119310502125705) (lf 128108608659625)) (node (node (lf 1302673) (lf 139649520484396) (lf 1302673) (lf 1302673)) (lf 3020251173) (lf 15101206673) (lf 1153052362061512880)) (node (node (lf 118209782161559) (lf 14362001487) (lf 118209782161559) (lf 118209782161559)) (lf 12148170915) (lf 16846135515) (lf 572024230805094494)) (node (lf 18143888220177) (lf 2089135) (lf 1859683) (lf 3260743))) (node (node (node (lf 319495) (lf 123155503644696) (lf 319495) (lf 319495)) (lf 56628003282983) (lf 1679555) (lf 16846266603)) (node (node (lf 2951695242168969035784) (lf 13087719478) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1062946280693907596) (lf 50583239802948) (lf 2007251)) (node (node (lf 10805780617) (lf 125358687682646) (lf 10805780617) (lf 10805780617)) (lf 30239925518358) (lf 6510321693) (lf 3195139)) (node (lf 123708011454623) (lf 1597507) (lf 59930430971973) (lf 3244383))) (node (node (node (lf 79791760605864921497911300) (lf 123155772080156) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005875364007) (lf 14027432133) (lf 15906676909)) (node (node (lf 1269907) (lf 117660629778496) (lf 1269907) (lf 1269907)) (lf 1450033) (lf 48934106603593) (lf 974951)) (node (lf 1286173) (lf 106115288703129) (lf 69825364418591) (lf 3326223)) (node (lf 3422871587) (lf 55531042021381) (lf 61029808365607) (lf 3219847))) (node (node (node (lf 112711552868493) (lf 125355600674856) (lf 112711552868493) (lf 112711552868493)) (lf 468400752277356552) (lf 1695943) (lf 140203773485287)) (node (node (lf 1237015) (lf 15301640259) (lf 1237015) (lf 1237015)) (lf 106114751766673) (lf 6510288921) (lf 1040507)) (node (lf 423355959239458838) (lf 434221) (lf 53332689952801) (lf 3178801)) (node (lf 29140078370853) (lf 7896134315035445444742) (lf 9076843046387410583718) (lf 1105987))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1105999) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528088969221) (lf 57729259986953) (lf 57731273498697)) (node (node (lf 918828891648401540) (lf 105564659515436) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560118005452542083208) (lf 53331750395921) (lf 16040960209)) (node (node (lf 47830836387863) (lf 17047249022) (lf 47830836387863) (lf 47830836387863)) (lf 11879653521) (lf 123709622395033) (lf 17114816747)) (node (lf 1302683) (lf 1581231) (lf 123710025212121) (lf 3244349))) (node (node (node (lf 9463472261) (lf 94568200896536) (lf 9463472261) (lf 9463472261)) (lf 125906229469349) (lf 7969930299079227113608) (lf 15638241449)) (node (node (lf 1433759) (lf 109963242962996) (lf 1433759) (lf 1433759)) (lf 7315234829) (lf 5704933395) (lf 974899)) (node (node (lf 1253401) (lf 15302516836) (lf 1253401) (lf 1253401)) (lf 1466531) (lf 14698569883) (lf 17249067255)) (node (lf 35736342700049) (lf 1581121) (lf 106993846205060452603936802) (lf 3244363))) (node (node (node (lf 1630343) (lf 94568469331996) (lf 1630343) (lf 1630343)) (lf 88858040197222780681601030) (lf 1794243) (lf 7315742821)) (node (node (lf 10805715081) (lf 117659958689846) (lf 10805715081) (lf 10805715081)) (lf 7449468967) (lf 4353854988144777773078) (lf 2023603)) (node (node (lf 7969822190145161576584) (lf 139653010145376) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416639143) (lf 123160135155916) (lf 3293443)) (node (lf 123705863938193) (lf 1614019) (lf 468429893160960036) (lf 3228003))) (node (node (node (lf 92919001391241) (lf 98967321215016) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 13758931085) (lf 69826438324327)) (node (node (lf 12147957907) (lf 13422362691) (lf 12147957907) (lf 12147957907)) (lf 11215841098488869093392) (lf 5973401673) (lf 8523800631)) (node (lf 121506572230797) (lf 864792845495894168) (lf 140202833862875) (lf 3178785)) (node (lf 15235063971) (lf 125907571875973) (lf 4353900032388126785574) (lf 11274616839)))) (node (node (node (node (lf 1597573) (lf 14362001415) (lf 1597573) (lf 1597573)) (lf 88253503491431971867082756) (lf 3837319124235667931144) (lf 57731273269289)) (node (node (lf 647185) (lf 11543371820) (lf 647185) (lf 647185)) (lf 11745468587) (lf 14027432137) (lf 17248919729)) (node (node (lf 84022336846697872777953286) (lf 117661166649416) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3557187619) (lf 123159866572952) (lf 2056411)) (node (lf 1826975) (lf 12953510047) (lf 141302345441441) (lf 3350935))) (node (node (node (lf 13221601413) (lf 10201096216) (lf 13221601413) (lf 13221601413)) (lf 125905692565637) (lf 8560262142083443753096) (lf 1925227)) (node (node (lf 1187857) (lf 117659824472116) (lf 1187857) (lf 1187857)) (lf 130303739125925) (lf 14698569875) (lf 811091)) (node (node (lf 396334361072549896) (lf 17047347326) (lf 396334361072549896) (lf 396334361072549896)) (lf 12416622771) (lf 6510321755) (lf 17249067233)) (node (lf 87045020344130017658339344) (lf 12953526433) (lf 15772475619) (lf 3178833))) (node (node (node (lf 40134925950981) (lf 10469531676) (lf 40134925950981) (lf 40134925950981)) (lf 127004935774371) (lf 1679437) (lf 7315693613)) (node (node (lf 14027202705) (lf 139650191573046) (lf 14027202705) (lf 14027202705)) (lf 16040468655) (lf 8191327264458147414166) (lf 1859763)) (node (lf 120407194837147) (lf 106115288719541) (lf 1826911) (lf 3211529)) (node (lf 123708011454617) (lf 1613893) (lf 9003074085041039229092) (lf 3244399))) (node (node (node (lf 6198790635083801870468) (lf 13087604776) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 57727112241161) (lf 8707854109071898083468) (lf 13503516619794991923246)) (node (node (lf 12147957893) (lf 1695939) (lf 12147957893) (lf 12147957893)) (lf 11879702701) (lf 6510288981) (lf 17114783975)) (node (lf 990879889489084556) (lf 137450900242586) (lf 140202833862815) (lf 3326241)) (node (lf 8338730055520019054755) (lf 1026932878448541828) (lf 131407143526567) (lf 12080021511)))) (node (node (node (node (lf 1597587) (lf 15301640199) (lf 1597587) (lf 1597587)) (lf 125905424130211) (lf 119311039013063) (lf 7047028777)) (node (node (lf 647215) (lf 123156845821996) (lf 647215) (lf 647215)) (lf 15771984035) (lf 15101206729) (lf 1153052362330144944)) (node (node (lf 118207768879251) (lf 139651399532616) (lf 118207768879251) (lf 118207768879251)) (lf 11289650596080848748562) (lf 6376087635) (lf 893021)) (node (lf 35736342749209) (lf 1499311) (lf 9445746397716005126304) (lf 3342661))) (node (node (node (lf 1105927) (lf 13892780056) (lf 1105927) (lf 1105927)) (lf 30239321546787) (lf 876623) (lf 4501501009324950700074)) (node (node (lf 3288604689) (lf 139650057355316) (lf 3288604689) (lf 3288604689)) (lf 130303739076749) (lf 414379549934633028) (lf 2023669)) (node (node (lf 12416393367) (lf 15435874388) (lf 12416393367) (lf 12416393367)) (lf 1098979476296319140) (lf 6510321749) (lf 141304291655872)) (node (lf 123705863954589) (lf 141300197695665) (lf 1876069) (lf 3277139))) (node (node (node (lf 40134926082057) (lf 13892812828) (lf 40134926082057) (lf 40134926082057)) (lf 100617059360931) (lf 6241755205) (lf 15906726061)) (node (node (lf 5570224147) (lf 12885549120) (lf 5570224147) (lf 5570224147)) (lf 1433767) (lf 9076798001593970114710) (lf 16443539636)) (node (lf 14698143899) (lf 106115288719513) (lf 53332690001951) (lf 3244303)) (node (lf 2617548835) (lf 46734143692805) (lf 9003074085041038983332) (lf 3342703))) (node (node (node (lf 95117487743109) (lf 11274977320) (lf 95117487743109) (lf 95117487743109)) (lf 3837138962656239321096) (lf 778319) (lf 17114718439)) (node (node (lf 98966248243332) (lf 14362894422) (lf 98966248243332) (lf 98966248243332)) (lf 106114751766697) (lf 5973385241) (lf 16577781943)) (node (lf 2080595991) (lf 4362444829) (lf 9371954918370892693662) (lf 3227943)) (node (lf 55528088969251) (lf 98531217785703672605851654) (lf 9076870068535266394310) (lf 12885426183)))) (node (node (node (node (lf 2483101701) (lf 17046683655) (lf 2483101701) (lf 2483101701)) (lf 99517413531813) (lf 114912455598217) (lf 15638257865)) (node (node (lf 1433745) (lf 100067638165556) (lf 1433745) (lf 1433745)) (lf 7315234859) (lf 8265082710607389065360) (lf 1153051262549885104)) (node (node (lf 118209782145171) (lf 14362992726) (lf 118209782145171) (lf 118209782145171)) (lf 12148170899) (lf 14832853147) (lf 69827176611950)) (node (lf 35736342732825) (lf 2089119) (lf 6913040483) (lf 3293511))) (node (node (node (lf 581639) (lf 125354526933016) (lf 581639) (lf 581639)) (lf 56628540153895) (lf 1794253) (lf 15906726059)) (node (node (lf 9731940489) (lf 109963377180726) (lf 9731940489) (lf 9731940489)) (lf 1062944631225090188) (lf 50583441154116) (lf 2007219)) (node (node (lf 12416393353) (lf 126458199326806) (lf 12416393353) (lf 12416393353)) (lf 64874877435942) (lf 6241820749) (lf 3227907)) (node (lf 88521223381137) (lf 565315) (lf 57731139018789) (lf 3277151))) (node (node (node (lf 92918464454789) (lf 125354795368476) (lf 92918464454789) (lf 92918464454789)) (lf 6715398561535624495238) (lf 14832771277) (lf 15906480301)) (node (node (lf 1728659) (lf 123158187999296) (lf 1728659) (lf 1728659)) (lf 26941189365801) (lf 5973401685) (lf 974935)) (node (lf 6241394717) (lf 101716973658265) (lf 105784551419033653416149022) (lf 3211543)) (node (lf 3422904355) (lf 97926090784102505085681668) (lf 56631493189671) (lf 10200743943))) (node (node (node (lf 95118293049477) (lf 126455112319016) (lf 95118293049477) (lf 95118293049477)) (lf 101716705222793) (lf 1827023) (lf 131407411994799)) (node (node (lf 17044108140563) (lf 15302418532) (lf 17044108140563) (lf 17044108140563)) (lf 12953460909) (lf 5973286937) (lf 1007723)) (node (lf 10805829787) (lf 434205) (lf 436900847076180048) (lf 3211569)) (node (lf 24741763391493) (lf 8486430125394151096454) (lf 9076870068535266164902) (lf 1597575))))) (node (node (node (node (node (lf 1106053) (lf 1695879) (lf 1106053) (lf 1106053)) (lf 55528894341157) (lf 44535120437257) (lf 57731273498665)) (node (node (lf 139271) (lf 11543273516) (lf 139271) (lf 139271)) (lf 8560118009301034123400) (lf 53331750363153) (lf 16040960177)) (node (node (lf 47832447000599) (lf 13422420040) (lf 47832447000599) (lf 47832447000599)) (lf 12953460881) (lf 123159866687688) (lf 17114816731)) (node (lf 14966579355) (lf 1581215) (lf 123710025212113) (lf 3277117))) (node (node (node (lf 1122437) (lf 98966247473176) (lf 1122437) (lf 1122437)) (lf 125905424130181) (lf 8560226109437932765320) (lf 128108474212521)) (node (node (lf 1695903) (lf 12080242740) (lf 1695903) (lf 1695903)) (lf 97318390292621) (lf 102157552558725185994768402) (lf 1007715)) (node (node (lf 18143619768329) (lf 15435874383) (lf 18143619768329) (lf 18143619768329)) (lf 1466515) (lf 9224371956933029675162) (lf 17249067231)) (node (lf 53328528744465) (lf 4362477601) (lf 15504023779) (lf 3260747))) (node (node (node (lf 1122313) (lf 98966515908636) (lf 1122313) (lf 1122313)) (lf 88859811084653856798556166) (lf 1925315) (lf 59930565189677)) (node (node (lf 11879456905) (lf 123157516910646) (lf 11879456905) (lf 11879456905)) (lf 495422350444281894) (lf 4353827965996922093590) (lf 2056419)) (node (node (lf 1269787) (lf 126459138850916) (lf 1269787) (lf 1269787)) (lf 12416639127) (lf 123160135155868) (lf 3326211)) (node (lf 123708011454621) (lf 1630403) (lf 486444291670442020) (lf 3178861))) (node (node (node (lf 110511187435657) (lf 100066832859176) (lf 110511187435657) (lf 110511187435657)) (lf 22542605918217) (lf 15906611405) (lf 69826438324271)) (node (node (lf 12147990675) (lf 13423370312) (lf 12147990675) (lf 12147990675)) (lf 11215908654132681342992) (lf 48934106505241) (lf 7986798679)) (node (lf 10805813389) (lf 864792845361676440) (lf 123710025195679) (lf 3244321)) (node (lf 11476983971) (lf 1026932878649893058) (lf 4353927054535982366758) (lf 11275395112)))) (node (node (node (node (lf 1204359) (lf 14362402902) (lf 1204359) (lf 1204359)) (lf 88255274414894044026257412) (lf 3837319128084159971336) (lf 7047258185)) (node (node (lf 385031) (lf 13892943916) (lf 385031) (lf 385031)) (lf 11611234467) (lf 15101206733) (lf 17248886993)) (node (node (lf 84023517438318590189256710) (lf 123158724870216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3557187603) (lf 1794139) (lf 8255283293)) (node (lf 1318945) (lf 17114341559) (lf 9445746397716005191888) (lf 3178821))) (node (node (node (lf 1351813) (lf 13087473688) (lf 1351813) (lf 1351813)) (lf 125906229436549) (lf 647245) (lf 7449976939)) (node (node (lf 2214731785) (lf 123157382692916) (lf 2214731785) (lf 2214731785)) (lf 130303739125901) (lf 981902380672499858) (lf 811059)) (node (node (lf 48380659310600) (lf 14362001492) (lf 48380659310600) (lf 48380659310600)) (lf 12416622757) (lf 53332555816989) (lf 17249067201)) (node (lf 87046200935750735069642768) (lf 17248559289) (lf 15504007331) (lf 3211601))) (node (node (node (lf 22541666230281) (lf 13087506460) (lf 22541666230281) (lf 22541666230281)) (lf 100617059377319) (lf 5436448837) (lf 7315497005)) (node (node (lf 7674638256168252833928) (lf 12885450816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745452199) (lf 9076798002144061571222) (lf 1728691)) (node (lf 10537361555) (lf 101717107974313) (lf 53332690034775) (lf 3326217)) (node (lf 123708011454609) (lf 46734412161093) (lf 8707908163813707907236) (lf 3260783))) (node (node (node (lf 7379382255801213173892) (lf 109962437656616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26940786647049) (lf 1695823) (lf 13503584176538449985582)) (node (node (lf 12147990661) (lf 688195) (lf 12147990661) (lf 12147990661)) (lf 106114751783081) (lf 53332287332377) (lf 17114783959)) (node (lf 1302559) (lf 4362510381) (lf 140202699612375) (lf 3195173)) (node (lf 1351717) (lf 1630279) (lf 135805726941383) (lf 12080701492)))) (node (node (node (node (lf 1597603) (lf 15301927012) (lf 1597603) (lf 1597603)) (lf 99517413499043) (lf 114912455614601) (lf 15638257893)) (node (node (lf 9961593105864873607174) (lf 125355869110316) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053937981860438178) (lf 123709085524113) (lf 1071986469257216176)) (node (node (lf 100615985504407) (lf 688207) (lf 100615985504407) (lf 100615985504407)) (lf 12282405043) (lf 14967087323) (lf 8188166236)) (node (lf 53328528793625) (lf 1499295) (lf 9445746397715736690848) (lf 3211591))) (node (node (node (lf 73735) (lf 10201235480) (lf 73735) (lf 73735)) (lf 56627600613411) (lf 12175328519692063703106) (lf 16040960235)) (node (node (lf 5436088337) (lf 105565330604086) (lf 5436088337) (lf 5436088337)) (lf 792728653582860428) (lf 50583441154130) (lf 2056437)) (node (node (lf 14563877015) (lf 17046683732) (lf 14563877015) (lf 14563877015)) (lf 1499191) (lf 53332555767837) (lf 3162371)) (node (lf 106113677910169) (lf 141300197630113) (lf 59930162520133) (lf 3162463))) (node (node (node (lf 79790579942186610048679940) (lf 10469670940) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005338427555) (lf 7315497029) (lf 130307900350637)) (node (node (lf 369322658980085779) (lf 13893107776) (lf 369322658980085779) (lf 369322658980085779)) (lf 16040452263) (lf 1777753) (lf 2023543)) (node (lf 14698111123) (lf 101717107875993) (lf 69825498701855) (lf 3260687)) (node (lf 2885984291) (lf 55530236715013) (lf 1892455) (lf 3252619))) (node (node (node (lf 95118293082253) (lf 117659019165736) (lf 95118293082253) (lf 95118293082253)) (lf 468396903785332744) (lf 909391) (lf 16040911023)) (node (node (lf 98966516678788) (lf 15033172035) (lf 98966516678788) (lf 98966516678788)) (lf 97318390276241) (lf 6510288969) (lf 16577650871)) (node (lf 6375596059) (lf 532525) (lf 1843297) (lf 3309863)) (node (lf 55528357404707) (lf 98531217821735768159698950) (lf 9076870068535266394278) (lf 12886007872)))) (node (node (node (node (lf 4630585349) (lf 17046757502) (lf 4630585349) (lf 4630585349)) (lf 95119098552453) (lf 128107668971721) (lf 15638257833)) (node (node (lf 1695889) (lf 105565196386356) (lf 1695889) (lf 1695889)) (lf 3288703013) (lf 1728595) (lf 1007735)) (node (node (lf 118209782210711) (lf 15033172047) (lf 118209782210711) (lf 118209782210711)) (lf 1499315) (lf 14967070931) (lf 69827176611934)) (node (lf 53328528777241) (lf 17114259631) (lf 7181475939) (lf 3342663))) (node (node (node (lf 1122439) (lf 126454038577176) (lf 1122439) (lf 1122439)) (lf 30239724199971) (lf 1925325) (lf 16040943787)) (node (node (lf 10805715085) (lf 12214460470) (lf 10805715085) (lf 10805715085)) (lf 1062946280693858444) (lf 1761367) (lf 2056439)) (node (node (lf 14563877001) (lf 139652339056726) (lf 14563877001) (lf 14563877001)) (lf 64874877435926) (lf 6241820701) (lf 3252619)) (node (lf 106113677893785) (lf 581699) (lf 59930162274341) (lf 3318163))) (node (node (node (lf 92919001325701) (lf 126454307012636) (lf 92919001325701) (lf 92919001325701)) (lf 8486285992611741450374) (lf 15906513101) (lf 130307497500845)) (node (node (lf 12013756563) (lf 125357211287616) (lf 12013756563) (lf 12013756563)) (lf 35737416622121) (lf 48934106603545) (lf 974903)) (node (lf 10805813403) (lf 106115288604825) (lf 105785658228184424664121374) (lf 3277079)) (node (lf 3615787041520735256611) (lf 97926681079912863791333380) (lf 61029808136231) (lf 10201653272))) (node (node (node (lf 112711552835717) (lf 139649252048936) (lf 112711552835717) (lf 112711552835717)) (lf 6789194545579406164104) (lf 1958095) (lf 9372022478413690945710)) (node (node (lf 30238247673875) (lf 15435874371) (lf 30238247673875) (lf 30238247673875)) (lf 11879686289) (lf 123709622509769) (lf 1007707)) (node (lf 10805829783) (lf 368669) (lf 436900847076180000) (lf 3309873)) (node (lf 55528357437477) (lf 8486466157489704943750) (lf 9076870067985174806694) (lf 13422362631))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x253649784e11261 0x253e27084f71219 0x254626286b1067d 0xcf22aac10b0aaa) (w 0x254e11e85e30d5e 0xa1a223c4470031 0x2aa4aac61f04a6 0xaea4abc1c5036a)) (q (w 0x8ac315495986d2 0x1dea4adc2bf043a 0x25c17287510fb2 0x1dee1ce80aa85cb) (w 0x1d1a4aec15106d9 0x1a6a4afc0050e92 0x98a4b0c49b060a 0x258e143828903c2))) (q (q (w 0x10dc39e87d70f49 0x12a426a4965800a 0x1439f873c92cf 0x1cec3ed87528e7f) (w 0x170a4b4c005012e 0x25b62ce896b83fe 0x16524b7c4ad0da1 0x196c2e649718936)) (q (w 0x254e374895292e7 0x25d632d822b0b99 0x258a4bbc3cd0971 0xe4c18180ab00ca) (w 0x8f419e496386be 0x25ee0f3826292f3 0x15fa4bec077019d 0x1d243ad497f8a76)))) (q (q (q (w 0x1d6e3cf8749812e 0xd024c0c077057d 0x260e37485e30d5e 0x16c3a887d90e95) (w 0x14fc25b4985812e 0x21424c3c4dd0942 0xe3c4b1498981d6 0x262e305891292c7)) (q (w 0x22924c6c1cb0155 0xc6419a498f86e6 0x264e36982251323 0x26562a185410895) (w 0xbfc15f80c30d39 0x8f42f140c38cb6 0x26660c28526932f 0x1c6a4cdc3230031))) (q (q (w 0x154c2bf499d8a9a 0x169c30d85f6933f 0x8f430582729343 0x14dc0d1857e9347) (w 0xd2c0c481228347 0x1d4c3ed87a2934b 0xa124d3c097086e 0x26a6313835d044a)) (q (w 0x26ae1ad835d10d1 0x2aa4d6c4ed0979 0x17124d7c80b1232 0x10aa4d8c59d0c06) (w 0x23c400c49b3892a 0xd741af889e91e3 0x26de10e8896936b 0x22124d6c5371359))))) (q (q (q (q (w 0x9fa4dcc2f90606 0x26ee17a821d06b2 0xbf424a87330d39 0x128425c49bd8cb6) (w 0xfb24e0c4dd137f 0x270e215842908b6 0xcd24e2c31b0669 0xbbc05549c78426)) (q (w 0x11e423d842a85df 0x272e0c080aa9393 0xe1c05549cd8596 0xae42358082939f) (w 0xc2c19e49d1856e 0x10a24eac6df13a7 0x644ebc3c5078e 0x276e185832a93b3))) (q (q (w 0xd2a4eec9b90511 0xa224efc24b0642 0x13424f0c2f5043a 0x1e6a4f1c3f90de6) (w 0x149c225479b8fa2 0x279e129828493cb 0x27a610e82f90511 0xa124f5c5a70b95)) (q (w 0xb4405549ed842a 0xc9c192801893df 0xbe4110828893e3 0x27d614782b893e7) (w 0x27de14381e10511 0x27e61c883930155 0x27ee24a85050b31 0x27ba4fec2e90155)))) (q (q (q (w 0x5f44f7c36d0302 0x27fe2a9871e82fb 0x112a4e7c385139d 0xa3c1b64a0182a2) (w 0x266e190899a9407 0x1dea502c37b1109 0xddc44a477b8736 0x28263d18436940f)) (q (w 0x1352505c5ab0b99 0xd644f04a0d87f2 0x283e16a828693c3 0xe54508c3970155) (w 0x28562b580aa9427 0x237250bc49f099d 0x1c7a50cc1bf0382 0x1c8250dc6a50d56))) (q (q (w 0x1ba34fc7230d3e 0xa0c1ab8025017a 0x2cc20447218502 0x12842624723881a) (w 0x61c2918572943b 0x18bc31985c0830f 0x2c405783a8943f 0x11e423f86969443)) (q (w 0x278c36585fa9447 0x1f6c39d4a2587f2 0x28a62ce85c2944f 0x28ae35984b10b81) (w 0x1ce639c87a1086d 0x28b606482cd0155 0x2aa517c4990155 0x172a179c30705e6)))))) (q (q (q (q (q (w 0x2aa518c6530b52 0x8542e64a3385e2 0x158c25484ca946b 0x19c42d685f4946f) (w 0x28ee1c982f29473 0x60e0c180c90155 0x264251ec2270509 0x29063698a3f86b6)) (q (w 0x290e06d851d02b1 0x291611e860d04ed 0x291e303823d04e5 0x292601c803b0681) (w 0x17ea525c6e912f1 0x169c37983f90c32 0x293e08d834a949b 0xd2c0a280271335))) (q (q (w 0x6e44c6499b8236 0x118c01483e8931b 0x89c14285cd0ba2 0x169c30d8a3494a3) (w 0x294e1f285d0946b 0x295602a84fd0255 0x179252bc081057d 0x1d0c3d34a598466)) (q (w 0x7f413d4743886e 0x296e30d85cc8f4f 0x252a52ec1ef0655 0x1540974a5f8db6) (w 0x12f2531c4f314c3 0x67c5304a65879a 0x29a61e984bc94cf 0x1ab425c4a6b89d6)))) (q (q (q (w 0x14dc5354a6d8b8a 0x13bc0d4812894df 0x29ce119827294e3 0x170253ac11b09a1) (w 0x128425a4a778b3a 0x1e963d2843694f3 0xd2a53dc6df1199 0xfbc2fa4a7d823a)) (q (w 0x2a0630b85cc94ff 0x2a0e11283590669 0x1782542c4a1096d 0x1d4c04b4a878b3a) (w 0x2a2627c8a668ea7 0x160a545c6630d31 0x13042074a8d833e 0xbec17580aa951f))) (q (q (w 0x2a461f885e485d7 0x2a4e08386eb067d 0x112a4d2c24b1349 0x9e254ac70b0e1a) (w 0x8dc2f24a978466 0x2a6e2a684d49533 0x2a7619586b1096d 0x1c5c1e686430ba5)) (q (w 0xf4c53b4a9f897a 0x2a8610189da94ef 0x2a8e08180ff12d1 0x12da541c6d31505) (w 0x2a7e54f8aa58d52 0x28dc2fa85ad0895 0x14d425b4aa787f2 0x2aae03584289553))))) (q (q (q (q (w 0x2ab635a86c50669 0x136c557c3d30971 0x38c00c4ab18942 0x9fa55ac0e91567) (w 0x4bc195804703de 0x2ae61b988b4956f 0x135255dc6cb0bfd 0x272a20dc4cf0836)) (q (w 0x238a4e5c34b05aa 0x121c2074abd86e6 0x2b061be8860957f 0x238a561c7ab086d) (w 0x4ec0374ac586f2 0x15ca09dc0c5004e 0x2b1e26884d30952 0x2b2637686750be9))) (q (q (w 0xa1a565c0ff0255 0x41c0954acd80d6 0x1e4e3eb8792959f 0x1cde3ec87370009) (w 0x17da568c6fb0e3d 0x1a41434ad38c3a 0x19dc2fb4ad5860a 0x2b5e35a86b904a2)) (q (w 0x7b256cc1ef13b5 0xa3c15b4adb851e 0xa442254add8422 0x87c06782b70922) (w 0x1dc56e801900ba 0x18fe31f829695bf 0x2b862d385a90cfd 0x2b8e07d854d099d)))) (q (q (q (w 0xae414682910cfd 0x235c1bd88850cb6 0x2b9e2d38ac895cb 0x151a51ec0631479) (w 0x172a2a3c54b087a 0x11142a2454b8c46 0x12842634ae98876 0x175435c85ce95d7)) (q (w 0x2bb635484b48bab 0x2bbe23f84790d35 0x131a578c065019d 0x2aa579c4a107e2) (w 0x46c0a24af58232 0xe7c1d080aa95ef 0xbbe18082ee95f3 0x108a4c5c98b10dd))) (q (q (w 0x21f257dc3c5078e 0x262e4c586150c12 0x2aa57ec6c90e55 0x108a1c5c38d0716) (w 0x134a57fc46108ba 0x161c24b867d15ea 0x2bfc2158aa70896 0x141437983f9146e)) (q (w 0x28de36c8a5e8cfb 0x297e28c85170995 0x1bcc1fc8aff0a8a 0x198c38e4aa78a06) (w 0x6fc0e6854695eb 0x119c31b844a9603 0x2852581c69b0d3a 0x266c269806704b6))))))) (q (q (q (q (q (q (w 0xfe408d867d06aa 0x18745808503154e 0x207c420893f119a 0x1b7c51b892d120a) (w 0x266e36b86d90dba 0x1a6a50ac6250ba9 0x1cb45724a378cc6 0x88432d869d0d2e)) (q (w 0x180c4dc88df092a 0x20ac035867d11c2 0x137427a88dd11b6 0x1fdc46b88d109da) (w 0x19f6300837b110a 0x173e11085a70b9d 0x1752572ca8511b5 0x237c38b8b058c86))) (q (q (w 0x7bc2de86a9079a 0x14a44ed84b7097a 0x16f645b867d0c02 0x10b431b858b0e55) (w 0x1bbc2b4806b0896 0x237446d882b0a82 0x135c27684dd09ea 0x170447183cd096e)) (q (w 0x1a9c35486fb1096 0x14a438b837d0df2 0x119c32188d711a2 0x196c46f458b8c52) (w 0x162e1bd88850b16 0x1c5a33ec115099d 0x12f425b85bf0d52 0xdb2583c4ed13b6)))) (q (q (q (w 0x59603e816513e2 0x15042258291057a 0xdf40f7884b0a86 0x1fdc46b88d113b6) (w 0x2c2e1e685d49613 0x13b458384bd11be 0x112a586c9db03de 0x150c2a08b0f8e16)) (q (w 0x212c58688dd1612 0x235c468852906fa 0x16f42c5837b110a 0x2c3a2c5c629116e) (w 0x146c46f85d308c2 0x7bc10186c70d6e 0x235c46889db1612 0xcaa2dec37b110a))) (q (q (w 0x196c46f8b098406 0xc2c1bd88850b7a 0xf7c3c687948b7b 0x1c5c00284570e8e) (w 0x12f425b86a9094a 0x2c1c4ed81f30402 0x14a42de88dd09da 0x22dc46787f50802)) (q (w 0x12d22c5c58b10d2 0xee22dec4a109ba 0x14141b14b0d86be 0x18a40e383b90b2e) (w 0xbf423e8aef10aa 0x56c2a44b0f892a 0x10e42208b0f1623 0x2c4e1be8848961f))))) (q (q (q (q (w 0x2c5630e86750d35 0x165c58bc54d0e3d 0x71c542889309fe 0x1ccc294837d108a) (w 0x2c6636c86fb092a 0x188c4318aa1112d 0x15ac1798b030c52 0x209458085970a2e)) (q (w 0x135c26e84f51126 0x1fac44788831632 0x1254399889b1112 0x27c43684b198712) (w 0x146c2f885ed1637 0x152414184450a32 0x33c03b82b500ea 0x2740e780690cfe))) (q (q (w 0x10b22f6c4670132 0x2c6a2f8cafb07da 0x146428d85eb0bde 0xf1c0228b0307fe) (w 0xf141f645eb8d36 0xfb42f5842687db 0xca436a85f109fe 0x1254314869d08ce)) (q (w 0x17ac00389ce8bd7 0x26f436a86550bda 0x2c3c314869d0d36 0x1ccc24a82fd0652) (w 0x17ac01f89ce8bd7 0x1a6c36a86550bda 0x125431489bd0d3a 0xca43998b0f05fa)))) (q (q (q (w 0x11a403b85488bd7 0x2bec58145ed819e 0x2b4440f89ce8bdf 0x153428b85ed0be3) (w 0x2c04282899b0b2e 0xbf424a8733024a 0x26f60e783b88bdb 0xee257dc65d0d31)) (q (w 0x2c6e17e8b038e66 0x71c1be87e3139d 0xca41b189bd1636 0x17c24dec2fd0e66) (w 0x266c2cb80670a9a 0x49458085050bda 0x2c6458785eb137a 0xca439984950712))) (q (q (w 0x17b610f8ab28bd7 0x266c2f689d31105 0x8cc02183b90e5e 0xd7c143828913ee) (w 0x2ba42a383030c52 0x25f22f6cb01024a 0x1b7c462497d8932 0x11042a2499b8dba)) (q (w 0xfbc21349bd8872 0x13b426e89389567 0x2c3e1858a4a95d3 0x273a553c61d154d) (w 0x119c2a24b19937a 0x151c4be8b18963b 0x205a4becb0105fa 0x7bc10182bf0cb6)))))) (q (q (q (q (q (w 0x1fcc3f3816b13b6 0x17b42a382fd12fa 0x13b4542497d8bd6 0x2a9c52588989603) (w 0x2c044494aa78616 0x220c44a8863154e 0x17ac29485ed12fa 0x25f658584bc8bdb)) (q (w 0x17b401f80671631 0x13d441d45ed8bd6 0x1b6453d4aa789da 0xafc321871694f7) (w 0x2a7425b81ef0d52 0x2a9c580c52902d6 0x7bc54e4b0b8a8e 0x2c2e17e8b0a9633))) (q (q (w 0x1c5c0f78643057d 0x17ac2f68b0a963f 0x225c31185d49617 0xf3438b86430b7e) (w 0x7bc25b84bd0d52 0x2c2c553888313b6 0x17ae29485eb0bda 0x1d5a260c4c10bc9)) (q (w 0xa3c55a45ed8fa2 0x2ad658085468eaf 0x2c2e21c84410a91 0x2c8637983f909a5) (w 0x273a3b7c7db0edd 0x1ab425b4b0b9616 0x133436184d29647 0xbee17d89ce899b)))) (q (q (q (w 0x134e27a837d1041 0x162e1bd85eb0b15 0x18942f5cb0711bd 0x1c743318694964b) (w 0x2ca64718735164f 0x2cae32d82210ba9 0x2cb62a384f11601 0x198c597c6f30bed)) (q (w 0x1c742d3861711b6 0x8cc37d8ad10aa6 0x292c19e88e311c2 0x2ac583839d11be) (w 0x26e417f82ed10d2 0x1fdc4de837b165a 0x237429486df0616 0x1d443ec8764965b))) (q (q (w 0x2cc604b81ad0ecb 0x162c45b8b2d11a5 0x77e11a81de965b 0x2cce27884ed121d) (w 0x17fa55ac58b156a 0x133259ac5a70de6 0x2ad259bc80f0a9a 0x25a55acb2d05fa)) (q (w 0x19d434a47658eca 0x8cc1434b2d8e5e 0x273c312833d00ca 0x18bc21b4b3986be) (w 0x22643d5823d0bc6 0x17543a386170f1a 0x128c1e683cf000a 0x8040f986ad094a))))) (q (q (q (q (w 0x276c55484bd03de 0x1b7c44688870fd2 0x18543218b07112e 0x190c2ea862510c6) (w 0x225c55486a90e2e 0x276c0f7888b160e 0x225444184bd079a 0xdec2948ab51666)) (q (w 0x13c458c47478b16 0x1eac32a82bc8f57 0x2654148870b02ca 0x1fdc469837d1096) (w 0x162c29488d111ae 0xbf458047ab8e8e 0x198c3218698956b 0x126c37d871d0e2e))) (q (q (w 0xdf455a8b0b10c2 0x1ccc1c486df0a52 0x2c043f14ab585fa 0x2ad61be82fd156a) (w 0xa4438581650575 0x15644d34165932a 0x128c4b24b0b8ab6 0x12dc10081f3094a)) (q (w 0x2ad43a34b3b953a 0x19540b24ab58f56 0x239c4ca8801167b 0x242417d84f11212) (w 0x214259fc4f11002 0x2ad42788b3f06fa 0x162e3d587470b16 0x22ec4ca87f31679)))) (q (q (q (w 0x23043f982fb1182 0x1d1c3d5858b1626 0x7a60f486d08b17 0x273c38e849b1515) (w 0xe1c17947ab8e66 0x1bec38b86430f56 0x1fac29483891136 0x1d1c44788830dbe)) (q (w 0x162e1bd858b110a 0x1d1e183849b0d31 0x284a545c65b0ba9 0x26f45808ab585fe) (w 0x162c46e84ed0fee 0x117423386989603 0x2c041c1858a967b 0x235c46881649603))) (q (q (w 0x23444ca86550fee 0x162a0b2cb0111ae 0xbfc3fb88d71422 0x13320b2c1650596) (w 0xe0c0b249958236 0xdf442541658b16 0x2a720b2c1651423 0x13d441c4b0189ea)) (q (w 0xe0c0b24b3f89ba 0x153426541658b16 0x5941c188849683 0x236a0b2c37b0b16) (w 0x16542808481151e 0x238a2c5c54d0b26 0x234c2c58ad10ef6 0x11c032806b0c02)))))))) (q (q (q (q (q (q (q (w 0x2b64119827f0502 0x1fdc46b833d067e 0x286446e830b0dbe 0x9fc1088018951f) (w 0x51416a811501d2 0x63424b806b0156 0x164c2cc88d311b6 0x2a3c26b84f109ba)) (q (w 0x1fdc46b88d102ca 0x164a547ca1911ba 0x38c56f4b438282 0x238c1cd85650156) (w 0x2d0c2a6818d15a2 0x1b7c3fb88d711a2 0x234a56fca1911ba 0x135c2788599092a))) (q (q (w 0x14d456f8a8e9687 0x2c941404b4582ca 0x1b7c19e8ad90466 0x2a3e5a28a8f0616) (w 0x5b45a3c369056d 0x2c9409e82829693 0xc2c46e833d0466 0x2d145478ad90dbe)) (q (w 0x2c942bb8ade964b 0x2d22547c165151e 0x276a56fc07715b2 0x234c30a858b04ce) (w 0x2b442a685930a0a 0xcfc56f877b11c6 0x1fdc46b8165067a 0x2a3c434830b0dbe)))) (q (q (q (w 0x2d0c29a8a1911ba 0x59429a88dd1432 0x2ca430b85ea8b17 0x1bec38b86430dbe) (w 0x1dec2f5c8dd11c6 0x5945258adf11c2 0x21a418587f711ae 0x2b92592c58b151e)) (q (w 0x2b442a685930a02 0x2d0c56f877b11c6 0x1fdc46b8165164a 0x2382572c58b0dbe) (w 0x6f43bd8a4b0bd6 0x1fdc46b8ae50382 0x162c54788690616 0x238430f85f88b17))) (q (q (w 0x1284359859b0bb6 0x235c46888db07f6 0x176e33182330fee 0x1bcc26786cb0bed) (w 0x13342c883fd0d1e 0x235c46885db0a02 0x176e33182330fee 0x17ae28284950b21)) (q (w 0x19b43d187db0f95 0x2cbc46d468f886e 0x237c25085a70c2e 0x18bc3198a2b0d66) (w 0x292c30a88e10d1e 0x17ac46985db10d2 0x1c742a68663058a 0x1dec47186fb15a2))))) (q (q (q (q (w 0xcfc56f823301f6 0x23544678165067a 0xc2c36f87f711ae 0x237429e85310b16) (w 0x164250cc5351432 0x286445b4a2b892e 0x1cd456f877a9433 0x2a3e3fb88d702ca)) (q (w 0x2a142ae84311675 0x19b43e787d10f7a 0x17ac2ed88691496 0x15340bc82c50c5e) (w 0x2b4438e871701f6 0x1fd40b2833d067e 0xc2c36f88d5119e 0x176e47186fb0aee))) (q (q (w 0x13c44698b170bd5 0x59447186fb0bb6 0x2a3c39688b70dbe 0x176e50c88b70b16) (w 0x7040de877b0e69 0x162c3fb88d70bb6 0x4fc067458b916e 0x176e03b849b0b32)) (q (w 0x1f44f88a9506d9 0x6140b68081054e 0xbfc05542a78302 0x1fdc46b88d1054e) (w 0xb2e2c581650596 0x162e38b86a91551 0x1d5e03b87570575 0x1f3e17f82ed0155)))) (q (q (q (w 0x10dc1008665048d 0x1cf43ba87a3000a 0x1eec3dc87d70fb6 0x754298853d0aba) (w 0xa444f2473d858a 0x127c15c836906d6 0xdae38b84b70c86 0x15341b585350e79)) (q (w 0x238c37d871d15a2 0x2d2404080770ef6 0x276c08180ff03de 0x594549833d067e) (w 0x235446788d10fea 0xc2c36f87f711ae 0x21a21b5c82b09ea 0x276c1198267156e))) (q (q (w 0xc2c36f833d025e 0x20ac1b5818f09ea 0xdac15387ce86d7 0x1fdc46b88d102ca) (w 0xdae29a858a854f 0xca41658361054d 0x2802153ca11116e 0x1d5c0b6865d0caa)) (q (w 0xe541cb80ab00ee 0x235c46881651422 0x284a165c2a70fee 0x28443fb88d7037a) (w 0x1942165c2cb054e 0x10dc3d087d90f8e 0xbc0a780f48b17 0x1d5e03b8b4902da)))))) (q (q (q (q (q (w 0xca41ca83970156 0xa9c3fb88d702ca 0x1e861be884b0596 0x237429a8b1f1601) (w 0x2ac4ab86fb017e 0x235c1cc839511c6 0xdf442582a70fee 0x1e840c082cb1056)) (q (w 0xb2e37d87168303 0xaea3d0c6af0b85 0x235c55a47a38cba 0x6060c082a70fee) (w 0x2732153c5ab03d9 0x13b454e40c98192 0x276c46347c78a6a 0x1ccc2ed49cd83de))) (q (q (w 0x2d240f787c7139a 0x5940c089cf00ee 0x27361e985c88bb7 0x1c5a4f2c3d30811) (w 0x14d458349f18a6a 0xcfc0bc8ad09403 0x2a3e11e82769433 0x176e0c083830bb5)) (q (w 0xa043128b071249 0xd7c56c833d0466 0x2a5636f85350616 0x288c30b8a4b1251) (w 0x21cc50089250cb6 0x2806490830b152a 0x1652511c3d30819 0x11f45008a958e66)))) (q (q (q (w 0xe0c4604a0188f2 0x6040b285db1402 0x1d5e3ab89ce8bb7 0x27c2500c6fb13e1) (w 0xca43ab4ab58c86 0x1d5e2ed818102ca 0x1255bc54d15a1 0x1ad42e9473b8e76)) (q (w 0x36426a8adf8d82 0x2494147807d0032 0x190c2df82b9057e 0x12841e689f1123a) (w 0x2aa425e849f0d52 0x11ec476847d0a6a 0x11e454a4ae583de 0x276c572892108fa))) (q (q (w 0x20d427a818102ca 0x176e3ab88c10bb6 0x2b4438e80ff0e79 0x1cf6549833d067e) (w 0x176e2ed83830301 0x2b023abc73313f5 0x2a562ed81810712 0x2172560c6df1625)) (q (w 0x216c59c8535160e 0xc2c1af83b90e66 0x18bc4cb885e95cb 0x175459d86010c2e) (w 0x12f435683cd08ae 0x216c29a89f11552 0x80c42e865b0f56 0x1f8437d89db03de))))) (q (q (q (q (w 0x1eae1be8853109a 0x289e0028a270eb9 0x216a2f6c5ed012d 0x1eac4214b078e66) (w 0xdf4424837d15ca 0x1d5c42d4ae59582 0x13b4278837d10a2 0x2aae1fc8aaa8eaf)) (q (w 0x59454a875715c9 0x6041c185db0302 0x1f8429a873c8eaf 0x1bec1858853109a) (w 0x16fc50a885c8e7b 0xb2c25e8643079a 0x28643d588430e7a 0xc2c1be838910c2))) (q (q (w 0x1cf641089db03de 0x1eae25081070989 0x286637983f90be9 0x176c0c087570e79) (w 0x2b041be884906fa 0x1d5c2ed84d30bb6 0x21520c0c1810706 0x6062ed818106fa)) (q (w 0x61a269c59d0bc5 0x58c521418788fa 0x4ee01f813a8bb7 0x1c231fc2d30c7d) (w 0xf1c1fe4071807e 0x19fe23f867e87fb 0xffa1fdc3c707f5 0x11f42ba43ff878e)))) (q (q (q (w 0x15c623e85708aeb 0xfaa2d9c3cb0b65 0xf141f343eb878a 0x12be1e484ae87cf) (w 0x25322b9c47d0ae5 0x10c131473d95d2 0x976021825c84c7 0x98212fc04304bd)) (q (w 0xb3c4bd42618086 0x48602081208eaf 0x1272091c0410245 0xfc037449d88f2) (w 0x1b601f806c80df 0x60a1f4c3c507d1 0x11fc516418388fa 0x25ee23f8ae0929b))) (q (q (w 0x25d2516c61f15ad 0xe408749758da6 0x44601c8110821f 0xfca245c4710915) (w 0xf41fa43f3807a 0xfde01e83f687eb 0x16202bc03700ad 0xdc02d4059806e)) (q (w 0xf761de83dc80b7 0x15722afc4750abd 0x11d42b0455d88ea 0x19ae23b866a8ac3) (w 0xf7a336c4770cd9 0x11c424443df877a 0x19be23b866e8913 0x129a2d2c3c30b49))))))) (q (q (q (q (q (q (w 0xec12344a78782 0x43601c810c848f 0x922122c03b0489 0x1ac4d442498076) (w 0x27ce31289f29353 0x173a514c6031451 0x18a456a45cf8c36 0x28963798a249487)) (q (w 0x1eaa54ac4f5025d 0xdc4c247ab89be 0x25b6303896c930b 0x5f24e1c9d71385) (w 0x1374542417d814e 0x13ae2758a6693af 0x1552347c4770d1d 0x3452845558dd6))) (q (q (w 0x299e01c8aa294a3 0x122f7caef0bdd 0x1d1400247418e82 0x1d163aa8096800b) (w 0x25a3a8c751012d 0x1e0418a40978eb2 0x10de3d48436862b 0x129a3aac7b5094d)) (q (w 0x1f0c2d244a78f66 0x16963e285a48eb3 0x1d423c0c7d90f6d 0x1f6c3c147518fb2) (w 0x1e463ed87908f07 0x282239dc7db0e75 0x1f6c3ac47a98fb6 0x1e663eb87988eb3)))) (q (q (q (w 0x129a3bac7d70ee9 0x1f5c2d244a78fae 0x1ece3e887c88b4b 0x1e723a0c7d10e81) (w 0x1efc3b5479d8f7e 0x163df80048ed7 0x10da04bc7bf012d 0x1e343a744378f7e)) (q (w 0x1d863c687608e9f 0x1e2a3b6c78d0ed9 0xf2c00c478b8f1a 0xf161e280188797) (w 0x6221dc43b0031 0xeec00c43c98792 0xf1e1e380188777 0x62222c4450031))) (q (q (w 0x23ac00c478d8ff2 0x1ede47680188f6b 0x623dfc8e70031 0x21b400c47c39112) (w 0x1f2648280188f8b 0x623e8c8fd0031 0x240400c47d7909e 0x1f6e47a80188fb3)) (q (w 0x623fcc8a30031 0x22ec00c484f91a2 0x20be417801890db 0x112a00cc8f90031) (w 0x342254015802a 0x5e00b844a801b 0xfca225c7fd0895 0xefc1fa43f3877e))))) (q (q (q (q (w 0xfde1df83f687eb 0xfd21f9c47307e5 0x11cc1fb43f588e6 0x1ede40387b687ef) (w 0xfea1fec47b07f9 0x11ec1ff43fb88f6 0x1d5e021875687ff 0xf1a1ddc7fb0775)) (q (w 0xd43c643c7808a 0x1ed640287b48f1b 0x1efa225c8070895 0x1fac3e147bf9002) (w 0x1f163f387c48f87 0x1f423e4c81f0f91 0x1f8c3eb47d1902e 0x1f6640d87d88faf))) (q (q (w 0x23c23edc80f0fb5 0x1fbc3fc47e39016 0x1ff63fb884e8ff3 0x20ba405c7f310d9) (w 0x204c00c482f8fbe 0x213e37587aa8033 0x258a0bec0a102f9 0x543fe486d8722)) (q (w 0x3446b828f0522 0x8c2444c8d70522 0x195432d8017001a 0x20a118c2bb056e) (w 0x1edc05548a3805a 0x1f8a45dc28d051e 0x55c22248d1802a 0x17e436085fc91cf)))) (q (q (q (w 0x239c193836c8bf3 0xcfa475c70d088a 0x80c42e48ed8616 0xc941b648f19086) (w 0x147438688eb11eb 0x257c2d086b28a3b 0x154c56187430eaa 0x17406748eb8aa2)) (q (w 0xc34187873e80bb 0x19c24c80ce861b 0xc9c1928444861f 0x133c37983fc91f3) (w 0x158c29348fd899a 0xaea480c70d02ae 0x149a482c3690762 0x13dc49049638e1a))) (q (q (w 0x13ec41a4a099212 0x1cb42cc4aa39242 0x1dc15b4ac18936 0x2504308887895ab) (w 0x1bb433d85f495af 0x2b860ff827a8cf7 0x17442e6846307d1 0x11cc3ad83f695cb)) (q (w 0x8d40f882768eb7 0x8e416e827895d3 0xf5425e4b1394ce 0x8e411a8a66963f) (w 0x1340fe8022964b 0x2342011c07307aa 0x543eb4073802e 0x1b2c26548d1802e)))))) (q (q (q (q (q (w 0x5400b87c29653 0x2ce61f784cc965f 0xcd259dc6131445 0x19b25a1c31b042e) (w 0x1ff25a2c0970fa6 0x2d2600b8015001a 0x5c00a800d0ff1 0x2d3625284b69697)) (q (w 0x35a597c00d165d 0x9da5a7c4a501fe 0x13c5334b518092 0x13525a9c12f0252) (w 0x69c0974abb9576 0x155c4d34b55809e 0xf4c5364b578aa2 0x16742f24b598c26))) (q (q (w 0x2d6e374823d0c0e 0x2d763a2879907e9 0x2d5a5afc6e313fd 0x17125b0c4870906) (w 0xb5412f4b6387a6 0x2d9e29b84b696cb 0x544054b6989de 0x2dae4608017001a)) (q (w 0x6760d4819d10b5 0xd2c0c480d90245 0xd2c07d812a8247 0x2db618b82790466) (w 0x1eb25a5c8a91695 0x170a5b7c4890e72 0x17d25b8c59d0c0e 0x4aa5b9c3ef0cc6)))) (q (q (q (w 0x23425bac039006e 0x17fc49448d1801a 0x2d2646b8b4896ef 0x17da039c00d00e5) (w 0x170c139859b0466 0x152e1f0854a96f3 0x2dee251852b096d 0x3d25bec0db01e9)) (q (w 0xe341794b7f8016 0x5c00a87c4871b 0x1cea5c0c873001a 0x1aca5c1c4b907b6) (w 0x1c6a5c2c3c10786 0x6c25c3c47708ea 0x5cc38f47658eca 0x12e422a83de9713))) (q (q (w 0x1e3c39d84a5096e 0x4425c5c7510ea6 0x12842528a27944e 0x128c28884b6971b) (w 0x6540bc8128971f 0xb8c0d283a89723 0x2e563dc855c9727 0x2e5e1e083bd0971)) (q (w 0x1c7c5cccb8f0ab9 0x12dc22a84b89737 0x2e7e22b84bc973b 0x2e8623884750b01) (w 0x2e8e1e483cb0da1 0x2e96228844f0979 0x2e9e01c80370259 0x15fa5d4c5a30bc9))))) (q (q (q (q (w 0x15413b4bab8a56 0x22541158940975b 0x39c077882e975f 0x9cc00e82789763) (w 0x85c52b80169767 0x2ede0d08582976b 0x2ee602781a5025d 0x2eee18b834d0669)) (q (w 0x5ea5dec1f50b85 0x299c3a98557032e 0x2f0636f889c977f 0x28725e1c4950b29) (w 0x66c0974a1d8dba 0x123c2ca4bc5809e 0x2f26170827a978f 0x4a2039c91900e5))) (q (q (w 0x11b207ec4f501fa 0x67c0944bcb8102 0x9ec0ea8278979b 0x124102827a979f) (w 0x2f4e1f985e497a3 0x2f5619e8b25067d 0x2f5e0f8823504e5 0x1cfc3d3c0490f4d)) (q (w 0xe341dc4bd797ae 0x2e744b2438d869a 0x28363798a0c97b3 0x269a5edc4a90da1) (w 0x2f7649188fb102a 0x2f7e5ba8b97134d 0x2f862d386190b99 0x190c38a8a650ba5)))) (q (q (q (w 0x2ef62d08bbc97c7 0x4bc25e804907bd 0x29243f84be594c6 0xf041de84b497cf) (w 0x2fae18e880a97d3 0x2fb623884750af9 0x2fbe3e180e71089 0x2fc6117822b0436)) (q (w 0x625f9c055081d 0x2fd642d80e701de 0x10325fbc4fd1215 0x40c0964bf980aa) (w 0x240c4d34bfb832e 0x199c38e4bfd903a 0x300625184b497ff 0x25c601c77f05cd))) (q (q (w 0x1dfc1738bce980b 0x1dfe3a980970e76 0x301e1ed820514d9 0x3026369822b0669) (w 0x1bd42d782590bed 0x12da606c61d1817 0x4a2607c6a90e26 0x304e5c48c118206)) (q (w 0x269a60ac2fd0301 0x1cfa60bc7e1109a 0x1ed260cc7a50b42 0x1caa60dc0e701de) (w 0x12da60ec6730e0a 0x5c45314c1f8946 0x167c2e04c2194aa 0x3096161868e9847))))))))) (q (q (q (q (q (q (q (q (w 0x309e16282c304e5 0x1f8a614c4a50d65 0x15fa615c0ef01ce 0x25aa616c17102f2) (w 0x169c4ba4c2f8b3e 0x217c07387d89863 0x243c1fc89389867 0x125427f8598986b)) (q (w 0x30de4a28915127e 0x1a4a61cc6630e35 0x107c2c94c3b8826 0x13bc5544c3d8b2a) (w 0x31062508aa8987f 0x2a12621c6330d65 0x137c4df4a8589be 0x214407787be937f))) (q (q (w 0x2124077880a988b 0x217c0778c32988f 0x31262d589749867 0x312e2e086ad0969) (w 0x972626c22b1515 0x19344b54c4f85ae 0x314e17e83b898a3 0x1b8c2618b730e35)) (q (w 0x1b8c2a9871a96e7 0x315e372871e98ab 0x124c57d4c598df6 0xc4c39d4afb85fe) (w 0x4044b44c5b8622 0xc8c1e24c5d820a 0xa540f64c5f8642 0xc5c1a8834a98c3)))) (q (q (q (w 0x30be3238c2e98c7 0x4ba632c6ab0e39 0x12542164c678092 0x5fe0bf812098d3) (w 0xfcc635c7990f49 0x31be10e899098db 0xa5a519c3051465 0x82c1954c7183ce)) (q (w 0x31c61678c7098e7 0x269263ac5a70bf5 0xee24d2c31b069e 0x3e263bc1c30602) (w 0xea2079c0f30012 0xfc42f040f98352 0x31ee01983e898f3 0x31f635886a317a9))) (q (q (w 0x2dc263fc26f025d 0xb3433f4b718406 0x1312166c69d0d26 0x41c2718a930d62) (w 0x320e07d84cc9903 0x130a642c703134d 0x1c046424c878942 0x31ee63d85ca990b)) (q (w 0x2b1e266818d158d 0x62c644c0d90241 0x1c5a0c5c4d10996 0x127c5544c8b8d4e) (w 0x323e11985e6991b 0xa124bfc19f12fd 0x1702648c027005e 0x14443474c939916))))) (q (q (q (q (w 0x17ec11989d2992b 0x113c4d34c978dca 0x326e62d83409933 0x2bce374810715e5) (w 0x327632281f512c9 0x1d4a64fc6b1098d 0x14d42bf4ca198b6 0x1ac41a04ca389de)) (q (w 0x41c27383f1098e 0x99c09544e78dd2 0x8e411a8968994b 0x1d0c3de856092d3) (w 0x2cc0578580994f 0x1bb40c6872a9953 0x1cb43954cab8cea 0x185c5734cad8ad2))) (q (q (w 0x2c546558a2e95cf 0xb423283e8945f 0x8842e782bf195f 0x313c50c4cb18cb6) (w 0x2aa659c5a7149a 0xbe452b4cb58366 0xc0c1ac828094af 0x19c42d68a18996f)) (q (w 0x32d60e18cb49973 0x1cfa618c6171861 0xb042f14cbb83f2 0x45c0a24cbd8586) (w 0xd5c4f34cbf86ae 0x1cdc3c783dc93cf 0x2c5424c89f88e6f 0xc041c54cc18e5e)))) (q (q (q (w 0x30662cf8c189987 0x1e943aa87010d65 0x14bc2a8857e8eab 0x12e435685c08a5f) (w 0x331e5528716998b 0x149a652cca50681 0x482664c4ad01b6 0x1bbc26a84cb0a02)) (q (w 0xf241e387db0ad2 0x332e2258015002e 0xf1c02086ef12cd 0x2712666c4450fb6) (w 0x13524e2c6d30436 0x11f423f86ef15fa 0x1bbc5ed4afd88f6 0xb540f64bdb8e0e))) (q (q (w 0x2c5c2934ccf85a2 0x2a7a668c49f0d52 0xfe42fe4a9f8a6a 0x97a2fec6f30c42) (w 0x2342669c25d0dea 0xf1c2fd485590aa 0x23462d38227042a 0xa1253ec32314f9)) (q (w 0xf1a66ac281018e 0x14fc5424cd78642 0x336e01483ec99b3 0xd2a66ec0270289) (w 0xa2266fc32104b2 0x1ac1444ce180d2 0x11ec66d842299c7 0x236a672c43908f2)))))) (q (q (q (q (q (w 0x11f43954ce789be 0x155c38f4ce988fe 0x33b6372875319d7 0x33be01f8043050d) (w 0x33c61bf80e71095 0x10a2679c2d1052d 0x118c1f64cf587f2 0x33e634b842719ef)) (q (w 0x33ee3e880e710b9 0x271a67ec0ef0ff9 0x118c34e49c78636 0x3406113828899ff) (w 0x340e37086690e39 0x1dd42f481d90489 0x1d1432286650c6a 0x167437086fb134e))) (q (q (w 0xa1c034838a83b3 0x87c144424599de 0x67c29d85828eeb 0x104021834a99df) (w 0x84c11183c89a0b 0xee41c88cb49a0f 0x21740778cfa9a13 0x343637d871a9a17)) (q (w 0x130a687c1890695 0x34462a98b5f0d52 0x344e1e883d712c9 0x1814548c59d1521) (w 0x12ac08e84d49a2b 0xb242d382629a2f 0x324401882890ba2 0x132a68cc00b004e)))) (q (q (q (w 0x1bc1424d1b8d9e 0x1141fd4cd599aa 0x31d630d8c7487f7 0x91268ec6270b95) (w 0x28f2122c2530c42 0x15446364a3d8c4e 0x10642674c6d8aa6 0x330c122441989aa)) (q (w 0x330e1808ce0848b 0x347e12986f518e9 0x348636086b50b99 0x4c2248cf306d9) (w 0xa5a691c157064e 0x34961c2836d03c6 0x24b400b80150f91 0xf5c10585c49a4f))) (q (q (w 0x41c2718bcc87af 0x34a6148836c979b 0x2d8e2ce860516c5 0x3282695c2d10745) (w 0x97a650c04f0092 0x14146344d2d83ce 0x24b40068d269a5f 0xff602283fc9a4f)) (q (w 0x228a1ffc04507fd 0x223c59748a388ca 0x19ee2d6867a965f 0x32e25d8c0eb1761) (w 0x1bdc68b4cb98c3a 0x29f637b8a7c9a2f 0x24020bec09b02f9 0xf43ad49018956))))) (q (q (q (q (w 0x287626e8a1c8eb7 0x31822a5c6590a95 0x169c5404c61864a 0x29d637b8a749503) (w 0x2722656c6ef1959 0x181453b4ce599ca 0x348e3868d2294ef 0x31025a7c313169d)) (q (w 0x18646594d3189de 0x295e32e8a569967 0x2342579c4db15e5 0x28f452848d18c36) (w 0x272e68289ca947b 0x2ff2528c853182d 0xe45c64bfd9256 0x269600989a4971b))) (q (q (w 0x310239bc3bd0e6d 0x3c1c54c1789b2 0x33c61bb8cf09a67 0x912636c47518d9) (w 0x11d45ab424586a6 0x34d6371871a96af 0x3172585c4751615 0x1bac6404c5d8072)) (q (w 0x31f61e08c7c9903 0x25424b4c03b12d1 0x1b8c68849518dd6 0x2d8623a8b609a6f) (w 0x344a668c6a319a1 0xdc6504d13877a 0x2e2e5cb8b8a9943 0x17e2475c47511d5)))) (q (q (q (w 0x17e25cbc47b08fe 0x318269cc043008a 0xf045c64c618b62 0x269600889a4971b) (w 0x31b2658c2f91961 0x2e144754c6d877e 0x2e160a8896291d7 0xa4432a86710c81)) (q (w 0xdb40c68d2a9a77 0x2b863098ae09a57 0xc942d7821115b5 0x34fe50d8a4a9a7b) (w 0x16bc1c7839104b9 0x350637685f90bea 0x350e10081f30e7d 0x4426a2c60718a1))) (q (q (w 0x19f26a3c5ed0ebe 0x14a4165467d8956 0x352e14682b69a93 0x3bc44e81651185) (w 0x59444e4d4d874a 0xa3c461880b01ce 0x19545b5851d1a9f 0xaea6a8c7f308ce)) (q (w 0x5ac1d28d511a9e 0x5926a6cd4d05fa 0x194c2e64d4f874a 0x23d638588f49aa3) (w 0x353e44e8d4f1185 0x353c07787f30a39 0x354e47a8b6a8a3b 0x3556464864d0595))))))) (q (q (q (q (q (q (w 0x187433f4d57938a 0xd6434e869900e2 0xbcc0678d57075e 0xe1c1c289cf119a) (w 0x10fc233845d0712 0x39c405851d1aa6 0x23046a780ef01d6 0x58c0b585290fe6)) (q (w 0x5a66a6888302d2 0xb2c3268be31191 0x355228ec4f5119a 0xe24466851d0da6) (w 0x20a440581eb03c6 0x3bc07580e71186 0x5a46a688830a52 0x35341bd888282d3))) (q (q (w 0xee20b4c169113a 0x19344644a3b9476 0x353e04b87d29a9b 0x354e0d3804f0259) (w 0xafa5f5c31b17d5 0x6cc1794d5580fa 0x6ce3978d091476 0x273a684c37b1139)) (q (w 0x12f26abc7f31182 0xac0424d598a6a 0xf4c2788cc49ab7 0x23d26afc60f1abb) (w 0x34244414d61852a 0x1ccc55b89709ac7 0x19342d588c89acb 0x231c29a89f10a3a)))) (q (q (q (w 0x1c6437d86d91aca 0x14741c488cc8a3b 0xcbc40588c31052 0x3bc07580e70662) (w 0x355c44181691ac6 0x27146a689f08a3b 0x3bc073880b1186 0x1ccc46386fb1a12)) (q (w 0x14740d983b9119a 0xc1c44187f31182 0x19344f841b39aae 0x197432a8b6a8a3b) (w 0x1dc0b6895902a2 0x5a43f988c1139e 0x1a520b4c1b305fa 0x311a0d9c69b08be))) (q (q (w 0x355e0ad8d4d81ce 0x23040b481c3139d 0x127c25b41698fe6 0x1cec3b982489ac7) (w 0x35e08080d68ee7 0x280a6b2c7a10655 0x280e0a8870d11f2 0x4a255fc053157d)) (q (w 0x197c00b4d6798ba 0xaec32e82308cbf 0xb6415a86408463 0x61450983a3199e) (w 0x1dec2d888f50e16 0x20403b8017139e 0x440058a03064a 0xdcc41345b1851e))))) (q (q (q (q (w 0xdcc46e46418352 0x195c32f4d69915e 0x190632083a88caf 0x22ca32fc6fb16bd) (w 0x22c444e8865148e 0x195c15e4d6b86e6 0x7bc2e146578432 0x35b615d82b70c86)) (q (w 0x238255ccab911c5 0x27f26b7c8b306e6 0x27f60088add05ee 0x22da69ec24d1a79) (w 0x11543474d7186e6 0x2b8e571871e9ae7 0x35d635786a10679 0x35de2508107098d))) (q (q (w 0x8c26bcc46702d9 0x34f42d882b7042e 0x2c501828f05f6 0xb0c13a4d7b8022) (w 0x18444994275858a 0x16c41184d7d90ea 0x34f4008800b1406 0x16bc12c81ed042e)) (q (w 0x443e78325051e 0x59446c4d7f872e 0x3240b683731b03 0x280c11887cf0296) (w 0x16c414780110016 0x360e6bd8d3d0652 0x361629a84ed198d 0xcee1a186a50675)))) (q (q (q (w 0x49e19d812704f1 0x5a1a1c2db14e5 0x440058a030caa 0x1a943e782ba8d4b) (w 0x16c400b88f50296 0x440058a03051e 0x23d616482608d4b 0x22da539c2651ad5)) (q (w 0x29cc46f88e1148e 0x16c432b81ef042e 0xb6c0058a03051e 0x197415e4a738022) (w 0xa3c2d88a731ad7 0x16c43d14a738d4a 0x29ce53986a5051e 0x1e8a6c3c7cf0f45))) (q (q (w 0xdcc4324d89851e 0x197415e82171b17 0xa3c3528a7310d2 0x52c6bc4a738b62) (w 0x29cc10889fd057a 0xa3c2d88d890192 0x1e8a108c6a50022 0xa3c2d8821105f6)) (q (w 0x361a108c6a50022 0x16c43528211072e 0x35aa108c011051e 0x19145ab47a3842e) (w 0x14a42a187171ad2 0x9ec0b68c271442 0x7bc0648ad10e3a 0x1b9415e814b05b6)))))) (q (q (q (q (q (w 0x19746c382310df6 0x22c4432889f116a 0x1e8c44e87ed1142 0x16c432b86a5089a) (w 0x440058a03051e 0x360c6bf8d7b1a7a 0xd9419a42318422 0x22c4308886493fb)) (q (w 0x195c11887a314e7 0x2c501828f0b62 0x360c69e86a50022 0xe746c342318422) (w 0xa3c2d886a50462 0xe5405542318022 0x31dc4e745b19a1e 0x1a2c09d8c528d4b))) (q (q (w 0x32dc1ac89bb0c52 0x1e8e29d88548277 0x10e40e681bf1242 0x1e8a4ddc4410886) (w 0x16541b4892102da 0x110c23c847d0872 0x13523d1c5290882 0x1bcc55d4a038d96)) (q (w 0x1a3c1628d749577 0xf4c29e8c230b82 0x1c7456885111232 0x1b7c47486fb0e2e) (w 0x2e5c30e89090c22 0x1bb46744d6b9252 0x35ac49687091af3 0x99412e8b970d16)))) (q (q (q (w 0x230449486430152 0x10e42da8661051e 0x27c448c4d6b8886 0x35ec355833c9af7) (w 0x8cc36f872d1242 0x1bec6bd4d7f972e 0x13c467289089b07 0x20d26c3c91909ae)) (q (w 0x13340e0891d020e 0x11ec23c847d0b22 0x3bc3db4d8981f6 0xcea6c6c16d029e) (w 0x21546c6858d1b12 0x235c1b983791152 0x10e46c189210e66 0x1c5c29484410886))) (q (q (w 0x35ec4904d898df6 0x8cc6c44d8f8e66 0x1a6c6bf892d172e 0x21cc30f847f08f2) (w 0xa3c15482af1ad6 0x110c21c85b50cc2 0x35ae46089290c86 0x196c30b8c71172d)) (q (w 0xd1419a4d7f8886 0x18442e182031152 0x94c2cd86b910e6 0xc7c23d8b970bea) (w 0x24626c4c47f0dea 0x24244928d919aba 0x3624300861d0c86 0xab449286431ad6))))) (q (q (q (q (w 0x10e44948d7f0cc2 0x29dc48c4d6b8886 0x362631489091aff 0x247441a8bb91acd) (w 0x163c27f818f0382 0x8142948921187a 0x2ef438b8d7b0966 0x24646818a290b82)) (q (w 0x10e4315837910aa 0x1104221847908fa 0x16742eb88e908de 0x21cc37d8601124a) (w 0x359e4928d89187b 0x359c6c9c38311ad 0x2d4a6b3c399125a 0x12ce474846f0966))) (q (q (w 0x2d4e18980ff0681 0x26ec41a84b30e6e 0x1c5c22a87a3031e 0x1ba440186fb0cd2) (w 0x17045de8205047a 0x18ac20085e31452 0x1804492859d0bae 0x8f41c4892d0dd2)) (q (w 0x1d043aa44b390e6 0x4a407f8107094e 0x26ec0e388351412 0x1e8c2898855031e) (w 0x1c5c0fc83d106fa 0x28a453b85c107ae 0x2424454830b0d66 0x1bec25986290276)))) (q (q (q (w 0x110c21c8389125a 0x23a4401846f0882 0x1804492859d055e 0x359c46086e90eae) (w 0xab432d868b0bae 0x2ec442a413b8c86 0xcec48e810706f2 0x24b43848ce90dde)) (q (w 0x8f45b888a9187a 0x4ec46b8d8910e6 0x10e43458d671182 0x35ac32184410886) (w 0x4ee32d8925051e 0x109c09f802700d9 0x170448483cd19ca 0x11ec04f847914ee))) (q (q (w 0x21cc30389190b3a 0x2da442a43d1924a 0x7444f88d8d0d52 0x110c21c8921163a) (w 0x190c22080a7013e 0x21520e8c8351232 0x24b46c682cb0a7e 0x744396858d0b12)) (q (w 0x190c22084430872 0xdcc45441d19232 0x109c03581d107af 0x170448483cd19ca) (w 0x11ec23c860314ee 0x235c492859d0c86 0x196c32183d11232 0xaa457782af051e)))))))) (q (q (q (q (q (q (q (w 0xf466c1892083a3 0x129e3978733125a 0xaa409d8aef03a2 0x129a09dcd6b0c86) (w 0x71c2ca41d18c86 0xdfc29482a990aa 0x11e423e84390e2e 0x12ce37d84410886)) (q (w 0xe2449683d187a2 0x74632181d10a27 0x7442c6c37711ad 0x2e5a09dc13b111e) (w 0x1c641d141d18c3e 0x1e8e3788ce88eab 0x26ee3128225196d 0x2302504c377111d))) (q (q (w 0x2642577c92904a6 0x2c7611286d306b2 0x10e4330837b1152 0x235a5b8c88f0886) (w 0x2dc64398b711412 0x235c1c189d31181 0xdb2674c23306e6 0x26446b3c6b702c2)) (q (w 0x31ba6b5c31906b2 0x1c241d18d83869e 0x2a4053836d0d6e 0x365e0b08d958632) (w 0x36526b5c21d1ad6 0x24012815913c2 0x27c15b8d6b13a2 0xbe410e8441014e)))) (q (q (q (w 0x1b7c57740098d16 0x2bbe4398ce90db6 0x4ec57780091151 0x24a2004c87316e2) (w 0x18a4484861f1afe 0xbe423f84790d36 0x249443986430012 0x364a004cb710cb6)) (q (w 0x3ac4e84aef86e6 0xd3c13f802700de 0x27c57788a9043a 0x11e423f869b0c52) (w 0xe644964aef85f2 0xf5c46b4ce98df6 0x7bc1408353069e 0x190c577868b1452))) (q (q (w 0x24a432d892505f2 0x69c533435383a2 0x2a8c41a812b025e 0x90c399835f1242) (w 0xdcc0fc89d311ae 0x230436d88e908de 0x1704010813b06a6 0x24a430186430b3a)) (q (w 0xa0432d892503a2 0x243458283008e 0x21cc0f78b7105f2 0x22a465b8d9686a7) (w 0xa0c01289d106a6 0xadc004809f0d16 0x21cc5b882f903de 0x362434d40258276))))) (q (q (q (q (w 0x11e423f8a29004a 0x74449482f90c86 0x2dc4004865b124a 0x39c3db400990e6) (w 0x223c6c783d0804b 0xe2449641d18df6 0x223c2c681d106a7 0x19820e8c6430cb6)) (q (w 0x20d21e8c4430872 0x33e4484805501d6 0x11c0f782b700fa 0x11e423f827904e6) (w 0x16365cb823308f6 0x4bc67285051069 0x1a3c61183d31212 0x9bc48c8d870a7a))) (q (q (w 0x2494308864311d2 0x3092137c00903a2 0x170c2e4859f08aa 0x1c7c38e851104de) (w 0x1cd42c682df074e 0x1c6409d88e90d1a 0x110c21c837910aa 0x1b6438b83731152)) (q (w 0x1bec492861111ae 0x110400481d107a2 0xea2137c9290c86 0x35ec4908595031e) (w 0x11fc137869b05b6 0x1c5c294847908fa 0x9be32186fb11ae 0x20d40958bb918b9)))) (q (q (q (w 0x109c282891d008e 0x29dc4848ce509fe 0x35ec49089191b0e 0x340c2e08205079a) (w 0x2ef4137859d1452 0x11ec23784790df6 0x2494308864311d2 0x9be00481d111ae)) (q (w 0x1cb41b6815f0b29 0x14a4490870910aa 0x10e438b8d7b06f2 0x1104221847908fa) (w 0x33a44bc88c087a3 0xc6436d83d10d56 0x235c51482031152 0x16bc1cc825c87a3))) (q (q (w 0xf444948ac9172e 0x11ec054826f125a 0x2494132813b0c86 0x1982054c00903a2) (w 0x10e423f869b05fa 0x2a4253844308f2 0x2482054c64303a2 0x10e44f8853f0552)) (q (w 0x1104221847908fa 0x1bec38b89190a52 0xd4c05486430d16 0x9be14c866083a3) (w 0x2bf436383490bfd 0x24a4460891d0f46 0x1b6c36f86dd125a 0x11ec23f86d70db2)))))) (q (q (q (q (q (w 0x18746c889088553 0x30f449643538c02 0x190c1a9892907a2 0x2a434582650276) (w 0x240e888d7124a 0xddc28988d68013 0x1a2c004865b111e 0x1352004c6430152)) (q (w 0x8a43db40a9991a 0x197c496413b842e 0x8cc07d8aba83a3 0x292c19e833f1252) (w 0xd4e23d847d08fe 0x290448480551069 0x7ec49288a90c46 0x9cc13c81ef03fe))) (q (q (w 0xbf444782db0c02 0x129e075885487a3 0x22a41bf8513906a 0x24241bd8ae100aa) (w 0x24a430b861d124a 0xbf444783d1047a 0x1104221843905b6 0x1edc114888e8b1b)) (q (w 0x16bc628899101ca 0x1bcc2ff859b0d72 0x11fc1ad865f123a 0x1434265468d88f6) (w 0x24623d1c47b08fa 0x1e8c4bcc91d182e 0x11ec23f85ff0d96 0x1bcc4bc47a38aee)))) (q (q (q (w 0xe24496868d0f46 0x2a84454468d924a 0x185c30e89250d1a 0x1804119823d1252) (w 0x1a3646b8d931182 0x223c42a81bf0301 0x235c1c481d08f47 0xdf41bd87a283a3)) (q (w 0x110422184391232 0x13523d1c8d7100e 0x11ec23e86b50d76 0x223c0f182ba92f3) (w 0xbc1bf80830f6e 0x3ac072899110aa 0x27c221843912f2 0xcea4bcc35b0882))) (q (q (w 0x22a44bc89d181f6 0x240e8891d0f46 0x235c6c988c10b1a 0x7f45aa8c0483a3) (w 0x1636401846f1766 0x249402a86231211 0x299c0f881f50efe 0x1804474880308de)) (q (w 0x16345aa80ff0206 0x1dfe3268a288b1b 0x11bc650858d04ed 0x11be081860111d2) (w 0x9e430e80551211 0x11bc33482c31252 0xcec48e871d06a6 0x74441a85771546))))) (q (q (q (q (w 0x1b7c1c4892d0df6 0x180446b8d931182 0x74441a833b020e 0x7466c988c10d1a) (w 0x185c494823d07a1 0x12cc49643539182 0x7fc52389291af2 0x23041a989250c9a)) (q (w 0xbf444782db0e66 0x8cc11e8b7686a7 0x1afc363847b08fe 0x1a64460835307a2) (w 0x364c0e889210e66 0x235c004847908fe 0xd4e29a8a6a83a3 0xf4610f802b057d))) (q (q (w 0x2462237c21f1aa9 0x1a64399892106a6 0x18a418189251212 0x235c0e888730c4a) (w 0x746004847908fe 0x144a259c23d0675 0x110c21c80f906f2 0x22ea289c2db0882)) (q (w 0xafc15c807d01ce 0x163640380a7013e 0x163410b82290049 0xddc1bc888f10aa) (w 0x144c22084430872 0x24b2012c1d10012 0xaa636c82a90e5a 0x85c19a8d670579)))) (q (q (q (w 0x39c07788bb0f6e 0x2440380a7013e 0xaf403e87b68a27 0x16361a2836903da) (w 0x1a440b581670b29 0x3bc45d82b9057a 0x2154289832f01ce 0xc5c1bb8379111e)) (q (w 0x110c23c847d0872 0x201c22080a7013e 0x9449081d10012 0xd9417c82b8804b) (w 0x29c04f85131176 0xc6c10b8009100e 0x3ac07380ef0f6e 0x960e88025074a))) (q (q (w 0x2152346cb290bfd 0x10e40e88379004a 0xddc44784430882 0x960e883d703a2) (w 0x129a0e8c8bb06d9 0x1104221843906f2 0xdcc45482fd11ae 0x11fc34b82fd11ae)) (q (w 0xf5e012800908f2 0xdec454837f094d 0x223c22084430872 0x313449243d787ae) (w 0xfc420683cd07a6 0x9e41198b971252 0xf12253c0550c2a 0x313462483e501ce))))))) (q (q (q (q (q (q (w 0x200c3a083148d23 0x99c514431591d2 0x34c5a6812b0e2a 0x109a18ac237062a) (w 0xc5413c804712ee 0x182c5e8859d0d66 0x2e5a18ac47b08f2 0x249418a8929068a)) (q (w 0x128425389090d22 0x24b437d82db100e 0xaa417c88730e5a 0x110421c837910aa) (w 0x235c1b988a90886 0x742154c3370e66 0x1b2c364858d01de 0x201c053809f09aa))) (q (q (w 0x345c09d86f70632 0x24741a3847d08f6 0xc6428986970552 0xde442a83731152) (w 0x24349873311ae 0x1104221847f08f2 0x144c1b289190872 0xde445488550632)) (q (w 0x1104221843906e6 0x1ccc46b83d7106a 0x9434b82f90d26 0x29e004847908fe) (w 0x2724211802900d9 0x29c26b84fd1212 0x1a5c23d809f05f2 0x2423c847f004a)))) (q (q (q (w 0x235c50483d7106a 0x2401286930e66 0x3632014c47f08f2 0x193449289c51ab6) (w 0x215448c89bd13e2 0xdec45486fb06fe 0xedc1da872f125a 0x10e44478a0911ae)) (q (w 0x2484220809f0886 0xbf407c88d6813f 0x27c490883505b6 0x9434986970052) (w 0xf5c23f84790012 0x960f3825c8013 0xcd2014cd430f49 0x80c6b2409f8282))) (q (q (w 0x4ee1f884c2814f 0x832037c06f04fd 0x602002c0050ee2 0x7c4c241d185ea) (w 0x83618f834a83cf 0x11442c042a981f6 0x9ac09643158afe 0xede062806c868f)) (q (w 0xf5e2a084a91709 0x10e62d6870b1a75 0x3352220c5210da1 0x186c2d388d1147a) (w 0xdf41b9884a8887 0x11e61b98a0488a3 0x11ee040802f056d 0xe8a23ec37b1135))))) (q (q (q (q (w 0xf8c67a447f851a 0x244ab43e380c6 0x2ae00480aa894f 0x273a289c00910d9) (w 0x2450945218012 0x16b600489ee8b1b 0xbca348c0091319 0x244e542f38012)) (q (w 0x1dc600487ce8e83 0x27e22f8c0090be1 0x243bd47a38012 0x1ede0048af88ef7) (w 0xe2a064c0090191 0x2400b438b8012 0xbee00482fa802f 0x52175c00905d5))) (q (q (w 0x2400640158012 0xe36004838c801b 0x28ca3e7c0091769 0x2465a48038012) (w 0x20d60048ac6900f 0x34ca436c009145d 0x2466048738012 0x22a60048cca911f)) (q (w 0x28ea32bc0090cad 0x2417748c18012 0x916004824485df 0x8c2108c0090421) (w 0x242d842318012 0x2600486a48b63 0x1a9611085a712e5 0x14462c185110ac1)))) (q (q (q (w 0x97246bc6750bed 0x11426848e983c2 0x1b6455e49098082 0x247600b87be9233) (w 0x32b2490c37311b1 0x12642f749258cea 0x18746a04929860e 0x1b42496c3f90cea)) (q (w 0x343ec49578b56 0x15f24b9c015002e 0x184448849798912 0x5c00c49858c2a) (w 0x1f6a4c6c015001a 0x26f60068015002e 0x335a4e4c4ff0b2d 0xe0c48c49cb8646))) (q (q (w 0x5a4424491994f6 0x27be1b988da939f 0x27e636c83991579 0x27e64fc86df1ae1) (w 0x2462502c4f517ed 0x1ff248cc9f90712 0xbc13f49f981c6 0x282602f8cdd0192)) (q (w 0x284e1ab82531921 0x27b2517c0670155 0x33434a49ed8496 0x200c4aa40cd8d26) (w 0x22a600688a892ab 0x3400a80170fa1 0x28ee00a882e9467 0x15be383856f0e55)))))) (q (q (q (q (q (w 0x28f60e481b70155 0x284c63a89cb0695 0xfa2509c35704a6 0x3a43fe4a478016) (w 0x15042a189bc9547 0x1c1438380169577 0x3400b8a3a958f 0x2b8601885d09477)) (q (w 0x2bbe49b86e3125d 0x2be607180e90fc5 0x15fa57ec3730ff1 0xddc4404b298332) (w 0x2dde1188b7186e6 0x2bf45cbc6f519bd 0x46c0a080e301d2 0x80c5ac4bb58a0e))) (q (q (w 0x2fde2b984d497a3 0x211a602c1f50e7d 0x2ed4611c45106f2 0x2e7438087a4976b) (w 0x30f62508b5f16f6 0x1c0c1fa844f18d5 0x34dc2de857d0e02 0x203262ec55316be)) (q (w 0x31ae01c803d15d6 0x31d61df8d3711e5 0x2d72646c0070fb5 0x154c6434b5d88e6) (w 0x32b63808b5e9923 0x15fc18a852b0f51 0xfd43cc8c3c996b 0x22d445688ab1922)))) (q (q (q (w 0x140c1b988a1114e 0x175c26b8bb50802 0x30f61b988ae976b 0x9241fb879d0eed) (w 0x1e765da8c3c8493 0x10241e78bff1585 0x1bec38f85510af6 0x1db43cc85ed07ee)) (q (w 0x175c0d687670ed2 0x233c3fa88d5097e 0x2b423b3c4d70c2a 0x238c28387670aae) (w 0x9e23b3c8dd11a6 0x14c55f8bcf0492 0x18543b3808b016a 0xcdc28388d3097e))) (q (q (w 0x92646e84d70bae 0x40698b0907bd 0x1d840868b9d1382 0x5c43cb879f0f22) (w 0x12846488a1d07ea 0x100428188db0aa6 0x175c19b81250492 0x646e88e309ae)) (q (w 0x15442418bff0b15 0x14d44f8871f0b06 0x423c82990df6 0x233c46a8bd102b6) (w 0x135c46e88d311c6 0x160c3178b60821b 0x14d44f88ad10e3a 0x56c000810d0df6))))) (q (q (q (q (w 0x227c47188cf0fea 0x135c46e886911a6 0x32b465a410d8f3a 0x154c64883f50f2e) (w 0x434200850311b6 0x233c46a85d70002 0x238c434889f09ae 0x23640ad879d11ba)) (q (w 0x1e7444f84510f3a 0x43607487f88003 0x3414687813912a9 0x94c37a831f041a) (w 0x1312000c00106ae 0x1bd45af86a90552 0x4e646d855304a6 0x2124c6fb0e39))) (q (q (w 0x310449b42a981d6 0x11141e48bf68ecf 0x1e4607280ed078e 0x1e423cec3791085) (w 0xde442d4791872e 0x2c261bc88608f3f 0x3b45dac3790fad 0xd445fbcb9701ca)) (q (w 0x2872154c2a90002 0xde442b88590aa6 0xaa609b82a8995b 0x32d607280ed0ff9) (w 0x341408d8b970f21 0x1e461a886f5062e 0x43c8865f11b5 0x615488dd11c6)))) (q (q (q (w 0x5a154c3711089 0xfc517479180f2 0x16041718b6e945f 0x3212660c3a9062a) (w 0x332e0cc81ab173a 0x330416f83f10d1d 0x332c23983a9062a 0x1a7c38087030cd2)) (q (w 0xefc250855316be 0xf4264431588e6 0xfc442844c98072 0x14dc4eb4ccb90be) (w 0x23cc2a984c299ab 0x2a266bc3bf0782 0x22ac1fe8ad10a9a 0x135c37b811b0a06))) (w 0x153 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,628943363688174656190011351158),(2,1338767792904755849467804898082820),(4,9445602261633785372806),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(17,3136275280045185146885),(18,819750801170038951),(20,17614096554156082120614530692296097798),(43,9740061028098951421956),(44,9740205143287027277828),(45,9740205152083120300036),(46,62870636635070970534658181),(54,756688309946753156),(55,4056937535863762914958918949142660),(56,900812294652502148),(57,128657491853396),(75,14942214005766452543494),(79,9002988488607149621401),(83,486445941139087401),(84,38219706694069855648944324133289467956),(85,95668115996806),(97,9445777926758532939921),(100,11879587974),(102,1153052362330144913),(107,3210102791484442091539),(121,12080873624),(124,53330676416537),(126,382823562593116179),(134,6641557535997004234804),(135,10256777031044749778962),(136,10256777044239291965458),(144,819742003801809042),(145,74356833941526190629372056),(147,31434100668023791245598745),(156,314456467778512647889927874333080394858560),(157,35667112131297494145056841),(178,121501739647029),(180,106115087179830),(190,137450900168863),(191,819743653069250706),(192,53199119357142800555049013),(193,1004400035360940166),(195,139653010940059),(197,74356907868128918665347224),(206,1008892082800304153),(209,3579091737048842248221),(217,1153052362061488304),(232,477897147441575265350059556917),(236,95042092008905096180214940642416841966230317176061958),(239,29620711947609596695445539),(243,193140409339130255956431208457),(244,75566940623001156505100451),(262,1107986675685179542),(264,126455448363165),(280,11611168925),(290,8523301091694068703366),(291,10847144907794660253730),(292,8523792494),(302,819750800968704162),(303,1035923583082487970),(304,1035927981531660455),(305,1035927981531652258),(311,1067481769849749549),(314,4095645584566042001416),(339,8449410519962276364451),(340,774704902177202220),(357,8523710556),(358,77380624464303882124443856),(370,193133457167108237248782532614),(373,869292046472691846),(375,869292046204256390),(377,106114751643782),(381,106114751766662),(390,14647012061241271173124),(391,7416383839136856023180),(394,21103583761461682803913212651920236550),(413,3691298838),(417,797228950245154852),(419,26598175997110092726214678),(425,55531847458889),(437,59380138180693),(453,106115154182278),(454,9445602261084834889862),(475,756693258285949060),(477,89070240825411),(482,887298196832829572),(483,109412279795844),(484,950348591616016516),(485,1022406185653944452),(488,1062946280693899397),(491,1013431976647647389),(494,11953868503918762827780),(495,11953940561512800755716),(497,574474001664461018863875989637),(499,125358017413317),(500,112163609419908),(501,125357748953220),(502,125358017388676),(505,179226167279687),(506,179227241021511),(507,179227241136199),(509,14362935495),(510,15436677319),(511,15436792007),(524,74357535088955371766227094),(525,74357129229057803381031049),(539,14942340130748496445506),(540,15772475565),(541,923326993851793540),(544,74357940935343790536409266),(545,40878710350326970631920519491712385170),(546,986377388634980484),(547,1058434982672908420),(549,128657491853447),(552,12886179893),(567,8707655931444424056965),(572,12886310965),(573,7563957798874498965637),(574,139649520484405),(575,9371810780640076718238),(580,1513254010118275088),(581,1513262256791060496),(590,1008921229187940496),(595,1013405584475791494),(599,119861130453138),(601,56628540153878),(608,292185285143130409415026720791),(612,531476438982516743),(614,999917878962077846),(617,4353927054535982620710),(627,3800421132487614578713),(629,3579051196402905620505),(648,7099155351487940967603626408411166),(649,77077581325616839629414534),(654,549494686386659373),(656,12953190534),(663,4685909893919765954589),(675,15034196124),(677,1099004218328064201),(682,436897548205482015),(686,12913153249393756520478),(687,12913288357932669026334),(688,12913288357382577635358),(695,9445881518900173824215),(696,1008928926708973726),(697,1144037465621479582),(698,1144037465621446814),(709,269902968788186869195566759980),(710,12282101894),(722,14647192232167689969698),(726,9224173766109469737094),(728,74355727132375418844348550),(729,1053968771944571042),(734,50583374045252),(743,8707903660212067082409),(746,1062977070777794724),(749,14832353435),(757,8302034753246343725209),(758,14794640053176776130566),(759,633895425966095133300089233584),(760,1144020417888829534),(764,1071984270166769830),(766,8781690628810659405990),(799,131403183644834),(800,810731502320492592),(811,8449590665596907053196),(815,8523620439),(821,1648386740300103782),(822,1648378493627318318),(823,1648386740300103726),(829,1148547113166889158),(830,9076798002144061104275),(831,1144045712696983726),(838,609138438938069845619039060134),(839,33551602663466231138893870),(840,1013405584475758726),(847,8523726942),(850,9003056070092773499049),(912,4706014259377751952948559950749830),(913,3837319124235667931153),(923,207996898847158477818741964804),(924,14352044320389790793794),(925,14499438098204019703812),(926,15034138713),(927,14647012050793696116740),(928,74355727132375418508853392),(929,14794766178158820032578),(930,14610172612439680614406),(931,9445804952208077758609),(932,15089787958356128956422),(935,3350793),(936,14351918195407746891782),(937,14462598659850004201478),(938,864791195691499647),(939,126456052408487),(940,14499618279578013556770),(941,3763523139640452431888),(944,3350807),(946,1947304459941199242945950717706246),(947,1143983581094936663),(949,3318049),(950,3350817),(951,3219749),(952,97318390186118),(953,2068969203979851894350259825983492),(954,70124486732196270763475077),(957,17113940102),(959,56631627194404),(960,3187039),(961,3219773),(965,3350845),(966,89070240825351),(968,8634058100835571867789),(969,3252549),(972,3252551),(973,3285319),(974,92369446248488),(975,123155772080193),(976,486445941139071012),(977,140200685731974),(978,14610298737421724516418),(979,3837138964855463813125),(980,14499618272979467206722),(981,4353854987594887520281),(985,3285357),(986,89070240825423),(987,140200014643334),(991,900808995714924616),(993,774708206148550700),(994,756693807639068712),(995,53332018634788),(996,1144003375592931454),(999,584378428746742609997659922589),(1000,1026909785281298532),(1003,729668911339962396),(1004,1035916984536039526),(1005,963859390498111574),(1009,89070240825428),(1020,810737003167514676),(1022,864780198695960640),(1025,97318121750662),(1027,869290396399935622),(1029,819744202422255670),(1047,729666712316706840),(1050,76775866352538295910056086),(1063,423386199433338905),(1066,1053962173263609884),(1078,633902378359527612239668691078),(1081,106115154206864),(1092,8043699256026075586624),(1095,9408879919619665952902),(1105,108312365498509),(1108,631420150498008126055739801686),(1117,52292351196454935610835076),(1120,9445881489759491326086),(1128,74357461333478982599090322),(1131,9408947490659057287334),(1139,986377389238960260),(1140,819750800968704165),(1141,11602029752402043787644045980056605914803732529156),(1142,64874877460502),(1144,8412471988114417819676),(1146,1035927981732987047),(1148,120408536825988),(1150,67103352950441143751065734),(1152,1013430877136019603),(1154,9482689409513252151436),(1156,1108004270019068039),(1164,974901),(1166,70730204146716229030150216),(1168,12885590069),(1170,1148555359436939479),(1172,633895425966095133299619405969),(1174,9408879927316784357544),(1190,1076457628526428294),(1191,117661166739545),(1192,423386749323370518),(1193,495453140528062505),(1194,69822255308815611099938950),(1195,75566940623002805772632227),(1196,1062946280693784716),(1197,584378126958095135251296002188),(1198,1126020315312636061),(1199,15089733908562725355524),(1200,9445804950009054306449),(1201,999920078253867162),(1202,2150158270771006118228631549427716),(1203,9076798003793328914582),(1204,1582191373794258791636246970105860),(1205,3984965149814423920681),(1206,486445391383207977),(1207,75566940623001157109170323),(1208,9445746397716004733073),(1209,1053968771273293926),(1210,1044961022799421613),(1211,108307801612370),(1212,831925026319303464896424378384),(1213,1144045712361414830),(1214,71335183677927803335671893),(1215,436900846807261209),(1216,8707655931444088512657),(1217,4058752127205888016406),(1218,125357748199465),(1219,5839167517),(1220,900819441544658972),(1221,126457260343401),(1222,1053965472738410592),(1223,109963242963009),(1224,134152768102564),(1225,125906430894249),(1226,8191327264457341984921),(1227,35667370430758769427669033),(1228,9224371956933029675167),(1229,14362787959),(1230,1004372544080232558),(1231,4685909894469522219040),(1232,9076870067985375895718),(1233,463901001410486308),(1234,74356833937021490886369432),(1235,2150158270771006118235229424582662),(1236,8449514108801221181593),(1237,833265447134036008),(1238,53332018757661),(1239,95668115996756),(1240,56631627382820),(1241,8560302678878136615048),(1242,833258850064269364),(1243,8412530542063915925548),(1244,97318120980524),(1245,1031430429688012966),(1246,1053962173935091798),(1247,47834460618777),(1248,5839167556),(1249,70126110225834137407783044),(1250,125906430894243),(1251,1098979476296245411),(1252,77379554490086765215948960),(1253,109413689352324),(1254,3984965149813551734820),(1255,106115086336028),(1256,10133889062),(1257,64874877460518),(1258,3691421734),(1259,6174728277),(1260,574469467638996418572978274436),(1261,3691421732),(1262,70124486700666123354374188),(1263,9076626847213192241302),(1264,8560158544446727987336),(1265,8523368657784919367830),(1266,31435797948646749693878342),(1267,70126220757662197494259848),(1268,8560118012050081652872),(1269,9003074085041173471428),(1270,70126146975197199200444552),(1271,117660629778485),(1272,67077457846357),(1273,1031425481348817032),(1274,1062946280693858467),(1275,8560118009301034098824),(1276,7084279393766033358912),(1277,9445746396615218036889),(1278,604172774326037168581799870616),(1279,572024230804987991),(1280,69826236915797),(1281,9076820523440733208726),(1282,13422501913),(1283,123156845822017),(1284,534845713794733730273137049733),(1285,9003074085041038721187),(1286,8523395679382683590806),(1287,8560118009301436801160),(1288,105563585773621),(1289,609136625549371930727639359638),(1290,1062975419295539364),(1291,9076798002144061079635),(1292,8781695141208057897161),(1293,8523595827),(1294,51682885672982),(1295,499958389490360388),(1296,4362215433),(1297,31435797948646749224091656),(1298,70126220906306276448059542),(1299,1744450650320982405170890815881220),(1300,59380540940324),(1301,68010268698602296885641361),(1302,134705677983913),(1303,905319193217540233),(1304,1099007517265797316),(1305,1053967671761666148),(1306,9003074084491282948259),(1307,1153049061915754607),(1308,1108014716520554694),(1309,1053962173263577112),(1310,869290396399902854),(1311,1098984424098529433),(1312,1031430429687971993),(1313,905324691513983121),(1314,3800358072196287201288),(1315,112163609419939),(1316,64874877435911),(1317,56628540227625),(1318,1040457422434017446),(1319,74356870835014338048475289),(1320,386269332112014665571836854288),(1321,73753035317191153861034117),(1322,40134926082070),(1323,923333042709495965),(1324,6161744002556537618502),(1325,73753182900152593737392292),(1326,11073396786),(1327,9076793500193768792262),(1328,396356902134743065),(1329,382846103252631577),(1330,108308070072405),(1331,1582191373794443236556237485244420),(1332,454914145805574217),(1333,454916894853079113),(1334,3837377679278167588900),(1335,454916894383218717),(1336,436895897461399574),(1337,1026919682362122292),(1338,7969961829224420925593),(1339,486445391383535689),(1340,414379550068875332),(1341,17047142519),(1342,968375087236694163),(1343,9076870068535266394183),(1344,1099008066954502308),(1345,1031430429688086697),(1346,50583374045209),(1347,4353927054535982620742),(1348,436889298781052953),(1349,1044961020786090148),(1350,3579082729849251667993),(1351,3837386668332527419400),(1352,35667149065325185036001318),(1353,47832447205401),(1354,46731391868936),(1355,752158315597078536),(1356,35667149065323534627446819),(1357,9076766473646993752159),(1358,414379549934395428),(1359,73752924623181820881207381),(1360,55529028624425),(1361,7084279393766033473600),(1362,67626139844693),(1363,123155503587413),(1364,53332220223570),(1365,574474001664461016664517189785),(1366,135802035544228),(1367,454911946580967497),(1368,55531176370249),(1369,8560226109437798056007),(1370,130300315967573),(1371,14966317174),(1372,139650863104126),(1373,8634089657922625970262),(1374,139650862661685),(1375,31435650374687562276347921),(1376,9408852908468805566609),(1377,15053020595190753755202),(1378,139650862661661),(1379,140204578537635),(1380,1148545463832297670),(1381,396347005456244744),(1382,70125113957525223174881433),(1383,396364599655604232),(1384,8523792478),(1385,9076870067985174831270),(1386,6494033130150792765585),(1387,1026943871617933408),(1388,11073413173),(1389,8338730057169286496419),(1390,792728653515743372),(1391,1112518865702125732),(1392,9003056068993060470917),(1393,609131789255712062669834862615),(1394,73753035317191153793925252),(1395,140203236565190),(1396,3837170490052855488520),(1397,4353827965997123420182),(1398,553993337607725124),(1399,139652338999380),(1400,62870636635070971071570060),(1401,3800421139085892444185),(1402,131400163344502),(1403,65289927187904618030112904),(1404,89070979194964),(1405,1153052360249286801),(1406,810737003167514689),(1407,8560284664479895593158),(1408,414377898519330841),(1409,1013416031379914912),(1410,1044961020786016365),(1411,1157531217576067100),(1412,139648446742593),(1413,2576128491667288936085706539925510),(1414,9445602257235738886297),(1415,56628540252201),(1416,121510666272797),(1417,1159744929389318345341210996211433194479747076),(1418,9445881510651823202480),(1419,122604070322294),(1420,743144521957285941),(1421,1013416031379890336),(1422,125907034874025),(1423,414379549934559237),(1424,8523395679932774949014),(1425,54432000311381),(1426,1582191373794258791633498526580740),(1427,77379960363470937186582646),(1428,3579091739248066830367),(1429,1044961020786090153),(1430,9408902454662783312048),(1431,1053962173263740972),(1432,1582186419313723367543556622385158),(1433,123158724812885),(1434,8781690636508180562086),(1435,7969885235041178214486),(1436,999917878961684551),(1437,30528623955072464741277704),(1438,1153052361323290800),(1439,117657945448533),(1440,9076770979996205891679),(1441,1098979476296278179),(1442,274854729019061305799199555590),(1443,792728653180133516),(1444,1053962173263904832),(1445,1053962173263806516),(1446,50583441154067),(1447,382836206641291283),(1448,3837107435809445978117),(1449,531454995149824019),(1450,436897545118228497),(1451,2576128492272046993798200480104454),(1452,3726638666390681493540),(1453,463926291654434857),(1454,30830265051100522454581254),(1455,69827176439895),(1456,2576128492272047016320048250077190),(1457,463926292661215268),(1458,126455112851618),(1459,436897548071485469),(1460,436895898602283033),(1461,1053962173263822902),(1462,40877493286893997108255926470918217736),(1463,262470492148165809933201719312),(1464,12081004609),(1465,40878466961410817424006821977403351122),(1466,5905784839),(1467,98966986530881),(1468,40878588658345829868817308748528033828),(1469,53332421574741),(1470,98966449619076),(1471,98966986490002),(1472,1053962173263708200),(1473,7971237064722546470772627455754246),(1474,999920078253867165),(1475,69827176611919),(1476,572024230804463647),(1477,136127570000526976178834296865758493327364),(1478,25692736069540179337207812),(1479,52232909946965),(1480,427890347474149401),(1481,35736879570961),(1482,14462679751585358856222),(1483,1040432681274597526),(1484,105784551419032553904578590),(1485,7099157834924654497212896121626654),(1486,48384216547405),(1487,490942942824538189),(1488,53332220174368),(1489,619044377583409274917980520580),(1490,48384216539213),(1491,48380659310599),(1492,4353900032386247475235),(1493,3579091738698311180320),(1494,3837251552646923583513),(1495,8264956587270854148140),(1496,99516675235864),(1497,468400752277372933),(1498,729668911339962433),(1499,3579082729849251667985),(1500,396352504088174609),(1501,1098984424232886436),(1502,486445941138989091),(1503,35808206343969747867618013822442468038230304407556),(1504,100067638698036),(1505,9445746397716005068960),(1506,396339309143334929),(1507,9445746397716005101728),(1508,3837125451857222836232),(1509,71334740861516989100040349),(1510,436896996301971481),(1511,468400752277348360),(1512,3726638666390681591849),(1513,807172572763133262769930436646),(1514,2393517471826331020040672383205380),(1515,65965048824849939653355528919397318662),(1516,144294679174493008525923804766253923483652),(1517,9408938480160462266546),(1518,564532698138107373520033136656),(1519,17614096578917603432241712414689796112),(1520,9003074084491283210404),(1521,73752924623181821686513749),(1522,6571748327399539154355085660913689),(1523,100063477383175),(1524,50583441154115),(1525,819754649997312054),(1526,53332488683599),(1527,6678496062888065990684),(1528,1031423831543480348),(1529,31435318297265438485454873),(1530,1008905833205727260),(1531,571983915489871528227857678401),(1532,31435318265738591692202009),(1533,3579064697305511960584),(1534,628911625031406149845175746576),(1535,572024230805069871),(1536,414381199403425860),(1537,14905257468874591666192),(1538,982954919004692093313122091012),(1539,3837377679278167367685),(1540,1031425481885761709),(1541,1071984270166646947),(1542,1071983718397567139),(1543,8255111253),(1544,396347005926105113),(1545,38387896309791599660097561),(1546,58337054090504974547550261),(1547,6510272597),(1548,2048768509300306193827614299308036),(1549,99516675235919),(1550,1153061708850094302),(1551,50583642505301),(1552,382846103252623385),(1553,105565197140033),(1554,33551602663466231138893873),(1555,499956736397221924),(1556,4501537032622934736915),(1557,99516675235924),(1558,436899747295649815),(1559,481942341511651369),(1560,127008962420909),(1561,1035927430969999388),(1562,8523404677778193956936),(1563,633902075020948267349203140680),(1564,1076430138118160478),(1565,77380034168492421826535621),(1566,123157382692929),(1567,53332018872345),(1568,53332220239957),(1569,4501537039771236974642),(1570,7379512870086615040028),(1571,6715430083433071034396),(1572,1044961019779457187),(1573,32644834507276465109377092),(1574,1044961020786155693),(1575,1076460377775333538),(1576,468429893160771625),(1577,1153027619828375712),(1578,572024230268117079),(1579,69827176415287),(1580,8523595831),(1581,14499438109751106387972),(1582,21103563479053288114964906377971564610),(1583,887309743919513732),(1584,129203757678755),(1585,9076622342513851834518),(1586,69826908110899),(1587,396339309344661509),(1588,8560302678878136598664),(1589,963835197349601287),(1590,38387305919409498479984711),(1591,1098979476296278185),(1592,128654404575399),(1593,55528894382085),(1594,963840145755930691),(1595,9445602261633785372817),(1596,35667370430758769427931209),(1597,604186074354943536046485864613),(1598,25088088696799575236804612),(1599,3246847655897093898265),(1600,436900846740365337),(1601,999917878962077719),(1602,2576170576490284032236265043787782),(1603,4353854988144777797702),(1604,100066162573463),(1605,7248568412),(1606,963859390498136150),(1607,6161744005855139651654),(1608,38387748641263419956830278),(1609,486445941139406916),(1610,274854729019137892834475524142),(1611,609136625549358428172275081269),(1612,17614096561584326929975633642000613382),(1613,973056536625205464232729034756),(1614,148379895306585960579731324446134734209028),(1615,4353827965996116631574),(1616,1582191373794627758048966672064521),(1617,436900846605959193),(1618,292180447668748317349927657494),(1619,2555846082063747991168796903096350),(1620,436900846807162889),(1621,1153061709118496927),(1622,7895909094915056345110),(1623,13423386765),(1624,1040457421427155113),(1625,69823915659915026832359586),(1626,864790645130338368),(1627,8560158544446459527332),(1628,129208120172745),(1629,982954919004746136508650536964),(1630,4353900032388126613551),(1631,65288746528717261757423752),(1632,144295842370696159163004228405001034473504),(1633,70125113998062017867710609),(1634,3984965149813753159748),(1635,59379802636373),(1636,1126021967399051411),(1637,8486403079599613861916),(1638,77077212341178725563400278),(1639,1017911384065999011),(1640,9224362949179656364115),(1641,1112484776747786402),(1642,53332153114653),(1643,7895778485578060464195),(1644,47834460299289),(1645,125358017388681),(1648,70125113957525223174865041),(1649,70125113957525223174865049),(1651,7896071203610115440665),(1653,572024230804987935),(1654,7951019038277249810684646955024390),(1655,436897547735506969),(1656,105565264175149),(1657,128654404575394),(1659,130307430326404),(1661,8412530538213410635804),(1662,7084364964908001017920),(1663,9445777915215808602288),(1664,70126146975193350909526149),(1665,69827176489007),(1666,1107986675685277831),(1667,7785341243557791547526),(1668,100067638165549),(1669,1026920231715242012),(1670,69826908110942),(1671,9076626847213796245663),(1672,4686004472810476068934),(1673,2150185509078721673959301611405318),(1674,4353895527688249614374),(1675,999917328065290387),(1676,604184865318240770800217260165),(1677,9076798002144061472947),(1678,73753182891143743537709225),(1679,1040457421293019305),(1680,1112518865903722660),(1681,14698250387),(1682,75566497671433415650746522),(1683,1144042962843959422),(1684,1126029111405682842),(1685,76776013921974089604808858),(1686,1035923583283822759),(1687,8560302670631463493768),(1688,53332153114649),(1690,572024230268092503),(1691,572010484896292934),(1692,130857454854279),(1694,127005204226211),(1695,572013783833567273),(1696,77077802695573816066187432),(1697,119988322805682997972582406),(1698,463926293533401129),(1699,1744480360882367976155257424183302),(1700,14832099436),(1701,792729753295814796),(1702,6715430083433809231900),(1703,13540261456164526620678),(1704,9003069581441411858596),(1705,3579064689608527888401),(1707,819754648856666166),(1708,53332220223556),(1710,486445941139349577),(1711,59380406591561),(1712,15771918490),(1713,116004651466837),(1714,486445941139087396),(1716,123158188687456),(1718,53199119402182096639008866),(1719,126456723570790),(1721,274854729019128883985483579438),(1722,6644228134),(1723,35666558697448435058401305),(1726,125355600715860),(1728,121508920295477),(1729,1098978926540464297),(1730,7248552021),(1733,98967321321512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480901,get4 s2480901 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480901 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a44568c171155 0x30f40008373116a 0x153468b8aa28153 0x1bec28183fd0e3e) (w 0x236a551c84b0422 0x11e455189ff93fe 0x238c46e837d0df6 0x2a600080a9113e)) (q (w 0xafa551cb650419 0x30f632d8b658ee2 0x1aec26a818706d9 0x97c0f083350d6e) (w 0x318c1fe82d51a5a 0xd4418b811b0a06 0x3376075885884bf 0x412f8cdf86f2))) (q (q (w 0xde442c4ce58152 0x33d637b8cde99d3 0x339632f80a919ca 0x2a400086f704bd) (w 0x33e6075885684bf 0x3ac42d4d2d86f2 0x2a469dc3791a67 0x97c4ff40a999ca)) (q (w 0x2a605488dd0df6 0x97c4ffcc41127d 0x24dc054894509ae 0xe5c2b940a98152) (w 0x92c1e4844509aa 0xc7c37b8d050696 0x135212fc0e301d2 0x339624f86a9162e)))) (q (q (q (w 0x34145d180e91845 0x345c36786bb0d92 0x277c568854d09aa 0xff428386f70236) (w 0x355605483570002 0x211a6adc0e915f9 0x35ae1bc8d6786e6 0x2b426b8c3731159)) (q (w 0x140c6b88d798aa6 0x24844554d559aaa 0x27e607489f89243 0x1c7a5b3cb671095) (w 0x2d9a6bdc4c30d52 0x345c24f83c901d2 0x277c46c83fd09aa 0x236c37b811b0a06))) (q (q (w 0x1fdc568854d0aa6 0xd5c00084d71aaa 0x3b41e44d558152 0x2b442a684d51a2e) (w 0x140c4ef8d0507fa 0x2a41ab80010dee 0x154c66f4d7f862e 0x35546bf8d8795a2)) (q (w 0x84c11187da9aff 0x84c11187e29b13 0x35fe09b8d7e9b1b 0x212c29b8ce5096d) (w 0x140c46c83fd01d6 0x363e00084d70dee 0x236425080eb16cd 0x135c6c788db16cf))))) (q (q (q (q (w 0x1ff26aacd7f1aaa 0x35526bfc2130446 0x38c00c4d55826e 0x35546b44d8f81d2) (w 0x364e07680189b23 0x1bdc4ef8d9581ca 0x626cbc50706ae 0xa126ccc2130446)) (q (w 0x366400c824b0c52 0x365c03580e501da 0x36446aa80a906ae 0x97c4304137826e) (w 0x46c1ab88b506e2 0x355607687c884bf 0x21840d1854d1a2e 0x24dc1fe825f01d6))) (q (q (w 0x1bdc08d850313be 0x27fc4a2835709ae 0x251426b80010152 0x4dc49b813711c6) (w 0x22d40758b088003 0x1b3c4e58a748153 0x97e2a88baa826f 0x1a5c4e5c4810b05)) (q (w 0x2eae2a58b4893ff 0x38c3fc821116e1 0x35ac1a885d701d2 0x11e26b5c35106e6) (w 0x3a407187fd0422 0x227c5088d918bae 0x22b26b5c3511ad6 0x34b44554d97982e)))) (q (q (q (w 0x17943568aa89a5b 0x366e3ce84ed0c16 0x366c6cec37910ad 0x2ac5178145037a) (w 0xff41198255072e 0x34141068aa307de 0x175c37b811b106a 0x361c6cb4d9b863e)) (q (w 0x46cd83731a5a 0x16746a24d2d9ad6 0x14dc59185e49a8b 0x6f442588d909da) (w 0xe5c0558a2f028a 0x834551823304aa 0x21a430587f70bae 0xfbc1fe811b0dee))) (q (q (w 0x437b811b106a 0x9566968d6b0bae 0x23646c88cd51095 0x13845b34aa3913e) (w 0x95446d8aa31647 0x84444a42559a5a 0xdc442d836f1b1e 0x34ec4574aa38bae)) (q (w 0x95446e8aa316cf 0xdcc5bb87f884ab 0xde46b380e901c6 0x20d45cb83c69547) (w 0x217a5bbc6f50236 0x3ec5fb4d2d86f2 0x3b46968b77195a 0x2a8c1a880e501d6)))))) (q (q (q (q (q (w 0x12ba5bbc2550002 0x3a41e444af8a4a 0x236c08d84cf0956 0x11e42a685530462) (w 0x437d871f08a2 0x95447086f50fee 0xf1a292cb77113e 0x32b60728bf781da)) (q (w 0x1bd408d8835172e 0x35e446d4d6b86a2 0x23842928d6b1b0f 0x95612a800116ee) (w 0x95446e8d3b1ad2 0x149608d883484ab 0x68a41ac4990855 0x10c10644d989b2))) (q (q (w 0x3a41e34b778082 0xd5c08d852513be 0x51406587409a77 0xf944ec8c5f0226) (w 0x189c4f6842b0852 0x3442065c06b06ae 0x332c6bd4c5f87e2 0x34460718d3a9997)) (q (w 0x29f44ef8a09078d 0x1bd41ab811b0a4a 0x23444f34d3b84a6 0x234612986f50c36) (w 0x154c26286a916bd 0x35ee1f88d7a93cf 0x2dc410880e31ab5 0xc8c57e4c239846)))) (q (q (q (w 0xd5c5cb834b1412 0x279a191c2530dea 0x1cf46b8832301f6 0x308c37a8b771a76) (w 0xc8e12a83570002 0x46c386f71a21 0xc8c44f8a1104aa 0x317c48843239ad2)) (q (w 0x36324f3c94f1276 0x8cc13f81ef16c6 0x318c1198a909413 0x34544018a089423) (w 0xd5c0728a11022e 0x214426c890a9413 0x337c2a980eb1412 0x2826312860113ce))) (q (q (w 0x284649a8ab11225 0x18945048947127a 0x45c3a08cbe9413 0x45e1ab8803060a) (w 0x36243ec8c5f0f7d 0x45c14489f70446 0xd5c07283171412 0x1b4c19a4305929e)) (q (w 0x282618b8357044a 0x14945bb83050645 0x412a835707fa 0x3ec4ef8d92860b) (w 0x24e439e83f115d6 0xc144a18931121e 0xd5c19180e50a4a 0xc161fe800104aa))))) (q (q (q (q (w 0x89431280ed15c9 0x13640758cca9523 0x136662f85531216 0x28444a34afd929e) (w 0x1b0467a8a9115fa 0x2142508c6f70d6a 0xcd257ec0eb0346 0xc1435a8a111b32)) (q (w 0xd5c19180e5062e 0x277c5fb430584aa 0x28461ab811b0a4a 0x45c4e182230511) (w 0x32c18b83570c52 0x2ddc50883ff0197 0x9541ab832301ca 0xf1208bc3050002))) (q (q (w 0x26a44f683e50086 0x39421489c306ae 0xffc076862913db 0xc8c18281170dee) (w 0x216208bc00104aa 0x2552182c0eb14de 0x1bd41298b771a1e 0xc5c12a8357022e)) (q (w 0x4cc4ef41178646 0x4ce02f83570fb6 0x2bf24aac9e7128d 0x279e2a9894f1af6) (w 0x279c3ec824b0b61 0x242a4f3c31706ae 0x253c4f389351af6 0x17c01f81330aa6)))) (q (q (q (w 0x288a099c06b00ca 0x250439e860307e2 0x250c498890f1272 0xc8c50481330e7b) (w 0x1ac1fe8525008e 0x3940008255022e 0x1ac54841338646 0x24324f3c6b50d82)) (q (w 0x1f62182c92f060a 0x253c18284d9138e 0x279c39e835712aa 0x1ad4035805f008e) (w 0xc8c09980e50dee 0x16c2099c255022e 0x19409986f504a6 0x9541ab8117007e))) (q (q (w 0x234a08bc323062e 0x236c2a98d7b0196 0x13b43fb8a1107fe 0x45c47088dd11b2) (w 0x412a832301ca 0x1bdc59188da8197 0x45c46e83230196 0x236c37b85248197)) (q (w 0x1ac46983fd18be 0x95400088e10196 0x45c46e88d909da 0x32c6b581388197) (w 0xc8c00088d909da 0x45c46e825506ae 0x238c0548abd0003 0xddc44140018002))))))) (q (q (q (q (q (q (w 0x17b41718bb28197 0x1d743af8c5b022f 0x19a41df8557021e 0xc4c50d803908ee) (w 0x12cc4a98d750bca 0x1f12099c23d1496 0x4ca09cc22f0436 0x95645e886f1316)) (q (w 0x21dc182c60b0265 0x49412a8503118a 0x292c18a88c284ab 0x154c2648d371436) (w 0xc8e1bb8892862b 0x132644b83d31115 0x171226cc3771121 0x11dc5a2452587b6))) (q (q (w 0x286c34f870117ce 0x316c19e473d98ae 0x1e5c29987a8929f 0xfd4380870318ba) (w 0x31d46488b5f08e6 0x8cc2fc4533897e 0x8e433649558cc6 0x286c34f8701067a)) (q (w 0x1cea4f3c55316be 0x43c3ae875f022e 0xc4418981790cd2 0x292c69f84b312a6) (w 0x35d42604117847a 0x8f43058d3f0966 0x17d40f08c4e8983 0x11642e449538bf6)))) (q (q (q (w 0x288e1b9889c9423 0x35ba548c22d07d1 0x141c25f81250266 0x288e4c580011446) (w 0x14ca12ac2551279 0xc5449a4afd862a 0x1004281825515fa 0x95626b80011446)) (q (w 0x2a042268a9113d5 0x18bc458858b0c2e 0x1c7453586430aa2 0x1bec29a89f115a2) (w 0x229c5b888a50532 0xc5612a83731142 0xf3c30b8a7f0811 0x198c317858b0906))) (q (q (w 0x27c4568871d0aa2 0x2dc445282990df6 0xdcc2da88a1114e 0x1bcc18a86b90daa) (w 0xc5626b82550a0e 0x248418a8615131d 0x175c2998d70862b 0x14ce28184d70802)) (q (w 0x330411c81ab0e79 0x1c0438189d30aaa 0x245c497855318ae 0x14cc46188ab11de) (w 0x175c18a84010a06 0x95626b800104aa 0x160c1f78abf1661 0x18bc3318b61166a))))) (q (q (q (q (w 0x27c4568871d185a 0x2f4446f86fb0a6a 0x56c28388d30c2a 0x23643fa88cf11aa) (w 0x8cc58788e111da 0xc5626b89d30472 0xfd43cc87cd13cd 0x100428188db1922)) (q (w 0x227c46c8b0f062a 0x40928255116e 0x9ca12ac0eb09ae 0x3ac44e4315846e) (w 0x8c44fc450786e6 0x3ac44f453388f2 0x219239ec5330aab 0x954434837301d6))) (q (q (w 0xdcc07588ae84ab 0xcea12ac25511ba 0x27a490c0390076 0x217204fc3190456) (w 0x29ac696898f9862 0x140c42886150266 0x35e41bb8ce9108a 0x212442388570a6a)) (q (w 0x42288379024a 0x4ce12a879d04aa 0x236a04fc6d3013d 0x29bc469850313ae) (w 0x221444f809f11be 0x236429b837f06fa 0x27e12a81331096 0x27c46e82550f3d)))) (q (q (q (w 0x4ce3628d1a813f 0x95600085071091 0x1c742a686630d19 0xcfc11986ab1436) (w 0x43a346c6f30676 0xb8c1d446ab8eba 0x8bc3ec46c5831e 0x3ec346479d8436)) (q (w 0x1f0a346c3f91642 0x81429249d386ee 0x270c01984288a4b 0x288e1f785e493cf) (w 0x2a8a53fc0fb099a 0x29ac4c74a9181d6 0x211442f868d10a2 0xddc67483050a9a))) (q (q (w 0x359c29a865f15a2 0x954548884310ae 0x9561bc809f024a 0xb92182c21713e9) (w 0x319419e498f8172 0x2a4616082c313eb 0x95439ec73d1095 0x2bf611e84d29547)) (q (w 0x64c25a82391931 0x1c04381833d0342 0x286c2bf857d0d52 0x29fa0c9c5370e3e) (w 0x8f430584b31aea 0x1b4c1158a9e8343 0x237a53fc4ed0b4e 0x227c4428a7f14d6)))))) (q (q (q (q (q (w 0x1a34469837d06fe 0x154c46d81a111c2 0x233c46a81930a9a 0x427688b70fea) (w 0x320a0c9c8d90a6e 0x182c2f3898307de 0x64c55141a1847a 0x27e04f825510d2)) (q (w 0xc9c0a78d290029 0x956193896e8327 0x5624c1c2170fad 0x12940874159830a) (w 0xf942ea4a7f8942 0x1f5424287489547 0xdb2242c66d0d1e 0x2b8c476415982b2))) (q (q (w 0x182c26081168fab 0x2b8e1e689c0822f 0x2374591c37316cd 0x352a04fc09f166b) (w 0x11d434f4b4585d2 0xb142f64b6388ee 0x1aa453f871d0ebe 0xcd25b3cb63096e)) (q (w 0x32d25e8c35d044a 0x2e42c14bf7938e 0x263a611c1ab0752 0x263e1d485830586) (w 0xcfa594c5571651 0x308c594833d16ce 0x2a1e3018a8696cf 0x43262ec3771089)))) (q (q (q (w 0x317e42380e30462 0x1f410f89b9057d 0x190c11880e30ffa 0x212c4f8847906f6) (w 0x237a2aac5550df6 0x26d45fb86d314de 0x221263ac37d113e 0x1ac314837f13d2)) (q (w 0x26d444f8c7511a6 0xde442449b586fa 0x31d645b85078a0e 0x2aa429a86b116cd) (w 0x13b463a81251242 0x26d42aa884a96cf 0x604f800116ce 0x215c1b980eb1155))) (q (q (w 0x446c809f86f2 0x15561ae8bf68003 0x25a2000c0011669 0x3946aa405380a6) (w 0x2cd61ae89c7136b 0x2a25b3c0eb10c1 0x600088e3157a 0x2a627d8aa7106d)) (q (w 0x1c7a508c4551421 0x31d63818bf78aa2 0x26024c7c98f0e39 0x1ec2641c58d05fe) (w 0x101c244805b0e9e 0x160c09780b3174a 0x1a5a02dc4ef097a 0x1ec44bc474f8cc6))))) (q (q (q (q (w 0x23723d8c74916ae 0x2d3401449798f8e 0x2d02014c4ef16f6 0x188c686850d07fa) (w 0x175456f862f0c2e 0x16fc22b88df0b16 0x12f446d849f079a 0x190c6988b7b187e)) (q (w 0x1bec46788d513e2 0x2364277853506f6 0x25e40f788dd1056 0x25e6000837311b2) (w 0x16a169c2d30cfd 0x2e9a5a0c12f003e 0x188c34b4ba589de 0xef42e388fa9923))) (q (q (w 0x18241fb45c78786 0x2f52205c40b0822 0x3bc3e24c9998b6 0x210c431823101ce) (w 0x39c07783ba997f 0x2ca44c74cc1909a 0x2ca61188bb0931f 0x20841bb8ccb904a)) (q (w 0x272c34c4cdf86f2 0x332e66588209397 0x1c5a674c64b0e2d 0x185413d4cf58c8a) (w 0x11d44c74d0d80aa 0x2cc097498f8e3e 0x12ac08e84ce9a1f 0x344632d869c823b)))) (q (q (q (w 0x25d407780e70795 0xa344bd4d1b8462 0x196c4ba86970572 0x8c467d497b8456) (w 0x2fba67dc85d112e 0x32fc0178c6f138e 0x2fbe1bb8379066a 0x337a696c0391a8d)) (q (w 0x34c61d287190002 0x220c42482311a99 0x34ee65f834f1a6f 0x18bc16f845316ad) (w 0x3e46118be90b06 0x13bc38f82cb0e3a 0x2e9429a86fb0352 0x3e61bb898f0352))) (q (q (w 0x34c40d484ef174a 0x3e24c7c5350df6 0x209c3f681a909de 0x437d8535131e) (w 0x3e638c83a512f2 0xcea277c23117e9 0x86c5054347868e 0x1e7c1bc84ee931f)) (q (w 0x1c6407c8979115e 0xddc07c8895074a 0x13be0d2875281f3 0x218c11482170f89) (w 0x84c11187c28f3f 0x31a2111c79f043a 0x4e23cfc0270062 0x136c09d4139844a)))))))) (q (q (q (q (q (q (q (w 0x3ac42e413b8942 0x318c1f78a5889b7 0x25e637b811b132a 0x156c325872303b1) (w 0xf4c53b83f10ab2 0x76642e884d10b2 0xffc4d9c6291365 0x3b407283c89417)) (q (w 0x46c53a8b7713be 0x32b252cc5010dee 0x1bdc08d8a5913be 0x318e075885e94b3) (w 0x432045c08b035d 0x123c1f4410d81c6 0x1a463488144835f 0x2aa125c24b0501))) (q (q (w 0x31a6314880319c2 0x200c634824f0501 0x844619424f8c52 0x64c38580148423) (w 0x32b62a085430327 0x5b2670c05504f1 0xf0c2e04d31894e 0xde462f4d3f877a)) (q (w 0x217c108889898bf 0x31240738c8c8423 0x323642c88931a36 0x34d268dc2c50d1d) (w 0x34d648d847708ea 0x247600a800d1239 0x2d2a277c19509dd 0x1a4a6a3cb850102)))) (q (q (q (w 0x15045c24d4b8c86 0x1fe447c896e9a9b 0x211247cc70d0fde 0x39419a80ed1306) (w 0xde41bb8cdf01d6 0x1bdc527496f862e 0x293e29e8ce89307 0x30942cf8c7f0b85)) (q (w 0x31fe52787170a62 0x2f7a665cccb104d 0xcfa674cb91171e 0x47c0554d5598b6) (w 0x1ab425d4d5b8082 0x2fae18b8bea8977 0x15ba012c2cf0049 0x1b4c4c742cf8dde))) (q (q (w 0x2a62bb80a88adf 0x43208ec6f70239 0x2464476410d81d6 0x1d1e399874691db) (w 0x3452352c6170d49 0xf45ae498f8dce 0x2f463698bd096bb 0x230209dc6e70275)) (q (w 0x18841f148c18e5e 0x2aae2818aaa87c7 0x3462303c60715f9 0x34142d84afd844e) (w 0x284e30d8a128b63 0x296260cc3c31831 0x1a8c6724a5986a2 0x130637184c099cb))))) (q (q (q (q (w 0x2a7a242c4770909 0x1b9434646e389da 0x1f5648c87d48d1b 0x30223d8cbed0f61) (w 0x18845554a9f8632 0x181e37486069557 0x284a2d8c31f0b61 0x183c4e64a138dea)) (q (w 0x27b603589ec9a0b 0xcfa0d0c6e90341 0x5d60bb81751436 0x2b9268aca2f0849) (w 0x5c5d14ae195c2 0x3842574d19801a 0x12be27f83fc81c3 0x31963728c651525))) (q (q (w 0x17020f3c1a503cd 0xddc6654d678c96 0xec2f24ccb86f2 0x14044bc403d807a) (w 0x2134585885892f3 0x293c01e897901d6 0x136c2a686d90b3a 0x1c7c0558665015a)) (q (w 0x2ddc1ca83970e3a 0x1b6407c896f0d6a 0x1b4c4b749799a06 0x182c1bc89791617) (w 0x1ac50549798df6 0x1a42505c877121a 0x21bc1ca8397145e 0x46c37b8a5916ee)))) (q (q (q (w 0x135c26e84f11416 0x18a43cf89ec8d23 0x3ac42149ed8a0a 0x21640ec813a9417) (w 0x27b44c4860901d6 0x282c52c83ff18d6 0x175c3488d03170e 0xde458586d901f2)) (q (w 0x76666589790df6 0x1a4630486031221 0x1f624bcc5ab0fad 0x85c56d498981ca) (w 0x21143eb85af04b2 0xc5c07580e501da 0x337c1bc837718c6 0x14e026805293db))) (q (q (w 0x354252cc0330789 0x8c46154adb8b52 0x31944aa833a9617 0x19745e54955820e) (w 0x327c5494b77891e 0x323664688ac9797 0x2e125e5c1071795 0x1eb42454c9f956e)) (q (w 0x41416f82e30ea2 0x34c2082c12d0752 0x192456142e38102 0x19642ea47ad8c9e) (w 0x354631e836c99bf 0x280e2a680fb1405 0x32026b4c3970ee1 0x16fc6134c818aa6)))))) (q (q (q (q (q (w 0x35c62ef833a9ad7 0x267a54cc3f31531 0x90453344e389c6 0x267e19e833f0486) (w 0x7661a881d913d9 0x1c7a4f6ccf9106d 0x2e565c387a9172a 0x27a267ccc5f16e1)) (q (w 0xca40ec4d7b80d6 0x407c883683b3 0x361e36c8719074a 0x36260078007105d) (w 0x762665c3731995 0x332c67c8ccb066e 0x18a434d41d986e6 0x2e54048868e9b1b))) (q (q (w 0x45c1df8b5a9b23 0x22c1d441178db2 0x1d0c612868f0ed2 0x22e5b185590ab6) (w 0x36423b4c5311801 0x300636c871d0116 0x30045f487151a7d 0x13c41e98a1f0ed2)) (q (w 0x1bec38e8a4f15a2 0x3ac4524c018db2 0x18b45974c2590a2 0x224c2a085430116) (w 0x22640e0868d0bd6 0x14142a68577108a 0x17ac36287529b23 0x1494359852918b6)))) (q (q (q (w 0x19142cf86670e2e 0x293c250855b0116 0x2b442a686fb0e3a 0x45c1b98c01184a) (w 0x1b643088b631242 0x2aec2f5408b8aee 0x22c42c81c10872 0x364462f82110d1a)) (q (w 0x1c74568854d149e 0x300461285050df6 0x248408b837706e6 0x15dc36c861116c6) (w 0x1c542de88f28117 0xef447f8d3f0d1a 0x300461285050116 0x15dc1b98ad10a9a))) (q (q (w 0x18445b18921022e 0x361c1bc85070db2 0x1c5425e408b9996 0x13c41e98a77022f) (w 0x16f665f88648a0f 0xa0c1ae82f91101 0x26c411981ef050a 0x34bc1f783cd0bca)) (q (w 0x1414314806b1366 0x167428385bd184a 0xa1636c837306ee 0xd7407589e91089) (w 0x16f467c806b0c52 0xa146008507984a 0xa161b983770aee 0xdcc142860f0a0d))))) (q (q (q (q (w 0x332c6c3837906ee 0x22b2045c1d90116 0x2e120ecc8b307f2 0x3ac45842859a56) (w 0x20f41bc885d06e6 0x18a434b408b8116 0x35ea2dec4950a0f 0x20da2f5c35d0c52)) (q (w 0x337a045c08b013e 0x1d3c38d409f87c2 0x1b1663d85cc8d1b 0xbe415f8caf1515) (w 0x2dc4312865b0442 0x2f44505474f9b16 0xf5420649b38632 0x2f3c3b785df041e))) (q (q (w 0x13bc38e8d0d04f2 0x1545318d03074e 0x306c3df820f8df6 0x16d411880e701de) (w 0x30c4108860b0652 0x1b6427a8b750532 0x214c10788508edf 0x182c19485b50ede)) (q (w 0x2dd414c8c310422 0x35a2107c6d909ea 0x270464684ff1212 0x2a2c2e683cd0d96) (w 0x1254311897b1a42 0x8ac54f8365041e 0xe9409282990cb6 0xca436c80f90e32)))) (q (q (q (w 0x331a107c2650da6 0x16ac4d38be30a7a 0x2e3c3e18d030cca 0x3bc1088bb91722) (w 0x21143698a8101ce 0x1c7444688870fd2 0x1bec36c84f50e3e 0x164a3b7cbf1041e)) (q (w 0x86c2538ae50d16 0xa5c285800b0022 0xdb416886cb0952 0x14a40a8870d170a) (w 0x19643298717165e 0x1c7c3b7854d0c86 0x1b4c36c80f9024a 0x83c37d88450632))) (q (q (w 0xf344e088928d17 0x86c5c285d10952 0x1c7c14b854d0b56 0x544386836d05a2) (w 0x194c38b8b2f0a52 0x188c3b786430cb2 0x1b6442286fb0d16 0xddc10783190da6)) (q (w 0x127c5c2420f86f2 0xf3459785290972 0x2f8c2e886590e2e 0x3bc3e185ab0ade) (w 0x315c56d854d01ce 0xd3c69b8625044a 0xddc37d8863108a 0x1a2e18c86d317de))))))) (q (q (q (q (q (q (w 0x25ec1e88495035d 0x32fc31282f91516 0xddc345865b0456 0xde436c80f90e32) (w 0x34c20d7c4f5041e 0x3242107c2b105da 0xe9c097468b892a 0x1a2c45280551a1a)) (q (w 0x32b4107871d0cc6 0x7bc11687f9029e 0x13d437d865b01f2 0x211c11887ef0db2) (w 0x1dbe0d78b7106e6 0x1c342568c830509 0x64c193814f195a 0x2a2c1f283e10ff2))) (q (q (w 0x8c43f7865b0c46 0x177c2fc88b2850b 0x1a5c16d82790466 0x12041f7871d0cc6) (w 0x2a2c1e68411081a 0x15430a865b0db2 0x14f45428b98911b 0x2e442f68ce90f7a)) (q (w 0x2e1c07c85771772 0x242636c84f50df6 0x340c568871d0cca 0x223430b88b312f7) (w 0x1fb43b78285114a 0xe9437d8373108e 0x2dc427a80f90e32 0x211a3b7c6d9035e)))) (q (q (q (w 0x362c1108373050a 0x2dc41bc876f0e9e 0x3e438c83a5035e 0x4142ae41af8db2) (w 0x1ee42458089034a 0x1c7450f87a90f5e 0x1b6437d8b8715a2 0xf4c02a87690822)) (q (w 0x22843f680f90aee 0x22c4527826514e6 0x13d437d81af06e6 0x1bec4bd41058db2) (w 0x3746a342858db2 0x1e7a245ccad02da 0x1fe403e816d0b12 0x1dc4253814b0916))) (q (q (w 0x10e434b869305da 0x125411887ef0c3a 0x122c14288b28917 0x2b442a687ed01f2) (w 0x1b6437d871d0cc6 0x1f41688d308917 0x1b3c36188f906da 0x1c345c285898d96)) (q (w 0x1c5c5a5852902a2 0x122c32186550cba 0x1b6407c8ad10a9a 0x229411887ef0df6) (w 0x1b541b98847020a 0x1c72082cb71035e 0x141c1f5448b8db2 0x2e140c98b77091e))))) (q (q (q (q (w 0x8c417c87f901ba 0x11bc3fc8cad156e 0xbe436c848b0cc6 0x1622237c2310df6) (w 0x1c340a882310fde 0x2d2c2948c9f0917 0x190c32a865d0e2e 0x1b6442386fb08de)) (q (w 0x362c1b98b710daa 0x4140d786d901f2 0x8a45b2410586f2 0x1712237c00700fa) (w 0x287c60c87a5180a 0x108403845078ed2 0x126c06786970b22 0x57c0b082bb1176))) (q (q (w 0x2b442a682650ee2 0x1b6437d871d0cc6 0x1c60a5846f029e 0x34e45bb861d07d5) (w 0x10e403884218896 0x52c0a7846f0fb2 0x198c11880f902a2 0x1c636c86fb0e3a)) (q (w 0x6d445d87710575 0x1efa237c16d038a 0x7bc2fa8b590c3a 0xf1c1b682b90d7e) (w 0x97455685fe8b13 0xa34155858d06ca 0x1dc11883cb078e 0xcd41cb83648557)))) (q (q (q (w 0x162435b82b10ee2 0xf2c23782ab06da 0x3bc13282310632 0x1f443ec84390842) (w 0xaae07380ef0462 0x8441e380430bfd 0x1b2c36184ad0792 0x1c407782ab170a)) (q (w 0x15343318b75050a 0xe940928ad10e3a 0x6bc36c84f501f2 0x1bec1188299020a) (w 0xf4c08b8d5c80e3 0x1efc155c60f022f 0x1f143e882f90b7a 0x3bc38e866301ce))) (q (q (w 0x1bec11886d901f2 0x4140d784f500e2 0xac6613890880e3 0x1c7428384218b7e) (w 0x301c527864515a2 0x6bc3c687d10c22 0x2fa407c8cad0462 0x2e1c29482cb169a)) (q (w 0x3bc36c84f50df6 0x1f415e446f820a 0xbe40b582be8b13 0xa6411182310f8a) (w 0x3bc36c80f9195a 0x1c6082807108de 0xcd4225858d06c9 0x1dc1b686b70e1a)))))) (q (q (q (q (q (w 0xad618c82b5055e 0x63c1d4828518fd 0x184438e82b502da 0x39c3c687d10776) (w 0x1b641d2812501de 0x9941188105035e 0x13d416585290df6 0x35c5ca42b58c86)) (q (w 0x1abc356859f1832 0xa3466940d7970e 0x18746b685f90bea 0x35743ec80d70f7e) (w 0x198c0b082851722 0xf2c3b88ad10e3a 0x1e341e38611180e 0x34519844b0776))) (q (q (w 0x51c0a8814b029e 0xb2c298853d056a 0x13d407c85770df6 0x190c11881af0db2) (w 0x35e132865d0caa 0x1f645e581071ae1 0xb5426a85ff137a 0xf1c09280ab0242)) (q (w 0x13ba0a3c44b0cc6 0x316c094833b058a 0x2704549810707b6 0x51c0c484d5137a) (w 0x1c345f78d3b069e 0x1b1c35b86c90d7e 0x2e1c157807706da 0x1f441e3878d0f8a)))) (q (q (q (w 0x8c407783bb035e 0x1bec38e829901ce 0x41418c8ad10a9a 0xb920a3c6d909ea) (w 0x4bc5c882c30162 0x51c0b6818f0752 0x39c3c68ad10e3a 0x8c414c810501de)) (q (w 0x14a436c86fb170e 0x51e32184f50596 0x33c0348d5f0f7d 0xa3445d84a70936) (w 0x1dc41118161056e 0x34519844b1702 0x51c0a8814b029e 0x190c32a865d01ae))) (q (q (w 0x6bc07c823100e2 0x1c614c86d9020a 0x258c1cb86bb13f9 0x1dc414888550ace) (w 0x8a401582bf057a 0x34a206bc319000e 0x35ac52841478e16 0x5bc2838645034a)) (q (w 0x1dc45a687170752 0x35c15f852905b6 0x49400382290056 0x213442980f9074a) (w 0x301c1328a4f0fc2 0x143c0d7885d0c22 0xc640a388550e3a 0x1b6427a86fb020a))))) (q (q (q (q (w 0x1c5c322842081af 0x12b428389630a52 0x153406b80f101a2 0x49442a8ad10e3a) (w 0x293c3f0884d10a6 0x21743088c070df6 0x51c36c84f5035e 0x2e5206bc1050632)) (q (w 0x2a1425b86450946 0xc423685290e2e 0xafc3b8816f028f 0x15dc003822900fe) (w 0x13d437d8a4f020a 0x69636c80f9091e 0xfbc1cb8bcb1091 0x1a5c21388590ee2))) (q (q (w 0xf4c428861d141a 0x1534331850710be 0x364568871d050a 0x119403d806d01ba) (w 0x301c13286fb149e 0x3e424784f50c22 0x3c4068800f0db2 0x21343f080d7034a)) (q (w 0x49442981af10ba 0x171464e85c0855f 0x1c7215ac7691832 0x19142df8ad10562) (w 0xf3423685290e2e 0x3c406882af056a 0x49406b848f034a 0x1f84426885301f2)))) (q (q (q (w 0x184460386fb149e 0x1b6427a81af10ba 0x2154247814681af 0xa443b8816f02aa) (w 0x8a401582bd057e 0x41407c8577000e 0x13d437d8a4f109a 0x35c0d7885d0db2)) (q (w 0x51c06d80f0828f 0x35e038812501ae 0x51e42182f907a1 0x258c428852914d1) (w 0x2b441a7854d18d2 0x215404d84ad0746 0x3c10e87190106 0x21443008116834b))) (q (q (w 0x1c7433185bd0d2e 0x51c07881a5091e 0x217407c83a5024a 0x1b6427a86fb035e) (w 0xae4148828d057e 0x210c17c8105043a 0x2ac0aa8854822f 0x1d6003807500fe)) (q (w 0x55c055807b10a9 0x1d4078800f02a6 0xae41468291022e 0x210c10e82f9057e) (w 0x1c4082812501ae 0x217c1a28ad280eb 0x494132828506ca 0x1c7433187e1074a))))))))) (q (q (q (q (q (q (q (q (w 0x2f2a03fc6d90df6 0x210c69d86291566 0x2ac4428849500fe 0x3c442c8031004e) (w 0x1b0c25684a9066a 0x15344b186cb0d76 0x4941b682ad15a2 0x41418c86d901f2)) (q (w 0x14a40d7885d0532 0x1c3427a86430596 0x1fe32a865d10aa 0x8a43b8802b168d) (w 0x55c0aa80f1000e 0x195432e885500fe 0x414092807100ea 0x31f426484b880e3))) (q (q (w 0xe5c34b88830c3a 0x2140558309091e 0x12a4285407584ca 0x16445978c0d12c6) (w 0x26c24d80790746 0x22642d78ccf00ea 0x1c74142854d0cc6 0x1c641d2812515a2)) (q (w 0x1bec5c3831901f2 0x225c3088c070fd2 0x13d436c8bb9035e 0x39c3e18d610022) (w 0x5ac0b38377020a 0x198c569889880eb 0x132435f871d050a 0x7840f18a6d06da)))) (q (q (q (w 0x1b6427a81ef03ca 0x1fa437d81050632 0x6bc1bb88970c22 0x15042a1801680f3) (w 0x16bc66784a702da 0x1e403a82851132 0x39c3e180111ac2 0x41418c86d901f2)) (q (w 0x41407783770fd2 0x1b0c25489a480eb 0x27404d89630746 0x2f2a03fc085002e) (w 0x13fc213889307de 0x183c38a8d5c81af 0x225c264888b097a 0x35c0238ace822f))) (q (q (w 0x220a06bc4ff1126 0x18a406b8803072e 0x11942c881170b7a 0x1534331807f091e) (w 0x446b08ad10e3a 0x39c0b3816b0f86 0x3e438c83a5024a 0x1bec08281af09ea)) (q (w 0x1c436c807510c6 0x150c597407f86ee 0x16f4064816d0a82 0x446b0871d0cc6) (w 0x1fc07381170f86 0x4140d784f501f2 0x1b6403a88630df6 0x414077837700e2))))) (q (q (q (q (w 0x1fe3858d5080eb 0x1b1c0f680790445 0x129c2d6829305aa 0xc6407387c30022) (w 0x3e40e28377020a 0x11ac0b680ef0db2 0xb2c294807f0cc2 0xc640d780750c86)) (q (w 0x2e5203ac071020a 0xb14333833b020e 0x2d745e540798e3a 0x13fc441889300f2) (w 0x198c44c8591181a 0xa142a68b91171e 0x15dc5dc8ad10e3a 0x225c52788870fd2))) (q (q (w 0x45c24a84010df6 0x3e427a81af06ee 0xd3c12740798db2 0x16f467b80d6828f) (w 0x1c742a686630b22 0x18a40a3888318ae 0x1e443182231006 0x45c3e184950022)) (q (w 0xddc07785db02be 0x1b6427a80f90df6 0x53c0a58105035e 0x1c462e807100ea) (w 0x1d603480ce80e3 0x2e1a038c37900e1 0x249442c40798df6 0x35e430885b10be)))) (q (q (q (w 0x3e601f80430505 0x269a082c54d109d 0x2e8a0a9c8f3101a 0x5560778d0b0da6) (w 0x55e07783311745 0x59e07789d70fb5 0x69607780e70f91 0x1b7464341af8462)) (q (w 0x247c0d48ba0849f 0x1d64018074850b 0xa4e2398c871235 0xfca0a9c91b02a5) (w 0xab62f485e3080a 0x2e92157c4750525 0x3462158c8110352 0x2f1a15ec44b002a))) (q (q (w 0x1cac33982bd0a86 0x11a427f895a8747 0x123c34e85950b2e 0x20c05e8282880b) (w 0xd9415f862507a2 0x2f6c2d98a9f0456 0x19cc13184051152 0x15a43958319124a)) (q (w 0x164a202c3050dde 0x2582210cbc30a16 0x15044b844698c52 0x188c349446f8746) (w 0x39c3ed44ef8cb2 0x11ba283c23101de 0x1cac33c877b094e 0x2722237c7090632)))))) (q (q (q (q (q (w 0x16ce39684950ad2 0x2f2a2dec069084d 0x13fc51545db8dd6 0x12be25784ce8bd3) (w 0x106626a841907f9 0x1aec35a84af09a9 0x19861fa8aea895f 0x1b2e4a386d31165)) (q (w 0x16542c984970a15 0x15042458b848dab 0xe6c171448b8aca 0xb8e0a78cad0326) (w 0x1f0a3a7cc8b0b85 0x112c1bb822314ae 0x307400780070022 0x9942b483d708de))) (q (q (w 0x1c00889d287af 0x2b043bd476f801e 0x1e7e1cd876f094e 0xa0c39586890b1d) (w 0x1eac01f80430a9a 0xbe469b899b02ae 0x874637850701ce 0x1e7c14c82311b06)) (q (w 0x1a261eb831902b6 0x1fc070c0e10da1 0xbe43b7479f8c72 0x161c3cf86991006) (w 0xaf460e86730ada 0x11a23cfc5430a82 0x1dbc3bd846f0e52 0xbe407c815688d3)))) (q (q (q (w 0x8c410e8c6f01ce 0x1a24285862908d2 0xc6409283d70f3e 0x12e41bb84c881f3) (w 0xf5e1bb8d3682af 0x3e2234c49f0da1 0x35845d140f98e5a 0xc6407780e702c6)) (q (w 0x1dec25386d488df 0x1c94344c6ef0736 0x1b5c09287ab0a9a 0x1b5637783230ede) (w 0x1ca613283770445 0x56c37886d507ad 0x270412181e68dab 0x2bcc094812b1722))) (q (q (w 0x306c08387ab0676 0xa6411885070422 0x79e132815b09ea 0x58c4e98d61002d) (w 0x150c2a080ef01ce 0xf5c0f386d50a0f 0x1b5c37786f10dda 0x55a07cc15b01f2)) (q (w 0x794368849f09ea 0xd942f48335138a 0xe6c25383990ef6 0x2e8c1d281250ad2) (w 0x1dbc077831901ce 0x794070836c82af 0xe641b2833503c6 0x3bc0738ba302ae))))) (q (q (q (q (w 0x1dbc18c83a5024a 0x150423782bc81c3 0x1dbc18c80e10a86 0x1c940b1868881c3) (w 0x274c2a681e306da 0x39c19a80ef0f56 0x1bc4191836507ae 0x1dbc07086d70dde)) (q (w 0xc640ad83a5024a 0x12dc38a87a081c3 0x301c5dc8c7d17aa 0x1b7c40b81ef0c22) (w 0xd941eb8a9f066a 0x13d41d281250732 0x55e14c8cbf0632 0x8440b1c1070965))) (q (q (w 0x1bc437689bd16d6 0x2e8c21d84470dde 0xeec3da8157088a 0x8c407780e7197e) (w 0x56c07c80e10532 0x30fc50340e18632 0x1604083856081f3 0x57c3e080cf0902)) (q (w 0xdb43a4877b02c2 0x1b4419e81eb0582 0x11c07c849f0d62 0x2dec16d80b10206) (w 0xa141d48a71025e 0xd3c06586df0562 0x3bc07389d3138e 0x1dbc18c84f500e2)))) (q (q (q (w 0x11a20abca070352 0xd9419a80f903ca 0x3bc07389d30732 0x55c18c83a5024a) (w 0x32c0838a7082af 0x55c37786f10646 0x127c54d4157940e 0x14d425b81671946)) (q (w 0x641e380410352 0x8c427a80e71746 0x12da0afc31901de 0x55a0f1cc0718fa) (w 0x14d40b3415f82be 0x1bbc07780e70032 0x3840ab823102be 0x18f42488b4a81c3))) (q (q (w 0xbdc4c0805d15aa 0x129c3bd821f00fa 0x1fe403e821f168a 0x17611887ef05c6) (w 0x2b0c3168b771695 0x2e744af85290a62 0x31f41898311096e 0x227436f8bb917aa)) (q (w 0x228445387ed09ea 0xe6400dc01b0062 0x8c43f782e30ff2 0x122c02e8d8b0916) (w 0x12f20abc0e116e2 0x13d40afc5351682 0x22bc13281a902cf 0xac6070815703cf))))))) (q (q (q (q (q (q (w 0x113c244805517f5 0x326425a87af0ea6 0x319c2c182df18fa 0x227436f86411726) (w 0x228445387ed024a 0xe6427a81a90a6a 0x22bc15883d79b16 0x31a2070c0e102ae)) (q (w 0xddc08b839b073a 0x1b4c19884f50ede 0xc8a08bc72901c2 0x55e2a68569109e) (w 0x1efa08bc0e7022d 0x10ec4548ab118d2 0xac6148828d0462 0x2ac15882f715a9))) (q (q (w 0x9fa158c231088a 0xac401f804305f2 0x3bc685839b073a 0x8c4369815b0662) (w 0x112a158c21d01ce 0x12ba225c5430a82 0xac407044698ad2 0x1e4208bc399022e)) (q (w 0xda414a816d170a 0x41c4928322852b 0x7b411982610676 0x39c4e98507052a) (w 0x1aec35c833301de 0x1af41cd84a70196 0x32c0ab876f0ef6 0x55e1cc811701c2)))) (q (q (q (w 0x135214acb910abd 0xa5442787db0ad2 0x326425b87b90a62 0x18446038b9318fa) (w 0x33043c683c70dbe 0x311c65f8cfb1836 0x56c27a807101de 0x15dc36986bb0d6a)) (q (w 0xa64092839d0242 0x55c1cc80e70462 0x57a08bc0e1022e 0x9ac0af41578352) (w 0x4bc07c86b1067a 0x6a427a83a90dbe 0x32e08b80cb140e 0x203a07cc15717e9))) (q (q (w 0x1aec35a804509aa 0x56c27a80f882af 0x32c08b82650462 0x6a46338c7c81f3) (w 0x2fd465f8aa916aa 0xa640ad84f5050a 0x3e41188d570462 0x32e1cc81170196)) (q (w 0x362a07cc5651a99 0xb8c02e87f90036 0x1fbc35d839901f2 0x32c5b8823101c2) (w 0xf5c06581e70037 0x6e065801b115e 0x6a02ecb9317a9 0x143d0401b86e6))))) (q (q (q (q (w 0x7c62d40cb8622 0xab435887970972 0xb0c1608d75067a 0x1f8442680d705ca) (w 0x2884081810710a6 0x13d4038812f0252 0x9942bb86df06ee 0x11a2070c3790752)) (q (w 0x3ec0838859124a 0x196c6ae885c822f 0xe7420286090c86 0x35c2d9839b10a2) (w 0x494083811710b2 0x35e39685771092 0x180431280cb10b9 0x12e41418715003e))) (q (q (w 0x1ac41898047096e 0xcec19f812b0466 0x213427a82f901ae 0x99442486df0fc2) (w 0xe944238845043a 0x3840c7837700e2 0xd1a065c3791092 0x2e4c1d482df14ce)) (q (w 0xe9c4b4812681af 0xc4c18880d7032a 0x21743088c0700ba 0xd944218a9f1726) (w 0x213427a83a5024a 0x17642486df10a6 0x32c0ce815f10b5 0x211c27a805d04ca)))) (q (q (q (w 0xe641bc8377108a 0x1c241d2801b08a2 0xdd41b788468037 0x174154888080bb) (w 0xddc0d7889a80bb 0x1c458480710036 0x82c65d40cb8036 0xe940658ab881af)) (q (w 0x1a7200dc0710036 0x353c33740718cb2 0x18242f240cb88ee 0x2070c6dd07e2) (w 0x20d208bc1cb147a 0x189414441278c46 0x1894688415f844a 0x130c0858b5c832b))) (q (q (w 0xdfc425419d898a 0x79e2d48cf2835f 0x187c105c6ed11ad 0xa561c28806850b) (w 0xaa614882fb0575 0x215a156c4990d35 0x1bf467a42b19856 0x39c4e287fc8587)) (q (w 0xb963068ce085c7 0xb8a191c0c7084d 0x1c1c5d542e381de 0x2772199c6c70e0a) (w 0x4b21a3c1ef040e 0x1c5a1b4c051034e 0x25b446f436f8a7e 0x27521bac86911c2)))))) (q (q (q (q (q (w 0xdcc3f743a78466 0x3640bf43d78fee 0x72429041318262 0x454268417f8772) (w 0x11941f641158956 0x7f44b2402d805a 0x189c551440583e2 0x50409a84d088cb)) (q (w 0x1a2c16c84a6826b 0x5940a7820f0302 0x298c41544698cb6 0x234c0c0818f0382) (w 0x1ff40a78469041e 0x5943fb8219045a 0x296a107c45108f2 0x16243fe44698b4e))) (q (q (w 0x11be11881931112 0x122658087151ac9 0x1844299882b11b2 0x1374127448b8406) (w 0x129e299882a8923 0x83e1078a8b08f1 0x196c3fe890108dd 0xcac23c81ef0462)) (q (w 0x26fc25c88db0d62 0x83c1e683e107ca 0x237c27a8d810c46 0x83e25388d90916) (w 0xdb42c6856708fd 0x64c38680f91992 0x3740b6808100ee 0x30f207cc327029e)))) (q (q (q (w 0x1f4116816d0296 0x1fdc11880f90ffa 0x234c531818f08f2 0x360425388d9041e) (w 0x134207cc48b11be 0x185c28680fb07fa 0x1e541ef840114aa 0x236c4af85d515be)) (q (w 0x190c1e68457093e 0x275c415820103e6 0x1f1c66384bd1552 0x8c45a68b1913f2) (w 0x1fd446788d90a6a 0x3e446e848b11be 0x13b446c420f88f2 0x3e607c88dd041e))) (q (q (w 0x38611e8d7501c1 0x83e52783d30569 0x39c37185ab19f9 0x9ea237c6d30456) (w 0x69c02785830172 0x2d5c0cb8ca28173 0x1c7223fc5350f62 0x16fc05c847f184e)) (q (w 0x293c161820f056a 0x11bc46f8611180e 0x1bec000882b169a 0x235446788e30db2) (w 0x15dc07c889f0fea 0x646c853509da 0x15f45bd89d7194d 0x13b42c1819709da))))) (q (q (q (q (w 0x11bc5bd8b6e88df 0x2d3415a85bf0172 0x11be29a84ed0c22 0x188c073856f19f9) (w 0x20ac23788df08ff 0x23643fa88d5119e 0x1c6407c889f0c86 0x227c07588d30002)) (q (w 0xcb40aa446f81f2 0xccc0738d210ade 0x1b4c171822b0c46 0x5560ad87f711be) (w 0x184446c84ed180d 0xccc325846e8667 0x3e444f81550c8a 0x646980010c86))) (q (q (w 0x1ff461681d31719 0x3bc19b812b1552 0x20ac1b28055163e 0x39c075853504ca) (w 0x227c46c84ed05c6 0x2d34107415581f2 0x55446f8c070e22 0x235446780010c2a)) (q (w 0x236429a84ed0fea 0xa841518d0c8003 0x4442882b02ab 0x83e07c889f01d6) (w 0x237c107847f11a5 0x190c00088850c9a 0x2362000c0f9113e 0x2c4a000c0011b0a)))) (q (q (q (w 0x196400640f995d2 0x18446b2420f8ca6 0x1c3438589728667 0x11fe14a816c88df) (w 0x122e19a831b1865 0x2382253c0ed0fb1 0x24d2257cc6306f2 0x2384257883f0036)) (q (w 0x141e1a8896e895f 0x3c22afc2c312c9 0xe0c257458982b6 0x17a61ed873e8b67) (w 0x2a3231ec7331285 0x271425346418a6e 0xbf428e8898894f 0x1a2654f88988cdf))) (q (q (w 0x217c24580e70f39 0x122e19486cb128e 0x1d4439c8bff0ac1 0x113c1ef878f0f02) (w 0x101c0598103003e 0x2dec552857f0c82 0x1b7c0978129135a 0x129a059c53709ea)) (q (w 0x160a1efc94701ca 0x2d344b24407890e 0xc140768988894f 0x27c4321864d1132) (w 0x24d41d8883f07be 0x23044a546418df6 0x18f41d9881b0c82 0x1bec1c4894a8767)))))))) (q (q (q (q (q (q (w 0x190640d85208c7b 0x1a2e0e683b9060e 0x1a2c4a1866f02fd 0xf7c49a83b30c7a) (w 0x12f21d9c81b107e 0x290a1efc9f10b76 0xf4c19e89130466 0x190425b84bd0d62)) (q (w 0x13d42d988cb0dbe 0x78a2ddc3b30a7e 0x21f43088641015a 0x232c493853f0b76) (w 0x78e1d984f50b66 0x23fc40c82350abd 0x1b7c358833d124e 0x1c741618d1a8abf))) (q (q (w 0x1c9c20c82868b77 0x1e8c1778c7700d2 0x16ec4a583930dde 0x3ec119855f10fa) (w 0xf6c19f833d1226 0x1ac425183d907a6 0x12dc25e893d093e 0x18f447f881b13ae)) (q (w 0x217c27a86df169a 0x16cc46583b303c6 0x157450d894a8833 0xc445c187b90712) (w 0xcf408180ff020e 0x1b7c47f88190676 0x5cc094455d89ea 0x1c7450d82c50ea6)))) (q (q (q (w 0xe24290894b015a 0xc4418983391706 0x249c47f881b1032 0x14d4298855d0c7a) (w 0x12e22aec4f50dbe 0x167c07f896507b6 0x1574359833f0b42 0x18f449388ff1032)) (q (w 0x14c429e84f50dbe 0x193458d8898867f 0x71c19f84b1198a 0x232c20c85351286) (w 0x217c1d984f50b66 0x71c581433f83c6 0x250c29a83de8833 0x184443e83030832))) (q (q (w 0x13d40f1885f067e 0x78e49a863d0766 0x251c245837f0d11 0x1a3c38e41e383c6) (w 0x4a40b98950867f 0x190c16543b38206 0x1d1c20cc52907bf 0x198c1d6852112e2)) (q (w 0x252c568871d0a9a 0x1b7c40d863d0712 0x1ccc0f185b31196 0x157629a89348917) (w 0x24d22afc48b1286 0x20fc27d855f198e 0x122c4a181e306b6 0xe1433f455f8c86))))) (q (q (q (q (w 0x226417e85a18d32 0x160c240838906fe 0x13ec42f819f0a76 0xd6c41f848b1286) (w 0x16ee21f855f03c6 0x2dba2d0c3ab0b41 0x19240aa82a30172 0xb4c34c464189f6)) (q (w 0x226404082fd0576 0xb3416586010c82 0x249c47f84810af2 0x252c2a8844d087e) (w 0xbf43e78c328577 0x56c21f843d0abe 0x8e44d345798b76 0xa8432482a304e6))) (q (q (w 0x160c0d385791132 0x249c47f88190596 0x250c27d835910fa 0x78c1ad883f0916) (w 0x157422685b31196 0x122c4a18601089b 0x12344c5844c8abb 0x154415d855d059a)) (q (w 0x250c1ac887d0aae 0x78c1ad883f0916 0x252c2dd843f0abe 0x16cc46586df15a2) (w 0x78a15dc3891296 0x7bc13a42cd8756 0x103c1e6875b0ba6 0x15420886d30b52)))) (q (q (q (w 0x120424c89130c56 0x198c34a86990c02 0x2b4438e865f0aae 0xe24290894b015a) (w 0xd6443e881b0c7a 0x20fc245894309f6 0x232c0f186df06b6 0x9d6166855f0b66)) (q (w 0x126448981550421 0x2e1429482cb0d32 0x197c2a6893d0952 0x252c29082d315a2) (w 0x25cc0a8838906da 0xc6423782cd04ea 0xd6443e881b02b6 0xd6c41f848b1286))) (q (q (w 0x16cc46581e30dbe 0x1a62108c2bb0abe 0x252c37d83ab15ea 0x14ec2c184810712) (w 0x157c108885f033e 0x13ec2d988cb0dbe 0xd6c41f848b1286 0x7fc3a7421183c6)) (q (w 0xaee30882758c9a 0x78e0f183af0421 0x84637f852d0e2d 0x34120f1c1e3095d) (w 0x78c6b742cd8c9a 0x60449a42d3874a 0xbf414a81e31166 0x217c44c881b11c2)))))) (q (q (q (w 0x78c459837d06f6 0x17c68041e385a6 0xee4183852085a7 0xcca237c295089b) (w 0xbc5a343338406 0x52c0b080f505d6 0x2bda079c0f301b6 0x35c3d241618a06)) (q (w 0x1ac1af828881af 0x12be11685d28917 0x11fa207c0af081d 0x13d415540f381e6) (w 0x157616c867e8557 0x30aa2afc37d0fad 0x1fbc0758d890036 0x3c5da801106e6))) (q (q (w 0x1ff42bcc011000e 0x44003800f0706 0x185c69c45b38fe6 0x15a4568881e8b77) (w 0x204c31ec4cd0a9a 0x1f8c26e84ed101e 0x440038041001e 0x135c2d986df008a)) (w 0xc83 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,864777446627999785),(2,1338767792904755849467804898082820),(4,9445602261633785372806),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(13,5704785945),(17,3136275280045185146885),(18,100067035119783),(20,1182071540368334500109677942478795286432129030),(22,15302434957),(30,531481937547378695),(41,1582208708279871308746537518120969),(43,9740061028098951421956),(44,9740205143287027277828),(45,29319845709392280750858244),(46,98967590502465),(54,756688309946753156),(55,4056937535863762914958918949142660),(56,9445777926760882086064),(57,128657491853396),(58,515043811100873989199422914694),(60,8523792463),(63,130307899932826),(69,125352848924696),(75,14942214005766452543494),(79,1044961021390299300),(83,486445941139087401),(84,10201342041),(85,95668115996806),(89,136129065402321976787519673158081850843142),(92,257520848017082000808675057681),(97,9445777926758532939921),(100,11879587974),(101,38085258972452033805811718),(102,1153052362330144913),(107,17614319690372888063741562890643193862),(112,463918595274367017),(121,544751954597970802406132383878),(124,141570425950844524577784504902469338333188),(126,382823562593116179),(130,1004350551364132889),(134,89070979194932),(135,10256777031044749778962),(136,10256777044239291965458),(138,9076770979995400216723),(139,76773209737630265895862390),(142,999917878961954963),(144,819742003801809042),(145,74356833941526190629372056),(147,8449581673792694001800),(152,12215132311),(153,999917878962077875),(154,9076766473646994038937),(155,7969961814379738636420),(156,1031423831544315944),(157,463922444504834121),(163,60755274759210546018631814),(169,529870376669163829950157144080),(170,490932494578032665),(171,1103503964563890262),(172,9224353919441487233170),(175,8449437547608025669768),(176,64987179224166896868991112),(177,463918594066292761),(178,121501739647029),(179,436895895783735321),(180,106115087179830),(186,572022027553333275),(190,137450900168863),(191,9445602261634255102086),(192,53199119357142800555049013),(193,1004400035360940166),(195,139653010940059),(197,74356907868128918665347224),(201,981896880563921043),(202,9445764404414980137129),(206,19608181976366408559500213862661472272),(208,67103352950386161659338793),(209,3579091737048842248221),(210,1144013822027341950),(215,105563585773613),(217,1153052362061488304),(232,477897147441575265350059556917),(236,7416487432919978786868),(239,29620711947609596695445539),(241,1884262),(243,1031449120781721762),(244,75566940623001156505100451),(261,1148545463832297638),(262,1107986675685179542),(263,130307497607301),(264,7248552027),(273,815242252061605928),(280,11611168925),(290,8523301091694068703366),(291,10847144907794660253730),(292,8523792494),(293,70124486763723117422739619),(295,423386749323616326),(298,9224480056518695936147),(302,819750800968704162),(303,4685909893919766388768),(304,1035927981531660455),(305,1035927981531652258),(311,1067481769849749549),(314,468429892758118441),(322,1148544913740472486),(329,7895737939986670592079),(330,106113677893766),(339,8449410519962276364451),(340,8707921654817823490182),(341,55531042054169),(342,9445804950007443751057),(343,963835197349601359),(344,99516674637852),(346,1159776239023060614091099775593485391796158468),(349,55531511586857),(350,75566940623005555088785586),(353,7181475932),(357,8523710556),(358,454910296507916324),(359,1153061708313092311),(361,70126146975193350909665413),(369,8449473578054647521344),(370,3800358068347996520473),(373,869292046472691846),(375,869292046204256390),(377,106114751643782),(381,106114751766662),(386,1062949029674328227),(390,14647012061241271173124),(391,7416383839136856023180),(394,3837386664484236722211),(401,70125372288515545213837457),(409,59380406329385),(413,3691298838),(415,2576168112700570624420208494264366),(417,797228950245154852),(419,574459795051730762488013561893),(425,55531847458889),(436,3579064707200713932817),(437,59380138180693),(439,67077457747997),(442,69521647207922283781292077),(453,106115154182278),(454,9445602261084834889862),(465,348491517940618171944967451186765220806813),(467,11207630901),(473,396364599655653401),(475,756693258285949060),(477,89070240825411),(482,887298196832829572),(483,109412279795844),(484,950348591616016516),(485,1022406185653944452),(488,1062946280693899397),(491,12886376583),(494,11953868503918762827780),(495,15905841244),(497,69823436044571310682349701),(499,125358017413317),(500,112163609419908),(501,125357748953220),(502,125358017388676),(505,179226167279687),(506,179227241021511),(507,179227241136199),(509,14362935495),(510,15436677319),(511,15436792007),(514,17614096554156082120578501895277133830),(515,3579082729848781930513),(517,98530701312902803938115592),(519,31435318297265438485389329),(524,15906611327),(525,74357129229057803381031049),(528,77379554490089514397335704),(539,14942340130748496445506),(540,15772475565),(541,923326993851793540),(544,74357940935343790536409266),(545,40878710350326970631920519491712385170),(546,986377388634980484),(547,1058434982672908420),(549,1053966022695166087),(550,1153027619828269190),(552,12886179893),(562,8707894637617837539461),(564,9003074084491282948260),(567,1153027619828244614),(572,12886310965),(573,7563957798874498965637),(574,139649520484405),(575,8117436673482283909254),(578,18445188629502782599727253331441336326),(580,3837377677626752401433),(581,70125113998057619821199513),(584,51682885673030),(590,1008921229187940496),(595,144295011522064202509125493612124305408004),(599,73753182891143743201976453),(601,56628540153878),(605,54432000286788),(608,572013783363805225),(612,8412616112100734443564),(614,999917878962077846),(617,4353927054535982620710),(620,11543412801),(621,1026920231111262236),(625,4685909894469454659609),(627,3800421132487614578713),(629,3579051196402905620505),(631,9445804948358646309065),(643,9002835366218140491800),(648,7099155351487940967603626408411166),(649,77077581325616839629414534),(654,549494686386659373),(656,12953190534),(658,3837377684775725506565),(663,4685909893919765954589),(665,864777450386096181),(675,15034196124),(677,1099004218328064201),(682,9002875898615861289024),(686,139654017663206),(687,729668911339962421),(688,12913288357382577635358),(695,1062977070777671843),(696,1008928926708973726),(697,1144037465621479582),(698,1144037465621446814),(700,1105985),(708,83572682686493),(709,269902968788186869195566759980),(710,12282101894),(720,633902075611577401262455922873),(722,14647192232167689969698),(726,9224173766109469737094),(728,1107986675685179536),(729,1105974),(733,130857387729031),(734,70125372288515545213771921),(739,125351573872676),(743,8707903660212067082409),(746,1062977070777794724),(749,396364600662482969),(756,982954919705794484847643869190),(757,905323042515001497),(758,14794640053176776130566),(759,633895425966095133300089233584),(760,1144020417888829534),(764,1071984270166769830),(766,8781690628810659405990),(771,495452590638030889),(798,68010047315145515206762614),(799,131403183644834),(800,1106009),(811,8449590665596907053196),(815,8523620439),(816,807172572689278726433300611094),(821,1648386740300103782),(822,1648378493627318318),(829,1148547113166889158),(830,9076798002144061104275),(831,1144045712696983726),(838,584377823914875376269286883422),(840,125357748199527),(847,8523726942),(850,1099005318040756393),(853,14462634679850527547410),(866,73753182904656193365049544),(881,9003042556540749619285),(912,4706014259377751952948559950749830),(913,3837319124235667931153),(923,207996898847158477818741964804),(925,14499438098204019703812),(926,105563384447004),(927,14647012050793696116740),(928,74355727132375418508853392),(929,14794766178158820032578),(930,14610172612439680614406),(932,15089787958356128956422),(935,486445941139406884),(936,14351918195407746891782),(937,14462598659850004201478),(938,864791195691499647),(939,126456052408487),(940,14499618279578013556770),(944,3350807),(946,1947304459941199242945950717706246),(947,1143983581094936663),(948,50033685340228),(949,3318049),(950,3350817),(952,97318390186118),(953,2068969203979851894350259825983492),(954,70124486732196270763475077),(957,17113940102),(959,56631627194404),(961,3219773),(965,3350845),(966,89070240825351),(969,3252549),(972,3252551),(973,3285319),(976,486445941139071012),(977,140200685731974),(978,14610298737421724516418),(979,3837138964855463813125),(980,14499618272979467206722),(982,15053034105989635784749),(985,3285357),(986,89070240825423),(987,140200014643334),(991,900808995714924616),(993,774708206148550700),(994,756693807639068712),(995,53332018634788),(996,1144003375592931454),(1000,1026909785281298532),(1002,609131789255712062669834346549),(1003,729668911339962396),(1005,963859390498111574),(1009,89070240825428),(1020,810737003167514676),(1022,864780198695960640),(1025,97318121750662),(1027,869290396399935622),(1029,819744202422255670),(1047,729666712316706840),(1050,8560262138234951311496),(1063,423386199433338905),(1066,1053962173263609884),(1078,633902378359527612239668691078),(1081,106115154206864),(1092,8043699256026075586624),(1095,9408879919619665952902),(1105,108312365498509),(1120,1148524020200898694),(1128,69823915515782244624121992),(1139,986377389238960260),(1140,819750800968704165),(1141,11602029752402043787644045980056605914803732529156),(1142,3691421718),(1144,8412471988114417819676),(1146,1035927981732987047),(1150,67103352950441143751065734),(1154,9482689409513252151436),(1164,974901),(1166,1053962173263970376),(1168,450567),(1172,633895425966095133299619405969),(1174,9408879927316784357544),(1190,1076457628526428294),(1191,118781315506006526395465732),(1192,423386749323370518),(1193,609136625549358428175966994597),(1194,70126220825193096992448537),(1195,75566940623002805772632227),(1196,1062946280693784716),(1198,1126020315312636061),(1199,15089733908562725355524),(1202,2150158270771006118228631549427716),(1203,9076798003793328914582),(1204,1582191373794258791636246970105860),(1205,3984965149814423920681),(1206,486445391383207977),(1210,1044961022799421613),(1211,108307801612370),(1212,8449631188646093684764),(1214,71335183677927803335671893),(1215,436900846807261209),(1217,7932928714643804045465),(1218,125357748199465),(1219,5839167517),(1221,126457260343401),(1222,1053965472738410592),(1223,463926292795432998),(1224,134152768102564),(1225,125906430894249),(1226,8191327264457341984921),(1227,35667370430758769427669033),(1228,9224371956933029675167),(1229,14362787959),(1230,1004372544080232558),(1231,2393579372455478598790872412848132),(1232,9076870067985375895718),(1233,463901001410486308),(1235,2150158270771006118235229424582662),(1236,8449514108801221181593),(1237,833265447134036008),(1238,53332018757661),(1239,95668115996756),(1240,56631627382820),(1241,1031423830738141212),(1242,1144013822027309182),(1243,8412530542063915925548),(1244,97318120980524),(1245,1031430429688012966),(1246,1053962173935091798),(1247,47834460618777),(1248,5839167556),(1249,70126110225834137407783044),(1250,125906430894243),(1251,1098979476296245411),(1253,633897239908037660842060873760),(1254,3984965149813551734820),(1255,106115086336028),(1256,10133889062),(1258,3691421734),(1259,6174728277),(1260,574469467638996418572978274436),(1261,3691421732),(1263,9076626847213192241302),(1264,8560158544446727987336),(1265,8523368657784919367830),(1266,31435797948646749693878342),(1267,70126110225834137408020616),(1268,8560118012050081652872),(1269,9003074085041173471428),(1270,99511439687704),(1271,117660629778485),(1272,67077457846357),(1273,1031425481348817032),(1274,572022031244517414),(1275,8560118009301034098824),(1277,9445746396615218036889),(1279,589330793883280211041428635680),(1280,69826236915797),(1281,9076820519591300816919),(1282,13422501913),(1284,1031424932129874073),(1286,8523395679382683590806),(1287,8560118009301436801160),(1288,468429892825489444),(1289,8523427186985137283222),(1290,1062975419295539364),(1291,9076798002144061079635),(1292,8781695141208057897161),(1293,8523595827),(1294,51682885672982),(1295,499958389490360388),(1296,4362215433),(1297,7342335623273948921894),(1298,70126220906306276448059542),(1299,1744450650320982405170890815881220),(1300,59380540940324),(1302,134705677983913),(1303,905319193217540233),(1304,1099007517265797316),(1305,1053967671761666148),(1306,9003074084491282948259),(1307,1153049061915754607),(1308,1108014716520554694),(1309,1053962173263577112),(1310,869290396399902854),(1311,1098984424098529433),(1312,1031430429687971993),(1313,905324691513983121),(1314,3800358072196287201288),(1315,112163609419939),(1316,64874877435911),(1317,56628540227625),(1318,1040457422434017446),(1319,67076987985997),(1320,386269332112014665571836854288),(1321,73753035317191153861034117),(1322,40134926082070),(1324,887299847174111366),(1326,11073396786),(1327,9076793500193768792262),(1328,396356902134743065),(1329,382846103252631577),(1330,108308070072405),(1331,1582191373794443236556237485244420),(1332,454914145805574217),(1333,454916894853079113),(1335,454916894383218717),(1337,1026919682362122292),(1338,7969961829224420925593),(1339,486445391383535689),(1340,414379550068875332),(1341,17047142519),(1342,968375087236694163),(1343,10256772556582583205911),(1344,1099008066954502308),(1345,1031430429688086697),(1346,50583374045209),(1347,531485236082286662),(1348,436889298781052953),(1349,1044961020786090148),(1351,3837386668332527419400),(1352,572022027553480751),(1353,47832447205401),(1354,46731391868936),(1355,752158315597078536),(1356,6612357716075587688611270137028643),(1358,414379549934395428),(1359,125906430894253),(1360,55529028624425),(1362,67626139844693),(1363,123155503587413),(1364,53332220223570),(1365,8523364146487770816665),(1367,454911946580967497),(1368,55531176370249),(1370,130300315967573),(1371,14966317174),(1374,139650862661685),(1375,31435650374687562276347921),(1377,15053020595190753755202),(1378,139650862661661),(1379,140204578537635),(1380,1148545463832297670),(1381,396347005456244744),(1382,70125113957525223174881433),(1384,8523792478),(1387,1026943871617933408),(1388,11073413173),(1389,1099007517265797284),(1390,792728653515743372),(1392,9003056068993060765860),(1393,13221158997),(1394,73753035317191153793925252),(1395,140203236565190),(1396,3837170490052855488520),(1397,4353827965997123420182),(1398,553993337607725124),(1399,139652338999380),(1400,62870636635070971071570060),(1401,3800421139085892444185),(1402,131400163344502),(1404,89070979194964),(1405,1153052360249286801),(1406,73753035317168062841823365),(1407,8560284664479895593158),(1408,414377898519330841),(1410,1044961020786016365),(1411,1157531217576067100),(1413,99517413433428),(1414,9445602257235738886297),(1415,56628540252201),(1416,121510666272797),(1418,9445881510651823202480),(1419,122604070322294),(1422,125907034874025),(1423,414379549934559237),(1424,8523395679932774949014),(1425,123155570753601),(1426,1582191373794258791633498526580740),(1427,77379960363470937186582646),(1428,99517413433368),(1429,1044961020786090153),(1430,9408902454662783312048),(1431,1053962173263740972),(1432,1582186419313723367543556622385158),(1433,123158724812885),(1434,9372044967270675587198),(1435,7969885235041178214486),(1436,999917878961684551),(1437,30528623955072464741277704),(1438,1153052361323290800),(1439,117657945448533),(1441,1098979476296278179),(1442,788225053888381068),(1444,1053962173263904832),(1445,1053962173263806516),(1446,50583441154067),(1447,382836206641291283),(1448,3837107435809445978117),(1449,531454995149824019),(1450,436897545118228497),(1451,2576128492272046993798200480104454),(1453,463926291654434857),(1455,69827176439895),(1456,2576128492272047016320048250077190),(1457,1040463),(1459,1144013821423108124),(1460,436895898602283033),(1461,1053962173263822902),(1462,40877493286893997108255926470918217736),(1463,262470492148165809933201719312),(1464,12081004609),(1465,40878466961410817424006821977403351122),(1468,40878588658345829868817308748528033828),(1469,53332421574741),(1470,98966449619076),(1471,98966986490002),(1472,1053962173263708200),(1474,999920078253867165),(1476,572024230804463647),(1477,136127570000526976178834296865758493327364),(1478,25692736069540179337207812),(1479,52232909946965),(1482,21103969179243074333889424598728458270),(1483,1040432681274597526),(1484,105784551419032553904578590),(1485,7099157834924654497212896121626654),(1487,490942942824538189),(1491,48380659310599),(1492,4353900032386247475235),(1494,3837251552646923583513),(1495,8264956587270854148140),(1496,99516675235864),(1497,468400752277372933),(1498,729668911339962433),(1499,3579082729849251667985),(1501,1098984424232886436),(1502,486445941138989091),(1503,35808206343969747867618013822442468038230304407556),(1504,100067638698036),(1506,396339309143334929),(1508,3837125451857222836232),(1510,436896996301971481),(1511,468400752277348360),(1512,1031423832416919705),(1513,807172572763133262769930436646),(1514,2393517471826331020040672383205380),(1515,65965048824849939653355528919397318662),(1516,144294679174493008525923804766253923483652),(1517,9408938480160462266546),(1518,564532698138107373520033136656),(1519,17614096578917603432241712414689796112),(1520,9003074084491283210404),(1521,73752924623181821686513749),(1522,6571748327399539154355085660913689),(1523,100063477383175),(1524,50583441154115),(1525,99517815881782),(1526,53332488683599),(1528,1031423831543480348),(1529,31435318297265438485454873),(1530,1008905833205727260),(1531,572024230804987995),(1532,31435318265738591692202009),(1533,3579064697305511960584),(1534,628911625031406149845175746576),(1537,14905257468874591666192),(1539,3837377679278167367685),(1540,1031425481885761709),(1541,1071984270166646947),(1542,1071983718397567139),(1543,8255111253),(1544,396347005926105113),(1545,38387896309791599660097561),(1546,58337054090504974547550261),(1547,6510272597),(1548,250093812170447533423001124868),(1550,1153061708850094302),(1551,50583642505301),(1552,382846103252623385),(1553,436899747295928337),(1555,499956736397221924),(1556,4501537032622934736915),(1557,99516675235924),(1558,436899747295649815),(1559,481942341511651369),(1560,127008962420909),(1562,8523404677778193956936),(1563,633902075020948267349203140680),(1564,1076430138118160478),(1565,77380034168492421826535621),(1568,53332220239957),(1569,4501537039771236974642),(1570,7379512870086615040028),(1572,1044961019779457187),(1573,32644834507276465109377092),(1574,1044961020786155693),(1575,1076460377775333538),(1576,468429893160771625),(1577,1153027619828375712),(1578,572024230268117079),(1579,69827176415287),(1580,8523595831),(1581,14499438109751106387972),(1584,129203757678755),(1586,572017631654502425),(1587,396339309344661509),(1588,60755311621173496046141574),(1589,963835197349601287),(1590,38387305919409498479984711),(1591,1098979476296278185),(1592,128654404575399),(1593,55528894382085),(1594,69826908004443),(1596,35667370430758769427931209),(1600,572010484828921881),(1602,2576170576490284032236265043787782),(1603,4353854988144777797702),(1604,100066162573463),(1606,70126147110251853854900252),(1607,6161744005855139651654),(1609,486445941139406916),(1610,274854729019137892834475524142),(1611,609136625549358428172275081269),(1613,973056536625205464232729034756),(1615,8117553796209854898294),(1616,1582191373794627758048966672064521),(1617,436900846605959193),(1618,292180447668748317349927657494),(1620,436900846807162889),(1621,1153061709118496927),(1623,13423386765),(1624,1040457421427155113),(1625,69823915659915026832359586),(1626,864790645130338368),(1627,8560158544446459527332),(1628,129208120172745),(1630,4353900032388126613551),(1631,815243894483910684),(1632,99516674498588),(1633,70125113998062017867710609),(1634,3984965149813753159748),(1635,59379802636373),(1637,10201079832),(1638,77077212341178725563400278),(1640,9224362949179656364115),(1642,53332153114653),(1643,7895778485578060464195),(1644,47834460299289),(1645,125358017388681),(1646,963869836327960604),(1649,70125113957525223174865049),(1650,9076766467046702571603),(1651,7896071203610115440665),(1653,572024230804987935),(1654,7951019038277249810684646955024390),(1655,436897547735506969),(1656,105565264175149),(1661,8412530521718588276764),(1663,9445777915215808602288),(1666,486444290798067748),(1667,7785341243557791547526),(1668,100067638165549),(1669,1026920231715242012),(1670,328789163828871193),(1671,396361299577217041),(1673,2150185509078721673959301611405318),(1674,534852968530387177594783252633),(1675,999917328065290387),(1678,73753182891143743537709225),(1679,1040457421293019305),(1680,1112518865903722660),(1681,14698250387),(1682,75566497671433415650746522),(1683,1144042962843959422),(1686,212949262803023434589264822288),(1689,1008905832601747484),(1690,117656267997263),(1694,127005204226211),(1696,77077802695573816066187432),(1697,119988322805682997972582406),(1698,56631627194409),(1700,14832099436),(1701,1153052362061512813),(1705,3579064689608527888401),(1706,118781315506006525321723908),(1708,53332220223556),(1709,968374536876777616),(1710,486445941139349577),(1711,59380406591561),(1713,116004651466837),(1715,468429893161033796),(1721,274854729019128883985483579438),(1722,6644228134),(1723,35666558697448435058401305),(1724,69826908004439),(1726,125355600715860),(1727,7084364968756828586048),(1728,121508920295477),(1730,7248552021),(1732,89070643503128),(1734,9445804936813304217769),(1735,1008895387510186080),(1738,1008905833206194272),(1742,10469670977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480901 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fba337c3790ff9 0x6fc1eb468986fa 0x275c266880e87af 0x1f5c0d185370a9a) (w 0x11402087fd021a 0x1c3f180190c82 0x68e1948011001e 0x1044eb8b370afd)) (q (w 0x1f5c29b8641008a 0xd6c0a2818f037e 0x6401f80410346 0x4400780070fc6) (w 0x68c1eb80f68347 0x207a07bc00f000e 0x4d42a686ef0e3e 0x2a94407849f099a))) (q (q (w 0x1b7c02289d7096e 0x19042d980110fc6 0xfc02080f7028a 0x1f8c29a8007001e) (w 0x44003800f0032 0x4d635f8cd081ef 0x3c00c85350fc5 0x160a0d1c011000e)) (q (w 0x358c3f143d7834e 0x1c00780f48d17 0x30ac3eb468f81ee 0x1c0078bcd150a) (w 0x62a365c5b30022 0x44003800f0d16 0x62e2d98337008a 0x15cc25b85170269)))) (q (q (q (w 0x1bbc615881f030e 0x15fc0cf818b0fae 0x1b2c40784cd0a9a 0x28402280410d1e) (w 0x3624003800f0032 0x68c320801101ee 0x28a401085c081ef 0x3dc25f85088043)) (q (w 0x205c526881a826b 0x3c19480f4830f 0x18a4143418b800e 0x10c01f83590606) (w 0x184430581868347 0x292c2d941878086 0x205c6038bd48a13 0x61c284881b149a))) (q (q (w 0x20143f181a30fce 0x1b7c32080430ff6 0x1fdc0d38135101e 0x1c00780190352) (w 0x1fbc0088d890b66 0x61e07b850d0316 0x1f9a0c5c055151d 0x68e2d986291496)) (q (w 0x78c0d18a65084d 0x10425b849f141a 0x14d43208045007e 0x328c2c184810a9a) (w 0x61c09a880f0a6a 0x19043f180f70a1a 0x1c00780191b12 0x190455441358022))))) (q (q (q (q (w 0x3c00c81350d62 0x28c4d78011000e 0x9da09ac0a10132 0x432058c2730162) (w 0xdcc3fe41878022 0x68e008800f000e 0x1f5c0d1810d0269 0x68e003800f0022)) (q (w 0xf3c2c180af0815 0x1ea43cd85ed16c2 0x1d7c162862f1002 0x43c38e85030eba) (w 0x1bec1658551101e 0x207c2f88c2d0cbe 0x2d341c488ed13aa 0x1f5c29a81a3030e))) (q (q (w 0x2643fd8805006a 0x6432085b30dbe 0x1f8c09a812501ee 0x68e008800f000e) (w 0x4400780070cde 0x8ac1bf87ea8a13 0x200453788171482 0x3dc4eb880f0a06)) (q (w 0x1f8c0d18537026a 0x1c00780190a12 0x3de0d186890022 0x3da09ac52913ad) (w 0x213c2a684bf0842 0x1ccc2d980111b12 0xca40c38135038e 0x3c00889870fae)))) (q (q (q (w 0x1f5a0c3c0f7000e 0x6c1bc81a39762 0x3c00381870ffa 0xd6c0a241878022) (w 0xfc0208501039a 0x1c0078588807f 0x3dc0c3880f007e 0x15342b485f08843)) (q (w 0x1b7c04c804102ae 0x3dc2d98187101e 0x19942dd881a82af 0xf3c1e987a9102e) (w 0x14409780b70816 0x19045c787fb100a 0x133427f88010cc6 0x203c02280410a9a))) (q (q (w 0x1eec3cc87b901ee 0xb14025894e879f 0xf3c0d885ed025e 0x1ee43de87c10eda) (w 0x1b7c38e80351732 0x20143fd86fb0b66 0x13fc40085770c82 0x114020854d099a)) (q (w 0x2b4460980f7101e 0x362432086df0df6 0x3dc0c3880f007e 0x1fdc00884210b66) (w 0x1b3c36483a2807f 0x1bbc3988ccd09aa 0x55c01f87c90ad2 0x61c40780450082)))))) (q (q (q (q (q (w 0x10843eb80f7038e 0x1fdc003800f0022 0x1f7c280863c807f 0x61c407803f0036) (w 0x16cc36f80450082 0x26405189af01ee 0x14c460f403f8142 0x1fdc39980f68083)) (q (w 0x20046af881682af 0x206c2fc89fb0c2e 0x1c7433186650c5e 0x1b7c02280430df6) (w 0x3d43fb81c70b66 0x55c01f800f000e 0x10e07b862d0896 0x4402183890f91))) (q (q (w 0x10e00780070fee 0x2f62022c3890fed 0x12844e0810907aa 0x1404282880f1002) (w 0x7542a68b8f0b26 0xd447689d50e3e 0x1c07a87f7038e 0x10c0ab89db001e)) (q (w 0x1fec022881f0df6 0xfc3f780f7100a 0x5942d986df0c82 0x2644d7803f0fde) (w 0x3c2af80a30142 0xfc3f78011000e 0x194c34940078af2 0x4630b81e2801f)))) (q (q (q (w 0x19fa01ac5d707f9 0x175c1ff403f8bae 0x1162d381e28087 0x78a04cc67503c5) (w 0x17ec0f140a18bea 0x3d62fb81e28147 0x78a07bc5f903c5 0x175c13141578bfe)) (q (w 0x7562eb8260830f 0x78a130c5d70ead 0x18640f142638c3a 0xf3e37a81e28747) (w 0x78a1fec5d70c55 0x186c0f143ff8c42 0x108630f81e28817 0x78a225c5d70a25))) (q (q (w 0x1bb40f145098de6 0x94e12981e28a27 0x78a2afc5af03c5 0x19dc0f145798ce2) (w 0xfe61fc81e28b4f 0x78a12cc25903c5 0x17cc0f1424d849a 0x94612881e28b5f)) (q (w 0x78a12dc25b03c5 0x278c0f1425784ae 0x16ee52681e28b67 0x78a2f6ca2503c5) (w 0x2b240f145f3946a 0x17de58a81e28beb 0x262a2e7c5cf03c5 0x28b40f145f98bae))))) (q (q (q (q (w 0x17fe33d81e28bf7 0x78a30bcb7903c5 0x30340f146199816 0x187659681e28c37) (w 0x78a30fcbe103c5 0x2dcc0f14621986a 0x18f657381e28c57 0x78a320ccab03c5)) (q (w 0x32e40f1466f9502 0x19d665981e28ce3 0x78a33bca1903c5 0x325c0f1467b90da) (w 0x1a2665881e28cff 0x78a345cc3103c5 0x17f40f1468f911e 0x1b2e69e81e28bfb))) (q (q (w 0x78a367ca0d03c5 0x35040f144398872 0x91612281e28dab 0x78a221c44303c5) (w 0xf8c0f146ed9642 0x1bce2eb88f487c7 0x78a37aca1303c5 0x24b40f147259556)) (q (w 0x1ca64f581e28e4f 0x78a352c6a503c5 0x2e5c0f147399342 0x1d5e4a981e28e8f) (w 0x78a3adc8d103c5 0x25540f1476f9a3e 0x1e3e51c81e28f03 0x78a105c20b03c5)))) (q (q (q (w 0x175c1ba4285850a 0x78e23481e286eb 0x1572234c5d70b41 0x12642de455d8bae) (w 0x30ac5da45a18c52 0x16f61b987f90036 0x175e2ab8b890afd 0x289a3c8c9cf116d)) (q (w 0xbac4ac40398072 0x1c233807d0296 0x301c02084a68f2b 0x15407c812a894f) (w 0xfcc5d440f9978a 0x2a4c3cc8a670f3b 0xb7465087450682 0x182c11e827304ee))) (q (q (w 0x7fc682479f8dd2 0x2ae00380aa8f57 0x1482225c0070895 0x1c2c64521800e) (w 0x16b600385ac8b1b 0x1c820c1c0070305 0x1c1794721800e 0x1ebe003894c85e7)) (q (w 0x1e8a3b8c0070ee1 0x1c3bd47a3800e 0x1ec600387b68ef7 0xe2a064c0070191) (w 0x1c0c0438b800e 0x1ede00388fc8303 0xbea21dc0070875 0x1c1e442fb800e))))))) (q (q (q (q (q (q (w 0x111e00384468793 0x11123dcc00713b1 0x1c1e54445800e 0xf1600383c48797) (w 0x239a175c00705d5 0x1c1c647c1800e 0x1f3e0038802871b 0x19ea3ecc007100d)) (q (w 0x1c347467b800e 0x1f7e0038d068d1f 0xbba3f3c0071181 0x1c12242ef800e) (w 0x260038008848b 0x31a23f5c0071479 0x1c0a347ef800e 0x1d60038074828f))) (q (q (w 0x5fa0e8c00703a1 0x1c52c417f800e 0xa5600382948fe7 0x45a154c0070551) (w 0x1c23f4117800e 0x1136003844c88ff 0x3ca237c00708dd 0x1c60a40f3800e)) (q (w 0xa3c1188158800f 0xa7c13c41598026 0x6dc175429f84ee 0x3da0dbcc5302fe) (w 0x26439542eb8842 0x1fee1fc81148fef 0x6618d831d0031 0x200600880450415)))) (q (q (q (w 0xf2a401c35f1599 0xdec44a48058b56 0x22541bf8d32900f 0x1d5a406c807115e) (w 0xb24474480f84c6 0x2004022861d0b9a 0x1904179867a8c3b 0x19ee38386418722)) (q (w 0x204e022854b131a 0x19644c682cf07f5 0x17d430e86531026 0x17d600880450132) (w 0x204e3f381c90f45 0x205e4878b3314d1 0xa162af824d0509 0x84c1268421196d))) (q (q (w 0x2a4c39389389033 0x7fc3d087ab121e 0x17d44a08ad70c9a 0x21e449888950e5e) (w 0x17d6463880d1076 0x1e0240dc7a11525 0x231c406883b0022 0x193456b881a903f)) (q (w 0x131c1f7881f1282 0x13d444a84a1020e 0x231c36f880d1076 0x166c40744c783de) (w 0x1eac4b5890f0c42 0x22544a08ad70c9a 0x203e49c850910f2 0x203441d81030965))))) (q (q (q (q (w 0x19a414d82c6903f 0x1545c5879f05ba 0x251414f804f0092 0x231c11e881f0712) (w 0x2fd40e9821b1776 0x247c47b881106fe 0x182c6a289410da6 0x203441d893109ea)) (q (w 0x21e440388af112a 0x207e1198cb68f3f 0x57c54180270031 0x22bc3cf83590606) (w 0x330c2904019900e 0x243c0f7815f8c52 0x180c2ce8d5d0b86 0xd6400c89410c9a))) (q (q (w 0x22bc49888950f3e 0xdfc5fa4019900e 0x6444a88190f3f 0x24e241fc807115e) (w 0x142419a8945098e 0x6449886b50a26 0x20fc40388af0632 0x185401180f890a7)) (q (w 0x16ec4e2890f17ea 0x23dc2638939101e 0x24c427a8895123e 0x22bc406883b10f2) (w 0x641c188c7100e 0x98c0514023907e 0x1eac40d890f0c42 0x250456b864d03fe)))) (q (q (q (w 0x24c444a86b90da6 0x21e400c880d1076 0x2512263c807115e 0x131c19a85f50046) (w 0x641c188c710a6 0x20fc40388af0632 0x20fc1c288e88047 0x2c45ea44c78046)) (q (w 0x19340ff8c070f42 0x2644369894115ae 0x23dc46386df098e 0x24c427a8895123e) (w 0x203441d883f10f2 0x8c1198807115e 0x131c12c879e898f 0x201c45788950046))) (q (q (w 0x270449c40238032 0x2b842e885bb079a 0x6419780450022 0x201c45789310662) (w 0x5cc07e44c78046 0x206c38f8965172a 0x293c6038bbd185e 0x250456b864d03fe)) (q (w 0x225448f88f71022 0x10437d86df10f2 0x641ac85f5128a 0x8c1a688c70662) (w 0x203441d893109ea 0x3c207ec807115e 0xc4691870d12ba 0x131c2a58c71131a)))))) (q (q (q (q (q (w 0x2b8433786530ba2 0xcc407e80450022 0x64011832d065e 0x664068807115e) (w 0x225400c837711b9 0x8e1b082888033 0x338a07ec01b1261 0x2c8c41d41738c52)) (q (w 0x60449840fd81fa 0x6446e82f5052a 0x56c1188bf5115e 0x216a196c01901fa) (w 0x205a198c32d06fa 0x14fc290809b0fde 0x2a0c49883851282 0x22bc10e831906b2))) (q (q (w 0x64196885b0662 0x2aa07ec0fd11ba 0x204a174c2f705d2 0xc146ca432d86b6) (w 0x14fc37d87170c86 0xbf41be88af1262 0xcc600c837911ba 0x1045ca8091067d)) (q (w 0xcc441d8aa719b2 0x1a2c4a08a4f0586 0x24c429f801911ee 0xdf445786d90df6) (w 0x8dc3cb8bd28663 0xf4c25387a9067f 0x1ab402084bd0586 0x265c46344c7896e)))) (q (q (q (w 0x162c3698bbb0c5e 0x1ab42638941175e 0x12f402084b708ae 0x204441d8aa719b2) (w 0x6414c891f11ee 0x3f443c860b0a7e 0x1c5c32183051b2a 0x14fc37d86d90662)) (q (w 0xbf41be88af1262 0x3f600c837911ba 0x237407e83891289 0x2fd445740fd86f2) (w 0x24c41188295000e 0x6407e88dd10b6 0xcc6498883b0036 0x216c00c82311b1d))) (q (q (w 0x2d6a00cc33101fa 0x3f64d88a450806 0x160a06bc0d70b15 0x1782198c4830a72) (w 0x2fb2201c47308ee 0x245c27684838a6a 0x13f627e8bf28beb 0x1e2310c3031005)) (q (w 0xe2446a479f9232 0x1e7e3cf892b06e6 0x200e27685350af9 0x11c42be8535122d) (w 0x18144f2480788ea 0x13f2302c47308e2 0x1e449544fd8c2a 0x14241fc80a2901b))))) (q (q (q (q (w 0x5400687b4901f 0x71c00c4811802e 0x1cc63988018838f 0x62399c7330031) (w 0x71400c45858b0a 0x7060e08018838b 0x62396c72d0031 0x123c00c45438a86)) (q (w 0x15a62b48018891f 0x622b2c5650031 0x15b400c45678ace 0x15ae2b580188adb) (w 0x622c3c5870031 0x125c00c4495892a 0x126e24d8018892f 0x62282c5050031))) (q (q (w 0x140400c44ff89fe 0x7360e680188a03 0x622a0c5410031 0x6ec00c45638ac6) (w 0x6e60dc80188377 0x620dac1b50031 0x72c00c41cf839e 0x16662cc80188397)) (q (w 0x622c7c58f0031 0x165400c45938b26 0x16462c880188b2b 0x151a00cc5970031) (w 0x15dc2ba45478aee 0x15c62bb85708aeb 0x12722b9c5770ae5 0x15dc2a2449d8aee)))) (q (q (q (w 0x14362bb850c8a8b 0x2caa2bbc5770e69 0x27408b45978c4a 0x13be24684ee822f) (w 0x188239ac5030ff5 0x26c03a46218c52 0x26e27c836880eb 0x62a0bac6e502e9)) (q (w 0x1e8c2f8418b8c1a 0x7461d281d086d3 0x1872003c3a5000d 0x1bac0ce44f98022) (w 0x17c6374899e833b 0x1662059c19f0165 0x1a6a30ec505039a 0x1ba605582f30b4e))) (q (q (w 0x1bae23a84730921 0x11c43fdc60f13c9 0x20ca409c4f108e6 0x2eec1a888d50036) (w 0x54a40bc317066a 0x125434e483b8ad2 0x214e24d87a2907f 0x180c2ce86db0805)) (q (w 0x217e10d87b490b7 0x24aa436cb631255 0x23436c86dd1076 0x10cc21780950126) (w 0x11c427e483b886a 0x1674201487988e6 0x21f62b4880c8807 0x22365b1872d1255)))))))) (q (q (q (q (q (q (q (w 0x1022447c6030805 0x1cb44064895879a 0x3b43da4899900e 0xd4408d867d0e8e) (w 0x235400d88330a02 0x24ac0a988bf0e62 0x1b6c36e86df1076 0x201c44c86d70db2)) (q (w 0x24c046879f114e 0x10d4219842f012a 0x13b444646d7922e 0x125a36bc9170dae) (w 0x2ac517842b1006 0x11d423886ed0232 0x1bb628183f9122e 0x2ac51784970855))) (q (q (w 0x17d4398c5030ad6 0x11433b82d70dda 0x1bb61d183f90b76 0x246a3a3c4dd190d) (w 0x11d423986ed0922 0x1bac48b4491922e 0x6c39388d48dd7 0x1bac0a98265122e)) (q (w 0x10bc21984911066 0x10d404680950126 0x1b7c03c46ed90da 0xf241f188108f6b) (w 0x15a426584a90956 0x13fc3da892b0bfe 0x91412688bf0bea 0x54c28483f90b76)))) (q (q (q (w 0x254049808d0dd6 0xe8c21a8433085e 0x1244419801b11aa 0xf8e3768871122e) (w 0x114205822515c1 0xf8c3cf88a70da6 0x17fe117885e8923 0x17fc375c0110ba1)) (q (w 0x14042b483cd0cfa 0x20cc28982af0812 0x1ed443c85f51256 0x11423984710dbe) (w 0x229c369891709e2 0x124443886150f3e 0x2b82157c3e3120e 0x1e7c453867d8da6))) (q (q (w 0x11cc23888948ddb 0x21c430a891709e2 0x12461f189070922 0x12b4368870710d9) (w 0x28c42e586591022 0x4437685ff0922 0xabc45f83cf062e 0xf8c3cf88a70da6)) (q (w 0x204c48b42af808a 0x13fc24a842287c7 0x13fc211449187f2 0x11d414984ad87f2) (w 0x201c24a8263122e 0x13b424881528527 0x254049808d09ba 0x245c21a8433085e))))) (q (q (q (q (w 0xc8c0d9449184c6 0xb3c40887b1091a 0x22fc04c83f90ce2 0x1b7436f892b02a6) (w 0x254049808d0db2 0x1b5c21a8433085e 0x60c2c7432384c6 0x204c48384ff0b32)) (q (w 0x169c49586fb1a6a 0x118c349869d0132 0x248c36b891708c2 0x93c48d4183855e) (w 0x11cc21583f90dbb 0x1b72376c91708ea 0xf9c66d86ed09fe 0x245c23a84730306))) (q (q (w 0xf8c4834183855e 0x248c403818304c6 0x27944834183855e 0x11cc238860104c6) (w 0xf9e1578923122e 0x183c1e98d4b0b81 0xc8c49589070132 0x1b5c48b86a10db2)) (q (w 0xf9c0c182af1246 0xabc1f189228647 0xf8c149890687c7 0x12520c1c1830646) (w 0x60e0c189170906 0x11c40c187fb120d 0xabc491891708e6 0x1a742b587ae8307)))) (q (q (q (w 0x118c2c785990d26 0x12442158cdb08c2 0x241c1fc8263092a 0x137427684f102a6) (w 0x24c046818309ae 0x10d4219842f012a 0x54e15786d7122e 0x1bdc26586bb102d)) (q (w 0x13fc3cf88a7122e 0x4c424a80188307 0x60c27f84cd0dae 0x248c30884028263) (w 0x12ac3ef85ff10e2 0x1e449586ef0996 0x54c3cf88a70db6 0x17fc447892280f3))) (q (q (w 0x13fc03c81308307 0x229c36d818280f3 0x54a098c1530f3e 0x1b4c40b418390b6) (w 0x234098818317ba 0x10cc21780950126 0x1e7c4538917086a 0x6208ec4ff023a)) (q (w 0x179a098c497039e 0x11cc149c60b047a 0xabe0a986db08ee 0x1b5c09887a31019) (w 0x4c627f81530db6 0x22c191c3791365 0x6c419879f114e 0x15242c743e3922e)))))) (q (q (q (q (q (w 0x2f6c2e883e10826 0x61c075831b0b56 0x189c4d482890592 0x13fc36b86d3044a) (w 0xd74035811d00f2 0x245c00d883310e2 0x24ac0a9879f114e 0xa4c09888d507c6)) (q (w 0x47445f818317ba 0x24c046847708e6 0x10d4219842f012a 0x21c203cc1530db6) (w 0x4cc45f81a117a2 0x6c4198501132a 0x18145ee803508ee 0x245c03c890709e2))) (q (q (w 0x25421784330126 0x1e7c4538435011a 0x323c4dd411d82a6 0x1e7c453847708e6) (w 0x13c43028bdd0c12 0x24c48b81530db6 0x23404a842f0866 0x14044ca408d886a)) (q (w 0x21e41578833117e 0x47446a808d10e2 0x54c03c8907006a 0x1e60a986db10fa) (w 0x245c03c87471235 0x54c36d847308ea 0x8944db40798bea 0x209400d8884811b)))) (q (q (q (w 0x24c00d8b288127 0x1894624409581d6 0x3bc11887fc823b 0x3ac04a809301ce) (w 0x4ce28f84408263 0x3ec05a8a970695 0x54e027812b025e 0x2a941618a4f094d)) (q (w 0x1e430884f50a6a 0x129422c82b48307 0x221c3f484b9198a 0x16420d0c0790c22) (w 0x1dc29042898ace 0x1792079c0f30527 0x1ce2157c6af0672 0x29f41fd431b84a6))) (q (q (w 0x34721a5c76f04a6 0x123c2cc43e387c2 0x100e2b5859487cf 0x1d12217c07914cd) (w 0x1e43d2443380f2 0x110603c8b24886b 0x25a22cc0790ea1 0x1e43a9409780f2)) (q (w 0x11ce03c874888e3 0x1ea223ac0791585 0x1e43a1447780f2 0x10de03c84368907) (w 0x162a248c07917bd 0x1e44d344a780f2 0x162e03c8bd48a3f 0x1d922f3c079177d))))) (q (q (q (q (w 0x1e44b445f580f2 0x181603c8cec8bff 0x328236bc0791a25 0x1e459846dd80f2) (w 0x1ce603c8c188ddb 0x34b23a1c0791909 0x1e4014474580f2 0x14e03c80528053)) (q (w 0x25922f8c0790be1 0x1e43d6474780f2 0xad603c82b48e93 0x2dba202c0790809) (w 0x1e4059475180f2 0x3e603c80f88167 0x35a263c079098d 0x1e4c21a407980f2))) (q (q (w 0x144c3fb40d787ba 0x3e2bc800e87bb 0x1ccc0e781bb0dd1 0x22d4369854a8dd3) (w 0x166428b81651a4e 0x238c39984950032 0x10ac57f8cda8ea7 0xfe437484ad0b32)) (q (w 0x1d9624a826309fe 0xa223cfc1c70719 0x5c5178a5f0372 0x19d421583e104ae) (w 0x14241fc84ad0b76 0x98c28284950ce2 0x3c3a9893684af 0xa2624a8263008a)))) (q (q (q (w 0xa223a9c0670715 0x141447181cd0e66 0x133412d87308513 0x141408d85bb07f2) (w 0x323212bc2570e63 0x1e961bb837306f2 0x1ea6385870d00e5 0xddc455868b1121)) (q (w 0x198c33b47ad86e6 0x1eb46be47b1925e 0x1ed646c82650c16 0x19b23efcb0b1155) (w 0xf3c18d47cd8f9a 0x1fde0e785208637 0x196403947fb98a6 0x1f3c34d48038ca6))) (q (q (w 0x20360348282900f 0x1ca408c629107d 0x1652409c65d0caa 0x1f8a40bc1c70a82) (w 0xd6c07280ed138a 0xb74170842e9067 0x62c1728ae903fa 0x11a241dc23d00aa)) (q (w 0x2a241c485210936 0x2c2c54f829110ae 0xb6c448865b0572 0x62c172883b03de) (w 0x182c4778833106e 0x2c3c455890b047a 0x20cc52a883688d3 0x11a41a0830b1156))))))) (q (q (q (q (q (q (w 0x11a6485823d0db6 0xc4c35980d50681 0x24dc37d86650dae 0x2ef42e0850f059e) (w 0xbf434a86431026 0x181c62886631122 0x8f430586db1012 0x167413283fd1216)) (q (w 0x10aa06ac4691266 0xdcc3ef4469892a 0x12a464f47df89b2 0x230c36c8c81125e) (w 0x20dc1c48bbb126e 0x158c2c7483f81d6 0x281427d892f092a 0x367242dc4d709d2))) (q (q (w 0x21b646c885f9616 0x230c438c6e5156d 0x21e61c489370706 0x21f60dd81cf0155) (w 0x21b2446c7710d31 0x2bbc568486d90f2 0x15342b28563126e 0xe243ef88d890f3)) (q (w 0x1f7e1c488d91b3a 0x22320dbc35b036d 0x148438e849b0cc6 0x198c4e5488f870e) (w 0x223c38e819f09f6 0x2fc290489585fa 0xd6410e8c53057e 0x223c29d8894817f)))) (q (q (q (w 0x1b9432188958df6 0x1f7c49b83831186 0x217c46c81b7106e 0x225244ccb0b10ae) (w 0x20dc1c188c30dca 0x24dc42f88d9036e 0x1b9658588570fbe 0x24bc44ac4ff0b1d)) (q (w 0x4a44858107092a 0x14ec0ae885b14c2 0x24dc37d87170a52 0x1fec29d82ca82bb) (w 0x204c0ae887506b2 0x2c2c42b88990dca 0xe0c46181b7106e 0x1f7c49b885f11b2))) (q (q (w 0xfe452f415d90da 0xbe414041b78a12 0x8741a782530842 0x152623085488dcb) (w 0x13623efc37711b1 0x2b42f844d982ba 0x136626c88d88be3 0x5744488d451265)) (q (w 0xdfc00488568ff7 0x574448800986b2 0x216e0ae88910fbe 0x7bc40f485f90ea) (w 0x167436d8a290bc6 0x15ac00c45e38c06 0x1fec42f41bb8376 0xdfc23788568ff7))))) (q (q (q (q (w 0x217e1838520903f 0x1c7456882391929 0x21b637d86d9067a 0x21b244ccb550a3d) (w 0x30bc38b86af1422 0x21d46be81ff18a2 0x207c1a683591186 0x1bec499864d11de)) (q (w 0x22443fd8389126e 0x57444887df02ba 0x205a3fdc7ad0fbf 0x1254007807310f2) (w 0x11400886d30a96 0xcbc57048798fbe 0x443698879114f 0x1fec46c881f008a))) (q (q (w 0x574448837f10ae 0x1b4c45348798fbe 0x236440f80450022 0x1f7c0ae88910ff6) (w 0x1c745af87b0914f 0x1b6437d8879114e 0x1f7c0228011126e 0x4461d87288f63)) (q (w 0x1ca43cc0990c7a 0x152c43c86530cf6 0x19ee3ef80450da6 0x200c27c80cd0715) (w 0x26433d83fb059e 0x1fec46c87b10c7a 0xb3e3ef80110da6 0x22443d6800911b1)))) (q (q (q (w 0x263ef82cf02ba 0x1a6a167c56507b9 0x14842ae883f0936 0x190c40187170a52) (w 0xdfc42b8c2b0ade 0x1bec38c815d1122 0x1b4c56d84d90012 0xeac40f44f98fbe)) (q (w 0x136427c815d1122 0x15761a6881e89f3 0x18f626c815d1122 0x242c34e84990a41) (w 0x200c139818b05b6 0x8f44198d23106e 0x8bc3f1863d1186 0x57427c81ef0436))) (q (q (w 0x216c43a860b0fbe 0x20da0c5c4d90012 0x354497883309ce 0x2442d8875047a) (w 0x62c311890b09b2 0x14a42ca40098fbe 0x242ae88c281ab 0x260ae889109b2)) (q (w 0x13640048389126d 0x172c22d86928013 0x13662a180728317 0x139e1a689c51855) (w 0x31e227cc1c50155 0x44c3ad455d8c12 0x2c2c44841138dea 0x18f61bc837710ae)))))) (q (q (q (q (q (w 0x2cd233dc3a51579 0x14fc25e46f58da6 0x3ac3d6c8610eb7 0x1bd44a483d3126e) (w 0x226a37ac93709e2 0x24545b385eb06fe 0x45c3a046f58dea 0x10b23d8c1610236)) (q (w 0x32a3efc629092a 0x1c8c0bc82c5143e 0x4ec575898f0bc2 0x32e1f8859d07a6) (w 0x17861ac89c70349 0x71c391c73318a5 0x12f432685351136 0x238c1ac860f1aba))) (q (q (w 0x218437a88410036 0x1ccc61b47fb8eb6 0x27042948535038e 0x210400d88e3097a) (w 0x1eb63fd87ad0dea 0x193444d821d02bd 0x238c1ac853f198e 0x57e37a88410036)) (q (w 0x32dc0d282610499 0x26e410e82b90c52 0x238c321864d1136 0x331c29a87328ff7) (w 0x1bd4420801b11c6 0x6c0af88610ff6 0x21043d683d3122a 0xdac24a47fb8dea)))) (q (q (q (w 0xc0c2f186630d36 0x1bd4420801b11c6 0x226c4dc80be8bc7 0x178c47186430c9a) (w 0x1bd4420801b0c52 0x1eb41e989150ff6 0xee42fd87d8817f 0x178618183590bc2)) (q (w 0x238c2f0815f10c1 0x2fc37a88410036 0x1eb41e987fb122a 0x57e5e680b2817f) (w 0xd6405f89931291 0x1bd4420801b11c6 0x24dc37a884109ea 0x17861128ada817f))) (q (q (w 0x2fe4718383017d 0x21042f1c01b126d 0x24da05fc0bf0dea 0x11fc0d288b502ca) (w 0xaa22fdc23111c6 0x16bc34b42a98caa 0x70428285988b5f 0x11407a46f5892a)) (q (w 0x3b45a187c88f5b 0x8145a847d981ca 0x53c3ca87c88ff7 0x1e560a88d270462) (w 0x1e541d2816b0bf5 0x117c06780aa82d7 0x11ec01382bf051a 0x53c0a587c9005e))))) (q (q (q (q (w 0x117e118808102da 0x349c0a8829308fd 0x5ac17d829508be 0x1f2403e82a882d7) (w 0x5ac21f84490326 0x2b6413f416b8462 0xd7c03289d50466 0x14941ec87468327)) (q (w 0x2ef438b86a70b82 0xc440ef427f8586 0x77e39f873903ea 0xa4e1ed84bb0a49) (w 0x77c0ee82350679 0x9fc32584350e8e 0x8d439d41dd8586 0x316c6aa833d01fe))) (q (q (w 0x6964e281a483bf 0x10cc21787990f39 0x276a154c1070206 0x5ac43042018402) (w 0x212a217c37d08fa 0x113222fc01b160e 0x212c22f847b8fee 0xa7c173445f8036)) (q (w 0x35cc208447d84f2 0xfd43cc87cc88ff 0x1a7c35487010986 0x12ee2a984e116be) (w 0x11fa2fdc0b70af9 0x3dc30084bb1952 0x15f4119866307de 0x1aa426185df090a)))) (q (q (q (w 0x42c50d833d058a 0x335c34f870112a2 0x2d7c3818921097e 0x11fe2a986df09c2) (w 0x14c02b8003048d 0x1d2c3bb84550822 0x116404b819d0e86 0x1214300857d08fe)) (q (w 0xb141f785df01ee 0x198c19e84c30466 0x42435487030e02 0x2d7c34f8a1b0216) (w 0x1b7c4908cd712a2 0x32042a984e1097e 0x15e4d98b708007 0x15fa084c0450b99))) (q (q (w 0xd64411410b8bf6 0x10d20cec9ab1056 0x442542478f32 0x115624a86928003) (w 0xfec36286b50141 0x196c3498495091e 0x348222cc0450022 0x11407b80a111d2)) (q (w 0x211425f845888ff 0x198c583800306f6 0x217222cc4510006 0x1c0462144859542) (w 0x292c22c84848977 0x1b7c12444598616 0x148222cc459090b 0xdec42282f50326))))))))) (q (q (q (q (q (q (q (q (w 0x64e22c884308a2 0xe94399844d1095 0xc1ad81cd08b3 0x22a261c193108e) (w 0x22a2efc125153e 0xd7442184c10d16 0x212c1bb88450bbe 0x64c42381250986)) (q (w 0x130618887468327 0x223a261c13510ad 0x212c37d86430e66 0x120c2ac84c48bf7) (w 0x170c50886ad0b3e 0x15661898ca4898b 0x2ef426282050e7e 0x13a408386df0c22))) (q (q (w 0xecc02781b08d3f 0x2a0c421812b0252 0x6c64258319020e 0x1a7c421835918dd) (w 0x1e243b581b110ba 0xb2c1c087850f0e 0xc36f82990bf6 0xca427487e1109a)) (q (w 0x6c60c988211096 0x210c1ac845f10ad 0x7fc40d43b39042 0xc32683b30c22) (w 0x21140c988211096 0xb842fa43b38362 0x64c549882088bf 0xb842fa812c8d3f)))) (q (q (q (w 0x1a9e686805505ba 0x9ea380cc2718c9 0x1c0436e812d08be 0x1f8442680030d3e) (w 0x213c2ad84e9020e 0xcea34fc1931042 0x1652133c12b04ce 0x1ccc24a87018dd2)) (q (w 0x1a7c42886010c16 0x15342ad82670d4e 0x13a43f08003109e 0x210c0d888450986) (w 0xc641d9885d1506 0x212c0c98821020e 0x6c42b41b190ae 0x6c60c988210362))) (q (q (w 0x41c094818f08b1 0x13a400183591096 0x208442b801b1096 0x7fc34f42678326) (w 0x64c41088570036 0x217413388430c22 0x13121d9c1b10da6 0x1e143c3873f0ab2)) (q (w 0x17ec1658bbd0702 0x184460383b3108a 0x217400d82671086 0xca40d886d310ae) (w 0x1f8442680030dbe 0x64c410810709d2 0x6c447688468363 0x6c60c98821020e))))) (q (q (q (q (w 0x11ba133c4950b31 0xda20a0c7330282 0x164c2cc854d0936 0x50639981c70282) (w 0x16641b4c49b0a41 0x1b7c0a087330a16 0x50625f8003038e 0x50424a88710b29)) (q (w 0x50600181c70e66 0x16542c984950a15 0x176428487ac8767 0x116611986010cc6) (w 0x9362af824d101d 0x130e0e584970031 0x6e60e581b90155 0x102622b84530811))) (q (q (w 0x1dd2262c54d1a2d 0xdc446d405f80be 0x282404544e98706 0x24fc09284e9115a) (w 0x13a666e838311b6 0x13a4456838313dd 0x156624d80ce89d3 0x211a274c39909d1)) (q (w 0x27cc045455b821a 0x56c1b8805d116a 0x1741b9855a80bb 0xe541cb80ab00ca) (w 0x46c4ef81250732 0x2fa02ec3570dee 0xc5c5e8808b0732 0x2aa202ec12500ba)))) (q (q (q (w 0xd426b850119ca 0x45c46c87b1028a 0x238c12980ab00ca 0xe641ca820d072e) (w 0xd5c44f8919063e 0x17437b811b0706 0x277c1c1805d196a 0x13a41ab86f70236)) (q (w 0x45e0e5814480bb 0x11a20a2c60309a5 0x215a0e5c06b0a0a 0x28bc08b435795f2) (w 0x45e1a482d50156 0xd26300860b0415 0x5ca1b8c3fb02ad 0x18a40e5417385f2))) (q (q (w 0x1d624c80748397 0x2c12234c0ed0f85 0x39423444d3879a 0x4c41bc884488d3) (w 0x141408b4131910a 0x2244098888089d3 0x9361ff824c8263 0x9642af8263101d)) (q (w 0x4c623c81308bb3 0x16522fdc72d0bed 0x1a7e397839110fa 0x1042190c32112ad) (w 0x2042353c45708a6 0x3ac42247038e66 0x1d2e30a8bac8e87 0x30a2098c3830261)))))) (q (q (q (q (q (w 0xcac0f98d430b4a 0x1c7444d41f39232 0x1dd629e8b9e8b4b 0x1894008899710c5) (w 0x276c0f785d50c02 0x190c09888830dbe 0x191444b862f0c62 0x15a4429869e8eef)) (q (w 0x23430588628d3f 0x1b4c30085d50e52 0x23450a4795912e 0x265c00887288f3b) (w 0x1b4c3ca879d10c6 0x190c36f87771102 0x18bc31881311106 0x222a3cac645112e))) (q (q (w 0x2340f1479d8556 0x7bc4be408d8da6 0x23444089db0e2a 0x220c44b86430816) (w 0x1d94264408d8262 0x221c3f484bd098e 0x16d409888830dbe 0x24c39988930c22)) (q (w 0x13fc2cc440b824a 0x71c0d084c9092a 0x102c294853f108a 0x16d409280930e66) (w 0x6864498611180e 0x60c5aa83110b15 0x60e3088c070dbe 0x2ac408381630cc1)))) (q (q (q (w 0x1b7c25381830342 0x220c3ba84350f32 0x58e3f488870262 0x16c4ed819f0701) (w 0x356429a83db0b7e 0x220c21b87890036 0x221c25381630262 0x1c0c3ce41838eea)) (q (w 0x218c25389b90306 0x6c321888702c6 0x58e3ba81250126 0x2e142ca848f165d) (w 0x14fc3998845038e 0x35642a6849f0a52 0x1b7c38d84b9097a 0x49404981311106))) (q (q (w 0x224c294869e8307 0x49404989bf097a 0xf340c1889b1ab2 0x18b437e862f0f2a) (w 0x60c02081628307 0xdcc1c4888482c7 0x7341ad87e68307 0xc4c2f484b88817)) (q (w 0x1d0a2f4c6b10622 0x2204205888506f2 0x226c0b188250306 0x218c04c85fc8307) (w 0x220c11982350482 0x222c39f833d0262 0xf6c35884a51126 0x275c21a84a707a6))))) (q (q (q (q (w 0x1043ba8d591552 0x220c36f88870fd2 0x60c29a889b0262 0x1ccc0e683b88307) (w 0x26e42648d590817 0x22c442882506be 0x221c3ba84a70b6a 0x1a7e0c181630082)) (q (w 0x1a7c31082330679 0x1fa421a85e9104a 0x129c2da808b110a 0x1b7c02088870eea) (w 0x60c0b181311106 0x2aa425281dc8bd3 0x10444387e90a6a 0x220c36f8611180e))) (q (q (w 0x2c5c00c469f8262 0x1c0e36f84950a0a 0x132455784a50569 0x1ccc0e687031116) (w 0x218c3088c070d3e 0x16d404588850bd2 0x1bec0208775094e 0x220c44387e90306)) (q (w 0x60e0b188250262 0x22022f4c3131851 0x1c7234fc5cb0da6 0x1bf409888830dbe) (w 0x265a381c1830c5e 0xc2238dc6df0c16 0x1a5406682c90f46 0x1cb404c88010022)))) (q (q (q (w 0x334381889a819b 0x1c6c32288970c86 0x60c318862f10c6 0x1a7a066c1311106) (w 0x3346ac83cd0eee 0x218c38d80450022 0x18c432181311106 0x60c32288970c5e)) (q (w 0x60c322808d019b 0x18942b78468811b 0x221422585a488d3 0x234234888106e6) (w 0x220c36f80cd0c4a 0x58c41286430262 0x191444b862f0dfa 0x7bc3a5408d8306))) (q (q (w 0x19dc119888b15ca 0x44284804501ea 0x120c38e86630cca 0x225c3c386d301de) (w 0xca444981a10702 0x226c1b186fb0282 0x6c399838908de 0x10444388250126)) (q (w 0x211429a853d0a52 0x218c36f8cc70a7e 0x33604681311106 0x331c29f884501d6) (w 0x158c5974163811a 0x14042cc8593091e 0xe2444d81411126 0x58c44084790e66))))))) (q (q (q (q (q (q (w 0x3340e085290c5a 0x331c29a853f108a 0x50604681311106 0xc2c5508b0f03e5) (w 0x1040a084350fd2 0x1bec663853d110e 0x234098888310c6 0x58e07588808283)) (q (w 0x14fc42280cd0282 0x21120a0c08d198e 0xe2423c416382c6 0x3340a0889b02c6) (w 0x3360468cc70a7e 0x14fc2c981c11089 0x24c2808cc70a52 0x1cb404685690712))) (q (q (w 0x1bd402b84c88283 0x14a429f89c1108a 0x2344428093198e 0x224c39680cd04ca) (w 0x1cb458640578282 0x58e06680570606 0x275c29481050765 0x4c44418163104a)) (q (w 0x5060a088930e5a 0x15c0a0839110f9 0x50629f82ca80af 0x16520b1c1c7108a) (w 0x60e568854d06d2 0x220c36f82cb0a52 0x2340b187330262 0x2dc2098c0571136)))) (q (q (q (w 0x24c00d808b0646 0x15c44d8131110a 0x2341b580cd04ca 0x2366b382b480af) (w 0x15a049c6ad094a 0x1ccc44240cd89e2 0x58e0c685708263 0x11d20d0c0450dd5)) (q (w 0x7ce16187170c96 0x1cfc36b804b0819 0x2d4c19e83f70622 0x10d416286690f32) (w 0xc5ab85510e3a 0x12e27b860f0dbe 0x162a162c4ed00ad 0x2092191c521015a))) (q (q (w 0x224402b84f501d6 0x6c045436b9102 0x32606480188117 0x40c0ba855702f5) (w 0x5ee261877a82eb 0x2dc442280951121 0x5ea225c3a506f2 0x1a520bdc72d0ad2)) (q (w 0x1e5a234c9b90c52 0x1b7c5ad83f303be 0x5d60cb817483bf 0x4c20cbc1650de9) (w 0xb1444841318896 0x65c1b541318262 0xb1402b84f5104a 0xd6c22641978896))))) (q (q (q (q (w 0x65c422837d1102 0x15c27a8825039a 0x22442258885058a 0x33444840578262) (w 0xc8202bc0571116 0xc45640cd8dee 0x15342ca4131913a 0x24bc00188c2832f)) (q (w 0xc860018838858b 0x35621b5c1b509f1 0x1f1c0f78cc709a6 0x3072225c4ed0a6a) (w 0x128c3a3416382c6 0x12d2237c4b5094a 0x6ac23844c38a56 0x74c4af41998332))) (q (q (w 0x98c25641ab88ea 0x172451483cd08e3 0x125423844ad892a 0x2e605c875088e3) (w 0x14d45a6821104fd 0x270c018842884ff 0x132617e80568853 0x22ac269c01b104d)) (q (w 0x301c04984b489f3 0x24e30984f307a6 0x110a295c5431695 0x15a1a5c34b04a6) (w 0x2a2c02b4443895e 0x8dc3cd8bd2895f 0x44401c875f0b46 0x14d45fb81f28223)))) (q (q (q (w 0x1d4c3d845718db2 0x1af41aa838f0b17 0x183c45245a38d6a 0x6e400c45a59162) (w 0x13e628284f88c27 0x227a05bc0b7081d 0x11142a2440f86ee 0x27dc0c3462d8876)) (q (w 0x1a7e11080568c63 0x1b5e41c801b125d 0x2452375c55f0795 0x1c0e49f89490b76) (w 0x24ec1fc809901ed 0x185430088011222 0x1d2e4ba80568e87 0x116637d84590e39))) (q (q (w 0xf1a3afc01b1079 0x1dde00b800d002a 0x42210cc21900ad 0x15bc07287290fe6) (w 0x159c17947958da6 0x1ccc374869d0b2a 0x187624a861c8f37 0x137e08384df0255)) (q (w 0x242c022880f125d 0x8f430a82330c02 0x216455b88168f3b 0x26f429f8733092a) (w 0x190c329871713e2 0xc1c34b47a38df6 0x3dc29084130f5b 0x1fcc69189bd0af2)))))) (q (q (q (q (q (w 0x1e8c690856f0e52 0x1b7c284890d0a96 0x1b4c30887430e06 0x8cc3ce804512ea) (w 0x104e300823d0c2a 0x3d43d8c6630491 0x180402284130f87 0x18443a187030dbe)) (q (w 0x104e119823d0c2a 0x18543a184850e05 0x24ec1fc80f70cc6 0x8f420989850c22) (w 0x24ea209c2330c02 0x1f26308898507f2 0x184413489db1161 0x1f9e57a80f48f9b))) (q (q (w 0x180437d87cd008a 0x18443a187030dbe 0x104c119823d0c2a 0x14244ed88ac8f9b) (w 0x8f413484130f9a 0x104e57a80f684d3 0x1c0c37d86010f92 0x1f3630a86110e86)) (q (w 0x1c0c30084590f49 0x1b7c30887430f9a 0x116611e86150466 0x116446985bb11b5) (w 0x185436f82690f9a 0x2aa134c233047a 0x1f4408c8061106a 0x4542f6855f0b4e)))) (q (q (q (w 0x140c284880f01ee 0x261441e893b0f92 0x62030c6110c02 0x1ba430e81158a2e) (w 0x121222cc4950a0a 0xfec07b89150cc6 0x82c13484bf0c2a 0x8f402282330c02)) (q (w 0xc21788b4890b 0xbf432d869d092a 0x310400442fd8d16 0x1384001837b116a) (w 0x137c42045ed80ae 0x9a41368289126e 0x121402282330416 0x1f2a136c23d0c02))) (q (q (w 0x1acc25d866d0eb2 0x1bec36f83390e3a 0x153406a89d68513 0x8e42508289143a) (w 0x9a4308823d046a 0x12ee1bd88aa81ab 0x1ba413680d50012 0xbf402b85ed092a)) (q (w 0x8cc300820b04d2 0xe94242823d008a 0x1384001876681ab 0x82c13480d50e66) (w 0x8f402282330c02 0x25d41bb805681ab 0x354471867b116a 0x11411986010416))))) (q (q (q (q (w 0xfbc209426d847a 0x9b437d828915d6 0x180411a82390466 0x128411e86110dbe) (w 0x3543da826909ba 0xf74554872c81ab 0x128426e824f0a9a 0xfbc10586c704d2)) (q (w 0x180411e809901ee 0x3541328d7d0466 0x93e39786408417 0x2524132808b1af9) (w 0x9b630880d50416 0x165441e81051af9 0xc39984950c3a 0x14a44eb8d7c8513))) (q (q (w 0x9b446f86e90512 0x82c4a48003092a 0x184413480d5130a 0x35611e82650c02) (w 0x155c27b8abf08e5 0x9a629f84da8417 0x9b617d82950301 0x88631382210915)) (q (w 0x2a1a144c4950c25 0x30c02b42958db6 0xbee32d80568187 0xbf61ec8aed149d) (w 0x104e11783a314a5 0x19da115c22b00ad 0x2bec02b448584c6 0x62e32c818a89b7)))) (q (q (q (w 0x138621684ff0085 0x155e24a82630dd1 0x20aa2f6c3f90995 0x198c4fa46139996) (w 0x142405186770466 0xa84139464187f2 0x1abc525465b8546 0x9b402b466d8e36)) (q (w 0xb9233dc37304db 0x25c60146af85b6 0x14462888580812f 0x234a2c0c0091155) (w 0x1bd60b2884b0dea 0x1c0e24a86230d39 0xd6c38dc72300ad 0x3ac2a44723839a))) (q (q (w 0x187400c84230a2e 0x73439984950c46 0x1d0e4e289b48a93 0x128c53f876108e9) (w 0xefc1e185e48eb3 0x2bc05a82788787 0x10bc55e40af8dda 0xade15b8056816b)) (q (w 0x15a146c28d00ad 0x7402d41d183a2 0x763e38535152a 0x15a02dc5f10a41) (w 0xfbc3c04305860a 0x12439d442f8bb6 0xc4c1fa879709be 0x41c5498aeb0622)))))))) (q (q (q (q (q (q (q (w 0x137e02a829e87eb 0xfca2f8c83b0965 0x35d419d85e5020e 0x7f40f8873b0f2e) (w 0x12ca0f8c23d16a6 0x2c461380490552 0x19b42f881f104ee 0x7c636f823d0c16)) (q (w 0xaba0fec04f1791 0x292c25980fb1672 0x87610e8056855f 0x15a17cc2f900ad) (w 0x8b402b42f785ee 0x8a61148056845b 0x15a10bc21700ad 0x197402b421f843e))) (q (q (w 0x195632a80568be3 0x15a15fc2bf00ad 0x1ec02b42b98572 0x206040805680f7) (w 0xc2214bc299052d 0xa6404243098532 0xbd617a8056810b 0x15a147c28f00ad)) (q (w 0xa4402b407d80fa 0xbb617680568523 0x15a17fc2ff00ad 0x1dc02b42b38566) (w 0x19764f4805680ef 0x15a376c9e100ad 0xa6431f473b8ee2 0x1d8656e80568c7f)))) (q (q (q (w 0x15a0c0c18100ad 0x222402b4767920a 0x1e9660480568ee3 0x15a3e5cc4d00ad) (w 0xa6463847cd98a6 0x200614c8d228fd3 0x349232bc65700ad 0xf4402b48038532)) (q (w 0x8c6118805687a3 0x11e2352c6a500ad 0xa645b844798532 0x206e54f8056902f) (w 0x15a2f5c5eb00ad 0x2d1402b45978b2e 0x6560ca8056903f 0x15a0f3c29903cd))) (q (q (w 0x1a2c02b42998d12 0x1e00380568d13 0x15a21cc43900ad 0x2d0c02b468b8d96) (w 0x173e2e780568d97 0x15a174c2e900ad 0x47402b415982b2 0x3ce0798056823b)) (q (w 0x15a372c6e500ad 0x57402b45df8bbe 0x1f663ec805682bb 0x15a409c81300ad) (w 0x5ac02b4825911a 0x5ce0b9805682d7 0x15a02fc05f00ad 0x85c3f940578442))))) (q (q (q (q (w 0x1d7e3af88de8443 0x342dec5bd105d 0x67c2714833802a 0x1d7e3af893289c7) (w 0x22dc461801b1051 0x3ac66a87d6906b 0x8ac371483b8fc6 0x28fc3fe483f8796)) (q (w 0x1c945c0484586f2 0x772427c6110c06 0x2a9402085b70bd2 0x88c6638d59180e) (w 0x13b43c683bb108a 0x1f4442786df0a6e 0x140c53a880b107e 0x1f8c3eb883b0fb6))) (q (q (w 0x11141e383c901d6 0x10ee21d8447078a 0x1efa223cab50ba5 0x13c415a443b8876) (w 0x20ca29bc61107a6 0x2d445a47db802e 0x21fc41dc0bf1067 0x58e2248162907f)) (q (w 0xa1a422c499146d 0x6c48542878c62 0x8dc43346319062 0x217c0bf42418482) (w 0x406080866082ff 0x19861d2830b0f21 0x131a038c48f00e1 0x182c311894907b2)))) (q (q (q (w 0x13fc24a8471085a 0x245402386a3079a 0x4bc25b84bd127e 0x207429f898714c6) (w 0x2fc43f84f51206 0x5aa1ecc0b5116a 0x238c481881d03e2 0x110414f44c78036)) (q (w 0x4b630a8055025a 0x150c2a086711a4d 0x24541fa8c37127e 0x131c27a8903103a) (w 0x6c4718733038e 0x440228ae0853f 0x7f44a481ef0da6 0x5ac0aa812d0f56))) (q (q (w 0x131c27a8c671206 0x233414f86150802 0x238c399879f14f6 0x24dc1ec88610036) (w 0x2d445a80bf10fe 0x7f613f8936825b 0x184427d8903103a 0x22d409680bf10fe)) (q (w 0xd0213fc64d016a 0x1241358b530982 0x20745fe810317f6 0xa8410841039206) (w 0x1bf44f8893687b3 0x12d449b44418c92 0x113e38b844f0d52 0x130629c864f0b06)))))) (q (q (q (q (q (w 0xb8416e83d90205 0x3044239410389f6 0x11d446684fb103a 0xc441a042e19206) (w 0x1242888747020e 0x101468682710ea2 0xb84048823916a6 0x13ec05f887f103a)) (q (w 0x120c3de88cd14f6 0x1e7413840919206 0x15842028bd71946 0x13c6a9810701fe) (w 0x120c3de80910112 0x13ec481881d086a 0x29ec46684410206 0xddc47181a5069a))) (q (q (w 0x19d2044c0bf10fe 0x188c49f856f1346 0x190c15189150a9e 0x14b410881550afe) (w 0x110426081030112 0x6941a68a7b119a 0xddc471837f10c2 0x2fc43f827f1292)) (q (w 0x4b427d80b5116a 0x77c11e87fa8113 0x5ac43040918c22 0x24dc00d8b6911c6) (w 0x15fc28a8089025a 0x40e09684fb0a5a 0x184404981f50171 0x1d1c5f2853509f6)))) (q (q (q (w 0x319c29a8583169a 0x40c21a8793126e 0x2fc43f8903103a 0x2d445a812d09f6) (w 0x19b45dd88cc8173 0x18bc369822b0d12 0x1bf416187171292 0x21fc00d88e30a6a)) (q (w 0x22d40968089017e 0x113a044c937016a 0x13ec29c858308a6 0x22604480b9025a) (w 0x8ec1a683cf16d9 0x9e42ff8433119a 0x2fc43f8bcf0e7e 0x19ba05cc81d1206))) (q (q (w 0x349c4668653098e 0x21842a185410f3e 0x34340f780b90336 0x1ccc58f80550c2a) (w 0x2fc43f8b4d0da6 0x13d429480b5116a 0xbcc0b782db126e 0x40e04485e311c6)) (q (w 0x1e7c53d829f1199 0x41e05f887f0e66 0x336449f84ff0375 0x245424a810710c2) (w 0x22d439982f30206 0x24dc2f188e3016a 0x21841bf82fa8207 0x1ccc48a81070e06))))) (q (q (q (q (w 0x178c47180b5116a 0x1d12081c103126e 0x15409582dd01f2 0x1a2465e809681f3) (w 0x12dc35186ad01f2 0x6440cd8cd90172 0x238c0448903103a 0x15427a8b1f169a)) (q (w 0x2e605f887f0c2a 0x16a426380110d89 0x1e7c69388cd0ca6 0x2e443085430a82) (w 0x21fc49b81030802 0x2d445a80bf0da6 0x14a42f188e30e66 0x2b9401881a081f3))) (q (q (w 0x131c0088045065e 0x1e7c43f81a5119a 0x238c39980bf0da6 0x158c28541038036) (w 0x20ca096c5990b2a 0x40e43084010206 0x218408181071065 0x30da081c01b11c6)) (q (w 0x3e4044818f19b2 0x40c00d88e30e66 0x2e41be88b481f3 0x6c081853f01f2) (w 0x2b2c15a40b9926e 0x15429e8a05180e 0xa7c20083d30126 0x1e7c53d88cd126e)))) (q (q (q (w 0x25243088903103a 0x21fc2f188e30e66 0x30da07cc0b91076 0x207429f8cd90126) (w 0x1ccc4a4818f1206 0x20ec43f85e311c6 0x218449b80890172 0x77c3b240f981f2)) (q (w 0xe0c66c88cd127e 0x24c48a810710c2 0x14a449b84f5180e 0x1844481881d01f2) (w 0x178c47187331292 0x20cc05c883b10fe 0x3e60b588e28173 0x207407c864d03f9))) (q (q (w 0x218430884fb1206 0x2e404481a9033e 0x19d449f40f9907e 0x5542b7891507ea) (w 0x23340f88a7b0c86 0x331c40e890310fe 0x24dc29a81f10022 0x233427d8903103a)) (q (w 0x3e44a481a5069a 0x2d445a819f10c2 0x6a4471883b10fe 0x21840b580890172) (w 0x2e40d4819f11c6 0xdf444f40898112 0xaa464d877c816b 0x9cc01b804905ce))))))) (q (q (q (w 0xf0c61382770162 0x2c6305823d0dbe 0x105c00680150f71 0x58c3838ac7082a) (w 0x93c2fb86d50366 0x26439782630e4e 0xdec33d40b98a26 0x40e1c287ea81f3)) (q (w 0xdec081800710ad 0x1bec4ce410386fa 0x1e458088ea820f 0x10d418689190e3e) (w 0x15ca03cc91918ea 0x134426684a9070e 0x5ae16c81b882c7 0x210c1c18b0f1091))) (q (w 0xe1400e887c82df 0x7440c781031042 0x5be1bd816f04ca 0x1f5a0c8c38910c1) (w 0x66e4e280e501da 0x132407283050fad 0x66c42e864d01da 0x66e321816f108e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,864744459064385564),(1,69825498636343),(2,1338767792904755849467804898082820),(3,869282694717415468),(4,17181352020),(6,128657491853445),(7,9445791439210440949862),(8,15638241382),(10,128657491853459),(11,128657491853475),(12,9445732883617782431840),(13,5704785945),(14,3579051185407722258457),(16,3984965150914137309189),(17,4705994452035039537439940606623880),(18,100067035119783),(20,144295842330118956928087767470562292736006),(22,15302434957),(26,13423403111),(28,212945636025510547506212257796),(30,531481937547378695),(31,1144045712696524903),(32,6107627605),(33,14362927207),(34,15369789542),(37,11602029736067659326807038243826720089420366741510),(41,180759195041015678651917811721),(43,69218419633346647940079660),(44,9740205143287027277828),(45,58334471122952857179070468),(46,100616656592982),(47,70124486732194070666453036),(48,68914896510000376268005400),(54,756688309946753156),(55,4056937535863762914958918949142660),(56,9445777926760680521824),(57,128657491853396),(58,905316444572622988),(59,86321394720812),(60,778599035955807758868416209728753886447921250100836352004),(61,112709673787436),(62,86321126219820),(63,130307899932826),(64,112710479093804),(66,918813498284212269),(68,17046683673),(69,125352849088577),(70,141574248130451229660619896995975551565828),(72,2089338279058619450611052665053190),(73,250091696365773243590698541062),(74,7084364962154389446700),(75,19344621101943064459608070),(76,17114718310),(77,436889297707253777),(79,1044961021390299300),(80,9076870068534930620518),(81,9076843043636752203878),(83,486445941139087401),(84,10201342041),(85,11678236816),(87,17281262133321416560663844531669762054),(88,2251602503416454389421705592602649),(89,2028481146727829771642927361236998),(90,105565196386333),(91,3837319124235667644433),(92,77076437460841737508143201),(95,139650124816510),(97,9445777926757928804396),(100,9445732883617782571104),(101,20937734515468317633197828346332389382),(102,75566866768464819942514851),(106,57728051781671),(107,262470492258837264976979705860),(112,463918595274367017),(121,8117436686126869053484),(122,9076870068534930358374),(123,1071984267951915110),(124,106113408868405),(126,3800484182882397790244),(128,6612357715470571326941598606106643),(129,106113342316597),(130,1004350551364132889),(131,122604070289518),(132,9003074085041038721126),(133,436900847076179985),(134,89070979194932),(135,10256777031044749778962),(136,1315885541293500786991428974767345315577217028),(137,8449433037409784758374),(138,77379406902623926412902496),(139,534850852282945983549199818848),(142,1031423831812890668),(144,819742003801809042),(145,74356833941526190629372056),(147,8449581673792694001800),(150,633891799114804268322138554464),(152,7896026217644439642164),(153,9076897086833958805682),(154,14831771733),(155,7969961814379738636420),(156,1031423831544315944),(157,463922444504834121),(160,69826236817437),(162,531485236082286630),(163,7416415375880193605790),(169,4989928379747691700914454547079185),(170,490932494578032665),(171,9076870065234516426854),(172,1126019765556764716),(174,140749635747884),(175,247617327444445470081857822726),(176,64987179224166896868991112),(177,628947896864841301970014879841),(178,121501739647029),(179,436895895783735321),(180,106115087179830),(181,131402445299808),(183,7121145830624310239260),(185,7416419872882415575084),(186,572010482681241625),(189,9408812373322373472352),(190,137450900168863),(191,140750441873561),(192,6493974536619681030188),(193,77379369892011396920426592),(195,819750800901554279),(197,77380255538428507475165389),(200,106113342095388),(201,5756073271565195075612),(202,9445764404414980104236),(203,9445723872017259429983),(204,14462684238689358585862),(205,477900471507932320723762847772),(206,833265441161150488),(209,6678451018095699132440),(213,403600492662010000414735384580),(215,105563585773613),(216,702631366697082908),(218,88521357631584),(219,8154447287659701805158),(220,95668317397088),(224,88521223381088),(226,88521223315552),(227,106113677893728),(229,905332388095271008),(230,106113677860960),(231,106113677795424),(234,819750800968704103),(236,7416487432919978786868),(238,1315885540961315527074406171265710829753909252),(241,9003074083387744747622),(243,1031449120714539053),(244,75566940623001156505100451),(248,31132275073017152178167814),(249,15053092658833045274690),(256,30240126869509),(261,67959357408044335892045904457857572870),(262,1107986675685179542),(263,130307497607301),(267,99516876611628),(268,125905155678252),(270,99517145063468),(271,92919806599212),(272,887308643468460076),(273,815242252061605928),(276,99516876365868),(277,125906229436460),(278,125905155432492),(280,10940031020),(288,819747498070695971),(290,905329640255856742),(291,1472735358306844738),(292,8523792494),(293,70124486763723117422739619),(294,968384432145981542),(296,96218610196582),(297,100616656707686),(298,9224480056518695936147),(299,574473397164594652662899458144),(300,100616522457190),(301,100617059360870),(302,819750800968704162),(303,4685909893919766388768),(304,100067035111527),(305,15638012006),(307,9445723876418057928800),(308,8412530533263460769877),(310,7121150324326923673644),(311,1067481769849749549),(314,468429892758118441),(322,140199075274854),(323,574459795531526292528778248295),(324,77379443782593026330927200),(326,11745452076),(327,11476951084),(328,15771983916),(329,3837377681477190623237),(330,60480052568134),(331,1053937981793255469),(332,1031434277172854828),(339,8449410519962276364451),(341,55531042054169),(342,9445804950007443751057),(343,549710667369599465663299510313),(344,99516674637852),(345,130304007315500),(346,141574247927619703263784386341938000871428),(347,792727003912568876),(348,1062946280492531756),(349,55531511586857),(350,75566940623005555088785586),(351,1062946280089681964),(353,7181475932),(354,963870384339034196),(357,8523710556),(358,454910296507916324),(359,9445881521097921052768),(361,70126146975193350909665413),(369,8449473578054647521344),(370,3800358068347996520473),(372,97318121750572),(373,1071965574308085862),(374,11879702572),(375,106114751733918),(377,12953460894),(378,106114751733804),(379,97318121644076),(380,11879653420),(381,15906676780),(382,454914145805574221),(383,11879456812),(386,1062949029674246188),(388,7084346957107299483693),(391,7416383839136856023180),(394,3837386664484236722211),(397,1071982617677865062),(400,7895891080516546781208),(401,477880520911053360871424335876),(406,140200686035097),(408,436897547534540832),(409,59380406329385),(413,3691298838),(415,7950996749916597936591788721905699),(417,797228950245154852),(419,574459795051730762488013561893),(420,1148542160934346793),(421,4990076946455864889195126754312294),(425,55531847458889),(427,89070710194204),(436,14027333728),(437,95668317429856),(439,67077457747997),(440,74357719574409956944035942),(442,68915856024422285364953133),(453,12953510032),(454,1153027619761332384),(465,128108474212454),(467,11207630901),(473,77379443800614570726457440),(475,756693258285949060),(477,89070240825411),(481,531481937547124774),(482,108312768168068),(483,109412279795844),(484,116009349562500),(485,124805442584708),(487,16577388646),(488,1062946280425168940),(491,3579082729849251635217),(494,1153061709118423142),(495,15905841244),(497,73753182891143743806185641),(499,9445723876418326364256),(500,112163609419908),(501,125357748953220),(502,125358017388676),(505,179226167279687),(506,160630226628696684812605286948302596808710),(507,179227241136199),(508,118210990497894),(509,14362935495),(510,1049464070926041191),(511,128106594902118),(513,77379369991116979216572512),(515,3579082729848781930513),(516,4021858630813608386630),(517,869295894964674656),(519,105565196288045),(521,73752924623202167483834470),(524,15906611327),(525,74357129229057803381031049),(528,15637749862),(532,8560316189677018726536),(535,70122383470058760701403161),(537,1783450743219552262),(538,1783483732595408962),(539,1824016129241743426),(540,15771418668),(541,4949356126552369946779799368826924),(545,73753182891143743201648684),(546,120407396073604),(547,604183958513249628682848051285),(549,1044961014141591605),(550,140750441873568),(552,12886179893),(554,9445804952208547586144),(556,633895425892231583163510210656),(559,15952034144965652339037284885606924294),(562,8707894637617837539461),(564,77380034168475377247715372),(567,17614137143736810661759566212719755268),(568,968384433957421152),(570,1837526928123854914),(571,1769972933713297474),(572,12885336109),(573,140750441873504),(574,752698978318211617057430175752),(575,4827797863493787298636242756108390),(577,1806001730732261442),(578,1071980970558169190),(580,3837377677626752401433),(581,70125113998057619821199513),(583,14027432032),(584,2150158273793652753701125407055888),(586,14027399264),(587,114912455172192),(589,14026940512),(590,941364485729419361),(595,32947139744651717296799788),(598,64987178881849890519646244),(599,1044961020786016300),(601,56628540153878),(605,12080283693),(609,3579078226249960276036),(610,968382783817932895),(612,12953460780),(617,810731501515186228),(620,8634071641871023341652),(621,1153052360249057324),(623,3837251554846148182041),(624,574467049787523849988632010848),(625,4685909894469454635033),(627,8449478081104519077972),(628,60755311661704792778154080),(629,3579051196402905620505),(631,1153052361860161737),(636,8006792250477536354356),(638,360328107062009881),(639,119311441666144),(640,119311441272928),(642,119310501748832),(643,9002835366218140491800),(644,16577650790),(646,119310434631777),(649,17114783846),(654,549494686386659373),(655,262470491963644309505084358662),(656,1581200),(658,3837377684775725506565),(661,70730314890220071692271668),(663,4685909893919765954589),(665,864777450386096181),(667,2048733842747781322038237747789828),(672,121510732996704),(673,121509793472608),(674,121510666272865),(675,14832336993),(676,567041827403446292351712174176),(677,1099004218328064201),(682,9002875898615861289024),(683,905329638778912864),(684,6493974569610130817120),(685,810737003636621340),(686,4353927053985891147849),(687,15235047526),(689,122610245099616),(690,140202699612256),(691,122610244640864),(692,140202699579488),(693,122609976205408),(694,140202699120736),(695,1062977070777671843),(696,123315119623181584432799810),(698,1144036915261194337),(699,141304291393633),(700,16040943718),(704,17180557364),(706,122610379333728),(707,122610379268192),(708,83572682686493),(709,42207978871308549812041293910953369718),(710,1499280),(711,9445732885817342951520),(712,8191345279406278180960),(713,9445732885817342558304),(714,9445732885816805687392),(715,125907236102188),(716,9445723876418527690848),(720,905332389907341457),(721,74054639456677372313673846),(722,1026930678283706420),(723,16040452198),(726,1125997774183284880),(727,71335183583371458252169318),(728,1107986675685179536),(729,7969961829224621981798),(733,1031442525658071142),(734,729666712316706881),(739,125351573872676),(743,8707894634869057962028),(746,1062977070777794724),(747,38387896309796549945917471),(748,968384433085505638),(749,396364600662482969),(751,6789217054778831937580),(752,9003069581441411489961),(755,4371118938472626196593694367759398139850702852),(756,4501537032622934777875),(757,905323042246434860),(758,74357129233564152391868518),(759,633895425966095133300089233584),(760,15906480172),(761,9003074083387744739430),(762,237703832053155936910962720774),(764,109962437927015),(765,9408776336827094974560),(766,8781618563517892575334),(770,970583378695953333385852747782),(771,495452590638030889),(777,12886147096),(779,40878588658308655252281199112474664996),(780,1071984266945257574),(781,1071967224515027046),(782,9445723868171183792224),(783,9003074083389892231270),(784,905329639316308121),(789,40878466949001495932560044426695204946),(790,995384587889705057),(792,109961363914817),(798,12147392577),(799,131403116462125),(800,574472490470229919148681248823),(810,15906725932),(811,8449590663947169660972),(813,490949537008263206),(814,8560118012049812946988),(815,8523620439),(816,869294787197820956),(821,1648386740300103782),(822,60480052191273),(823,1099008066819752038),(824,129207046316134),(826,69218936178212807294337126),(827,8781695138458540515430),(830,8560320698774136987812),(831,609136625364764847611272683573),(836,125906228920364),(837,92919672127532),(838,584377823914875376269286883422),(839,1148528418851520614),(840,125357748199527),(847,125905424130092),(850,1099004214502015020),(851,4021858630813608386568),(853,14462634679850527547410),(855,6530611312989726621721),(866,73753182904656193365049544),(869,1098979476296196140),(871,8191322758109136601190),(875,117657945423937),(878,163424709797464981081071755273),(881,9003042556540749619285),(882,824258248953348140),(884,8560226105037402456160),(885,124804368728166),(886,8560158544446459281452),(889,819752450236145767),(890,5192772273754867972523330799837212),(896,633895426002997624247709122656),(897,9445795941158921568352),(909,869295893890465836),(912,574464631271698236443916009613),(913,869294244153262124),(914,7933005282983690838118),(916,9003074085041038983270),(918,17249067104),(920,574473397164594660909236666464),(921,17248559200),(922,9076766468696171503718),(923,207996898847158477818741964804),(924,30529029805961730265759748),(925,11879563308),(926,105563384447004),(927,14647012050793696116740),(928,74355727132375418508853392),(929,9371977414926337777790),(931,262470491963644302907209203716),(932,1837528577391214637),(933,1044961022799421484),(935,486445941139406884),(936,32039854998554296940249104),(937,905329640255725705),(938,864791195691499647),(939,609136625364764877852272533606),(940,262468981064669255241939746839),(941,48384216432669),(943,125357211713636),(944,792726454089646124),(946,77379665139018312492826720),(947,9482689409512044068908),(948,50033685340228),(949,3318049),(950,3350817),(951,1031433178601300070),(952,8043699256025940492332),(953,2068969203979851894350259825983492),(954,59929289990221),(955,128657491853511),(957,2089104),(959,56631627194404),(960,70125003020314914723389465),(961,3219773),(965,3350845),(966,89070240825351),(967,1108014716520284262),(968,100059853537308),(970,8707908163810687656038),(972,3252551),(973,584377824357790933357278576736),(975,9445602261084834865248),(976,486445941139071012),(977,39383024576827368414705854012315058261),(978,1031425481885761580),(979,3837138964855463813125),(980,16845996116),(982,8781713156155115053201),(983,131403519107230),(984,16040058998),(985,3285357),(986,105560163385385),(987,8191327264458147430550),(988,70125667436400930001584260),(991,900808995714924616),(992,120407396147332),(993,74357498213454679251009638),(994,756693807639068712),(995,53332018634788),(996,8412611571668608532521),(997,1044961020786155564),(998,1153027619828269100),(999,11879653534),(1000,1026909785281298532),(1002,609131789255712062669834346549),(1003,729668911339962396),(1004,76775792385398770362204204),(1005,1053962173263577153),(1007,7969898771131109802080),(1009,89070240825428),(1011,609136625364620732424539521126),(1012,128654337433645),(1015,7416419875631530279070),(1017,108312969625746),(1019,12953329760),(1020,810737003167514676),(1022,864780198695960640),(1024,14698045485),(1025,75566497671433415180894253),(1026,125909316288644),(1027,9445804950007913455774),(1029,819744202422255670),(1030,70125113921492577663877265),(1031,8560307181928007909478),(1032,9445795925764081000544),(1033,130306758311980),(1035,12080128045),(1036,869294245227552870),(1037,125906430894124),(1039,788222854529384492),(1042,9445804952206936621100),(1047,729666712316706840),(1049,17047126142),(1050,105565331324982),(1058,9445777911365571321967),(1065,140201759875168),(1066,1053962173263609884),(1078,2576128493783130481340192714539049),(1081,106115154206864),(1086,106114550341728),(1098,77379443800615123703898208),(1100,144295842289561565361020107379119323553798),(1105,108312365498509),(1140,819750800968704165),(1142,3691421718),(1144,8412471988114417819676),(1164,974901),(1166,1053962173263970376),(1172,633895425966095133299619405969),(1191,118781315506006526395465732),(1203,9076798003793328914582),(1206,486445391383207977),(1211,108307801612370),(1212,8449631188646093684764),(1215,436900846807261209),(1217,7932928714643804045465),(1218,125357748199465),(1219,5839167517),(1224,134152768102564),(1226,8191327264457341984921),(1228,9224371956933029675167),(1229,14362787959),(1238,53332018757661),(1241,1031423830738141212),(1242,1144013822027309182),(1244,97318120980524),(1245,1031430429688012966),(1246,1053962173935091798),(1248,5839167556),(1250,125906430894243),(1251,1098979476296245411),(1254,3984965149813551734820),(1255,106115086336028),(1256,10133889062),(1259,6174728277),(1261,3691421732),(1267,70126110225834137408020616),(1270,99511439687704),(1272,67077457846357),(1275,8560118009301034098824),(1279,589330793883280211041428635680),(1280,69826236915797),(1281,9076820519591300816919),(1282,13422501913),(1287,8560118009301436801160),(1291,9076798002144061079635),(1296,4362215433),(1297,7342335623273948921894),(1300,59380540940324),(1303,905319193217540233),(1305,1053967671761666148),(1309,1053962173263577112),(1313,905324691513983121),(1315,112163609419939),(1316,64874877435911),(1317,56628540227625),(1320,386269332112014665571836854288),(1322,40134926082070),(1326,11073396786),(1329,382846103252631577),(1330,108308070072405),(1332,454914145805574217),(1333,454916894853079113),(1337,1026919682362122292),(1339,486445391383535689),(1340,414379550068875332),(1345,1031430429688086697),(1346,50583374045209),(1348,436889298781052953),(1352,572022027553480751),(1353,47832447205401),(1354,46731391868936),(1355,752158315597078536),(1356,6612357716075587688611270137028643),(1358,414379549934395428),(1360,55529028624425),(1362,67626139844693),(1364,53332220223570),(1370,130300315967573),(1371,14966317174),(1375,31435650374687562276347921),(1378,139650862661661),(1381,396347005456244744),(1384,8523792478),(1389,1099007517265797284),(1392,9003056068993060765860),(1393,13221158997),(1394,73753035317191153793925252),(1397,4353827965997123420182),(1398,553993337607725124),(1400,62870636635070971071570060),(1401,3800421139085892444185),(1402,131400163344502),(1406,73753035317168062841823365),(1415,56628540252201),(1416,121510666272797),(1419,122604070322294),(1422,125907034874025),(1423,414379549934559237),(1427,77379960363470937186582646),(1437,30528623955072464741277704),(1438,1153052361323290800),(1439,117657945448533),(1444,1053962173263904832),(1445,1053962173263806516),(1446,50583441154067),(1447,382836206641291283),(1449,531454995149824019),(1451,2576128492272046993798200480104454),(1453,463926291654434857),(1455,69827176439895),(1461,1053962173263822902),(1469,53332421574741),(1470,98966449619076),(1471,98966986490002),(1472,1053962173263708200),(1478,25692736069540179337207812),(1485,7099157834924654497212896121626654),(1491,48380659310599),(1497,468400752277372933),(1499,3579082729849251667985),(1501,1098984424232886436),(1502,486445941138989091),(1504,100067638698036),(1506,396339309143334929),(1510,436896996301971481),(1515,65965048824849939653355528919397318662),(1521,73752924623181821686513749),(1523,100063477383175),(1524,50583441154115),(1525,99517815881782),(1528,1031423831543480348),(1532,31435318265738591692202009),(1539,3837377679278167367685),(1543,8255111253),(1547,6510272597),(1551,50583642505301),(1552,382846103252623385),(1553,436899747295928337),(1558,436899747295649815),(1559,481942341511651369),(1564,1076430138118160478),(1570,7379512870086615040028),(1573,32644834507276465109377092),(1575,1076460377775333538),(1576,468429893160771625),(1578,572024230268117079),(1579,69827176415287),(1580,8523595831),(1581,14499438109751106387972),(1584,129203757678755),(1587,396339309344661509),(1589,963835197349601287),(1590,38387305919409498479984711),(1593,55528894382085),(1594,69826908004443),(1604,100066162573463),(1609,486445941139406916),(1623,13423386765),(1626,864790645130338368),(1627,8560158544446459527332),(1631,815243894483910684),(1632,99516674498588),(1633,70125113998062017867710609),(1635,59379802636373),(1637,10201079832),(1640,9224362949179656364115),(1643,7895778485578060464195),(1644,47834460299289),(1645,125358017388681),(1651,7896071203610115440665),(1653,572024230804987935),(1655,436897547735506969),(1656,105565264175149),(1661,8412530521718588276764),(1663,9445777915215808602288),(1666,486444290798067748),(1668,100067638165549),(1669,1026920231715242012),(1671,396361299577217041),(1674,534852968530387177594783252633),(1697,119988322805682997972582406),(1698,56631627194409),(1700,14832099436),(1708,53332220223556),(1709,968374536876777616),(1710,486445941139349577),(1711,59380406591561),(1723,35666558697448435058401305),(1724,69826908004439),(1726,125355600715860),(1727,7084364968756828586048),(1728,121508920295477),(1730,7248552021),(1734,9445804936813304217769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480901 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10dc3c483a50701 0x13d40b7884d0082 0x1934322864b1042 0xac3eb41a18336) (w 0x1e945f8831d057e 0x174a0d2c9c50992 0xbc01883350d9a 0xe0c42440318da6)) (q (w 0x2a0c42181f10353 0x1f8401880f1063a 0x5bc4238821109a 0x66c0d0885d034a) (w 0xc6321816f108e 0xe1c0f787ef10a1 0x21745148a77070a 0x7c442183191506))) (q (q (w 0x5bc423884d0fc2 0xc441083831092 0x1418886b281e3 0x17a401080910962) (w 0x16745148a770b82 0x21720cdc6db0c06 0xb2c078819b1036 0x20841c188490362)) (q (w 0x5bc423884d0fc2 0x3c601881910df6 0x27c40e687330899 0x3c401881910df6) (w 0x3c6399861c8063 0xe040cdc78b08e9 0x686165853d0a62 0x69642687750905)))) (q (q (q (w 0x1da432883d30121 0x1e1c3d981a50862 0x68427a81b10702 0x1f840f8866d0cca) (w 0xd6c41083591086 0xc4423834d1092 0x21341d2816f0322 0x1f5c17c83048063)) (q (w 0x24632180ed01ca 0x14942f4804103b9 0x1c5438886db0b3a 0x25e45f1416f8c16) (w 0x1b4c11580ed01ca 0x21841cc88488343 0x68442e808b02de 0x244421884d0fc2))) (q (q (w 0x20841bb8373108e 0x5be018884b0036 0x16d4045817b10c1 0x7b20bdc01b1042) (w 0x16ac14783050de6 0x3b41a880e50fae 0x5ec42e822b1036 0xddc42383190122)) (q (w 0x212c00d882106e6 0x13b426b86430062 0x13c442884dd10b2 0x13a44c1409182de) (w 0x5be18b8351072e 0x182c0bdc6db055d 0x15a462c88608343 0x17ac42141a58a9a))))) (q (q (q (q (w 0x21241bb81a50342 0x2084280884702de 0x6ce018884b0036 0x14040d281a11365) (w 0x29dc42e801b1042 0xc4425809110a2 0x68428388488343 0x214453b885d0da6)) (q (w 0x212c00d88210366 0x68642380910062 0x6962ef839910c1 0x6c410835106ee) (w 0x6ce42380311096 0x6ee0f6839b03a9 0x1f5c002828f04ca 0x17a435c80e50622))) (q (q (w 0x7bc38989910d66 0x16745148cc70042 0x3b440d885d0c06 0x128436d884d0fc2) (w 0x24426e88470632 0x6cc424819310c2 0x6c41081a110b2 0x16018884b06ee)) (q (w 0x12542cc81430849 0x24438b85290e5a 0x212c00d88210a0a 0x21441e68c0f0062) (w 0x2442ce8a770b82 0xa3c0dd41438c16 0x3b407287d70b56 0x210c0a1885d0456)))) (q (q (q (w 0x10c1bb800506ba 0x218426e88470632 0x21640d988490326 0x212c00d88210342) (w 0xd440d240058062 0x36140024143908e 0xc442583730122 0xc617c8810800b)) (q (w 0x5c402c80e1021d 0x12cc00d83a91442 0x316c3ae874d0626 0x182c5d982791496) (w 0x6c442c4059847a 0x246289850910c2 0x13d405387151539 0x3860818450814f))) (q (q (w 0x23c4053810f9042 0x1a0b8c26510ba 0x212c3e3837b0fee 0x64e07088210036) (w 0x1ccc06188a3057d 0x6c425844b0992 0x12bc17d80e11042 0x440c981ef03f6)) (q (w 0x6a20b8c00502e2 0x166427f885907ea 0x112c3998557092a 0x6c27a884b02ca) (w 0x2464002884d0fc2 0x185442e810f10a2 0x43e0b886010c22 0x140b8c3770d11)))))) (q (q (q (q (q (w 0x159426d88548327 0x26439683dd0ef6 0xa2a0d0c7090872 0x8e4163827303ae) (w 0x9ac59d41a585be 0x160c61687510676 0x6940cc8a510752 0x308c33589d707ee)) (q (w 0x11dc3cc87790fa6 0x1f842878435086e 0x20840a18849109a 0xb0c27682fd0036) (w 0x18441bb81a10a6a 0x2174002808b10c2 0x43c423884b0326 0x98c01983ea8287))) (q (q (w 0x1ec34b846d057e 0x1ee2f882ff0926 0x151c0a188550ef6 0x2641bb84390342) (w 0x212c0c9808b10c2 0x50e0878847000a 0x2e4410809310a1 0x1442687e1065a)) (q (w 0x2e6264853504ca 0xe020c9c3d31ab1 0x1bec2b881998f16 0xe9442680b910c2) (w 0x9d408788470286 0x214205cc6110a6a 0x1bec1e988610d1e 0x68600287171926)))) (q (q (q (w 0x1a620d2c6fb0321 0x1324399809910a6 0x198c1b486988367 0x1b640d287330e3a) (w 0x68432181b310c2 0x2e430882750992 0xb320d0c0050286 0x65c56841a583fe)) (q (w 0x1484430849b032f 0xe3442486df0712 0x298c42841b38e66 0x63c0e685571042) (w 0x2e40d085290366 0x50c0878847000a 0x23a41fc8ae08173 0x3d4050885905aa))) (q (q (w 0x11419b80910362 0x1c7433186d3000a 0x21840d486fb0db2 0x217400280110712) (w 0x211c13281430172 0xda434d4091821e 0x1b643d840b98e66 0xc0c00284210172)) (q (w 0x60205cc0911086 0xdec00ec01d031e 0xafc05e8520821f 0x2174326821d0cba) (w 0xc0c0028421163a 0x24442183590c86 0x27c408780bd908e 0x210c18183a50172))))) (q (q (q (q (w 0x2f205cc6fb0122 0x208437d89f10206 0x20841af840b0172 0x24442183030172) (w 0x3943eb40b98322 0xa141bb82f900be 0x20841ae80050842 0x210c05c884b0036)) (q (w 0x26cc04540058122 0x2f40028860817b 0x212c00d88210122 0x38442340058172) (w 0x212c00d8821000a 0x1cd43dc40058172 0x2461ff806b049a 0x19ba02bc2f500ad))) (q (q (w 0x190c15c40b985f6 0x160028856817b 0x2102081c73308f5 0x254002410f8112) (w 0xddc49b83a506f2 0x2240758840812b 0x6460e380048287 0x120d0c9b5021d)) (q (w 0x148c2f641a98286 0x5640f6836d03aa 0x24fc281828f070a 0x85c0758005130e) (w 0x1ad435b86bb0342 0xd6c3ec86b90d7a 0x2fc1c18937021e 0xdfc00241a191c6)))) (q (q (q (w 0x2540d081430363 0x21046ac87228287 0xf4c27881a50112 0x50c48a8949126e) (w 0x238a044c0bf10fe 0xd6c3a18089012a 0x20cc0d48ac5021e 0x140c28480908113)) (q (w 0x25605685208123 0x21da05fc1c10009 0xb3c044410f8006 0x68624a85fa8287) (w 0xc5c1c786f70b15 0x6ce00d88748353 0x16ac3e241bb9046 0x6ec1c488688383))) (q (q (w 0xcbc37188748377 0x219c059887483a3 0x25fc43485531776 0x13ec3f2886b06f2) (w 0x7020ebc6d30b6a 0x140e880ef01ce 0xcbc369882303ae 0x746243804a8383)) (q (w 0xd340d9c1b310d1 0x27c43268cbe83af 0x77643d86fb10ea 0x7460e88d0f0ea1) (w 0x14bc16582c30c96 0x67c4bf8cef0a76 0x1bec3f2886b03ba 0x75c43384fb10f6))))))) (q (q (q (q (q (q (w 0x208c0dd80890382 0x7061bd889e8377 0x87c40f41d7902e 0x77e000886883bb) (w 0x237a0fdc9191781 0x360444f41fd86ee 0x1bec4f884ba8423 0x93e1bd8864843f)) (q (w 0x22b2135c5410a55 0xc684427586f6 0x13240c0427584ea 0x9fe1d2837b04f3) (w 0x234a142c6d711b5 0xf1c0e5428b8c62 0x3400a87db1702 0x125448e429f802e))) (q (q (w 0x170a154c3e70b32 0x21ea157c59f0c8e 0x24ca166c6030c16 0x13c453442cf8116) (w 0xb862b3899885bf 0x2292173c5631129 0x1a62186c8b11aba 0x110a196c49b060e)) (q (w 0x8c4086438d87ca 0x182c0b8410d800a 0x8c637d8c5482e3 0x205c66583730219) (w 0x5c4086c01b06f2 0x2220b8c3a50f6a 0x5c63088171059e 0x146be837b04d9)))) (q (q (q (w 0x5c446f826506fa 0x27440b142cf8c22 0x140c0d482331192 0x24ec3e480610a12) (w 0x244436c860b0cbe 0x29cc41e835b0c2a 0x184446f8265059e 0x1f42030c08902e2)) (q (w 0x342c017897f098a 0x2bd433b41639776 0x176437d81630d72 0x180460b893b0f92) (w 0x185448886d90c16 0x35f427d8a730c22 0x1ae4320416384ca 0xcec501871e8753))) (q (q (w 0x24ec28486fb0c82 0x1f2436c88c90006 0x232406a83c78006 0x1804167806102c6) (w 0x237c30a89110c16 0x186044861102e2 0x58e49d826913ad 0x143cf83f502d1)) (q (w 0x58c41e826999b2 0x23ec40a80890db2 0x29cc49d84dd0e66 0x155c6be876504fe) (w 0x244446f80610e66 0x182c30a817104ca 0x1ddc2a440618c22 0x1b4c2a5850508b2))))) (q (q (q (q (w 0x1ccc24a800f008a 0xfd41c1880a82c7 0x5451d83bb0f1a 0x137404486d9002e) (w 0x1374399826884ff 0x86c57185d084d3 0xb3e3698801105e 0xefc3cf85db02d1)) (q (w 0xb3c66c8269000a 0x114209874b0db2 0x1ccc00484dd0da6 0x58c13f8c6b02c6) (w 0x22436c84bf09ba 0x1b4c2a584130012 0x1ccc24a800f008a 0x1b40db892882c7))) (q (q (w 0x13fc12b842b0b32 0x12542ab873307f2 0x6de2a081b082d3 0x26f40db87a30f35) (w 0x1d2c04486d902c6 0x1254007854b0012 0x11420981690e66 0x185430082650da6)) (q (w 0x120b1c0610c16 0x9fe418816981d6 0x190c16582690a7e 0x1b4c36c843d0d8a) (w 0x2447287ff008a 0x194c48e42cf8e66 0x142c15443bb8d8a 0x1ca423087950dd2)))) (q (q (q (w 0xeec21f8659091e 0x1b4c02284bf059e 0x118420142a98e66 0x123c39482f30dd2) (w 0xb3e399865900e2 0x1ccc1b481b70b29 0x50400243d98ac6 0xeec32183d9038e)) (q (w 0xaa448682cf0d8a 0x224399800902c6 0x1143a586d30c2a 0x58e03086010c16) (w 0x1143698ab50d89 0x120e3c6fb1216 0xb3e1bf82a981ce 0x1ca42b781090fe6))) (q (q (w 0x2240e386590da6 0x1eb2084c0450e96 0x15e429081c78932 0x15bc39483c5002a) (w 0x114369854b0826 0x1cc50080888777 0x152c1dd86430ca6 0x6c21ddc0450da6)) (q (w 0x24bc00188c309ce 0x28042c08683090a 0x190c022874b0652 0x104c167844487b3) (w 0x182c03086d3008a 0xc33a892e859f 0x15bc16743dd866e 0x58c08483bb07b2)))))) (q (q (q (q (q (w 0x185404486010e96 0x4263058061008a 0x9941ee83831185 0x8c449741638112) (w 0x8c630c85d90cc6 0x24bc28483f90cfd 0x58c11888c30006 0x22402288ab1216)) (q (w 0x132417d82b882c7 0xea430f423186f6 0xc4f888ad0c86 0x28c0128231113a) (w 0x1bec02286d904ca 0x227400181d88463 0x9b6136800483b3 0xb3e0b8837d06f6))) (q (q (w 0x22b428487570461 0x99444e81d90006 0xb3c4528383008a 0x182c30a80890c02) (w 0x1854300816300c2 0x58e08480610c16 0x1ccc30e837b01e5 0x3ce455837d000a)) (q (w 0x14079854109b1 0x1254399800f06fa 0x21f2079c8ab1216 0xbec00386950b4e) (w 0x3cc399837b0992 0x182c030810902c6 0x65a003c6010c2a 0x196417d8b4b036e)))) (q (q (q (w 0x125400785570db2 0x1652079c0890e66 0x1ccc24a8557031a 0x13240d8826b05e6) (w 0x1ccc00780f30e06 0x58c00388a5092a 0x182c30a86010212 0x6bc3a5400780c2)) (q (w 0x3ae07580f3808a 0xd943f483cf0fcd 0xb8c386815106da 0x1bec02286d90632) (w 0x22413280f301d6 0x1b4c2a58b490e96 0x39c07940eb808a 0x3ac329856f0ffa))) (q (q (w 0x39e02286d30826 0x602075c1c10871 0xe541cb836b0e76 0x22da079c30b116e) (w 0x1a5c43682ff0b1a 0x1b6438e86630c66 0x3cc35986fb119e 0x1bec24a86d90a7a)) (q (w 0xdf425b800505f6 0x236c0e084dd0942 0x1642079c89f11b2 0xf941db8b490ac6) (w 0x95c238842b07c2 0x3ac07983f909fe 0x3ae13284950422 0x3ac079c37d03bd))))) (q (q (q (q (w 0x1c46980e7113e 0x18540b8860104ca 0x1e03080890c16 0x138a030c37f03bd) (w 0x3e407040e78a76 0x13fc2b1801881c3 0x426399876481f3 0x14841d588450e39)) (q (w 0x169c16a80f682c7 0x5c61ad817e81ef 0xcb20bfc37d04d9 0x14a433182cb0c86) (w 0x73c58b85950e3a 0x1bec36c87330936 0x14f43278716835f 0x5fe1d2817e8363))) (q (q (w 0x2220e7c5690111 0x12540d086971872 0x76639680888343 0x8c61b9863d1155) (w 0x8c212bc37d1155 0x123c67f410d821a 0x47c2b584ce84d7 0x1594044411f8dee)) (q (w 0xb561b58004859f 0x1743b784bf07f5 0xb8e11888d880bb 0x1192045c08b0461) (w 0x142439a432d844e 0x27e311809e86d7 0x2c7a0cac2f90329 0x18942f043bb89e6)))) (q (q (q (w 0x3e008800e87b3 0x104a003c349000d 0xc940ac4349808a 0x956386825482b3) (w 0x1cc20f3c1eb03cd 0x128c26141eb8746 0xf061e087588747 0x6a2144c5050511)) (q (w 0xef406b41a986a2 0xf76299845081af 0x45a1f3c6e70ab9 0x1741a54117868a) (w 0xbf629e82fc868b 0x1c021a5c73308b1 0x9944d943eb8e66 0x19e033842887eb))) (q (q (w 0x32a010c59d0041 0x2fa423740cb8dce 0x68613181a08807 0x222202c7090111) (w 0x1bbc044440b8de2 0x105638280888827 0x22220bc7070111 0x1cbc04444258a26)) (q (w 0xe661cc80888853 0x22204cc0990111 0x19e404444318ce6 0xe3e1c78088886f) (w 0x2221c4c3890111 0xe7c04443a18742 0xe461c88088873f 0x2221c9c3930111)))))))) (q (q (q (q (q (q (q (w 0xe6c044439d873a 0x10fe2b680888737 0xfa044c72b0111 0x1c642ba403f8e32) (w 0x110e38c85768883 0x120a7c14f0009 0x534002414b8296 0x5460a88004829b)) (q (w 0x12040c0810009 0x6fc00240e381c6 0x6f60de8004837f 0x120e1c1c30009) (w 0x3a400240ef81de 0x1f603e800481d3 0x1203bc0770009 0x150c002444b8a82))) (q (q (w 0x7160e28004889f 0x120dac1b50009 0x56c041400582da 0x56e0ad85468107) (w 0x16b20b6ca430b61 0x10dc0554451838a 0x2642ce83e688a7 0x195441243e78cc6)) (q (w 0x11863e78d8c88b3 0x1f3c314826b0b41 0x1a413584e088cb 0x125405587cf08ca) (w 0x112c2ca40698c52 0x113c5a44465838a 0x11ce0da80aa88df 0x11ee07480e30ff9)))) (q (q (q (w 0x15340e7813b11b5 0xfe46bb88da8277 0x12161fc8ce707de 0x3bc249c2a90ff9) (w 0x7b636381ec8947 0x2ac0e28497019d 0x1ff4031807d03ba 0x53c0a882e902b2)) (q (w 0x1d5416741dd8296 0xb86225852705c2 0x20422784510009 0xdb416882e10ee2) (w 0x1aec35b86bd03ba 0xb4603b80ce83bb 0xdb2014c0291539 0xb86147815902a2))) (q (q (w 0x11461cd839904b9 0x1cea22ac26308a9 0x12c634e8595036a 0x12b43cb810111b5) (w 0x14c446984770e72 0xb2c6a282fd1a0a 0x301c1578c510c9a 0x233c3fa861103fe)) (q (w 0x12080c4f50db2 0x26417542af80ee 0xa3c0f682e0895b 0xab613182ac83db) (w 0x20041b68b7f052d 0x7a2259c44902a2 0x336c21541e98abe 0x1ddc05044c18846))))) (q (q (q (q (w 0x1b1c20b84150987 0x98c21644c5884a 0xf7c1c9442d892a 0x1ccc29483b905e6) (w 0x102c04442f3839a 0x105c20a8a32898f 0x133e3ed8b48899b 0x130a263c1d9098d)) (q (w 0x7642628143084a 0x161c0c688068987 0x134621084250112 0xe4e1c983910155) (w 0x8721dcc1910771 0x1c6a26cc22504de 0x45458844e190fa 0x119c32e8169027e))) (q (q (w 0x6e434286830d02 0x4fe1658098822b 0x190c294811503aa 0x21dc065886e822b) (w 0x29dc46441d590f6 0x31ac0ea866d117a 0x266c16580990bf2 0x135c28085050012)) (q (w 0x177c04c41d58cc6 0x2dac5c08b490cda 0x14a40ea80190a2e 0x1a0c33184670c86) (w 0x1c8c17d86850c6e 0x136626c828089c7 0x119c0dc811509c6 0x45634386370d02)))) (q (q (q (w 0x454271c2cb086d 0x26208ac6430a52 0x6c04588230c0e 0x19b409f44e78cc6) (w 0x20d43af84e710d2 0x14a427184e10012 0xbec34186630c86 0x51404c44e3822a)) (q (w 0x1d7c36f86630596 0x8cc16b84e1106a 0x14a408a84e309b2 0x18dc34084670c86) (w 0xe6208ac2fb0d0e 0x45432185290596 0x2d220a2c37f022b 0x4540a2844b06ee))) (q (q (w 0x45617984670c6e 0xbce2678b110771 0x1a1c17981450895 0x45434184670c6e) (w 0x51627a8cc6822b 0x112c00483791056 0x119c3218529099e 0x62179c6370d06)) (q (w 0xdfc17d81d502d6 0x5ae34286830c86 0x4fe3218529027d 0x14a4588851702d5) (w 0x4541ae835108ce 0x19b45c0416b85e6 0x4fc0b5844b16d6 0xd4431b866308ce)))))) (q (q (q (q (q (w 0x45608a82f306ba 0x190c29482cb0711 0x55a08ac115027f 0x1ddc00b80150796) (w 0xfb42164157801a 0x1144184800b018e 0x22407a82c90b0a 0x125413184250d36)) (q (w 0x73c209808882d7 0x7561be844a8113 0x160410382c99026 0x190c2948c4b0b92) (w 0x16041bd82c885e7 0xb260ec82f307a6 0x73c00c849b0725 0x20dc49782e3039a))) (q (q (w 0x135c50284e509e2 0x24720e6c1d90592 0x2292164c417082a 0x18dc08a891d03aa) (w 0x242a179c1cd08ce 0xbcc044890d026a 0x7340ec84670592 0x1314268886e826b)) (q (w 0x1a4430789850132 0x76423381350c02 0x2244eb893a826b 0x133449981d90a52) (w 0x22c20e6c467026a 0x18dc08a8a3303aa 0x4d62338135039a 0x6de09a81b705f5)))) (q (q (q (w 0xbec1bb83891691 0x4d43298467036e 0x133c1c78120826b 0x132c26a85010312) (w 0x543bb81cf0826 0x31c1c984ce8313 0xf1421184270a0a 0x1ddc00b80150d36)) (q (w 0x119c3298623041e 0x31e09a849503b2 0x108c2648505099d 0xf143bb84950d36) (w 0x3600b8015001a 0x80c5a589d702b9 0x119c32185291452 0x3413186291702))) (q (q (w 0x764233826f1466 0x21f2006c0c7026a 0xddc1ba415d8722 0x190c1318629027e) (w 0x3432a80c7026a 0x7361bb8868836f 0x7640e6839d08c1 0x5aa0e6c135092a)) (q (w 0x18ec09a81d908ce 0x5ae13286390caa 0x7340b58d4503f9 0xc1c1c9416b8caa) (w 0x6dc34d816b039b 0x4d424a81d9001a 0xddc46d400d818e 0x344de8655027e))))) (q (q (q (q (w 0x4fc46d400d88ce 0x275c17140c786f2 0x3422580c7027e 0x10540c4400d8a52) (w 0x31e04486c9082e 0x360ec8467001a 0x141403987db02c9 0x76423385ef1696)) (q (w 0x18dc3408135092a 0x4fe00681150d0e 0x14a40b289d71159 0x5ac1be858082d7) (w 0x1254108815d01f2 0x4d409f844b022a 0x112c1bc81d9001a 0x6c118400d827e))) (q (q (w 0x106400640f99996 0x456109824a801b 0x4fe050808907f5 0x57619383250ff1) (w 0x5ae240857b0d19 0x15f41fb8551048d 0x253c3cb418989fa 0x60e36c8182836f)) (q (w 0x75632a85f11695 0x1d7a0dbc1b707e5 0x7f61d2837902d2 0x83e0fe810311bd) (w 0x2aa041c46b0105 0x24cc0be80b30386 0x20544c886b7070a 0xc640fe88df11f6)))) (q (q (q (w 0x24cc0598cfa82fb 0xc3e6817d0452 0x7f446f88fb102a 0xe0c464417d841e) (w 0xe240fe88df02fa 0x237a0bec1fd11be 0x1132107c1fd0712 0x5f4290837f0386)) (q (w 0x237a0bec1fd11be 0x8a60be81fd0e66 0x24ca118c2630751 0x20546858bcd0166) (w 0xb1a123c22911f6 0x1b3c24882430cd2 0x4bc48880fb034e 0xeec0ba854d0256))) (q (q (w 0x1d1c214871f003e 0xa84324829d1276 0x2d346638a8508ae 0x14d46ac8041154a) (w 0x1aec499858905c2 0x23ec40a89910d6e 0x237c18c86df024a 0x5f411484fb03fa)) (q (w 0x91c0e9800b0026 0x19243d387468017 0x2d3466384570542 0x7e29a8d590082) (w 0x78443d80071266 0x2c0f282170426 0x8a427d824703a6 0x237a003c8fb102a))))))) (q (q (q (q (q (q (w 0x1c46481fd0706 0x2e11a8746800f 0x4ae331866d0131 0x2f5a0bec4fb1131) (w 0x5f416e823916a6 0x25a0bec6df086a 0x69c20341d39522 0x154353818883c3)) (q (w 0x21ec47d891107fa 0x5ec131418989f6 0x1a542408189083e 0x27c4321862f0d32) (w 0xd6443d89330a6a 0xc49d83ab075e 0x1c7c2a682490cc6 0xd3446486df0df6))) (q (q (w 0x83c0fe88df000e 0x1654006869882f7 0x6be0d785208313 0xebc0c4c3690311) (w 0x198c0bd83ad0756 0x1bec38f854d0492 0xd3446486df041e 0x5ee0fe88df000e)) (q (w 0x42449d82691265 0x261436f88fb102a 0xd34464887b0c2a 0x1c1ac817b059a) (w 0xf1a084c1fd11be 0x21ec06a89850c02 0x4241ac817b059a 0x237c003834d1192)))) (q (q (q (w 0x5a2003c20f03fa 0xc143e8410986fe 0x3b44f8864301ca 0x5a441e417b86fe) (w 0x5ec49941e5800e 0x20f40f281710762 0x1bec0fe88df000e 0x20f41ad8103041e)) (q (w 0x1e0fe88df000e 0x5c60a882af0a41 0x9ea0bdc30b1525 0x70c290405380a6) (w 0xb820b8c1710387 0x5fc45841e5864a 0xdcc46f8933000e 0x22c41bd80071162))) (q (q (w 0x10fc1444007800e 0x83e21f859483fb 0x84e21482ad0725 0xb64114c39d0155) (w 0x1294292808c848f 0x5a444f408d8d5a 0x8a61cd82288497 0x2292134c40503c9)) (q (w 0xc32144c3731a0a 0x1c30882890406 0x22412e83708513 0x10140f2839b0b36) (w 0xf4c07e85c5084a 0xcdc0ec8373114a 0x100a07ec6110256 0x14dc27885e90e1e))))) (q (q (q (q (w 0x7d445087ed114a 0x80c2df85b9040a 0x192c32286df01fa 0xdcc1cc889c81fb) (w 0x3f6003828901fa 0x9740a184db02ad 0x7941cc84390452 0x10940ec839b080a)) (q (w 0xbfc34e41438132 0x50c11483fd0936 0x5a407e414383b2 0x28bc16880aa81fb) (w 0x10fc39d8825086e 0x12542cc8019001a 0x2fc0ec80fd0a0a 0x190c0a140fd8e7a))) (q (q (w 0x3f4003886f1abe 0xa7c21888248287 0x10fc167844f001a 0x76424a80190b32) (w 0x2fc07e81430a0a 0x1cf41bb82e30e7a 0x50e0f284a281fb 0x17c45a44157880a)) (q (w 0xb3c21b8459104a 0x80c24482e283eb 0x3f441580070c22 0x7141cd80aa8407) (w 0x55c44f4205836a 0x16f2101c20304bb 0x16441a428981de 0x1a6421f82db098e)))) (q (q (q (w 0x18c424a845508b2 0x1b5c59f8a7907a6 0x1f6c20a84310112 0x14a4225844f001a) (w 0x6c0ec87dd105a 0x36c01385bc80b3 0x1dc24d82af019e 0x7941ce82290e76)) (q (w 0xb8c02c8205080a 0x16607e80070406 0x98c34d82db0c2d 0x2640d288d3092a) (w 0x7fc171896d084a 0x1640ec864d0c22 0x16602c8377000e 0x3f4067c1b31045))) (q (q (w 0x1414133405980b2 0x11740648b3c81b7 0x4ac04484171622 0x32628081cf00b2) (w 0xe8412c81170069 0xd444c18995196a 0x140406488b7062e 0x32602c80b5039e)) (q (w 0x3452052c0a503f9 0x209421b80990086 0x14140068495014a 0xf341e9837f11a6) (w 0x32446d84dd14f2 0x164171853f000e 0x123c21b80c68193 0x14042c785930372)))))) (q (q (q (q (q (w 0x7d40dc40c7839e 0x125406d80a50b1e 0xf4c1bf88d30a0a 0x31c46d84dd14f2) (w 0xb8c29f80070192 0x285a063c1d900b2 0x63c09484b701f6 0x24c46984950032)) (q (w 0x275c46d88cf0fea 0x24c46984ff09ea 0x73c20988cf0fea 0x14fc0ec89d711b6) (w 0x31c415805905c6 0x17c423640c7800e 0x1661bc80588193 0x98c07a40c7818e))) (q (q (w 0x31c02c886881b7 0x1194239859480b3 0x17c421b8b49059e 0x1254018869b0caa) (w 0x20ac15588d30c52 0xb8c44f821107ba 0x16400381571372 0x14fc16f40c783b2)) (q (w 0x163c27f88da81fb 0x17c45a482cf13ae 0x1254018800d0caa 0x16400380fd11a6) (w 0x76417180c70a7e 0xae404182b68063 0x81c125408381da 0x31e003864d1a0a)))) (q (q (q (w 0x31c0b486f5113d 0x10c41378810818f 0x1f7c23087cf04d6 0x1ac3148495014a) (w 0x14fc16f88d30a0a 0x1640188007018e 0x94c17540c785c6 0xfec30780cb07ce)) (q (w 0x12fc00387f511a6 0x76406340cb89ba 0x10141238088818f 0x2640528460822f) (w 0x19346af40a5892a 0x112c3e785ee82af 0x125400c858f036a 0x660e784ff0c52))) (q (q (w 0x345a484310d25 0x11820dcc44b089e 0xecc0da81c508a6 0x18a424a81050372) (w 0x55c469801911b6 0x31c41588b705c6 0x6600380590062 0xf6c0fb86ff0e8d)) (q (w 0x312c3a782c30e2e 0x13d417e864d169a 0x660ec8018820b 0x193400c853f0289) (w 0xc4063882b05c6 0x10fc1d94019800e 0x1a413741f5836a 0x204421884370132))))) (q (q (q (q (w 0x6e40fa87cf08c2 0x236c0658629092a 0x64063803100b2 0x55c171401985c6) (w 0x13fc0dc858e80d3 0x1a44698629092a 0x1640038019039e 0xc200cc1d90062)) (q (w 0x2bc200cc01906fe 0xba40558077092e 0xc605f839d0736 0x2fc03b80650ab1) (w 0x1961bc822905f2 0xafc31886431abd 0x8a40e2807700ea 0xdcc413821d05f2))) (q (q (w 0x19417183790036 0x16600380590032 0x29200cc3770031 0x6402c406583b2) (w 0xdf443240198712 0x1a65be82ae80b3 0x1d600c810d01e5 0x1d603a810d113d)) (q (w 0x79415480ef0345 0x6dc5ad40a5880a 0xde405240c7847a 0x32e079889e814b) (w 0x143c3218bbd0e8d 0x10e41318b490d2e 0x68e30888cf0fea 0x13b452586b11551)))) (q (q (q (w 0x126403d81a2836f 0xe74003873b0156 0xf4c46981b70736 0x35645a682930586) (w 0x184409582bb05fa 0x22dc29f815b09da 0xb8c00c81df10d2 0xddc052407b800e)) (q (w 0xc3a03ac07500f6 0xe6403a407b80ee 0x2960de822880eb 0xbf40208bc50ea1) (w 0x67c2c182c309d6 0xb8c095c4fb0a76 0x1d400c88cf03be 0x6c17141a3800e))) (q (q (w 0x1d40d980750346 0x68e154828880eb 0x26e444f80a50301 0x234a052c89f06fa) (w 0x14d405285eb05be 0x972052c82b05c6 0x99417189b9003a 0x59e0cf8166836f)) (q (w 0x1d413282e3036e 0x98403741b78032 0xafc15c807700fa 0x1c0db80a480df) (w 0xb8a03ec0750032 0x1dc11440a59b0a 0x87417c8379057e 0x6408680a50c86))))))))) (q (q (q (q (q (q (q (q (w 0x70403ec07d00ea 0x6141b640a582d2 0x168412887e90156 0x109424284ad0f1e) (w 0x18a425a8603079a 0x55c35488d3020a 0x233c3fa86df13e2 0x101429a84fb0c9a)) (q (w 0xe6445b41058632 0x20ac23c889f020a 0x6400380a505c6 0x1f41bb807500fa) (w 0x1d650782868033 0x6600c837f00f9 0x62009c01316fd 0x14e40be40198712))) (q (q (w 0x2961ff848a80fb 0x170c3508be70e71 0x6fc13c41058f42 0x6de1ac81ba830b) (w 0x19340dcc9f11155 0xdec00c86fb000e 0x29401987248377 0x1c30185a50122)) (q (w 0x24633286348067 0x524121809b0bcd 0x1d1c3b18b5301fe 0x244241847701ae) (w 0x842e081f70536 0x1bec4f8859d0efe 0xb2c29c852d0db2 0x86003864d0032)))) (q (q (q (w 0x1d1c02580ff0135 0x6436c80070e3e 0x14424380ba8097 0x1bec0dc4051834e) (w 0x1ccc29481828137 0xb2c1bb889f0322 0x64003864d06f6 0x2d3a052c37f0376)) (q (w 0x120c3a387630292 0x208c40c882e8177 0x1bec28e800681af 0xddc0ef41498032) (w 0x69e0a482e28307 0x6e6052814913d9 0xe0c3c881750041 0x20243f188190c06))) (q (q (w 0x1c15480ef11de 0x6e41d281490032 0x1e42010c0a5034e 0x33ac617817d0706) (w 0x21d4165852d0a72 0x1b646be88ef1012 0x6437d80070c9a 0x69c0dc8021074a)) (q (w 0x2dec0d540218292 0x5263fa88cf196a 0x292010c37f0041 0x6ae30981a78212) (w 0x1ccc181837f0771 0x6ac01080a506b2 0x69c6a288228373 0xfaa0ddc0070372))))) (q (q (q (q (w 0x1bec15d8529162e 0x69c41180190db2 0x98c24a80070372 0x6ae01081ab0376) (w 0x6ac41889cd13d9 0x69c41181ff0c22 0x294003864d0372 0xe5c0a341a786fe)) (q (w 0x2443a385e9116e 0x7dc10485310a7a 0x28a4165829b03de 0x1bec32680a50b3a) (w 0x6cc3fa88cf0db2 0x1c010801b0202 0x1642048c1a70032 0x6842d3854d05aa))) (q (q (w 0x10ac231827d0d2e 0x14a424284c10846 0x4941a782cb106a 0x6c00c84950db2) (w 0x2adc2c841478c52 0x8400c84950db2 0xa046788d7e8343 0x18a416a82f104a2)) (q (w 0x4040d98091028e 0x6437d81a70036 0x29401080070c9a 0x1c3268d490342) (w 0x12143c041478032 0x18a436c8125106a 0x1c08081b30122 0x51c27f88db0032)))) (q (q (q (w 0x51e0d3801b0042 0xd3c1e7825302d9 0x4040d980a5028e 0x6400380210036) (w 0x19341b78091034e 0xb8c00c86fb000e 0x6c0ab88d28123 0xb8c04881a7000e)) (q (w 0xd6418183b88123 0x14a40cb41018e66 0x1c32681910596 0x8424a80910e66) (w 0x51e1bf80190db2 0x2ea0abc15710dd 0x1ffc38f8b4f02ee 0x301c2e38c2f020a))) (q (q (w 0x7fc30881a5177a 0x1bec298853d02ae 0xe941c187910db2 0x404003864d0596) (w 0x6401080a50122 0x16040d38147140a 0x24439980a50652 0x17f2010c37f0042)) (q (w 0x10ba048c663074e 0x1d841ab40a589ea 0x106a080c52100ee 0x11a2082c7ef031a) (w 0x8416586430f62 0x234c29a80190db2 0xb7c00c808b0886 0x64003808b10d2)))))) (q (q (q (q (q (w 0x288c4f341478a6a 0xdac28180330b3a 0x8cc00187f9115a 0x5cc44e805f13ee) (w 0x17ac314806b0c42 0x132400c86d9000e 0xce1c1835f0042 0x27c402fc6430609)) (q (w 0x229407680e50f7e 0x8426480190df6 0x3840198a6b01c2 0xce0a38535000e) (w 0x27c20abc02102fd 0x1bec0108261017a 0x36408240bd8032 0x35c28482510956))) (q (q (w 0x1bb40138cb7017a 0x209c41c821d06b2 0xc19b80210992 0x7ca013c6290032) (w 0x8405ecc750332 0x2fa400c86fb0db2 0x59c27680070a6a 0x1efa013c157004e)) (q (w 0x1bc07782a91032 0xd6416581670c86 0x9c4528831043a 0x132429a8019066e) (w 0x20ba013c1570042 0x454661806310e6 0x20a410e83590dda 0x1be31484c9104e)))) (q (q (q (w 0x1a5c5ab848107ad 0x31b414a86630cd2 0x192c01e8be90e3e 0x180c4f886430c8a) (w 0x1bec36c80070b3a 0xf629a84ed0032 0xcd446286b50209 0x2fac06e80d9150a)) (q (w 0x32dc031880b04a2 0x8741ac86ed1032 0x1bc01e8245113a 0x8426485350c52) (w 0x154c265890c807b 0x1ad435d871f0a9a 0x8743728bbb006a 0xf445288bd0a1a))) (q (q (w 0x1bec36c8021004e 0x22c0a3803302ae 0x14d40038a6b0032 0xce0708146804f) (w 0x17a42f282410e8d 0x1c7c1ed8c6d18ea 0x27c46ac86450c96 0x1b64003859d0c06)) (q (w 0xcdc27680190df6 0x203c0128082807b 0x88c375806702d2 0xf4131836b07f2) (w 0x21ac26484010a06 0xcc43280ed0fca 0x21dc19b81470042 0xf601380190006))))) (q (q (q (q (w 0x219c0d48d7910ed 0x21941a9886f007a 0x6436c80070066 0x32fa019c027028e) (w 0x2194411802102ce 0x9c0198823003a 0x22c01081470992 0xdf408040278032)) (q (w 0xce17180210992 0x1f8c29d805f0595 0x22ac07680e513da 0x21d400c81250066) (w 0x8401382e30992 0xf61ee889e8067 0x11c202fc3790169 0x1d1c1e687971532))) (q (q (w 0x12f4469873908ee 0x301c0498b4d183e 0xb2c46d86450c96 0x1b64003861113ae) (w 0x13d404587f5119e 0x19e171853f0032 0x18a4238803f0d2d 0xa3414888db092a)) (q (w 0xae466c88d3005a 0x190c4dc80fd057e 0xb8c29f80070596 0x184c0338869043a) (w 0x2d401080190116 0xcfa016c0190116 0x275c020874708ee 0x14dc00c86d900cf)))) (q (q (q (w 0x184429f8293169a 0xce43b9406f800e 0x2bac35982c103b6 0xfbc250827b04ee) (w 0x10b421188db008e 0x1254037826308e2 0xf342db85bf0a0a 0x2d3429b82b511a6)) (q (w 0x191401687f5119e 0x1b6430882930c96 0x6437d80070116 0x2642037c2e30a7e) (w 0xdac2158221027a 0x8c4131847107f2 0x12540b788b7018e 0x13c426e88d311b6))) (q (q (w 0xb2c149806f09ae 0xb8c36c80210a7e 0x6404587f5119e 0x2d40038611005a) (w 0x234a037c0190116 0x67410e80fd02e6 0x21a40928021000e 0x22c171806f016a)) (q (w 0x2092016c02d0032 0xe1c24d82490cc6 0xb2c32187330a42 0x6401686d90042) (w 0x1ccc004406f8a7e 0x1bc12b806f005a 0x198c2a68188805b 0x1324399824915a2))))))) (q (q (q (q (q (q (w 0x8400c86d90322 0xc14251406f805a 0x133c38681428107 0x26e404185f10caa) (w 0x64045886902d2 0x20e037802d0042 0x20d41b0834713b5 0x2a540238395113e)) (q (w 0x184c15588d30c52 0x6040c780bf05aa 0xb401080071372 0x22c037889f10d2) (w 0x36a023c0190106 0x20e1e7825b0b4e 0x184427a808d0971 0xc141a181ec811b))) (q (q (w 0x227c2518319042e 0x8432185bf014e 0x184c308808d005a 0x22c03788cf0fea) (w 0x24e0038019008e 0x1c2c26780810191 0x227c25181e50e1a 0x24c16585290666)) (q (w 0xf341e988d3092a 0xb40108613011a 0x1fd44678007008e 0x11e00c808b00de) (w 0x11c045802d0495 0x1bc1ee806f0032 0xb600c80470116 0xada023c7330b01)))) (q (q (q (w 0x1ea44c88081076a 0x85c14781e50d6e 0xac42c088ab05c6 0x1bc17140819156) (w 0x42c0d6402d805a 0x120c3b5855104be 0x6404587870f12 0x841c0802d0a6a)) (q (w 0xb2c32586450116 0x1bec29a85d717d2 0x6436c800709da 0x2c1a0406f805a) (w 0x12dc35883c11492 0x494005cbe916f6 0x175c165864b0c8a 0x2d3430882930df6))) (q (q (w 0x6436c800709da 0x2312046c02d0a6a 0x2d7c45e806706d6 0x64c63a87391016) (w 0x22743f880ed060a 0x192c3228643011a 0x842648be90596 0x18440708b4d0526)) (q (w 0x1b6400384ed0df6 0xe0c01685350032 0x9e013802c80cf 0x192c6038b4d0291) (w 0x13b430882cb0c8a 0x1c03381df016a 0xb429a80190116 0x1ba033c02704ca))))) (q (q (q (q (w 0xa405e406f82ae 0x191437d808b0042 0x1b645f482cb0c96 0x14d400384ed0032) (w 0x11da014c027005a 0x11f42df877d0746 0xec043808f04ee 0x22c0378029006e)) (q (w 0x1844165864b0c8a 0x13b400c802717d2 0xa60168535000e 0x192c322800b1051) (w 0x2d3460386fb0bae 0x184436c84ed0596 0x14d400c8027000e 0xa40958383005a))) (q (q (w 0x14d400384ed17d2 0xa60338027005a 0x77c467812b0c25 0xb400380670052) (w 0x9c13280190116 0x8d4188833c804f 0x2a8400340298e7e 0xee4f688aa806f)) (q (w 0xea019c0330059 0x20dc46180331542 0xce1c18027000e 0xee01380210101) (w 0x3443f14037806e 0x190c325807907a2 0x1c01082cb0586 0x1bec0138809005a)))) (q (q (q (w 0x1cdc2e040678032 0x1be01380070e72 0x1be03780ff11d9 0x167c359849f0fa9) (w 0x1bc200804b0a1a 0x202436c8007024a 0xb4001892f0a12 0x9c461830b0032)) (q (w 0x1b6404882488097 0x12c307890b0032 0x19c29685390e2a 0x24bc37d832b03f2) (w 0x1a2c1858c730006 0x1c01688c30032 0xbd4010802710ea 0x230c01b802110ea))) (q (q (w 0xac2001c0270066 0x21d400188ab1032 0xe01388c3006e 0x1c1858c7300b5) (w 0x9c01988c30006 0x199c12440038076 0x23bc1c180028067 0xe01382e3004e)) (q (w 0x74201bc04d0819 0x1914325897f0a5e 0x2a40cf82cb0b06 0x9c40488371186) (w 0x14ec00c86fb000e 0xb8a003c003005a 0x1e00380270706 0x1f8a01dc37d0005)))))) (q (q (q (q (q (w 0xb2c321830501ca 0xb4001853b0992 0x8445580ed0032 0x1c01d802705c6) (w 0xc01388ee8007 0xa003c5b50007 0x861bf80198d12 0xa013c37700c1)) (q (w 0xf84001402d8c4e 0x12e36980028077 0xa02dc2250005 0x189400140618186) (w 0x1be17d800280cf 0xa03cc74b0005 0x16ac00140818b52 0x22e2ea8002810f))) (q (q (w 0xa046c5d30005 0x172c001408f8b9a 0x24e32c80028123 0xa053c3e50005) (w 0x86c00140bd8c46 0x31e11780028187 0xa064c2270005 0x174400140d1842a)) (q (w 0x366329800281af 0xa06dca830005 0x1c25340dd895e 0x3f62a5800281c3) (w 0xa07fcbe30005 0x2bf400141018f96 0x42e4e28002820b 0xa08ac6e30005)))) (q (q (q (w 0x2b94001412b9376 0x50e2b78002827b 0xa09cc1390005 0x2b6c00141478cfa) (w 0x55e4d980028293 0xa0b3c6c50005 0x13bc001416d8b2e 0x5ce0ca800282df)) (q (w 0xa0bbc1e70005 0x49c0014189865a 0x6363378002824f 0xa0c8c2990005) (w 0x440014193854e 0x6562dd80028023 0x2ca0cbc6750005 0x187c00140b3800e))) (q (q (w 0x6762f980028333 0xa022c0450005 0xf8c00141a183c6 0x69e1698002834b) (w 0xa08ec11d0005 0xf6400141138226 0x3e00780028353 0xa0d5c47f0005)) (q (w 0xc6c00141b983d6 0x62e0c580028377 0xa0e2c3f50005 0xd2400141cf8d4a) (w 0x76e1a2800283a3 0xa0f1c7a50005 0x195c00141e78432 0x7b640d800283d7))))) (q (q (q (q (w 0xa0f9c7030005 0x8ac00141f58b9e 0x15e02b800283ef 0xa0fcc69f0005) (w 0x1c400141fd845a 0x7fe223800280e3 0xa05cc0b90005 0x1740014203963a)) (q (w 0x8161c6800280bb 0xa066c0cd0005 0x27c00140eb81d6 0x1e003815e813f) (w 0x78a001c8050005 0x57e1a6831706fe 0x76e1e7834f03b5 0x2fe20b5c16b0af9))) (q (q (w 0xc8441442078c2a 0x239450282068413 0x28210ac3bd077e 0x28602280a3189e) (w 0x282087c10f10cd 0x28602280a303d2 0x662051c1f90341 0x11413183f90eae)) (q (w 0x440b341e98a12 0x85a10cc045042f 0x10f4022821783d2 0x9543f9421b8146) (w 0x98c0cc809103ce 0xe1c220421d808a 0x79c36187c10a4e 0x8641028199043a)))) (q (q (q (w 0x66621e80450436 0x148403083af1985 0x7d415f8caf03f2 0x18621081f905ea) (w 0x1d5c01284c90571 0x11413183f9032a 0x22942758864804b 0x941be88ab104e)) (q (w 0x81603086b502e2 0x37410dccaf057d 0x442648a5d01bb 0x66610281988443) (w 0x664098837d02e1 0x1afc10e821882e3 0x5c621e81710d6e 0x41e33181070a4d))) (q (q (w 0x3241e2867701be 0x6840ce809102ce 0x12a4368843d0842 0x11410b8509008a) (w 0x37e38686d9087a 0x1af41bf83850965 0x5c413a80df0d6e 0x190c10f806f01bf)) (q (w 0xe1c64440df81be 0x184012850d0f6e 0x1dc29041718a12 0x6660fc82f5057e) (w 0x1e4433082010645 0x4c466b8199021e 0x2a41d281710412 0x56c28b85190db2)))))))) (q (q (q (q (q (q (w 0x934316417181be 0xe1c09041998312 0x282090c50d0f6e 0x4841fc81990462) (w 0x142436c889d0022 0x1464400837b04ea 0x5c406f85170a36 0x28606f852907be)) (q (w 0x23a43e0810701e9 0x3741c281e703fa 0x12a402280110992 0x14243868061004a) (w 0x69c1f440258db2 0x49c055406183ea 0x16cc16b8119145e 0x98c33b83f9032a))) (q (q (w 0x18206fc0450a06 0x18621082f506be 0x1024302803308e9 0x1e2c3cc83f7157e) (w 0x26c1c087850f06 0x219427686fb0c2a 0x227445087ed114a 0x882019c6d91156)) (q (w 0x594083c8c30616 0xe94287815b0066 0x12a406f8061004a 0x96050843d097e) (w 0xce098817f0589 0x291c14b4025804a 0x200c1b683850116 0x54400881670d7a)))) (q (q (q (w 0x112421e804506fe 0x9d425480df0e1a 0x1bc012c0a1004a 0x960128643043e) (w 0x52030c0a303d1 0xae401d83c50522 0x7e417a81f50312 0x18435b8159032e)) (q (w 0xbd410d81f4802b 0x14d4039406183f2 0x190c2f886550596 0x74c02982728143) (w 0x7bc3ab83ef157e 0x11400884c901ba 0x185403083a50db2 0x13b429a85d7169a))) (q (q (w 0x22843f688a510ca 0x18436c88ab113a 0x5fc08340538df6 0x1424012801500a6) (w 0x5601280a10066 0x19c45a5823101f9 0x8fc19e4033808a 0x14e28f80bb0622)) (q (w 0x14c2a8816b04bd 0xeec432830300c3 0xcc452815500a2 0x209c44e87ed0022) (w 0xdec1508649054a 0x6c44f88be90bae 0x1bec1bf84bb0a6a 0x5401286d90152))))) (q (q (q (q (w 0x198c0d689fe8143 0xc0c2908249015a 0x1bec2eb8125074a 0x8e410540a38db2) (w 0x28c432861504e6 0x22943b6879907ee 0xcc3a4871f086a 0x193c1518c750022)) (q (w 0x27c41bf82a10c92 0x22843f684ed0a6a 0x12fc36c88ab113a 0x54012837b0df6) (w 0x1db405140258142 0x1b644f88c750e92 0xce29a84ed0df6 0x540128643043d))) (q (q (w 0x242a00ac01504ea 0xf3443a83ef040e 0x24402d8757032e 0x20dc008818d0286) (w 0x142400a804b008a 0x7dc08a40258152 0x1fca050c04b008a 0x6340a180910552)) (q (w 0x94050837f0022 0x9600a804b008a 0x7dc07683c50119 0x39408581090096) (w 0x114012809186b6 0x16c0d04025802a 0xc6436840a38096 0x36403984a90e1a)))) (q (q (q (w 0x11437d89f10126 0x190c28480150096 0x1240294025804a 0x5f406a8271009e) (w 0xa8432488c518ea 0x305c1bf81b10546 0x31ac66b82090142 0x43c36c86fb0bae)) (q (w 0x14d416586430146 0x190c04882c509da 0x9416285350596 0x1f1200ac015008a) (w 0x9608580e501da 0x190c0fa83cd1ab1 0x32c37d837b13e2 0xb8c276810d113e))) (q (q (w 0x28c01380190093 0xb8c37d89f10c86 0x5600a80278092 0x214055814d0009) (w 0x14e00a8388809f 0x1ce04c81cd0425 0xf12042c03b0115 0x36c085831d020a)) (q (w 0x27c2048c3590096 0x190c276853515da 0x23e06b808f079a 0x6040de80c50045) (w 0x7e41be822905ee 0x54079837b0842 0x14c086889f05c6 0xb8c022808e802b)))))) (q (q (q (q (w 0x12c029842100b6 0x6400a4023802a 0x26400880f4802b 0x60a050c425008a) (w 0x8e00a802300a6 0x56011837f0029 0x79c0f286b70171 0x1adc09e4023832e)) (q (w 0x282029c1e703ca 0x1ccc0b140ab874e 0x7ec21086fb0206 0x16bc14140ad802a) (w 0x1ac24a81cb05f2 0x6c66581f900de 0xb8c210889f081e 0xdec0ee81ce8173))) (q (q (w 0x1a2c23d40bb81f2 0x2e41b980bb0382 0x1cc056c015015a 0x6c01888268173) (w 0xc6171889f081e 0x19401880ab1069 0xc600a80ad0172 0x7d2032c015035d)) (q (w 0x52c0028caf0566 0x642002c18105d2 0x2ae018806503ae 0x4fa056c4d3113d) (w 0x1094022809903b2 0x7640c584c48173 0x2e435b80450132 0x108401880ab0173)))) (q (q (w 0x1bc34e4031802a 0x98c39984950992 0xd8c08140ab802a 0x2d2a05dc031002a) (w 0xd2c00780c5889e 0x98c39980f1092a 0x2aa05dc0150176 0x312055c0bb06f6)) (w 0x15342c880bb8896 0x2fc24a843918ae 0x227427c80ad0df6 0x316171889f081e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,864744459064385564),(1,15234908292),(2,36557826784478010913701233883863154716),(3,29319587369415102032977926),(4,17181352020),(5,10779756646855777417116845290324190242073951223812),(6,15906611296),(7,140753260642406),(8,1908838),(9,12080930968),(10,12214648929),(11,128657491853475),(12,12147540012),(13,5704785945),(14,435784213415814263568765091865),(15,17281931556838599582847256174390353926),(16,12147539997),(17,64987179215151447383834652),(18,828761848514027560),(19,105561639927905),(20,982960056939488508080921034756),(22,15638012073),(24,819754099570163740),(25,321265105900167195553889200325258411089948),(26,13423403111),(27,31435318265738591692201989),(28,212945636025510547506212257796),(29,13758963909),(30,105565197115456),(31,1076488965479981159),(32,6107627605),(33,14362927207),(34,1859686),(35,106109315219508),(36,864790093025296481),(37,2007221),(39,4462672392202211477767654008528924),(40,3578997139462407987212),(41,70126036366779353380782108),(43,905329639316201516),(44,98967321116701),(45,12148088997),(46,900820542130692198),(47,12886376477),(48,53379321546606333045430725090562393689744621577902318392156178399084503154692),(50,106115086934118),(51,1908905),(52,544748024851092709722345013276),(54,756688309946753156),(55,1941548),(56,1153049061714428000),(57,110513871634534),(58,70124486759219517795139687),(59,79724055724060),(60,127558516908076),(61,60755016410209124541104156),(62,1182081069105538072736594773331765972170907654),(63,130307899932826),(64,1925347),(65,1017924028986679398),(66,1062977069167222948),(67,1859747),(68,9445858996502446194784),(69,129757942939812),(70,1099008066618687652),(71,9003056067339631730773),(72,8560176565442911314089),(73,1941709),(74,1581073),(75,19344621101943064459608070),(76,16040050790),(77,810717759163605044),(79,13758963876),(80,11141103718),(81,129754520166502),(82,70122383470058210811371545),(83,13490495621),(84,10201342041),(85,7416460412426960814108),(86,864790094702878772),(87,17281262133321416560663844531669762054),(88,2251602503416454389421705592602649),(89,240186362662729248202232635398),(90,105565196386333),(91,3837319124235667644433),(92,1044945073169285216),(93,8634071620976208412700),(94,1908937),(95,88520954478620),(97,12148056227),(98,4077239754321837533584355871850524),(99,12148056197),(100,11342749829),(101,864790095776718912),(102,9224471033375448555683),(103,105564391800872),(104,11342749859),(107,1099005867595432100),(108,1941739),(109,106115020243113),(110,8707908147867433599020),(112,4021867639112307589164),(113,10268860444),(115,572010484828708889),(116,10268745756),(117,4706016737978061002608241782816809),(119,12147793948),(122,9076870068534930358374),(123,127556637810790),(124,1245249),(126,134155586871497),(127,9003029011653315985493),(128,127556503642156),(129,12953518176),(133,12349513891),(134,1474625),(136,1315885541293500786991428974767345315577217028),(137,824251650810118246),(138,1099002564898988117),(139,1153039711771541600),(142,99517145047084),(143,7969961829223414095968),(145,74356833941526190629372056),(149,106115020169382),(150,633891799114804268322138554464),(152,7896026217644439642164),(153,9076897086833958805682),(154,1067474621144481888),(155,7969961814379738636420),(156,99516876472360),(157,552179290609664534924084453440),(158,9003056067342048198788),(160,69826236817437),(161,129757942816931),(162,59379802611737),(163,1044959371787149476),(164,134156191072420),(167,10403078172),(168,14698111004),(169,4989928379747691700914454547079185),(171,99516070297628),(174,98968060067892),(175,106115154485277),(176,64987179224166896868991112),(177,633895425228112763313156210806),(180,12147957788),(182,13154721836),(183,140753461944521),(185,140751448383532),(186,572010482681241625),(187,15235113005),(189,47832447229977),(191,106108576768044),(192,6493974536619681030188),(194,58336315882933569058078748),(195,819750800901554279),(201,801734203301724323),(202,118210990227558),(205,1427699362033139778),(209,815240603196989468),(210,9003074081740893528233),(212,134156190654633),(213,589330793883379336967978549350),(215,12953051232),(216,67075914178605),(217,105564390883353),(218,88521357131804),(219,7121276477898954121256),(220,7933005275835791097952),(221,130854166012006),(223,106113677860892),(224,105565196386349),(225,12953329692),(226,99517144965148),(227,8781713156154645291153),(232,1098988822144786534),(233,2576158192857875969968924962979846),(234,1067472970534256684),(236,17248010336),(237,9002911928513197318246),(239,864783493941952540),(240,3579082729848781873169),(241,101167217917996),(242,137449892577308),(245,981878188195020844),(246,12349513772),(248,31132275073017152178167814),(249,1153051260469248096),(251,12148056108),(252,11342749740),(253,12215287927),(254,11074052140),(255,73752813807609391480578133),(257,12953493673),(262,1107986675685179542),(263,77379369959565393478533216),(264,121508921245760),(266,109955659407385),(269,8707764031030090301484),(292,8523792494),(294,968384432145981542),(295,98967321157672),(297,100616656707686),(299,12080283677),(300,100616522457190),(304,100067035111527),(305,15638012006),(308,89618653741084),(310,7120826053608142635036),(316,7121163835125805785132),(319,900819436108480536),(322,117660630319190),(325,109964048924744),(326,11745452076),(327,11476951084),(340,12147908636),(343,8117288053044708474908),(344,99516674637852),(348,1062946280492531756),(350,75566940623005555088785586),(351,1062946280089681964),(354,963870384339034196),(357,8523710556),(359,122610244370528),(362,95668316930076),(369,1572948),(370,3800358068347996520473),(371,77379370009135229238321248),(374,11879702572),(375,106114751733918),(378,106114751733804),(380,11879653420),(383,11879456812),(386,1062949029674246188),(388,7084346957107299483693),(394,3837386664484236722211),(408,436897547534540832),(413,3691298838),(452,1581182),(453,12953510032),(455,12953510014),(460,1499262),(463,12282355838),(473,77379443800614570726457440),(475,756693258285949060),(477,414377899861417989),(481,531481937547124774),(482,108312768168068),(484,116009349562500),(485,124805442584708),(487,16577388646),(494,105563384447029),(500,112163609419908),(509,14362935495),(517,16577388670),(519,105565196288045),(522,16846250110),(523,16846119038),(528,15637749862),(536,16040943742),(537,1783450743219552262),(539,16040452222),(540,15771418668),(541,4949356126552369946779799368826924),(543,122606217838688),(545,141300130111585),(546,120407396073604),(549,121510732496924),(551,121509792972828),(554,9445804952206466400352),(559,15952034144965652339037284885606924294),(562,77379443796107671557111836),(567,70730314890226664668135452),(572,12885336109),(583,14027432032),(585,7084364964906322624540),(586,14027399264),(589,14026940512),(590,941364485729419361),(593,864790645129609244),(600,5192881236359259210943741563338780),(605,12080283693),(609,589330189420595642534363709536),(611,9224444015624162623584),(612,12953460780),(615,1053962173263904920),(623,3837251554846148182041),(629,3579051196402905620505),(636,8006792250477536354356),(639,119311441666144),(644,16577650790),(655,262470491963644309505084358662),(656,1581200),(663,4685909893919765954589),(674,121510666272865),(682,9002875898615861289024),(685,810737003636621340),(712,8191345279406278180960),(714,9445732885816805687392),(721,74054639456677372313673846),(747,38387896309796549945917471),(760,15906480172),(762,237703832053155936910962720774),(764,109962437927015),(777,12886147096),(781,1071967224515027046),(789,40878466949001495932560044426695204946),(799,131403116462125),(813,490949537008263206),(815,8523620439),(822,60480052191273),(853,14462634679850527547410),(855,6530611312989726621721),(869,1098979476296196140),(878,163424709797464981081071755273),(889,819752450236145767),(912,574464631271698236443916009613),(921,17248559200),(925,11879563308),(928,74355727132375418508853392),(937,905329640255725705),(941,48384216432669),(947,9482689409512044068908),(954,59929289990221),(966,89070240825351),(968,100059853537308),(979,3837138964855463813125),(980,16845996116),(983,131403519107230),(984,16040058998),(993,74357498213454679251009638),(994,756693807639068712),(998,1153027619828269100),(999,11879653534),(1009,89070240825428),(1012,128654337433645),(1020,810737003167514676),(1024,14698045485),(1025,75566497671433415180894253),(1030,70125113921492577663877265),(1039,788222854529384492),(1047,729666712316706840),(1050,105565331324982),(1203,9076798003793328914582),(1211,108307801612370),(1219,5839167517),(1224,134152768102564),(1238,53332018757661),(1248,5839167556),(1251,1098979476296245411),(1255,106115086336028),(1259,6174728277),(1317,56628540227625),(1322,40134926082070),(1329,382846103252631577),(1330,108308070072405),(1346,50583374045209),(1348,436889298781052953),(1355,752158315597078536),(1364,53332220223570),(1370,130300315967573),(1381,396347005456244744),(1401,3800421139085892444185),(1415,56628540252201),(1427,77379960363470937186582646),(1444,1053962173263904832),(1445,1053962173263806516),(1446,50583441154067),(1469,53332421574741),(1478,25692736069540179337207812),(1485,7099157834924654497212896121626654),(1491,48380659310599),(1497,468400752277372933),(1499,3579082729849251667985),(1501,1098984424232886436),(1524,50583441154115),(1547,6510272597),(1552,382846103252623385),(1570,7379512870086615040028),(1579,69827176415287),(1581,14499438109751106387972),(1584,129203757678755),(1587,396339309344661509),(1594,69826908004443),(1623,13423386765),(1626,864790645130338368),(1632,99516674498588),(1635,59379802636373),(1637,10201079832),(1640,9224362949179656364115),(1697,119988322805682997972582406),(1709,968374536876777616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480901 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x236c05283dd0c25 0xdcc45b837b0046 0x98c05582e3018a 0x2c9a011c031002a) (w 0x4439984c900de 0xde1ea80368157 0xf22029c04500a5 0x31636484ab03ca)) (q (w 0x12040d582ed0d2d 0x13401b841107de 0xde037801107aa 0xc4c62d81790d55) (w 0x3d4119833d0676 0x228402288ad0a12 0x3dc0d5404d8fda 0xdc02684bf07f6))) (q (q (w 0x1bc62b871d0cc6 0x1bec30a84f10022 0x227445288650036 0xb8c0fd889f081e) (w 0x2fc5318612806f 0x1eec5cd404d831e 0xcac6108acb1a86 0xf74309805502f6)) (q (w 0x21a418586fb09e2 0x22dc46787f511a6 0x194171803706e6 0xc40fd80150046) (w 0x4403980b88047 0x115201bc0150063 0x19604c81d900de 0x1fe2039c0110171)))) (q (q (q (w 0x9a42ad40d581c6 0x22ac01b840f015a 0x8c1c440378046 0x196032807281bf) (w 0x8c01b80df08f2 0x540554023802a 0x1bec1bc889f06fe 0x19201bc02303f6)) (q (w 0x5401b8031081e 0xc41be80228063 0xc603780dc8047 0x12540b7800f0985) (w 0x26400881d90172 0x93446d400f808a 0x155430984a3014a 0xb8c210804b06ee))) (q (q (w 0x16c2108045028e 0x71441a40198032 0x108406b80910032 0x8c025805b008a) (w 0xca402382e28033 0x6405186430282 0x51a00cc023002a 0x1bec36c810302c6)) (q (w 0x40a01bc0450e66 0xde0088037065e 0x21a40d981571995 0xd9408584a2808f) (w 0x6401b816901f2 0x124a00cc0150046 0x8400c403786ee 0x68c25140198046))))) (q (q (q (q (w 0x5400c800e8047 0x1dc3b382ae802b 0x5200cc7cd0a42 0x1ce02480658706) (w 0x22a03bc37b02fd 0x6ea048c0a703fa 0x26600a86d90f62 0x98c04c80eb10d1)) (q (w 0x1c8440f409981f2 0x7e40da82d50f5e 0x94c0dd8421000a 0xb6c54b820c800b) (w 0x13452a818101f6 0x21a41b3861500aa 0xdec04c88d3000a 0xb8c44f82110c26))) (q (q (w 0x3e400a83cf00ca 0x19405a400580e6 0xe3c002c0f9000a 0x94c0504055802a) (w 0x1400a810d03be 0xdf4002800f00aa 0x1602a82e3015a 0x128426e854d0c55)) (q (w 0x6e424a88ad0b22 0x441e7804509f2 0x15402980d480ab 0x4421c80bb01d2) (w 0x1bec0248377017e 0x44a024c2e3113e 0xf72029c05d00d6 0x14032804906e6)))) (q (q (q (w 0x126032805f002a 0x194007810d03bd 0x12400a800500a6 0x9a002c06500be) (w 0x48a013c0150706 0x94c0ed834f032a 0x12618b804b079e 0x1a0c027813308c9)) (q (w 0x50c6308017001a 0xdc06182590c36 0x125404180fd05aa 0xc5c1e7804500f2) (w 0x12c0e882630706 0x137c11987c2806f 0xf3c022801100f2 0xdc14586150db2))) (q (q (w 0x184c0138049008e 0x5a400280150706 0x6c6654011800a 0x441c782e303be) (w 0x3c00a80050092 0x3e00281690022 0x3a008c0ff198d 0x117a002c0050042)) (q (w 0x20415e400f85ba 0x203200ac6c70d9a 0x2c3c002401b830e 0xb42f880848043) (w 0x6c290402783f2 0xbd400dc02d070a 0x203201bc00503f2 0x1161b6852104c2)))))) (q (q (q (q (q (w 0x1ea401bc1e5006d 0xdec0108875004e 0x861c188c31156 0xac400483af0215) (w 0x54402240098042 0x1b0436386cd002a 0x56002802d011e 0x9c00a86b7006d)) (q (w 0x66a00ac2f503f2 0x331c1c087750c5e 0x14d427683a50a1e 0x6404f85448043) (w 0x13b45f4802103aa 0x7bc05840198a6a 0x219433681c30032 0x10041d2889d104e))) (q (q (w 0x14004801506c6 0x541d2826c802b 0xdb200ac3830012 0x1484180880d0fd2) (w 0x1c34224802d064a 0xe140c3401982a2 0x111417780630506 0x20040168019070e)) (q (w 0x3242224019800a 0x66400801901a2 0x148200dc01b0009 0x4e009801b0602) (w 0x14841b6863f038d 0x69200dc70b00fe 0x1b1c35b86f9156a 0x53c00d8b4b1006)))) (q (q (q (w 0xb41bd87f902ba 0x4c06480d10032 0x209c0f888648027 0x1444e88a10fda) (w 0x54004801306f6 0xc08a40138706 0xaa40fb804b01de 0x22c04883c4802b)) (q (w 0x7dc03780bd0286 0x21c07783ca8033 0xaa400c401b8552 0x36c366808e8043) (w 0x9e025802d00b6 0xb6025801b011d 0x30c09c878d03e1 0xb41548005018e))) (q (q (w 0x841d280bd0f22 0xde29a84ed17d2 0x9cc1c482a10595 0x14d405e802d03de) (w 0x208c11e80050c16 0x8401380371052 0xc5400f4027800a 0x1e3430581450542)) (q (w 0x31c6608139105e 0x2eec154810b03de 0x14d40108027069a 0x4c00284ed0096) (w 0x38c3f140098012 0x1a5c24687a903ca 0x24443a866d0cc6 0x1bc26480bd0f22))))) (q (q (q (q (w 0xe0c0028057074a 0x1ac18180748027 0x7e00280bd06be 0x2192009c4bb0025) (w 0x382010c3a504f2 0xb2c63a80278eea 0x1e4433683890cca 0x13b401086db074a)) (q (w 0x13b45f480050a6a 0x6fc00980570a6a 0x132403d838a8043 0x240108009037e) (w 0x7e00f824e8043 0x14305865b0595 0x273c11e8389006f 0x7e0028535003e))) (q (q (w 0x1161aa875302c1 0xdec456865f071d 0x840df801f008a 0x240b480090026) (w 0x4e01d846c8013 0x40c1c486fb02c5 0x1405e87330db6 0x2272004c009003f)) (q (w 0x1fb441388ab0166 0x2425f837d1142 0xee10180218706 0x19a41e186dd1495) (w 0x182c36d866d047a 0x2d340884047800a 0x4bc02388b91186 0x6dc3058c670252)))) (q (q (q (w 0x1bec1bf85d703c6 0xc6436d819f0a76 0xe24023c0050152 0x1ac419e4049897e) (w 0x20dc411823d1552 0x1b6c05480491052 0x24200803b000a 0x24010815f0042)) (q (w 0x209c003889c8043 0x95c1be88a10fda 0xdf454288ac800f 0x305c41c403b8a76) (w 0x2401082570076 0xb144eb80468077 0x10041c4815f0a76 0x261c41c40498012))) (q (q (w 0x840048049106e 0xdfc02b40218076 0x2dec013403b8012 0xdfc33684ed0cca) (w 0x1c5c450889d1156 0x1429d86fb06fa 0x35a013c0590712 0x4dc053802f017a)) (q (w 0x168c0e487410d9a 0xd5402286f70236 0x140c004803b004e 0x10ea013c0050db6) (w 0xdfc072810b01da 0x1004017c35b0096 0x9e0108009004e 0x9c1c4837d0261))))))) (q (q (q (q (q (q (w 0x7b2013c3830012 0xbc013403b86b6 0x7c00480210802 0x7e16b803e8013) (w 0x7e415c82610501 0xc2010c00500de 0xbd4013c1f900ce 0x11625d80318012)) (q (w 0x137c1728095012d 0x19b411e81750cd2 0x219444e88a5104e 0x242fc83a50fda) (w 0x2c3c43a4049800a 0x1402288ab1186 0x14403040458706 0x6c41508649054a))) (q (q (w 0x1240338303004e 0x1c0ba83bb0c86 0x209c04d86fb0a6a 0x22843f6889d114a) (w 0x1b8402284ed0012 0xe0c0228077000a 0x2bc19880e0800f 0x1bec29a85d718ea)) (q (w 0xa2013c0050dc2 0x1b840e984331766 0x143368669047a 0xa42438bb68053) (w 0x19a43328027169a 0x228444e866d047a 0x13b42eb82cb0fda 0x1b8437d85350c12)))) (q (q (q (w 0xc41c1800510ca 0x244528125074a 0xa60338032804f 0xa4432823d006d) (w 0x9c1bf8383139e 0x228429a82cb0c86 0xdf40c24027800a 0x1140038027074a)) (q (w 0x1c022802706f6 0x20b2003c1af0712 0x1c1c44027842a 0xa610d808c800f) (w 0xd644e382a91889 0xc6003804b0012 0x2400380151215 0xdc296807c802b))) (q (q (w 0x19b43328175002a 0x8f43ff88e50bf2 0x14004803110de 0x56003800904fe) (w 0x540738047000d 0xbc00488bd1062 0x1c00488bd002a 0xac41e281fe802b)) (q (w 0x4e419a80ef0d9a 0x1c02582a90216 0xac09587c4805f 0xae415f831d04c2) (w 0x1bc26486cb03c6 0x14003804b03ee 0x1c0db802f06fe 0xc09e402b8df6))))) (q (q (q (q (w 0x12c004806701da 0xd6c01280e500b6 0xa2012c02b000e 0x12c004806f0992) (w 0xa6003801b03ee 0xdc29a84df106d 0xa411e80150c1a 0x1401283a50f22)) (q (w 0x3bc00180108053 0x147a001c04b0552 0x2e9c0f083310a5e 0x1994334853b033e) (w 0xf540054011800a 0x20dc4d68b4d0eea 0x9c33686650022 0x13dc2eb82cb0012))) (q (q (w 0x1437086fb0a76 0x2454488288013 0x2600a8029004a 0x1a005c00702d2) (w 0x2c004837f0076 0x7c0024007835e 0xe0c00383888013 0x2e17c801c800f)) (q (w 0x4603382f90041 0xdec0088b0f019d 0xb8c056883506c2 0x702008c007000a) (w 0x1c0654015800e 0x7c000800a803f 0x6003837d002a 0x60415c828d05a9)))) (q (q (q (w 0x2e03781f905f2 0x17d40c0823b0d5d 0xdf45318c21009a 0x1c00287f506f6) (w 0xe5416a8180803f 0x13fc062811f0e76 0x7c14580bd0122 0xc7c03786f702a6)) (q (w 0x33c30583670022 0xdf41bd84f50016 0x3e405686130002 0x46002800705c6) (w 0x109c03683b700d1 0x1bc24a80bd0122 0xfc405b801e8043 0xf34010828b14c6))) (q (q (w 0x4414280431382 0xdec00580cf0c16 0x2b4000821106fa 0x184c17180f909ea) (w 0x1272000c007000a 0x2404e8283083a 0x5cc34a845b007e 0x19c037816d05f2)) (q (w 0x13d40014009800a 0x6a4004837f0a6a 0x4025861300b6 0xe003844305c6) (w 0xa2c1e680bd0201 0x77c1bf84eb135a 0x43098003019e 0xe00380f905c6)))))) (q (q (q (q (q (w 0x25da004c01b00f1 0xdb40bb80d719a2 0x12c18c870d02a2 0x4622584f500b6) (w 0x24c00fc1430045 0xb8c3098011099e 0x2402581a90006 0x46003800100ce)) (q (w 0x14fc27a8a6502d9 0x184c171801106fe 0x10f40f54011800e 0x2341f48caf051e) (w 0x6c07780190046 0x12c0fb806f0552 0x1c340664019800e 0x12e44e0849f050a))) (q (q (w 0x3f40a483cd002e 0x8c04380c301ae 0x20d427a804b017a 0x184c000801903e2) (w 0xb8c00880cf0fea 0x1400380f9119e 0x1acc0698038802f 0x2dc5c683f10bba)) (q (w 0x295400785f50f4e 0x8ec11b8a631842 0x1b8400b828b09be 0x7c430586fb09ea) (w 0x184c00080030032 0xb8c00880cf0fea 0x1c00280f9119e 0x38433282488003)))) (q (q (q (w 0x104165837f0eea 0x13d446780010a7e 0x184c37082e301f2 0x2a000c007000a) (w 0xbe4004889f003a 0x20ac171826500ce 0x10fc39d4003800e 0x2f424a81f30962)) (q (w 0x45a004c1d900de 0x63c0c083b305fe 0x241458a630276 0x640ec889f0422) (w 0xb8c001886903be 0x1c00280011056 0xb8c27a875a8007 0xc415816d079a))) (q (q (w 0xe641b24009800e 0x241be889f03da 0xe00380030002 0xbc43e782d5041d) (w 0x5402d802c8013 0xdfc00381df00ce 0x2e00382e30006 0xeca004c1d90011)) (q (w 0x10dc16782e705aa 0x1c434d80d9099e 0x76424a80090d3a 0x133a004c0070002) (w 0x1c004809f0896 0x3e003801e8013 0x10dc34282d50259 0x46000813503b2))))) (q (q (q (q (w 0x22445b8af30509 0x133c20b8011098e 0xa2c09d800f0126 0x12c0d4805b0012) (w 0xc4158067002a 0x400581d905c6 0x1192004c007000a 0x113c009400f859e)) (q (w 0xc24060800f1692 0x7cc3498431086e 0x1c24a80bd03b2 0x165421b82d4801f) (w 0x133c20b82cf098e 0x3c006809301b2 0x1c00081d9092a 0x10c420a84c6801b))) (q (q (w 0x1c225846e801f 0x356c4b384ce8023 0x16541d9849b091e 0xe7c16a800f0022) (w 0x3414580350276 0x21a40f888b70816 0xc3fa88cf0012 0x2c0ec82e31056)) (q (w 0xdfc00280070002 0xf2000c0f90006 0xe0038001021a 0x12004c3510001) (w 0x39400040058de6 0x3607680008017 0x1e00080071969 0x600181690001)))) (q (w 0x4740b6800d0789 0x64a005c0030016 0x24182828f000a 0x12c18c8991000e) (w 0xc005806f03ee 0xc1bc80008007 0x106fe 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h30 h56 h58 h60 h62 h64 h74 h93 h95 h106 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480901 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3916,(R u1 Z5 1),(R u1 Z5 1)⟩,Z878,Z1818,Z2647⟩,⟨⟨Z293,Z3999,Z293,Z293⟩,Z1018,Z2011,(R u120 Z2886 120)⟩,⟨⟨Z497,Z4094,Z497,Z497⟩,Z1225,Z2256,(R u57 Z3116 57)⟩,⟨(R u95 (R u71 Z739 71) 95),(R u30 (R Z1521 u29 29) 30),(R (R Z2460 u64 64) u176 176),Z3559⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3939,(R u1 Z45 1),(R u1 Z45 1)⟩,Z903,Z1864,Z2683⟩,⟨⟨(R u71 Z327 71),Z4020,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u30 Z1091 30),(R u57 Z2067 57),(R u57 Z2920 57)⟩,⟨⟨Z540,Z4119,Z540,Z540⟩,(R u121 Z1276 121),(R u101 Z2316 101),(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z773,(R u95 Z1598 95),(R u57 Z2497 57),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3959,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z932,(R u101 Z1895 101),Z2748⟩,⟨⟨(R u71 Z363 71),Z4040,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1135 7),Z2188,(R u121 Z2936 121)⟩,⟨⟨(R u74 Z588 74),Z4147,(R u74 Z588 74),(R u74 Z588 74)⟩,(R (R Z1365 u28 28) u155 155),Z2359,Z3323⟩,⟨Z797,(R u37 (R u1 Z1677 1) 37),(R (R Z2562 u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨Z182,Z3979,Z182,Z182⟩,Z968,(R u101 Z1936 101),(R Z2804 u126 126)⟩,⟨⟨(R u65 Z431 65),Z4074,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1194,(R u60 Z2229 60),(R u57 Z3010 57)⟩,⟨(R u74 Z683 74),(R Z1443 u124 124),Z2408,Z3430⟩,⟨(R u65 Z840 65),Z1750,(R Z2615 u179 179),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3921 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,Z883,(R Z1839 u164 164),(R u60 Z2655 60)⟩,⟨⟨(R u7 Z304 7),Z4004,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1022,(R Z2034 u56 56),(R u120 Z2891 120)⟩,⟨⟨Z509,Z4104,Z509,Z509⟩,Z1229,(R (R Z2272 u106 106) u124 124),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u95 (R u71 Z748 71) 95),(R u95 (R u93 Z1583 93) 95),Z2473,Z3603⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3943,(R u65 Z65 65),(R u65 Z65 65)⟩,Z907,Z1868,(R u120 Z2692 120)⟩,⟨⟨(R u71 Z332 71),Z4024,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1106,(R u121 Z2102 121),(R u57 Z2924 57)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z4123,(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,Z1288,Z2329,(R u95 Z3257 95)⟩,⟨Z777,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u121 Z2519 121),Z3668⟩⟩,⟨⟨⟨Z155,Z3963,Z155,Z155⟩,Z943,(R u101 Z1901 101),(R u62 Z2762 62)⟩,⟨⟨(R u71 Z368 71),Z4044,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1161 71),(R Z2195 u171 171),(R u121 Z2940 121)⟩,⟨⟨(R (R Z623 u5 5) u29 29),Z4157,(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,(R u95 Z1384 95),(R (R Z2380 u106 106) u126 126),Z3328⟩,⟨Z801,(R u101 (R u65 Z1703 65) 101),(R (R Z2567 u58 58) u178 178),Z3814⟩⟩,⟨⟨⟨Z186,Z3984,Z186,Z186⟩,Z974,(R u101 Z1940 101),Z2824⟩,⟨⟨(R u74 Z477 74),Z4082,(R u74 Z477 74),(R u74 Z477 74)⟩,Z1209,(R u60 Z2233 60),(R u57 Z3014 57)⟩,⟨(R u74 Z691 74),(R u95 (R u93 Z1487 93) 95),Z2414,Z3472⟩,⟨(R u65 Z851 65),(R Z1760 u106 106),(R Z2620 u179 179),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3925,(R u65 Z26 65),(R u65 Z26 65)⟩,Z891,(R Z1844 u164 164),(R u60 Z2662 60)⟩,⟨⟨(R u7 Z314 7),(R Z4008 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u93 Z1058 93),Z2052,(R u120 Z2903 120)⟩,⟨⟨Z519,Z4108,Z519,Z519⟩,(R u57 Z1250 57),(R u37 Z2278 37),(R u62 (R u30 Z3167 30) 62)⟩,⟨Z759,(R u95 Z1588 95),Z2483,Z3633⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3948,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z914,(R u37 Z1875 37),(R u37 Z2706 37)⟩,⟨⟨(R u7 Z340 7),Z4028,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1114,Z2122,(R u57 Z2928 57)⟩,⟨⟨(R u74 Z573 74),(R Z4133 u106 106),(R u74 Z573 74),(R u74 Z573 74)⟩,(R u74 Z1330 74),(R u62 Z2335 62),Z3300⟩,⟨Z782,(R u95 Z1641 95),(R u121 Z2532 121),Z3696⟩⟩,⟨⟨⟨Z159,Z3968,Z159,Z159⟩,Z950,(R u37 Z1907 37),(R Z2776 u56 56)⟩,⟨⟨Z387,Z4066,Z387,Z387⟩,(R u95 (R u71 Z1169 71) 95),Z2220,(R u121 Z2945 121)⟩,⟨(R u93 Z635 93),Z1423,Z2385,Z3382⟩,⟨Z809,Z1724,Z2591,Z3823⟩⟩,⟨⟨⟨Z191,Z3988,Z191,Z191⟩,(R (R Z991 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),(R u120 Z2833 120)⟩,⟨⟨(R (R u74 Z488 74) u106 106),(R Z4086 u106 106),(R (R u74 Z488 74) u106 106),(R (R u74 Z488 74) u106 106)⟩,(R u120 Z1215 120),(R u60 Z2237 60),(R u121 Z3038 121)⟩,⟨(R u7 Z710 7),(R u30 Z1512 30),Z2430,Z3495⟩,⟨Z865,Z1773,Z2638,Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3929,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z897,Z1852,Z2676⟩,⟨⟨(R u71 Z319 71),Z4012,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1076,(R u120 Z2056 120),(R u120 Z2909 120)⟩,⟨⟨Z526,(R Z4115 u106 106),Z526,Z526⟩,(R u121 (R u93 Z1268 93) 121),(R u101 Z2307 101),Z3211⟩,⟨Z768,(R u95 (R u93 Z1592 93) 95),Z2487,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3952,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z922,(R u101 Z1889 101),(R u101 Z2732 101)⟩,⟨⟨(R u7 Z344 7),Z4036,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1124 u94 94),(R (R (R Z2141 u10 10) u58 58) u170 170),(R u121 Z2932 121)⟩,⟨⟨Z581,Z4140,Z581,Z581⟩,Z1355,(R u62 Z2343 62),Z3318⟩,⟨Z791,(R Z1658 u94 94),Z2548,Z3752⟩⟩,⟨⟨⟨Z163,Z3972,Z163,Z163⟩,Z958,(R u37 Z1913 37),(R u120 Z2791 120)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4070 u106 106),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u95 (R u71 Z1175 71) 95),Z2224,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z647 u69 69),Z1431,Z2394,Z3388⟩,⟨(R u1 Z823 1),Z1729,Z2601,Z3866⟩⟩,⟨⟨⟨Z288,Z3992,Z288,Z288⟩,(R (R Z995 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R u120 Z2841 120)⟩,⟨⟨(R (R u74 Z492 74) u106 106),Z4090,(R (R u74 Z492 74) u106 106),(R (R u74 Z492 74) u106 106)⟩,(R u120 Z1221 120),Z2241,Z3105⟩,⟨(R u7 Z723 7),(R u62 (R u30 Z1516 30) 62),Z2437,Z3524⟩,⟨Z873,Z1799,Z2643,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3918,(R u1 Z6 1),(R u1 Z6 1)⟩,Z879,Z1822,(R u60 Z2649 60)⟩,⟨⟨(R Z295 u69 69),Z4000,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1019,Z2022,(R u120 Z2887 120)⟩,⟨⟨Z499,Z4101,Z499,Z499⟩,(R u120 Z1226 120),Z2258,(R u57 Z3117 57)⟩,⟨(R u71 Z740 71),(R u95 (R u93 Z1580 93) 95),(R (R Z2461 u64 64) u176 176),Z3599⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),Z3940,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z904,Z1865,(R u120 Z2685 120)⟩,⟨⟨(R u71 Z328 71),Z4021,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u30 Z1094 30),(R u57 Z2070 57),(R u57 Z2921 57)⟩,⟨⟨Z541,Z4120,Z541,Z541⟩,(R u121 Z1277 121),(R u101 Z2317 101),(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z774,(R u95 Z1604 95),(R u57 Z2503 57),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3960,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z935,(R u101 Z1896 101),Z2753⟩,⟨⟨(R u71 Z364 71),(R Z4041 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1139 7),(R Z2191 u171 171),(R u121 Z2937 121)⟩,⟨⟨Z589,Z4148,Z589,Z589⟩,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2370,Z3324⟩,⟨Z798,(R u37 (R u1 Z1678 1) 37),(R (R Z2563 u58 58) u178 178),Z3767⟩⟩,⟨⟨⟨Z183,Z3980,Z183,Z183⟩,Z969,(R u101 Z1937 101),Z2806⟩,⟨⟨(R u74 Z467 74),Z4078,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1199,Z2230,(R u57 Z3011 57)⟩,⟨(R u74 Z685 74),(R Z1444 u124 124),Z2409,Z3446⟩,⟨(R u65 Z843 65),Z1751,(R Z2616 u179 179),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3922 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,Z884,(R Z1840 u164 164),(R u60 Z2656 60)⟩,⟨⟨(R u7 Z305 7),Z4005,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1048 u5 5) u29 29),(R Z2035 u56 56),(R u120 Z2896 120)⟩,⟨⟨Z512,(R Z4105 u106 106),Z512,Z512⟩,(R u57 Z1239 57),(R (R Z2273 u106 106) u124 124),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u71 Z749 71),(R u95 Z1584 95),Z2475,Z3604⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3945,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z908,Z1869,(R Z2697 u124 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4025 u106 106),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1108,(R u121 Z2106 121),(R u57 Z2925 57)⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z4130,(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2330,Z3258⟩,⟨Z778,(R u95 Z1637 95),(R u121 Z2523 121),Z3670⟩⟩,⟨⟨⟨Z156,Z3965,Z156,Z156⟩,Z945,(R u101 (R Z1904 u69 69) 101),(R u62 Z2770 62)⟩,⟨⟨(R u71 Z369 71),Z4045,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u95 (R u71 Z1163 71) 95),Z2217,(R u121 Z2942 121)⟩,⟨⟨(R u93 Z628 93),Z4161,(R u93 Z628 93),(R u93 Z628 93)⟩,Z1391,(R (R Z2381 u106 106) u126 126),Z3351⟩,⟨Z802,(R u101 (R u65 Z1704 65) 101),Z2588,Z3820⟩⟩,⟨⟨⟨Z187,Z3985,Z187,Z187⟩,Z976,(R u101 Z1941 101),(R Z2827 u56 56)⟩,⟨⟨(R u74 Z478 74),Z4083,(R u74 Z478 74),(R u74 Z478 74)⟩,Z1210,Z2234,(R u57 Z3015 57)⟩,⟨(R u74 Z696 74),(R u95 (R u93 Z1488 93) 95),Z2415,Z3473⟩,⟨(R u65 Z856 65),(R Z1762 u106 106),Z2632,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3926,(R u65 Z31 65),(R u65 Z31 65)⟩,Z892,Z1845,Z2663⟩,⟨⟨(R u7 Z315 7),Z4009,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u93 Z1060 93),(R u120 Z2053 120),(R u120 Z2906 120)⟩,⟨⟨Z522,Z4109,Z522,Z522⟩,(R u57 Z1251 57),(R u37 Z2281 37),(R u62 (R u30 Z3168 30) 62)⟩,⟨Z762,(R u95 Z1589 95),Z2484,Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3949,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,(R u37 Z1879 37),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z341 7),Z4029,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1118,Z2128,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u74 Z574 74),(R Z4134 u106 106),(R u74 Z574 74),(R u74 Z574 74)⟩,(R u74 Z1334 74),Z2340,(R u120 Z3310 120)⟩,⟨Z787,(R u95 Z1642 95),Z2537,Z3701⟩⟩,⟨⟨⟨Z160,Z3969,Z160,Z160⟩,Z952,(R u37 Z1908 37),(R u120 Z2780 120)⟩,⟨⟨(R u1 Z401 1),Z4067,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1171 71),Z2221,(R u121 Z2981 121)⟩,⟨(R u93 Z637 93),Z1425,Z2388,Z3384⟩,⟨Z811,Z1726,Z2592,Z3824⟩⟩,⟨⟨⟨Z264,Z3989,Z264,Z264⟩,(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),(R u120 Z2834 120)⟩,⟨⟨(R (R u74 Z489 74) u106 106),Z4087,(R (R u74 Z489 74) u106 106),(R (R u74 Z489 74) u106 106)⟩,(R u120 Z1217 120),Z2238,(R u121 Z3039 121)⟩,⟨(R u7 Z714 7),(R u62 (R u30 Z1513 30) 62),Z2432,Z3500⟩,⟨Z866,Z1787,Z2639,Z3906⟩⟩⟩,⟨⟨⟨⟨Z35,Z3930,Z35,Z35⟩,Z899,Z1853,Z2677⟩,⟨⟨(R u71 Z320 71),Z4016,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u30 Z1081 30),(R u120 Z2057 120),(R u120 Z2910 120)⟩,⟨⟨Z529,Z4116,Z529,Z529⟩,(R u121 Z1270 121),(R u101 Z2310 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z769,(R u95 (R u93 Z1594 93) 95),Z2488,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3953,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z924,(R u101 Z1890 101),(R u101 Z2734 101)⟩,⟨⟨(R Z360 u136 136),Z4037,(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z1126 u94 94),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u121 Z2933 121)⟩,⟨⟨(R u74 Z583 74),Z4141,(R u74 Z583 74),(R u74 Z583 74)⟩,(R (R (R Z1362 u28 28) u31 31) u155 155),(R u62 Z2345 62),Z3319⟩,⟨Z794,Z1659,Z2553,Z3753⟩⟩,⟨⟨⟨Z164,Z3973,Z164,Z164⟩,Z961,(R u101 Z1932 101),(R u120 Z2792 120)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4071,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1182,Z2225,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z652,Z1432,Z2401,Z3390⟩,⟨(R u1 Z825 1),Z1732,Z2607,Z3868⟩⟩,⟨⟨⟨Z289,Z3993,Z289,Z289⟩,(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z1997 71) 101),Z2843⟩,⟨⟨Z493,Z4091,Z493,Z493⟩,Z1222,(R u60 Z2242 60),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R (R Z728 u31 31) u143 143),(R u62 (R u30 Z1518 30) 62),Z2444,Z3545⟩,⟨Z875,Z1813,Z2644,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3919,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z880,Z1828,Z2650⟩,⟨⟨(R Z296 u69 69),Z4002,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1020,Z2026,(R u120 Z2888 120)⟩,⟨⟨Z500,Z4102,Z500,Z500⟩,(R u120 Z1227 120),Z2267,(R u121 Z3142 121)⟩,⟨(R u95 (R u71 Z745 71) 95),(R u95 (R u93 Z1581 93) 95),Z2462,Z3601⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3941,(R u65 Z62 65),(R u65 Z62 65)⟩,Z905,Z1866,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z330 71),Z4022,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u30 Z1096 30),(R u57 Z2074 57),(R u57 Z2922 57)⟩,⟨⟨Z546,Z4121,Z546,Z546⟩,(R u121 (R u93 Z1279 93) 121),(R u101 Z2320 101),(R u95 Z3244 95)⟩,⟨Z775,Z1606,Z2511,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3961,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z938,(R u101 Z1898 101),(R u62 Z2758 62)⟩,⟨⟨(R u71 Z365 71),Z4042,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1148 7),(R Z2193 u171 171),(R u121 Z2938 121)⟩,⟨⟨Z597,Z4152,Z597,Z597⟩,(R u95 Z1372 95),(R (R Z2376 u106 106) u126 126),Z3325⟩,⟨Z799,(R u101 (R u65 Z1692 65) 101),(R (R Z2565 u58 58) u178 178),Z3769⟩⟩,⟨⟨⟨Z184,Z3981,Z184,Z184⟩,Z970,(R u101 Z1938 101),Z2817⟩,⟨⟨(R u74 Z469 74),Z4079,(R u74 Z469 74),(R u74 Z469 74)⟩,(R Z1205 u56 56),(R u60 Z2231 60),(R u57 Z3012 57)⟩,⟨Z687,(R Z1445 u124 124),Z2411,Z3469⟩,⟨(R u65 Z847 65),Z1754,(R Z2618 u179 179),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3923,(R u65 Z23 65),(R u65 Z23 65)⟩,Z885,(R Z1842 u164 164),Z2657⟩,⟨⟨(R u7 Z306 7),Z4006,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u93 Z1051 93),(R u120 Z2049 120),(R u120 Z2900 120)⟩,⟨⟨Z514,Z4106,Z514,Z514⟩,(R u57 Z1244 57),(R (R Z2275 u106 106) u124 124),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u95 (R u71 Z751 71) 95),(R u95 Z1585 95),Z2480,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3946,(R u65 Z68 65),(R u65 Z68 65)⟩,Z909,Z1870,Z2700⟩,⟨⟨Z334,Z4026,Z334,Z334⟩,Z1109,(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4131,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R u74 Z1317 74),(R u62 Z2332 62),(R u120 Z3298 120)⟩,⟨Z779,(R u95 Z1638 95),(R u121 Z2525 121),Z3689⟩⟩,⟨⟨⟨Z157,Z3966,Z157,Z157⟩,Z947,Z1905,(R u62 Z2771 62)⟩,⟨⟨(R u71 Z370 71),Z4049,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1165 71),Z2218,(R u121 Z2943 121)⟩,⟨Z629,Z1421,Z2382,Z3352⟩,⟨Z803,Z1712,Z2589,Z3821⟩⟩,⟨⟨⟨Z188,Z3986,Z188,Z188⟩,Z980,Z1957,(R Z2829 u56 56)⟩,⟨⟨(R u74 Z480 74),Z4084,(R u74 Z480 74),(R u74 Z480 74)⟩,(R u120 Z1212 120),(R u60 Z2235 60),(R u121 Z3036 121)⟩,⟨(R Z702 u94 94),(R (R u93 Z1498 93) u94 94),Z2418,Z3475⟩,⟨Z859,(R Z1763 u106 106),Z2633,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3927,(R u65 Z32 65),(R u65 Z32 65)⟩,Z894,Z1849,(R u60 Z2667 60)⟩,⟨⟨(R u7 Z316 7),Z4010,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u93 Z1067 93),(R u120 Z2054 120),(R u120 Z2907 120)⟩,⟨⟨Z523,Z4113,Z523,Z523⟩,(R Z1256 u29 29),(R u37 Z2287 37),(R u62 (R u30 Z3178 30) 62)⟩,⟨Z764,(R u95 (R u93 Z1590 93) 95),Z2485,Z3641⟩⟩,⟨⟨⟨Z88,Z3950,Z88,Z88⟩,Z919,(R u37 Z1880 37),(R Z2722 u181 181)⟩,⟨⟨(R u7 Z342 7),Z4033,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1121,(R (R Z2138 u58 58) u170 170),(R u121 Z2930 121)⟩,⟨⟨(R u74 Z575 74),(R Z4135 u106 106),(R u74 Z575 74),(R u74 Z575 74)⟩,(R Z1336 u94 94),(R u62 Z2341 62),(R (R Z3313 u124 124) u126 126)⟩,⟨Z788,Z1650,Z2541,Z3703⟩⟩,⟨⟨⟨Z161,Z3970,Z161,Z161⟩,Z954,(R u37 Z1910 37),(R u120 Z2783 120)⟩,⟨⟨(R u1 Z402 1),Z4068,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u95 (R u71 Z1172 71) 95),Z2222,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨(R u93 Z641 93),Z1426,Z2389,Z3385⟩,⟨(R u1 Z814 1),Z1727,Z2593,Z3825⟩⟩,⟨⟨⟨Z285,(R Z3990 u106 106),Z285,Z285⟩,(R Z993 u148 148),(R u37 (R u7 Z1973 7) 37),(R u120 Z2837 120)⟩,⟨⟨(R (R u74 Z490 74) u106 106),Z4088,(R (R u74 Z490 74) u106 106),(R (R u74 Z490 74) u106 106)⟩,Z1219,(R u60 Z2239 60),(R u121 Z3040 121)⟩,⟨(R u7 Z716 7),(R u30 Z1514 30),Z2433,Z3501⟩,⟨Z868,Z1788,Z2641,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3937,(R u1 Z38 1),(R u1 Z38 1)⟩,Z901,Z1857,(R u120 Z2679 120)⟩,⟨⟨(R u71 Z321 71),Z4017,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u30 Z1085 30),Z2059,(R u120 Z2911 120)⟩,⟨⟨Z535,Z4117,Z535,Z535⟩,(R u121 Z1271 121),(R u101 Z2311 101),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z770,(R u95 (R u93 Z1595 93) 95),(R u57 Z2490 57),Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3954,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z926,(R u101 Z1891 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z361 71),Z4038,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1127 u94 94),(R (R (R Z2143 u10 10) u58 58) u170 170),(R u121 Z2934 121)⟩,⟨⟨(R u74 Z586 74),Z4142,(R u74 Z586 74),(R u74 Z586 74)⟩,(R (R (R Z1363 u28 28) u31 31) u155 155),(R u62 Z2346 62),Z3321⟩,⟨Z795,(R u37 (R u1 Z1666 1) 37),Z2557,Z3754⟩⟩,⟨⟨⟨Z179,Z3974,Z179,Z179⟩,Z964,(R u101 Z1933 101),(R u120 Z2795 120)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4072,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1183,(R u60 Z2226 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u30 Z668 30),Z1434,Z2404,Z3424⟩,⟨(R u1 Z828 1),Z1734,Z2610,Z3895⟩⟩,⟨⟨⟨Z290,Z3994,Z290,Z290⟩,Z1013,(R u101 (R u71 Z1999 71) 101),Z2845⟩,⟨⟨Z494,Z4092,Z494,Z494⟩,(R u120 Z1223 120),(R u60 Z2243 60),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u71 Z733 71),(R u62 (R u30 Z1519 30) 62),(R (R Z2456 u64 64) u176 176),Z3546⟩,⟨Z876,Z1814,Z2645,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3920,(R u65 Z19 65),(R u65 Z19 65)⟩,Z882,Z1831,Z2651⟩,⟨⟨(R u7 Z303 7),Z4003,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1021,Z2029,(R u120 Z2889 120)⟩,⟨⟨Z503,Z4103,Z503,Z503⟩,(R u120 Z1228 120),(R (R Z2270 u106 106) u124 124),(R u121 Z3143 121)⟩,⟨(R u71 Z746 71),(R u95 (R u93 Z1582 93) 95),Z2463,Z3602⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3942,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z906,Z1867,Z2689⟩,⟨⟨(R u71 Z331 71),Z4023,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1105,Z2086,(R u57 Z2923 57)⟩,⟨⟨Z551,Z4122,Z551,Z551⟩,(R u121 (R u93 Z1280 93) 121),Z2325,(R u95 Z3247 95)⟩,⟨Z776,(R u30 Z1620 30),(R u121 Z2516 121),Z3666⟩⟩,⟨⟨⟨Z141,Z3962,Z141,Z141⟩,Z940,(R u101 Z1899 101),Z2760⟩,⟨⟨(R u71 Z366 71),Z4043,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1151 u31 31) u151 151),(R Z2194 u171 171),(R u121 Z2939 121)⟩,⟨⟨Z599,Z4153,Z599,Z599⟩,(R u95 Z1373 95),(R (R Z2378 u106 106) u126 126),Z3327⟩,⟨Z800,(R u101 (R u65 Z1698 65) 101),(R (R Z2566 u58 58) u178 178),Z3810⟩⟩,⟨⟨⟨Z185,Z3982,Z185,Z185⟩,Z973,(R u101 Z1939 101),Z2821⟩,⟨⟨(R u74 Z472 74),Z4080,(R u74 Z472 74),(R u74 Z472 74)⟩,(R Z1206 u56 56),Z2232,(R u57 Z3013 57)⟩,⟨(R u74 Z689 74),(R Z1446 u124 124),Z2412,Z3471⟩,⟨(R u65 Z849 65),(R Z1759 u106 106),(R Z2619 u179 179),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,Z889,(R Z1843 u164 164),(R u60 Z2661 60)⟩,⟨⟨(R u7 Z312 7),Z4007,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u93 Z1054 93),(R u120 Z2051 120),(R u120 Z2902 120)⟩,⟨⟨Z515,Z4107,Z515,Z515⟩,(R u57 Z1245 57),Z2276,(R u62 Z3166 62)⟩,⟨Z758,(R u95 Z1586 95),Z2482,Z3632⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3947,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z910,(R u37 Z1873 37),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z339 7),Z4027,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1112,(R Z2112 u106 106),(R u57 Z2927 57)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R Z4132 u106 106),(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,(R u74 Z1328 74),Z2333,(R u120 Z3299 120)⟩,⟨Z780,(R u95 Z1639 95),(R u121 Z2529 121),Z3690⟩⟩,⟨⟨⟨Z158,Z3967,Z158,Z158⟩,Z948,(R u37 Z1906 37),(R u62 Z2773 62)⟩,⟨⟨Z386,Z4065,Z386,Z386⟩,(R u71 Z1167 71),Z2219,(R u121 Z2944 121)⟩,⟨(R u93 Z631 93),Z1422,Z2383,Z3359⟩,⟨Z804,Z1723,Z2590,Z3822⟩⟩,⟨⟨⟨Z189,Z3987,Z189,Z189⟩,Z982,Z1958,(R Z2830 u56 56)⟩,⟨⟨(R u74 Z483 74),(R Z4085 u106 106),(R u74 Z483 74),(R u74 Z483 74)⟩,Z1213,Z2236,(R u121 Z3037 121)⟩,⟨Z705,(R u30 Z1511 30),Z2420,Z3489⟩,⟨Z864,Z1765,Z2637,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3928,(R u65 Z33 65),(R u65 Z33 65)⟩,Z895,Z1851,(R u120 Z2674 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4011,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1072 u69 69),Z2055,(R u120 Z2908 120)⟩,⟨⟨Z525,(R Z4114 u106 106),Z525,Z525⟩,(R u121 Z1265 121),(R u101 Z2304 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z765,(R u95 (R u93 Z1591 93) 95),Z2486,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3951 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z921,(R u37 (R Z1888 u5 5) 37),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z343 7),Z4035,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1123 u94 94),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u121 Z2931 121)⟩,⟨⟨(R u74 Z576 74),(R Z4139 u106 106),(R u74 Z576 74),(R u74 Z576 74)⟩,Z1341,Z2342,Z3317⟩,⟨Z790,Z1652,Z2547,Z3750⟩⟩,⟨⟨⟨Z162,(R Z3971 u106 106),Z162,Z162⟩,Z956,(R u37 Z1911 37),Z2786⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4069,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,(R u71 Z1174 71),Z2223,Z2999⟩,⟨(R u93 Z644 93),Z1428,Z2392,Z3386⟩,⟨(R u1 Z817 1),Z1728,Z2594,Z3854⟩⟩,⟨⟨⟨Z287,Z3991,Z287,Z287⟩,(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),(R u120 Z2839 120)⟩,⟨⟨(R (R u74 Z491 74) u106 106),Z4089,(R (R u74 Z491 74) u106 106),(R (R u74 Z491 74) u106 106)⟩,Z1220,(R u60 Z2240 60),(R u121 Z3041 121)⟩,⟨(R u7 Z720 7),(R u62 (R u30 Z1515 30) 62),Z2435,Z3505⟩,⟨Z871,Z1791,Z2642,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3938,(R u1 Z39 1),(R u1 Z39 1)⟩,Z902,Z1861,(R u120 Z2680 120)⟩,⟨⟨(R u71 Z322 71),Z4019,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u30 Z1087 30),Z2064,(R u57 Z2919 57)⟩,⟨⟨Z538,Z4118,Z538,Z538⟩,(R u121 (R u93 Z1274 93) 121),(R u101 Z2313 101),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z771,(R u95 Z1597 95),(R u57 Z2493 57),Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3955,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z928,(R u101 Z1892 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z362 71),Z4039,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1128 u94 94),Z2170,(R u121 Z2935 121)⟩,⟨⟨(R u74 Z587 74),Z4146,(R u74 Z587 74),(R u74 Z587 74)⟩,(R (R (R Z1364 u28 28) u31 31) u155 155),(R u62 Z2348 62),Z3322⟩,⟨Z796,(R u37 (R u1 Z1672 1) 37),Z2560,Z3756⟩⟩,⟨⟨⟨Z181,Z3975,Z181,Z181⟩,Z966,(R u101 Z1934 101),Z2798⟩,⟨⟨(R u65 Z430 65),Z4073,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1187,Z2227,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u74 Z679 74),Z1437,Z2406,Z3427⟩,⟨(R Z833 u145 145),Z1735,Z2613,Z3896⟩⟩,⟨⟨⟨Z292,Z3998,Z292,Z292⟩,Z1017,(R u101 (R u71 Z2000 71) 101),Z2858⟩,⟨⟨Z496,Z4093,Z496,Z496⟩,(R u120 Z1224 120),Z2254,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u71 Z736 71),(R u62 (R u30 Z1520 30) 62),(R (R Z2458 u64 64) u176 176),Z3550⟩,⟨Z877,Z1817,Z2646,Z3915⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
