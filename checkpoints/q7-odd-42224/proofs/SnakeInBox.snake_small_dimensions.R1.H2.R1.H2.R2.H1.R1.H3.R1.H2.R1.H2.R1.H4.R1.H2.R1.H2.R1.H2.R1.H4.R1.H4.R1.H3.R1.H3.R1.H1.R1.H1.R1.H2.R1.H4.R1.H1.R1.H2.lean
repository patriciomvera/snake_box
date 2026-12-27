import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2297276 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 125358687682646) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 103915460010125) (lf 5973401685) (lf 3293443)) (node (lf 1187857) (lf 12416639157) (lf 123710025195735) (lf 3514795)) (node (lf 48929945346069) (lf 565315) (lf 128108608659625) (lf 116558433779736)) (node (lf 55528894308389) (lf 1712333) (lf 2023603) (lf 139650057355316))) (node (node (lf 11074084997) (lf 3959857203) (lf 119311441764505) (lf 3490073)) (node (lf 7748434236364146507923) (lf 9224227823600260169882) (lf 123710025179345) (lf 3539315)) (node (lf 32437539397651) (lf 117111478853765) (lf 1925349) (lf 116558702215196)) (node (lf 125906229502117) (lf 15101206733) (lf 1040503) (lf 13893058618))) (node (node (lf 1630343) (lf 11363464594523139899412) (lf 14967070931) (lf 3359031)) (node (lf 117108525670547) (lf 12685058205) (lf 1603338648727339076) (lf 1409159)) (node (lf 990878240020267148) (lf 99135754527527676485877828) (lf 16040943847) (lf 117659019165736)) (node (lf 127005875314855) (lf 1744981) (lf 7919698008) (lf 15302418532))) (node (node (lf 95118293082253) (lf 34638307680279) (lf 123709890928797) (lf 3195211)) (node (lf 30238247673875) (lf 12819292335) (lf 9076843046387410583718) (lf 15301640199)) (node (lf 53328528777241) (lf 647245) (lf 974899) (lf 15302230116)) (node (lf 828755251310133384) (lf 9003002018649834291348) (lf 1139548161054572732) (lf 14362001487)))) (node (node (node (node (lf 1597573) (lf 125359358771296) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 5973401625) (lf 3514795)) (node (lf 9731940489) (lf 101717107875993) (lf 123710025162911) (lf 3457381)) (node (lf 10330573015638421438472) (lf 1614019) (lf 15638241481) (lf 126454038577176)) (node (lf 95119098552483) (lf 1810637) (lf 1859795) (lf 12214460470))) (node (node (lf 13221601413) (lf 3691405331) (lf 123709622493385) (lf 3309863)) (node (lf 29139004465171) (lf 68723570860061) (lf 123709958062288) (lf 3219847)) (node (lf 102814874558611) (lf 7822338331541218279556) (lf 16980467885) (lf 126454307012636)) (node (lf 8412526037914533249156) (lf 14027399313) (lf 8523800631) (lf 125356808634426))) (node (node (lf 79791760533807327459983364) (lf 11363464594523139899412) (lf 1810525) (lf 3506487)) (node (lf 117108525703317) (lf 16980091037) (lf 9003056068993060733092) (lf 12483354682)) (node (lf 2214846487) (lf 114912455614661) (lf 17114718383) (lf 138549740404776)) (node (lf 8486285992611741450374) (lf 12544200349672429731860) (lf 16980599019) (lf 17046683715))) (node (node (lf 918828892453707908) (lf 11437512780695877238806) (lf 139103053717709) (lf 3375445)) (node (lf 100615582834835) (lf 17114325151) (lf 7047274597) (lf 16912539772)) (node (lf 6644129827) (lf 1695949) (lf 811091) (lf 100067638165556)) (node (lf 1044936279962452104) (lf 103367511432038939215151126) (lf 140204310388927) (lf 15302516836)))) (node (node (node (node (lf 1597587) (lf 126459138850916) (lf 1597587) (lf 1597587)) (lf 16040452267) (lf 5973385289) (lf 3162383)) (node (lf 1812127763) (lf 833265998702641304) (lf 140202699579551) (lf 3408231)) (node (lf 828746454143238280) (lf 1613893) (lf 1049465172316979368) (lf 11544002588)) (node (lf 125906229436579) (lf 647239) (lf 16980549861) (lf 123157516910646))) (node (node (lf 1105927) (lf 12148170899) (lf 1008925627905638600) (lf 3309867)) (node (lf 46730922074117) (lf 12685107357) (lf 15504023779) (lf 3539325)) (node (lf 981871590655615122) (lf 56630687899719) (lf 2072781) (lf 98967321215016)) (node (lf 30239724216359) (lf 5839167571) (lf 17114783975) (lf 13423370312))) (node (node (lf 110511187370117) (lf 103915996881045) (lf 123709890978005) (lf 3440955)) (node (lf 99516339626117) (lf 1564735) (lf 108203214755541699262988326) (lf 1105999)) (node (lf 4228112407) (lf 128107668971721) (lf 9372022478413690945710) (lf 12483657786)) (node (lf 22542605918217) (lf 119311307415701) (lf 17114816731) (lf 117661166649416))) (node (node (lf 9961593105864873607174) (lf 105015642742935) (lf 9298167940976811344076) (lf 3490133)) (node (lf 118209782161559) (lf 9371806279240076607646) (lf 7047274537) (lf 92369177608216)) (node (lf 15235063971) (lf 1794255) (lf 2023669) (lf 12080242740)) (node (lf 102815948431523) (lf 9076798002144061571270) (lf 1148555360443547838) (lf 17047347326)))) (node (node (node (node (lf 2483101701) (lf 139653412798566) (lf 2483101701) (lf 2483101701)) (lf 1071961176664260774) (lf 6510288921) (lf 3211543)) (node (lf 12013707411) (lf 9224227824150620029098) (lf 1843297) (lf 3539303)) (node (lf 972878684850667656) (lf 55531042021381) (lf 1925291) (lf 13087506460)) (node (lf 99517145063557) (lf 1695943) (lf 16443547829) (lf 139650191573046))) (node (node (lf 581639) (lf 12550824099) (lf 14967087323) (lf 3424565)) (node (lf 86321931657363) (lf 139100906021045) (lf 15504007331) (lf 10201653272)) (node (lf 103914386137229) (lf 8486430125394151096454) (lf 16980418733) (lf 109962437656616)) (node (lf 100616656707747) (lf 14295916691) (lf 16577781943) (lf 14362894422))) (node (node (lf 110512261243017) (lf 9002839869819446395028) (lf 121510733455517) (lf 3342663)) (node (lf 6641530511650192507012) (lf 12819325111) (lf 131407143297191) (lf 14362001415)) (node (lf 12819095703) (lf 8560226109437932765320) (lf 15973810384) (lf 1695916)) (node (lf 10920940888539839889416) (lf 8117540287063797563540) (lf 2072701) (lf 138551887888456))) (node (node (lf 1695889) (lf 9076653869361651925142) (lf 9298154428528259072156) (lf 3490135)) (node (lf 7895918115861830975622) (lf 12752224440) (lf 57731139051561) (lf 102264782405656)) (node (lf 15235113123) (lf 1053962173398220994) (lf 2007219) (lf 123157382692916)) (node (lf 129205167022243) (lf 9076798002144061472918) (lf 1040481) (lf 126458065109076))))) (node (node (node (node (node (lf 1106053) (lf 126458199326806) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 48934106603545) (lf 3326211)) (node (lf 2214731785) (lf 101717107974297) (lf 140202833862875) (lf 3375461)) (node (lf 48929945346057) (lf 581699) (lf 15638257865) (lf 117657945423896)) (node (lf 55528088969221) (lf 14832738501) (lf 2056419) (lf 102266795671606))) (node (node (lf 13221568645) (lf 3557187603) (lf 123709622509769) (lf 3522841)) (node (lf 1220629) (lf 1548349) (lf 1013431976714764496) (lf 3252619)) (node (lf 50031738724379) (lf 125907571875973) (lf 2072811) (lf 117658213859356)) (node (lf 125906229436549) (lf 123709085556881) (lf 974951) (lf 116560715481146))) (node (node (lf 1122313) (lf 1387141674136125476) (lf 16846151899) (lf 3408183)) (node (lf 117110136283283) (lf 16980091061) (lf 1603338648727339044) (lf 12080701492)) (node (lf 990895282651873428) (lf 99135754527523827993837576) (lf 17114718443) (lf 123156577386536)) (node (lf 127005875298467) (lf 51133264076869) (lf 8389615675) (lf 15436636262))) (node (node (lf 95118293049477) (lf 11437260579116744491030) (lf 139103322218701) (lf 3244363)) (node (lf 30238650343447) (lf 12819292319) (lf 9076870068535266164902) (lf 15301927012)) (node (lf 10625756950164884652048) (lf 745551) (lf 1007715) (lf 15436447846)) (node (lf 1044936279962468516) (lf 1761367) (lf 2089087) (lf 15033172047)))) (node (node (node (node (lf 1204359) (lf 126458870415456) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 53332287332425) (lf 3547567)) (node (lf 14026940553) (lf 12416622761) (lf 140202833862815) (lf 3506533)) (node (lf 101715094462601) (lf 1630403) (lf 15638241449) (lf 138548666662936)) (node (lf 99517145063587) (lf 14832738445) (lf 1859763) (lf 13893025846))) (node (node (lf 11074183301) (lf 12282405043) (lf 123709622493337) (lf 3375401)) (node (lf 29139004497941) (lf 68723570810909) (lf 123709823844560) (lf 3416479)) (node (lf 120409073885339) (lf 8412634141899923931268) (lf 2072805) (lf 138548935098396)) (node (lf 8412526040113556504708) (lf 15101206673) (lf 7986798679) (lf 126456320278586))) (node (node (lf 79791760605864921497911300) (lf 1387141674136010772) (lf 68725987057749) (lf 3522871)) (node (lf 99516071190661) (lf 103915996946589) (lf 1892455) (lf 1597575)) (node (lf 4228128799) (lf 110514274869385) (lf 140203773485287) (lf 139649252048936)) (node (lf 8486322021408760414342) (lf 12544182333624451366932) (lf 16980599003) (lf 17047249022))) (node (node (lf 647185) (lf 11437512784544503480342) (lf 121510330736797) (lf 3391829)) (node (lf 118207768879251) (lf 140200551866543) (lf 57731273498697) (lf 17046683655)) (node (lf 11208532131) (lf 1679555) (lf 811059) (lf 102266661453876)) (node (lf 1400875) (lf 103367511405016791359471638) (lf 140203773386943) (lf 16912449615)))) (node (node (node (node (lf 1597603) (lf 138553766936676) (lf 1597603) (lf 1597603)) (lf 12819226791) (lf 48933972287513) (lf 3211535)) (node (lf 5570224147) (lf 94905178124558541550665770) (lf 8265145767599913156766) (lf 3424615)) (node (lf 972861642219094152) (lf 55530505183301) (lf 7181459499) (lf 98966515908636)) (node (lf 99517413531813) (lf 778319) (lf 16980549845) (lf 125356540198966))) (node (node (lf 73735) (lf 12550856883) (lf 977398781112287384) (lf 3178801)) (node (lf 46732801155093) (lf 16980091067) (lf 15772459235) (lf 3359103)) (node (lf 981886983952621714) (lf 98530627489893313900199942) (lf 2072749) (lf 100066832859176)) (node (lf 56628540153895) (lf 102157552558725185994768402) (lf 17114783959) (lf 1597519))) (node (node (lf 92919001391241) (lf 6936804533563976614036) (lf 139103322218715) (lf 3350935)) (node (lf 117108525670533) (lf 34638576148527) (lf 108203214782563847118569510) (lf 1695879)) (node (lf 10671579287) (lf 128107668906121) (lf 1958121) (lf 1597612)) (node (lf 57727112241161) (lf 134704738771093) (lf 17114816699) (lf 123158724870216))) (node (node (lf 1187975) (lf 135802505322647) (lf 8265136760400524181660) (lf 3539285)) (node (lf 118209782145171) (lf 12819341497) (lf 57731273269289) (lf 11543969816)) (node (lf 11476983971) (lf 1925327) (lf 2056437) (lf 13893009460)) (node (lf 129205167038635) (lf 8191327264458147414166) (lf 1148555359906676926) (lf 117661971955796)))) (node (node (node (node (lf 4630585349) (lf 139654889193596) (lf 4630585349) (lf 4630585349)) (lf 167129056133136) (lf 5973286937) (lf 3326231)) (node (lf 10403111059) (lf 9224227824150620029082) (lf 6510321745) (lf 3482023)) (node (lf 972878684850651272) (lf 117111747322053) (lf 16040943843) (lf 109961632350236)) (node (lf 125906229469349) (lf 1827023) (lf 16443416757) (lf 13087752250))) (node (node (lf 1122439) (lf 12550824083) (lf 14832853203) (lf 3473717)) (node (lf 99516071190675) (lf 103916399599773) (lf 8634112179769926238370) (lf 10470088732)) (node (lf 121506572181645) (lf 8486466157489704943750) (lf 16980222125) (lf 11274936360)) (node (lf 127004935774371) (lf 14698602707) (lf 16577650871) (lf 15033172035))) (node (node (lf 6198790635083801870468) (lf 9002857884217955877012) (lf 139103053766813) (lf 3375433)) (node (lf 7822230218758660702340) (lf 12819325103) (lf 9076870068535266394310) (lf 14362402902)) (node (lf 14966579351) (lf 8560262138234951729288) (lf 1007735) (lf 14228488276)) (node (lf 10920940892388331913224) (lf 9003002018649834406036) (lf 8389615677) (lf 139651399532616))) (node (node (lf 1302663) (lf 9076626847213796245654) (lf 9298167940976408625308) (lf 3539287)) (node (lf 7896026202252887867526) (lf 1556668) (lf 7047028777) (lf 13087473688)) (node (lf 1351717) (lf 6241755205) (lf 2056439) (lf 125356405981236)) (node (lf 1053937981860438178) (lf 9076798001593970114710) (lf 1024097) (lf 138552693194836))))) (node (node (node (node (node (lf 1204357) (lf 138552827412566) (lf 1204357) (lf 1204357)) (lf 12684992653) (lf 6510288983) (lf 3449251)) (node (lf 3288473609) (lf 12416639145) (lf 123710025195679) (lf 3391845)) (node (lf 10330573015638421454868) (lf 680003) (lf 15638257833) (lf 123155503644696)) (node (lf 55528894275589) (lf 1679557) (lf 2056403) (lf 13087719478))) (node (node (lf 10000375941) (lf 3959873587) (lf 123709622509721) (lf 3178785)) (node (lf 29138736029715) (lf 33539064504349) (lf 123709958095064) (lf 3449251)) (node (lf 102815008792731) (lf 125908377247941) (lf 1925293) (lf 123155772080156)) (node (lf 6641602578041397330052) (lf 15101206729) (lf 974935) (lf 117660227125306))) (node (node (lf 22541666164741) (lf 1387141674136125460) (lf 14967070875) (lf 3424567)) (node (lf 86321931657349) (lf 12684992669) (lf 13134550210374361710628) (lf 12214255623)) (node (lf 990895282651873420) (lf 99135754527527676485877768) (lf 17114718439) (lf 125355600674856)) (node (lf 127005875364007) (lf 48933972254741) (lf 8523833403) (lf 16912449603))) (node (node (lf 112711552966797) (lf 11437512784544503578662) (lf 123709890863261) (lf 3195219)) (node (lf 47832447000599) (lf 17114325175) (lf 9076870067985174806694) (lf 15436144742)) (node (lf 2617548835) (lf 876623) (lf 1007699) (lf 16912842876)) (node (lf 1044928033423917192) (lf 48934106488855) (lf 115457101795695841518534718) (lf 15034081376)))) (node (node (node (node (lf 1335431) (lf 138553498501216) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 6510288981) (lf 3178761)) (node (lf 114358941221000) (lf 12416622745) (lf 140202699612375) (lf 3539301)) (node (lf 119309428007063) (lf 1728707) (lf 128108474212521) (lf 139648178307096)) (node (lf 125905424130211) (lf 1679501) (lf 1728691) (lf 116560447045686))) (node (node (lf 13221666949) (lf 12550840499) (lf 119311307448473) (lf 3457321)) (node (lf 46731190542357) (lf 12685107381) (lf 6913040483) (lf 3441021)) (node (lf 120409073868947) (lf 8412670172895966150788) (lf 1876173) (lf 139648446742556)) (node (lf 1368103) (lf 8265082710607389065360) (lf 7986798647) (lf 138550948364346))) (node (node (lf 92918464454789) (lf 101716973740181) (lf 53332555767837) (lf 3359035)) (node (lf 117108257235077) (lf 139100905971885) (lf 108203214782563847118798918) (lf 13422362631)) (node (lf 2080595991) (lf 114912455598217) (lf 140203773485231) (lf 12081004596)) (node (lf 8486322024707295297670) (lf 12544200348022960848916) (lf 16980598971) (lf 13422420040))) (node (node (lf 647199) (lf 101717107957927) (lf 139103053717661) (lf 3424597)) (node (lf 100615985504407) (lf 140200551833775) (lf 57731273498665) (lf 17046757502)) (node (lf 11476967587) (lf 1794253) (lf 679987) (lf 13087703092)) (node (lf 1342130966160039970) (lf 122610110881991) (lf 1148555360443678942) (lf 16913129596)))) (node (node (node (node (lf 873787397950718084) (lf 139653278580836) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452263) (lf 5973385241) (lf 3244303)) (node (lf 10134659219) (lf 94905178124558541550665754) (lf 9371954918371161129118) (lf 3457383)) (node (lf 972878684850667668) (lf 55531042054213) (lf 1958123) (lf 100066027552796)) (node (lf 95119098552453) (lf 909391) (lf 16980549813) (lf 126456051843126))) (node (node (lf 188423) (lf 12282388643) (lf 1008925627905540248) (lf 3375413)) (node (lf 46731190509573) (lf 103916399665325) (lf 15369789603) (lf 3383707)) (node (lf 1286173) (lf 127008023060679) (lf 1679533) (lf 102265856147496)) (node (lf 88859811084653856798556166) (lf 14430150867) (lf 17114783927) (lf 14228676692))) (node (node (lf 110511187435657) (lf 9002857885867424759972) (lf 123709890977949) (lf 3547567)) (node (lf 117110136348821) (lf 34638576148511) (lf 131407143526599) (lf 14227767303)) (node (lf 12819095707) (lf 8560262142083443769540) (lf 1958097) (lf 13423181896)) (node (lf 57727112224777) (lf 121510330671253) (lf 16846250171) (lf 125357748158536))) (node (node (lf 1302673) (lf 7010591510958326464662) (lf 9298167940976811344028) (lf 3359063)) (node (lf 118209782210711) (lf 12752224440) (lf 7047258185) (lf 98966247473176)) (node (lf 12013854883) (lf 1794243) (lf 2007267) (lf 116560312827956)) (node (lf 102816082649251) (lf 9076798002144061571222) (lf 1148553160883421374) (lf 123159530176596)))) (node (node (node (lf 2483200005) (lf 1466419) (lf 123709622509781) (lf 3375385)) (node (lf 12013723795) (lf 9224227824150619963546) (lf 123710025212121) (lf 3359091)) (node (lf 1269787) (lf 125907840344261) (lf 16040943787) (lf 10469629980)) (node (lf 125905424130181) (lf 1958095) (lf 1135041811574325428) (lf 109963645616186))) (node (node (lf 1237127) (lf 6863008549520194945170) (lf 16846135515) (lf 3506485)) (node (lf 117108257235091) (lf 139100906021021) (lf 1876069) (lf 11275395112)) (node (lf 121508719730829) (lf 1646665) (lf 1135035764260307116) (lf 13892911144)) (node (lf 100617059377319) (lf 14430134419) (lf 1144050110474928310) (lf 15033983072))) (node (node (lf 7379382255801213173892) (lf 9002857885867424645268) (lf 123709890928845) (lf 3408201)) (node (lf 7822230220957683957892) (lf 12819325087) (lf 9076870068535266394278) (lf 15033171975)) (node (lf 14966841503) (lf 8560262142083443769480) (lf 974947) (lf 14362706006)) (node (lf 92919941079177) (lf 9002984002601856041108) (lf 1711436586065559612) (lf 14227767375))) (node (node (lf 1695919) (lf 9076653869361651826838) (lf 1826911) (lf 3211615)) (node (lf 7896026205551422750854) (lf 1556664) (lf 15638257893) (lf 109961363914776)) (node (lf 55528088969251) (lf 14027432133) (lf 2023651) (lf 126455917625396)) (node (lf 1053944578930204834) (lf 1777753) (lf 3195139) (lf 139652204838996))))) (node (node (node (node (node (lf 1335429) (lf 139652339056726) (lf 1335429) (lf 1335429)) (lf 846771849111306380) (lf 5973401673) (lf 3482023)) (node (lf 3288604689) (lf 12416639129) (lf 140202833862871) (lf 3424613)) (node (lf 10330573011789929414664) (lf 811075) (lf 128108608430249) (lf 125354526933016)) (node (lf 10773348921001831055364) (lf 13758931085) (lf 2056371) (lf 109963377180726))) (node (node (lf 11074117765) (lf 3691405347) (lf 119311441666201) (lf 3309861)) (node (lf 46730922074131) (lf 68723570860085) (lf 123709958095056) (lf 3187075)) (node (lf 120407194837147) (lf 125908377182341) (lf 16980467941) (lf 125354795368476)) (node (lf 8412490009117514285188) (lf 123709085524113) (lf 974903) (lf 123157785346106))) (node (node (lf 40134926082057) (lf 1387137825643986964) (lf 9224371956933029675162) (lf 3473719)) (node (lf 99516339658901) (lf 16980091053) (lf 1603338648727093284) (lf 12214919222)) (node (lf 990895282651824268) (lf 99135754527527676485861384) (lf 16040911023) (lf 126455112319016)) (node (lf 6715398561535624495238) (lf 12544200349672429731908) (lf 17114833147) (lf 16913031292))) (node (node (lf 918828891648401540) (lf 11437512784544503578646) (lf 139103322218653) (lf 3342675)) (node (lf 84023517438318590189256710) (lf 17114325167) (lf 1908841) (lf 16912449543)) (node (lf 2886000675) (lf 12175328519692063703106) (lf 1007667) (lf 17047060606)) (node (lf 1044936279962468488) (lf 103367511432038939215151174) (lf 140204578693311) (lf 15301640271)))) (node (node (node (node (lf 1335443) (lf 139653010145376) (lf 1335443) (lf 1335443)) (lf 12819226795) (lf 53332287332377) (lf 3227913)) (node (lf 1543675923) (lf 12416524441) (lf 140202699612319) (lf 3359079)) (node (lf 119309428007061) (lf 1859779) (lf 15638012073) (lf 92369446043676)) (node (lf 99517413499043) (lf 663631) (lf 9224480056518695862450) (lf 117659958689846))) (node (node (lf 13221798021) (lf 12148170915) (lf 123709622395033) (lf 3522857)) (node (lf 29138736029701) (lf 12685107373) (lf 7181475939) (lf 3473789)) (node (lf 837756402579759250) (lf 1630279) (lf 1876141) (lf 11544100904)) (node (lf 30239321546787) (lf 1728595) (lf 7986667575) (lf 139650460008506))) (node (node (lf 92919001325701) (lf 101716973625493) (lf 68725718556701) (lf 3391803)) (node (lf 117110136316053) (lf 9298010295745849426076) (lf 108203214782563847118798886) (lf 13422878792)) (node (lf 6375596059) (lf 128106595131529) (lf 140203773452463) (lf 12215222326)) (node (lf 1384489) (lf 117112149942421) (lf 17114816747) (lf 116561655005256))) (node (node (lf 647215) (lf 105015777091751) (lf 139103053652125) (lf 3473749)) (node (lf 118208171548823) (lf 140200551833759) (lf 7047274569) (lf 85772107743256)) (node (lf 12013838499) (lf 1925325) (lf 13651140118577370775602) (lf 109963242962996)) (node (lf 102816082665643) (lf 135804250415255) (lf 1148555360443678910) (lf 17046683727)))) (node (node (node (node (lf 1409359877) (lf 138553901154406) (lf 1409359877) (lf 1409359877)) (lf 16040583343) (lf 6510288969) (lf 3293455)) (node (lf 10403094675) (lf 7010609527555859234970) (lf 9371950412022486253726) (lf 3506535)) (node (lf 7969822186296669536392) (lf 55530236715013) (lf 2056427) (lf 102265050841116)) (node (lf 125905692598437) (lf 1712335) (lf 16443547861) (lf 138550679928886))) (node (node (lf 319495) (lf 12282388627) (lf 6376087579) (lf 3391797)) (node (lf 46732801187861) (lf 103916399665309) (lf 15772475619) (lf 3441023)) (node (lf 121506572230805) (lf 7896134315035445444742) (lf 16980418765) (lf 13087604776)) (node (lf 96218610196643) (lf 14698586323) (lf 16577781975) (lf 14362001475))) (node (node (lf 110512261177481) (lf 9002857885867424759956) (lf 139103053766869) (lf 3211591)) (node (lf 117110136283269) (lf 69823216705591) (lf 135805726941383) (lf 14228185172)) (node (lf 14966579355) (lf 7969930299079227113608) (lf 1908945) (lf 1409103)) (node (lf 10920940892388331929636) (lf 9003002018649834406084) (lf 16846119099) (lf 126457259802696))) (node (node (lf 1433745) (lf 9076653869361651925158) (lf 9298167940976811278492) (lf 3473751)) (node (lf 6715326495144419672198) (lf 12752224440) (lf 7047258153) (lf 100065759117336)) (node (lf 15235080355) (lf 1925339) (lf 2007251) (lf 117659824472116)) (node (lf 129205167055019) (lf 9076770979996205891734) (lf 1040509) (lf 125358553464916)))) (node (node (node (lf 10000343173) (lf 3691421747) (lf 119311441764553) (lf 3408153)) (node (lf 12013756563) (lf 9224218816401005428890) (lf 123710025212113) (lf 3391859)) (node (lf 32437673631771) (lf 125908377215173) (lf 15772442795) (lf 13892812828)) (node (lf 99517413499013) (lf 123709085556937) (lf 2023543) (lf 12482895930))) (node (node (lf 1368199) (lf 1482805) (lf 14832853147) (lf 3522869)) (node (lf 99516339626131) (lf 12685058221) (lf 57731139264549) (lf 1409031)) (node (lf 846763051944411276) (lf 40136939708425) (lf 1957999) (lf 116559507521576)) (node (lf 127005338443943) (lf 14698569875) (lf 974953) (lf 15301640259))) (node (node (lf 7379454313395251101828) (lf 1499191) (lf 139103322218709) (lf 3490121)) (node (lf 1237015) (lf 17114325179) (lf 8781695141208057757862) (lf 15033491552)) (node (lf 999903581552459926) (lf 8560262142083443753096) (lf 974931) (lf 15033794656)) (node (lf 128104447402149) (lf 9003002017000365523092) (lf 16980353213) (lf 14228774996))) (node (node (lf 927837191354318982) (lf 9076653868811560468630) (lf 105785658228184424664121374) (lf 3318163)) (node (lf 1253401) (lf 1540280) (lf 128108608659657) (lf 10201194520)) (node (lf 55528894275619) (lf 14832771277) (lf 2023635) (lf 138550545711156)) (node (lf 1053944579064422562) (lf 48934106603593) (lf 3227907) (lf 123159664394326))))))
set_option maxRecDepth 524288 in
private def p2297276 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ab434485dd0ac6130a47ec0f104f523ee25885b7066a13fc27048f98b5a06cc132425d8b4e105c2e0425384a615e412e48f7806a00dc13448f589da06cc0eb48f3836613cc0ec46758d6a19d2478c3890a320de241cc0970e4310fc09842a1851e0bf20e5c2c30bc1057e258831f09fe132207dc6bb0e321c7c0e584e70e421c9407d871b09de1ca427a872709620a841d0815f09b315142d8882909b617b4243833686b3121c2f6432389120c7607783f48543072c07d871b09de1ca427a872709ce23bc0afc72d0a5617dc39540fb8e421c940e584e70e3e1c6435d831d084610bc26c872b0bee1cb41d2883911de1ca419d84f109d21c3c39388d70a5e14b41bc882901f601fc02b808d06b20c8c03440fb89060ba425385f105fa0bec21f85810b6a0a2c167815f054203ec00781fa91df15142ac48398e421c940e584d90e560e942fb872d09ce150c2ac466385d217ba26cc52303961c843928839074a1c6438f866309ce13dc274870f0e5214cc2ac85470a620de4253871f0d76121403f8057011a01a4014802706b213640f2431d863a072c3908725074a139c38f87190d76156428a88f10e520cec27487270a5a0de424084a8863b072c390872509ce1c7c38c88ef11e61ca42748727074a0d5418e83790a561cac2fb872d090612a2479c8ef03961c8439284e7074a1564478c71f0e32151439685f70e56198c25548ef839623bc39484e90a421c9a477c1cb09ce12dc2a084db0b621cb42fb85230e5523b61da88670b2e0c7c1eb849f06a923ae24185ec91d30edc1eb48e5819a0f72390c7210bf61caa459c5830bdd1c8639085c711651c860e58721116717e439647218e42151445947218e4217bc2d888b38e5213a441cc52b0e4d1c86273871f0d760b9c174807f0ab214ac1d4872709ea1c6a0e5c1cb0b3e16842d185a70e5a1ca438a87210e4a17ec39582e5106b171c45947218396169c38a85a50e46168c39485a10e5a167c243854505ca17d20e5c5c103961cb42fc85f70e4a1cac390871b074a0ff438f87190956148c33147218e421c7c38c84070e46120441c472187fa20d4390885388be129241ac3fd0822237c38d41cb8b820ff438f8719106a1c8c202840708021c9438d872110a6072c46fc3a50951214e2b985851052117418d83d68397170441a8723080a1c942008721080e1c6c20486ef07fa122c241871f0e320e9441c84ab08ba214c2a1871f0d76149428c88df00fe0b9c17d82fd0ab217bc10c828d050e0a3c281858103960b3c00781310541237e38f87190d7601542ac808d0a0601a419d802906ad20e629188e4906b0ff438f8719106a1c9420685fb08321c8439586ef076a237c24685231071239e1d4807e9073164c41c8379070a0f5a46fc5c7076a16cc38f871907ea17b42f880eb0a860b7c46f8839088e23962988378906b16cc24383fd0e3e1c6435d88e5105217b42f8854905d220d403f48e587fa0e8425448cf85ca233a471c4ad0985238619d8507066d237e0aa812e91bb0cd4458858909c1236e26288d99082090a46bc5490ab12356356866d8d4a19b2469c5a905ae099a330c33507f50d9e330836691a316d413c48cf8b8e17c2466c4870b6617c2465c58507e923260f8829e913f0b6c44f48c78bf61fea462c5c90b960de2461c593118311b445fc2c90bc122f61d2842f095520be173882e82d7079c0b581e891770b6413c41bd837a01fa45cc865079522de11d8239002922d60c7825a859b16541668254916715142f748b1866a16dc1fb46af8d361aba0dbc189036e0792457c1b9046a09ea456c21f048d22ae25684e9098922a617285b50bdd229e184830b06b5229612388a390821312450c5a7043e099244fc2dd00fd2276344869b0cdd226e44d82e104fb160413e489b85c209d244cc6070c751a163558684912f07a40f3816b035522560c5825491270b7c14d4891876e0f6a447c35d06b60df4196488d87620f2a445c5b307e92226155844f0bb9221e19a84e0910b08c4441c0bb04ad1ed63da801491030e9425540a187720282343c6a50d0d21fe3cd86c9002921f6067842d022d19060ab81308c3b190435a861c8c2701c41b386130d52198243dc37708ed21e623685e090ef0ed41fb48758462030c12b46938d4a1a4a325c60b0c951ace35a86b290e7054c04d80f690e30ed41fa46458d4a1912437c1b3099d21b6232845506f121ae20487d090d3182c31f4867876a0fc231bc555094d187e31b86ab0c3d2196304863c90c702f41dc83da90c313c43eb460d8d3a15ba025c07100961844353860c90bf035412d485d8b5a133c2b5826890b7018404648598302090a42bc5dd048a20cc35646098c1219c242ac2210489214e228845d06f121461d584a6909f0ff42e0484d88021702425c28b05ed1a3e35a868e90931ad43204847800a003c0d3484582e212ea421c00100e217f43548612908318ec41fc69b0d1120f61dd83fa9077087c122483988ae11a41bc483781be099a335c6ab0cd5198e229846306f117fe00083670bfe1a8c3314835875612a2419c6050c7120c61d58558905f0ba403f482d8d5618da415c4e70b8120a62e785d106f1209e16282fa904b14140e081e6904706cc267856b04c920864108405082e1f42410c7ff080e1f4a40fc40508321c0a40ec31f07ad) (ReplayFast.packedGroup 6 0x21b4085875508221d3c2d387550a421c6e49d87608acb17dc3b3407d856212fa03cc96302160f042ec85f700f20da403e87870f321c5415580b708221b1c224895f120e17043ca84e712e501f62b28717043e112403e879d0e36170c05b885680fb1124208807d0e4e264c35d47278bb20f041b485a70e4d25ae48387aa8e4f104429785c1120e139c27a897310211c5e15582a70e2d15961578565097e1f6a387c581053115961578449097e01f620889930e5901e62b2839700f201f43c587f112d6169c41589668acb1c3c2b287b10e4d1c3e3c287268acb0b1417f841113521c3c14781350892149443681a90df60a9c05985648e1f104409a85250a5e21b438785db0f8126a64d4839d07361fc416f85f29353209c16f87cb0e4d268e14882fe92c7268c08589a5078217642fd85f70fa61e4440789a90e0a02cc4d687a7054e258c42a49ad88ea26ae16284be9353169c2ec8475058a0bfc1478743134f13ec2e046258c4a01c24d2c411081a1f4a312c6110d4e18924ccc07700ea0bc23cdc54b0bdd1a761cd839709510fe6364879b0d3a1e921f9c3f30afe0fe21b4c36906e211e24c3c42f074e01544cc8986934717ec3af429d8a8a22cc4a84297853a161c14b49138b42244a4d0c40d082a1c124cfc1810ec1267610f88f8916f10fc4cd813f00c622da4cdc43d087e0a6a4cbc5a50b4e1e3a4bac9751309261e046838b00c211e2196c3090659216e16882fa90530abc25fc2df05f506a63cd886d0e2d042e2fd85f702161d3c3cc87850d8e1e2c3c8852f074a1e4c34e878f0b4a10040d484718a0623ba0d4c9230f29042e2fb85fb0892169c10f810b0ece1d4c36087590ebe1a743ae83b1080206a4414871083530e9422a87590ea6261a085c5f70bf60f042ec81a908ea1b7c3f2880f058a042c1d48990821717641e084750bf617dc407852f10121f9436f84bf07fa100420a87ff0e0a042c29a847082170b1417f85b3087610f421c85f107ea20bc085885a897f17ec2fb880f1222139c27485590a8a202a0d4c5f708920f042ec823f074a12fc0d4899708aa266439683fd1325266621c84a8932f1f2c2ec87270a6a11e2393c52510d906a611f85d9078212fc0d483fd08021c9a25fc36906e212fc4cac13508f11c9e1d287270952121c3dc4727874a149425484390a6a0de20d4c5250a5e087c22481a90f821b8c3f4869d10020ec4436872710530aac05b894883531494224823f132612fc0d486cb10da1aea25fc3a50736259c38f850f058a0bfc254842f052106a62248993074a1494297823f097e00240098719058a209c16f82e7105e07fc030808d040e015c0d444bf8892264c1d2869d105212fc059899508721154254842f0ddd26561d285a7130f20ac4c24829874a20a44c3872293270aac05b85649053169c415469d884620a22b2c21f0aca0912338c28f05fd176e2d38924897f0ec410f85a712360f2433486710d6a1a0434e863d048e091425f85db0add264641782fa931f16cc24384231197232c2f8498d89e217024c5c33507e120de168883693130ec41e4498788aa26120dec27904ee03b40de49858ab20e2428a837893070b641674981805603724bfc43b08720fc2485c5a1121525f61c1837f06a925b617182e100fd20a62d9848709520dfc1d3882912d925ee27d897988221702311c6230c0a090a4b9c54512e623ba26cc5450b6213f425884dd12a200fc185839911de0e8426c49738756127c4b9470f8e6e21b4387486190c213ec277874692ef139c37884fb09e21bf438483a511dd25d6184830b06a92186430873892e720bc2f94971850e0bf2177c2ed05de01fa4b7c0f1023125b641785f092d70ff420084a90736121c24586db00fd17d6029808c8be717d42bd85f292d3174c4148465059d259e1ce83970ab1259611982b1053511ee1d883ea88eb11ec1b6847492c711242b2c6390c7a1a9434086ad0ce20f242b285dc92c3241c3e9495f8ac2157c4a4495d884612a24adc5450bd92566258895092af174c3cd88288a3b14740fd495580ae079a4a9c061028d1a8e02c81e68c1f1a8c30749518b62151426d494f8b6212e42c748f18b0a0c342bb85e1087623c24a6c5c30bb9252e1fb83f9077612524a4c24510ca0f224a3c3df07b20ed421a49458516094a4a1c0ab0212187c1224941843e09a249fc57f07ad24f605582a5048924ee27a85c09273166c1ee858d04b524de2d185c0926b142c40a49338b3609642c683dc87c30b0412943d987b215dc1f046238ace15ac2ee8623098524c622583c89133038c070884290ab0a9c42a462d913218b246ac5dd11aa0f22357c18110291a2607285af04cd188e35786888c17182c311424184420604120861f021124be25684cc925b0b0c495c0cf04ad24a606a8256924f16142b984ab06fa0f5a0abc1570265181e303862c924b13dc2e0492389d21702490c1c104ed247e16182fe923b10542e0491b8b4a170248cc1a104b5245e2e0855d0abe131444e83ca922b03cc13d49138b4e1e62488c5a70b81243e07883f691ff026c47f488d862a2232486c0f104f1242e2d18818921302cc1e549078b461044482c4ef0b8123162e387cb0fe2231429d8766920706c41698264920316142b9831b083e0f5a47fc1530265188634086208c0b18e431d86050c0e)) (q (ReplayFast.packedGroup 6 0x27762cc881293b714bc3b249d985aa099a3efc7ed0026002400886ca8df71f7c37d47e98a561fa24d9c53313691fa63f48531002600244d949d78a66273a4eac52b0ef5274e0d684ce93a30e9425349cf8a561d824e6c74d0a7614a43b949cb85a217ba4e3c5330ea118960c088ac86f70c34187858e86cf0d9c1e4837b0795058e3128162860b0c1418380dc8e7b1cf44e349c9833e094a4e3c0090026004433f49c5858e0bfa37dc0090df515b6262868d0d1621a430482470ada24224c1c009130503d607a83f6938721944dd49c18cca18ea4d8c4ad09da130a32ec6850cb91dce3b989b0937f037c08349bd8f16004c00480110d5103d607a849507e126ee20780ad089a0f224dcc315098926160048984936f224c1234045808a07624dac7590a62261e00489869367004434a49b18026004400486a6935f02cc12249ad845e063c12a49a9828e051405f8132930f00440098678930b004c008887e9307004c008869a8df7004c37d4899836222624bac68907d20b4423e85f0913306bc44c4969820e187441c432989920e1419449658b5209920a9c80909ee1d0a04dc153013603f24b1c5730b0a0f6a4a6c3ab0955249e35584090d4123863868419101d207e40f87ff08121c1245bc21f0e6e0914449c82d0c8521ae2eb8446908b1c3420d87da903b207443586fc903b101c20d87028f971f2c382841b0fa51f2e20c84170df91f1e1f983f50b6e0ce2259c5970966163a3e1c23b04720dd23e0c59710391ef609585d711c11ee61c4838507bd1ed62d0890b03861a0238cc5d70e320a6a3d9c5d305311ec6026808c8f0b174c44940a1847602823b6c5730b0a0f723a9c5790b1a0f7a39bc21f04cd137e26f857d09c51c6609683748df7004435d46d786120f7a369c2bb116d0fe63d083f887d316bc1f440158dbe0052365c6e90df51aae35c86aa8d531b1c35446a78d861a9a35dc6d70f691a8636d86a08d3f1b9434f469b8d761a6a34ac6e30d291a0637686808cff1af433f46798d8219e232ac6cf0ca90e661cc884486f31b4c1bc46538da2194a185c04106150cee1cc833a866f0e6419b433987320ce2199c39106060cca1bcc6cb06f1004e0098378801300241bc401180220de200ac7bd00291bee3e380148d571bec00a46a98f0a0052353c76d00291a863dc80148d3f1f0c00a469b8e32005234ac7c100291a063e580148cff1cdc00a46798ea6005232ac7b10029194e3d9801486eb0dd400a430b86160052186c30d00290c261848014861f0c3c00a46038ca6180a30dc6530c3501c633f8070800319fc00046158d5218521b3c6a906cd17f635485fc8c231a9c308462f8caa18ba30bc6ab0c2d193e355864e8ccf1a0433c465f8d02197a332c69b0d2915be350856e8c2f1a7c2b743b38cce0eca30ac665076501c630b80708c23184403846018c2a01c2000c6010001180e3018000916f0dd445b41bd851206f2476c96712e9226601a8898914f100448d488f884623b2025c8a7111d00ce019804a87d3100c1f448e388ba249a46ec5b711b9238616c896491a7143c4aa41a98f4206a243ac4e911c5211618588e09073089446941b5806e06d21d9c305076511fe1c9847e809300cc024433380720cca073c03501cd057e2cb815e875b166c43a432986120ca202fc03b00bd016e01d805a80bb00ec02e4397872e0eb207cc03d01f103f601e80fc81ef00f407b41c9807e07220e3c03f038d073601f81cc892b0e6c24a432b86120caa2a8c30f108912ee18784ba892f0e6c24b44938736124a19dc30b06750cde18583368a3b0e742a8433986160ce2108c2110a3904de09b883890e700f4439486d895a133a42bc7ab09de1e72377c2e505f91ad624384a48c9b16dc19a84da87d30ec407283e88bfb17f4000463f8d6a1932306c58309b911d624383a50846128a06ec6b50c1901e603c80dd08e918e602985f502360e2c012806888eb11d438880b705561d643a984490782176411f863f0de618e420a895f0bee17043b384e70b6a25dc23c837f130918fe14382fd13060bfa23ac47505f61d643a985d9047e17dc2fd87670ebe16d44b4896310d911d6172856481bb01e431f80dc86d7100420a870286d316ec07a827881bb17641e080dd0c721c9c23a82fd050a25342da897708f20dfc42b85d9078211e41bf836b06d211d4224898509ce1bba42bc3fd0802105425484870e051bbe38b86ef0166215a4bbc43d087217c2377c7170dde25dc05b8856929b1c5c2fb84490e1a1d2c20a80b30a5e257c49288148e4f0abc17d46a58b0e09da31cc44905b21c5c16c82e50bee1c343d780b310aa18e435286ad1299037614382fd047e0f042ec828701ba0da423a844905ca0b644b689870e4e17dc38b874b0e5a1f6c05b841109f6215e4af85c081bb002c01e80030076037408847278bb20f0423a828707560bfc10285f48c7f01e431f87268d6317dc376463f904e26a415385c3058a264c22482ff050e177415382210d62195431f8855048602cc297885693530b6409a87a10a4a06a24c9c28505fd25ce02c811a83e708cc15d85d503e60a624b1c5430bdd215e37881810e0d1c9e03c82c50bf617dc17d82e5101d042e2fd880e80f3112408580790e9e1d54208872713261c42387c5d50a2a146438785ee8e4f258c03c87590ea6) (q (ReplayFast.packedGroup 6 0x24524bac50312e90c8e212832293e723dc4fc498781aa27ca3acc759130d293e2ea8a4e873301041cc433b80820cea19cc041067129d615d81470286018c09486808e331fc40048718936f087c05989b704d129ce344864b0add18b631682428cdf12b41d8833107fe0c54268866f07950fae1ff8331076212b42758315098a1a0c34586750cbe18241f583430796037c02180a3022d29c6045805a94df0c7c1ee4a5f80ea014c07e8118910f114422e80128e331fc400980110d01083e16d829f02da07ea096c12d0476003c00283770e32083c14f457d8b72070428388870b1615f40e0850714bd29b606980c10d4d285e2808a16866f010419b4a0187ae0f6c0168095061d17fe2c683f0862f0b1c17b404d809a07a2189c313062e17fa343c23701f119b62ee86ad0cda1a1c50044938bde17b40ae849294d70f741ed8383065529a601e803f04f5299e0f1802103cd146e28d858e94cb1d94153874c94bf297c13b81e700ae25b244ac22f1129298e19a835a94c30f6c1eb80c30611083e10781fa94bf00ec01f81e694bb0b9c2a485ee94b7145428e4a5980b207a252bc05703d1295624185d10be1070e11a81c304f5294e08a801f02310cb6011832c930708d4185456b882613e42b54915846e245238fc4b1033a063418584e084fb1c7c4c1427584fa09d2528c3b5083a164c22f8a0e89c716dc283833509c5293e2e685d70fbd27962e885b313c9220e118828d110520f61ba86a1061600f42d9883c949b0de40088013061a0c2c35084870b660fec1f8842501ed08f6009823c9497004400480d8847b00440048379047a0dea440c4291101292615f825a947328e413442cb8b360b2c42f4a478b46248a522c0f10b76108443b454f8b62153a4e3c9c70f5a0aac0d44a43862a104448b4a418a8622a241ac5c70b6220d417386628a9f153c17385ee947f18ec41f84c2947b0a24076811884970f6c1eb80a30622228c1254a3b8b660fc2509c5b1106926160c084c692eb150425b864c92d70a2c0f149598a8212dc26e49578b26284a473c143027e0e2c03348df874a1562331c4710cc6239a42bc2e505ed210e27e89588cc715142d886628f4316943cec4070b811b2620d85c0835317dc3d785fb0f4e1e8436481a90f461e743d58843105e0eac4b589849087151442185f28f3b1b242fd87a70bee1ebc0d487a30996237c3d289570f3a101c42b893692d7120c22884a692af17ec3d381a90f4610a41d284ab0bf61e9c0d487a308a2261246fc5b3090e107443388df067106a62fb87af0bf61e9c0d48843890626120d4c8430bee1ebc2fd87a70f421b240d4879d12ae0eac41785f30a8a25aa4abc5f70f5e23bc3d583f9920e1e720d4c8430bee1ebc2fd87a70f420e9423885590f56150c4e884a9089201e41fc838903520ff4217876b0762255c37c80ad126223543348567109219d44ba8a3b05fa13c4145873492eb0b942f489750f05210e2fd87a70bee1ebc421879d074a11c43d584e71476121c51e87a4930b1d443d08525130928f620085a3105528ee4e888a707f1210e20888430df228ec27385f70f5e1bbc51e4a3b89ce0a1c51e4843908628ec20884e7050228f6488878290871044273876b147a1ea42b588430e6928ee20884e710861cd451d876b0ad61ea451ec4fd12d528ee4ff8750908714144b541b1836206bc4214a3983a2041a51bc15b01ed28d618883d694672124347826909a2037c19783f692a3121c1f883f30b0a0ef407b81590be102c62a2829d12a2138c25c8213038d029e05380b10bf9261629a89848cbb130432e8340946315fc1ee4a2f8b5a06cc479833f09a119be332866e8ad70c542b549d38a7e274a0ffc2070a3207fa459c5b10a8a22cc2724a2d87ee0fc40ad809501ed28ae1c1832c92970fcc1fb894b0b1a05741b442cd83260b32514c11b012a03f21f3c3b107cd289e1a084cd144b1a3c32d4a23876a0f5a510c4b70b1d287e19088e4936306044d84859843e216250cc5cb08ae1782509c7a10a4614c45098a1913091876134861d020d2276260889d078d15ae059856a943b037431a4a1b8056132250cc5cb0bc1284e3d084571425284612c8933046208bc5084a178962138250ac58d07b5284e234898494230c9c18449fd8f06170c3cb48bb842608542f748b9847604a414d456d8d1227f41f44233846622ea2b5c1810ada15ac2b488b9048d15b60c0856c864716342c08322941f0f5c506c3db005a0caa505c45d074212aa504c2a305f5281e0ba81c6940b114424184a4844f089c11485fc940710242e049cb8b2e0c7c26485750b120f722a6c54d0bdd133e2d681b3099e14fc4e58264940313042b483c693ff0afc17f49fd8cce19224fdc75f058a1c924fcc713058a1d320d0c25704a608c411781a11313068c33c40f381e60ef4458493188062622207c40f126127de40787db100e0e9421184aa93eb13dc3b049f381a202fc35d49d9895e1302481c2251205038e11280e313b127c62a185cf0bd927be2dc84b9038613724f6c22511f127ae39282cb0ebd27a620d87ce91a30b9446848f785820afc38846a984621aa23dfc8f70d891b863f387bf0dc2184a4f3c2e5119927961dd858e93c716540e546618b6e19824f0c28105fd18ce308821b8c66086a44cc2651132099a4efc487094d) (ReplayFast.packedGroup 6 0x174c2d2880d100a1eb43958419054a1a740238abf0fb1259607981610b9e17445648ad30ba6171c2c285730b0e160c2d385a501fe08fc2cf8a630bf61ffc3c887250f4e0b94055893d0c7a18ec310860712ca1f2c3e98ad1008e041c06f827f09fa06b4264817b03b1259627f8965083e0cd44be847694c7169440688050f5a1cac20c82a50d3a010c02387d909fe107c5314ad381e6169c56985fb0f220b94413875e95ab13ec27b87d495a703cc0b085c70b4e1e5c17288270ec92b3e567881695a3139c26485450a5a14bc4f781a5801206920b0c0f30b4e168c0b087f915861e32567c5fb10152b365618996959717ec565416181e6169c2d181611597202c561879095930c9c1928ac786f2281e0088013061105862fd80f30b4e168c50381610f2e205c561c545115105862ae85610b2623040b087251012054c0558a3f8302187e51f824682c3164c46085a70b4608fc2b08419158609043eb826b0e52011c05581610c3d090656380ab02c2151450988a905be1e4c3c38783008e0a941204ac795821c52561c5930b4e16942d1823f0b3e2b0c3ca881104d6200c17288a909ee0ed420f85f1114a12342348543158b004400980090d3d2b0e55f899715830b945094a0781e616942d1859f0b2e14ac5034aaf8a9622a2503c817100a0ed450340f38b42203c3fe80f3118a15d2079c5a1101e03cc2bac5fb103503ce2d085a5100e03fc470880f1216244c2cf859301e61f6c02380f50d3a230439640f58b260a8c2f08a9108ae2aba079c593076a15d420f83350b1e03cc07a823508ae05243404a0794ba12c42a284fd0b1e13744548a06957f0cd42a2850314fd2af62a2835892b7171c4ad498b8846262a55dc5450ff1214e243841d10a5195600986549573108c19a897512560c6c38c4ab78e922adc3ec4ab195621f6a55bc8130ad61fea55ac03d15691a762b0869c956b00fc13a4ab38b421d9a558c74b102a15ac3fe4aaf8e3214a43b349438abe15843fa89430fea104c4044aad8fb214e43aa490d8a8a1372209c4131219267e4cf872e946f28dc1f848c9876a25921b8c371119115f61b8857c910f0dc44434a4b86e2292a526c371149908f61b8823c8cc70dc4331494b86e2252a41ac371106900261b8800880230dc4008401386e2004a4b6c37112d90bbe1b882ee905f0dc441741bd86e206f2478c37111e1227e1b8889e80ff0dc403f4a97827e051c21f813293b7019410383890056051a4c8c37113211c7e209871f135d042628081088e3f21944864633857a2a5a0a4c3d7005a0f6a084c71f03c5021e08381090292021c31949678886163a452c55d0ac20f5c1ed80a3062222921a1c1070686037c197887692cb107c3e04951881e204a4a1c865135d103e0c0855f0ac202cc2b582470fb21f4c31e8609081d24ae28183a506a918b62b0862d03b516261bb84570b1124a64eb89da923314943b2461f8212187c12345898ff61cac23584590fbd15d625c8589066a107c458886701ea00f421c8574921b0c54484485f8b3224623f6c59b10bd083e107829a8fcb0a34495478b8322068c1dc830c87c3031c1f0469d82c2250a307c59b125118062dd890c87370ae412b40498092183c3004373844a25921b8c37106e626cc4b384e70fda0e6c3c585a70b8217ec1fe869d0fc91fc62d98950873b06040ec439b87360e742fb87f105ca17ca047c08f04d125ae285819b12d5038611480e104d123660c088d913612aae145859511292aa615882fe954f05440824aa58fee02cc38348c98a6a003400388c90a4a004a551c315122d09ae40881810ef9098e135856104c52a8639f84f70fed2a7e2438336953b1a144d84a9b8832170254cc41912212a5e2e688798b2621e254ac21f0d110b2e0c782ca95270c6c23583d695230e242f0496585ae259243dc36f10f52a3e22b84691379232615d812b0bae1f0c4644991858a05140308990950f02cc1e447b385be1eca542c3810ab12a0e19c83fa935326a403e87990e9e14cc4fec5f70f2d26a6541874f0a661e5c363878b13522a140a349a98f062a0c3a785330f2e26a43b482a7044227f4363878b014621545438a8580c22a12543c6350c7e051408e829505a2209a4d4c74f150614cc3cb86c70f162a3c4d4814500c220bc54349a98e9e2a0c29987970d8e1e2c0aa89a9150b264454349a980c226a42228851150923be27e88ee951b04ac0a24a8b8a8617ca541ca83151a2a2a354c22f0d5107de16d81f705312a3e413874e951b14943a74a838f2217ec54187969517115423289bc95070e245414a898bf61e5a543c5f70f312a162fd87909507116c540c523137929fe2d884df09b6160c25c88a90a9e071a53ec52d0a421f7a13cc28704f129ee243842509490fae0c084ad043e16b40d982690c86191c34286070cca0fac26244d189da12b42d681b30c4a27042684a798a6a14943ef486b825621aa53bc5330ecd28061478053022115d62ba8a00825b002c0964a2f807e010426f43eb89e628ba189c5ab07d50c061808312836300dc0d848238b5a208a530c5af140515f6142857c940316245004a118b362982058c5b1016127e62cb8a1081eb16ec07a471f8a021c7a14ec5b1053924f6110893c825b175c09643598b660d62487c5bb121d06862cc81a08f6b1ed448949158b76)))) (q (q (ReplayFast.packedGroup 6 0x49a104c1f303fb107435a41f38b4a168c2cf8a55132e200c400808702c2049c0518acd0ae616143dc412789ee06042ae85610c3d021e2e78aae808f027409780f30b4203fc2b086eb0fde242c40a85a5030213dc4038087008e1184228872d01560aac123863d0c762ae431086070fb6211410440478b421694403841d12261bb41208046810f16842d28807013a205427b8181121603cc3fe8ab1016610542118335122e0c4449540478b421694403841d008e021c24084a4810f168438c85a10b4a201c20e8a0a808f16842d2880709ee060448587ef0dd603fc2b08127048e18f431d89750c42181c3ed8845008e021c0ed41278b42244c2ae8561014602ac1ec872d062207cc46d409d825e03cc09385a7013a173c2e881fd0bce0b9417482e7132e1b1c4de807f09860e8c3c68079094d07f6093809d0ba2173c2c285730b4604bc07980ff047e07f413f807906861fe423ac4870a8a17ca1a1c45d08c210745648a4b07b909fe079812703fa121c2f9809d0ba2173c2e985850ae6168c097859f04fe02cc20a8545038b121c3d5885508ea18f419c87d70c42071213fc27f090e1bec1c084a684ff10745648a2283fb1694093809d0ba2173c2968160813b169c0798127025e03fc11f859f03fa01e413f88cd05ca027213fc5a50a4e11743f941fd8b4e03cc09381fd05ca09b617482e7132e1b1c243885100fd07f607981fd024d02763c683b5013907f62d285a3119a2b3440141c5808e26fc1fd409d883a121c4458597119a0b9417482df01ee027435a8a050966117411e41a5828e05041588132824f04bc07985a11226242c2d28807024e07143fe80b3082a01e40d2872d04da209c3b341c58ae616840fe81c50e59090625583ab12d907f62d0859f1216169440381fd0fb6011c27d80ff108a10742b080ab0556091431e86210cbe0d0c1888a0b14461484228871883fb13fc19a888e838b16842d28807083a1184261856a824f16842d288071216244c09780f30ac209043fe80b3082a01e40d2872d04da28240fe89af0af215dc31e86210a5a168412087fd016610540d2872d0b4a201c48589130dda167c2b584230fb6011c29081070e32037c240844704fe214409381c484db1bb44b684fd075621442ac84810a8208662968718834b157c2b081a483fb14b407985a1025e09043fe80790b4a201c48584b112261bb42cf85210e3212043de83bb088e129c2c78127046a209c42881fd05fa01fc1368555043115ae2d085a5100e1294240826b8a421c620f9c2a70ece07cc3d741c5838a01fa120c5a10b4a201c48584b11226167c2cb83b5083a163c11b823509fa1a041938a1b07b904be079859f025e09042d185a50b4e09ac3cb8817100a0b9424388cd14aa16142e787df0986262c55b44c3883a238a135c5a70b8e09ac2438853119a0b9417482e70f261e34363856b00fe1e1c1d3895c84d7171c2d2855d0ac22004293818109ee118c261826b0fe5130e2e3855d0ac2164c46085e10e460a8c05584c310820912357c3350fe10906079812f0b4215742b0881b102a16940c084f7100e09043fe826b8166187a120c45f0b260ed420e88a4825f157c2b085a50e2e09040598415025e171c2e985cf0ba220143d687df0702277c224846512920a94395412f8b4e1694135810b8b4e168c2cf8591021614dc2938487119a17b417282e905be1e54258854b137a114c1dd89e5088e027c09745278b4a168c2cf899710060b944548a550a960582120c5a5048215cc2c285c70b9e17443fd88050fbe2b2420e845d07ad09062d385a5048209ae3cb89e7100909062d3824110a62334172878c848316942cf89970a6e0b942938a5502c3002400880130d41042e23388be81e7157c2b080f30166105408581610bf61c940d2c44f055625220b0c0f3016615742b088c702c220240a98a3e82c3058408580f3082a02cc2af85610d5e168c079810b118e09ac0b084150782169c0d28241156d09ae059823f0abe158413587291386091a463c1610b4e16942d1859f118e202c3ff8791101a0b942e388a90be2152c24685371213004400480130029231e0b0810b01e61054059855f0ac21abc4b285a70a56231a357c5c70ba603ec3d6840f889a0a944a441a595a2058608580f3016616842af8561101e206c39689bb0ce621a40b086af048d042e07989510bb2042c559840f0bf62022085c0f312a2042c20a80b30b4e168c11f855f1596160c2b985d30b9e17442fd880b0f221e9c17288550c7a1824484854509fa209c18889ef0a5a06942644acb8216169c2d18aca9567254408585a50b462acc4058abf0ffd2ace2fd895082171684085495181e6169438b8ab315ae2b4c2e38951157e2012569c0f30e2e2acc56b83c10b4e2b4c55b82c9158626a256bc0b30b4608fc2ae8561102209ac2df861e95a71c5c568cabf15992ace38b8ab30b8e174453e4ab38e2e169c4b288c70592164429c8a638bc22a44293845b0eb125962d188170a721d8a463cac30f2d1c5e2d0862d94ee206a0b0c539156503ce07981610b8e18b446387f48c5b03cc0b085d30b8e16942d180ff15a62b3c4b28a630e2e03ec2fd80ab0fc61b743ff880902a61e9c42a8181157e18f431d87cb0fa618843038209808e18b4043c1d90412021a531c5a301e605842e38ad3159e) (q (ReplayFast.packedGroup 6 0x169c3ca80470e1208f4078859f12160b9413c8287046a161c13a88bb039101762d380470b3e0174120824b01ea265c37b87330d8e109424385450a0a2af413f88310be61614109831d00fd03d62cf805d049603d40de81c104fd06f607a824b00ba1694023859f0e060a240e085450a0a0c5c418858b037903d6125824100ba169402386f10e8203c4243842501e9092e2d383690f22092c544436986d2092e120805d0b4e167c1d1899704961cca1e5c3cb0be1092e2a28505150a1364540424180ba1694023840f04820b944b884750e050906125805d081e169c023859f132e1bdc3cb8487084a1ad403c878d140a0902207c5a70496103c5448790881f092c1b4c04706d201741e3c2e512e10da638285fb0e150c8e3b282c50e55092e0e7805d0b4e011c2ae85c70b7e0f1c1b48acd07462afc3c3852b0f260604191878d08420ed42c9824b0a462a3a1d1cac100b90da6151836907450f1e56186f686d30a1c42b43478012004c261432389f60f1a119c3a10945045e2e785d1002503d644585851579017e2cb852680bb1684023870d0b4a201c48980f10dda167c143805d0e9607042ad891504f625b411a8053140203d4340405d8b42011c38685a5100e017c212880f084e1f6c21087fd07fa244c14380f109f608cc40a8181062a01743458609068e126c08b42338b42011c38685a5100e017c212880f0bf60856295881a80bf244c2d080470e1a0a1c2d2880701e21bb408c805f0e96156c029896c80bf1684023870d12260a1c2d2880701e2294c08a840f0ffa028c08c80430dda1584119832300be205427b8181048e18ec303883f03b201740d687db113609da02fc9130b42011c38685a5100e03c41438a53022a08cc19181cf081e1ff408c86ed042a017c045852b095601e440d4323850e0b8c1918368881f16842d28807122603c42cf8a45017a02743da827a8467028c2d080470e1a1694403891301e2167c14382330f5e157c2b0880f12960cd404e87db04f6105c3da80bd01721ff4207872c8ab70a240e082748a4f0c9c47244dd875211c2248c5cf0f350f2e248807e842b12c427f88fb0c9a015410a807e868f157c32f8609068e0f2c02180a30221008e0118a6a89b3174424685ec898700443554469822a046c077805300fd112e004801100261a52209c6d310d5102e0048a4c85df174456441bd94d20bbc0de43c783020c542ae856111b50e6602a811a84ef015403f41178abe0c5420583c68217013c08b80f58056078202ec55d09f226e2023c0470b46169c02e80f50f2a042614286ee81eb03d402e85a7008e03fc2af85610b3e0424243839908d21e1c13b810b0f1a26bc31e8609082613643c9410b8b4e167c023805d01ea03fc08484870732042c3cb82770ac2113438a80ab08960912085c59f01fe011c07a85a700ba042413b8487073211a43c3855f0ac2171c429810b0f1a1c7c3c94277890e0e6413b8797054e0aac3c1874f13561c5213bc48712b504262cf8277132d01762d280f5008e168407f859f1226242c40381c102121ff420e850512b2017450584810e3101762be8505050a07044128a6700ba022c25441098b42011c489859f12161694403857d0986042440a87db0abe158438f44c38546264a084c28503822454084446988461aba13bc1c105ca0a141cc827504ee122c343444d883a118435a444b883a156c41986ad0bba112435a439983820b9414286a50be109fe2a2827e86b310544f4427f8a0a09fa18bc4e507321372104c451041109fe306835881f3152c25b84e481eb011c07a80f90b46169c13f87f90f2a202c0598415050a0c5c4af844b089a205c39482c910ad09fe2d385a501f203d4023859f04fe1ffc3c881c1050a245418b857d0fa604244a1427f8b4e03e420c846904fe1e34059895f089611343cb8715059226a2234c5a701ea011c18b8a890b4e011c07a831705460e8e50982df0f060a941a1c9a90e290c5e151828510ad09b640282a70f4903e607c85a30b4e1e5407a8acf008e0a1417283170ec508f62d185a5100503e607a80470b3e169c07c826d0f2103e62fd85a701f203d4023823f0b3e09fc3cb85c70b2614142a28a13150a148c2f682df091a08f213fc59f008e03d4136c1c105ca0a1413b8587158507ce2c581c109c2299c04e40f981ea011c07f859f132e0704172828504ee09d42c3823701f2056c2f8412f8b9e12ca093c469121103d602385a101fe167c489890b11c216940e08807050a15f448a87db01ea1ff4059850503c604240bd881509ea2a8a07ac5a1101e15d42d088c50b42242c4898047050a070407f88e1101e14140f380f500861a7417f82c90e5903ce1da841f1525027611b8982808f1684023874b0b4616942d387470e821ccc1728475008e1d0c2fd80470b421d2c2d3873305ca168c3a38a130e91011e2cf80f3025e027402381270b46169c03c81f305ca265c3ca878d090e1144120c2090b9e152c2f641f380f2168c2cf8a5503e6121c46685f30b9e2aec104c45d083a221c00480110616219a0f9c5a503e61fca093c0f3008e049c17285a704d90716428882e824f03cc023809d0b46082409380b304821fe2093c0f3025e027402385a30412049c46685d30b0a167c12087f9082a0712120c0f3008e02741048475024f169440087f30166) (ReplayFast.packedGroup 6 0x1c3a4bcc059051e07a24b7c42712dd259611082a70485257e2fd8951102d257627a825c92b7115c3f443cb8b6620bc1e54959859219c24a8c5330ec51ece1d480770a1e296c2ac4445876a10841ed43318256050a15cc2b9098506d60da880b088a0cc223dc22d0f65111623d8795088a0a3438481b510160a2c3a385a70a3214ac408451989ee2a6a0dac1b5102e14643b141b588f61e54222828b036a169c3a385c109ee20442978762836b111414687090812200c20d87d7029e06d22bdc5b3090e15ec2f84445888a0bfa492c41d0fe122ee2298ac48a3314ec18e89e308a614a4562431d8b9617245624137845a072418e82dd026e146410748578b4e1b2620a89248cd316cc2f7447b88f6205c314c2c313c111ee22282810bee215c40c4445857e1d8a198c5fb102d091e03188ba844717dc40b420d857605120dac5f7103106762e885cf1589055e290852d0011052e2d888e0814b13ec3644083814a088a019c44502ad006607280b3043e011c3348673109219d4434860b152a09a423d8247020e04140a5820d14720064041803300e20cc431481b4809b067402646ed8a0a07cc37640eb877a03ac1fb494b84d209940a880e68a37173c28d85ee927f15c449f494386420c6c503454d8b9e153245fc0e5117d23ce02385a50eed07461bc801300120044184830d07ad06d60e881b489f312b40d984f887db0fb419b48a3890e27c22b7c4090bb513e62b7864b04d1058e0418162867f189431d883f0c0e13e40c084ad09a223cc19f84c48493228c12448b5845e22d2497c3a90ab124ae16080d5028d23ae2e888ea92530a9c3b24923883624ea486c5b1121922e61b683770a79162e27a841b0bcd03462e988b902520342177c143028e236c013858a825f0f7c09782ef0b1d24862e885cf002204ca34fc69f09d21a5248cc15f0322068c18548e18b9e288246dc3b9076e04ca436c19b0a1607a20edc18103b5214e203893683fb121c2d989f1041207f22f5c3ad0cfd0bae2358459121107ee2f5885081a30bac0fd829e817f034405f868088cb119422a83788fd3148c4d94783877612341fa467d808e2492335c047082a24ea333c443092d192643689dd0efd16be299875e8a271054491448f843e08843c1447f88fa15b221bc3bb091a236a1b3c5230fd10c1e2e188e0846b123c2f841698b9e1dca0a7c3a5090e2572053c5af0b86100c1d883e301ca0894133856d10a6190c3248393060e193c335866705260a5411a80a68117066c28581e901161562053c437029e144c0b4847f0cfa029c1b3491793a210cc252447388e61782487c5ef0bc225dc548851506f70de41bd4473919a16cc548897708e50dee008837a91fb1cac232880c91cb171c2e987ac8297052c55346138fc2184a3dbc6350cea0fa22bdc4870af616144c78a828db30e441f387e08c831114320416d82da0842309c7b70db2184a471c057011914662ea851891c3088450e88548e2724643ef46ab8016000c355414982920f5c18d8ac680b70c7c1ad83550116016c010801f13950ad615a871305761d3228cc519053d236e1fd8873088d0ade11682b6918f11ac1ef44b38baa12ca15bc2b70fd9230606b80c3002922fe05587b89177034c0a348b78182034c00a48a58292284244dc22d056e183a447c50f02d500be0178308911b02dc1ff48878c9e0a5228fc4ef09d21f5215ac2b5056e1c4225dc51f02f212ea1bdc00900260dea436c5910b2a1dea435c4f512f113ce2d684f290cb171c46148538b5e29ca357c59b0d5d197e2cb865e8f7b0dc453a47b9808e22da2f3c0470b8113ce27685e683e716040f943eb89e60faa337c5ab0cdd1e6e02389b68d6b0af435a43a380ae0e8a3c5c5c70bc11cde0238736847b031c11e412788be049a26cc5b309b112462d8849081f316c407c4787897a24a22c4c3c10b111c8e1618aaa87c30a341f046a98a6629e224dc52b14f90b2e11782ca870f0e1c24d456984561aa21e6c5690799088e11182448e3f0dfc23c47178b7623f21ffc3ff107621944464715843e26ba32ac01100121952381c50f14ae01fa377c053023508f605c823c8cdf13ac33743c9876210041e446ed8b72248233fc67f0326062c0cc86788cff1cbc0cf818f0cfd1b5e2928908863b08b418e46d3846219e235ac45b15191abe067888504a6095c2c6822f081e287c340465f863e197c0af46a5863e24e432fc78b07b90d1632f83448d3b2834511468b8bee1d92343c4e9125d06d60b281b48c9b0e1c0334131853204c414f461f819203ea098c1550261186606589c88c1b159c47c45ff8a461bea2f3c1b310d916fe0d983728b1701d40334475830611d22bec191131115ae30c80e6878b13b44ce84ad0c8620b43428625078a13122b0c5810bfd049e22b81268ab702dc41d4527806a00dc13144c38b9a178224dc0290655072611681c888eb0c64262440f94d600bc1ee43a38a1e0e6e1d4835c86d30c7c2848354863b165415c8254862f03c408a427f8b2e29ba13cc74d0a5e1dea04ec58d013a243a13bc30d0dad092e01d827684832a5c0aa813e847b03143534235806a00e423d86d880bb032402e41c38b72070a0e4c595073506f605c80c50d9503d605c80c50d41017605c80c50d75011e02e85a30b4e1e54023870912160b9415085a300ba))) (q (ReplayFast.packedGroup 6 0xc017465f80061c0a31bc0031149141e00185068c43000c3524277800609da209c003082511a600184688b7b000c4c845b98006284226fc00309bd135600184d48b6f000c4fc45b180061f0a184c00306110c3e001830e86eb000c1ba430d80060c322cfc0030f8d15ee001896c8ad3000c41745518006227a03fc00300fd153e05b844f08020ec44a4454b880e241204ec09d01e20a1c5294549883e0fc22a3ca3707ed1516161828b05fd150623e85e4833b152417385f282c7058c0ce44cb89961eca25dc4cb0975052e0a5819c8a771bb40ce45299232067228ec8e103391446486819c8a0f197c0ce41c3838606720f9c1f30339137626e819c8a0b132c485449189220672043c0870339140e55f819c8a0329fc0ce44ff8cc2067227ec8ef0339138e271819c89cb285c0ce44e18a9e067226fc663033902c6058819c853b0a740ce44db92ea067226bca130339135641a819c897f210c0ce44b989962182238c471033912de4a7819c82bf057c0ce44b191ba0672247c8fb03391196458819c837f06fc0ce41bb8376067219ac335033911362a3819c871b152c0ce43798a8206721b7c4d503390cee25c819c838307040ce43398b62067218ec5b703390b4e282819c857b14040ce42bb8a0e067214bc4cb0a2108f62dc819c844713fc0ce42118a0606720e6c4cb039907f6272819c836b137c0ce41a589c206720a0c4db033904162a2819c81f3135c0ce40e38996154203dc4b7033901ce258819c80bb132c19d403f8996147201ec4cb067100ee412819c806313f40ce400d899616f2005c2df0ba619a2001c03f00060174039400380f600c4005803f0e42112411186e90bf61b7c00680030bee1a0434d845108721aec41e821100f2100436180db10fe170c15488d504461ba401f80790d86000c005800d00621a6c01d803d014602b418e86b881b708b4156878480e70e241bc404185a20bda01fc6c104461ba42fd86df001a000c00585f70d0207f42d385250a6a14bc1bc803f0906058c41e819d10a61b3c45e85c104461ba42fd86df001a000c00585f70d0207f412f804107fa1fc4493403f801a000c00584e7007d00c6039800d0006002c01880150bf21a042fd86e910ca1aec206891103f901ce0068003001600c400a85fb0dd217e434084e70a5600fe34f8545145d00c60fe85a7008200fc0068003001600c4232846708c21ba435d85f700f21a0411e80f90d5610542e085210d3d00c600580310006003436080730d02120c25283fd03fa169c14b40738bee14cc374403180ba1b04018807b001a000c00583790a76019437481450bee04cc25f868080bb1494360403185620a8c03980a3093204d40fe85a704be01040068003001621fc11282c90dd217dc34082c10d8620ec31a863d1092188402e86ab01b6038c49281b50db6249c16980e5006101760fe807301460104006805d14f622f436d86cf07fe241c37188430dc901ce03d80730006002c082836f06ee0694374852900ce051c0a082bd02650696082837706de01ec039800d0006002c2fb86810576019c0d242bb80f6002c16282fb02860b7c099410583fa169c03d800d0006002c3608105058a050c0198133094a0ff411186e90bee1a0414bc9d102c61b3c482819c82c716c42a288ea820b0aec14b40318da200c40828163020d0846020803d075e0ec410886da847b00ec006803d0d8608f418ec28d02210a5e0a3814300ca04ac1bc42118b660fea0fec31d089a084414b81fd0d8e08442dc819d007e00ec1c6444d8d8e084401f831d0b7206742dd859f00760034001800b124e17041c6c4e709e2079c35e431d8d8e08442dc819d0b76167c006800300160a1414386bd124e263211cc4050bcd084610882238a661b02108c6c7008200fc006800300161ba410882390d86088c2fb89270d020b9455a88b3050a067435e84f10bcd088e01f803d04450a5e01d803d07fa046211cc6c7000615a41408a68842308443744223850e09d417286b084231b1c020803f001a000c01e800b0bf617dc36f868105ca22cc2bd41fd8b3e17020dac8490d121b6c22686b0812f025c019419d8ec606742998816833b1d8c4af880b036a1df40ce80790ff2114422e81fc833b17dc40c86e5042220bc0ce42118ec617dc40c895f1016214429284830a6a2b120cec2110ff2257c40585f71032067453d8803117a0bf41478861114d08462fb88190ec6257c405819d0856281450581fd8a4a2b120fdc28f05660bfa0e2c5d30bde17c40e2821105320a5c11d8640838b003c11c8641053506760e28819033a1fe418e8222838b257c405819d0ff206d43be8709008e1b940e282d105be20bc17287ab091e0eac3ca81fd100610243448643105a24f42e0872909ce11840fd8558838b07144af880b033a1fe422e84510c6d07164af880b038a120c1c68637958a14943b1438d8a6a1d8a0e2c6370be506764a88817036a1df42fb8819071a01e41e0895f10161b942968521033a2b1424181c5119a245a1c6c709036a1df44a888171022162c3eb8079082a257c40580470dca17042fb84e709ee20641d289d111be1d1c46b84830916145403f8ac5071a238a18ec5930ec622ec29d831c9177257c40582c70a5214ec45d498985460bfa45dc8bb0bc1260e02c896e919f16d4467470f85be) (q (ReplayFast.packedGroup 6 0x230400a833b01ae1b0c2cd81050672124c2c78535022d052605185af030e202400a80010e860604101885502a617dc407815109ba15a40a44151802a16bc000818702a617dc4078105008e170441080e389b21d7c2928264802b1d7c29780151012063c3bc85a30fa600043a184ed0016038c2e081510f22064e06f83ea831f168c00a87d31012248c10540e38fa600043a184ed0016152c49185c102a21ffc0788704802b0054404800b0ebe16bc0c7879103261de415f80cf0186038c29286b1083e17dc40785b30f06099629a8908832700043a1821f040623620c7c015031e002c3af859b05020afc363418f802a202400087430ef2080c0c781930f4d080e005875f0b5e0aac153872504f61e9a00ac80900161d7c2d7801504921de410182ab054e1c943d382d9104d09262cd828104560afc12b4203831e1e9c00087430327088446c418f8ebe0b64393401590121e4400a818f03261de20c7c00b085a03fc00087430366168c19e84ad09da16bc3f186dd030217dc407818f06221314341868d109221a431788ad073a005c024418f8ebe00043a181810b5e20a43d389651126002c3b68101043e00043a181b309da1b9413480df0bde14fc08984f300861a64317839c820315c45184015901200540808778802b002c404879101c6107c1da84ad00021d0c276875f0b360f741ed831106421b0c302880f0b6629240bd818f098a005434182eb10921b9428d40e380021d0c2d184ed0d790056005875f033e00541dc859b0b5e176420f85b907ba0e0c43d847701c6279208ec00b0b361d7c1298257033e1b0a080c7050f2212b4000874309da16bc005823f0302087c2b782910ffe0ed420f8101055602ac42c82490c6a0c442fb88490d1e0f743b6880f0ae2133a080c9fb05fd01d615782fe8017047403a800b0e4a1fd43af85af13f6080c3bc810100f20ce4082807d05f60ba42b485bd12a614d405c8921006617b208ec075001604743bc820393d601da08ec07500161fd40808725078e1e4410f80010e861d7c2d789fb05f601e403e82d10dca16f43d38643023a170c153888680eb1fd44d08075001627ec00087430c0a203c17d82e50ad21e4426e85a7134e1f4a03ac7f504061c12005c5af0fea00043a180750ef2002c15182a90f4e181440780770ba60b7c38286cf0b4608d6278891c80171fd403a87790016082e38281938ebe0afc03bc28d05fd002e2d7844f082a17dc407807709ce229c3ff81931012080c10881050fa6002c18a87a70b8619b2101c07709ce105449b4193841601de20a875f0a5e16bc2fb880f0ebe00040a988a70ffe24dc08284d9150a1b5a03ac7f500ea1c143af8047000210542e0852f02a501d62d782ab00ea1e442ad821f0a9e17dc3ff880f01fe00043a187e30dba061c40481530bb606044d284110cd2140a03ac605078e203a01dc6a5007500063af807500020a3c10182fe800316bc05787a700ea05ec3af81930ef2259431d883f030e202408080010e4a1c142c587d3046a21d426e4075830e202408080af0f4e0004392826500ea0a2c14787790e0a011c49e858b0c6a1f4c347850f00ae0ea426e855903ca13a425689d280eb099403a8077030e20243af865f0fa6099c382858b13fe1de2133c2ff00a608140f4855701190996080875f030e202405787a700021c942b481eb0ef20a8411ac75f0a4a14d448485d10ad21b3c25684e90b4616bc15485c30e0a24f431d8833107e1ab426085dd1112170418884490fea0ff440f893f0007297400142078ad20bf20f5c2bf1095061e297875e82cb174411a41018c0a203a057c75f0b5e20a436d4083863a0cd4516400180021e9c2d7807d0db500063af82c505f61d7c0418195031200543848705058a264c3c8822505a216bc00082f50ef205ec4b2863510921a243ff83bd008e099c06f863b107e065c404858b0fa614d429288750bee242427f848d101d020e2d780010ebe0b14103400185a21d7c16289930f2208942d785c30e121c140e787bb0dba07ac17f828b0ef2169c15382930ca220cc322808310aa259413282670d1202bc0d6816502021ffc00085c10bee189c40784e3030d0bd63af82c50516064c17a85af040f081c03085690db51c263af82c50ce11c0e2878a588ddb01f40e2425984560a0412c44938b0a0ed41db84928dd308bc0c5828b04b11b9616882df11f208943d346e389b20cda36fca5d09bd18162fb85ae898f070414288d30af614ea1e1c9e51591052631d883f0b5e011c2fb85c1098e1814407844907860524367415187fa20840a885af104216cc36dc5f7101d1a8e14786a282931fd42b9858502911b4601880730a211b3e19c81050bdd11163e5844510411b1e4d688c08d8708bc11880148a5314a406185068d8304142f644e389d213d408284e30fa51af640f85c0846b15a411a807e8293179c26383fd1469049e2c9812702911ae611082a5048509ee1b888b683e7070411e81f3007609ec02189be8d6303dc0ac82fa8d57154414d46a58a76014c2bd469f8af60bf22d7c5af10191a6e14382fe8cd318ec41f86070c6a212445583190091082e018850912c103b6076827482a300f443b40498366087c0238269133a054447a839d0416021402446638b260a3449643cb8b361f92001c003079519860018942805f) (ReplayFast.packedGroup 6 0x88e0a78223023a1fba111c38f00621f9c11e87cd09ea03e43ee831507220d0432d867504b20c74111816307420414126425981f21f741c987e10b4a1b62126c3c709b227c4132423d8446053c3f585fb0749088e11180310fce03e43ee8391071e139c10882d30f9a1cec18a89a70aba1972111c559029e0c6c3f54157842203e43ee836506c60d84037806d00d6100420681570c25082e19a842306a9055e19a842301c70e941aa403180e6082c3e680e30ee216640ab8789047a08ac0188259049a14842968265077e163c2e882228637041425442598f9a038c3b8859901f21324194802d04b1055e10587cd02ae1cec07c87dd08220af62d389a6849b068c266415784161f3407187710b3203e403982bd03360ca40a987ef020a12fc37181568417053c3f581630bee1fbc1d2847081f303e40b1c14f0415002e274800a82970ed40a58073078503e607c877101c61f341d2801502a611c43f740f982c61f9c1ad84e709ee13d4274873b0f9a0e9407c83790ab103e61d2855906360e94133859b095603e41b783a306be19842218439088222442c78637049a223a1d1c26709560d2c0bb8265073e118218dc3a504ce12ac1d1835506361564226837900fe10a413244a5874a099c22f833509b619841aa435b89561294255835b109e1f84255835b09c21e743e6400b895a002a270c4ab06b6053c08e87ef14061bfc067828d02360bf402a856889bf0e9426f8460894b054c1e387ee82c712ac25281630f9912962cb8267063e14840bb852d04c905de21c844107ad058e25581770e7613ec1ad81530fde0f1c0b1435b86ca0d8c1b0806f00da01ac2d085a5094a1fba0bbc4ab06b6142c270817686b70cf420e83ed06b61f82270c0e305161dc20bbc0e30ee2066c2cb839507220e3c2db80d7019e030c0f186ff0ca606b40bb81bb083613242d184ef09a60c445128340899b064432944ab899a12ac0a7836506c60d84037806d00d604743f784e10f9a122401e8613076a28ea270c4ab099e0e94231845104ca14943ab44df88a223b226ec3b50d39133e1d0839f08c51336255814f0fd617dc3f78105000213162f983ab0ad112ae20e829d04ce1f8437f87cd066e0d6c3f385a512450d6e244814f0fd612fc254422382a61fba0afc22304ce14a418f815f0a0e0d6c1aa819b0346033c53844a98bee1fba253c5b3078e27c2093c523024d12961e3861289470f1c2f642338466128613d85e0893f11342ac449d885e11820f9c2d303e512662d684f8892b116419844938556153a183c047060d0f160c083c480770a3c01d448b85be1bb2093c267024d12262d5854a890f143c3514485851e1bba241c287130508ce1338232886312642184435893210d21cbc499072d120624c8494800312a40004477894e0002233c4a50001118e251800088c312ac000445f8902000222ac4550001114e229800088a31144000441d883a0002212c4250001108e2118000885f10bc000445d894200021d5c3ab00010e9e1d38000874b0e94000444f893e0002222c489000110ae245800088531214000440b890600021e3c48700010e861d08000873f1174000439d88c600021c1c39f00010d26230800085eb119c00042eb893a000214ec42b000109ee22f800084cf10a4000424984920002132c01300220024329424988be2202119c5850b92172c09341a5863a0cd40d2418f808e24720b1c79d0fc1038e071800102c61cec19e801505a6063c3f78105106215a4082829d153e17ca0c7c0e300020cf411983fd080e10443f0818f0fb908ce02385c10bee13d43f5852b0fcd038e10184f501c61f9a105c5fb0fd5082627a8203882e179a0b1c04709f6170402380a50dfe0cf400a83fd082e101c20880010fba1f841da818f0fde121c0b180f10b3d063e2fb87eb141614ac52841638fc20ed418e84870b3e03bc0b188a308160824119418790b227042794151872a0e441c784ad09d60c54513401582a212b400a87e682a305440a9c14f0239054600a87e709d2011c00585c107fa1a6443487ef02921f740a787eb0bf600043ab81530e3a05443c481090e7606044b288290f3d054e2308827129a15a20a8c2ab1076216405180ab0e761bfc14786ef040d053e299875682931034483840100021f340a787e0823b17dc3f540e38bf614ac3f540af8836241200ac52f0ead002e1c88395099900060718001030e002c057859b0ef215cc0a980150b5e17dc40784e109be20842f340e38b5e00542fb880f020a038a057c1490ef204742d78001030e054c2fb880f015e0054005875f057e09242818077132e1af20a4c015023a0844000818702a602bc2d7800b008e17dc2e0880f07fa041419c849308e214041a483dc823b00040c38153015e002c3af811d088a05240a882ff057e179c3bc4151830e20240008743050e176c3c841498fa61c143af8187015e2024005858b0ef209243c885a7124504760a4875f0002061c0a980af02a21de415f89e1023a0a343c887cb122105462d78001030e054c00a85d90bee203c2f3810510420e2426c847682931d7c16282ff02a20a1c3c88149015e061c404800b00021d0c22285da82a302bc0c3800b02a20e1c0a4894682a31d7c16280af028e0526005875f0a4a0baa057c149015e1e9a0a4c605101e002c0a487790ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x10c09582f102ba079411e83a502a905e637a82a70e1505560dd85f709121f62095c5a7105606da060c0c114da0a9c3654065904e0d240a1815511b60f6c1ef852f04ce0e1a014c34901aa24ac0a180290256209c165806502aa09dc46d823110be0dba095c349125600a4326812a82e7266417d412b869203540a183df0ea60ee43f6803305de0e8423b402981aa0f04003802700521d4c16040d384be178c1f185f9054600344ab85f70f5902261a4829d0192218c2338033028500361a4808905f6003416e8551075611dc230849707a60cc2044caa906920b7417d8551075611dc2308497053a04ac14880d5028500361a482fb05ba15441d58477092e199c1bb812b0286051406080d300c202241ba85b1041e0a7c0bc81730062079400682d2837f10bc4b94125851e0b4c0df81e2823b0acc261899b06cd02fe146828b0de102d608e821a803f0a9c15587670f5e007c3964063816a0c641e68474809b02ec3a5401f8a4a0abc02680bf003e1c642eb812b041a018403185b10d55007e1b88065028a04a4092868113b6007c0f78381011a01fa05fc7bd009b0abc1ca83890e3210ec21c80bf0826013409f40bf872a04ec05f439582560e2438c4045830601121c9c04712810e462c682310a8d0e3e20685e686f30e9424e432984ce0ca423040bf86e20abc09f820d017e1e041c7871908d611bc1bc438f8d6a11641bcc81b00f21ff21b7c59b000a003c061863707be099c195435f92461f6a196c28b06590d6e28783a506bd031606280b90d01066e211835a802b066c28582fd05ce0054174865e85830b044c3825a86cb102c0e642dd85ba0bea1b1c105150a156429e83ab0ad212421b0c2ad09150d76222800086b70e941e380008497143c47641eb83d61d6a10cc3c707e107ae0f585330ff507ae2fb87fd0bf6086420581eb04950c5e211846284b3117c23141938b461f3c0c989a70f9e0ff420b825908be0c5c230839d0bfd0c5e1d085fe84b3000423383a108a617fa0c9c3170fee00f43e784f10b461fec12c85c10bf60f1c1ad83fd07e6064c3ba435b8b661f3c1fe841706b21c0414683c705fe0fc4233800105820eec38f43178a5e1d6a17bc3ab00010b8615882fa85070eac34f4265855a0bda125c47708a61fec21e800107fa14bc3fb85f70ffa291c0e6423d88aa11da10cc5350a4a1bea103c84f000107ae2aa84c4838716cc1e385f0820310243f940bb86361c342fd8101017613ec3ed842f043102ee18d870d0bf602ea080c5fb06361c3440a84f7017704042e080470b4a1e04403842501750406011831b0e1a0ff408081c30ffa1004403809d81e20a1c08c809d00aa15ec30041c382020ff401185fb06361c3414383a504d6118422882fd05c20b8c125896f092d04061fe802306361c343ed84070822201c3fe80f1148a00f414381c3022a294c05e8680804717ec18d870d0f32099411e83fd03d6205410387db007a241c24487fd100e0ed41a2878107d60cfc06f80a310ee044c2b880230201081e38683fd074a11840008439040e1ff41a4872d05060f8c24b815b06021e04067828d02290c0610f82ab11b10a0e1fe87fd067a0c02103c3fd08c201e43c0828d065907ae2fd8265047a0ff40f583a50a120a0a0f5c5fb04ca08f41fe87db120e12243fe8807040e165c0f584671446117c2908ac883d70e840f54265922617ec18b87db04ca269a1a2c0cf0b360a34207811b004624ca132c7db080e201c20887fd07fa0d1423084670742117c1324345873e114413243178bf60c6c38683a5085e0844141c4610457000421c88ec8433148410c40bb922608ac141871701e20c5c52980bb0f690c6e2fd831b0bee0d141ad85c1134e13dc3ed881504ce0e94103c20708c10d162fb87fd068a205427b891d06b7011c489878105020cb64ff876684170e941088423066a082c230835d12fa0cb21a2c5f70a5e1d9a10cc3a50002118421c821886830edc22887c086530e7c22887188637102420d841508320ff407f82590bee2114180c80704d6117c4fb839f04cb099438c426b874a0002132c5250ecd09662fb87fc849b0ed418e83350a920844252423d89e214142e0422388aa03ea103c39f03d7114413541cd86721b020d8c2c31289058e06788b482a70e7c22889bc8017002c33440498016012200cc00b003105460058300829f002c0d8414980162262038c00b00e10476005861081f31054045c5a10b8101be2e585c90a6e14e43ac406d87421182035c5f904f501360308550806311044b34015833616642b482e705ca0a2c02681e3039a08bc37484b509920ca41c283cf022e163c2f4808a8017058c0a48031002a1dc41b2806b00de0d841b1806d0b460e441c980f90fba054c3f0840107ce19dc332800b0dc2053c08e87ef0516066c0a887cd0a1a295c1034153829e1fac0a983c70951054e0a987cd02a205260a4873a82a30d94035806f06c20d8c03680f90fba00c42d1841102a21b8427780150ee20e541c8838f051625ac0d6886d09a6010c1a2869682a7108c0a787eb02ae052439d81eb0ad212a20a4c0310b4603e43ee84f102a61fbc0a485c083d700c400a877103d61d5a0abc3a7000100c601880f90fba0d941b1836100de01b4035822307fa100420684110c261f3419a8211074a055c1ae83850659) (q (ReplayFast.packedGroup 6 0xff449d41b98ece17dc0ef876480cb070415d806483571d6c0d5876502561d9c0dc81df8bf209220dec5210eb106e6023875503721cbc17e8287014a1bca0dcc047000e0a1437980af0a7506ae095856483470d24021419583f206462968758831b164c159890e8317011c42783d682571d6c0958765031606440ca87590bf606340b6c39f0b0a14b41c2816d0ec10636172818c82db011c1eb829d04ce05b4379419989121d720cac5cf14810646095876505ca15cc45485430eb217ec0c6c6cf03860e7c021875d09121d520c5c12b0eca16d417285d10be217ec205412b85ca233c26b852b0ec213a409587e9091a08e43ae417188021d720b6c9230ea905ae20e8a22827b00bc15b413b934e1cba09cc9230ec104a64ad878a821b0e9423140f1874a099c0af805d06d103464fa85c08143100420886f30eba02743aa402f81aa04d411f889b045a0ad424a80f1027200bc0c881a30cf20ee409480a1028604341a4846b086a1d641f784b2805f04e4068841d03ca0ed411f8135056a08b406a859b0ba616cc017858f097611ea068c0f10eaa1d8427a813907fa246c3ae402f8ba6125419c851d096e03443ac802f118d04e607880d50b3604e4207857f02760d843b3413981aa166c0c881a30cf20ee409e40f181aa166c078857f027204f608483da8273099c2fd8138827717dc09cc6330ec903c60788767021204e42fc8266827308fc09a82b501aa258c2fb88790ec90426236834901eb17ec3b240f1847e04d415a822d0ba60b7c2f7816d053103b61d680d70cf101be03782c914c503a605d881a819b0a7408a406984ce01a2062c3a911c501a628783a50ab20d5445c85150cc1019614289550af500ee029808d0236083c09d8460804b014c08c4007841a009401d8289018a03b4003848301e216ec38b8915007a03d410d8275115e16341fd802b084a0b941ba8480800f0094003821b01d2019403480cd00560b02066c0070512046a034c0c50512079c2878289004a00ec09c8065000e086c074811b031606341e0817b130217ec4ac88130fb20c4c4024065800e031414480ed021209dc17e8497087200c62bd83ab08c1001e003816b046e0a2407488d1018a09d409c83c1090e10c40664007818a0a24076813907820094003816f031206340c58171090e042421882fd050603344c9857b04e617d4032806912b204f42ce84770062125a0b5c0c50512079c09c83c1004a065434f816b06a210c41d54195832a08fc062828903ce00940cc86cb138a142c0d541998bee0a820cac025039e065433f86a6832b065401240c58512031413882fc832b06640ca874c82d7009c3d840c59326009407a825103de0b64172857b00560a240ef81b902d6225c0f480c50bee06f20f4c02504a214ac167416b804a0a244e282010bea05ac2fd828282d7206c2fc828282730a240f4816b0272086435d823701d2046446881ef0ffa17e421280cc843307a40128289043104e60b58025051204e410cc02b043203d20b5c28902d503b617180ec82730a7c14e8139058317e4150429f8512086c10cc21903cd07a628781e884370a2408c41e9804a077c14481e904360a7c01381090ffa17e417e82cb0af50a7e01286bb03121d6a10dc289046e03a448a827511a21ff42fc80cc83d304e40f4821b053e0a860848680853f00940c481090ecd086e0f485e3027200ec01e8a45051217e414e81dd147a032410d8375092e09de17e82f70af5086e012828903120bf42bd83ab041f18e423041e9804a0a2401581dd004a04240ca81e58bf21d9a0eec29d023504e607480bd01eb0a2408840cd8af6009414480cd022200ac4c982830bea080409c82a0819b009414481dd00a615ec13a4025819a086c144820d0232083c0128807084a17ec13b881a804b17e4144820f132607940dc821b041a046408880cd05fa15ec212828301ea17d401280650bee01a41638804819b086c144820d0222028c0f281ad041e00ec066824703d20a7c16087db0cde24d2160c2dd053e083414489930076083c0f2821b0222033412382fd0af60f8c05181ad050617d401282c100ca19bc03482c7061b17dc3ec42c185820b764c982890436083408880cd05fa15ec09c82cb850617d2160c20d0512083c10d8111019a0bf40f4857b07c60a0c28585f70bea204c01289c5054301a4032c38b00c90a7e1068289041e086c08c80cd053a1ff42fb87fb138a1d6a13bc9c50ecd091e02c842f0231033601d820f0512033417e823d899615ea10dc1e5043309c415040cd87c6083c14481e505fa06e42bd827100a628040668118837b0b240de420f85ca0a82066c431019a02f42fc8680841b014c2bd81ef85120bf20f2c28903c2014c34f41bb870611820dbc41d076a16cc10c417387720c320aac593094104ae20587e881a70e9c03f40c18816119a044c47708ce0e94219400d8bf200342c985970bee0d2402185a710261f64203893a8087099c1d284608053248c3ec400d84be178c2fc82a307c600340b980d3069200a40218a650a4617842e589b480cb0db41d0847702ba125a021c5f90546097c2f183e3001a019429a804280cb0d2403281468087034c2fc82a304be178c1f1800d011205cc01483490a6605e420485a705fe170427380e50522091c41380a301820624292801312d2) (ReplayFast.packedGroup 6 0x68e2cd82c304f617842e4809e82b701a43a680f5019a1bcc3aa815b083a0bac1f6875d013205bc291876482df021c3a785a70bee12244918767097e1d8204cc08701321d3a0adc0870e9e01a43a680f5019a1bcc3aa85a7027211841cf8451037903363aa8087051a033c00e829d019a0e7c22880010eb2056c0b78521068905be1dc83b501f903d6034874d0b36021c3a781a3031603d40b786f3051a033c33183cb019a07743b282ad037e037c3a8872f09be08942e1850904220d3c3b083dd075e12620b7c0f500d21d34043874f0b4e05bc3ae80f108121d84021827b02ea17020b7c0f5074a068c1da816f0ece06e4231845f024e1a2a0dcc1a301ea0e940b7827b08a2092c0dc8764841f169c28c420183160f2c37980870e9e166c2d383ad04aa15f433f85190ec103d6034874d0bf21d9c0e480f4818f1d340c583c1018e1fb20e4c59b0391068e034874d0b36099c2fc876703461d940e4c2c30251068e2fd826683230b0c391828b075a19e20c5c58d025e03020b8c28d019e0e620b6c39f07ad04be2cd832101ae0f72069c57f127e0f6c18880a30982210441d406b88ce118421580d280d301ac3b3812f03221d8403484d5095a07242c98129010e1d3c10f85a70fd2177c46c83b70e5e062c18884c10d1a21a412185c102f605b2034c06b0ece04bc0c887650bf601a4108836280d304bc3b285fb03461c44035876702e206443b080870e9e017418080690e5d064629587650bf604f4290819083d313a426a416d8a1e25e43798419081205c43ae412f80d61d9c0f4810503be1d943aa81ef010e1d3c2fd816d0ad20eac27e85590ec20b4c09741e98eaa07bc043874f0b4e24120efc1170ea901ae2fb876500d6077c3aa84f5139d072627489ce80d717dc3b2806b039217e402141c9810e1d3c2d3875503de1702071c4e709de01743aa831f04ce038a0bac4bd09ea13dc3aa872f074a099c45c824b008505c620f83a502df0f1c25384cf0402118a0a5c40d002904f61338340821305c400a40678b36019c12d40c78eb6031c3a680d50b3604243b2846d07b20f6c1c282ee821317ec01340c7827a1d32033c939045e08c41908678804f1d340d1875b002a105437980c7051a009c17c402f805e0324084801d12c61d5446187650bf6068a017c42d0eaa042400e4027826a1d344f983e1051a019c017875b002a1d942ca81c9110a009c12b402f875a183c0178027848205bc013867880cf1d3409a89f3051a06841f083fd00ce1d5420881ef0eb5019e08d8021022a05641cc80590aa2239c42388ff152e0db4033412f8bb61cba06cc0870e9e1d6c25e85db081a100420883c50eba082c3aa406f8b2201ba04fc0870e9e007437980998b4e04e404f80990b2e021c3a7801d0de60cf42d3852b0eca17ec0b58337015e12fa04ccac90132027e04f8766818308bc369409f8bee14ac3b24099876e0c9c2cb801d0de6174404f83d1025e052c2c780990cf208bc06c88650eca17ec060414b810e1d3c00e86f30b4e07a204fc3270b2e007437988910296027c097c339010e1d3c2d380ae813f021c3a7801d0de6165c448841d0ba20edc2058447067a0cdc2d381750cf2027c09781e9815e01ca0bac597010e1d3c00e86f303de169c25a812f02ea269c05784e50e5d052e2e883b7064e165c043801d067a10d424685b3088e10dc01e814b013e19e40ba86d0833315e450a401d803a045e0f7805f810e1d3c2d3852b0e3500760f780870e9e169c02f871a801b1d94043874f05560074388800d0ecd022e273808a80bf1d9402f833d066e045c25f8564822f066402fc3b50842083c2cb805f1446218c19286790a561d942fb81e9022e1d9a0f4c5fb0bee07a43b383ab0ad2070a107c1ef0ec213d410741e98bf617dc0f48462841f021c488874e83df0cf41fe8407082e1d7410781ef0eca164c511852b09ba0df4230420f882e09ec3b281ef8aca06ac3ad84070eba105c1fe833d078e16cc433803d078e07bc1c68467041b0e7c100c4510eb107be2d983c709b217b42e784cf0eb106ae2088014803b176411f82ab003a1c420b6c5fb0d9e12442b985d102da1d6200eca650355005e00b801d03b1023e114808e83d30f1c3b3403b91ee0bfa00ac5fb0aca07bc0f480870e9e169c01d85c1078217642738201074a11c42ac851509d21d8429687590816022403c874d05160052100c755066e241c100403b83d207bc2ec80870e9e169c14782fd0ad20eac01d842f0eaa0cdc2e0890709ce080625f836283df129c0cd8755010e1d3c2d385c1120e139c08284d9150a1d620f4c0870e9e169c39785fb0bee1d9c2e084e709f613c43aa810503830e942ac41ab80fa1d42095c5a7131903462d384f110dd02861d2842f0001021e04387670bee1e1c0d582810e9a011c142872f01420342043c2e503560a043a68047050e1bcc142872f0256247427b84f10ec2021c36785d1032106ae0d580a182560ff420a80a083570bf416882e505b215ec3b3875105fe06ac15185c50b4204ac110868b0bf20b2438883ab016e091431a86b30b82139c2ac85df0a7e150423b412b82561d340e081e785020bf20e0c12b035706ac3a641b986361cba0d5c2e50ece17dc314876482571d6c0958767035615ec0dc87550bf217dc3b2827b008e0eac29584610ec2))) (q (ReplayFast.packedGroup 6 0x5200ec6f300160034007802f0eb61d5420880870e9e169c037871a802b01bc09c400d8eca17ec00e8765001a24a43a8800f00161d540d5875b005e1bcc043874f0b4e0d242fb80af01321d9c1c685d505be0ce42f7400d801e002c3aa81ab0eb607bc00e82a3010e1d3c2d3874d01aa003409d400f801e1d6c005875503561d94208805e801f1c4400787650016077a007c0db003a0a8c155874d001e1cbc145889501da0032007c00b0eaa07bc0dc400d839e0a2c2f589448017003c3b285fb002a1d6c007800b0eba007401081750ec2038c0af800d0e990086007876500421594007876500961d4400e82df004e1d3415582e10e21009e00a875b04ce01ac007876500961d4416f801d054608fc2cd847b004e07d40e2857f0c6d0086007876500961d4400a875b00161d7400e82a3010e1d3c2d383490e220aac3a6822d0796280c3794015801e1d940058108801f021c3a785a700161d74010875b08021704005875d010e1d3c00a85f90a561d84010875b001e1d3410f801d054613dc39782fb05fe1fa4168828f08a61bcc23f8088802b1d9c0b7800b0eba0054010c00f0e9a00741518593004217e43b385c710ca1784548871108ae0a943ac870f0ea100862c98232801f00741518595001e0a3437980f500421d9c2fc82328043003c14686f3039203d2007c0870e9e0074151800f00ce1cbc2ca85a704a6068412b8761018213dc01080690de6213c08d4069801e007415181a100ce1cbc3b084f7010e1d3c0058a610eb9019e2ca81cf051606c412b82310cfd003e00e82a300ce073c391828b001e03b407a86f280cf002c3ae80870e9e1cbc03386f30ade273a033c59500161d7400e82a3019e01a4441875b0afa1d8402bc4f7114d0056453875a801f165400e82a30195002e005842303ca002c20f875b084e1bcc1fe80150eca021c3a785a7139e07a448e400b80161d9400785648097007415182a9054e009c388400f801e1d6c005876502960f1c08b85cf0ba200041c187588017003c3ad80870e9e169c00586f3139e144c03b872f001e019c388800b139e12f400e82a3010e0c7419a82bb01061d3415287510b9a027c232854710e6001411d86ab00ae012a04fc5cd0b1a0eec1de88f10261020e19a831d0b2a0a2c1c8825504ae19fc1de808280ef003c3ad800b0de6273c04388570e9d002e0338711003a0a8c0058751054a01dc3a6400b8b9a002c007801d054614ac0fd87610e5e03643a689e3051a04dc132400b8fd2172c16880670e22003c00e82a30016114c04f847303c9027e00e82a30af216544cd874d054a1d42005c01d054614ac3b083bb0b9603fc0338711001e1d6c19e80870e9e1afc2f089e30af215c43a682a5016e1d440fd829b025a1cbc4cf864109ee18941f8800b0669019e00e82a310b61fa400e82a308b6003c03385e10ae2027c3a680f30de60334063828f0e5d03ce1dd80ff01e61e0c1fa87670bf2117a079c01d0546021c43986b1012a050a066c06f01b21d82063c9890039027e00e82a301ea027a033c5cb0fd1003e00e82a3001e019c43c85930b92172c079875880cf007415182fb003a0a8c00780c7047e29943a882df0aa21d9c2fc83a706921182007c01d05461c4406d800f03161d3415582a50eca019c3a8400f8e22036c1da801d0546021c3a7800f0ea20aa415287650e9a198c119812f0de60644397852b041e1d82007c71101b6033400740db803a166c2c9874d05561d92066c5cd0ba61a2c3b3400f8e2203343a6800f01b61d9c345801d0546019a066c01d05460aac3b2806792b6130a007c3b5003a0a8c09780cd001e19e41d680c3051618840d38066801f0074151800f0c82055c2a8829903f2083402140cd876a021c00e82a307961bcc097874f04020a2c397820f0ec21f04310843f018604c40ca86788197220c33f8068803b0334345801d0eb6032c20683fd08221d541d2846108a61fa2065c0cd010e1d3c00e875b0b4e273c25e805f0eaa032c31a86750b8213a42fc820b074a1d743f4845308c211dc217847d07d21bca065c0cb0e9a021c3a789cf0bb61cbc00e81a30eb50336043874f003a1d6c2d38767019a1d7420080150eca056c3aa85c102df07a44e7415b803a1d6c066875d080200543b2815b037a1c420adc01d0eb6100400a8765010e1d3c065874d016e0ffc4e740cd8ece00743ad80cd0eca23140ad875502de0f1c48381cc837b06f439780cb0e9a00743ad806f12b21d8433586f2837b00743ad84110373021c15e874e82df021c0b7874e8347156c38a871112b21bca0b7c25d09ea275a0adc0cd0eca021c3a7801d0eb6169c08b840d09aa170427489d6822f108c1e381c302ae15a2066c0cb0e9a00743ad8079002a052c1fe83c708cd032e00e875b01961d940d5801502961d54200875d019a066c3b340cd8d16032e4eb801d0eb6021c3a780cd019503d62958761010e1d3c3ad80cd8b4e1514364872e81970b0c04fc0770de501a614685950586094c12a80cb0181007607a8755003a045c3b2401d8bf603d43aa809f00d21d3407a875503461d94066801d0de615943aa84a70eba0cdc0b740cd819a0eac034874d01ea1d540d18765089e17dc3b38569151503360ad80cd0001027e106809e819b03d43aa80690e9a0334379841d066e1d740d1816f0ec9) (q (ReplayFast.packedGroup 6 0x3fc07086cd002e14bc3ea40e1800601040d984f10b4e10bc1d2836901d6038409540eb8006010434189b106f211441cf85250895016e2788489008203fc09584010daa005c02d40e190921a3c1c983e509a5016e04c805a81570174001804101fe13c404186e7100a035c3bf84890fb210bc1d2801710260da40554017836613cc0c0869910d2192c31780170c49035e02080cf851a031e4ff800a815702ac3fd40c3818e1dda055c4f10b4e213202dc4f10b4e21343fb4045825610040f54003808204ac20684050bf617e400187f3100a201c022877700b60a8c0c3852b1001016e2c98128808b0a3448f40038bf604ac20b840d07fa010400184bd008a07ac1da805b011f27543bf405b819e14ac13f87d8808b000c2fc812b0bf6101420b840d07fa06cc27885a7008a1a64269832f0a5602ac40d85b312fe126a022c21f0c9609a406f80450a560ed42cb87d910360c7c02d888a800704ac206800303d501ce2798a9d0d21000e2fc812b0bf6101420b83fd008213c42d3808f01be000c01c8303065e0ccc32b80730c8e19942798815102616cc433848d06cd01ce2fd81b309e2169c134826310ba0e4c112822705a21a6434880730c5e1a140c181d9003622aa001c1b309a61a64325862f04d2098c1c980d7043a089416888e50b66030c0c687d90efe05c400140c38f5a198c3b5407380e61ea2047c3b50bf204ac2fd8405082e0ff402081b309e2169c04784d30d32192c31780d70b66222c24683f701860d9c40940c381fe13c42d380e1018627343bf40c384be087c3df80c281c300f42cd80cf07ba0d2c146887c81af03fc40a86eb1036030c3c0828d05861aba061c1b309a2060400bc0170091023e1da80ff03660cbc19983f70cb216042d9861b102a206c27986630d321e04434864b043e1894047894a815720143ec88c90ff5019e15f800a80b705dc24d404189e2169c075805b1536010202dc4f114c1010602080eb09e2073c2d38067063624742e0805b06b2066c3f9405b80b600f40cd805c80b70ff40db805b1039019e07580410256106c033852b0fb2201409e88c90a4201f61cf87de80cf1054022c52b0ff5010607584f10b4e24740f584f10b4e010403e80eb0186247409583fd0836102403386830c56011440e82491009011627986930d6e1a6432584f103660114204841b07fa169c06b87c50fb203841d280f1069211441cf872b0fbe129c40d83730f5a293c1ae80ab00be08b415681f700fe0bec000808105a211f40a485670bc902ae05584d081e3106c02187d881af12b4278827b0b2605ac18884c080cf204c3fb87d500ce2002020c0eb00fa030c34784f3102606cc278884910ba208c13082d101a2073c12f80f106e61ea41598073008208fc14840c389e22a62057c8c5082a0b1c0aa87f30ffa045c1ac407d81d601f408185a7018613c418d8a9b015d030e15180eb09e212b4279812b0d220ff42048419082a017c342831b001607ac2608875062205ec49c80d701aa030c07d82a9020e06dc0cd803c820f249c3d281f108f5040e2fb85fb01e204ac068805f0d32192c00582bf0636040c11288290351040e42d88f881c3011407080390666195c11385fd04d205f408181d881e313c42d384ad01e101f607581cf04be08fc148807d030e13c42d385f70bf603c640a80af8b8202bc20487d50336200203ec21f05460a9c15580410d0626c418d80fb00fa1ea2020c849008223e2075c0eb0dea020c04c870701e2061a07ac2ff01e70b1400540f184be073c14881790df201d603a800a80b7142402d40eb89e2169c2e080830e1617ec079870701061c2c07880eb0bee1c32078c36b103a03c438040eb83361bf401e841101d503ce041870b09e212b4279812b0d221a142fb800b0bf61c34079870106d610440cd86fc81e70ff42cd85350a4a13041a3831108a223a2032c23d00c903b62f386f481d706dc38040e3859a002a06dc19f001503662178156818f12243b7409f8b461a1a041c533001501ce409877b0c9208b408e4051839e074c27b805100e62b5404188150bf2027c06380cb8bee204a063c39d0a46114c225409f8bf20e941bc804308ee1c1c550847d01ca0fa42fb867b1026182c32580c710722a943d4877b0c920ae2043c267089619840b6408380e62b5427381b3035a14442c183390dbd01ce0d98073035a139c288878704be17dc011406988aa01a2028c4fb036606b406c80510106027a028c4f709ce2b5438388010196109c18e81a5036a03ac258833b089a1a540778051073601fa041c1ad036613ec27b80870bee020a06cc1ad036613dc043831b09f613dc0438083013e13dc56a88010bf20336126820a813f14ac04f40cb89ee2b5419a8800818f039420181068183004c00480110615027e3ec848f10090266297800a810f13ec27386d10faa200419a81050369020e4038815091e1f6a03bc5ad146501be0cb800a80d301a41ce88fc80d31f7c17a827c80bf0ff420c84090eee10543ba841b0ede017c033c27b076a0e9412c812680bf106c3b784150eea10243bb841900be1e0408b85cf0ba21dcc1cf890080bf17dc3bf404b93da1daa017c2af0015009e29a800a80430b1c005401d927a271a00ac2af058e1eb2007c41d10cd0036023897a80170074006800f00161d54043874f0b4e) (ReplayFast.packedGroup 6 0x3d419b413f844611da07dc13f01f505160a280fa8287050c07d414985ea03ea020c04101f5051e15880fa817302e407d413d8bc60bc201fc5e3007d007e2f6801e827717c400f41398bde007a09bc5f3003d04d61c6801e82630ba400f412f85ce007a096c2df003d04ae172801e8253150c00f4105820a007a093c339003d04962e8801e823b173c00f41198b66007a08bc5b5003d04562e9801e821b107c43840498302012200cc4030031030e2cd80c2802f166c00b409d885e027201bc453006d042e01083228017106c00541098afe15c4227845d141d041e205801e81bf10a403f40378b96278a01ac035006e0e4c36240a381be028c3dc4101808e170c110830481eb0f1c00f406f8bf6204a028c5fb00f201bc023800d0faa0de40cd87071002014448e40af8b360f6c0cc80ae81cb051c07d4051843e014405980e508061e6c0ea861c81e7108c22f800081a721644498372819701e43c340b18bee1fea035c083019501a603480fa80cb020c3ec405d839e097c09a83c101061f6403580b1003e034c3b7818f0dfa019402e40d380d6169c067891d0df902c6041830c80d7020c3ec81cf04be139c56a84f100de02c40798337094e14b432a405d8e721f4419b88a70bee139c27880b1003d002e04187d900de106c20c83fd00160f1c0358359036e00f402e846708a20e7c32a405d8b9e0e3402e406b8832066c005402388c60e0c0e886fa801710642f184090046002c4024023820e03fc40e841907fa008c205810c80470ff4204841901ce03fc40e81090046041c03582e702021e9415380d3004e0582069c0f50a9a12443c785710afe1f0440084e9095a034a083c40901ce106422881068213019c17d840901fe2074073841907fa15a4173815700d6102c083c39f020701cc0b0410185be034207ac5b505da1532079c5d106c903a622f831681cf105408040e389ce13a424f40db884a11a206ac5230a621cf2064c4e909e21d1205dc18f0e7d02a63c688a70f1d01a609a80688123035407d406f8bee007a032c5b3078e10940008467033a0eac1d080e280b7114439e405386ca007a026c05300b6297a022c0f301f5007e081862d009a036c00f850f0089007e05d87810096206c06d8065043e007c14e84250ffa201c24980fb051e03d200fc06501761e0414782fd05a2024440a850b003e18d442488a1035a01bc0f1401f851e02ec3c0804b1036007c032821f04be090c41d817b0146078c08a8485042605642a882f081230a3c17e82d105fe1f6c05d87810096206c00f8065043e097c02387c90dd60244121883b01e601d40bd818502fe028c07d87af022a156c05485c301be0564301873705e2190c092864f095a122414a861702460eca048c7db09ea0b4414780bb0f02012c40d801f01b603fc032821f04be011c31a88490c7e1cdc45085c101be06b42088407004a042c08a87fd100e154405180c9017a0ed42cf87af01f61a0422285c300c20bc414a81250246047c04884ad01ce0c1c30d83b281c30d2407d406580ca1d2c3cc8007020501963cc806501d202ec3c08047118a0084070852b02aa1c3440a86c90ff901962fd806510360384386410380ca1c32078c9c703021ae2077c39f08ed038e0b2847881c3008434d40d78516038a032c0db0106206c070808310360cb43c0801f01322054032879901ae0cf41d2850f0ab2145419487fd00f211dc4fb847d01dd01961968781008e026440a828505fa01941af40ef8f6e1c52075c28503e502ee196874b017618b2070c31b0e95036e53b857481af162c3ed402d87aa00b451540c38ea60f7c057c0c304b6036c0b9400b815e002a068c7270015030e45a800a81571aa4005409583fe002a047c205001501ce292800a80c30624005405d8b66128a025c0210ce10106030800a8047017c37a401780160a3415f861902c6220c36540038082033c01180410006005c21285a700ba13cc09586990d26192c35b804b0f0217dc2df877f0ed61734159815503d610443b783a5000211f417d82d10c1a1792025c05d09e61a6432580230082000c00b84250095017601180410006005c21281b309e2169c3bd805d0c8e199426985c1065e01cc3c085b3078e06dc1f881eb0b0a104408b876e80e717dc295877e80bb008c0208003002e109402587810bee023a025c3c708ce00041bf805d05a20b7c025405d8b66070c4bb8168804701cc02e80230156025400580170082000c21285a70c8e199432286b701a2158c16b85e508fa000423385f7074a030c55687d48187005c001800d0326114435440958b4e13c40d980ab0c8e1994269832f0bee01040018017084a025400083f307560e94077807f002a0bec16d87ad12ae0fe43d140958bee169c05586470cca03442b186450d6e11f404a85e4815717dc10f88f90b7e025616882fb002b0054005405d8082000c10f8017084a06cc2d385b3078e119c000837f00ba09a447c80df05a2232a02ec3c70b6613c4323866509a60cbc2b083f112fe15dc2c284a706f5008e12f88150046085202dc119012a046a022c42f074a08ac1bc40178082000c02d801701ae030c21783a506f2000421c8045073e002c292877280b7005c02080cf0eed005e05585d900ba097c00b800b0bee008c414826d030e14bc40040178016010402d84f10912)))) (q (q (ReplayFast.packedGroup 6 0x1642178a29048d0296023886a8137229c402408d81061dfa044c11d02520292037c0830e1501ae034891b023a0294402405388ce044c07a809a801301bc00440518422056c542808c805700ac1bc400980d6002201ec28500f500264eb8813007a0e940048073004e1274225810701e6010c044403d80a203043ea803d120e122406187f680a3014c3bd874500a204ac05389710e0e063c3fb80b300a61dec02380c70fa901463a289d71026014c3bd879300a21fdc05f80b384ce0e9405940cb874a002423040b393ae204c0048073004e02cc23140bf8e8a014c3bd87d5019602fc38340cb808e031e00589a6817f1e4c3a289d71026014c3bd80510fee0a7400180bf024e0a5c2ac8a85021204ca05fc01108c201b41d58171017d030e007880081830b4c05640bf809e04e2037c9d700dd0156070829d0c3e0152059c107089502be0968138803302cc00c893080a7014c041881281230044230405380a6033c38340538bf6031c14580530e8a17dc0534087801211da029c5fb018e0a043c985a70b820ff4005841508120e943fb88010b360ed4004807308c6117c04340038a7e000c082403f8122014c07080c304ce00fa056c1050ab22a141d5808c814f073c2738ad501920e940828558814304dc0838073004e1dca046c127020a013c0b2808c813f03d40078137065e14fc04f810480fb114403e40958af2161c0e5408d820a04e2045c2870bf201ee09582fc80af04ac0f34055807e052a029c09111ee0384057403f870e0392009c53f013d004600880090155004600884390142004a004c5f70011004e00485f708a211240418012802311440048449010600442fb8013813202fa008c4510012020c0588009010600442fb870a80230e9400480110ab210540454011801210542d08011089a1704274809900d500460048449082a17dc04180a70efe1b9c11180ad074a0ddc01f80f3100a0f2433980190c161e5c07580cb00ad00260048095002210e40508451087a020c0538105074a05b4079800107fa07ac22480130dce20143cb877f0e160ec400c8a86802701e43bb88a709d209e2008c009014e14542a98095074a0e2404187df11da1dcc13380790df500261c48009014a1614092811d01ed002604a8009087a10e409b8117074a00b4029804f000203642ac829106a60bfc047808c801301cc03d8095071211242258009002600440e084e70422143c39e8055124e291a02ac0130022002418480c101061f7c1d2842f019e0d5c3b980550302013c504862280f702541d2807a81ef004406080f502320fc41fd8425026e056409580f6812b026404a80fb0faa1fdc0a08907020905061c480fb02e202543fb8141014a229c400414181f60e24273851f15aa05940b9874481f70e2407d84e70a3e13d456a810502ca05cc39c40fb812a03ec0aa83890282058c052891b0fa1058e04a80fb02aa291c0824155871205043e784010fa202942a985150aaa05d20a0c125023a195207dc09501f60ff420384110fe603d4099c0010aaa0eac027813681f711242e0855d0abe07ac18a889c817f1f6440987fb09ea104418a85c10aba157c44e40a581ea046400f409588a20e24039844b0182002400980110caa003c35084f50f41003e07a8119001d014e1d280a700a601ee284855880a7029c01680530192031c17980a5026204b4027812f074a0a3403d81eb00a60e240418073012a03cc1b58936812b2654009801100820254099824f01f5029603d83a502d603cc05f407b88a201ec05280f5017f17dc05540a584ce09aa03dc0a70382031c146828109ce11441c48073068e054c530816080a702fc0f58155014a020c067814100a605bc4fe85a91055014e0aa80a505a6029c1c4812700f605bc0b18169087a014a0b4c0090182004c008830f03f901ee0938155014a0b4c05f80a70712020c1bb851700f6265409c816304de00ea0aac0a7074a08442ac40a5818e0a34140811b014e020c2ac83ab00ce0bec02789fd0b5217dc3858749014a1f620a0c35908221bf208dc28b018d02fe039816f07121144009800900220c3c06080a7010605a4093814103fa0b4c0b140a78712020c29f8515018e0a0414580a708a2054c39e800302d20412053c177018e0a2c14085150a7e0e2405389bd02361cf2053c1eb044605dc063828d05160a042aa853f02aa168c05f80a7046a1cca053c5f70b46000c03382fb05a204b439a82a9014e1d0407984b9123902fe05f80030ded05de063828b0502155428a85530a7e0e2404187df0f2e04443a484510b4e04140f5816b02ea03cc4d387d882eb0ff42088001087223b432a411b80060552088c74900061e5a07ec671009e0eac04785f4809f04c4097807e805b143c0e0402b885e01640df802d06b50016002804f03c200ac08d8111084a03f20b9c2d3024e007c2278558828305940298127028105c6092811d0895045e08b801e82df019c4f0416d822e04ac09d416b83d60a2c041809900af17dc3a4881300ae20120b4c5f70fbd05960938583024a04740a0c0c10281058e1c48163024a047400981c7025e019c17d4163820a049c09c801f025e10e40e380730025057e2c98a1882b70844497410d876a107408c80f5021a167a0a2c041028905562fb81048297187c07083d880f701ec09a801f03fa) (q (ReplayFast.packedGroup 6 0x2f436580610aae078a00ac08300021684004870b0052004402140138bf20002007c5f70001000e145803a800300042fd80010012000c041800f0026005402b8796802b097c10787968027000c04180cf0e15003e00180830017046c3a4400380020024001801d0efe011c00580150a321c2c007808b0f2d003e3bf84f7001e080c009400f89ee097412f81cf022214fc0d984ad043e1c2c27b87d9085a19f4202880502320ed400780770c6a03c200ac0150012000c00e877f008e000454d892309d2004a00ac003003a0024000870b002a05ec3a4870b000e1e5c00f802312ba1f62011c2bb12f1007e3a4870b051e05ec003879709d21c0c12e87d8802b000c00e877f001600240008749051e01d43d686b90c7620fc43a801480170024001801d0efe011c00080230e161464001801d004600040048025024e1d240228013020a029c169800b067a0e040558165072e162401f801e804b1dfc385804709d22a6a011c0030c3e011417d804f008203942c480aa803b00840af87e88007000400480830ff61dfc00180a50025006e05b84ed0c4a0cfc26886350c7a18ec01c88490c12181c41f8063009100561048013820a01443ec400f822a02ba005c12d028e0bea001c4e9071d00060418001007a000c00782fc8007003c17f806700120004001800f0026013c17f82a30262014c09782d10f2e169c3bf800b01ea005400d870a802b109406d80a30049002e3cb8805117e01bc02c800b0fb222343fd401382160bfa007c0090002000c3cb828b051e1c2c01180150efe169c068801d0c6a1a3c49187d900a6170448e84090ff6201400780f5065e0cd400981368047000c000828f0e160a2c3bf80090b4e0b44096804f0f5a008c15288bf100a248c07a805f0fb1008e027800300020a3c385800900a60eac530880501ea0224013813f0fbd000e01182fd0002002406085a300a6170414780110005008e011804f0002002406080530756168c1034023806a000401182ff0546041c07a812b05a2019c0268033004e01cc0b088bf0ee5002e14e800a809b009c03980fd068d00d6011804505fd008e09580f5132e00040048023006a014c2e0403f8082051404b80e480470bcc147805a80170a3c0264001800200fc3a4800909ee017402b877f008e01a40b68573024a04743ef891d0ff60e7c2e083fd0046002a034c03f00ba015c3bf804700021d2400484f700d50176000803f0e92002427b87970b4e01b403881370a7e044402e85c107fa105403487fa80e3169c27b801b009d01b63cb85a700d703d4501880480a7139c27480ac807f000407f803f00a601ac09b810502520bf4064806d050205b4398812501761cf41d080ee80d7013c1d5808680a7041c013805280bf108c0ab403f800201c401f812b026e015c00484f700f2017c035407989ee179c1fe826b001501c6000803f0012015c07a88f309ee170408380f507fa1024073802f020500fe07f803f00db0bf417d8067052100fe004804f007e0eac019808680d724dc0824033820e009c019401b8036170201fc5a709ee170401ac3fd00160e94048401b87fa055c005400387fa118423383a501ea2072000c0010036000c037806b0f2d006e399806b0de1000e00080030dee002402b86f5025613dc07683fd006a04dc00d816d08ce04a43808125073e0d1a01ac3fd01ea041c1b58701005e01cc1a34015808a0bea001c009019e000c00a89710ed1005627b8015053a00d409b8467007e01ae143807a807f04a40a94035853a041c17e8287005e00ce03989bc802b005400d89710f19006e0238079109e119a00ac0f505fa0a1c054400389ee04ac3b4801b0bcd000600480030e9201bc067877f006600fc00087fb053a0bec0c084f70b4e0a8c00a85db10b218d431d88490c0e240c034805d036600d2034c06900fa119a034c0f5020e201420387d90fbe0e7c0dd405d824e047409a81388003060427b80b70bb6290c1fe84010fb2201408c80f5000204ec1c18125023a1f7a01fc5db00370ff400d403380121d2427b825f007e01143fd82fb009e00cc034805d01b21f642088907026a01aa02ec0f50135000e0018067019e016e17d80b3009d000e02e80030de20a7400d802f00da04dc233812900b501b6017810700a701cc39e402f873e01b200dc0bf009d000e004808500ba097c00d800305fa00bc148400380060282017c29d05f600bc27b85a70302087c07889c70c6a18ec424868f0c0e240c001809f006a06b40d98127019604e419b858303f900d612f80351142075c0ec82d500a5006e27b85a705a204b4027808101720aac10f80f1138e18d431d85c30202212431f8607107e0a54149852711421cdc4818121029a059c038814f016a18c40ed81ed0036276202ec00900ba1cfc39886f100f202941bc873880bb021400480c304be0bf414881eb09ee0174001813701ea229c3bb405d80f200341bc805c8187002427b804f0172179c1fe80bf8756024205cc3ab004e01cc04381070ee50216042804505f6013c01d828d01670eac0138073010e041c1a34085808a097c17d804505fe0a440088033808a04b402782ff008203940a280b9021e00cc2334053810a02d201fc045007e268c070829d0c3e01540a5846102860d34029409f8b4e043441b809e814f0414169855880b3) (ReplayFast.packedGroup 4 0x5200bc037012a035c06a4015801e001c00085a1001201bc364800700de002400a8017011a020c1d287490dce004405580e9100a0064453879709d2131a00bc007002a01bc0048449011a020c1d287490156005c047818f01c611dc06280de802f0e940418449000e01bc00489930f2e087c00b84e9019a11dc17d880508fa0b442b6401781f2000200ac00700de0024046866b00c9001e067800f0012001c27b808d016e060400a8a4300ca229c00b80830f2e02744024017889203fc00280090036020c1058804802b002427b80b70302290c1bc8064800f000400485f7002a020c3a48007014a019200ac73100961dfa002c015000a03841bc801e800b00042fb8015000a00441bc4005802a0a740028971002200c2002c06501061b9c0028015002e002427b80010b4203fc1e08797043e00844e380f10b8a0a9416b86350c762444069863f107e101c0d78295003a048409184af02a22612010c015053a00bc04180d10aa20eac23084510e25005e010801700ce0f2c13d8094804701142a882fa802b00042fb801480431dfc010815f1399007e0228054803b0894424863f01ba1cdc14a80930246047c30a856a800f0a3c0154005800217dc0418749002a0a741478007002200bc23382fd08c20de40ae83ab00fe084c002832b07b2))) (q (ReplayFast.packedGroup 2 0x20c3738019124620140328423074a143c23080f311d9005600380450ce201bc4c982fb00020024224858b00ca0e940168477042e02ac214813c800700042fb8007002a000c3a440158292005a003c001000e0014005c0830161001e00085f70012002c27b8007001f00042d0891d00dd002e00780830016) (q (ReplayFast.packedGroup 1 0xde400687d8800f002400184f7001d000e00085f7000e011400180010b42002404680830e9219c44c9806f0686005c00a858b0046019402080c4802f) (ReplayFast.packedGroup 0 0x4c8013000a000c0058000800700042fb80830022000c00380cf0efe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2297276 : (runProg 6 (evenMask 217) (s2297276,get4 s2297276 0) p2297276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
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
  intro h22 h28 h58 h60 h64 h80 h88 h96 h118 h120 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2297276 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4141,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1119,(R u60 Z2226 60),Z3325⟩,⟨Z334,(R u96 Z1421 96),Z2409,Z3763⟩,⟨Z550,(R u37 (R u1 Z1666 1) 37),Z2677,Z3951⟩,⟨Z879,(R u118 (R u101 Z1934 101) 118),(R u121 Z2938 121),Z4033⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1242 57),Z2253,Z3437⟩,⟨Z436,Z1499,Z2466,Z3841⟩,⟨Z605,Z1753,(R u120 (R u118 Z2780 118) 120),Z3971⟩,⟨Z908,(R u120 Z2051 120),(R u60 (R u57 Z3000 57) 60),Z4055⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1309 u28 28),(R u101 Z2313 101),Z3572⟩,⟨Z473,(R u96 Z1538 96),(R (R Z2562 u54 54) u58 58),(R Z3902 u22 22)⟩,⟨(R Z700 u80 80),Z1839,(R u120 Z2833 120),Z3991⟩,⟨Z952,Z2117,(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188),Z4092⟩⟩,⟨⟨Z287,Z1353,Z2368,Z3663⟩,⟨Z496,(R u96 Z1584 96),Z2644,Z3927⟩,⟨Z771,(R u37 Z1873 37),(R u57 Z2922 57),(R Z4011 u22 22)⟩,⟨(R Z1017 u88 88),Z2169,(R Z3207 u128 128),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4147,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1135 7),(R u60 Z2233 60),Z3337⟩,⟨(R u71 Z361 71),Z1428,Z2415,Z3780⟩,⟨(R Z572 u28 28),(R u101 (R u65 Z1692 65) 101),(R u120 Z2685 120),Z3955⟩,⟨Z891,(R u118 (R u101 Z1939 101) 118),(R u121 Z2942 121),Z4039⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1251 57),Z2260,Z3505⟩,⟨Z446,Z1510,(R (R Z2486 u80 80) u128 128),Z3868⟩,⟨Z631,Z1760,(R u118 Z2788 118),Z3975⟩,⟨Z914,(R u120 Z2056 120),(R u57 Z3012 57),Z4059⟩⟩,⟨⟨Z163,(R Z1313 u58 58),Z2329,Z3578⟩,⟨Z479,(R u96 Z1542 96),Z2591,Z3908⟩,⟨(R u7 Z710 7),Z1845,(R u120 Z2841 120),Z3997⟩,⟨Z966,(R Z2140 u58 58),(R u121 Z3136 121),Z4101⟩⟩,⟨⟨(R Z298 u69 69),(R Z1365 u28 28),Z2372,Z3707⟩,⟨Z522,(R u96 Z1589 96),(R u60 Z2649 60),Z3936⟩,⟨(R u1 Z830 1),(R u101 Z1889 101),(R u57 Z2926 57),Z4017⟩,⟨(R Z1022 u88 88),Z2193,Z3255,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4153,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1171 71),(R u60 Z2237 60),Z3382⟩,⟨(R u1 Z398 1),(R Z1444 u124 124),Z2427,Z3786⟩,⟨(R Z593 u80 80),Z1712,(R Z2697 u124 124),(R Z3961 u22 22)⟩,⟨Z899,(R u37 (R u7 Z1971 7) 37),(R u121 Z2977 121),Z4043⟩⟩,⟨⟨Z88,(R u121 Z1271 121),(R Z2270 u124 124),Z3524⟩,⟨Z455,(R u96 Z1529 96),(R u121 Z2516 121),Z3879⟩,⟨(R Z647 u69 69),Z1773,(R u120 (R u118 Z2793 118) 120),Z3981⟩,⟨Z922,(R u57 Z2067 57),(R u121 Z3036 121),Z4080⟩⟩,⟨⟨Z182,Z1331,Z2356,Z3593⟩,⟨Z483,Z1553,Z2618,Z3919⟩,⟨(R u7 Z722 7),Z1861,Z2858,(R Z4001 u22 22)⟩,⟨Z973,Z2158,(R u121 Z3143 121),Z4106⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1384,Z2376,Z3713⟩,⟨Z529,Z1605,(R u60 Z2656 60),Z3940⟩,⟨(R u65 Z847 65),(R u101 Z1895 101),(R u121 Z2930 121),Z4023⟩,⟨Z1054,Z2217,(R Z3260 u128 128),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4161,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1177 u88 88),(R u60 Z2242 60),Z3424⟩,⟨(R u65 Z421 65),Z1495,Z2435,Z3792⟩,⟨(R Z597 u80 80),Z1732,(R u118 (R u101 Z2736 101) 118),Z3967⟩,⟨Z904,(R u101 (R u71 Z1997 71) 101),(R u121 Z2981 121),Z4049⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z1279 121),(R u101 Z2304 101),Z3566⟩,⟨Z467,Z1533,(R u121 Z2529 121),Z3896⟩,⟨Z695,Z1814,(R u118 Z2797 118),Z3987⟩,⟨Z945,(R u121 Z2100 121),(R u121 Z3040 121),Z4088⟩⟩,⟨⟨Z187,Z1338,Z2362,Z3651⟩,⟨Z487,(R u96 Z1580 96),Z2639,Z3923⟩,⟨(R u71 Z748 71),Z1867,(R (R u120 (R Z2910 u88 88) 120) u128 128),(R Z4007 u22 22)⟩,⟨(R Z994 u28 28),Z2165,Z3158,Z4112⟩⟩,⟨⟨(R u71 Z322 71),Z1390,Z2380,Z3722⟩,⟨Z541,(R (R u96 (R Z1655 u80 80) 96) u128 128),Z2663,Z3944⟩,⟨(R u65 Z856 65),(R u101 (R Z1904 u69 69) 101),(R u121 Z2934 121),Z4027⟩,⟨Z1067,Z2221,(R u64 (R u60 Z3270 60) 64),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4142,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u118 Z1120 118),Z2227,Z3327⟩,⟨(R u7 Z339 7),Z1423,Z2411,Z3775⟩,⟨Z555,(R u37 (R u1 Z1672 1) 37),(R u120 Z2679 120),Z3952⟩,⟨Z880,(R u101 Z1936 101),(R u121 Z2939 121),Z4034⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1245 57),Z2254,Z3439⟩,⟨Z440,Z1500,(R Z2482 u128 128),Z3854⟩,⟨Z609,Z1754,(R u120 (R u118 Z2781 118) 120),Z3972⟩,⟨Z910,Z2052,(R u60 (R u57 Z3001 57) 60),Z4056⟩⟩,⟨⟨Z141,(R (R Z1310 u28 28) u58 58),(R u101 Z2316 101),Z3574⟩,⟨Z476,(R u96 Z1539 96),(R (R Z2563 u54 54) u58 58),Z3904⟩,⟨(R Z701 u80 80),Z1842,(R u120 Z2834 120),Z3992⟩,⟨Z958,Z2128,(R u57 Z3112 57),Z4094⟩⟩,⟨⟨Z290,(R Z1362 u28 28),Z2369,Z3665⟩,⟨Z499,(R u96 Z1585 96),Z2645,Z3928⟩,⟨(R Z782 u32 32),(R u37 Z1879 37),(R u57 Z2923 57),(R Z4012 u22 22)⟩,⟨(R Z1018 u88 88),Z2170,Z3211,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4148,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1137 7),Z2234,Z3339⟩,⟨(R u71 Z367 71),(R u96 Z1431 96),Z2418,Z3782⟩,⟨Z580,(R u101 (R u65 Z1698 65) 101),(R u120 Z2686 120),Z3958⟩,⟨Z892,(R u101 Z1940 101),(R u121 Z2943 121),Z4040⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1265 121),Z2262,Z3508⟩,⟨Z452,Z1519,(R (R Z2487 u80 80) u128 128),Z3875⟩,⟨Z635,Z1761,(R u120 (R u118 Z2790 118) 120),Z3978⟩,⟨Z915,(R u120 Z2057 120),(R u57 Z3013 57),Z4060⟩⟩,⟨⟨Z164,(R (R Z1314 u28 28) u58 58),Z2341,Z3579⟩,⟨Z480,Z1543,Z2594,Z3914⟩,⟨(R u7 Z713 7),Z1848,Z2843,Z3998⟩,⟨Z967,(R Z2141 u58 58),(R u121 Z3137 121),Z4102⟩⟩,⟨⟨(R u7 Z306 7),(R Z1366 u28 28),Z2373,Z3708⟩,⟨Z523,Z1594,Z2650,Z3937⟩,⟨(R u65 Z840 65),(R u101 Z1890 101),(R u57 Z2927 57),Z4018⟩,⟨Z1023,Z2194,Z3257,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4156,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1172 71),Z2238,Z3384⟩,⟨(R u1 Z402 1),Z1469,Z2430,Z3787⟩,⟨(R Z594 u80 80),Z1724,(R u37 Z2719 37),Z3962⟩,⟨Z901,(R u37 (R u7 Z1973 7) 37),(R u121 Z2978 121),Z4044⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z1274 121),(R Z2273 u124 124),Z3545⟩,⟨Z456,(R u96 Z1530 96),(R u121 Z2519 121),Z3880⟩,⟨(R Z651 u69 69),Z1787,(R u120 (R u118 Z2794 118) 120),Z3982⟩,⟨Z926,Z2086,(R u121 Z3037 121),Z4083⟩⟩,⟨⟨Z184,Z1335,Z2358,Z3613⟩,⟨Z484,Z1564,Z2619,Z3920⟩,⟨(R u71 Z742 71),Z1864,(R u120 (R u118 Z2886 118) 120),(R Z4004 u22 22)⟩,⟨Z980,Z2159,(R u121 Z3144 121),Z4107⟩⟩,⟨⟨(R u71 Z319 71),Z1386,Z2377,Z3715⟩,⟨Z535,(R u96 Z1633 96),Z2657,(R Z3941 u22 22)⟩,⟨(R u65 Z849 65),(R u101 Z1896 101),(R u121 Z2931 121),Z4024⟩,⟨Z1058,Z2218,(R Z3261 u128 128),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4167,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1206 u22 22) u32 32) u56 56),(R u60 Z2243 60),Z3430⟩,⟨(R u65 Z424 65),Z1496,(R u64 Z2449 64),Z3830⟩,⟨(R Z598 u80 80),Z1749,(R u101 Z2738 101),Z3968⟩,⟨Z905,(R u101 (R u71 Z1999 71) 101),(R u121 Z2982 121),Z4052⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1280 121),(R u101 Z2307 101),Z3568⟩,⟨Z469,Z1534,Z2537,Z3898⟩,⟨Z696,Z1817,(R u118 Z2799 118),Z3988⟩,⟨Z947,(R u121 Z2102 121),(R u121 Z3041 121),Z4089⟩⟩,⟨⟨Z188,Z1339,Z2365,Z3652⟩,⟨Z490,(R u96 Z1581 96),Z2641,Z3924⟩,⟨(R u71 Z749 71),Z1868,(R u57 Z2919 57),(R Z4008 u22 22)⟩,⟨(R Z996 u28 28),Z2166,(R u64 Z3162 64),Z4113⟩⟩,⟨⟨(R u71 Z327 71),Z1391,Z2381,Z3724⟩,⟨Z543,(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R u60 Z2667 60),Z3947⟩,⟨Z864,(R u37 Z1910 37),(R u121 Z2935 121),Z4028⟩,⟨(R Z1072 u69 69),Z2222,(R u64 (R u60 Z3276 60) 64),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4145,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u118 Z1122 118),(R u60 Z2229 60),Z3333⟩,⟨(R u7 Z340 7),(R u96 Z1425 96),Z2412,Z3776⟩,⟨(R Z569 u28 28),(R u37 (R u1 Z1677 1) 37),(R u120 Z2680 120),Z3953⟩,⟨Z884,(R u118 (R u101 Z1937 101) 118),(R u121 Z2940 121),Z4037⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1248 57),Z2256,Z3469⟩,⟨Z443,Z1506,(R (R Z2484 u80 80) u128 128),Z3861⟩,⟨Z628,Z1755,(R u120 (R u118 Z2783 118) 120),Z3973⟩,⟨Z911,(R u120 Z2054 120),(R u60 (R u57 Z3002 57) 60),Z4057⟩⟩,⟨⟨Z155,(R (R Z1311 u28 28) u58 58),(R u101 Z2317 101),Z3575⟩,⟨Z477,(R u96 Z1540 96),(R Z2565 u58 58),Z3905⟩,⟨(R Z702 u80 80),Z1843,(R u120 Z2837 120),Z3993⟩,⟨Z961,Z2132,(R u57 Z3118 57),Z4099⟩⟩,⟨⟨Z293,(R Z1363 u28 28),Z2370,Z3699⟩,⟨Z503,(R u96 Z1586 96),Z2646,Z3930⟩,⟨(R u1 Z814 1),(R u37 Z1880 37),(R u57 Z2924 57),(R Z4015 u22 22)⟩,⟨(R Z1019 u88 88),Z2179,Z3237,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4151,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1146 7),(R u60 Z2235 60),Z3351⟩,⟨(R (R Z386 u80 80) u88 88),(R u96 Z1432 96),Z2420,Z3783⟩,⟨Z582,(R u101 (R u65 Z1703 65) 101),Z2689,Z3959⟩,⟨Z894,(R u118 (R u101 Z1941 101) 118),(R u121 Z2944 121),Z4041⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1268 121),Z2264,Z3512⟩,⟨Z453,(R u96 Z1527 96),(R u57 Z2490 57),Z3876⟩,⟨Z644,Z1763,(R u120 (R u118 Z2791 118) 120),Z3979⟩,⟨Z917,Z2059,(R u57 Z3014 57),Z4063⟩⟩,⟨⟨Z179,Z1317,Z2342,Z3589⟩,⟨Z481,Z1544,Z2615,Z3915⟩,⟨(R u7 Z716 7),Z1857,Z2847,(R Z3999 u22 22)⟩,⟨Z969,(R Z2142 u58 58),(R u121 Z3138 121),Z4103⟩⟩,⟨⟨(R u7 Z315 7),Z1369,Z2374,Z3710⟩,⟨Z525,Z1597,Z2651,Z3938⟩,⟨(R u65 Z843 65),(R u101 Z1891 101),(R u57 Z2928 57),Z4021⟩,⟨(R (R Z1046 u5 5) u22 22),Z2201,(R Z3258 u128 128),Z4129⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4157,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1174 71),(R u60 Z2239 60),Z3385⟩,⟨(R u65 Z415 65),Z1470,Z2432,Z3789⟩,⟨(R Z595 u80 80),Z1726,(R u118 (R u101 Z2729 101) 118),Z3963⟩,⟨Z902,(R u37 (R u7 Z1974 7) 37),(R u121 Z2979 121),Z4045⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z1276 121),(R Z2274 u124 124),Z3563⟩,⟨Z458,Z1531,(R u121 Z2523 121),Z3881⟩,⟨Z652,Z1799,(R u120 (R u118 Z2795 118) 120),Z3983⟩,⟨Z940,(R u121 Z2093 121),(R u121 Z3038 121),Z4086⟩⟩,⟨⟨Z185,Z1336,Z2359,Z3620⟩,⟨Z485,Z1565,Z2632,Z3921⟩,⟨(R u71 Z745 71),Z1865,(R u120 (R u118 Z2888 118) 120),(R Z4005 u22 22)⟩,⟨Z986,Z2161,(R u121 Z3149 121),Z4108⟩⟩,⟨⟨(R u71 Z320 71),Z1388,Z2378,Z3716⟩,⟨Z538,(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u60 Z2661 60),Z3942⟩,⟨(R u65 Z851 65),(R u101 Z1898 101),(R u121 Z2932 121),Z4025⟩,⟨Z1060,Z2219,(R Z3262 u128 128),Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1235,Z2250,Z3432⟩,⟨(R u65 Z427 65),Z1497,Z2462,Z3833⟩,⟨Z599,Z1750,(R u101 Z2742 101),Z3969⟩,⟨Z906,(R u101 (R u71 Z2000 71) 101),(R Z2998 u124 124),Z4053⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1282,(R u101 Z2310 101),Z3569⟩,⟨Z470,Z1536,Z2541,Z3900⟩,⟨Z698,Z1818,(R u118 Z2804 118),Z3989⟩,⟨Z948,(R u121 Z2106 121),(R Z3050 u124 124),Z4090⟩⟩,⟨⟨Z189,Z1340,Z2366,Z3653⟩,⟨Z491,(R u96 Z1582 96),Z2642,Z3925⟩,⟨(R u71 Z751 71),Z1869,(R u57 Z2920 57),(R Z4009 u22 22)⟩,⟨Z999,Z2167,(R (R Z3183 u54 54) u58 58),Z4114⟩⟩,⟨⟨(R u71 Z332 71),Z1392,Z2382,Z3752⟩,⟨Z545,(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R u120 Z2674 120),Z3948⟩,⟨Z868,(R u101 Z1932 101),(R u121 Z2936 121),Z4029⟩,⟨(R Z1074 u69 69),Z2223,Z3319,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4146,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1123 u88 88),(R u60 Z2231 60),Z3335⟩,⟨(R u7 Z342 7),(R u96 Z1426 96),Z2414,Z3778⟩,⟨(R Z570 u28 28),(R u37 (R u1 Z1678 1) 37),Z2683,Z3954⟩,⟨(R Z887 u22 22),(R u101 Z1938 101),(R u121 Z2941 121),Z4038⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1250 57),Z2258,Z3495⟩,⟨Z444,Z1507,(R (R Z2485 u80 80) u128 128),Z3866⟩,⟨Z629,Z1758,(R u118 Z2784 118),Z3974⟩,⟨Z913,Z2055,(R u60 (R u57 Z3003 57) 60),Z4058⟩⟩,⟨⟨Z161,(R (R Z1312 u28 28) u58 58),Z2325,Z3577⟩,⟨Z478,(R u96 Z1541 96),(R (R Z2567 u54 54) u58 58),Z3906⟩,⟨(R Z704 u80 80),Z1844,(R u120 Z2839 120),Z3994⟩,⟨Z964,(R Z2138 u58 58),(R u121 Z3132 121),Z4100⟩⟩,⟨⟨(R Z296 u69 69),(R Z1364 u28 28),Z2371,Z3706⟩,⟨Z515,(R u96 Z1588 96),Z2647,Z3935⟩,⟨(R u1 Z823 1),(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57),(R Z4016 u22 22)⟩,⟨(R Z1021 u88 88),Z2191,Z3253,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4152,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1169 71),Z2236,Z3353⟩,⟨(R u1 Z389 1),(R u96 Z1437 96),Z2424,Z3784⟩,⟨Z588,(R u101 (R u65 Z1704 65) 101),(R u120 Z2692 120),Z3960⟩,⟨Z895,(R u37 (R u7 Z1962 7) 37),(R u121 Z2945 121),Z4042⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1270 121),Z2267,Z3515⟩,⟨Z454,(R u96 Z1528 96),(R u57 Z2493 57),Z3877⟩,⟨(R Z646 u69 69),Z1765,(R u120 (R u118 Z2792 118) 120),(R Z3980 u22 22)⟩,⟨Z919,Z2064,(R u57 Z3015 57),Z4064⟩⟩,⟨⟨Z181,Z1328,Z2348,Z3591⟩,⟨Z482,Z1551,Z2616,Z3916⟩,⟨(R u7 Z720 7),Z1860,Z2850,(R Z4000 u22 22)⟩,⟨Z970,Z2152,(R u121 Z3142 121),Z4105⟩⟩,⟨⟨(R u7 Z316 7),Z1372,Z2375,Z3712⟩,⟨Z526,Z1598,(R u60 Z2655 60),Z3939⟩,⟨(R u65 Z845 65),(R u101 Z1892 101),(R (R u57 Z2929 57) u58 58),Z4022⟩,⟨Z1051,Z2206,(R Z3259 u128 128),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4160,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1175 71),(R u60 Z2240 60),Z3388⟩,⟨(R u65 Z418 65),Z1494,Z2434,Z3791⟩,⟨Z596,Z1728,(R u118 (R u101 Z2734 101) 118),Z3964⟩,⟨Z903,(R u101 (R u71 Z1988 71) 101),(R u121 Z2980 121),Z4048⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z1277 121),(R u37 Z2291 37),Z3564⟩,⟨Z459,Z1532,(R u121 Z2525 121),Z3883⟩,⟨Z685,Z1813,(R u118 Z2796 118),Z3986⟩,⟨Z944,(R u121 Z2096 121),(R u121 Z3039 121),Z4087⟩⟩,⟨⟨Z186,Z1337,Z2361,Z3644⟩,⟨Z486,Z1566,Z2637,Z3922⟩,⟨(R u71 Z746 71),Z1866,(R u120 (R u118 Z2897 118) 120),(R Z4006 u22 22)⟩,⟨(R Z992 u28 28),Z2164,(R u121 Z3150 121),Z4109⟩⟩,⟨⟨(R u71 Z321 71),Z1389,Z2379,Z3721⟩,⟨Z540,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R u60 Z2662 60),Z3943⟩,⟨(R u65 Z853 65),(R u101 Z1901 101),(R u121 Z2933 121),Z4026⟩,⟨Z1064,Z2220,(R u64 (R u60 Z3265 60) 64),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1239 57),Z2251,Z3433⟩,⟨(R u65 Z430 65),Z1498,Z2463,Z3835⟩,⟨Z602,Z1752,(R u101 Z2745 101),Z3970⟩,⟨Z907,Z2048,Z2999,Z4054⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1288,(R u101 Z2311 101),Z3570⟩,⟨Z472,(R u96 Z1537 96),Z2545,(R Z3901 u22 22)⟩,⟨(R Z699 u80 80),Z1822,Z2806,Z3990⟩,⟨Z950,(R u121 Z2109 121),(R u64 (R u60 Z3057 60) 64),Z4091⟩⟩,⟨⟨Z190,Z1341,Z2367,Z3658⟩,⟨Z493,(R u96 Z1583 96),Z2643,Z3926⟩,⟨(R Z754 u80 80),Z1870,(R u57 Z2921 57),(R Z4010 u22 22)⟩,⟨Z1000,Z2168,(R u118 Z3204 118),Z4115⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1393,Z2406,Z3756⟩,⟨Z546,(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),Z2676,Z3949⟩,⟨Z873,(R u101 Z1933 101),(R u121 Z2937 121),Z4032⟩,⟨(R Z1075 u69 69),Z2225,Z3321,Z4140⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2297276 ok2297276)
