import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2459455 : Store4 := (node (node (node (node (node (lf 286725) (lf 3959873587) (lf 108203214782563847118798918) (lf 3277119)) (node (lf 14161207443) (lf 35738356244527) (lf 9298240007368015970476) (lf 12214255623)) (node (lf 53330676293649) (lf 876635) (lf 2056371) (lf 117660227125306)) (node (lf 1053944579064430763) (lf 794649) (lf 9445881521099197104318) (lf 1053944579064430763))) (node (node (lf 4630814725) (lf 1387137825643986964) (lf 13282160193960349040712) (lf 3391829)) (node (lf 30238247673875) (lf 140200686117039) (lf 140203773452463) (lf 12080021528)) (node (lf 1351717) (lf 1941709) (lf 17114783975) (lf 17047249022)) (node (lf 8707709976289488437388) (lf 15101173917) (lf 3162371) (lf 8707709976289488437388))) (node (node (lf 13490004101) (lf 11584834533905444192282) (lf 16040943843) (lf 3309935)) (node (lf 120409073885339) (lf 12953575613) (lf 132507192107241) (lf 17046683672)) (node (lf 12148056197) (lf 132506252353737) (lf 17114833147) (lf 16912449620)) (node (lf 16040452263) (lf 9371950412022486253726) (lf 3244303) (lf 16040452263))) (node (node (lf 3288473609) (lf 103916399665309) (lf 139104396091627) (lf 3375485)) (node (lf 6375858207) (lf 918844288368394372) (lf 1007699) (lf 12214362166)) (node (lf 11208532105) (lf 1108007568553951430) (lf 16980484285) (lf 11208532105)) (node (lf 16174686383) (lf 15772442787) (lf 3309867) (lf 16174686383)))) (node (node (node (lf 1335429) (lf 12148170915) (lf 9076870068535266394310) (lf 3440961)) (node (lf 46732801122323) (lf 35738356211743) (lf 62129856897071) (lf 1597575)) (node (lf 123705863938193) (lf 1794243) (lf 16980549861) (lf 12885590080)) (node (lf 59926672416811) (lf 6376087579) (lf 141304359002337) (lf 59926672416811))) (node (node (lf 10000375941) (lf 1499191) (lf 132506789404873) (lf 3277151)) (node (lf 118208171532435) (lf 140200551866551) (lf 1974385) (lf 548888)) (node (lf 29140078338053) (lf 778319) (lf 16577781943) (lf 688207)) (node (lf 7449485359) (lf 123159933714588) (lf 3293443) (lf 7449485359))) (node (node (lf 112711552868493) (lf 105015911211163) (lf 1941613) (lf 3482023)) (node (lf 1279038238836817932) (lf 680003) (lf 132507192074417) (lf 13087637548)) (node (lf 125906229502117) (lf 5839167571) (lf 17114816747) (lf 131955757547606)) (node (lf 35737416622125) (lf 141302345490641) (lf 3211543) (lf 35737416622125))) (node (node (lf 14026940557) (lf 139100906021021) (lf 139104127639725) (lf 3473789)) (node (lf 12819095707) (lf 7896134315035445444742) (lf 13651140118577370775602) (lf 12214501430)) (node (lf 1908901) (lf 1108007568553853078) (lf 14093884496544902529118) (lf 1908901)) (node (lf 16174686381) (lf 59930430971941) (lf 3391797) (lf 16174686381)))) (node (node (node (lf 1335443) (lf 12282388627) (lf 9076870067985174806694) (lf 3178821)) (node (lf 46732801155093) (lf 69823216705591) (lf 110621361574202983892762670) (lf 1106004)) (node (lf 2885984291) (lf 5436448837) (lf 1040503) (lf 138551351017536)) (node (lf 103915728511147) (lf 1794203) (lf 141304358772929) (lf 103915728511147))) (node (node (lf 7231862348606289805445) (lf 11437512780695877238806) (lf 16175145189) (lf 3514795)) (node (lf 18143619768341) (lf 140200551833759) (lf 62129856716849) (lf 1695768)) (node (lf 10773348923200854310916) (lf 1827023) (lf 2056315) (lf 16107823216)) (node (lf 7449468967) (lf 123710025195735) (lf 3416479) (lf 7449468967))) (node (node (lf 918828892453707908) (lf 9224227824150619963546) (lf 68727060930661) (lf 3375481)) (node (lf 6936696433977169445004) (lf 1728707) (lf 8892402629997261095088) (lf 105565196386356)) (node (lf 10846928735012479320070) (lf 14698569875) (lf 16846119099) (lf 138554572243056)) (node (lf 62126769446957) (lf 6913040483) (lf 3522845) (lf 62126769446957))) (node (node (lf 7674638256168252833928) (lf 139101174472877) (lf 139104396091597) (lf 3383707)) (node (lf 1318945) (lf 114912455614661) (lf 2007251) (lf 126456051843126)) (node (lf 102816082665643) (lf 5839167513) (lf 14093884494345342271550) (lf 102816082665643)) (node (lf 12953460881) (lf 13134568224772871192612) (lf 3522869) (lf 12953460881)))) (node (node (node (lf 2483134469) (lf 1482805) (lf 7047274569) (lf 3244363)) (node (lf 46732801122309) (lf 106115691405487) (lf 140203907735783) (lf 16107233392)) (node (lf 11476983971) (lf 15906513101) (lf 8523800679) (lf 14362894422)) (node (lf 8707709976289488486564) (lf 16980386011) (lf 1157564759124345024) (lf 8707709976289488486564))) (node (node (lf 1122439) (lf 1581239) (lf 7449960491) (lf 3359079)) (node (lf 10330320810210796666888) (lf 175926223028272) (lf 13577312605488510992432) (lf 15301640216)) (node (lf 125906229436579) (lf 62128917192777) (lf 8389615675) (lf 15033172052)) (node (lf 11745452199) (lf 140202833862815) (lf 3547567) (lf 11745452199))) (node (node (lf 927837191354318982) (lf 106115557187757) (lf 68726792429645) (lf 3473785)) (node (lf 4228128799) (lf 55530236715013) (lf 1007735) (lf 12080283700)) (node (lf 15503646887) (lf 1761367) (lf 25502392442) (lf 15503646887)) (node (lf 11879702701) (lf 15772459235) (lf 3227941) (lf 11879702701))) (node (node (lf 10403094675) (lf 139100905906333) (lf 139104127590573) (lf 196615)) (node (lf 35736342732817) (lf 8560226109437932765320) (lf 2023635) (lf 105565599039546)) (node (lf 129205167055019) (lf 794709) (lf 140203773386943) (lf 129205167055019)) (node (lf 3691421747) (lf 9003056068993060733092) (lf 3522871) (lf 3691421747))))) (node (node (node (node (lf 9518817198302440767492) (lf 3691405347) (lf 108203214782563847118798886) (lf 3350935)) (node (lf 14161240211) (lf 35738356244511) (lf 1957999) (lf 12214919222)) (node (lf 87046200935750735069642768) (lf 12175328519692063703106) (lf 1859795) (lf 13087801408)) (node (lf 1053944579064422562) (lf 598041) (lf 9445881518900173848766) (lf 1053944579064422562))) (node (node (lf 78582687194285503361908741) (lf 169328347742228) (lf 132506789404901) (lf 3424597)) (node (lf 47832447000599) (lf 140200686117023) (lf 8855513644349823500462) (lf 12214255640)) (node (lf 29140078338083) (lf 1679501) (lf 17114783959) (lf 13422461000)) (node (lf 3288719403) (lf 16980385949) (lf 3195139) (lf 3288719403))) (node (node (lf 13490069641) (lf 11585104751532957909034) (lf 16040943787) (lf 3342703)) (node (lf 981871590655615122) (lf 9445602264933595480224) (lf 141303419363565) (lf 100066027552796)) (node (lf 15369412773) (lf 123709085524113) (lf 16980599019) (lf 17046683732)) (node (lf 16040583343) (lf 1843297) (lf 3260687) (lf 16040583343))) (node (node (lf 3288604689) (lf 139100906021045) (lf 132507057873069) (lf 3391869)) (node (lf 10805829783) (lf 1026932878448541828) (lf 1007667) (lf 13087719478)) (node (lf 1450151) (lf 999917328870719638) (lf 9445872513900345131196) (lf 1450151)) (node (lf 132504104607919) (lf 8634112179769926238370) (lf 3522861) (lf 132504104607919)))) (node (node (node (lf 1597573) (lf 12148170899) (lf 9076870068535266394278) (lf 3473729)) (node (lf 29139004497941) (lf 69823350956087) (lf 69826572574767) (lf 13422878792)) (node (lf 123708011454621) (lf 1925315) (lf 16980549813) (lf 117660629778496)) (node (lf 11068532859376786292772) (lf 1827035) (lf 141304359002305) (lf 11068532859376786292772))) (node (node (lf 13221601413) (lf 11437260579116744491030) (lf 16175145191) (lf 3293535)) (node (lf 118209782145171) (lf 140200551866543) (lf 62129856946281) (lf 1597464)) (node (lf 55528894341157) (lf 909391) (lf 16577650871) (lf 1695828)) (node (lf 4228243499) (lf 138553096503452) (lf 3318163) (lf 4228243499))) (node (node (lf 95118293049477) (lf 7010609527555859234970) (lf 68727060930667) (lf 3359091)) (node (lf 10537361557) (lf 811075) (lf 141303419347177) (lf 11543412780)) (node (lf 125906229436549) (lf 102157552558725185994768402) (lf 17114816731) (lf 126458870415456)) (node (lf 62125695688749) (lf 123710025113761) (lf 3293463) (lf 62125695688749))) (node (node (lf 11879456905) (lf 106115557138605) (lf 139104396091621) (lf 3506557)) (node (lf 14966579355) (lf 8486430125394151096454) (lf 2023669) (lf 117659958689846)) (node (lf 1908873) (lf 9076798001593970114710) (lf 14093884496544902529086) (lf 1908873)) (node (lf 106114751766673) (lf 57731139018789) (lf 3424565) (lf 106114751766673)))) (node (node (node (lf 1597587) (lf 12550824099) (lf 1908841) (lf 3227973)) (node (lf 29139004465157) (lf 69823216705583) (lf 132507192090855) (lf 14362402902)) (node (lf 6644080675) (lf 5167947789) (lf 974951) (lf 13423370312)) (node (lf 130304007577771) (lf 14967070875) (lf 141304224686305) (lf 130304007577771))) (node (node (lf 188423) (lf 11437512784544503480342) (lf 15638241481) (lf 3391845)) (node (lf 1677910037) (lf 7084410014100092207262) (lf 62129722695729) (lf 688152)) (node (lf 11611185315) (lf 1958095) (lf 8523849851) (lf 16913129596)) (node (lf 7449600047) (lf 140202833862875) (lf 3449251) (lf 7449600047))) (node (node (lf 385041) (lf 9224218816401005428890) (lf 62129722662957) (lf 3408249)) (node (lf 1302559) (lf 1859779) (lf 9445818464107209818288) (lf 13087703092)) (node (lf 10847144907794593103878) (lf 981902380672499858) (lf 2072701) (lf 10847144907794593103878)) (node (lf 62126769446929) (lf 6778806307) (lf 3178785) (lf 62126769446929))) (node (node (lf 1543675923) (lf 103915996946589) (lf 139104396091565) (lf 3408255)) (node (lf 35736342749213) (lf 110514274869385) (lf 2007219) (lf 131953610063926)) (node (lf 129204361732267) (lf 794711) (lf 141304358985967) (lf 129204361732267)) (node (lf 16174817457) (lf 9003074085041039229124) (lf 3359031) (lf 16174817457)))) (node (node (node (lf 4630618117) (lf 29140480991253) (lf 7584161893) (lf 3244369)) (node (lf 99516339626131) (lf 106115691405471) (lf 140203907735727) (lf 16912539772)) (node (lf 12013887651) (lf 1679557) (lf 8523800631) (lf 15302418532)) (node (lf 8707655931444491223180) (lf 15101288605) (lf 1157564759124213952) (lf 8707655931444491223180))) (node (node (lf 1237127) (lf 1581237) (lf 16040960235) (lf 3228009)) (node (lf 10404369013426501148690) (lf 175926223028256) (lf 13577312605488510795824) (lf 15435874328)) (node (lf 12148121765) (lf 101553310987325458780586000) (lf 8523833451) (lf 15301640276)) (node (lf 12819226795) (lf 140202699612375) (lf 3244301) (lf 12819226795))) (node (node (lf 1187857) (lf 106115557187741) (lf 68726792429613) (lf 3539321)) (node (lf 6375612447) (lf 97926090784102505085681668) (lf 974947) (lf 117659824472116)) (node (lf 127005875298467) (lf 6376054807) (lf 25502392428) (lf 127005875298467)) (node (lf 106114751783085) (lf 15369789603) (lf 3227943) (lf 106114751783085))) (node (node (lf 14161191059) (lf 7084401006900703232156) (lf 130307497500845) (lf 1105944)) (node (lf 53330676293661) (lf 1044949476249747592) (lf 2023603) (lf 13087752250)) (node (lf 129205167022243) (lf 696393) (lf 9445881521099734106334) (lf 129205167022243)) (node (lf 3959857203) (lf 9003074083391570215076) (lf 3359035) (lf 3959857203))))) (node (node (node (node (lf 1106053) (lf 3691405331) (lf 108203214755541699262988326) (lf 3375425)) (node (lf 29138736029715) (lf 69823350956091) (lf 69826572574827) (lf 12483354682)) (node (lf 123705863954589) (lf 1794253) (lf 1859763) (lf 109964048269376)) (node (lf 1417261) (lf 1794139) (lf 9408965512754617893054) (lf 1417261))) (node (node (lf 11074084997) (lf 12685058213) (lf 128108608659657) (lf 3490133)) (node (lf 84023517438318590189256710) (lf 105015911309487) (lf 9372026984762365821102) (lf 12482723864)) (node (lf 55528357404707) (lf 663631) (lf 17114783927) (lf 125357748158536)) (node (lf 3288719399) (lf 16980222109) (lf 3227907) (lf 3288719399))) (node (node (lf 9887797112474236461060) (lf 11585104751532957909018) (lf 15772442795) (lf 3408241)) (node (lf 1286173) (lf 565315) (lf 132507192107217) (lf 10469670940)) (node (lf 15369281669) (lf 132505178546321) (lf 16980599003) (lf 123159664394326)) (node (lf 8781505959783715651750) (lf 15101321425) (lf 3293455) (lf 8781505959783715651750))) (node (node (lf 5436088337) (lf 103916399599773) (lf 139104127639781) (lf 3416479)) (node (lf 12819112095) (lf 98530627489893313900199942) (lf 811059) (lf 109963377180726)) (node (lf 1908903) (lf 1108007568553951382) (lf 2089087) (lf 1908903)) (node (lf 12953460909) (lf 1876069) (lf 3178801) (lf 12953460909)))) (node (node (node (lf 1204359) (lf 12550856883) (lf 9076843046387410583718) (lf 3522881)) (node (lf 46731190542357) (lf 69823350956079) (lf 69826438291503) (lf 1695879)) (node (lf 123708011454609) (lf 1925339) (lf 16443547829) (lf 125357211287616)) (node (lf 11068532859376786292748) (lf 1794259) (lf 141304358904033) (lf 11068532859376786292748))) (node (node (lf 13221666949) (lf 11437512784544503578662) (lf 15638257865) (lf 3318163)) (node (lf 118209782210711) (lf 140200551866527) (lf 62129856946225) (lf 13422362648)) (node (lf 55528357404677) (lf 1712335) (lf 1144050110474928310) (lf 15033172047)) (node (lf 7449468971) (lf 1826911) (lf 3326211) (lf 7449468971))) (node (node (lf 112711552966797) (lf 9224227824150620029098) (lf 68726792478821) (lf 3424627)) (node (lf 10537361549) (lf 1614019) (lf 9445818464107210014928) (lf 100067638165556)) (node (lf 1368103) (lf 14698602707) (lf 17114816699) (lf 139653010145376)) (node (lf 62126769446959) (lf 17248821457) (lf 3522841) (lf 62126769446959))) (node (node (lf 11879587985) (lf 139101174472885) (lf 132507057823949) (lf 3539325)) (node (lf 12819095703) (lf 1646665) (lf 2056437) (lf 123157516910646)) (node (lf 1044931881714614408) (lf 5839167561) (lf 14093884496544902398014) (lf 1044931881714614408)) (node (lf 132504104607917) (lf 13134568226422340206660) (lf 3473717) (lf 132504104607917)))) (node (node (node (lf 1597603) (lf 12550824083) (lf 7047274597) (lf 3227975)) (node (lf 46731190509573) (lf 69823216705567) (lf 140203907735787) (lf 15033171975)) (node (lf 2886000675) (lf 14027432133) (lf 974935) (lf 688195)) (node (lf 130303739076749) (lf 14698569883) (lf 141304224555201) (lf 130303739076749))) (node (node (lf 319495) (lf 9076653868811560468630) (lf 16175145161) (lf 3424613)) (node (lf 2214797335) (lf 9371810785588483047582) (lf 62129722499121) (lf 14362001432)) (node (lf 12148056227) (lf 1712209) (lf 8389615723) (lf 17047347326)) (node (lf 12819243183) (lf 140202833862871) (lf 3490053) (lf 12819243183))) (node (node (lf 9961593105864873607174) (lf 9224227823600260169882) (lf 68727060930637) (lf 3424633)) (node (lf 2214846491) (lf 1613893) (lf 9445818464106941382832) (lf 109963242962996)) (node (lf 15503515811) (lf 5704818709) (lf 208915598884972) (lf 15503515811)) (node (lf 11215908654132681342992) (lf 6913024035) (lf 3244321) (lf 11215908654132681342992))) (node (node (lf 1812111379) (lf 139100905971885) (lf 132507057627309) (lf 3441023)) (node (lf 35736342749209) (lf 1044949476249747652) (lf 2056439) (lf 138550679928886)) (node (lf 102815948431523) (lf 712777) (lf 141304358887647) (lf 102815948431523)) (node (lf 16174686353) (lf 9003074085041039229092) (lf 3408183) (lf 16174686353)))) (node (node (node (lf 2483200005) (lf 169328347856932) (lf 7047258185) (lf 3342673)) (node (lf 99516339626117) (lf 140200686117051) (lf 140203773485287) (lf 10469212184)) (node (lf 15235113123) (lf 15906480325) (lf 7986798647) (lf 16107724912)) (node (lf 8707709976289488486540) (lf 16980336797) (lf 1157564758318907584) (lf 8707709976289488486540))) (node (node (lf 1368199) (lf 12886393012) (lf 15906726115) (lf 3244399)) (node (lf 102815008792731) (lf 1441187619047604256) (lf 13577312605488242360368) (lf 16107044888)) (node (lf 11611185285) (lf 132506252353741) (lf 8523833435) (lf 15435874388)) (node (lf 16040452267) (lf 8265145767599913156766) (lf 3162383) (lf 16040452267))) (node (node (lf 2214731789) (lf 139101174472891) (lf 68726792233005) (lf 3187075)) (node (lf 6375596059) (lf 125907840344261) (lf 974899) (lf 125356405981236)) (node (lf 8486322024707295297670) (lf 122609976631495) (lf 16980599021) (lf 8486322024707295297670)) (node (lf 132503030849709) (lf 15772475619) (lf 3309863) (lf 132503030849709))) (node (node (lf 10403111059) (lf 1564735) (lf 139104127393965) (lf 11543830572)) (node (lf 35736342700049) (lf 745549) (lf 2056419) (lf 13893058618)) (node (lf 837765199746654370) (lf 696345) (lf 9445881521099734106302) (lf 837765199746654370)) (node (lf 3557187619) (lf 9003074085041038983332) (lf 3391803) (lf 3557187619))))) (node (node (node (node (lf 1204357) (lf 12550840499) (lf 131407143297191) (lf 3408193)) (node (lf 29139004465171) (lf 35738356211759) (lf 69826572574823) (lf 12886007872)) (node (lf 123708011454623) (lf 1925325) (lf 9224480056518695862450) (lf 13893107776)) (node (lf 26941055131685) (lf 6376087635) (lf 141304359002353) (lf 26941055131685))) (node (node (lf 13221568645) (lf 9002857884217955877012) (lf 15638257893) (lf 3244383)) (node (lf 84023517546408279781031942) (lf 105015911309471) (lf 9372022478413690945710) (lf 12885426200)) (node (lf 55528894275619) (lf 647239) (lf 16577781975) (lf 138551887888456)) (node (lf 4228259887) (lf 138553499271372) (lf 3252619) (lf 4228259887))) (node (node (lf 95118293082253) (lf 105016045559979) (lf 9224444023324234498218) (lf 3457393)) (node (lf 18143888236565) (lf 581699) (lf 132507192107185) (lf 100067101294636)) (node (lf 99517413499013) (lf 132506252353681) (lf 16980598971) (lf 126458199326806)) (node (lf 1450033) (lf 15101321377) (lf 3326223) (lf 1450033))) (node (node (lf 5436219409) (lf 139100906021037) (lf 130307900350637) (lf 3441021)) (node (lf 10671579287) (lf 127008023060679) (lf 679987) (lf 13893025846)) (node (lf 1450149) (lf 1108003719927611542) (lf 69827243663455) (lf 1450149)) (node (lf 11879686289) (lf 57731139264549) (lf 3375413) (lf 11879686289)))) (node (node (node (lf 1335431) (lf 12282388643) (lf 9076870068535266164902) (lf 3547567)) (node (lf 29138736029701) (lf 69823350956063) (lf 110620845065368920025317422) (lf 688135)) (node (lf 2617548835) (lf 1053962173398220994) (lf 2023543) (lf 131954281152576)) (node (lf 11068532859376786243596) (lf 2056411) (lf 141304358904001) (lf 11068532859376786243596))) (node (node (lf 13221798021) (lf 11437512784544503578646) (lf 132506789388489) (lf 3342687)) (node (lf 819742003734659206) (lf 140200551833775) (lf 62129856913457) (lf 647192)) (node (lf 55528894275589) (lf 1695943) (lf 25233899624) (lf 15302516836)) (node (lf 4228243495) (lf 105784551419033653416149022) (lf 3350935) (lf 4228243495))) (node (node (lf 918820095555379332) (lf 9224227824150620029082) (lf 68726792478765) (lf 3252619)) (node (lf 12684861595) (lf 1630403) (lf 9445818464107210014896) (lf 102266661453876)) (node (lf 56628540203047) (lf 14430134419) (lf 16846250171) (lf 131956697071716)) (node (lf 35737416605713) (lf 1153045214564843680) (lf 3277083) (lf 35737416605713))) (node (node (lf 14027202705) (lf 106115557073053) (lf 132507057823917) (lf 3359103)) (node (lf 14966841503) (lf 57729796874309) (lf 2007267) (lf 125356540198966)) (node (lf 10994736874783114616866) (lf 712789) (lf 14093884496544365527102) (lf 10994736874783114616866)) (node (lf 132503030833297) (lf 13134568226422340206628) (lf 3506485) (lf 132503030833297)))) (node (node (node (lf 873787397950718084) (lf 6863008549520194945170) (lf 7584161895) (lf 3195211)) (node (lf 46732801187861) (lf 96114251522628260181950494) (lf 132507192090799) (lf 15301927012)) (node (lf 11476967587) (lf 1712333) (lf 974903) (lf 1597524)) (node (lf 6936768500368374268044) (lf 16846119067) (lf 141303419248833) (lf 6936768500368374268044))) (node (node (lf 581639) (lf 1499317) (lf 7449960547) (lf 3457381)) (node (lf 2214797333) (lf 1581121) (lf 13577312605488510992464) (lf 15033171992)) (node (lf 15369281699) (lf 62128917192781) (lf 8389615707) (lf 14362001492)) (node (lf 16040468655) (lf 123710025162911) (lf 3514795) (lf 16040468655))) (node (node (lf 1433745) (lf 106115557187765) (lf 68727060930605) (lf 3449251)) (node (lf 2214846487) (lf 55530505183301) (lf 9445818463007429755056) (lf 13893009460)) (node (lf 15503581351) (lf 1531270608053633044) (lf 208915598884972) (lf 15503581351)) (node (lf 11216124826914795126800) (lf 15504023779) (lf 3178789) (lf 11216124826914795126800))) (node (node (lf 1812127763) (lf 139100905971869) (lf 139104127590605) (lf 3539327)) (node (lf 35736342732825) (lf 936859236700815496) (lf 2023651) (lf 139650191573046)) (node (lf 129205167038635) (lf 712729) (lf 140204310257855) (lf 129205167038635)) (node (lf 132504104607889) (lf 8707908163813707907236) (lf 3424567) (lf 132504104607889)))) (node (node (node (lf 4630683653) (lf 169328347856916) (lf 7584161865) (lf 3342675)) (node (lf 1237015) (lf 140200686117047) (lf 140203773485231) (lf 11543085080)) (node (lf 8338730055520019054755) (lf 13758931085) (lf 7986667575) (lf 16913031292)) (node (lf 8707709974640019669132) (lf 16980385997) (lf 1157563658807279808) (lf 8707709974640019669132))) (node (node (lf 1630343) (lf 1531963) (lf 15906726059) (lf 3285391)) (node (lf 102814874558611) (lf 175926222913568) (lf 13577312604388730732592) (lf 16912449560)) (node (lf 15369347237) (lf 132505178579089) (lf 8523833403) (lf 16107044948)) (node (lf 12819226791) (lf 9371954918371161129118) (lf 3211535) (lf 12819226791))) (node (node (lf 3288473613) (lf 103916399665325) (lf 132507057873125) (lf 3219847)) (node (lf 6375596055) (lf 125907571875973) (lf 1007715) (lf 105565330604086)) (node (lf 11879637157) (lf 118211661586583) (lf 17249050861) (lf 11879637157)) (node (lf 12953460911) (lf 15504007331) (lf 3326247) (lf 12953460911))) (node (node (lf 12013723795) (lf 35738356244535) (lf 9298240007368016167116) (lf 12080701492)) (node (lf 53330676293657) (lf 876621) (lf 2056403) (lf 12482936890)) (node (lf 1053937981860438178) (lf 794697) (lf 9445881521099733975230) (lf 1053937981860438178)) (node (lf 3557187603) (lf 1892455) (lf 3522875) (lf 3557187603))))))
set_option maxRecDepth 524288 in
private def p2459455 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x135c190843b061d072e1be86bd06fa072c4314317890615aa0e5c36f02ca160c2a981cb06f21d14216852705ce0c5c1d385c7871a0e2c1b042ed82b220ac35c41cb85da115c2ad86630cca191433086710cde0dbc1bc84570d2a1cb43a6874b0a66072a2c1c16506fa0f0c17684570ab6198c33286450cc219c433785f30d561b0433c86af0d6214cc288836f0d6a072c35d8527085a0b9c2f78317013e160c2f241cb8a22121c20b85690ad612dc25c80e100ce072c02a85c70c0618bc30e83af05fa0cea2f7c6b10d56149c21682e7103e0c5c2f2830f088210340a6815904621a8a18bc31b062e0bd22c1c3690b03120c3d841c58b22148c1da83cf062e0d0c3ad81c483e30b3416782f482cb0df40b282390d4d077e0f881de887f0abc1588058865b0d0c1e741658d6e0df40b285910d4d05960b283170d6e0f141be837b06de0cb435586a70cf61ab435a875b0686148c0e2c7f10afd05960b286b706fa1a9c35e86a308ae07e42ad866d06de183c35a85f1076a087c1e78097021620520b2c6b706fa2184432858d0cf61ac40e2816505421e720b2c6b10cf61aac2c6877502c907161da87d882cb07cc2c6858107160ee402c849b0bde134c0b2843f038916062c6886709eb160c27a858090cf126c2c6879d8f3a0f3a432c34110c70dec356486186fa1a9a42fc37b0e092176275857a8d6f0de435b485b86660cb426a43fd87fa13bc1fb485982ae128420546b786fa1ada42bc42f07e52156429821e90870f5c42148538bd621463ed8558909f110c0bf484d8a1205141fa484b826605d40cb484982ea047a423c5330ad9211632e85a10005184e32786129087148424c8408908314841ef8506907f081c12f8226846307e4118483d84fe07aa334c08b043d18de31b83ee8bcb0b9c40f840907ba0c3a28fc1f9043907ae051851f045d076e0f581db00b107560ea85e500a918de33486368b9b09fc41b45b98b7217322dfc5bf00a91c862a087210e8520ee28b852e9073052411346f788460fd230cc5170ded0c0e30c8302906f03dc15d483589fa13b43bcc43307e91cd621383f48e43150439087350a860de43bc874c906701340d0483187b21de2417c2df07f120b61338177033d206e1eb8427103520ae1eb852705ce1094206482983a2115c29c827f0aae1e3c15c4827806600d411847478a5214ac39e836f0e8d20961f784df0aad1fce2b1831b0fe51d863b0821c887f0c8421f830e8c0301e41c880c2852f015414b85c30c7e1802411c49510431184266481f87620d341b0481d85160ae240dc13707e907860f08058903312640ac840a8bd315042f441f7886a135a0f1c1f703c6016240bc34500b1205634e837d0d89204e288852e902307ec10e480f87a20fba406c65f0b45202e299855690131e542ab47db8cae199a2b8c43b094a070c0de824c8adf15c426c856e8f0314fc12146258f020872311c73f0b261ce22f7c49b03c213522dbc6570c4516ce2f585ef0b6616dc33386250fb5201e28d8291045d172e2c985ca8fff1ffc02c82a7817a0a9c12747ff82e21ffa1b5c2e706d520161bc86b690070f6c1fa46178c2e0c0a400c20104fe09123ffc2a504991ff615582ad00b11fee1da85230afd1fe627f83648fef05d4129429b85320a6a3fac1d900b11fce2a18545061d1fc615082a300b11fbe10a8213002d1fb61eb83f28fd711e41fa47e9889213423f3c46b07e91f960f4847309ad17a624c857c8b63088c2d885e88fc7153412a47b985ce149c1b345b18b621ee23f0c53308b6155a3efc60d057d1f7629c85588fb70d5c27085588fb30dbc35a46698c9219a23ebc36f0e151f5628987c885370a6c02c40e5836a039402c47d389ce0d5a2e8c5b90ba1077e0ef80588c67199431945cb88e6158a2d5c5ab0b951f461a084d68f37106c15e860d8c1a1e6c29747cf883614ba3d0c7a10c651f3628484790ac51f2e3af86068e2f1c5c00b47c9882e14ba37dc6910e56016231ac6570c691a1637d8685002d1f1e28587408f8b07cc26a47c381d6030a3e0c2910ad91efe02a83030b7e197c30b47bd8a82158a3ddc78f057d1ee630382be8f5f1ebc33745f98b7217e23dbc6710cdd1ed632b86548f670f5c213840a80fb039c03e80ae8f630eb42b445f78cea195c2fb47af8ce21812034c46f03de068403484d68f5b0e841cd830e8f5716e42f8464b89d2156432586710cc11ea632584e88f4f138c2ac47a5808e06822d7c0550b5e171a3d1c5e90f4316c4329852e8f3f04ac10e479d820e043402c479b8b72196a3ccc2430aae062415c479788de05241fa47958ee6199a3c9c1fb043d1e4615d878f8c0e1e3633286628f1714bc32987898b62198c2ac46398ce218e23c3c6050f0b19c42f947838caa195c30445a7800601542d1865f0b7d169600185a70b491e062f6877f8c9218da3bec1f9043d1dee2dc860c8c431994310477987320e7c187477780060c0c2d2864f0c311dd608683ce8ee716cc2f547718892156a3b7c4150edb14bc3b5c6530ed316c4331855a8b5b000c2d785ac8ecf14e42ab47658aae14bc3b1c6630cca194a3b0c6530ebf19942f4475d83d2133a0ebc05503ae17962de865d0bc90676132824903391d6e2a4854b061d1d66137810b05850c2e18580168eaf053c24484028eab09fc3a9c1d10571) (ReplayFast.packedGroup 6 0x26c30f40d581aa0912413c4950a9215ea411c2910ad5203e1c18722890b12142b54783904e1a02399c3d7084a0fd2398c78305711cbe1a6850686d7149c1b546d381fa16a2323c733002a002c00986468c9f1cac32746b18a8a150c358800b0da5180e301801788d611dc39880150016004c00b46038e9e1cbc23880150016180a406c5170d991b4e35885430a8a1b4a403c0fb05751ebe16882d30a0d172607a82830575029e2e480a681bf14fc06f87ae8fff036406d856c8fe714fc149848b0ad51f8e241840a8fb70a142b64719850a1c623d7c2950ad91e9616e88568e3f0b7421283f28e3b1f2c10e464f8016193a383c285106d18b6383862c8e371e4c14287cb05751b9e146828f0b511b5e23b84650c571b5c31546318dce005400580130c611c6629f86ec8e2f102420681c109491c4e24184b88e0714fc14282b90f5e1bb628c84870ad51a1600586848c07004c301462b802a004c005862a8c5b0054009800b0c5917de2fb856a8bc30d8c1b2803f069a0d3c00a82d082df10e4001c0030bc205ba372c2e708121b8e28183608da70054009863a8d0b005400986848c9f005432746c98a3608b2355c521093a102234dc265008e065a34cc1cd08961efa34bc2650f491a4e2d7862e8d2312741ee84468d1b05d43ed80148d171bb41c086a28d1307e4332821f0ebe17d2343c6e507061a8a341c20d05521f8a184c21504260c2233fc1fd03fe169233ec21304a519960fc822e8cbf07e411646578e5605d40bb800b0c9f004c30f464d8056013a2ebc8450b4a175c18184590261192613287f2802f1a6400b46478d36192231dc67b0c8d18c6341863a8c5b1a1c318462b8cfe18b230fc6910e2d185e349862a8c071a5c30f432f8cfa185a193c68b0c050c3e346830e859f00fc16742e9865e0ba2175c32f05d500de19382c7006d0c3e344830e802b0054187400b80160c3a009c013061d005e38e80168c931c7c00b46478d56005a31dc6e3002d18c638180168c5b1b4c00b462b8e32005a30fc71b002d185e36480168c071c4c00b43098612005a167c2cf002d0b461688016859b0b3400b42d385a6005a2efc6030bbd01563168054800718b400146158c5a18aa307c64f0c75176e32785da8bb3193c2ec45fd8c9e18522f1c65f0c2d168e32f85a28b8b183c2f144e98cae13a22e0c6650bf9008e31880228b6b192432344e98c9a13a2164c61f059101562e280548b53170402a40238b6a008a001c5a900050e9e42d83a68fe708343ff4571859a1fca199c3330ae11d5e16988308a3b14743ab47978a4221620e5c427039519c6234882c8923161c411448f882a203a1a5c201100d054601a815082a700d40a942c985920d2a1d7c32b091d0cee195849085cb0ca41d742db858a0b6a01bc03705c90c96192833a814f00cc05340a580660292251c50d0f2d0b8616682e0815f00ec05743bf8666128a0aec03d02b90cc619883be86a70b441a944a5866612921f1c2d307c50f0619883c0877b0cc41de42e9859e0ba2253c333094d0bae16782ea8c0306f442740cb8196180203ec03b00f917fe29382e70811094612880548b93000c40685c88b47168c00145fb8c1e17fa072c6710bf501b603680e48feb079c3fa485587b6047a32ec4e507dd168600181310b4219742eb485187de139411047a98ce21ea2402c1ef03ba01623f7c17504991f6e2a7824c8f5b1edc32846558caa14cc4284091812208e4430479d86de0df435a4759871e0e2c2bf472d86fa1a921e6c4cf079a1342337c20d0cc709942a78177049917ae3ed85ea8ba712542be406b8a66204c3b18554806301ac01845bd88de0ff2048c09106d30dec1be86ac838b0dec372416b80aa16f432e85d282cb11bc09f83fc8123059443080910d6e07140b5875a838b137426c8517038a179408586c282d705ac1b4837d0d4607e4352836f06fa1ad434e80970bca1e742988591053a1fea0b5c16b0c7f0df4351416b83ca05ac2e1c37d0cf505ae085839b0742154c31f81f102d6198c3ac859106de0df435e86c10d561ad435285330fba0a442e1466384fa1fc41b7837d0d7a1b0435586b50d4a14cc3ee85c38cc2198c33886650cde194c2b5852f0906121c20985c30d7507c61be86b082d70e6c085863f04de0a6c3ac83cd0e5a0b3416781f102d60bda396c7ad02ee153c125824d019a1fbc09e81968c7f0d0c021872c8be312742be41c58a2e1ec430c86e30d061b9c0e245e5812e21521b4c7dd0cda183c2f88815012e1e4a1b1c36309f20da22e1c5270bc9140629382e706d1094631f85c28123024435b424b84a2140412546198a2218623edc7db0fb91ec628a85170dd5034602380d0812302443ad479d86fa1b04351853303f221523bac47509a50e9e0f883a68e5b01c41918047075502462cb872d03da0d0421a84d708c61dd404b80910d561eb434e47758682165c26b84490ab60df433685ef8bde1a8a171c2cd05c51d6e1be869e8e9b096414e82c28e9710a424c84d48e8b03141d5472d83da10d442d4695892a118c269461d8a6615622f9c5170a5e196c2f7c60f0be21df21fbc27d0499072e09f83d707ed05961be816503961a9c43186c1100a0d042cb85330ab219b430785f10d621aac21a81f3074e0e6c34e80970472087c0fc86a28b0714cc42943a789aa)) (q (ReplayFast.packedGroup 6 0x23c628a823d0d690dfe1bf872291df08f4476c6b70d6523ae13887cc91c7002c00a88e2855f1284157858491d3144411e86c08c33152c30c45f18a9217c231bc6370aad1dd62a687748ebb10ac3ae48e78a960eec2bd48e584fa0aea3f5c509027e1faa471c0130c75238614381cd0571235e13385629123002c448406f899a01bc267415b82b610321e4c4cf0792134246ac1c709a11a1e3c6861c8c330eec2bf423d847a144c28b861904721bc230cc517047a186446a859111ae08e401e868691af08e43d84619847a08e430c423d847a144c46b423d91c2086411e48e191c6056446a850f11c1238e28888da91c323841da86e3101f0df440746e3885a0b9c371840c91c3145446fc37d0e6d237624e83dd0821236e1be874291b30aa43fd48d786fa1cf246ac38106fa1ce217cc46507f5083e154820d046902be108820e807b0b9c0574025905600f4173842507ae0d341a782d10c9e0b7c38f831907f2009417c48d387b6141a3b0c76104390d9e2a6836691a300541934367841a141a01fc03b007e0d9a467c73907461b12466c499081509e63a086cb0d8a150413c87cc83e309f43fd404d83e201320efc1f103bd22460f88890842f07c410b481783e2205a2b8c1f10ae107860f881e0801707c4005401383e2004a0edc1f103b517860f885e0802b07c400a406d83e201b221fc1f1087d1ff60f887fc8fe307c43f8480583e220120f1c1f103c51d5e0f887568c9307c4324429b83e20a6a02cc1f100b1175e09385d68b07160c10e489f87ba153c44f48bf88520d0417a484b850a0aea424c27f0571060e0048182820304040e982be86730ce425e44b389660ae241cc83b104b194c3fbc78d0fb91fd620d883a8f17144c20b878a8f97195420b88128b4f043c2d347a18a1a20e23bfc4570aad1cc63fb82228e571cc429746c9827620fa33ec50d029220fa312c2e50ad117b610086c8815f148c0574551917e17b226ec62507dd123e20a87a1091d07c60f8872a837f144c3b2413384fa0ae2026c1bf04ca05d402681330642067a119c7cb0ef906fe132800f001215440ba804d002a06fc33e422b8466137411547618bda1dcc3bf866710491a360488708832b139426d822c809b003c004855104ca01340ca868c87c3055442442b5907607e43b041bf817a003c3fa884a832b05d400780090aa20994109804d008e005414d87fd07c219f42a780e90c920ad40df81c3032a111a2d8c08b01ee16c238ec1f90e3a2072465c3210ac51b2614886c891931d7c3c687a7043d1fde049867e8aa30994060855106121fda463c50309e20fec1fa88c588660b82461c4d50632133a45fc77f091d1bd60f982c28d9b163c24a84f48d171a2c11d86cc8d171a2c15b88be8ba715242e9468b8dea0e8c345467d8a9e19f2460c45f07e922fe04886e8917b1544060824e917711642ad464788da117c323416b82d6040a424c21307be04cc42448b98936133a3f1c14d0fc5227e0bb84630926111a427c503109d1a660e986988a33149c28c42d7858a0b5a308c2c50c211a36109868c910f109c44f488388ea220a334c1fb0cd1220629188808def0f5c37b44e98a1213a238fc3d70e3d1e9623687a48dfb10a4443401788ca005a348c5490d211aae1ee86aa8d0b1bf4342464d863e1932175c03f05d522de0b8824c916b05dc12948b388d2158a032c06500c612ea458c4f709d60fd2457c1590a5221a2055c0ab069e0d92456c43307e521a6213886885d300fc17442d987be055420542d785ae0b643bb48ab8a9a0aa42be458188ae202a28cc2e70bfe16041b0448d8a320a34246856a8fcf050c3f348a98e12074436548a78f1a1552452c43b094d228e01382e2841f083c16748a1812e022c359489f87ae051409b82cf0819103e293842d05ce103a0dfc1bb037e047a397c54b0a461cba448c30f0026005416882cf1122185a10bc0150026002c18782170f5d227629a844d0aad225e2908896913721f418148998f4e0872422c12b08b6087427185568c23211430882da8ec71d8c405489789420a842be472d8e5a1bfa44ac3770e01224e2ed85a891230ed429183608bd306a40d284028b0f161c29085e88fcb164c3f2488f824e04bc33f85a3010e087a446c1270b49222e1eb88898a120fca443c49307ba17fa442c49307ba102a441c1e9106505860b082f88ae314242b848178e9621fc40b48438846210a440c3b50b1a15ea43fc4990a4215ec077857c889f10d426a43638a6a113c2ab40af876a0d841b184ff069e02bc076857e8bef146c2068409029a120c2fb865e90fb14dc2ac445588aa156a43dc223043a023c33f48798cba087243bc1210445112e22588768d33073434c87bf10ef14d42ab487590160a2c3c848738dda137c200487190e20fca0dbc4d7099a06dc2534871805e0b82437c453097121b609582228ae311ac2b1857109fa0fca435c31b07f921a61eb840c89d310c43f341b989d2199a0bfc1b902fd088609782208fdf084c3f74775842a02fc127417f823205fa0f0c1f503c10cfe3d1821e8407080c10285a283df07bc19f87748f771eec2ad449f893e15f2433c5330516146c2b648658aae1e5410e485b87b6128a42cc0ab069e1ee242bc3510416141a427c4f107e50bc617884cc906309f427a40d58506035415d482d813a) (ReplayFast.packedGroup 6 0xb321aac6b30a22013c1aa828511da1ae435286bd11ee1a841d1869d11420dec35683eb0cb614bc20a879d0d7612ce37e80ac87d7013c35e837b0d5a0d043d58223025610d43f2869e86ab23b4145828504fa1acc35c86a50d461afc25986a106aa0fac34f869d01770e8405d43eb8a6614442ac80970bca19b433384e70f5616dc3da822306ae0fac297435588b61f84095866d0cce1eac31a879f044613941aa83f089670a2c11b86a286eb0dd439b4445890e21ba21bc46d07f90f8e07b808b0e350f4e3fb86068693146c3f14333809a20b433e4329839a1b4a128c82d107d08d6026882c84570f644604205805e0b32092c3e91015032613386a481770834132866f117a238a04ac419082a1c9202ac2010f0a03943db85ed0f0215ac0d8843905da0ebc2ef8642803714cc35b83c3009e241c2ac80f301f2198433686670f6e1dec2e885b70ad615b440e81a904a201542df86290b9e19041d78301086e0b941a4864b040a080c05d809506ae006c064411d824a0f4c1f740df8a52056411a404f86fa013a06dc445023a0f8a016c2f9005a089a041c0831205029600580150f5d013e28886b70952243c49784a90966013c06d83330c0a1e1407287b704560ca41b7837b10e61a94100853f06961fcc17680df0bba16ac122807701490cce06d804f095212cc15c82bb11c21a9407980db095212cc100853f066619441b7852f082e12bc2b586770bf217ec1a5824505da01dc2ee85ab01490cce3c280e50f6e08ac19488ef0bb61c64176c2010a7e24ac2f6404f8952243c2b2804f0c0e18243af87b50a5e036c17689090d410bb620d841708260dec2a384a9040e142c131879d0d5a1aec35c814307ae1ccc19985fe81b70bb4351404f85da12a425987eb012e1d4c15c82bb01e6013c2f78676809f07340e9809705da1adc1e184a909660ca402784af0ade15ac271853d043e179c1b7878505ca1e0c349404f812e0bb425484b3121e036c409865b0f561df436386e10d021bc448884d90ddd00a63388029009d1fae25484b30572071c0e884a9121e1adc350869f0276245405644d9884e1faa06dc4a9096614bc32887b7065218e424386ed01b615bc01a84d885db12a448786b705da24ba47bc50b11ed172e28585ca804b13c401248f78b2624c2153c52b054d013e183804e8d13099447b4567847a1a2226cc4d90acd1b8e29386e2891f144c24748c7860a231a48ac267123524061eb89008657142419548f18a1223c2157c525055d0d9e29283668ccb08f4332465f847a197a23cc50908f102ae29580aa91cf0f0c48a48038a1a200a17cc50905f1237629188e6841f149410745f18a4217c2323c52111b9056e294815a8c4311ac32342ed85da18823f5c3d70fd51886259852f0cb61dec357867905720aec0e981cd01e616a43108938896712cc48786b7125f0e8c34e408981121cc60ff821e89670a2c35189390e62074c07c82bf09661822398c6790d5e1b9c17686218cf21aa404b852f0cb6194c3d58621043e1cc43e940ad873e24ba01dc03b015a016249dc1d3125303e415f47318e6224a410f490f86fa12aa06dc6b70786121c20b852f0ca2196c3db877b0f5615ac2b782b90576138c06d81d3039a243c10f44ab89561afa439c4170a5e194432d88730ef600dc15d88e10bfa23ba255c4ab125b0df435e44ab8a6612ac1be828b0d46187433384b38f6a14bc176c41708360bb2255c92d1276155c25584b29277198433687b70ef615ac25782b8925b14cc29786510f6e15ac297865b0ef624b43b24939846e1a82176c37b0d761e7417686ac8957181430487b70f6a15ac255852e926f0e141724935816a0aea499c47b08ce18aa46bc47311ad249607a892492231dec3d582b90576074c0e6891091a3004c00588d09263151c131856311961184497c39911c5172e13a85cb073e1ac2369c0f50da524b625682b89257090c08ac11502a50b2e16282cb07d924a6010867e924f050c0a046e58a4e1b92437c1d110dd0fce284843108d61d5c1f942bd81f20af2197c4f7088d0b1e16382cb080105063ab84e8826b04ec09a8141065d249607e85be8fc71e143db85ed0fc615aa401c1391005248e01582e092431e8428284a28ff311bc26b47e989061fa2153c20d054e02b43fc491f86420682253c1bd094d24760d78402816702cc3be491b88d205dc0cc491987b20fd2428c63310a1245e35b8738922b0e0447645a7803a199403982b90576197c03181a50b4d244e3438672922303cc4474873890e18e43db887285f30f6417c490f812e05aa2c1c12b0b0524062138900809f11a413381770ce206640f3804e865710ac195488f8b7e16a444787308fcf07e42f2432b87ae1f9a194c32b065215ba074c24d01d2094a486c0fb120d0b7e16f83fc81d303a4061490b88c2193a15ec1cf0579242604b877c920f1e4430e422b806600d4115447988f2235a482c4510ec9137627184df09b9240e1ca8352920314241fc48ff821e101247ec2bb0572018c0e4816a8acf137c2b3840291f706241f748d78a8e235a47cc1cf057d23de00680bf01a20162478c46b085e0fd2477c0f301f216a2398c731043923a62a3856282b70f7c0ad423d91d2144c11e86ba91d3145c11e86a3047a143c0ac88ef11e223a41da86e311eb1ab4479c37b0d65))) (q (q (ReplayFast.packedGroup 6 0x1a442f8811702fb091c0dd817c835b0a4c12181ad0ad516ae29088cc8adf196c32987ab10a1159e11e87ce8a53153c074443788621fe21f5c525085620621dfc5170ec904e60a5813905a107d629c81be83e314e429787650ca2196c072877b0486035415c81a30312075a05ac65308ae1da2059c0b3016a02dc2b3412987d604a443d41eb840220f2058c5a1057500f61be8741007a02c41be81eb0dd216341b3837d0d961cfc22b83b5046e1b6411e876b0a5e203c20b81f50e7907ae1be86cb056e0e0439c858d0e7e22a41bb873703d61b64220866d0ef61eac15f80b70ef907ae1be88290dfe081c2a684570a460ed40f5858504fa0ae440786090f6a20ec20984170dca1cf20f5c76b076a148c1be883b0fea203c20b873b0e7a14341eb86e3093a05540128506807b0df41b3803d06fa1d0436581eb0db207c4058432d88da135a0f8c23d076a0cb437f853903e21cfc22b8765082e107c39e872303eb056437141f1865a1bfc1da8525104e0fcc450852883d708dc01e40b187021ce201ec37d0e8207ac1c086d90e720d9c1be86e90d960adc0fa873f115220a401e86ff016215340f841f586fa1ba40fc851703ea1bfc29c827f086e168449a822e865b153446c41eb86fa1d0436582b70dd20e0439c81eb115220a437f8207007a03c407b86c504c20d9c2a6837d0a460ed43fd83bf055a1bec196880e807b0df437482bf0c120ddc40787b50e6e00f441d84170e7907ae1be87390dd21d04365873f0ade1bfc29c820104fe10dc0f587370a460ed441385a1106e14a636283a10a5116863c486068adf0df439f87390e8207d41b3c3770e6d07d61ac854d06fa1fec440827d05560ab437d81f506ce1b1407b82bb0c0e1e34407877103ed14f623389188a530e6c32744b388a21cea255c13f05f1117608885a4888709fc3ee878f100d0fce3ee87950f250fae33f821f010a033a059c2bb07e6181c3af80b28467043c2d040b187d61d4c05882328883115c2ad44378a7217d43c285c10f1a18143cc43eb87d61d4a1f9c2bb07d71e1c33243cd825e22321e4c1e70d350efe155824d037a16121ddc34d07760d920fbc34503ed005e00b860308c21d3a1d5c7910aad0d9e1cd83a1092a22421aac31b08ee222a096c12d07dd0c3e22181bd077d029618780a4861709d43e640a580260292177c44308821a0c041836683172324303417f90fa1dda022c3930f8500660c6818b003201120bcc44302fd050602981b3097612e4177832481a711742ad40bb90fa227445d87be815b153c45a4041863e248a01fc87107e900be017803f0036013c35e88ed0b2611ac3ab892707e610c40a0884d0d42048405680410ee6182418d82b905c2071c3e840ad925e23b2017c03f0036013c35e88ed08d61d5c284867b050a0a2c35286a30a8e0834056879d06f614ac3568507085e23c41a7884f005e04dc185403f8036013c35e80bb0d3e11bc47685110d7e00fc32a837b0d5a0d0429784130a6607a42688483122615aa05dc8ed009e1af428886bf007e19541bd86ad068214bc20985330cf602ec06981e102f2061e299866d0cee202c3f4856a82f31dec15d86870ce61ffa05dc8ed0786061c35786790d7e00fc01c88fc807f061c34e86bf0d5e1aa433c88ed04fa0a1414586a50d4602ec34f82370d4205e43d5803f0112073c37382a7819e063e04c8129044505e6336861c807f23b402786bd0a2219e435786bf050a0a3c146801b030e1a7413e86a505161a8c05d869f06f61ab43ce8431041a14cc33d83c30ef60afc343816b0ce6016c02e8355007e22f415383a111c6078402c845f092e0f32067c5a50cfe048c10e403f8a56083434e818f09da13c401f835506ca0e6c1d080cf0076238c0bc825486ab10c41d683b1076e15a40f08483079211b422f88e2831f14ac34e8431041a063c055839b0742238c33d83d90a9e08ac2838145026e0b420c7c431075a0ec41db85690906063c090822b11c60af616e8436831f17140c78449079219ec0f041878d7e14cc02786bd0a22006c476861d06f6198433686ad0f6e1dec1a0842f030e1a7c23782bd0ad60ae424188d4857b013c35e86bf06f61ab4217861d0cce16dc299828b0d4604fc2de823705aa1a8404b87d30bc9061e02786bd00361afc288837b0d5a10bc47683410c3a19b43bd86610f6e0dbc06285330d5e19e41e18187120e211c2b582b9057a03cc24181c7039216bc268862f064224dc1d541878d7e187433687ab0ef614cc35786a90cf20a2c147828d0d4608dc35085e5008202240fe81290b4616942df88ef11f1006e00d86b282b7144420d81d10e55006e00d86b880731a1c303401b86aa00e447686a3003624bc476801b009e1af428883eb0cb6061c0ad86a0830f144402786bd00360fac32986330cb61dec32880e511ee172c352869f0a7e080402a878107a2105415c818711f50fae2978415083a1e7435d84b30d59006e35f86790d521abc00d869d0caa013c35e85110a5e105420e879d0d761ab429386fd05ce207c1d088e2803714cc02785110ab21954330852f082a015400d4041812e088a01cc0410a22013c47686b90d7a08dc35080390cb624bc0adc8ed11420faa020c511095623b435c86bf0caa00e62978413082a10743ce86bb0d5a2164173834105f622fc0ad80390082) (ReplayFast.packedGroup 6 0x13a418f82370e1e179436f47e38f8611dc28484fd07f60b743e9c7230fa30e0c35947c38a8a150c1cbc013002a002c31d42f786860bda1cac395072e141a3e0c6c303411efe218885a8f730ed41b047b3868604341e747af85f60c6c45147ad85ce0bd23d3c14304551e8e29183b5104d1e7e1a084d687bf0f7c0aa87288a370ed42bd416f8a3605ba176c29105d905060d381408c9714cc32540dd8a7e037233dc2b70121166e28d867a87ff163c1ff4165886205921e1c3c30b350ea61e183a88b3b0f0c2ce459f8786167a198c3c306610ef61e183bc879f0f3c48b410d821a245a082c105122d041e083891687630ec448b439b8736245a1ccc399122d0d1e1a3891687970f2c48b43438686245a1a0c341122d0f1e1e38916878b0f1448b43b7876e245a1dcc3b9122d0ece1d98916876b0ed448b433d867a245a1d0c3a1122d0e7e1cf89168b1b163448b41098212245a1d1c3a3122d165e2cb89168b27164c48b45898b12245a2c8c591122d042e08589168b2b165448b4799864221aa3cbc49310411e3e2c9878e8f2b142423b86ee8e53149c173840c8d5f1ca435741318efa087400e81308e530df4394479191521cfa1a4c29106911e3e473891683b3079c0ec80588f1320943b8400f83f208f429782b500ea194432d87850ef6003c11747878a1a0c7a2efc1c102b9175e2b3865b0ca61eac3c685d6833f05dc233819e864b022c11e84150a5e01d432d84e30f561a0c3b243118a66144c20a864a85b70c4416d85df0649104624184108f0710cc41741e383c61caa3bfc42d0a31154622d85508ee308f43e445ab88460f5c2d5476b8a4212642be45e987ae141a2f2c2910dd9169e24c857a80ab145c29f87070c0a182402a87b5082a20ea244c525115510fe11e84150f4621b2141c3d1047a14bc328865b0c721dec3d581b5111e0a042f482b88227120c0878113080506d614180f3057503be24c842b00df15f42bd84cf00de03bc3b481b5087e0aca14dc29b049d0a5e243823d0bca04e63d687c881f308f43e4865b0ef6074415f875301b21eac3288639082e025c48480f9035a01d414b84e509122472007c00f0b4d03a60088175009a03a2002c0050271081600282048e57001439541e1800a0782184c0050611076e00281da859b001416642d3800a0b4a168c00505a101b6002806c887f001421f4769800a1ff23b0c0050fe11b0e002880483c700140f14649800a192214dc00505350166002805883bf00140ef468b861e1482259c4b30e7d029e01980a68c831b7c34586c28baf227404288450f4e15642ad821d001a14dc2eb463b8c760df430f43ff89360a8427a434587fe0d12253c3ff094d036e1ff80da861f0ffc187431f863e19021f5c3eb0c81045e08b86408b5716ac320435586aa19021a4c3490c81037e06f86408dcb1b9432042d985b219023aec8af0c81136626c86408eaf2404320432b865619023a7c7b30c811d2e3ae8640804b009432042af855e19022f8c5f10c811cf63f686408c8f191c32045018a02190239cc89f0c810dae1b5864087c30f8432045198a321902207c40f0c811cd643486408e67221c3204731912e19020dbc3ff036d17de2fb86408e57205c32045ff8bfe190238bc7170c811c9644586408dfb1bf4320471f910a190237bc6f70c81161e2c386408e3721fc32046fb90861902378c8590c811bbe38f86408dc71ccc32046918d221902355c6ab0c811b863cb86408397072c32046c78e96190235dc8410c811ade40d86408d3f20ac320469b8f7219020abc1570c81101e203864082ab055432042e785ce1902250c4a10c81127624e86408927124c32043df87be19020acc1590c81148629086408a4f149c320442b88561902213c4270c8110b62168640884b10943204429885219020aec3ff02b9104620886408817102c320440d881a1902204c4090c81126624c864087bb0f7432043d787ae1902175c3ff05d5108e21186408a5b0ffc29645c3853a1534338455183f21e7c095855084430794161400f81ae0aea006c08f044100160078005001a170c30f4699882e06fa0eec1dd11711906320873c8d2714e43bf4683811608f411183e90a5e2324329416f8a7e05ba001c53f000519763cf812b08a61972138c271116501561488054824b08f432881250a5d0d161a28057086a135445281f68c27194c3c6865b0ef6184a33dc53f0f8119c6291857c8c97116c3b241158a720454321c66d0ab1045613f82010a2e1dec2fc85fb10920aec116824301aa06940318893022919061be86ba805f0df401740b5816a14ba31bc45f08da002a314c3cd10f50ca637382bb06520ae219fc42f12410216042873082ff02240bf431f87ae1cd2171c36301a6226a16fc43305bd00ae015831f05c506b60fd8075847a0cfa001c1ad003a1e04122856b0872044403a800282df06b400e8291069617b43c0856b00e6043c0b7461391c211542fa82890b9517d6225887d08aa1efc34c8928893f152424f45ef89ca087a26ec76109ba139431b45e58a7e208a0c8c24f032209522efc6130c3517461a284d48a9f153c28341258bce1984092821c853300bc359429589da13cc14c88b681bb0a5412280dd0ad9173e12e88e88b9721f415c82bb01e61a622e0c41b08a21db2149c1fb0f3d06ee07d82be822f)) (q (ReplayFast.packedGroup 6 0x4d6259806a81b7081c12f87410f8e0c6c2a287cd07220e3412980db0a0d01a603487410f8e235a034c0310e8601a4286873b082a032e32a881280d300c43a182b7030a04ec11b883f0dd208d4145806880f704ec018874309d6032c39f88d70e8201ec39b852b0dd20a2c15b8185107e08d4034c6c5121a12bc03481e90f3e1f4a065c0310e8601ec39b852b0dd20a2c28886ed064501ee0188359046e14b2034c44908e6202c3a0403180621534034857f0a4601e639b83770d6501a612f854d00f200c42d3851304fa1da414e870900f61b1409d80cb057618243da852f08261054034873a819703dc359407b8ed2011c156825f0276094436686b280f300c4103825f030a1cfc068827d055a0aac3b4829d05521c24374807b0e761fd432d877b01961b140268047046a0aec15c80f1038e01e43448249026a065a065c73f04be081c01880d100f61cec20d80cb06471d0418d830b91ce0e6203dc25f040e00c4068873f0a9a1594286830b02920ccc33e87410d8a032c20f84170e4614841eb83e10f06141c03d861e81a315342bf824d0d1613d2065c68f0e2a0a7415487090dd2184c41d40318062239c09d820704be02b435983770e6e0ec41db864f03b20c8c48f40bf85160f2203ec6c309a501e641680d080af0e0400d4045820e043402c403180620112024c23b0e1100c6024813b00ae1da4018404587260c6c022873b01d60eb412f874300f214cc288827d049215b433a813b03b21ed40cc87cf08ea1cfa03cc0eb07260cc41e0831b0196011412f807900b202fc38487430036081c12f85110276076411b82270dd201f4278828b101e1a6c37683450e7d0c6e12f87410a8e0ffa05fc1db021a0b0a03cc0eb0196081c12f8171049a13b436440498af215d409d803184be1534103824f072609340bb864f01d605c402c80490fde02fc061861f105a01e418d8030817f097c2a68207049e0e4c075824d02ee193c0b880590092094439f83ff008a08ec384873b0d1e1c5405f848f8d8a07bc1e4c2370dd1094623a87c083df184c3fa407984be1dd4190861f028e068202bc0450726097c2a683ff0e76081c07480eb09121ba402b857d0ce209342758521077a195c0f7873f096601e438481db021a1d3203cc4150a2e1a3c38a852f091e184c09082510d89015e24486e90726097c2a683ff00ae081c074804504fa0a742bb82490e1201e4362873b0a9a0f2420d8415083a161439f872b0e450ffe3a087c70ac6232c234864e8793145c34787150a5e196c309877b0e7e201c342847507fd01e605f861f028e0f22022c3330cfa01e4022430b8e420c2a192c2b7064a0a141f187eb0d8a0e743a043258e7e1d0c34a83250e7e1cec47386cb07061c8c1a081e9086d1a562a584990b4e237434a83b2864b0e041cc839b0e820c9436247f188e2242a3f6c28b01651fae2998559095f14cc28887090d1e198433686670f6e1dec3da856b05760ae429787ff00c606a425781d68dcf1cfc31185631196118437346cd87020e6a34ac3730e6d125e19e834700b2193c24b8461099d127e1a383ce87ff0d1c26943cb904e193a197c10d065d0dd61d9864e865f165c1e74173865e165c3b0817300b20ee4366833d0682193c391854b0fd20dd2197c76102e601641dc859707960f3a0b9c1ed0b2e126c1ff83b308ea134c19e864f0a92127c0b9832e88eb11d4231864e879707b42cb810700b2126c1ff83b307961a5426984750c9d07c610085170a5e09fc32d877b10920aec03181f083eb1634262834709ea1da40fa86fe8f3f10d43cf47e98a460ed42bf47e58682078421b87e3807a1aca3e1c3b90af2078426a47af88be11b4327458583b20ab42c280eb03210c9e3a38326881f06143e1801b0e76120c11e868f0c3a19843368667101e0ddc3db87b50e6e1ebc297828b082a103c0ac86e88f870adc2418553047a1cfc2b2846f0c3a199c3da852f082607a426884cf07860d043e947af8a661dec15c82bb00c606a43ff81d68eef08dc36c46ed8a6604e609c86ec8e1f0e641cf83968dcf0e6432746d7868210a4369c2e70f5e1eb22d3c5210b4d1abe42e85628d0b16340e386c305720ee44184631835a1b62315c5a5052d003e357800e8baf1abc2eb42838d5e0a0a07cc6af01f10ca635783288c271abc30941158d5e04520bfc6af02fd0b8e35782e283e31abc0f845f58d5e17d22e5c6af0b95180e357877681771abc05d45e58d5e24422f1c6af124916fe35786d28b5f1abc44741d78d5e075a2d4c6af11dd05ae357816a83ab1abc0ea42d78d5e0b5a2aec6af0dcd13a635785e287f71abc2d7437f8d5e16fa181c6af06050a5e35785a882d305a414b432782b21d3a14bc55d052e15142a184fd0a12193c009801500160814456837b064d05a614b855d073e13f41fd816911120b741bf43fb86f20e7a14bc5e5052e15142a1862b0a1213f436b83fb05ba1b541bd86d8852f13a439085450a86151c27e850907ca1c3c009801500161a1416683f907f6180c11c8631052e109a387c50909fa11dc18d83fa8df3228440a44e989d215142a1862d08ee20d437c44e989fa13a439085110a8a150c2a38509005e193c37f873f08ee0c7c09c87188df3217c38445e584761c8428884fd0a121f0c23b83f508261f8c29786510f6e151c298802f0df2) (ReplayFast.packedGroup 6 0xe743a981d10eaa193c13e86e907b2119429283f50afa10cc24183390e4501ee39f86ff000a1b640188741082e1a3c38a807b0506239c467407b800a1b6411e81d30fbe03f43594031800a1b6437f87890e7d0016002803100f61124024873f0d96115c3a081690a1a158c11286b311ce03fc40783d90ef101ee002873f006201ec28984170d96045c076804902d209dc13186c50d660014018823b0f221c2439f807b0dfe1c0c3a1841711ce03dc1bb82bf0e6e182c1da85230b6a1c4c2bd40ed800a1cfc018807b0a26105c36580ed022f02d43a040ed809214340b4856308ca01a407f40eb864e1ba2071c10900b101ee3e988e700920f5c002850d006210940a1831f07f21acc18e807b08ca1c3a03dc42507ae120421d85ff06cd01be0b484650ac6045c37140558742193a002c3c9009210c402a807b0e8608ec38480eb0e6e01bc47380490a460ed4002836106ca0bac1a083cf01c61f92002c50d0a060d341a787af000a0fd2037c07b0e8603ac39b8523045208ec024850d08d605a42b18277026a04cc0a184310f3201bc1d4849b0eb20acc07683ba8267148c1cc83b5026503ae07586b2826b11ac09a40eb84761c2403d87430092143401881e30e8211ac0b48563026a1bfc0f587850c0a03aa0f1c553007901ee11d807b00921f4c217856500aa14340a1822b03e206da09ac50d02d2098c2b1407b80921c24235874108921ebc35988e707361b1407b813480ab1acc024850d02860c7c3d7832b006201ec3a186fb093200f446e870900aa0ba203dc04906561d042868143063e1ebc22485330a220f5c40586610f6e0ddc4078737071a1dfa02ac04907ae14343d2805508be193c2a5871b0e62078a02ac4990df6108c178873c809301ec02480310d96015411d870903ea1d0c2a987e283eb1cec288801b0c96104c20e872307020d041bb86d30e6d015635987c70e8201ec47381f500f601243a082570e8610ac254873b04da09dc13187090d8a1bfc02a870f0dd20f74249874702b2102a12bc42b0a82161c2d3871b07661f0c0f0849683eb12a40fa4133873e0f2a07fc399026503461db83ce8093012447380d10aca1acc018803d0e42142c07f807b0fa21c8c254879f0ac21b9a07fc0d10d661cec20a851300f600c40e381f30e1200f43ef80ff049303dc46740d191ce1d0c02486b30e761054289807b095200c4365852f0cb6194c3bd878d0fc21d043e380d103e909162e786fe83ef10d40f983a683eb1b9c2a1854502670e7c32740eb84ee098c36285cd0dfd034613b82630d8a1c1c37f407b8e7600c4365873f00f61bfc11b86e901a21d0c11d87090516056a068c73f0dd207dc20d80310d96114c0fa80490e7e1534374820700621b2c0e8883b0cb619643bd85b5037604cc25c86c501a2093c24188bd01d619c41de41f78d1e1c54131826104ae1d0436281ef0e1107d639f854d0dd2106c018823b0e121e4441d865b0ef604cc3f4807880f708ec03d40db840214fc17682450bba0e2430a82e480f7239c39d873f00621c243c8807b0d6600c436580db0e86233c01e40db850a056a03dc73b00621b2c359841b01ee0ddc15f87370c0e1824305878d0f6a16d434988130a5e21bc3a087430e42143c241851a806301ec22480310e821f1c13a80da829314340a486e283e301a41a041bf85620ee42bf4031846e01ec22480310dfe1a3c38a86e90a2e06fc0fa827304d61b14384844307a621240e381f10c261f220f8c68f0e7e07c4209841909ae0d0439141f58dd200c437f807b089207dc39f81f510721ba20fbc13b037e01ec224824908321054391873b03d207dc19f81650f7e0684416864c849312a401886ff0d1e08ec0f88708837f00c437f868f022a01220b9c2750f7901ee03d80310dfe05cc3a085390aae199c3da81bf04921cfa0dfc0310dfe05cc3a085390476155c03d818504a206fc3a142518e120a1425741bf83d209440df84190e460c16473879e84a312643a5424983ea20ec1e441f58836105c39d813b0f0d05ce13a807b0a16036e2b185430a8a193c034839e80f701ec3a0847d08d20c2c327407b879200c437f807b082614e41df407b8a2e01ec237873f00621bfc29c80db0e46107c3b240db80f611bc39f847b08ce193c01880db0d66052428686ff0a7205cc2ab83770d32198439b83d706921cbc3a141738a1a141410582090f06187a06dc07b08f6119c327850d09ee13ec06d87430e5e01e206dc0310dfe01ec237873f05221acc28b86ed0a4e0d9a03dc07b0e7e1cec01886ff0a72036c3a1851108361d9206dc32100621bfc29c807b0e7e155c33387b50aa6036c39d864f0876152420d87f50dd214942bd81730e6e14543b2417391ce0ed206dc305061a11fa03dc3c90e7601ec3a188e708ea152c25480310dfe1a3c1d985a7082a07d40f88709065e05ca03dc6b308ea145c39d87630a5e0ddc40784150e6e149c17385c680d30e04359403180920c8c0188743019601a4018874300f6036c39c801b0e76097c20e813b03d21c8c12486c511061b34327424981ee0e043cf8449026b21d41e440db8e761cfc20d813480f714cc286814906661b1411b831f0dd21124359828b01ee0eaa034c0310e861444347871500f601a439f841701b604d419986c50dda204c146828f0cb6194c3bd878d0be9)))) (q (q (q (ReplayFast.packedGroup 6 0x7a60f48230827704ec118426f84de08c2132c265046109c6139823084db05a4475417182e208c20cbc1970461090e29d8484841f0d0421784d6835b001436c41a386fa1c24390837d0e6e1d0c140880e82e70b9c38b414d8f0a1edc2f6856b029a1042064c1d108361f7a008c01102e61a8a008c1ad0192083c13686a704c61a9413f801082e706b411b80c88023068c35e8173046206b4064820f04da1a9c0e882b90c121ed40fd86c10a160cbc3ea8010841f06b40fd87210d8203242858563065e1acc21d820f0af60ed43ce420f8a461f620b9c1ad03f61b04064850b02e611a419741fb853206b409a80c8835b16242ca86c101f30a6435340c98d42068c35e80c90a121ae420d80f90d4606b436088130cb61eac35983a312121a720d6c1ad0d4e032435984ed0f3a0dec14086ac835b068c35e80c90a121ae433c86a90fea196c13a81ac81f31a8406485090d721acc27682390d4e0a6436080f903461af420d823d0a5e196c33c86a904fa17940d6c3a30d3903e63f4879c819303240d186bd073e0e8c19786b10d3a1acc13888a1046206b4224846508761ae420d812b0ade03e440986a50f3a170c36041ad87461a741cf86b101920cbc45086b303461af42e786a501f307ec10f85e70ebe194c1b786b510c608f414086c1102614fc3e4841307ba08e429383490d4503260d186bd0cf21a9c14c86c10e420cbc1d1869d0d6622843ce8523076a15ec24e843b082e03e42b181ad0191068e197846103221b0414c86a70b2607cc3cf88f48323068c19786b304f6124435a83410321068e359832f04f61ad421a819186da1ab206ac20104fe14e41e982bb1092018c0c8824301aa068c0eb419181ca058e33087dc81cf0834154854d02c607640c880e7041d0cbe1cc839f11c50cae2c683b50b4d0c9621485fe864708f449c431b8eea0ab434440c9819208c218bc46f04610c2e1848506860b115c4324149829208c2178c0150016004c16742eb8bd62042174c37d0d710b8e25182308567237c35a413f827e08c2158c6dd083a1b52153c2930db10a562de823085270df435041ed83da08c212cc259046109e647082790c0903ee07d87ba850f096414a41af868210a43d6415183662472082c1af02a1038e08280e282670d040994283868207da140c3b50fd21ecc3b0427b8b1a1e8a13cc6390f0a14740a78287032909de1c0858884eb1eac3bd85e51276238414485ae84d701b41e7426186fa006a0b7c16f1021095e29a8537060507562cb879e834f12e425b81a700ce0752120c58d0d8d06a60d981a9057106c6200840503620542118c75b0d95089621683de82331d1c08c417d8b1a1daa08dc5090bd104661ee854e802315842a1830d0a4217c424e86910af605f408d80110d760464323835d06a507d61ee844683e311dc232801283d7183415d41e3925a1cfa0e9c65b0ca61eac018c78d00620b8a0e6c7290a02053404f8112837716942d441b58b2e1bd20a2c1450f0506261eb83f4826b08ec353411788b6045a099c33d05c1045e09584dc822708f41184111886200fa077c78f0b39034632d86530f561e3444c40c78856056438f401f8042007c111403181120a9a001c0050dfe00c406380030e861acc00286d901a21ba413f80b281a3031c39f80050db21a3c38a815901de196c329877b0f561e342e488110f26021408886690502044c39d80d103a202dc15f4113847a106c1e685bf052e074c3ef4111800a1b6432d87ab010a20443bd868f0e2a03b429c82b9057620dc3a98279039a16fc1e6873a81df159c40783770e761a7c39b40ed83f6194432d80e50ef61eac12182b9057620443c98085034604442df801d0b49000e39f86ff0db207ec11e868f0e2a0a1429f86b301661ba4076873b02b6106c2b386310ca2196c07287b70f56000c40840ed81da107c391875d05ce0d9a076c23d0d1e1c54409800f0ca21ba43db8317064d031e473868f018e1d040768743022a1ba429082b707d613f435980ef0d2a11d401e40ed818e1d0429c84a9000a1b6411e868f050a045437480ed0ad6120c207832703ea1b2a076c2850a7207ec33b86730ef617ec3c682b910961e0406a876700c6068c0c481d6818f001436c82570e86233c1cf839901fe10ac1f187f107ba1e5c00d83410a1200fa03dc1e109a500c603d8031018e1cec20a87d30e761acc00286d90dfe08f4297865b0f560a4c36581e909520c9423a8304818f1b1406387d311ce1e7c1cd87ae81a31f7413c40c78fa6078435988e706ee0d0408280d10e6d01ee00286d90dfe031c303875f00f5031e01880050db21bfc11e80c70ee61d7c33386530a5e104c20c84150e461cec07681c70226073c365846f060903b60dd82b9057e0d0414280f101da0f3c3a183b903c1044e37f81b5018a12a400282b70d1e071c07682bb0502075c0c2827b0ae21f743a040ed81e203ec1a0879f079e0e2c3d740c7800a1b6403dc8a10f2500c600286d90dfe07ec11e868f0e2a1cfc20b87c900ea194432d865901ca18e43db877b0f5616d438c88110e86007401887410a8201ec39d80ed010e06d4063893b0225031e00e82b90576073406385a908ba0902089c0050db208f4347871504fa09fc14086e906fe14942d181130af903b63a085090a82001436c881102421b1413c88cf074a) (ReplayFast.packedGroup 6 0x1bfc29f82510ab1008e0f181ad0b1a083c28880310e8214cc01184490986132c18b83bd0e76006c2ab86670f6a14bc407805d082a0ec4372402383c606b42c6820f05321b6412f81e3035a16341078511004614bc407805d08260d040f4813b09a206840cc8177094e052401581ae8047078c36c8023102a06b42c6820f0cb61dec41b828b0eee1ba2011c25f07360e840568396803f1634107400d801a0df438a400d847a0e04407800d08a2078c00f852f082a008c336806102cd008e11e801f0a5e1054209837d0702203c006845103c61a3c0b78341089a1164224877b0f56021431482230d060c0c05b8815070a0afc0e384d109260e841cb401f8702003422881e302de0342006c38106fa00340f1868f0bad00360b98377001a14c42998539041e0cac0be870104fa0aa405986ea801b0df40b983770706203c34784a90aae19b43bd87ab010a18a400f80610c7a083c01181a9075e0c0400640238aae19b43d5801f010a18a433386350b721dec33087b70cd605cc11e856b0ad20a3400683870046017a030c553048200f40f4401f847a139426f821d07ce1d92006c77b0b7e0aec13e87ab010a05cc11e837d003e087400681270b5a0b2402f820f00c214c42ad86670f6a159c0f1838102f901860dc855680bf08f429987a90249007e3bd85bf057e071c15d87ab010a16e431e862702e608f41be84e301b2155c3b281e30cc2199c335841d0f6e18d41c0880f0482083c147855d05ca018402f8569075e0bfc00f40238c7a021411e837d05fa0c040c6856b051a0a3c2ae85bf057e018402f801f814e04bc047801f0045029e0fc81fd0c22029c1f8821b017106360d483ae82e708f43b7416f847a0fa429786530f1a1124407812b067a16340b3c61d041d05361da820e82831cdc37482e70eb9005e00b86210ea1047e29381728223025c464405587360152081c4f90a0614fc0a640ff83f205bc3c940fb82e2011411040d988362412066c5390f15028e1ea88fe811b1b643be86e881171cdc05186e880f7023404586d880bb0df41b34031873200c2029c155023d00c6387805d019a00c4107805300f6036407d40cd80a6142423583d708460e7c387807b007d014e2c980ff0a1211ac387805302ce033207fc0ff0b260014080c37d002103fe018820f00ba033c1d188150202040c2308593067a03fa081c0ff068200c42c9839708e210d40db410181b21c2436c801b011610fa07fc05d0062083c07d826110bd03ee384880f00350366107837d03f5033e38682610e7501ee2c980ce80bb01742c984610062083c03d880f03f5014e230830707b2014a067c34108521e5a03dc1f30f3d01761cf859303e601743cf806591a20dec327405d88e20e5a018c39f00620e6407f80150016004c1b782cf0a46185a029c509022100c624a8593006213d402983df0ec1014e24a85930a82118401884f50d5e15ec27b8447048e000c1be81908007000c384403188c212542c983b9078a01ea00cc02f041e08f433c86a90d7e006435e879d06f6074c0188379076a067429786070b1a0d0420983cf01e20afc15d81c704fa0f741d340198d7e115c0e886a90cf200c4303864505720afc06c84410cda1eac2e2818f0112033c2dd805301f6040414b81ab0366006419b84ba80a7110433687ab031e1aa433c8089019e186c2ea86670b6e17140e880310c0e0ae415f80d90c8a115c0298103052e22840d583e306ae0634189814080a7110433687ab031e1aa433c8089019e18f42e281d10062181c15f864503a6115c017805300ca01740c684390faa0cea018c75f00610b3e16882cf06de1ee430b41d98b06024439d41978da21a34388413d83b204f40cb4401847a20321ffc6df0dd2013c379424186820902144c6090cce238422a85f50512172a137c26f1029083e46d86c082cf059c10743eb824204fc0e885b087c7139c2708809043d0f861d188148217042c40a43df821a127a1eec5230c310f4e10488d2879703d40eb43b78a2602d620b80b482d705ac0948296867b07a43cf41bf8a4a06fa186c14310060b7c1674119861a0d4c08c4137826e05540b6432d867a0cb2063c747018d0ce619c8265117a0e5a19fc2b703f21902115c6bf06fa1d020cec6ad06fa1c8a066c431045502b610380ad076e033405e833f03390ba631f86e884db0ba439d423184da08c2073c0e704610c6e18d8230877f24cc1184333866608c20c2c6c9046101be0c2806e80fb01f411843bd88ea08c211ac2350461067e0cf823081d303a411843bb830a1e420ecc1d90461072e0e58230876f198c11843a987c208c20eec1dd046108861108230850f0a1c11843a5886e08c201ec18500790e762558230872714f4118416582ca08c2056c0ad046105e60c28178805300a4118439188f208c21c4c4d904610dfe48a8230809b0134118436d8f4208c21b2c6570461076e0ed823086bb1a5c1184345830a180219fc6c304610ce63378230866320cc118432f907e08c2140c6490461011e02382308327064c1184051830a01420bbc177046109ee23382308097012c118417582ea08c20f2c1e5046106060c281808337066c118427588f608c20ccc199046106860d08230833b0674118427388c608c2133c2670461097e12f8230827b04f41184147828e08c20f3c1e70461)) (q (ReplayFast.packedGroup 6 0x18d41f682e7076a140416a836109fe0abc01d804305ed00862a9800d035a0adc2cf81e30db2001c10782070a9a097c010824d004622f41d083648047078c00686d90e2a1a3c2474021801a1b6412f8007041e1c54347876905520aac15686e903de205411a804d0212011c1cd83a106360d9409e861e80371cec00681ad000e083c1c0858c800f0adc2b280070aa6008439d801b001a06b41e18599095200a4011805e80530adc00385530aca008400d873b001a06b42cc83c30a221f8432583110cc2104c20e87b70e460d0402e85270f5a0b9c11282fb004e187c1a786f106c21ba41d68866804300ac0108007053200b42998511027200a2015c0070532008414587cb06ee0504407402180560a641c080208057001c14c802d0a660a343f68377101e1ba40a0848d0cee19cc3bd878d057220dc40581c703922054224802b027e0d7441a82808043078c3478715000e0a64016802100c600e403386870c0e0aec1e582b880cf078c3478715000e0a6401680210dd2018c01c81e9027e0c5c01584310a66144413e828f00c20fec0eb88150c5e0ddc07b82bf101e181430383410f6e1e34268887d0906189201cc68f0e2a001c14c802d0a6600e42ae8853025100e600380390d1e1c540038299005a10c428882bb057220dc07a816b038e1eac0c38341101d018e0f18007053214cc07e80b10dd209f414286ff00c620540338317027e07a40304067800e0a6407e8533039e168415f4063800e0a6407e805b005a08642b280c500f60ddc40781410682018c0e7818b057d018e2188317027e07a40b284d10c9a066c0bb84a680c3083419c8265066100b600380cb0db2143415b80070aa615940d6859908621e9c0a183c305321ddc374828b005a106439182bd0c9e0184224880305be0ff445888c70c3e0d0402e83b10bc20d8405482f303c205b42ef84d080c3001c14c8533075603dc02bc39b102900b615b85530aca16641eb86f70986203c192805c804314cc321828b0ef61eac2fc881d05761df428f86650cbe018c039801d01ae0694087862a800f0a6401080070db21d04045803103c61444016873b0836159c09584530093032405b856e805b00b414586e904fa00843a0808b00620adc1dd81e300c21bfc28885650092105c12487de8093142410685470e8e037c3ae811b06be020408c808f06a500b601080070db21d04045803103c61d4c0ad86090e761ed43ea802986ee203c3f68140800f1d0403086ff00521cec04587c7000d00a63a08299017e022c01882b700420eec0f185110e2a1a3c20d84530f3614bc32886530cb21e1431985b50972111411b848b0dd2178c2df85db005204740a94029845a0654096820280431d04045803103c600b403086ff0a221a3c024881500ae020c36c87c7017e08dc09d818505321ba4056802901ee1cec327879b08361fd41c28067096212d432886530f0a1edc319856b0486138c26f822d045e0fbc1f680a1021e008416b82da8107012440a80610dfe1d04133808b056e021439d813f01061c3c0f3839d0c9a067a042c2190e82022c01881e3005a144438a868f07ca106c00d80f700f61f7c033808480af1d04045839e80931d0404583a2805b1d0415b802d014e006c05c802d014e006c1c0802d00c21bfc02486d90e82071c09d837f0e1d0126024802d0e82159415b80ef0c46029c39d85670cb61eac02b40858ace196c3d5877b065202141e6822280af0864053801b038e018437f80dd0e81012601680a700361cec0e380610dfe1d0402481ad01b602cc0f185670cb61eac02b80dd8e1e233c1bf807b10ed015e01680a700ad036e053801b0e820adc05cc3bb01670e0401840a7838e1d0403086ff056e020c1dd808b0061020e2b28391027e0dfc077870e805b1d0401680830e76106c0f188e70061020e01684130e821594041846b08ca078c20b841f07ae1c8c08f873706e61c3a047c3d7064e1d1c2528395037a0a9412a40838e821424016841300c21bfc2a3808f0db2022c01881e3082e107c18f83890d6e1c943918121040a085438e86e902820c9c3a3835900220d1408d83eb010620541348252811f1d0428480610dfe239c003402d80d21d0403086ff0a8e144401881e3005a1b64297865b0ca619643d586330b6a12fc25e84490906121c053873b0cba023c38740a78e82142418f832702420ad4374402d8e8200c40f180610dfe1f1c053873b000f050c002870f073e157c01683d905f20fd400388c4815b050c19980290e1d029e288852f0cb216d425f84530276061438783a30051023e0bb81f4805b081c13185090e1e0e641d1852902f6187c0a5802c80c30184045c381053101863a0806100360adc11f80030c460a1404586770cea1dec3da82b903a21f541c4408b80360adc11f80030062188c142853f0a221f6c2b587190fe6120c1c4832703a20ffc15c82010c0a1e14072834b01ba0d6c06d40618e8200c415b823f0006188c142853f0a221c5434780610e76106c09c81eb0a5e03f4328865b01da1e1407287b70ef61b643f98329046e176c17683fe80c3018433b877b0e0e0f82030c031056e08fc0018623050a14fc288856b0e32120c1c4842707ae0c9c0e883ff057218143c283490696149c045405f8db20adc00185650aa6166425486ff0d1e03541e4402b856e) (ReplayFast.packedGroup 6 0x1c9c1c186be80cb0d04002859703ed004e00084490a66155433387b51026001419080130b2e0a0c1908001000a112429985550cce1ed44098013056e00c43a2823b00ca117c139809505620764063833e8027009c1bd836f00261c14468845f0059004e2098341002600b4067862d0e16105437e401388be004a002c001000a165c062c0e9004d00160758057000211240188005035a009c3a088a1101619b43d5877d002b08e43744005800200ac01880e906fa1afc04880df0d41000601880c501ba0e2c1c780050002039c1154005803e031407580dd071600c40028341032e00541e740dd818a131c26080eb0682007c1d340c5810603ac1a0801f09aa0d0400f80c5014209ac0534083886a03aa00ac04501060372009c63705e2005400982cd05e903ae0ce880f11e502be0a6804b015d03762cb83c701ba011206fc0df000b08ec21d84c3064200c41cb838b071e0014074822b10c2039e26284c70876130c26083210892156c336877b0f3a039c02580f111ca02b2074c37d01f1039e1bd83cf07160e9c46840e3810a020c02c40df886a0d042cb87c481bb01cc05340db80be13f402a804d05e2102206bc4ef09d6103205cc4290ba1027e1d6809f06d500d60148175006a02e412940cd8446087404c81fd0c0501c60218343008e01c2065c34300e103160f0844e80a3031402840c3818a030a064c271102903060848814817f0e8440a4047808e205204ec09d102902f612d88148137026c40a40b98182205205bc0bd102902ce2b284a4816315941e040af8af6083a056c57f041d02a62be820e814f13d410740a18772083a049c591041d023e24e820e81170aac1074087855a083a042c2a3041d020e150820e81031284107407f853a083a03bc29f041d01ce24d820e80df125410740698932083a033c579041d018e2c7820e80c3162c107405f8a42083a02ac54b041d01362a4820e8097148c10740498a9a083a01ec1f9026100ee1bb81a2807314341e94035842603a2019c1f303a900be0f483a4802f0f9400b402d84c20002015c02f0001009e0008708804b00c40f1400782c614e413f81f9047a1e140728007045e01dc4004007800e20a4119402381c62052010c3b3041d00761be8000803700041be80030021003e2c4820e801b024c0438602801300cc01a81130d01001e13f822c80070de4000c8e7001a001c10780030a9a0024374852505520004218858d0ba606fc2bf81e107660cb4327400183c600743a0802100360edc006800300121ba400082750faa194c09f8007041e0aa40738061102a22844644001804200743a0801b0faa194c3c6844b0cb61eac3bd86510c721a3c38a83b7082e0024289800f102a115443e85cb060613a42ed80230002024c082821f09c613943598557080605442f184ad057d008e38a868f0cfe1be403a400f800e083c00180090dd20aa41068338801300743a080210006006c0068007041e1c543478229004604fc00481e3082e1f54309800f102a09f4132804d0eea187c025819f00a9002609f84310b1a0c5c0f48165067a077419682e10012009c0ae816c8047008c00ec021000e083c001801b0a26003438a868f056e162401880250722078c37483bb082e09e42f987df056a007409188cf010e06ea014c2651029009615485250a9a14242c4839f09121fa42bf82ef06e90086001801b0a260034003820f0e2a1a3c36c81ad0b1a16240f18741082e0edc29783330f6a205414483c88007006c003820f056e1bfc001858d0b12078c0668740803701a43e9801b09e2001c10780790a420b9c3dc401b801a1f4c212801b07ae001c1078521028a0084012864f00520b6430f8351061600e2012c00d0fa61094012813f072500963e9800d000e083c0128737004600ac0374021801a1f4c003820f0f2a1bbc01082748053001c1078521001a1f4c1eb8145003600a4184838d0a0d00a6003820f0a4200340148735093a1f4c1eb8145084a1b840128737056e1bfc00180390e66187c18f83f905e604dc01686e9015e21540c08192805b001c107868f005900e615b80030dfe009439b801b001a0f5c003820f0a421a3c1a88507042200b43744029800e083c24e87d3001a0f5c0a280250e6e006c290868f056e101c0aa81590c3e1ba4014864f06a2141c10a86ff000600b608a874100570dcc2c44029884a0f5c37782dd063205841fc4025801a1f4c212801b07ae001c1078521056e0b9c2ff86ab028a089430f80250a0e085403f80030aea0daa00dc00d000e083c15b84ed02d215242a6854b0006193c2b9801b0b3e16ac211846d03121cf418a815f09a1006e003820f056e15340018573001a05a43a085490a96193c37f84ed0b1a006c39186ef089209d43b383bb0cda1dec42480ea80370adc003820f0a9a000c2c681e30ae600340b487410dfe107c41c80ea801b003400d81e3000e083c35988e7006200f200dc00d0036008e003820f004300f4359401b8d66003439d8007041e006c13b81ac8037114c20d823d025601242b3400d8d661cec006874101661d04003820f0e2a1a3c0f183810b1206b42b3865b003609f42f288ce8037001c10785890a821fa402e400d8e76001c10782b70aa600340d6801b03c612cc2cf841b00421bfc29c87671072036434c86670dd2143c26d880f00ba))) (q (q (ReplayFast.packedGroup 6 0x8e47380170102008c08282b700c608ac01d81e300b60a9c04886e901f61bfc359869300ba19843c280e880b7024c0f2805b00e2038a00bc0c5002e0a9c05b82e8802f005c17440bd80d2078a05bc10500f219ec115407981f61d0437f86b30a660a441bb87370a4e0b9c2fb401791ce100405e801700f202dc00280ed0f3902de4738401017a005c03c81050066078c1158533054e07e4182812101ee037406b879c814b03ec28c4079820a03ec3a086d90a6601e422485570cc21edc359805d044a003428c407983f214cc082803303c60c1409080f701ba035c03c4017856e005c06080d90456015c08780910c9d01d603a80b68103017c04080a481eb027c05080fc808f002437480ff0dfd005e137811b03ca03d40d08047002d03b607d80ec81bf037c02081a081eb046c07e406582120192052c1570205020e049804900fe096407a406581760344052406180c20452016c08303c50036032800c800f00b4003411d861a003201cc0390019046e09f800c82330db400641178712003208ac2310019044e0e5800c821f0efc006410d83e20032084c1690019041e0a2800c807b00b401e4105884e0032081c74f001903f618f800c81f70f5c00640f986aa003207bc6e3001903ce3ab800c805f00bc00640f187260032073c165001900fe01f800c81bf0a5400640dd906a003206cc27b00190346232800c819f0fe400640c3885e0032060c275001902ee23b800c81730fd400640b787fa0032059c02d084102c61ed800c815f0b8c00640a9862e0032050c1430019027e286800c813b1424006407585ba0032035c433001900ee03f803a805b0f94006c8e70019005e13784f309da0a1c05b400d805a09b403a802d0d66003404e801700d61d0204ec02d001a1d040138449096600cc407400d801a0f82047c147013a089a006c02d011e1d0438a868f04da027c36c800d00eb105420e80750e461b5c03c409f8476027a047c09f005a00c42ca823900ea06b437488a10be500b60478017005a0df409a408f86fa023c04f867b0d41027e0628016811f0df404a408b8bfe03bc39481c10165021e17387b70f0a0a442cd834b0206027a034c0050065018e03481f300c501f6450808c802f239c00b4077806a0cbc04d808a80b3077c05080ac8077024c05d80dd015d005e00b80590126004415b803a80eb02e41364017802e08aa033c04b019d016e0f2807c802f016411c801703c6016411d82b7054e001404880330fa5005e00b805904da021c11d805b0836019c024809304b203ec110824d020e13ec03a80a880b7024c02d807703c9016e03b807c802f016c02c80e3021a024c24f8016810f08ec396840101f101de20d823b00cf045c153401780b2024c03f8077010a038c02d801704761004086826d03c6106c22887cf0ca619643c685b5079e0cd42aa84b70a6202c200bc23b03be043400b840104da078c22887cf0ca61e3404380670aa9021e04786a480cf14e444a4017868e005a02dc05900ee05343d880e3021a02140ef807f04da024c02d872d0a720364043405b858208ec03b814d0f62019c071810d00fe1a8c35286a10a7203640f180db0aa2016a05dc093009202f407b80ad09f6037a057c10b017a0b0a054c0930092096407d824d04960854061408f8a72229a043c377101e1d241a0801680fb042c13782c2809b017c026808f0151016e0f680930586038c1a380e68003007c000401383d2007c0094059804e0df400880c7004e0df4136805900321a841bd819d020a053411b837d012a116c35180d103c6007c1a08013079e071c07887ba80b3009c1be809500b2078c0f4801f00260da202cc0c7004e0df4136810500b20c8c2e0809480b3009c1be80950cf21aa40a6804b0d46145c02c81e301aa007c3528049010e02bc056805b090601a413e841507a214bc32886530c721e34201814f00fa07ac07980ba80fb030403e836880b30df435185170cf21aa404a841b01fa07bc41c86a106d20164352401380261e7a082c2b306de009a02cc0590182079c038400183d200043cf40fd88a2106c3e786530c660b2c3c6865b0f5619443c28009011221e406c8455079a095a068c5170b81031e06386a68173106c0f14087829a012c02480af010e02b203ac0210159003611e800c80b3081c02c400d8a5e02e432980d10f1a049c097887d113a180c00681ff00e903e629c80d8817311643b6409580221afa045c09d0c7501f600f8341079e028401080bf000a0e5c037807c80b3032402c4035809200d202cc08b012a0162058c483015d021e0e1808700b1018e03184290172230c05840db83e610ac06d40f7821601fc05e81b481b7024c06d400785d6001c04c83f281eb02b416180a103b5035e173852709de13cc06b85ff0bee05e41fb40ef887a10ec2ff4035842600d2076c2e70a4e10b4206840902ae10ec05940e9829a0732073c01309a5037e02480a7049a02b4187805e8117081c04540b7853602dc02c40db80d21354461834701610256024808701b5022e024808b0129036e01480b7049d02c602f806901c6036c05840dd8142077a067c14d0159031e1be8026816301a403180a8812b05c4126406589e20d3c0a282d0802f00141e784d3071602c40334005806212a400080050026005c032802d0e21019603280310026) (ReplayFast.packedGroup 5 0x29c27e84c9098e02e2004c00901d5003e08d81e3005a00aa004c23b047200244738011001e00242ca810900ba053403387b301c5003e00383e100f6009420b88130cb61eac1be808c801308ac11d88e7001e002400b8015000e024c3ea86530f1a04443ee86a10d9e0dc403f804900ce1b6a00ac007082e1acc36c807b0029003e007801791ce02f200ac5f30029003e15380070c3a199c3da8770801308ec11588e7054e08e400480070a2601a405a81e28013001c00781e30faa194432d86590f0a039431c87b70f5616d433d80070012042c00781e3082e144c15b805b0a66121c3768569058e038400b8449034d005e005811b03ca042c02d826f0332011c02b8364801f02a4019400d801a027c28280b1011e0b4a005c11b00d6030403a4007800e005c003800b11ce009c01c879c80170314003c23911ce001c00780fb022e028407a80f301760344010805f0102008c0c08031006a0b341cc800a806b042404e8857021900c605080fb0412014a011c09d040e0e640324021800e003c473823b004e0094027885f000e239c007823b004e0094027803101ea03b43eb400f91ce001c011800f020a0e7c04e80fb004200fc0688027073e0dec1cc88d0804300e4013801106e20aca007c8e7000e008c1f0806100be042404e80fb020a020407c8045006a003c04280e303be008401f80d10732085a010c10700a2010c065400f801e017c084809d015a01340108216807308940314035801e042412e807f00b20b0a011c8e7000e008c08080268047239c0038011101e0f8400880310b2a0df40828401013a03ec37486d900fa179c02e808b010e0912006c20b01360462003c8e7000e003411d802701ea027c08280fb0142033c18e836f0566008c1cb80ef06d1008e013805f00aa0d3401c806306d10036003823b0189001e00682a7000e08ac47382e90046242401a89090ee6199c04b85f30b660d8c43e844101a60dec05982c50c1e0c0a01ac7730cce025c2d9855b05aa11240894023804e036c0f1802311421df43b986670881008e013808100be008c37f88a107e500ae05480de801b08ac153802b000e14cc00680270fce1b7a006c2a7000e00343e985330fce0712006c2a7000e100401a81e3001a160433687ab11421df4174400d8a6600343f3863e801b2284299810501f61ba403c86b30efa0ea402e85e7001a1edc052403591ce01a2011c0450105005e1b48026800f03ac4738017004600ec01a802705d208ac038802706fa1a9c35486790d4a001c06a40358076009c01a807186fa00643534035804e00d43ce806380be03ec0a682e7001a0d8201dc293004d)) (q (ReplayFast.packedGroup 3 0x7404f8015001a01dc11b86bd0d4a0ba420b88388007001c0048017002a009c00e801b00060a4c04a8019001e0444329877101d6004c0f1400f8012005c00d8003003a009c1498019001e0dec00385130d5219e404a84170ee2194431c865b0f56194c3c6844b08aa008443e83030bfa0dbc01b4021800e21f418185db0bb2022406680a302fe00f404c85ef0361003e00480170036000c00e80270526006400a81e30042007c054811b01ce07a4016802f0082003c2678133033600a403780730305008600a801f01520d0406184cd00ae02fc03788e2802f0024063400d815e0324006401580120312008c14d00ce) (q (ReplayFast.packedGroup 2 0x5c00e88e7076e0252000c0070012005c00e88e7012a009c0068003027600543ce814d009603ac33c86a90a26027c035800b01e2238c1a6836100021af420b87d50c261db4174844901560472006c017003a239c04a8017003a000c00a809f027601dc352800d046e104c41c82e8801b001c001813b002e) (ReplayFast.packedGroup 1 0x24001809f002e0054013801d11ce1e74075814d00021af400f8341079e00143cf806d01420042000c0070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459455 : (runProg 6 (evenMask 217) (s2459455,get4 s2459455 0) p2459455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h30 h44 h58 h60 h64 h76 h84 h92 h106 h110
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459455 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z1248 57),Z2615,Z3610⟩,⟨(R u65 Z428 65),Z1555,Z2803,Z3905⟩,⟨Z778,(R u37 Z1885 37),(R u121 Z2941 121),Z4057⟩,⟨(R Z1073 u69 69),(R u60 (R u44 Z2242 44) 60),Z3261,(R Z1073 u69 69)⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1312 u28 28) u58 58),(R Z2670 u20 20),Z3708⟩,⟨Z496,Z1588,Z2850,(R Z3942 u76 76)⟩,⟨Z864,(R u110 (R u101 Z1939 101) 110),(R u121 Z3036 121),Z4102⟩,⟨Z1128,(R u110 Z2370 110),Z3317,Z1128⟩⟩,⟨⟨(R u84 Z183 84),(R Z1468 u30 30),(R u101 Z2738 101),Z3824⟩,⟨Z635,(R u92 Z1633 92),Z2886,(R Z3959 u76 76)⟩,⟨(R u84 Z904 84),Z2054,(R u121 Z3132 121),(R Z4138 u106 106)⟩,⟨(R u71 Z1174 71),Z2434,Z3385,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1532,Z2781,Z3873⟩,⟨(R u7 Z725 7),(R Z1760 u106 106),(R u57 Z2924 57),Z4036⟩,⟨(R u84 Z999 84),(R Z2217 u108 108),(R u110 Z3204 110),(R u84 Z999 84)⟩,⟨(R u84 Z1215 84),(R u121 Z2532 121),Z3524,(R u84 Z1215 84)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z1270 121),Z2641,Z3616⟩,⟨Z450,Z1559,Z2813,Z3914⟩,⟨Z799,(R u101 Z1898 101),(R u121 Z2977 121),(R Z4070 u106 106)⟩,⟨Z1080,(R u37 Z2291 37),Z3293,Z1080⟩⟩,⟨⟨(R u65 Z66 65),Z1341,Z2679,Z3754⟩,⟨Z532,Z1592,Z2859,(R Z3946 u76 76)⟩,⟨Z881,(R u37 (R u7 Z1973 7) 37),(R u121 Z3040 121),(R Z4114 u106 106)⟩,⟨(R u7 Z1139 7),(R u110 (R Z2377 u106 106) 110),Z3325,(R u7 Z1139 7)⟩⟩,⟨⟨Z289,Z1487,Z2753,Z3830⟩,⟨(R (R Z677 u30 30) u46 46),(R u37 (R u1 Z1677 1) 37),Z2892,Z4004⟩,⟨Z908,(R u57 Z2067 57),(R u121 Z3142 121),Z4143⟩,⟨Z1184,Z2469,Z3424,Z1184⟩⟩,⟨⟨(R u71 Z364 71),Z1536,Z2788,Z3877⟩,⟨(R u71 Z745 71),Z1813,(R (R u57 Z2929 57) u58 58),(R Z4041 u106 106)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z2221 u108 108),(R Z3232 u64 64),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u84 Z1221 84),Z2554,Z3564,(R u84 Z1221 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1277 121),Z2646,Z3632⟩,⟨Z456,Z1566,Z2832,(R Z3922 u106 106)⟩,⟨(R u1 Z817 1),(R u37 Z1906 37),(R u60 (R u57 Z3000 57) 60),Z4077⟩,⟨Z1104,(R u110 (R u101 Z2311 101) 110),Z3300,Z1104⟩⟩,⟨⟨Z87,(R Z1365 u28 28),(R u84 Z2686 84),Z3763⟩,⟨Z547,Z1598,Z2869,(R Z3950 u76 76)⟩,⟨(R Z887 u20 20),(R u101 (R u71 Z1999 71) 101),Z3105,Z4125⟩,⟨(R u7 Z1148 7),Z2409,Z3331,(R u7 Z1148 7)⟩⟩,⟨⟨(R Z298 u69 69),Z1497,Z2764,Z3858⟩,⟨Z699,(R u101 (R u65 Z1703 65) 101),Z2908,Z4019⟩,⟨(R Z938 u20 20),(R u121 Z2109 121),(R u121 Z3150 121),Z4163⟩,⟨Z1197,(R u57 Z2490 57),Z3458,Z1197⟩⟩,⟨⟨Z386,Z1541,Z2793,Z3881⟩,⟨Z758,Z1845,(R u121 Z2933 121),Z4045⟩,⟨Z1051,(R u44 Z2227 44),(R Z3236 u64 64),Z1051⟩,⟨(R u84 Z1225 84),(R Z2566 u58 58),Z3570,(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1288,(R u60 Z2655 60),Z3665⟩,⟨Z460,Z1581,Z2837,Z3932⟩,⟨(R u65 Z849 65),(R u101 Z1934 101),(R u57 Z3010 57),Z4088⟩,⟨Z1124,(R u110 Z2358 110),(R Z3312 u124 124),Z1124⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u92 (R u84 Z1425 84) 92),(R u37 Z2716 37),Z3784⟩,⟨(R Z567 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2881 u64 64),(R Z3954 u76 76)⟩,⟨Z899,Z2028,(R u57 Z3112 57),(R Z4133 u106 106)⟩,⟨(R u71 Z1167 71),Z2418,Z3339,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1528,Z2770,Z3862⟩,⟨(R u7 Z713 7),Z1728,(R u57 Z2919 57),(R Z4025 u106 106)⟩,⟨(R u84 Z952 84),Z2170,(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),(R u84 Z952 84)⟩,⟨(R u84 Z1209 84),(R u121 Z2519 121),Z3491,(R u84 Z1209 84)⟩⟩,⟨⟨(R u65 Z418 65),Z1546,Z2797,(R Z3895 u76 76)⟩,⟨Z772,Z1867,(R u121 Z2937 121),Z4050⟩,⟨Z1064,(R u60 (R u44 Z2235 44) 60),Z3257,Z1064⟩,⟨(R u57 Z1239 57),Z2591,Z3579,(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1250 57),Z2616,Z3613⟩,⟨(R u65 Z431 65),Z1556,Z2806,Z3906⟩,⟨Z780,(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),Z4066⟩,⟨(R Z1075 u69 69),(R u60 (R u44 Z2243 44) 60),Z3262,(R Z1075 u69 69)⟩⟩,⟨⟨Z61,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2674,Z3710⟩,⟨Z503,Z1589,Z2855,(R Z3943 u76 76)⟩,⟨Z869,(R u110 (R u101 Z1940 101) 110),(R u121 Z3037 121),(R Z4105 u106 106)⟩,⟨(R u7 Z1132 7),(R u110 Z2371 110),Z3319,(R u7 Z1132 7)⟩⟩,⟨⟨(R u84 Z186 84),(R Z1469 u30 30),(R u101 Z2742 101),Z3825⟩,⟨(R Z647 u69 69),Z1656,Z2887,Z3963⟩,⟨(R u84 Z905 84),Z2055,(R u121 Z3136 121),(R Z4139 u106 106)⟩,⟨(R u71 Z1175 71),Z2435,Z3386,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z342 7),Z1533,Z2783,Z3874⟩,⟨(R u71 Z736 71),(R Z1763 u106 106),(R u57 Z2925 57),Z4037⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z2218 u108 108),Z3206,(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1217,Z2537,Z3534,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1271 121),Z2642,Z3617⟩,⟨Z452,Z1560,Z2815,Z3916⟩,⟨Z800,(R u101 Z1899 101),(R u121 Z2979 121),Z4071⟩,⟨(R Z1098 u30 30),(R u110 (R u101 Z2304 101) 110),Z3294,(R Z1098 u30 30)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1362 u28 28),(R u84 Z2680 84),Z3755⟩,⟨Z535,Z1594,Z2860,(R Z3947 u76 76)⟩,⟨Z882,(R u37 (R u7 Z1974 7) 37),(R u121 Z3041 121),(R Z4115 u106 106)⟩,⟨(R u7 Z1143 7),(R u110 (R Z2380 u106 106) 110),Z3326,(R u7 Z1143 7)⟩⟩,⟨⟨Z290,Z1494,Z2755,Z3833⟩,⟨(R u110 Z685 110),(R u37 (R u1 Z1678 1) 37),Z2896,(R Z4008 u106 106)⟩,⟨Z910,Z2086,(R u121 Z3143 121),Z4148⟩,⟨Z1186,Z2470,Z3428,Z1186⟩⟩,⟨⟨(R u71 Z366 71),Z1537,Z2790,Z3878⟩,⟨(R u71 Z746 71),Z1814,(R u121 Z2930 121),Z4042⟩,⟨(R u92 (R u84 Z1016 84) 92),Z2222,(R Z3233 u64 64),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1222,Z2557,Z3566,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1279 121),Z2647,Z3635⟩,⟨Z457,Z1568,Z2833,Z3924⟩,⟨(R u1 Z821 1),(R u37 Z1912 37),(R u60 (R u57 Z3001 57) 60),Z4080⟩,⟨Z1106,(R u101 Z2317 101),Z3304,Z1106⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1366 u28 28),(R u84 Z2689 84),Z3776⟩,⟨(R u44 Z550 44),Z1600,Z2872,(R (R Z3951 u76 76) u106 106)⟩,⟨(R u84 Z891 84),(R u101 (R u71 Z2000 71) 101),(R u57 Z3106 57),Z4129⟩,⟨(R u7 Z1149 7),Z2411,Z3333,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z305 7),Z1498,Z2766,Z3859⟩,⟨Z705,(R u101 (R u65 Z1704 65) 101),Z2909,Z4021⟩,⟨(R Z940 u20 20),(R Z2112 u106 106),Z3158,(R Z940 u20 20)⟩,⟨Z1202,(R u57 Z2497 57),Z3469,Z1202⟩⟩,⟨⟨(R u1 Z389 1),Z1543,Z2794,Z3882⟩,⟨Z761,Z1848,(R u121 Z2934 121),Z4046⟩,⟨Z1053,(R u60 (R u44 Z2229 44) 60),Z3239,Z1053⟩,⟨(R u84 Z1226 84),Z2588,Z3572,(R u84 Z1226 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1296,(R u60 Z2658 60),Z3691⟩,⟨Z472,Z1582,Z2841,Z3936⟩,⟨(R u65 Z854 65),(R u110 (R u101 Z1936 101) 110),(R u57 Z3012 57),Z4092⟩,⟨Z1125,(R u110 Z2359 110),(R Z3313 u124 124),Z1125⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u92 (R u84 Z1431 84) 92),(R u101 Z2729 101),Z3795⟩,⟨(R Z625 u5 5),(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2883 u64 64),(R Z3955 u76 76)⟩,⟨(R u84 Z901 84),Z2033,(R u57 Z3116 57),(R Z4134 u106 106)⟩,⟨(R u71 Z1169 71),Z2420,Z3375,(R u71 Z1169 71)⟩⟩,⟨⟨Z334,Z1529,Z2771,Z3864⟩,⟨(R u7 Z714 7),Z1734,(R u57 Z2920 57),Z4026⟩,⟨Z958,(R u44 Z2177 44),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),Z958⟩,⟨Z1210,(R u121 Z2523 121),Z3501,Z1210⟩⟩,⟨⟨(R u65 Z422 65),Z1547,Z2798,(R Z3896 u76 76)⟩,⟨Z774,(R Z1869 u108 108),(R u121 Z2938 121),Z4052⟩,⟨Z1067,(R u60 (R u44 Z2237 44) 60),Z3258,Z1067⟩,⟨(R u57 Z1242 57),Z2592,Z3589,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1251 57),Z2618,Z3614⟩,⟨Z443,Z1557,Z2808,Z3908⟩,⟨Z788,(R u101 Z1891 101),(R u121 Z2943 121),Z4067⟩,⟨Z1076,Z2276,Z3263,Z1076⟩⟩,⟨⟨(R u65 Z64 65),(R u92 Z1325 92),Z2676,Z3713⟩,⟨Z515,Z1590,Z2856,(R Z3944 u76 76)⟩,⟨Z871,(R u37 (R u7 Z1962 7) 37),(R u121 Z3038 121),Z4108⟩,⟨(R u7 Z1135 7),(R u110 Z2375 110),Z3321,(R u7 Z1135 7)⟩⟩,⟨⟨(R Z269 u5 5),(R Z1470 u30 30),(R u101 Z2745 101),Z3827⟩,⟨Z652,(R u37 (R u1 Z1666 1) 37),Z2888,(R Z3971 u106 106)⟩,⟨(R u84 Z906 84),Z2056,(R u121 Z3137 121),Z4140⟩,⟨Z1177,(R u110 Z2463 110),Z3388,Z1177⟩⟩,⟨⟨(R u7 Z343 7),Z1534,Z2784,Z3875⟩,⟨(R u71 Z739 71),Z1787,(R u57 Z2927 57),Z4038⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z2219 u108 108),Z3211,(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u84 Z1219 84),Z2541,Z3545,(R u84 Z1219 84)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1274 121),Z2644,Z3619⟩,⟨Z453,Z1562,Z2824,Z3920⟩,⟨Z804,(R u101 Z1901 101),(R u121 Z2981 121),Z4073⟩,⟨(R Z1100 u30 30),(R u110 (R u101 Z2307 101) 110),Z3298,(R Z1100 u30 30)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1363 u28 28),(R u84 Z2683 84),Z3756⟩,⟨Z538,Z1595,Z2863,(R Z3948 u76 76)⟩,⟨Z883,(R u101 (R u71 Z1988 71) 101),(R Z3050 u124 124),Z4118⟩,⟨(R u7 Z1145 7),Z2382,Z3327,(R u7 Z1145 7)⟩⟩,⟨⟨Z293,Z1495,Z2758,Z3837⟩,⟨(R u110 Z687 110),(R u101 (R u65 Z1692 65) 101),Z2906,Z4017⟩,⟨Z917,(R u121 Z2102 121),(R u121 Z3144 121),Z4152⟩,⟨Z1191,(R u110 Z2475 110),Z3439,Z1191⟩⟩,⟨⟨(R u71 Z368 71),Z1539,Z2791,Z3879⟩,⟨(R u71 Z748 71),Z1818,(R u121 Z2931 121),Z4043⟩,⟨(R u84 Z1019 84),(R u44 Z2225 44),(R Z3234 u64 64),(R u84 Z1019 84)⟩,⟨Z1223,(R Z2562 u58 58),Z3568,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1280 121),(R u60 Z2649 60),Z3645⟩,⟨Z458,Z1569,Z2834,Z3925⟩,⟨(R u1 Z823 1),(R u101 Z1932 101),(R u60 (R u57 Z3002 57) 60),(R Z4085 u106 106)⟩,⟨Z1121,(R u101 Z2320 101),Z3306,Z1121⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1393,(R u84 Z2692 84),Z3778⟩,⟨(R u44 Z553 44),Z1604,Z2875,(R Z3952 u76 76)⟩,⟨(R u84 Z892 84),Z2011,(R u57 Z3110 57),Z4131⟩,⟨(R u71 Z1163 71),Z2414,Z3336,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1499,Z2767,Z3860⟩,⟨(R u7 Z707 7),Z1712,Z2910,Z4022⟩,⟨(R u84 Z947 84),(R u44 Z2132 44),(R (R (R Z3179 u46 46) u58 58) u64 64),(R u84 Z947 84)⟩,⟨(R Z1203 u20 20),(R u57 Z2503 57),Z3471,(R Z1203 u20 20)⟩⟩,⟨⟨(R u1 Z392 1),Z1544,Z2795,Z3883⟩,⟨Z764,(R Z1865 u108 108),(R u121 Z2935 121),Z4048⟩,⟨Z1054,(R u60 (R u44 Z2231 44) 60),Z3245,Z1054⟩,⟨(R u84 Z1227 84),Z2589,Z3574,(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u60 Z2661 60),Z3696⟩,⟨Z483,Z1583,Z2843,(R Z3939 u76 76)⟩,⟨(R u65 Z856 65),(R u101 Z1937 101),(R u57 Z3014 57),Z4096⟩,⟨Z1126,(R u110 Z2365 110),(R Z3315 u124 124),Z1126⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R u92 (R Z1443 u76 76) 92) u124 124),(R u101 Z2732 101),Z3821⟩,⟨Z628,(R (R Z1631 u28 28) u64 64),(R Z2884 u64 64),(R Z3956 u76 76)⟩,⟨(R u84 Z902 84),Z2051,(R u57 Z3117 57),(R Z4135 u106 106)⟩,⟨(R u71 Z1171 71),Z2430,Z3382,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z336 7),Z1530,Z2773,Z3866⟩,⟨(R u7 Z720 7),Z1750,(R u57 Z2922 57),Z4028⟩,⟨Z969,Z2207,(R u110 Z3192 110),Z969⟩,⟨Z1212,(R u121 Z2525 121),Z3505,Z1212⟩⟩,⟨⟨(R u65 Z424 65),Z1553,Z2799,Z3902⟩,⟨Z775,(R u37 Z1875 37),(R u121 Z2939 121),Z4055⟩,⟨(R Z1070 u69 69),(R u60 (R u44 Z2239 44) 60),Z3259,(R Z1070 u69 69)⟩,⟨(R u57 Z1244 57),Z2593,Z3591,(R u57 Z1244 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1268 121),Z2639,Z3615⟩,⟨Z446,Z1558,Z2811,Z3910⟩,⟨Z794,(R u101 Z1892 101),(R u121 Z2945 121),Z4069⟩,⟨Z1077,(R u37 Z2287 37),Z3292,Z1077⟩⟩,⟨⟨(R u65 Z65 65),Z1339,(R u84 Z2677 84),Z3753⟩,⟨Z519,Z1591,Z2858,(R Z3945 u76 76)⟩,⟨Z873,(R u37 (R u7 Z1971 7) 37),(R u121 Z3039 121),Z4112⟩,⟨(R u7 Z1137 7),(R u110 (R Z2376 u106 106) 110),Z3322,(R u7 Z1137 7)⟩⟩,⟨⟨Z287,Z1475,Z2748,Z3829⟩,⟨Z653,(R u37 (R u1 Z1672 1) 37),Z2889,Z4000⟩,⟨Z907,Z2057,(R u121 Z3138 121),Z4142⟩,⟨Z1182,(R u110 Z2465 110),Z3390,Z1182⟩⟩,⟨⟨(R u7 Z344 7),Z1535,Z2786,Z3876⟩,⟨(R u71 Z742 71),Z1799,(R u57 Z2928 57),Z4040⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z2220 u108 108),Z3225,(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u84 Z1220 84),Z2545,Z3563,(R u84 Z1220 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1276 121),Z2645,Z3620⟩,⟨Z454,Z1563,Z2829,(R Z3921 u106 106)⟩,⟨(R u1 Z814 1),(R u101 (R Z1904 u69 69) 101),Z2999,Z4075⟩,⟨(R Z1102 u30 30),(R u110 (R u101 Z2310 101) 110),Z3299,(R Z1102 u30 30)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1364 u28 28),Z2685,Z3757⟩,⟨(R Z540 u76 76),Z1597,Z2866,(R Z3949 u76 76)⟩,⟨Z884,(R u101 (R u71 Z1997 71) 101),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z4121⟩,⟨(R u7 Z1146 7),Z2404,Z3328,(R u7 Z1146 7)⟩⟩,⟨⟨(R Z295 u69 69),Z1496,Z2762,Z3854⟩,⟨(R u110 Z688 110),(R u101 (R u65 Z1698 65) 101),Z2907,Z4018⟩,⟨Z935,(R u121 Z2106 121),(R u121 Z3149 121),Z4154⟩,⟨Z1196,(R Z2486 u108 108),Z3446,Z1196⟩⟩,⟨⟨(R u71 Z370 71),Z1540,Z2792,Z3880⟩,⟨(R u71 Z751 71),Z1830,(R u121 Z2932 121),Z4044⟩,⟨(R Z1046 u5 5),(R u60 (R u44 Z2226 44) 60),(R Z3235 u64 64),(R Z1046 u5 5)⟩,⟨Z1224,(R Z2563 u58 58),Z3569,Z1224⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1282,(R u60 Z2652 60),Z3663⟩,⟨Z459,Z1579,Z2836,Z3928⟩,⟨(R u65 Z843 65),(R u110 (R u101 Z1933 101) 110),(R u60 (R u57 Z3003 57) 60),(R Z4086 u106 106)⟩,⟨Z1123,(R u101 Z2322 101),Z3310,Z1123⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u92 (R u84 Z1422 84) 92),(R u37 Z2712 37),Z3780⟩,⟨(R u44 Z559 44),Z1606,(R Z2880 u64 64),(R Z3953 u76 76)⟩,⟨(R u84 Z894 84),Z2025,(R u57 Z3111 57),(R Z4132 u106 106)⟩,⟨(R u71 Z1165 71),Z2415,Z3337,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1527,Z2768,Z3861⟩,⟨(R u7 Z710 7),Z1724,Z2911,Z4024⟩,⟨(R u84 Z950 84),(R (R Z2142 u46 46) u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64),(R u84 Z950 84)⟩,⟨(R Z1205 u20 20),(R u121 Z2516 121),Z3488,(R Z1205 u20 20)⟩⟩,⟨⟨(R u1 Z398 1),Z1545,Z2796,Z3886⟩,⟨Z770,(R Z1866 u108 108),(R u121 Z2936 121),Z4049⟩,⟨Z1058,(R u60 (R u44 Z2233 44) 60),Z3256,Z1058⟩,⟨Z1228,Z2590,Z3575,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u60 Z2664 60),Z3706⟩,⟨Z493,Z1586,Z2847,(R Z3941 u76 76)⟩,⟨Z859,(R u101 Z1938 101),(R u57 Z3015 57),Z4100⟩,⟨Z1127,(R u110 Z2369 110),(R Z3316 u124 124),Z1127⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1447,(R u101 Z2736 101),Z3823⟩,⟨Z631,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2885 u64 64),(R Z3958 u76 76)⟩,⟨(R u84 Z903 84),Z2053,(R u57 Z3118 57),(R Z4136 u106 106)⟩,⟨(R u71 Z1172 71),Z2432,Z3384,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z337 7),Z1531,Z2780,Z3868⟩,⟨(R u7 Z723 7),Z1754,(R u57 Z2923 57),Z4035⟩,⟨(R u84 Z997 84),Z2211,(R u110 Z3198 110),(R u84 Z997 84)⟩,⟨(R u84 Z1213 84),(R u121 Z2529 121),Z3506,(R u84 Z1213 84)⟩⟩,⟨⟨(R u65 Z427 65),Z1554,Z2800,Z3904⟩,⟨Z777,(R u37 Z1876 37),(R u121 Z2940 121),(R Z4056 u106 106)⟩,⟨(R Z1072 u69 69),(R u60 (R u44 Z2240 44) 60),Z3260,(R Z1072 u69 69)⟩,⟨(R u57 Z1245 57),Z2594,Z3596,(R u57 Z1245 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459455 ok2459455)
