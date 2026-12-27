import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2432985 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125356540198966) (lf 57349) (lf 57349)) (lf 1333091880732508168) (lf 14832672917) (lf 3449251)) (node (node (lf 918828892453707908) (lf 136354877866086) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702697) (lf 12986944727638820388896) (lf 3227973)) (node (lf 18143619751945) (lf 17114325175) (lf 136905372803273) (lf 3539313)) (node (lf 10805813401) (lf 876621) (lf 62129856946225) (lf 92369177608216))) (node (node (node (lf 4630814725) (lf 13422362691) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034123400) (lf 53332287234073) (lf 3195157)) (node (lf 927837191354318982) (lf 3691405347) (lf 1876069) (lf 3342667)) (node (lf 1269787) (lf 12349472928) (lf 16040960235) (lf 3375485)) (node (lf 11476983971) (lf 14027432133) (lf 1007667) (lf 1409180))) (node (node (node (lf 1122439) (lf 136352864600136) (lf 1122439) (lf 1122439)) (lf 130304007577771) (lf 6510321755) (lf 3309863)) (node (lf 14027071633) (lf 104465954168998) (lf 1892455) (lf 3342687)) (node (lf 1302559) (lf 125907840311429) (lf 132507057823917) (lf 1277959)) (node (lf 125905692565637) (lf 1695943) (lf 136904768684216) (lf 12483625000))) (node (node (node (lf 110511187370117) (lf 15033172054) (lf 110511187370117) (lf 110511187370117)) (lf 16040468655) (lf 105785658223678075989245982) (lf 3506485)) (node (lf 30238247673875) (lf 12752216234) (lf 132506789404901) (lf 3408231)) (node (lf 14966579355) (lf 12101460473106039095364) (lf 110621361578709332567638062) (lf 1695879)) (node (lf 100616656707747) (lf 132505178579145) (lf 1720444884026638398) (lf 1409103)))) (node (node (node (node (lf 548883) (lf 139650191573046) (lf 548883) (lf 548883)) (lf 101716705222823) (lf 1540282755513507910) (lf 3178761)) (node (node (lf 385031) (lf 139654620758136) (lf 385031) (lf 385031)) (lf 97318390276241) (lf 1013431976714764496) (lf 3342663)) (node (lf 10330573015638421454856) (lf 105015911309471) (lf 9150666052579048063176) (lf 3506547)) (node (lf 15100813469) (lf 12175328519692063703106) (lf 1657386792661942320) (lf 10201096216))) (node (node (node (lf 13221568645) (lf 15301640259) (lf 13221568645) (lf 13221568645)) (lf 163834346455083) (lf 16711950553) (lf 3375385)) (node (lf 5435957257) (lf 169328146415636) (lf 1603340847750594628) (lf 3424599)) (node (lf 12483543195) (lf 1613893) (lf 1941613) (lf 3473789)) (node (lf 55528088969251) (lf 15906480325) (lf 25233924184) (lf 13423050824))) (node (node (node (lf 1122313) (lf 15033172047) (lf 1122313) (lf 1122313)) (lf 1062946280693907596) (lf 15101304989) (lf 3424553)) (node (lf 10109040946669330530323) (lf 104465886920854) (lf 1612349146651181126) (lf 3490145)) (node (lf 2080595991) (lf 56630687899719) (lf 1080994218402152620) (lf 1409031)) (node (lf 25841275035683) (lf 53331750395977) (lf 8523833451) (lf 13892911144))) (node (node (node (lf 110512261243017) (lf 16643981398) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 1843297) (lf 3424567)) (node (lf 47832447000599) (lf 104466155389082) (lf 136905372803303) (lf 3539303)) (node (lf 1318945) (lf 128107132035271) (lf 140203907735783) (lf 15033491552)) (node (lf 127005875314855) (lf 123709085524113) (lf 17114579134) (lf 15302230116)))) (node (node (node (node (lf 1335431) (lf 1695930) (lf 1335431) (lf 1335431)) (lf 128105521160357) (lf 1777753) (lf 3162383)) (node (lf 1187975) (lf 132503030833297) (lf 1013431976446263456) (lf 3457353)) (node (lf 101715094462601) (lf 140200551833775) (lf 9150666052579047833768) (lf 3408249)) (node (lf 15100813457) (lf 15705161932) (lf 132506789224625) (lf 10201251864))) (node (node (node (lf 11074183301) (lf 17046683715) (lf 11074183301) (lf 11074183301)) (lf 102815948431523) (lf 16711884953) (lf 3490073)) (node (lf 9731940489) (lf 34638307581975) (lf 130307766132933) (lf 3490139)) (node (lf 86322065875085) (lf 11953940561512599404548) (lf 7584194661) (lf 3383707)) (node (lf 55528088969221) (lf 15906480269) (lf 25233924184) (lf 15033663584))) (node (node (node (lf 40134925950981) (lf 15435874383) (lf 40134925950981) (lf 40134925950981)) (lf 3288719399) (lf 69825498701915) (lf 3178801)) (node (lf 1243006692703223812) (lf 101717107875993) (lf 13208364209366475784230) (lf 3342691)) (node (lf 6375858207) (lf 113263121064070) (lf 62129856929895) (lf 1523719)) (node (lf 56628003282983) (lf 62128917192777) (lf 893021) (lf 126455112319016))) (node (node (node (lf 86321394720901) (lf 131956428636256) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 53332690018385) (lf 3211583)) (node (lf 100615985504407) (lf 1432179319744348190) (lf 136904835915945) (lf 3285391)) (node (lf 1297089471455674384) (lf 7969930299079227113608) (lf 131407411994799) (lf 15436144742)) (node (lf 8486285992611741450374) (lf 8265082710607389065360) (lf 3187075) (lf 17047060606)))) (node (node (node (node (lf 2483101701) (lf 15436562534) (lf 2483101701) (lf 2483101701)) (lf 6789194545579406164104) (lf 66526426882121) (lf 3293455)) (node (lf 1433735) (lf 16174686353) (lf 6778806307) (lf 3195211)) (node (lf 7969822190145161576596) (lf 12752191664) (lf 7315742819) (lf 3506553)) (node (lf 6644097059) (lf 7315529805) (lf 1085498367919390896) (lf 131951596797976))) (node (node (node (lf 73735) (lf 123158724870216) (lf 73735) (lf 73735)) (lf 129205167022243) (lf 1117015867454455960) (lf 3178785)) (node (lf 10805715081) (lf 1396149973036613654) (lf 1062977070777794724) (lf 3244383)) (node (lf 990879889489084564) (lf 13490495621) (lf 132507057873125) (lf 3506559)) (node (lf 125905692565667) (lf 647239) (lf 16712007864) (lf 16644276344))) (node (node (node (lf 40134926082057) (lf 16643981391) (lf 40134926082057) (lf 40134926082057)) (lf 7449468967) (lf 69825364451415) (lf 3326257)) (node (lf 10537312389) (lf 16711622825) (lf 1071984270166769830) (lf 3457381)) (node (lf 12819112095) (lf 48933166964805) (lf 69826572574767) (lf 13422362631)) (node (lf 88858040197222780681601030) (lf 101553310987325458780586000) (lf 69826438225983) (lf 12215222326))) (node (node (node (lf 112711552835717) (lf 131956697071716) (lf 112711552835717) (lf 112711552835717)) (lf 1369155862660497424) (lf 12986944728738600517712) (lf 3350935)) (node (lf 18143619768341) (lf 12819325087) (lf 132506789388457) (lf 3408241)) (node (lf 10805829785) (lf 8560262142083443753096) (lf 9372026984762365821102) (lf 16644104312)) (node (lf 26940786663433) (lf 1810629) (lf 3285391) (lf 12214460470))))) (node (node (node (node (node (lf 286725) (lf 126456051843126) (lf 286725) (lf 286725)) (lf 1333091880732491784) (lf 120960776175764) (lf 3482023)) (node (node (lf 139271) (lf 139653412798566) (lf 139271) (lf 139271)) (lf 132503030849705) (lf 123710025212113) (lf 3211591)) (node (lf 48929945329673) (lf 17114325167) (lf 136905372803241) (lf 3359091)) (node (lf 123705863938201) (lf 745551) (lf 62129722499121) (lf 11543969816))) (node (node (node (lf 9463472261) (lf 1695811) (lf 9463472261) (lf 9463472261)) (lf 8560118009301034107016) (lf 66526963769369) (lf 3211543)) (node (lf 1187857) (lf 3691405331) (lf 59930162520133) (lf 3178833)) (node (lf 155033153003538) (lf 565315) (lf 15906726059) (lf 3391869)) (node (lf 93469629776035) (lf 14832771277) (lf 811059) (lf 12215091254))) (node (node (node (lf 1237127) (lf 139651399532616) (lf 1237127) (lf 1237127)) (lf 130303739125925) (lf 6510321741) (lf 3326247)) (node (lf 14027202705) (lf 104465954168982) (lf 61029808365639) (lf 3375457)) (node (lf 2214846487) (lf 15369543813) (lf 132507057627309) (lf 1278087)) (node (lf 1026913085091496068) (lf 1827023) (lf 1040507) (lf 11274838056))) (node (node (node (lf 92919001391241) (lf 15301640278) (lf 92919001391241) (lf 92919001391241)) (lf 11745452199) (lf 140202833862815) (lf 3522869)) (node (lf 47830433718291) (lf 12752216218) (lf 136904835916005) (lf 3424615)) (node (lf 12819095703) (lf 12101460469257547055112) (lf 110621361574202983892762670) (lf 704519)) (node (lf 127004935774371) (lf 132506252353741) (lf 140203773386943) (lf 1695916)))) (node (node (node (node (lf 9518817198302440767492) (lf 1523779) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716168335497) (lf 1540282755513507862) (lf 3211529)) (node (lf 647199) (lf 132503030833321) (lf 8302034753247350751392) (lf 3375433)) (node (lf 10330573015638421438472) (lf 140200551866551) (lf 9150666052579048063144) (lf 3539315)) (node (lf 10805780625) (lf 1695949) (lf 1657386792527724592) (lf 109961363914776))) (node (node (node (lf 10000375941) (lf 15435874371) (lf 10000375941) (lf 10000375941)) (lf 96218878664867) (lf 15101272217) (lf 3408153)) (node (lf 3288604689) (lf 1499191) (lf 1603340847750594596) (lf 3473751)) (node (lf 88521223397525) (lf 55530505183301) (lf 62129722712165) (lf 3506557)) (node (lf 6778298403) (lf 13758931085) (lf 3080313) (lf 1278031))) (node (node (node (lf 22541129293829) (lf 15034081376) (lf 22541129293829) (lf 22541129293829)) (lf 1062944631225090188) (lf 14832738461) (lf 3457321)) (node (lf 1220629) (lf 12416639145) (lf 1612349146651181094) (lf 3514795)) (node (lf 6375596059) (lf 98530627489893313900199942) (lf 1067481769849749676) (lf 1409159)) (node (lf 30239321546787) (lf 62127843418185) (lf 8523833435) (lf 11274993704))) (node (node (node (lf 6198790635083801870468) (lf 17046683734) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040452263) (lf 53332690051161) (lf 3473719)) (node (lf 47832446984211) (lf 1564735) (lf 132506789404873) (lf 3359083)) (node (lf 53328528793625) (lf 128107132035269) (lf 132507192058031) (lf 15301640199)) (node (lf 127005875298467) (lf 132505178546321) (lf 140203706269886) (lf 15436447846)))) (node (node (node (node (lf 10872733828) (lf 1523798) (lf 10872733828) (lf 10872733828)) (lf 128105521225897) (lf 53332287348809) (lf 3211535)) (node (lf 1302673) (lf 11879653521) (lf 1013430876934635680) (lf 3490121)) (node (lf 88520954912905) (lf 12819308721) (lf 9150666052578913616040) (lf 3424633)) (node (lf 8264866511433774596240) (lf 1679437) (lf 1085498367919587536) (lf 123155503644696))) (node (node (node (lf 13221798021) (lf 13422420040) (lf 13221798021) (lf 13221798021)) (lf 129204227498147) (lf 136904298930377) (lf 3522841)) (node (lf 10805715085) (lf 1396149973036711974) (lf 130307766132901) (lf 3195229)) (node (lf 121506572230797) (lf 13758963909) (lf 7584194637) (lf 3408255)) (node (lf 6778298373) (lf 8707854109071898083468) (lf 25233924184) (lf 15302099044))) (node (node (node (lf 22541666230281) (lf 15436734566) (lf 22541666230281) (lf 22541666230281)) (lf 4228259887) (lf 69825498701911) (lf 3211569)) (node (lf 86321931657349) (lf 136901614297257) (lf 131407277777063) (lf 3375461)) (node (lf 86441664369572614550798358) (lf 126457663250566) (lf 69826572574827) (lf 1523847)) (node (lf 56628540153895) (lf 53331750363153) (lf 208915397443676) (lf 131952670539816))) (node (node (node (lf 95117487743109) (lf 136354475212896) (lf 95117487743109) (lf 95117487743109)) (lf 62125695688745) (lf 53332689952801) (lf 3244351)) (node (lf 86871620378758) (lf 1432213954964602910) (lf 128108608430249) (lf 3309935)) (node (lf 88521357631641) (lf 8560226109437932765320) (lf 140203773485231) (lf 16107044871)) (node (lf 8486322024707295297670) (lf 8855378520966094717072) (lf 3195139) (lf 12483739702)))) (node (node (node (node (lf 4630585349) (lf 16107651184) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123428) (lf 48934106505241) (lf 3326223)) (node (lf 1433759) (lf 450611) (lf 7181492323) (lf 3244363)) (node (lf 7969822186296669536392) (lf 12752191648) (lf 7449960547) (lf 3539321)) (node (lf 87650737709102135901454371) (lf 6241755205) (lf 1085498367650955440) (lf 136349643374616))) (node (node (node (lf 188423) (lf 125357748158536) (lf 188423) (lf 188423)) (lf 1053937981860438178) (lf 6376104027) (lf 3359011)) (node (lf 11879456905) (lf 105015777091735) (lf 127558718357668) (lf 3277151)) (node (lf 990879889489084556) (lf 125907571875973) (lf 132507057873069) (lf 3539327)) (node (lf 95119098552453) (lf 778319) (lf 16711876792) (lf 17046929534))) (node (node (node (lf 79791760533807327459983364) (lf 16644694136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449600047) (lf 69825364418591) (lf 3375413)) (node (lf 85772108734596) (lf 16711622809) (lf 127558852591782) (lf 3506533)) (node (lf 14966595743) (lf 40136939708425) (lf 69826438324327) (lf 13422878792)) (node (lf 88859811084653856798556166) (lf 101553901283135817486237712) (lf 1720444884832075870) (lf 1523884))) (node (node (node (lf 112711552966797) (lf 136354743648356) (lf 112711552966797) (lf 112711552966797)) (lf 97318524526761) (lf 12986944728738600517664) (lf 3547567)) (node (lf 13745439023113) (lf 17114325179) (lf 136904835899593) (lf 3441009)) (node (lf 123705863954585) (lf 647245) (lf 9372022478413690945710) (lf 17046683655)) (node (lf 10920688686960707141640) (lf 1613973) (lf 3326211) (lf 13893025846))))) (node (node (node (node (node (lf 548869) (lf 131953610063926) (lf 548869) (lf 548869)) (lf 92919941079177) (lf 52232775720983) (lf 3547567)) (node (node (lf 647185) (lf 136355548954736) (lf 647185) (lf 647185)) (lf 16174686383) (lf 123710025179297) (lf 3227975)) (node (lf 10330573015638421454868) (lf 17114325151) (lf 132506789159081) (lf 3391859)) (node (lf 10805813393) (lf 876623) (lf 1657386792662171728) (lf 100065759117336))) (node (node (node (lf 10000343173) (lf 704579) (lf 10000343173) (lf 10000343173)) (lf 1400875) (lf 66526426767385) (lf 3277079)) (node (lf 2214731785) (lf 417829) (lf 59930162520101) (lf 3342673)) (node (lf 102815008792731) (lf 581699) (lf 16040943787) (lf 3416479)) (node (lf 1351717) (lf 15906513101) (lf 203417839222834) (lf 1523868))) (node (node (node (lf 1368199) (lf 704591) (lf 1368199) (lf 1368199)) (lf 792728653582860428) (lf 1567305453124927564) (lf 3375401)) (node (lf 7674638256168252833928) (lf 101167352037526) (lf 61029808365607) (lf 3408225)) (node (lf 4228128799) (lf 1026932878649892996) (lf 130307497500845) (lf 11274616839)) (node (lf 1026915284114751620) (lf 1958095) (lf 1007723) (lf 109962437656616))) (node (node (node (lf 110511187435657) (lf 15435874390) (lf 110511187435657) (lf 110511187435657)) (lf 12819226795) (lf 123160269275294) (lf 3359031)) (node (lf 30238650343447) (lf 104466155389082) (lf 128108608659657) (lf 3457383)) (node (lf 14966579351) (lf 12101460473106039095304) (lf 132507192090855) (lf 1106006)) (node (lf 100617059377319) (lf 132505178579089) (lf 17114710238) (lf 1409110)))) (node (node (node (node (lf 1106053) (lf 13423296584) (lf 1106053) (lf 1106053)) (lf 128105521160359) (lf 1540279456911376406) (lf 3227913)) (node (lf 647215) (lf 11879686289) (lf 1013431976714764448) (lf 3408201)) (node (lf 88520954929289) (lf 140200551866543) (lf 8855486620552901755048) (lf 3252619)) (node (lf 123705863905425) (lf 1925325) (lf 132507192107241) (lf 10201194520))) (node (node (node (lf 11074117765) (lf 16107044931) (lf 11074117765) (lf 11074117765)) (lf 102816082665643) (lf 16711885001) (lf 3424537)) (node (lf 5436088337) (lf 34638307680279) (lf 1603336999258325028) (lf 3490135)) (node (lf 88521223397517) (lf 55530236715013) (lf 7584194667) (lf 3539325)) (node (lf 2751766533) (lf 15906611405) (lf 25233924184) (lf 1695900))) (node (node (node (lf 22541666164741) (lf 15301640271) (lf 22541666164741) (lf 22541666164741)) (lf 1062946280693858444) (lf 1826911) (lf 3522857)) (node (lf 1677893651) (lf 12416639129) (lf 1612345298024710182) (lf 3539297)) (node (lf 4228112407) (lf 98531217785703672605851654) (lf 1080994217999302828) (lf 12214255623)) (node (lf 56627600613411) (lf 62128917192781) (lf 1007725) (lf 123156577386536))) (node (node (node (lf 7379382255801213173892) (lf 125359358771296) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040583343) (lf 53332690051153) (lf 3506487)) (node (lf 47832447049751) (lf 69823216672815) (lf 132506789404841) (lf 3309933)) (node (lf 53328528744465) (lf 114912455598217) (lf 140203907735727) (lf 15301927012)) (node (lf 127005875364007) (lf 132506252353681) (lf 140203706269886) (lf 16107536496)))) (node (node (node (node (lf 1089541) (lf 15033909344) (lf 1089541) (lf 1089541)) (lf 128104984289417) (lf 66526963769431) (lf 3244303)) (node (lf 1433745) (lf 16174686377) (lf 6913040483) (lf 3539273)) (node (lf 6789122479188201341064) (lf 12819308705) (lf 1925227) (lf 3449251)) (node (lf 1335331) (lf 5436448837) (lf 1085498367919587504) (lf 125354526933016))) (node (node (node (lf 7231862348606289805445) (lf 13893173320) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129205167038635) (lf 123709622395033) (lf 3244315)) (node (lf 11879456909) (lf 1396149973036711958) (lf 129757943210180) (lf 3277149)) (node (lf 720662262378037388) (lf 125907840344261) (lf 7315693645) (lf 3441023)) (node (lf 95119098552483) (lf 1695823) (lf 136904835801273) (lf 15436316774))) (node (node (node (lf 40133852274697) (lf 16107044943) (lf 40133852274697) (lf 40133852274697)) (lf 7449485359) (lf 53332690001951) (lf 3244337)) (node (lf 10537345173) (lf 136901614297241) (lf 130857454854342) (lf 3391845)) (node (lf 10805829787) (lf 1646665) (lf 69826572574823) (lf 548871)) (node (lf 56628540137507) (lf 62127843385361) (lf 2089087) (lf 136350717116456))) (node (node (node (lf 95118293082253) (lf 139653010145376) (lf 95118293082253) (lf 95118293082253)) (lf 62125695639569) (lf 53332555800657) (lf 3277119)) (node (lf 100066162565254) (lf 12819325111) (lf 136905372803301) (lf 3342703)) (node (lf 10805829789) (lf 8560262138234951729288) (lf 140203773452463) (lf 16107233392)) (node (lf 1384489) (lf 8855446076609906966672) (lf 3227907) (lf 12214362166)))) (node (node (node (node (lf 2483200005) (lf 16644522104) (lf 2483200005) (lf 2483200005)) (lf 8560081976655523119240) (lf 66526426882073) (lf 3358995)) (node (lf 1695903) (lf 417827) (lf 6913024035) (lf 3260747)) (node (lf 7969822190145161576584) (lf 12752126112) (lf 8255299691) (lf 3187075)) (node (lf 11208532131) (lf 7315497029) (lf 1085497268139327664) (lf 139648178307096))) (node (node (node (lf 319495) (lf 126457259802696) (lf 319495) (lf 319495)) (lf 97318390292645) (lf 12765696389844770185242) (lf 3211559)) (node (lf 14026940553) (lf 105015642742935) (lf 129757741613220) (lf 3293535)) (node (lf 990878240020267148) (lf 15369609413) (lf 130307900350637) (lf 10200743943)) (node (lf 125905692598437) (lf 909391) (lf 136904768684216) (lf 11544100904))) (node (node (node (lf 79791760605864921497911300) (lf 17046683727) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879702695) (lf 105784551419033653416149022) (lf 3391797)) (node (lf 1237015) (lf 1116994424628641944) (lf 1071984270166769830) (lf 3539301)) (node (lf 10671579287) (lf 44535120453641) (lf 69826438291503) (lf 1695751)) (node (lf 88859811120685952352403462) (lf 101553901350691461298487312) (lf 1720444884832075838) (lf 1409091))) (node (node (node (lf 918820095555379332) (lf 139653278580836) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879702701) (lf 12986944728738600452128) (lf 3178821)) (node (lf 18143619768329) (lf 12819292335) (lf 136904835899561) (lf 3457393)) (node (lf 15100813471) (lf 630851) (lf 1974385) (lf 17046757502)) (node (lf 1333091880732508196) (lf 14832836805) (lf 3350935) (lf 12214517814))))) (node (node (node (node (node (lf 286739) (lf 136351656640566) (lf 286739) (lf 286739)) (lf 128104447402149) (lf 52232641372183) (lf 3383707)) (node (node (lf 253959) (lf 139654083887216) (lf 253959) (lf 253959)) (lf 11879686313) (lf 123710025113761) (lf 3293511)) (node (lf 10330573011789929414664) (lf 105015911309487) (lf 136904835670185) (lf 3424627)) (node (lf 123705863938193) (lf 745539) (lf 1657386792662171696) (lf 12483493912))) (node (node (node (lf 11074084997) (lf 15033172035) (lf 11074084997) (lf 11074084997)) (lf 163830319898658) (lf 15101272265) (lf 3326231)) (node (lf 3288473609) (lf 303125) (lf 59930162274341) (lf 3359063)) (node (lf 10604478619) (lf 811075) (lf 130857723322538) (lf 3441021)) (node (lf 2751766563) (lf 14027432077) (lf 2039929) (lf 1278019))) (node (node (node (lf 1630343) (lf 1695830) (lf 1630343) (lf 1630343)) (lf 1062946280693907620) (lf 15101305037) (lf 3408169)) (node (lf 1543675923) (lf 855785096552431766) (lf 61029808136231) (lf 3440993)) (node (lf 6375612447) (lf 1630279) (lf 1080994218402152652) (lf 11275395112)) (node (lf 1368103) (lf 1712209) (lf 1007707) (lf 11274936360))) (node (node (node (lf 110512261177481) (lf 16107044950) (lf 110512261177481) (lf 110512261177481)) (lf 16040452267) (lf 139652943691934) (lf 3408183)) (node (lf 47830836387863) (lf 12550750362) (lf 128108608659625) (lf 3506535)) (node (lf 8191210140627843104918) (lf 12101460473106039078920) (lf 140203907735787) (lf 15033171975)) (node (lf 127005338443943) (lf 132506252353737) (lf 17114710206) (lf 15033794656)))) (node (node (node (node (lf 1335429) (lf 1523791) (lf 1335429) (lf 1335429)) (lf 128104984289445) (lf 12617996333166656798742) (lf 3326217)) (node (lf 9961593105864873607174) (lf 16174686381) (lf 1013431976714698912) (lf 3424585)) (node (lf 119307817394327) (lf 140200551866527) (lf 9150634525732254580904) (lf 3375481)) (node (lf 15100813465) (lf 1925327) (lf 132507057856689) (lf 13892780056))) (node (node (node (lf 13221601413) (lf 16643981379) (lf 13221601413) (lf 13221601413)) (lf 129204361732267) (lf 14564270233) (lf 3473689)) (node (lf 5436219409) (lf 30239992635415) (lf 1603340847750348836) (lf 3539287)) (node (lf 121506840682651) (lf 11953832472922519257092) (lf 7315742821) (lf 3359103)) (node (lf 6778331173) (lf 14832738445) (lf 25233924184) (lf 1278038))) (node (node (node (lf 40133852209157) (lf 15302516836) (lf 40133852209157) (lf 40133852209157)) (lf 1433647) (lf 53332690034775) (lf 3195179)) (node (lf 1677893637) (lf 16711622839) (lf 1612349146650951718) (lf 3195235)) (node (lf 6375596055) (lf 98531217821735768159698950) (lf 1957999) (lf 12214919222)) (node (lf 30239724216359) (lf 53331750395921) (lf 1007709) (lf 125355600674856))) (node (node (node (lf 7379454317793297612932) (lf 126458870415456) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8781505959783715651750) (lf 53332690051105) (lf 3522871)) (node (lf 84023517438318590189256710) (lf 69823216672799) (lf 136904835915977) (lf 3211631)) (node (lf 1297054836638023696) (lf 8560262142083443769540) (lf 140203773485287) (lf 15435874311)) (node (lf 6715398561535624495238) (lf 8855446076609906966728) (lf 3162371) (lf 16644407416)))) (node (node (node (node (lf 1409359877) (lf 15302344804) (lf 1409359877) (lf 1409359877)) (lf 128105521160329) (lf 53332287348761) (lf 3260687)) (node (lf 1302663) (lf 132503030800529) (lf 7181475939) (lf 3162443)) (node (lf 7969714099905612644488) (lf 104465954111648) (lf 7449976939) (lf 3473785)) (node (lf 2617548835) (lf 6241787981) (lf 8892402629997261095088) (lf 126454038577176))) (node (node (node (lf 1105927) (lf 13422477384) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 136904298930329) (lf 3522847)) (node (lf 14026940557) (lf 1396146124410372118) (lf 129757943210148) (lf 3211615)) (node (lf 8117288054694580748428) (lf 15369576645) (lf 13429734148749317144652) (lf 3473791)) (node (lf 125905424130211) (lf 663631) (lf 16712007896) (lf 16107405424))) (node (node (node (lf 40134926016521) (lf 16107823216) (lf 40134926016521) (lf 40134926016521)) (lf 4228243495) (lf 69825498701855) (lf 3309873)) (node (lf 10268876933) (lf 12416524441) (lf 130857454854310) (lf 3424613)) (node (lf 10805829783) (lf 44535120453701) (lf 62129856897071) (lf 1105987)) (node (lf 56628540203047) (lf 62128917192721) (lf 69827243663423) (lf 139649252048936))) (node (node (node (lf 95118293049477) (lf 126459138850916) (lf 95118293049477) (lf 95118293049477)) (lf 1369121227842846736) (lf 53332555735073) (lf 3309887)) (node (lf 1253401) (lf 12819325103) (lf 132506789388489) (lf 3375473)) (node (lf 123705863954589) (lf 8560262142083443769480) (lf 8855513644349823500462) (lf 16643981319)) (node (lf 22542605918217) (lf 1777861) (lf 3252619) (lf 109963377180726)))) (node (node (node (node (lf 4630683653) (lf 17047175294) (lf 4630683653) (lf 4630683653)) (lf 8560118005452542083208) (lf 66526963769417) (lf 3178773)) (node (lf 1695919) (lf 417811) (lf 106993846205060452603936802) (lf 3293515)) (node (lf 7969822190145161560200) (lf 104465954111648) (lf 109412288176133265261609002) (lf 3219847)) (node (lf 11476967587) (lf 7315628109) (lf 1007715) (lf 11275567144))) (node (node (node (lf 581639) (lf 131954818023496) (lf 581639) (lf 581639)) (lf 97318390292621) (lf 1810525) (lf 3227943)) (node (lf 11879587985) (lf 855785096552431766) (lf 1062977070777794724) (lf 3318163)) (node (lf 990879889489035404) (lf 13758931077) (lf 132507057823949) (lf 10201653272)) (node (lf 125905424130181) (lf 1712335) (lf 136904768684216) (lf 100066832859176))) (node (node (node (lf 92918464454789) (lf 17047347326) (lf 92918464454789) (lf 92918464454789)) (lf 12819243183) (lf 105785658228184424664121374) (lf 3473717)) (node (lf 17044108140563) (lf 105015911211163) (lf 130857387475110) (lf 3359079)) (node (lf 12819095707) (lf 48933166948361) (lf 110620845065368920025317422) (lf 1105999)) (node (lf 96218610196643) (lf 123709085556937) (lf 1720444884831944766) (lf 13423181896))) (node (node (node (lf 918828891648401540) (lf 131956831289446) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030849709) (lf 12986944728738332016672) (lf 3195205)) (node (lf 48929945346057) (lf 12819292319) (lf 128108474212521) (lf 3482023)) (node (lf 88521223381137) (lf 745549) (lf 62129856946257) (lf 10470227992)) (node (lf 1333088032240467976) (lf 14832836757) (lf 3416479) (lf 123157516910646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x222e20a84230f21 0x223643084191071 0x223420a841f106d 0x75c2ab84ca911b) (w 0x3a420b840c911f 0x224e2d182b29123 0x88244ac1d30996 0xc7244bc4ed03d2)) (q (w 0x5dc05048998312 0xb7c1244177830e 0x184438e8650830f 0x2276392865c9137) (w 0x1c8c44fc7250e21 0x2c2fe85fa9143 0x17d4386869a8bf7 0x1b62451c00b0712))) (q (q (w 0x229e32f88a58dfe 0x17d600585f70be9 0x23c2f9871f0c25 0x140c2dc45f78016) (w 0x22ae39886649153 0x1b4c456c7310dbd 0x22c6455870e915f 0xb54459c4310b75)) (q (w 0x22d6392872285ab 0x169245bc3010bd1 0x22a2382c5ff0e0a 0x181438d48b985b2) (w 0x16aa45dc6630b5e 0x199430388bd8e1e 0x5f40c880a0917f 0x230e147831c9183)))) (q (q (q (w 0x17a2462c1a103e5 0x1d406248c785f6 0x17fc38885aa9193 0x186a465c65d0bff) (w 0x1a242fec08f0bfa 0x233603a824c8c37 0x233e26585a3056d 0x1822468c12505c5)) (q (w 0x23c02e86110e3a 0x234e02481088c13 0x1c0e30387030b49 0x18aa46ac2db0b71) (w 0x1976083865d0e4a 0x198a46bc41d106d 0x74c26546638c0a 0x1cd438a86a891b3))) (q (q (w 0x19a638a86688d53 0x114c23d48db8e6a 0x181c353840a91bb 0x22b4387460788a6) (w 0x238638a871291bf 0x1b4c397c7310e5d 0x23961a184bc91c7 0x1b8a337c6050cdd)) (q (w 0x1cbc37b46e38e2a 0x1c8c39286c491cf 0x1b2636586c891d3 0x16da475c4e30b71) (w 0xfdc25d48ed89ea 0xb140b180f291df 0x1c7c34c41638582 0x23c604783890c26))))) (q (q (q (q (w 0x199633287310c51 0x49a479c7310ded 0x22ac32248f582c2 0x16da47cc2b711ef) (w 0xa5411048fb89c6 0x23fe27f84b491fb 0x1b5a480c7530025 0xcdc25a46d78e2a)) (q (w 0x10b428385c09207 0x241e19b84ba920b 0x1c7c327490989fe 0x1d2e3a580128c9f) (w 0x242e14382950fd9 0x16b2486c7790025 0x14841c8490f882a 0x17fe2ff86d49223))) (q (q (w 0x244e24086010d8d 0xb8a48ac53b0721 0x1c9436a491785f6 0x28248cc6f90e4b) (w 0x227c36a491b8502 0xefc1e083768dab 0x247e301865e923b 0x248614081e50441)) (q (w 0xb12491c2fd057d 0x56405042c583c2 0x794491492584be 0x249e17c80a09247) (w 0x472494c3010bcd 0x12b2495c18f086e 0xa6c154492d892a 0xa6c46582a8925f)))) (q (q (q (w 0xdd419983f49197 0x77c10e493186ee 0x16f20efc1b504f6 0x1bfc3944933885a) (w 0x24de18082c2926b 0x1c5a49cc5ff1259 0x794050493b8c06 0x24fe17a82c2927b)) (q (w 0x250628382d91265 0x88a36fc8f30dbd 0x282479c221033a 0x1c824a1c303060a) (w 0xf7c24949458e5e 0x252619b8402928f 0x252e21780d5022d 0x249a4a6c4530bbd))) (q (q (w 0x60c08b492785ee 0x253e0da82188307 0x2546186830f0141 0xb820b3c12502cd) (w 0x1a641c44953860e 0x255e2aa858492ab 0xb8a4a9c22d12a5 0x254c05081250612)) (q (w 0x180438985ac8613 0x253e143894e8c03 0x25662b682830b35 0x177a4adc1af10f5) (w 0x2a41b0495d8b42 0x99c170495f86c6 0x2586290857904da 0x258e1a984f306a1)))))) (q (q (q (q (q (w 0x17824b2c4950955 0xe224b3c55508a6 0x2822f8c5f10d2e 0x179a34bc0bf04c2) (w 0xa1405049698606 0x14e425a496b8532 0xa0e14180a092db 0x17aa4b7c0f10141)) (q (w 0x166c4b5830508c6 0xd0c25d49718ad2 0x13944834973837e 0x17bc38e861e92eb) (w 0x28230fc00b01a2 0x19d24bbc15b017e 0xc7a4bcc6170de2 0xbd4171497b85ae))) (q (q (w 0x1a9e39886a692fb 0x7fa4bfc4f50b71 0x74c0fe498183a6 0xec01e82b69307) (w 0x261e20f85ae930b 0x16ca4c4c1d30565 0xf441b2498b884a 0x18c63658630931b)) (q (w 0x263e2d981050e32 0x1a724c8c07b0499 0x1ad42fcc3890bf2 0x1ad619e84bc8d3b) (w 0x16724c9c1e10581 0x43410c49958a0a 0x265e03d813e821b 0x42a4ccc1a50551)))) (q (q (q (w 0x13ec2db499b80b2 0x267e3928646933b 0x120234dc69b0711 0x138425b49a187a2) (w 0x26961d584bc9347 0x2592324c7150c91 0x7a416049a78daa 0x26ae45885ae9353)) (q (w 0x192a301c6030c95 0x26b62d9893b9276 0x13bc2db49af83fa 0x26ce0b081289363) (w 0x13224dac2db1165 0x26e61a489b7892a 0x18ca309c613011d 0x1c5431646058c0a))) (q (q (w 0x18ce21089a08c5b 0x174c36cc9350db1 0x9dc44d808e926b 0xa3413e80a09137) (w 0x26ee1a484cc9343 0xad24dec185124d 0x7840b149bf81d2 0x7860e3820082c7)) (q (w 0x24ba325c91f0c95 0x3842fb491f835e 0x18e40b849c181ca 0x5c604786110e3a) (w 0x16fa0f0c04903c1 0x228a4e1c5010866 0x1c4a4e2c49b093a 0x16b2489c5b31226))))) (q (q (q (q (w 0xd92391c723113e 0xa6c15b489f87a6 0x272616c85c0938f 0x12544c1899f0955) (w 0x272e0d78202933f 0x1912350c6a10711 0xa1c18c49cd915a 0x94089806a939f)) (q (w 0xb2c49141138172 0x2746353868a9247 0x15a426a49d38812 0x1836386860c93ab) (w 0x1c4e38987150df5 0x1a024ebc0690441 0x17bc00546818e1a 0x5fc09f45ef8e3a))) (q (q (w 0x170c2ef49d980ea 0x2776227840893b7 0x9124efc2310345 0x8ea4f0c1b50462) (w 0x1d4c05049e38a4a 0x279e14a831e93cb 0x7fa4f4c4f70969 0xf442c549eb8092)) (q (w 0xf141df859a93db 0x27c603180c493df 0x10344f9c6a70e1d 0xa4c48d49f58b52) (w 0x27de17589889237 0x2824fcc2f50f81 0x24424fdc2ff05fa 0x24462cd859d075a)))) (q (q (q (w 0xb0c16080f11279 0xf141e084dc927b 0x12e60de84b893fb 0x192e154864b03f9) (w 0xc724ffc2d70641 0x15a42cd4a0182d2 0xbec18e4a0389d6 0x281e175831c940b)) (q (w 0x276c3be8927103d 0x150c2cc4a0985d6 0x23261f588c89417 0x205440f84531025) (w 0x283e14d8988941b 0xc5a508c1af0fd1 0x1bc430b4a1385ba 0x1bc64bc808e8c2f))) (q (q (w 0x9cc13a897985e6 0xf0c1df8490942b 0x12e62a084b8942f 0x5bc308871d0c71) (w 0x153c26f416f811e 0x11e41ab84088c73 0x286e2b485949433 0x234617d88d112d5)) (q (w 0x287622d845911e1 0x17aa50fc2dd0641 0x23445024a2185f6 0x288e29085e691a3) (w 0x170c2d588a10ba5 0x289611a82e09143 0xafa4f2c81113c9 0x922513c043008a))))))) (q (q (q (q (q (q (w 0x202514c3ad075e 0x27c408f83af0056 0x694497402b80c6 0x1c3a516c0cb1457) (w 0x1c7c3774a2f8e5e 0x1a661c4855f0d32 0x2322518c2330345 0x8c417048c980ca)) (q (w 0x28d60e382b69467 0x9fe148827f0141 0x174a51bc5a30551 0x28e62e187238e46) (w 0x17b2492c0bf1249 0x8cc1234a3b889a 0x154c13a88f0947b 0x86251fc5850b16))) (q (q (w 0x17cc0054a4180be 0x17ce0f3826e8017 0x9d4378c6f105e1 0x9cc2ed858702a2) (w 0x23a521c5dd0b0e 0x3a420546178c2e 0x291e24a84ca948b 0xc0418f4a498aaa)) (q (w 0x29361f480a09497 0x278a089c0410225 0x10403749e384ce 0x15ee1e2857a80df) (w 0x119a232c3c308c9 0xf142bc44678786 0x7ce02281f28af3 0x15da0f7c04503dd)))) (q (q (q (w 0x1140f84577878a 0x231613188c483e3 0x3ca07ac04301e9 0xefc1f740f38086) (w 0xfd61df83f487df 0xfca1f8c3bf07e1 0x10403643f3877e 0x1ae020806a80db)) (q (w 0x1a5a4bbc3c312ed 0xc2c2f64697878a 0x3be01d80ee949f 0xf621eec3b707b9) (w 0xfc1a543d9876e 0xd3601f834c8697 0x16a1a7c03f069d 0xe402e405b8072))) (q (q (w 0xcbe191832e80bb 0x117a198c3230661 0xeec22e445f8776 0x11861dd846088bb) (w 0x157a2b1c3bd0ac5 0xedc1ed455f877a 0x15861de856087b7 0x76a24fc327093d)) (q (w 0xf40ec41db807a 0x77601e81dc83b3 0x2482495c2db1255 0xe430449218596) (w 0x25861e289608c13 0x1a624e2c3271389 0xec4e04699877a 0x24464f789109383))))) (q (q (q (q (w 0x286249ec2d11279 0x18540474a198826 0x1846308808e8c2b 0x322047c619011d) (w 0x18dc0a940c98c3a 0x66e31d819a82a7 0x10f21c4c69f0711 0x1b3c24f443d8d62)) (q (w 0x127e368849e8c33 0x169228fc6eb0a3d 0x1c2c2d2461d8e0e 0x169638485a48c6f) (w 0x66a064c7310191 0x1cc428f419b8e62 0x18ee37f86908a3f 0x1bf2348c6ff0dc9))) (q (q (w 0x1b2c349469f8dfe 0x1ab636586ac8d27 0x1a3a21ec6cb0879 0x1c5430e468f8e2a) (w 0x193633d864c8c3b 0x18420a9c67b02a5 0x1c7c31046118e3a 0x19ee38f867e8c43)) (q (w 0x2a33fc71f0d65 0x1c7c4aa400b8e3e 0x186638f86188d63 0x18fa342c70d0d09) (w 0x1afc343463f8e1a 0x1ace35f86bc8d0f 0xe22047c6bf011d 0x19e430743898d7e)))) (q (q (q (w 0x189e33c86268c1f 0x1962321c6790c85 0xc941a546598cf2 0xd36192834c8697) (w 0xd2a1a7c325069d 0xee41a6434b8772 0xd3e1dc834e869b 0xd4233cc7610025)) (q (w 0xf041a943518782 0x1af602288c486a7 0x4a35fc0470025 0x1d841c846cb8ebe) (w 0x1b461e089628d9f 0x4a372c75b0025 0x1df400946eb8e8e 0x1bfe3b680128dfb))) (q (q (w 0x4a383c7430025 0x1d9400947098ee2 0x1c363a780128e17 0x4a38ac73f0025) (w 0x1dd4009471d8ed2 0x1cc648a82488e3f 0x276a03ec02f00f9 0xbec42f874388a6)) (q (w 0xa6c159476185d6 0x231614d82b48ed3 0x24563cf81af0f65 0xb924aac0f50229) (w 0x258e49380a1024a 0x1a842fd84990e05 0xa344b14a5188a2 0x17c0624a5384fa)))))) (q (q (q (q (q (w 0x295618582e080bf 0xa7614e829f0be9 0x295e20c84250f21 0x235e52b88d70f15) (w 0x1e4a52bc415108d 0x222e4458861083a 0x296638a841d0e15 0x212a52dc3e90189)) (q (w 0x212a52ec835083e 0xa1c4bd4a5794ae 0x268407882c292f7 0x297e17a82cd062e) (w 0x37408b820b0231 0x912105c1c7056e 0x57407a4a6180ea 0x299627485b694c7))) (q (q (w 0x299e1dc861b069d 0x19262c586490df5 0x29a60e781cb1381 0x29ae02c84211319) (w 0x16e2536c0591319 0xf344784a6f89d2 0x29ce31d862e94e3 0x156415988db0bb9)) (q (w 0x29cc0854a75839e 0x29de326869494e7 0x80a53cc04d03fd 0x5b40854a7b80b2) (w 0x115c4784a7d80a6 0x13bc26b4a7f88a2 0x2a0e24a84cc9503 0x2a0a542c68f0df5)))) (q (q (q (w 0x1a141a64a8783a6 0x15542ee4a898c2a 0x2a362a986b09517 0x2a3e2ed86a90811) (w 0x15e2548c3290959 0x2a4e26a84db04d6 0x12aa54ac4e3096d 0x1a9c3144a978e4a)) (q (w 0x1fec1c84a998816 0x2a76392868c9537 0x41a54fc363095a 0x16e2550c03b0072) (w 0x2a963ec8aa3859e 0xc8418d82ff1341 0x135a554c2cf154f 0x27a2555c1fd038e))) (q (q (w 0x37408249e9866a 0x14ac24b84aa955b 0x2abe2aa85da8a57 0x1cd2558c4331339) (w 0x1f241c8461d8c3a 0x161c1e68a8c9567 0xc9c3814a8d8b16 0xef41dd85da956b)) (q (w 0x5140a385de956f 0xedc1dd847e828f 0x96425381fc9573 0x2aee13985890b16) (w 0x96c0fe84a70b0d 0x1332253c27304ae 0x1640ff4abd893a 0x7f400c8200957f))))) (q (q (q (q (w 0x2a341eb86128033 0x6a42554a8d8b16 0xbbc17686129583 0x2b1617585e69587) (w 0x132a563c2710639 0x215c1c84ac9838e 0x2b3618082c09597 0x802567c1dd0401)) (q (w 0x80a568c203032e 0xad2569c04d0362 0x103256ac2b314d2 0x1dac4784ad78d4e) (w 0x23c256cc84d1052 0x2b6e3f087490fba 0x1612560c4991581 0x1d3256ec3b7077a))) (q (q (w 0x3ec0ff4adf930a 0xedc1dd847895c3 0x9d4056858a95c7 0x2b9e29985d295cb) (w 0x177234ec69d0889 0x3940844ae98aa6 0x2ac0854aeb82d6 0x2bbe13c820095db)) (q (w 0xe401e80830112 0x20e35086590bf6 0x22629b83890dd9 0x135a29bc65704f1) (w 0x2b0a32bc4eb03d6 0xac4100465984ea 0x1d043d388f08ddb 0x1a6c24c85f495e3)))) (q (q (q (w 0x2bd624b84a895e7 0x2bde12c825503f9 0x2b960298ae50215 0x2be60a1814f08f5) (w 0x1c0a466c28d1199 0x10cc2494afb8a36 0x9ac0f74afd87ce 0x2bfe22985da84d7)) (q (w 0xd92580c62d0d8d 0x2b1415949d193a2 0x2b160e984cb0a9e 0x1612581c5730bcd) (w 0x1554473c5db11ce 0xf945054b058b86 0x1ab42044a0b8522 0x1ab420546e78dce))) (q (q (w 0x182a584c66d160f 0x2a305c32f0cf6 0x17da150c2a10546 0x25ba33dc0e701c6) (w 0x27ec16082c303da 0x16842ee496f859a 0x124c2318a4c9617 0x1a443354a4d891a)) (q (w 0x74c4c484cf161b 0x74430d834a961f 0x1a6a30dc4cb0992 0x16ea588c34b0d0a) (w 0xa5c1414b13859e 0x8ee0d0823a8507 0x8ea14bc1b30551 0xf841d9423b84c6)))))))) (q (q (q (q (q (q (q (w 0x2c341834a962b 0x6e40e08012962f 0x2c6e46d8a8a9633 0x155415b8b0d0995) (w 0x10b42db4b1d83a6 0x22ac4568ac4963f 0x2c861a48812958b 0x2b5a591c4290b75)) (q (w 0x10a42db4b258692 0x2ca616c85b8964f 0x199615b8665020d 0x1994595c1c709b5) (w 0xa4c19046658536 0x1b9c2644b2d830a 0x2cbe2a785e48dcf 0x119236fc6df0991))) (q (q (w 0x2cc62f285e7060a 0x16224d8c42d1361 0x13c42dc4b3387a2 0x2cde3538408966b) (w 0x103a59cc8b30f0d 0x6bc4b24b3b868e 0x164c130857a967b 0x22b426442618b3a)) (q (w 0x2d062808b1e967f 0x3a45a1c4170815 0x29c61eb8a70968b 0x8625a3c5cb0bb5) (w 0xcac1b04b4984e2 0x2d2e2298a7f14ce 0x2d362e485cb11e1 0x2d3e545859f0991)))) (q (q (q (w 0xc625a8c3d108fd 0x138c40c4b539342 0x272c100881703a6 0x1c8e2cf872296ab) (w 0x26da4dcc5551371 0x23a423c4b578aaa 0xd241b248e98ba6 0x2d64542858896b3)) (q (w 0x133a542c05707aa 0x13c426e4b5b838e 0x2d761e8895689bb 0x2d7e27e81bd0435) (w 0x2d862ac855311e1 0x2a3a5b1c5570b11 0x2d9622c85550692 0x7f2113c2270a3d))) (q (q (w 0x153c564451f835e 0x2d9e27e85b89593 0x6140ba89fb16a5 0x1f6c1678aa916a7) (w 0x2da640887530f4a 0x2cf25b5c1570585 0xb4c4544b6d8a62 0x2dbe1a4840c9153)) (q (w 0x2dc622a844f11e1 0x2dce1758169062d 0x74c4c0835b0999 0x1e1c16d8b3896eb) (w 0x2dde220869a9673 0x2de6194843f0805 0x17025bdca630271 0x2a741b045c18a06))))) (q (q (q (q (w 0x6bc4cf4a9d8952 0x2dfe15082b696fb 0x181432686ed0211 0x236e46d82b88ddb) (w 0x253439c86ad1685 0x2ce40748815141a 0x170c2ea8b690fe6 0x2ec4888afc941b)) (q (w 0xddc014806b0172 0x2bf621983e706de 0x236e0e988db1515 0x13324eac4e913a9) (w 0x19bc34882b70b46 0xd2420686af0d56 0x204c5a1c0e90836 0x1fcc0e98b39101a))) (q (q (w 0x2e0e5a08b8196d2 0x1c945b6899d102d 0x204c07482b70cce 0xa6c5c081d31672) (w 0x2e0c40d8b690fe6 0x1fca5c0cb81085a 0x2e165b48b838536 0x2caa5c3c1f7020d)) (q (w 0x20644d8875306a2 0x2c2415b4b2b9702 0x205420b8b851656 0x1fcc40980e9164e) (w 0xada5c4cb3916d2 0x204c0748b851656 0x2cae5b487f31672 0x17de0e781cb0bed)))) (q (q (q (w 0x5b42fb82a703fd 0x19b430186310212 0x2e2422a8b2b0cd6 0x16433280cf019a) (w 0x105c4d8880d06a2 0x202c4078b27102a 0x2e0440c87530ea2 0x1fcc59c881301d2)) (q (w 0x1a7c317466596d2 0x5b413a81090b16 0x176422a89789657 0xd9c2c28b51094e) (w 0x18ec34f86c7137e 0x18bc31688ab0c06 0xf4459581090c52 0x129e07480590836))) (q (q (w 0x26fc20584531429 0x18b607488ab0d4e 0x18b431480cd020d 0xcb455d86130016) (w 0x1a7c1b38ac10b16 0x202c301863b114a 0x16420d83d11656 0x14c4253816b01d2)) (q (w 0x13bc40684e3102e 0x2e0440c84e91036 0x1fcc5c288130cca 0x2ce4407875116d2) (w 0x110422186b08c5b 0x114c47385d30aa6 0x73c30989790b86 0x19ac39489bf056e)))))) (q (q (q (q (q (w 0x2cac253816b0c5a 0x1d44405880f07a2 0x2da43f980e9170a 0x13bc406841b00b2) (w 0x205c2988b391026 0x1994274881b09c6 0x5c2253cb811032 0x18b615b8109039e)) (q (w 0x247a5c4c66b0c5e 0x2c066865d8cba 0x2b041968abb0c26 0x18ec452869f06ce) (w 0x202c4078b890c06 0x1fcc0748b850ea2 0x204c20d805916d2 0x14c4277880d1672))) (q (q (w 0x13a440d84e3102e 0x129c5c088190cca 0x1c043268b549577 0x1645b487f30b16) (w 0x14c4277880d1672 0x13a440d84e3102e 0x2d565c088190cca 0x19bc0848145137d)) (q (w 0x1a725c4c0e90c0a 0x167c2e9840b0876 0xcac0d784ab0a56 0x1abc36e872d06ce) (w 0x9d455d8b890d2a 0x2e14405880f16aa 0x1645b487f301d2 0x203459c88130836)))) (q (q (q (w 0x138c40b853109de 0x206433284e91036 0x103255dc4a71702 0x2da43f980e906ae) (w 0x2aec59c88130836 0x199435784ef101a 0x12ba1abcb811032 0x14c41ab8b55835e)) (q (w 0x13a440d84e3102e 0x1b745c088190cca 0x19bc5c4862c86af 0x2aec1ea83570c0a) (w 0x3a45c28751101e 0x13a440d8b690fe6 0x13bc406841b00b2 0x204c5c088190cca))) (q (q (w 0x4221abc4a71672 0x129e0b584551532 0xc62316c09500d9 0xb642dd466585d6) (w 0x624190480f8852 0xc6c4bb85e89533 0xa4c14082d91286 0x2836506881292ef)) (q (w 0xc644a18b2d0f49 0x1d4c40f82d912ee 0x1d4e1ab87c11022 0xc6454c82eb1419) (w 0x1d4c3d287db050e 0x1f0416c83570f82 0x237c267435786ae 0x129625287028ea7))))) (q (q (q (q (w 0x11fa46fc3490811 0xcc2506c0a9014a 0x6044ff4abb8036 0x29c054858a9673) (w 0x4d41d7807e96d3 0x15044814b818272 0x6140ba80a0970b 0x2e2e0d585f49713)) (q (w 0x2e3612a82510995 0x11ec05781510c29 0x4725c7c2530902 0x25a25c8c2d101e2) (w 0x1b5425549698aea 0x17bc33e832e8dab 0x28625c9c39d0bdf 0x108c2d6444f889e))) (q (q (w 0xb1e07882c69433 0xa4c14089fb0142 0x15542654b9585ae 0x2e662e48702972f) (w 0x11e2579c49715e5 0x2e6434d4b9b87a2 0x168c36a85ae9733 0xa7c06682a88dab)) (q (w 0xc0418c4b9d835e 0x2e1e5c382b6973f 0x68a4d2c3b11349 0x2a3a132c26504d2) (w 0x104c22986e70b3e 0xcc00942698692 0x2a3e3d683908dcf 0x15544ab84710bb5)))) (q (q (q (w 0x1ca434f87210e5e 0x11ac23a88e688e3 0x2e8e2b284de9743 0x13e067804f0215) (w 0x2e9606a842f0805 0x291a5d3c15d01e5 0x2ea62aa8721115a 0x174a5d5c5210af5)) (q (w 0x2ea629885c31752 0x184c5d6c4570bbd 0x14c44b24baf9586 0x2ece2b685e69763) (w 0xbd418c4bb58606 0x2ee65c48316976f 0x27225ddc9e30bd9 0x25f24e4c5070866))) (q (q (w 0x2ee414980a102ba 0xbd416182c103ca 0xb8c5d382c282bb 0x2efe29484b6977b) (w 0x1b6a36fc6df0b09 0xc0c5c44bc18d5a 0x16925e1c3210632 0xd2420685a58d5a)) (q (w 0xc2c2f34bc581d2 0x2f2645784c8978f 0x2eae2ce8bab0b35 0x10225e5c5c30bb5) (w 0xcb44514bcd88a6 0x12544dd4bcf8656 0x2f4e0f184d697a3 0x2e22134c55504d1))))))) (q (q (q (q (q (q (w 0x2f5618c831b0502 0xb025ebc42d1625 0xb025ecc1e5060e 0x11c1a84bdb85ea) (w 0x2f7617a8bbc86a3 0x110c2208b6111cd 0x1f2a5efc5c30a62 0x5b45a54be188a6)) (q (w 0x161424085530ab2 0x115c347869f0d92 0x23a439387290e56 0x10842e185310ba6) (w 0x9a43e54b4b87a2 0x2f9627384da97c7 0x18e634f86390b09 0x2cb65ea8b2d13f5))) (q (q (w 0x2c425eac4530815 0x2902588c45308a2 0x3644864a418376 0x2fa6134886897cf) (w 0x3141d9812f024d 0x9c11e824305c6 0xfca11ec0730066 0x217c1c84beb8742)) (q (w 0xcb40d984ac97db 0x2d0e0e98b4297df 0x2e4a5f8c3d106c1 0x2e7425684ab019e) (w 0x199c44e8725123e 0x70c14d8195056e 0x21f40d2877b1062 0x29c4bc4b938fae)))) (q (q (q (w 0x7f40ff80ed04b6 0x193415b87690996 0x1b4c36e88ab115a 0x74c14d81af095a) (w 0x1c0c3694bf3892a 0x2fde11682e097eb 0x296a5fcc1a103e1 0x1dc37e4a5b80ea)) (q (w 0x6e451e4bfb827e 0x20761ab881c947b 0x1b421a9c04706a5 0xeac03e46d1808e) (w 0x2ff642d839080fb 0xe425ffc8110721 0xfc5334c018fc6 0x27a629f89e894cf))) (q (q (w 0x28f2520c2891481 0x140457e4a3d8a7a 0x2d8e1398b6295fb 0x2bc20b1c01102c5) (w 0x172c5b247ab8f56 0x17be19185ee95e3 0x572596c2cb1659 0xeec588415d8596)) (q (w 0x247648e89309623 0x2932498c3bb14fd 0xeec50e4a4d942e 0x19ee01d867a943b) (w 0x2dc22fbc03d0bed 0xedc5384a7f8776 0x2d861de8b6094e3 0x2e3a5b2c323179d))))) (q (q (q (q (w 0xf5c5954b719572 0x28fe56e8a3e9657 0x2942521cab71485 0xe342a64a518776) (w 0xc9458845498a92 0x2a1613a8a848a9b 0x2942588c0531655 0x18c08a4a51956a)) (q (w 0x15942934b2b85ae 0x1b725c7c2350a76 0x2dd42564bcf8cde 0x19ac39286030d22) (w 0xa6c0e982b70cce 0x277a5bac1af092a 0xbac2f449df836a 0x301616682c29807))) (q (q (w 0x301e0d681a70be9 0x24ca604c4291625 0x1640844c0b8a02 0x154c2208a70981b) (w 0x1b2457f847b08fe 0x114c38787190e5e 0x150c29d8a9a981f 0x614038813e9823)) (q (w 0x304e29182e080e3 0xb7260ac22d0489 0x112c54d4c1781aa 0x306e29c84b69833) (w 0x249c60ec23705c1 0x2543a787fb0fe6 0x1d44b14c1f9832 0xa3c29d82350492)))) (q (q (q (w 0x306460f87f30fb2 0x2bf260cc74f0ff6 0x1fda4e1c9c305b6 0xbdc60e4afd80b2) (w 0x307e04786f2983b 0x30860b680530211 0x308e2ef825b0bb5 0x61a612c0770499)) (q (w 0x249c03a813b1822 0xa3c60c874f0ff6 0x1f6446187f30fb2 0x4b460882489833) (w 0x25ac3ec822d05ca 0x1d3c3fd8b8902ea 0xe942ca4c119832 0x30443f94c278b36))) (q (q (w 0xe861d084029823 0x1d3c60889270fe5 0x30463fd8c19030a 0xb8260cc2f705c9) (w 0x23842d54c2985f6 0x2c31e81dc9857 0x2b04139832d185b 0x29ec0ff8965095e)) (q (w 0x1c6c388864d0e4a 0x29ea617c0591316 0x11e249dc98b1276 0x172c22885db0afe) (w 0x9d413989308aff 0x30ce36a82a89863 0x262426785d90811 0x1c3c45586a7115a)))))) (q (q (q (q (q (w 0x74c1a484190b66 0x30de02b889e986b 0x21da61cc531095d 0x1b5c2578801141e) (w 0x174c39087271156 0x238c4b34c3b8b86 0x1f3c3e987d1095e 0x30ee61d87cd0f96)) (q (w 0x1cc261ec5450721 0xfba398c2490a86 0x92439880c5074a 0x16e418a892700ea) (w 0x3c03782310022 0x31060af80a0987f 0x298403681df05ce 0x440078c3f036a))) (q (q (w 0x9946204c3f8462 0x440da8a6105ce 0x1d44934a618462 0xd4426f4c418022) (w 0x310a622c5211887 0x310e4a8896192c2 0x312606c0e91819 0x310c1d280951712)) (q (w 0x6742868c450722 0x92412287310966 0x3c61f8a6100de 0x1be62082310022) (w 0x30f2259c29b137d 0x8c41734a618a7a 0x30fe3a18886987b 0x8c40088a5300dd)))) (q (q (q (w 0x6e42a286b480df 0x1be0378a328d6b 0x3104008827f0e61 0x8c417082e702be) (w 0x4452989e09887 0x298a622cc410462 0x2ec08b811f0576 0x57c492825f0142)) (q (w 0x143416d85bc8577 0x67417d843112c2 0xaec124824514c2 0xb9c6208c43188a) (w 0x1bc06a843105c2 0x2a2a037c2310022 0x143459342bb8b86 0x9140ce89608a1b))) (q (q (w 0x2824b0c2310492 0x249412f848b0186 0x57c008846712c2 0x258611882e105ce) (w 0x31160dc8a610495 0x112417d89610a19 0xb846208c451886 0x1be118806f0852)) (q (w 0x278414482650141 0x57c0378265836a 0x4417082e71882 0x8240d1406f8462) (w 0x8c448281b513c2 0xfec1fc813e8513 0xfee529824487f3 0x8c41708c410022))))) (q (q (q (q (w 0xdc427783528a1b 0x30c1fc837986f2 0x249412f80a10176 0x135c1a9425f885a) (w 0x114c582436986d2 0x1f2c3e987d70fa2 0x247c40149618f9a 0x2cf443c4b0590ee)) (q (w 0x4fc0658b0512ae 0x22d434f85d3087e 0x1ccc39b86630e4a 0x1cde2e1894d0e76) (w 0x1254074829b1639 0x1e4c438886f0ffe 0x2fd239bc73710da 0x21945d8829b092a))) (q (q (w 0x1cdc43387fd10c6 0x3a45c947378b86 0x1e7444181d3092a 0x21ae404887d10d6) (w 0x1cde0d289610e6e 0xd54531894b05f6 0x249c52d82f505d6 0xe44290836909be)) (q (w 0x310c1bc83c7074a 0x674144800f188a 0x97c12485290a1a 0xfe400882e702be) (w 0x10b411882e11882 0x2f4493436980de 0x2586224848a86f3 0x7fc5d881d31001)))) (q (q (q (w 0x198c3268725160a 0x21ba52dc73b0e66 0x170c52d87431516 0x125414d861c960b) (w 0x21e443f8805187e 0x2c162e18b0510e2 0x21942e18a5b1515 0x32c4358b0510ce)) (q (w 0x6941aa813f174a 0x2e4e0e98ba894b7 0x219c3fe886310ca 0x17c422c85de97eb) (w 0xcbc390867d0e5e 0x2c142e1801f0ba6 0x30ec191839517ea 0x1cdc4358515076e))) (q (q (w 0x10fc22580650722 0xd5417a8a5b124e 0x2584024852905d6 0xfe41b4837908ce) (w 0x14340d2825f0492 0x57c6208c450512 0x8c41708c4305ce 0x1bc2168011001e)) (q (w 0x1d0c4718bb0801f 0x1f3c3e987d70fa2 0x258400787cd0f96 0xda41bc82eb08ce) (w 0x3114144850d034a 0x310c173815f1882 0x1bc216823105c2 0x8c417082fb0022))))))))) (q (q (q (q (q (q (q (q (w 0x3c18a85ba801f 0x1bc21682e11362 0x444de400f8462 0x1f5445087d680df) (w 0x170c255887c84bf 0x1c9445a85d30b3e 0x16aa144c5ab0e22 0x2e4c4034369934e)) (q (w 0x222443d8881110a 0x276421f825f0512 0x249c19082dd01aa 0x97e4d082f51852) (w 0x97c2948a530491 0x441188c45001e 0x1bc61e8c4302be 0x6941fd406f9882))) (q (q (w 0x3104008823100de 0x4461e815f04ca 0x8c4529406f9882 0x694255425f8022) (w 0x99612482450a52 0x17ba037c06f1465 0x1e0422080cd16ca 0x4fc0c481810f9a)) (q (w 0xe6c15480cb003e 0x994257852b0b46 0x1c6c38886630e4a 0x30a414485ab087e) (w 0x1cc429481a50fa6 0x1f1c0ca8249048a 0x1d141188c450f9e 0x8c4529800f0faa)))) (q (q (q (w 0x78c4ef43798022 0x14366208a3287f3 0x44118819d07f5 0x14c445043fb8a1a) (w 0x32c21f813e8be3 0x22d448f85d30cfb 0x3a422e4737913a 0x1a8406a84430f36)) (q (w 0x20bc21f843b027e 0x17da435c14f10b2 0x247c5aa801f018e 0x1cb439386630dae) (w 0x17f435d886b0ba6 0x17740a785530c2e 0x1ccc3b488c50bbe 0xa6c53a87370cce))) (q (q (w 0x201c05181850b86 0x30a417a89271112 0x20bc42c8777110a 0x232a35dc2eb10f6) (w 0x20240c282890cfa 0x1aec61482f5124e 0x97c39882490a52 0x28cc1fd81a3034a)) (q (w 0x441188c45001e 0x1bc1fc850d06f2 0x20042d182648513 0x4fc06588cb0552) (w 0x1c9417a8927030a 0x1c6c388843f0cc6 0x1aec14485ab1142 0x68c0d282490a52))))) (q (q (q (q (w 0x1cc40078a3307f6 0x1bc1fc837904be 0x44118850d188a 0x1be1678bda801f) (w 0x21da12fc2eb1465 0xaec4044289835e 0xaee39788ab141e 0x9221bccb43107d)) (q (w 0x4121fdc27f0a86 0x24cc1a8450d829a 0xf0c2f2885e8cfb 0x60454746bb878a) (w 0x211a39bc38f0716 0x21ae3c78809883a 0x25861e283c109a9 0x2cf24d3c4e909a9))) (q (q (w 0x1f2442d85ff8bfe 0x213c5db82cb059e 0xa8c07082b6937b 0xf0c1e28a2093b3) (w 0x16ac381870e93bf 0x13dc4834a218536 0x86e169821a94b7 0x17b2169c4ed13f9)) (q (w 0x8244f749fd85d6 0x31c15b4209841a 0x2a0c1ac85ae841b 0x1c94348870f0952) (w 0x1254333866b1156 0xd64332876886b3 0x214c10481c70ff6 0x166c282883509da)))) (q (q (q (w 0x82614583c5077e 0xe3c1c589bd17fd 0x166c27688530412 0xa2c29483bf078a) (w 0x1f8c2a0884f0f92 0xb2c5db420990ae 0xd661c7838b17fe 0x170c5ff8a4f10bd)) (q (w 0xe3c1e1838b078a 0x217c2e18702937b 0x1c3c1528bff13be 0xe3c1c585ab06d2) (w 0xb4c42984950a52 0x1f8c1048541109e 0x27ba104c8570f92 0x82442d828b0a06))) (q (q (w 0x82642b87c90fc6 0x2a640c485b50921 0x1fea169c3bf0786 0x1d845a18319059e) (w 0x212c4da88470f1e 0x20d440e8a8f05a6 0x1cbc147859b0a02 0xe2c1e28b3d0da6)) (q (w 0xb4e2d3838f077e 0xb4a2dac1af03fd 0x269c42942d38a52 0x215c1e083c505a6) (w 0xbd417042d38412 0xb4e16987e28ec3 0x10b43c78b431069 0x15043f149a78862)))))) (q (q (q (q (q (w 0x215c169884f13bf 0x27be0c78a1685a7 0x104420e8a570f1e 0x2a6614787e294af) (w 0x215c1df83c50b36 0x1cdc5ce878e960b 0x19e403b80d9027e 0x10fc2208b65151e)) (q (w 0x12ac25785d3092e 0x198c39288b51582 0x16a438d8711035e 0xe3c1c5884b14ba) (w 0x297641a875d076a 0x123c5c9c189151d 0x1c4445a85d3087e 0xe3c1df83c30716))) (q (q (w 0x26f452e85ab137a 0xf1427584df03d6 0x17fc42949bd8782 0x2cf442945ff937a) (w 0x26f642787110e4a 0x5a44238c0d0f1d 0x1224247842b0822 0x281a52ec3bf0786)) (q (w 0x31c3c788c50e6e 0xcac04188cb173a 0x12ac2578497065a 0x1fec41183b5035e) (w 0x216c560858f0bfe 0x20d4294820905a6 0x1104582885709d6 0x174c21f8a5d1096)))) (q (q (q (w 0x8242ff87fb0b86 0x20d4169885b0a52 0x20e582885709d6 0x1aea2c7c1c709bd) (w 0x1c9445a89bd0106 0x22ac33186050c9a 0x152c387871b0e22 0x824427838f0716)) (q (w 0xb4c42d85ab0a52 0xc6a041c85713be 0x2dcc23d420985ea 0x1662169c453129a) (w 0x215c1df83c51532 0x6ec61240838106 0x17fe0e982b88a97 0xacc39bc58f10a5))) (q (q (w 0x185242bc2eb1312 0x19e2306c05b0c1a 0x211a4dec1c10372 0xb444c949df937e) (w 0xa6014806a9327 0x27ba52ecc090ff5 0x138c4b04437886e 0x27be14d8a5c92c3)) (q (w 0x4240b48429142d 0x10dc3c7841b00b2 0x10cc5c98490942f 0x19b43188a17106a) (w 0x30243fd89bf01d2 0xe2c21b878f13de 0x211c1c783bf0786 0x26c44b38852886f))))) (q (q (q (q (w 0xa6c4df86690e6a 0x2f7440e49678106 0x259c5eb87fa93df 0x211c21b884b0d76) (w 0x169c16789ee92cf 0x33c2fb49ef81ee 0x2e742da8aeb1842 0x22743018631123e)) (q (w 0x3a4333866b0cda 0x27bc3fd829b137e 0x1644298961109e 0x105c4b3883504d2) (w 0x1aec0418823076a 0x10de21b884b108e 0x10dc336c9b50f1d 0x259e0d081ee886f))) (q (q (w 0x20d424a899d109d 0x3a40418b43163a 0x137c4b382e0933b 0x2074423899d10a6) (w 0xf1458987fb0536 0x169c0fa83c1013e 0x27e21b82eb0d76 0x267615b88f703fd)) (q (w 0x3dc04e80f30585 0x66e24c819a93df 0xb3c21b82eb13dd 0x6bc2c7899c886f) (w 0x269c4298961109e 0xf041e2884701d2 0x20d22c7c7fb0536 0x10dc2c78059085a)))) (q (q (q (w 0x283a04fc66d013e 0x34c09f44379636 0x30ca2c7c67900ee 0x74c524466d835e) (w 0x26764e082b692c3 0x1c3c45589fd13bd 0x293c3fd829b0b56 0x27c42d83c3078a)) (q (w 0xc5c0b48108934f 0x102a0fcc27103f2 0x7e42c389ef8bb2 0x211c20e80e9056e) (w 0xb7414d89df05d6 0x1a9c45581f50ff6 0x1a7c38d86050e1e 0x269c42f85ab0e2e))) (q (q (w 0x27c42d80830f1e 0x213c272883483f3 0x19340ff84ab00b2 0x27f638887250e36) (w 0x71c4fe82a50e09 0xf041e2871109be 0x17f406f80c893fb 0xa9c24f8ae50bf6)) (q (w 0x1d741da81a7035e 0x181438780831046 0x168c38b869f0e36 0xd425885468193) (w 0x9c402480cb049a 0x3240fe81ff0552 0x2a4c0e389fd0b46 0x214c00a807709be))))))) (q (q (q (q (q (q (w 0x15542ac85530cf2 0x202417a8a431466 0x1f8c54781f90556 0xf041c7838b078a) (w 0x170c090857d0eba 0x1934331870f0e5e 0x16ac38b869f0e36 0x1e3c04189a710be)) (q (w 0x299a01ac09f10b6 0x176c1b28151143a 0x9cc2c085830bba 0x109402c820104ea) (w 0x2a4c0e384e5106a 0xf041c783c509be 0x170c2be88230eba 0x1c6c326870f0e5e))) (q (q (w 0x217c2d587190d26 0x14b4299809f10b6 0x20c298884f0982 0xcec25e40c98f1e) (w 0x14c442785290cf2 0xd0c33c40df8106 0x15f406f8511097e 0x20c298884f013e)) (q (w 0x2a2a06fc1f50a52 0x32442980df04be 0x21ac2d7870f0e5e 0x20c3f1809f10b6) (w 0x213a064c5c30baa 0x20c3f18531137a 0x3244d3885e81bf 0x277a064c78f01be)))) (q (q (q (w 0x17bc617893b0cb2 0x30cc1cd80cf0016 0x2e7461c86d51582 0x217c45089bd109e) (w 0xd43f181a5134e 0x208c3ae83b50192 0x1c6c331870f1156 0x21ac2d787110e4a)) (q (w 0x27c42d80830f1e 0xc6a01ac09d0252 0xd40c080c9859a 0xe3c1c58bff05ea) (w 0x2394519867881bf 0x14a4298884f137a 0xe3c1c58bff0106 0x10fc519858e8243))) (q (q (w 0x1c4445a81210ba6 0xe3c1c58bff0b56 0xd40c0809f10b6 0xf142f6885f0b86) (w 0x1da201ac7e30786 0xd41758a0f0e6e 0x1c3c45580df0ff6 0x216c1e083c50b56)) (q (w 0xd604e8127013e 0x27601a897d1021 0xf1442b803505c5 0x16ac38788ab0782) (w 0x1fec14d809f10b6 0xd9a01ac811013a 0xd43e4409d814a 0x214c27884d4806b))))) (q (q (q (q (w 0x27e01a83c1078a 0x213c29884950951 0x10b41b78329066e 0x20d439985070e4a) (w 0x1554423826915fe 0xd41e083bf0b86 0x212a04fc083013e 0xb6435d809f1646)) (q (w 0x295c42d409f806a 0x16a442d40df813e 0x303c425409f813e 0xbb418e889902d2) (w 0x3a446282eb05de 0x2ce41ac878f0ff6 0x22ac3f187ad050e 0x1d7406f809f0e1e))) (q (q (w 0x170c04180351046 0x33c2fd4035908e 0xd435d4083819a 0x27e16582c0806b) (w 0x2ca206fc0a90b11 0x24642c2412189e2 0x97e2298b0883f3 0xcee23d839708fd)) (q (w 0xd66210834f14d9 0xe2e27884ef0f89 0x8821c7c2670af1 0xe42061c0bd0186) (w 0xd0425f4391806a 0xcfc20143418382 0x15141a0433f81b2 0x28a4018813e8683)))) (q (q (q (w 0x5da1dac07b048a 0xd40504177806a 0xefe01a89268143 0x25c2184c0350611) (w 0xd446043c1806a 0xf1601a896a8787 0x24f213fc03504fd 0xd450444bf806a)) (q (w 0x163e01a88d08b07 0x254232cc0351285 0xd44924679806a 0x1cde01a89fa8d77) (w 0x258a3aec03514bd 0xd4529478f806a 0x1f2601a89a08f5b 0xa0a3f1c035154d))) (q (q (w 0xd44b74283806a 0x202601a8aa88ff7 0x25da408c0351711 0xd45a94823806a) (w 0x211e01a8b2c906b 0x2e520aec03502b9 0xd45dc484b806a 0x3e01a800e909f)) (q (w 0x1cc2429c0351785 0xd45304731806a 0x216e01a891a90af 0xe4201ac03507f5) (w 0x10ec230433d867a 0xd0c38343fb8902 0x217e2268b5088c3 0x7ba435ca110f79)))))) (q (q (q (q (q (w 0xbac15f41ef833a 0x23063628b509133 0x16ea468c0cb16f1 0x20d440448e5885a) (w 0x5de0bb8a4c906b 0x42248cc3390805 0x14f45fe491b81ba 0x112c19f49258a8a)) (q (w 0x249e1ed8478867f 0x24ee2238427128d 0x12ea1d0c3a10925 0x794050493d867a) (w 0x251e18582c89287 0xb2c0ae804517b5 0x25462b784de82bb 0x135a4acc9590141))) (q (q (w 0x1ee2368c4df0da2 0x19405049638312 0x25be21488fa92d7 0x12f24b8c1eb09b5) (w 0x6842934977924a 0xa440bf88c89343 0x269e1e88a9c9193 0x136a4dec0d31219)) (q (w 0x14ec5fe49df89c6 0x2824fdc7ef0a86 0x12f24fec18b02f2 0xafa504c3430382) (w 0x5e408780a103da 0x212c110410f8316 0x7a44254a1183d2 0x285e1f58a029097)))) (q (q (q (w 0x1f6c4f28a411201 0x294e0d5800a949f 0xdce013803306e5 0x295e0f683070591) (w 0x297661186990bb5 0x190252fc3b91511 0x31c30f46878d0e 0x29b638785a894c3)) (q (w 0xb24170826303e1 0xb240d082e083e3 0x25ae020896a8343 0x103a544c9f30815) (w 0x1ea254cc03b007e 0x6840f84a9d8692 0x7c60b981348343 0x2a9e1928bcd1049))) (q (q (w 0x2fe2554ca0d0405 0xb841608ae584c6 0x2c2621887b8960b 0x2c6e2a0827f0499) (w 0xafa596cb370e1d 0x1cd24a1ca271286 0x2a242d646018c02 0xd2459685a8944f)) (q (w 0x2ce63648718965b 0x2d4e005863d03b1 0x102a5b9c1e50431 0x11fa5bcc453082a) (w 0x10545134b89815e 0x13dc4814a2788a6 0xcdc27b836e9727 0x7c609281f0972b))))) (q (q (q (q (w 0x2e4c4f485390721 0x2ee6506820093d3 0x1f943ef82690fd9 0x1edc13487a89787) (w 0x2c403f4bcd8f6a 0x187630e8aae97af 0x2f761a484130811 0xdd25fac0d71219)) (q (w 0x2fe6034833709fe 0x1cbc265859f155d 0x18ec38b4c0d915a 0x1c142eb84ca981f) (w 0x2e260558b88984b 0x136c26a819d04d5 0xbe017834484d7 0xae601d803d0571))) (q (q (w 0xaca02dc01900b5 0x74c5234b0b9616 0x29860e58a60985f 0x23120afc15f024d) (w 0x15546064c3b84be 0xe445c78866981b 0x17f261ec8650fca 0x157c34c86f5079e)) (q (w 0x57c17343cf94e2 0x170c55a415f85c2 0xcfc11a839094e3 0x30fe007801305c2) (w 0x2e6a620c8b1141d 0x2d52621c4530826 0x1b6629885d30db2 0x12b2620cc410b55)))) (q (q (q (w 0x3052622c6670e4a 0x65c0ed4c4784f6 0x31260dd8706832f 0x20143fe82690fed) (w 0x2f365e687ae9897 0xd4a04ec09d08fd 0x78c10e4c4d8982 0x1cbc5a74c4f836a)) (q (w 0x17da5a7c555115a 0xe7c2574c5180ae 0x11442ef4c538736 0x7a410d45df8b96) (w 0x3a461d421b89e2 0x31560d780889877 0x132a62bc60f0d49 0x1a944934c5984ae))) (q (q (w 0x174a352c5fd1262 0x15042ce4927928a 0x2c6e0e08b1a928b 0x1a62354c6a912b9) (w 0x14ec1c84c5b8a36 0xc9419384c898bb 0x2596294896498bf 0x27d2630c6011515)) (q (w 0x47a4fac4df068e 0x1641004c6380c6 0xc8c19384a898cb 0x2b3e5688ace98cf) (w 0x2b4609f80771219 0xf62634c2a10569 0xf662c385890732 0xba4b3c26312cd)))))))) (q (q (q (q (q (q (q (w 0x62c595402f8756 0x270e4e489c28757 0x297a4e4c4e11709 0x111c1d04a5f807e) (w 0x2c6e0068b1a8743 0x43a595c00f17f5 0xc9c579410f859a 0x29d61768a7495e7)) (q (w 0x2842253c0e7094d 0xef41e74a118596 0x8f6049823c879f 0x129a352cae30d49) (w 0x1a1c1a544a7882e 0x5244ae82b48d0f 0x52639788ab0296 0x22ac2ac81cf1615))) (q (q (w 0x26f4568414b8e5e 0x51c2d082b495c7 0x12b44144b0b8286 0x1332414c323064e) (w 0x3ca5c2c03f007a 0x36438a4bfb82ae 0x31460288c5098d7 0x268c25a89710dcd)) (q (w 0x35c201497189c2 0x35c48c4c6d8686 0x24f660d893c9233 0x2182637c4590811) (w 0x2992638c4210836 0x140c2db4c738852 0x31de06c871c98eb 0x31e601f803906c9)))) (q (q (q (w 0x4fa63dc5430b39 0x3a456b4c7d81b2 0x320624d84c898ff 0x320e271826b11dd) (w 0x21843ff8b4310dd 0x105c41b4c859072 0x31c6638883918e2 0xf7229fc53f0969)) (q (w 0x2b421eec6110d46 0x2d0c3da4ad1801e 0x2d12643c7af0f46 0x97e12f89bf0d52) (w 0x1afa354cbe715a1 0x13ec58f4ad1836e 0x1c945488374963f 0x9c4834a918092))) (q (q (w 0xdd41b780bd00d6 0x3c384406b866e 0x1aa483c7eb06eb 0x97a5a2c42d09f6) (w 0x97e074841708a6 0x25dc0e081b91219 0x105c46e49778fde 0x75c0ea89c091bb)) (q (w 0x1c3a5f3c2b3056a 0x3438a4b3f967e 0x322e282859a9913 0x16a2646c2a10e05) (w 0x3c3ec4c8f8832 0x246e024891a9923 0x128e38284a30ba5 0x12b2649c0670189))))) (q (q (q (q (w 0x170c55b4c9595e6 0x8a6114819a956f 0x325e412876311e1 0x1fba649c2831925) (w 0x211464b4925924a 0x14360a2850c992f 0xa461f2829118f5 0x15da1f2c16108c9)) (q (w 0x8ea63dc52504ce 0xb0264cc2e11826 0xc243f54c9b8616 0xdba184c8190ee2) (w 0xfac4ca4c9d86a6 0x28433c8bb2932b 0x174c2cf84aa9767 0x328642b84bc993f))) (q (q (w 0x1fcc4098b83137d 0x2e2e0d98b8a9947 0xe425b7c6ad16dd 0x2fc44104ca58896) (w 0x13425f8c3250646 0x19bc34882b70b46 0x14fa268c6af0d56 0x3c354453f867a)) (q (w 0x12da355c4490d53 0x3c38e46af8a7a 0x32a621d840a994f 0x15861de8c1f0ac1) (w 0x251260fc14f1189 0x94c5a6494589f2 0x233a655c5db0bc2 0x22b4455855503a6)))) (q (q (q (w 0x10240768a5e995b 0x168c2554caf8816 0x30bc2c089829963 0x32d62298a449967) (w 0xc406d4cb7882e 0x32e611c82e081b7 0x306265dc3330721 0x92260cc811045a)) (q (w 0x304a65ec2350f5a 0x15446404cbf877e 0x3c03b80128aa3 0x3306229840e9903) (w 0x166a661c00f0f05 0x31ec2f34cc587d6 0x14bc2e94cc785c2 0x9cc4784cc98b8a))) (q (q (w 0x242c2a54ccb84ea 0x2541f58baa8a97 0x2f2459e40bb8176 0x5841714bc9892a) (w 0x19e633c8bb30bd2 0x18de31b866f056d 0x247a130c3e104c1 0x28ec20743e19176)) (q (w 0x1a0c1a6840c9177 0xadc0e581d30016 0x33c38788ab0d4e 0x10741f085af019a) (w 0xfdc47d43e181d2 0x2f444e681fe87ef 0x1540b68108939b 0x3641a184029767)))))) (q (q (q (q (q (w 0x12540e98636999b 0x333e13a82008c6f 0x7442674cd180ae 0x7dc0cb4cd38aae) (w 0x7de0e38768832f 0x2b4266ac2fb1039 0x242427f8bf912e6 0x2fe609382e495a3)) (q (w 0x335e4d88cc71039 0x1ee440e81890d55 0x1aae66a8cd70fde 0x1f542b382831915) (w 0xca42318bf31976 0xf9c21384030912 0x21a442c87770ef2 0x322e22487b88507))) (q (q (w 0xd4c5ca887b0506 0x201c1f384271102 0xf02141c6ab1682 0x1de414183c189d6) (w 0xa0e35583e71682 0x2d043bc83e70781 0x2e423189588783 0x2fcc24984890faa)) (q (w 0xdbc1bb83290802 0x21a442c87770ef2 0xf9c2138b9510f6 0x180c4f546ab9682) (w 0x256c194865f06e2 0x1f540e98bf3123e 0x2e5443d86ab0a0a 0x21a41e0888106a6)))) (q (q (q (w 0x2d043bb8859100e 0xa0c065842707ce 0x44c64584928783 0x109c285833706e2) (w 0x196418c411386a6 0x1de410b821500ce 0x10044b18492842b 0x109c089821506e2)) (q (w 0x84c18e411386a6 0x25dc28542138636 0xdac3bc86590426 0xe42109c11307d2) (w 0x121c1e185eb0ae6 0xfa41ef86590426 0x3272089c7790226 0x109c4b184930802))) (q (q (w 0x8563bc86588427 0x17a458184831499 0xfa43bc8215042f 0x84c1ef842717fa) (w 0x258c14183c10226 0x109c4b481768227 0x1de408987b90892 0x22945b687b48227)) (q (w 0x5de065891f0cbe 0x1582109c0e910c5 0x39428b8255014e 0x30bc4c185b5167a) (w 0x180c45281d3056e 0x21fc3cc88ab115a 0x5dc32d865f0ee6 0x32c3d981af123e))))) (q (q (q (q (w 0x141c4d8879f0536 0x1e8c55889b5164e 0x5de14183c10226 0x1dc448f88a716d9) (w 0x1dd43b6874f0e8e 0x124c1c88cd5042e 0x5dc22481891276 0x2ac459389b10a0e)) (q (w 0xa0c06583c10226 0x5340774113884e 0xefa077c2b70566 0x5de19083190316) (w 0xf24005805106c9 0x85661b88f10c26 0x85e13982750c2d 0x852141c7230955))) (q (q (w 0x224c15b825b01d6 0x11542d1849d0936 0x2f744dd89dd099e 0x2e9210ac1d30692) (w 0x80a1a9c44b0666 0x5b40298481015e 0xf7e29884a88783 0x31f2241cc190275)) (q (w 0x3c384848780ee 0x20640c484490a17 0x216a2b0c7eb0f6a 0x15ce190831b05fe) (w 0x220a32cc2850631 0x1aae2e1881905f6 0x26fa449c5291471 0x288c44148a79356)))) (q (q (q (w 0x14a42e98a390d56 0x1644500847e9277 0x16642f5844d078e 0xc74408856d0b2a) (w 0x256601380c48b23 0x174a0a5c2ed0295 0xb824adc5c70882 0x146c3824963833e)) (q (w 0x25de2a18c5c8a37 0x21922c8c28f0b21 0x4b412449bb8e86 0x27ae4088c19045a) (w 0x2a8a500c0770e11 0x25dc2a54a4d89ea 0x2ac600787090afa 0x30741338c270721))) (q (q (w 0x2ac43f5426785c2 0x230a558c8190f6a 0x23260c088c9077e 0x1faa581c299077d) (w 0x23263da87711192 0xbd416e85011755 0xfac190831d0b1e 0x1dc404a8299030a)) (q (w 0x25f45a082dc964f 0x28409288110636 0x2ac44648b27077e 0xb725d5c7b50ee2) (w 0xc263da8ab10612 0xc64184850104cd 0x2c9c1df8bab050a 0x1dc455887b51192))))))) (q (q (q (q (q (q (w 0xc6c581832084cf 0x20441df86588613 0xe4232cc309030a 0x3064116812d006a) (w 0x20440ba8c1d0fd6 0x219201ac7710f6a 0x20f43cb84211876 0xd42c7888304ce)) (q (w 0x200c17587710f6a 0x1cbc4dd486585ea 0x220420f85b30e1e 0x20f4175886505b6) (w 0x163c441865904ce 0x99e3b887b5006a 0xd413388c30fd5 0x1dc65e40359032))) (q (q (w 0x1dc422587090722 0x34c1ba4267801e 0xdd640c87eb0f6a 0xefa41ac2cf1069) (w 0x20f6190831b051a 0x161a432c12b1831 0x2b0a464cb611956 0x2fda4ddc8cb14a6)) (q (w 0x142c0c28811077e 0x1ed440c87eb0ee2 0x294e0dd8c468a17 0x1faa500c00f1401) (w 0x4bc60c4ab184ce 0x1ed440c87eb107a 0x327a581c50b0ee2 0x220a36dc72b0db6)))) (q (q (q (w 0x170c35588838bce 0x2b0c17588828d57 0x2144415876f15aa 0x9d42c548518536) (w 0x2c428888387ae 0x1b5c34f8b9d1582 0x1c9c39488ab0cc6 0x1aac2e987210e5a)) (q (w 0x148429e801510ee 0x200c13389070a52 0xb3c40c87eb0fa2 0x1ed4225839105b2) (w 0xd443f882b0ede 0xd6581850b087e 0x24ea355c76105b9 0x1c4445a850b087e))) (q (q (w 0xd444084230b5a 0xd628583ad0722 0xd43da8ab11031 0x2941b240358a16) (w 0x99e133850a8edf 0x1c9c401c725193d 0x20ae2d58c2b0e22 0x14a421f87d10512)) (q (w 0xb6c440853d10ee 0x8d4122802712aa 0x1d743e483ad0722 0x3c38482670ee2) (w 0x20643f58a0103e2 0xdd428587b50302 0x9140dd80350f2e 0x99c1d68391046a))))) (q (q (q (q (w 0x28040f887c90e12 0x1ed440c87eb001e 0x1e5c285877106ea 0x100408f4035806a) (w 0x27f43ae426787fa 0x4540f082be8513 0xc5c13887c901e2 0x158443741e1859a)) (q (w 0xa5418e4035806a 0x17a447a82e286eb 0x826166820887fb 0x1e1a200c0f11809) (w 0xde4402450b9946 0xde63cc87d310ce 0x158645589bf0ec9 0xb22384c4df0ee1))) (q (q (w 0x2794021804505ea 0x1d3c04c80970122 0x1c7420a87648e9f 0x45c06a87068ebb) (w 0x440068043031e 0x3452c84110082 0x44006875d0022 0x3540c081168ebb)) (q (w 0x3438380410086 0x5ac4c747978022 0x3a430347b581ca 0x1d742d6870f0c0f) (w 0x11942f447d18e9e 0x1c3c45584b305d6 0x25c3a7875d0b5a 0x1e5c64487d10dfa)))) (q (q (q (w 0x1e5e008800d0e3a 0x1d9214bc0cf052d 0x32d43a747978f2e 0x1f4460186fc8fa3) (w 0x1a9c074840b089a 0x1d7464485ad0e1e 0x44006871d0e9e 0x16b438788ab0966)) (q (w 0x443a7875d1912 0x1fae02c89808fa3 0x1b3a3e8c7d10ec9 0x1ec36748198896) (w 0x2544428c819027e 0x4400684530dfa 0xb82437c047008a 0x21444a882350b06))) (q (q (w 0x1d1c10a877110de 0x3540c0895505ae 0xdc38389e50e96 0x11402087570ebe) (w 0x26404b8091008e 0x44006871d0556 0x1f443b2842f0eb6 0x22b435388ab0f2e)) (q (w 0x1c64349870f0e5e 0x160e3a7875d0b5a 0x1e5e4d780a703fd 0x60a1d3c3a707e5) (w 0x4e20c1c0410086 0xf542c443f39366 0x10ac06a81828fa3 0xc6c14382dc8307)))))) (q (q (q (q (q (w 0x1d2c1758851863a 0xaac2d38189001a 0x440c18c890ac2 0x160c3ae85ad0e1e) (w 0x34383874f0536 0x13e42ce41838022 0x10a43bc4561852a 0x31d43a345838306)) (q (w 0x270c644875b1686 0x10400880431256 0x60c3bc874f008e 0x160c02389d5006a) (w 0x160e0c187790eca 0x11402082d911f9 0x1d760c187790a06 0x3224437cb430ec9))) (q (q (w 0x21fe3a7801110ef 0xd246018b2f161d 0x25c3b284650536 0xd43a385830e9e) (w 0x60c3bc875d13aa 0x2d043ad4583808e 0x160e0c187790b06 0x9861c6850104c1)) (q (w 0x114440c4e909b5 0x23f60c18779008e 0x1d743a3887f0069 0x1d6c0c18779136a) (w 0x1de42c188fd04c2 0xcd425a42618306 0x1b843928b6c866b 0x1d3c2c1c1d31492)))) (q (q (q (w 0x1dd419a876d0dc3 0x11426c80350efa 0x9841c68579008e 0x9a43b243358132) (w 0x34021892b0e3a 0x60c3bc80410022 0x1d6c43b88fd8efa 0x4426c8035066a)) (q (w 0x15e43a78047008a 0x9843ba8099071a 0x13ec437875a866b 0x1de43a786e10eda) (w 0x2f2a43bc77d0306 0x1d9437184530e6a 0x1d6c27d876d1492 0x1cfc49588fd0e3a))) (q (q (w 0x10c2aa81d310ee 0x1de40208011001a 0x1c243a7877d0306 0x11c0228579066a) (w 0x9843ba838d0132 0xe840c48706866b 0x23ec3b6865d0196 0x2d0c20d80e90ee2)) (q (w 0x1d3c008800d0eca 0xe860c1877900b2 0xc5409489911701 0x1c1c2f482fb0626) (w 0x1194074865d0196 0x1db40e185bb0eca 0x7d43a780970122 0x10840c1877900b2))))) (q (q (q (q (w 0x3419a83a10e3a 0x21bc01a47098022 0x1de43a7870911f6 0x20644cb47098306) (w 0x41c0b480cb0e0e 0xe34008800d0212 0x119446389e49033 0x26404b80910852)) (q (w 0x1c2419a81830ef2 0x15dc0898b308e13 0xe3415580991362 0x1de419a85d504c2) (w 0x1c243ad874f0306 0x60c4da8778866b 0xcd439fc73f0e13 0x60c4078778866b))) (q (q (w 0xcd4437c747101f 0x60c59a877890ef 0x9a426e877091fb 0x11c022877d0af2) (w 0x1dd40c187790132 0x6945a4858a89bb 0x31fc36986f71762 0xd43a780450082)) (q (w 0x2d9c3b6853111fa 0x17923bec1830ef2 0x26426e88fd0aee 0x3438e8261071a) (w 0x60c3bc82d90022 0x11943b283350e8e 0x71204bc877012e 0x87c008800d16ce)))) (q (q (q (w 0x1de416c8221050e 0x26602280410306 0x1d6c283842d1239 0x2440238041012e) (w 0x1d1c13081830ef2 0x1dc204bc877066a 0x1d743a3887f1102 0x1cfc07b8047008a)) (q (w 0x277a0e2c1830ef2 0x60c3bc8047008a 0x1d1c27e8098843f 0x1d3c10f80351686) (w 0x1df2130c1830ef2 0x2d0c1a4874705b2 0x10840c187790e9e 0x4843bc433587a2))) (q (q (w 0x18e431741218306 0x4843a380591032 0x9842a483350ee2 0x10842948047008a) (w 0x1d3c04b876501d2 0x7143ba83d10e7e 0x486008800d0e3a 0x4843ad842d06e1)) (q (w 0x60c3bc80470082 0x48604b83a50752 0x11c020843306e1 0xe941d481830ef2) (w 0x1d6a04bc121012e 0x24ac64480970742 0x1de400880430082 0x48443781210306)))))))))) (q (q (q (q (q (w 0x4840c187790852 0x4864758034812f 0xd20e2c4c10a21 0x138401a426189d2) (w 0x137644b80348743 0x15ea270c4c10a11 0x15a401a44e98982 0x135626a80348a13)) (q (w 0xd226dc4db0069 0x136401a44d789ae 0x137e26f803489b3 0x1af20f9c4c103e5) (w 0x13ac01a45118982 0x1396272803489d7 0x143a277c4ef0069 0x13cc01a450f8982))) (q (q (w 0x13c6278803489e7 0xd2273c4e70069 0x138c01a44ed89da 0x7a60f4803489c7) (w 0xd22b4c5710069 0x15bc01a45658aca 0x15c62ba80348adf 0xd2269c4d30069)) (q (w 0x7ac01a456b8ad6 0x78e0f1803483d7 0xd20f3c1e70069 0x23ec01a41ed83da) (w 0x15de4ba80348aeb 0xd22bdca030069 0x2aac01a45e58be6 0x18e632b80348be7)))) (q (q (q (w 0xd232bca950069 0x1fec01a46bd9436 0x1d1e59a80348e7f 0xd23adc9b10069) (w 0x2a4c01a47659346 0x1df64b480348ee3 0xd23fdcba30069 0xfe401a481997ca)) (q (w 0x21be5c7803487f3 0xd243bc9c90069 0x1304572487f9502 0xe2e1c580349103) (w 0xd2368c6d10069 0x43c01a48979422 0x23ae4a88034821f 0xd247dca170069))) (q (q (w 0x212c01a48fd9352 0x241e52b80349097 0x682135c26b0069 0x130458241a18982) (w 0x24ee2608bcc923b 0xd24a8cc4f0069 0x27d401a421b8436 0x25d65e9803492d3)) (q (w 0xd24b8c9710069 0x299401a499198e6 0x268e6418034932f 0x32124d4c4c1190d) (w 0x130466349af8982 0xfde1fb80349363 0xd24b7c96f0069 0x130463d49c994de))))) (q (q (q (w 0x2ee26080ba93ab 0xd63b6821f0069 0x1de210fc75d0ee9 0x23ac36744c18306) (w 0x60c2ea81128ebb 0x2d12089c74f0556 0x10c020892b008e 0x1b843ad41838982)) (q (w 0x44c37e81830dfe 0x130400680110dd6 0x100c22487068227 0x3a420d865d0196) (w 0x25c37f83450e16 0x44c37280590e9e 0x10449587150dd6 0x4400684c10086))) (w 0x307 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14499438098204019703812),(7,102815948365981),(12,1333091880732508165),(20,887301495770448009),(21,300845505733192607123278528083850012336273),(23,125357748953229),(26,9060532324),(39,10330573038178879610885),(45,6004246896784072951436411433779209),(46,9740205152083120300036),(47,62870636635070970534658181),(53,70126147119322284827148440),(54,900803498022609028),(55,136901748514982),(56,990878239617589381),(62,108312365498509),(65,15089733908563195240454),(68,277331515939669833294834925634),(71,14942214005766452543494),(75,1679495),(76,15570641031),(78,7140220298471078708591133733715985),(79,104465886945446),(80,95668115996806),(93,76775681921118104798175335),(97,8560230603689764896913),(100,104465886871705),(109,90720179519637),(111,13577312605484483747849),(119,767606847874486693312988381202),(121,10604445847),(122,12215107735),(134,455615133428830169469295992983),(135,65591236301088895121014886),(137,1013420428352348273),(144,136904567095398),(163,1720444884831445023),(164,15237582596125317390363),(165,15237582624162864029737),(169,130869688240410236721250326),(174,102816619503773),(175,12550750364),(177,828762948092846232),(179,67102393593621030745907350),(183,23575750731575332173905926),(184,29017097570010325697298438),(187,842274297200451718),(193,8412728726286245093489),(195,71333670855769177309012108),(203,10847144907794593128457),(205,124825317342716425280978979),(208,7010605021756537356391),(226,9150666052577034305639),(236,10846928735012546469922),(237,10847144907794660253730),(238,10847144912193109418018),(239,8560077475255120322696),(240,6004063715210562431471699247546409),(241,92919941062758),(243,96218610196582),(244,100616656707686),(245,100616522457190),(246,100617059360870),(247,819750800968704165),(248,6899798442230055862412),(249,819750800901554279),(251,170435509993527),(252,1607847196761096272),(260,102816619430041),(261,6288081818312266927601168893272114),(262,11437229051169768382483),(265,1026875694313054231),(266,267918647371447309154721435133505508640005546861469702),(267,121198982731834944844447750),(269,9187302804207531491430),(271,11342504048),(275,8377373015447850240124050794201122),(276,8377373010611814659029889804697635),(285,128654404575399),(286,4219248810406530747288944932692101),(303,4685909891718998056985),(304,136905372803174),(306,107600891978832145730543714),(307,8154348190872022229128),(308,4685981958111478079561),(309,8560181062994285076582),(319,1085464828586475654),(321,107598862544212125528293412),(324,6899906537968303808646),(328,1085495067303846033),(331,1387164213922963461),(334,1787965339372404740),(336,14499438109751106387972),(348,170428463505415),(349,124830962640917168241754153),(354,828762948092846230),(355,7010591510957521100953),(361,63477776662525350198251488616657911895),(362,16711606425),(388,1085470326882828422),(407,1459208065542299652),(408,1459221259950268420),(410,40805415840078486777176089),(413,12986944728738331992096),(414,15705350341),(415,118761014403205),(416,1044961021390069893),(421,179226167279687),(422,179227241021511),(423,179227241136199),(424,1638599),(425,112713432015001),(427,2039994),(428,6653437521059279943794691339001881),(436,544994935452770340),(441,8560226109437932511365),(442,132503903215776),(444,72542928694254735662645351),(452,14942340130748496445506),(453,1121524407165583400),(455,1144046262788374699),(456,1917132),(464,132506789388390),(467,1080978822956974221),(469,761192459732680849),(474,61963942288379895728021637),(479,105015910989958),(480,7140141070308490657255802391437329),(481,123706736386182),(482,132503030710406),(487,18445188629502782599727253331441336326),(492,911225422852347120575190532112),(493,12396716465226405969936),(494,2271867584580155762065474714730502),(495,1603343596529664068),(496,20106622175040151332010074816420978694),(498,15034212507),(503,1080987069898653896),(504,1008921229187940496),(505,8228238751057801617556),(506,1080987069898653840),(507,136904567201894),(508,842268249416818790),(509,58493130969887786348735114278743572510),(510,140200484757660),(512,104465886863513),(539,38387896287281848330412073),(542,15827855906080555753498),(551,871613154393567495822410063941),(558,12913153249393756520478),(559,12913288357932669026334),(560,125907303153820),(562,15034212510),(563,17047478430),(568,943348697831747054072993947737),(577,66497819940297229514932358),(579,990887036516016261),(591,15053020601789300105250),(593,126044536769815796773330994),(594,15237560103968790954021),(595,436896994691325960),(601,1396163717401862169),(604,8892375604548789969065),(607,7010586999660439797894),(608,2031751),(616,103669447779559916049842198),(617,131407277252710),(618,130857454583910),(619,130857454321766),(620,1071984267951915110),(621,127556637737062),(622,72844569857856033065599078),(623,130855172620390),(624,9150666052578913615975),(625,136904835899494),(626,128108474212454),(627,128108473950310),(628,1144045712696524903),(629,132506789159014),(630,132506788896870),(631,136904835670118),(632,136904835407974),(633,128106594902118),(644,140203907735654),(645,1396218151281295422),(646,10330573032681254363156),(647,9150634524630863642727),(648,100067035111527),(653,1878068122272751666),(655,1333121018260430886),(661,1603343596932341796),(667,1819515825397547024),(671,1085496168627871949),(676,131957302001836),(677,8707642418445713186928),(678,38387305919409498479984711),(680,1612350796187099206),(687,13503521126143666995246),(688,1085497267938001065),(689,13503584176538450182190),(690,132507192090726),(692,131407411535974),(693,132507191599206),(695,140203773485158),(696,140203772993638),(697,828762948092821638),(698,136904567357542),(699,125907571605606),(700,1144046262788374702),(701,9408924959464767225958),(703,7748752016770159237532205502390360),(705,4685981958111746252841),(711,9408924947917143515270),(712,58491204425743662153178129889919508568),(722,188574432247858),(730,1333121017790644232),(736,1121528812863422633),(751,1720444883154198590),(754,71938096822548198619160678),(759,22972247214591635689095172),(760,572023680713662556),(761,89469292346552836539359268),(762,14647012050793696116740),(763,1582191373794258791636246970105860),(764,14794766178158820032578),(765,15089733908562725355524),(766,15089787958356128956422),(767,11437445230550092947478),(768,25703686232),(769,3481897),(770,3547417),(771,124826276785102732720005145),(772,193140408490553001469529890820),(773,1193495687527440388),(774,1582206226354241226135316910358532),(775,3350793),(776,14351918195407746891782),(777,14462598659850004201478),(778,14610172612439680614406),(779,14794640053176776130566),(780,14499618279578013556770),(781,487302628405056773691409991461559163027462),(782,38387896287281850746650674),(783,19948530510336330769154052),(784,3219733),(787,3350807),(790,900816142943199364),(792,3514649),(793,106389641527147772021833753),(795,36876037982419176286134294),(796,8892402610752518905958),(797,3481929),(799,3252519),(801,3350823),(804,1337631218984419376),(805,1844890602695607746580),(806,3547433),(807,3219755),(811,1121526064956604518),(812,1085470326882803846),(814,250090486333004846809611403272),(817,3547445),(818,12349472831),(820,3449143),(822,93091752708836575162998804),(823,3547447),(828,1148550408681160838),(829,1764762774112797123438590556241924),(830,136904768544952),(831,3219805),(832,3252549),(834,3252551),(835,162183737049159),(839,3449161),(840,3481959),(841,3514697),(843,1076457628526428294),(844,277332120402588647808542720046),(845,14610298737421724516418),(846,32040076413534073967444034),(847,3481969),(848,15053020595190753755202),(850,263409273004556988532299159350387844598478189591920646),(851,3383639),(852,74961518225767689847283832),(853,9150427335406491336856),(854,3514711),(855,1058473471150235812),(856,14499618272979467206722),(857,3318111),(858,125907840114851),(861,105015240040582),(862,9408924974860010389606),(863,13355991172),(868,3514721),(869,10872717391),(871,15705145479),(872,130853226463334),(874,4464598510128710705188),(875,3449189),(876,4501514516274535235625),(877,1927600020921221156),(879,34156213174254881468973126),(881,3449191),(882,109962035494984),(883,108312969625734),(885,92369849450536),(886,8782501254870698537471383854850056),(888,23576378015458226969116678),(894,139648849444990),(895,125355198283876),(897,227057339220018),(898,229256362475570),(899,10872914052),(900,1253511),(901,10872717398),(902,100066430844982),(905,3088753),(906,89070643478552),(910,123156175028320),(911,131952268050544),(913,544994935184261208),(914,3416421),(919,3383679),(920,1085464278830760076),(923,105015642554502),(927,824242854113099878),(929,1720444883154165822),(931,136901547073638),(933,11544051844),(935,1105974),(937,1697917539570991142),(941,16711753830),(942,9408758320778647232614),(944,12550856874),(946,1085497267937640550),(948,170428463505446),(951,99135164195684672268935185),(952,9372026982013452468326),(958,17114194022),(967,6899866003371560403078),(971,89464975159887706387152913),(981,47152018080079915230937104),(982,6899879515820582477958),(986,36573585108039838046822420),(996,97318390186118),(1000,13577312605486161723409),(1009,828762948361257094),(1013,89464311009554755215458329),(1021,1085496716101468262),(1025,15386295984712573485092),(1028,1121496924140339334),(1031,15100878983),(1032,95668317429894),(1036,1031433177661751398),(1038,1523832),(1041,1148554806056788102),(1044,195728371114020),(1045,544994935318478884),(1050,1121496924140314758),(1054,842274296999182470),(1059,100616656625798),(1061,6752305561030741770342),(1063,7010591507109767258246),(1064,9150440844556307267736),(1065,1148519071861678214),(1067,15906676909),(1069,97318121750662),(1071,106393699882904331947155488),(1074,6899861494824130748550),(1077,125355869667365),(1079,1085496715363328102),(1083,1085493417767968870),(1087,1121527162589200486),(1088,94019519832167),(1089,13577312604388260651025),(1093,123155503849561),(1094,123158725075033),(1095,13208377720165357772847),(1096,12618009843414642122777),(1097,1067422938796097624),(1098,108210298332287599078989865),(1099,70124449807171928621891686),(1100,828762947891413055),(1101,23575861470592067547824134),(1102,3416373),(1103,99135496273106796059697160),(1104,69827109421148),(1105,2150158270771006118228631549427716),(1106,3481957),(1107,36573253062146761549037593),(1108,136905372393641),(1109,3383607),(1110,3383655),(1111,2941285),(1112,3088695),(1113,16711614617),(1114,3416445),(1115,17114579127),(1116,16712081577),(1117,846828064673706452040186118166),(1118,3375225),(1119,2547833),(1120,125732454640982939335729184),(1121,132503903248544),(1122,170428463505430),(1123,17114579131),(1124,34897455101274056738781216454837524235364073603078),(1125,66524144762900),(1126,1062944630822379665),(1127,108210298332287598609088534),(1128,118753497489429),(1129,10330793722806957973526),(1130,16712007833),(1131,109961364316249),(1132,13208364209366475661353),(1133,314473646385412901522735702038),(1134,106390158035981836828803097),(1135,12618036868861905264713),(1136,3449209),(1137,3137893),(1138,16711753912),(1139,38387896287285699708436560),(1140,36876222431866958167867472),(1141,1148547110884655206),(1142,136905372770520),(1143,127558718529700),(1144,2150158270771006118235229424582662),(1145,8560118009301034098824),(1146,14966554779),(1147,2548009),(1148,1337599329254555670),(1149,9408924955614798553190),(1150,855785096552456294),(1151,1062975419631304873),(1152,12483575940),(1153,129757943210185),(1154,136902688047273),(1155,842273747377504358),(1156,125907571646628),(1157,11879653488),(1158,136350314561656),(1159,206716306989143),(1160,1085495068377874608),(1161,4464548965585007542304),(1162,125355601133605),(1163,17114292378),(1164,990910678767444101),(1165,10330856800143534194713),(1166,7010605022307299950695),(1167,1387164214258638868),(1168,1044935730609332360),(1169,100617059377302),(1170,136355348521080),(1171,210564664885340),(1172,17114710199),(1173,1121520012542263432),(1174,1603338098971279396),(1175,169328481959956),(1176,2576128492272046993798200480104454),(1177,136904768561336),(1178,196271013724252),(1179,140200082071702),(1180,544992186539212836),(1181,8855337961076489511009),(1182,132506722279588),(1183,102816686727318),(1184,16711753897),(1185,57430765657765662059315344),(1186,8892362082203693588649),(1187,1148520721598955670),(1188,1031445275444060308),(1189,7416311779893550694536),(1190,14093884496543493054526),(1191,6789181034780524044424),(1192,70124191570778093102628966),(1193,102816619552941),(1194,55617303037778584380014728),(1195,13577375657532561612880),(1196,62870636617056572025176197),(1197,208914457829467),(1198,1720444882952634419),(1199,12101460469257547055121),(1200,108203546837467422882455593),(1201,104466155348131),(1202,1603411766384828452),(1203,100067035119783),(1204,71937211131094543377293334),(1205,905319193217540233),(1206,1085496718383685828),(1207,136904567431270),(1208,72846488526417377285423206),(1209,127558718136453),(1210,1071984266005733478),(1211,16175177901),(1212,38084041293688384998473734),(1213,855779048298905753),(1214,12550856858),(1215,136905372770488),(1216,10920936392636995239944),(1217,10920936392637465042980),(1218,170427993702407),(1219,206716306989129),(1220,11437445230550093021225),(1221,206716306792473),(1222,99136086609457797950652424),(1223,4464508400198784040980),(1224,136905372737638),(1225,855784545857069209),(1226,8892393603552794452113),(1227,136905372663910),(1228,169335864049684),(1229,84628054328766330044620820),(1230,421963096293697819982946981938112982286340),(1231,32644797613767974040444964),(1232,1071986469458206883),(1233,75264081857186408105836646),(1234,125907840041101),(1235,2292179710790117344050798605680708),(1236,6715317461001894699033),(1237,20871848024),(1238,19932323928),(1239,67707225415760481077239833),(1240,1148549859127025767),(1241,14966800539),(1242,2039961),(1243,1612349146651205702),(1244,108203546837467422882717769),(1245,1416262033555369941864609905887856646546309124),(1246,9150314730021503279224),(1247,11437373172956055093273),(1248,1582191373794443236556237485244420),(1249,1121528813467541702),(1250,255045572327589054522597621764),(1251,170427993604118),(1252,136905372401766),(1253,1333121018260430856),(1254,255046176679795860156679749640),(1255,104465954087081),(1256,12654862795317325643784),(1257,1481735960357691462),(1258,131957435752551),(1259,70125113957525223174881433),(1260,1396146123604959251),(1261,210015244501054),(1262,12618009845614873600070),(1264,6899875012220888047756),(1265,131403183644834),(1267,1085471976150343840),(1268,16175112393),(1269,71333523232275341658792070),(1270,13577312604388260913200),(1271,103367843549993459652222998),(1272,62870636635070971071570060),(1273,3088727),(1275,11437841569857289994281),(1276,105015642751016),(1277,136355617022072),(1278,95668317397126),(1279,96768365953177),(1282,140200283340960),(1283,11812470847),(1284,129757741424773),(1285,1085498365838729361),(1286,12986944728738331500553),(1287,1396172513494884393),(1289,74960411398606918941671576),(1290,311995044932295771764765736966),(1292,206716306989081),(1294,2576128491667288936085706539925510),(1295,9150404812460417876120),(1296,67078330269751),(1297,140203639267518),(1298,129205368479917),(1299,572023679639805974),(1300,995408229403304106),(1301,169335864090644),(1302,169335864860727),(1303,3137913),(1304,1058441031329284259),(1305,104466155413667),(1306,1396207697397170198),(1307,169331434749972),(1308,572023680378044504),(1309,140203706007647),(1310,1058471818326024355),(1311,4103509998749566658334531033603039021064503302),(1312,6789181034780523896965),(1313,63478101039937523131317251725687332870),(1314,12617996333166656675865),(1315,1612349146651205670),(1316,13208440776058035019814),(1317,1148519072331595936),(1318,136905372770487),(1319,56221839797618636775243934),(1320,4605276767211846636697727248446603419751333892),(1321,6899870508621260488837),(1322,140200283398314),(1325,132506520723620),(1326,63473212966840620113051787593081520194),(1327,3763460089245669244944),(1328,1338775219638260244997492724252676),(1329,12215083159),(1331,3763523139640452431888),(1332,1582191373794258791633498526580740),(1333,99136086609449551411879961),(1334,27649843288),(1336,227057674510386),(1337,12138353934861957496840),(1338,38387896287255459245973545),(1339,2695465),(1340,10920657160113913798661),(1341,10920801280799883427865),(1342,84628386437713650757304337),(1343,2150175607069896720337866078683142),(1345,1612345298226036774),(1346,279807698138960988214537822225),(1347,13208332683067693391913),(1348,1697908742471475222),(1349,14093884496544566927422),(1350,4103509998749566675668713971934376837274386438),(1351,15705145500),(1352,8458339274190385725309421787316233),(1355,1878060425020194852),(1356,1540282755513507847),(1357,128656552149046),(1358,900805694293991495),(1359,250093509865183132177553195016),(1360,1261056275853246471),(1361,16712007863),(1362,136904768323638),(1363,1540300898059354179),(1364,7140141070308564444235945855975441),(1366,10330856773201741160468),(1367,14093884496544566927454),(1369,128656552034344),(1370,227057338966066),(1371,25636626511),(1372,1585320401054588960),(1373,1459221259950268425),(1374,1612345296145399843),(1375,10920801276951391404057),(1376,1603340847750127651),(1377,118479416146543790589607942),(1378,124830999178612695540056105),(1379,12751994929),(1380,1612420069446180962),(1381,131957100478576),(1382,140200082071718),(1383,732949363068065809792615391240),(1384,1031443075413909657),(1385,10920927381589449711621),(1386,51509167028041400470556865141441429508),(1387,1860035030454681622),(1388,564532698138107373520033136656),(1389,51987721358538431929761808),(1390,202317723697231),(1391,170436516528135),(1392,89462023455653181838778389),(1393,614084756788930541569180901496),(1395,1711434936194138189),(1396,14093884496544566960190),(1397,84628386437721347741392904),(1398,84628054220671142089334792),(1399,752757008528440550333933027336),(1400,38387564200845929960104009),(1401,250093812170447533423001124868),(1402,1603340848153272388),(1403,1333126515751460900),(1404,12986944727638819987479),(1405,1860053723763269682),(1406,7379517314305567694857),(1407,14093884496544365551703),(1408,2892057),(1411,1932095923094741014),(1412,119307481849976),(1413,115463853326514027334213663),(1414,2941239),(1416,279807093454690226723447029777),(1417,16711876791),(1418,72846488485888830138253452),(1419,212947450041573385342862540804),(1420,125905692565638),(1421,8892362062961031872645),(1422,314470925933361365286138486806),(1423,16711983305),(1424,102261494194247),(1425,16711950520),(1426,15237474524030059487254),(1428,16712007849),(1429,628940037776913478527738871934),(1430,4464575988282283450441),(1433,13577312605487772540976),(1435,1860038329056813126),(1436,3088737),(1437,12618469214426132832278),(1438,1603340847884836905),(1439,1697917539571220550),(1440,16712081609),(1441,3800421132487614603289),(1442,9187509983536232071320),(1443,1720444884026638427),(1445,172882219810333074156350774793441548378118),(1446,2576170576490284032236265043787782),(1447,15237582624166085443646),(1448,106389641527148872540430368),(1449,1338772745269375909803418336673796),(1450,1603340847750348841),(1451,13208440776058035019846),(1452,99135717634043377827258376),(1453,1612380483202375750),(1454,111225861386506744732852297),(1455,75264081708555525170733222),(1456,2576145827663652890332513010057222),(1457,13577312601638340780073),(1458,2150185509078721673959301611405318),(1459,136904567095465),(1460,1657386792527208457),(1461,855785096552390815),(1462,1603343596663906345),(1463,15827770334388765138966),(1464,8032705742153564118512365650313222),(1465,55617340003333672759754888),(1466,3800484182882397790230),(1467,119687567288492211101597762),(1468,12618144970096973111318),(1469,8117387135535851692180),(1470,3984960646211910893609),(1471,973114565064546966433114931204),(1473,12483739699),(1474,196819494387719),(1475,51513264129248584031846933647941877780),(1476,12986944728738331762705),(1477,14647169694374115295238),(1478,1612345298024538159),(1480,65288746528717261757423752),(1481,132506990715081),(1482,8892362086603887812806),(1483,13208440776058034995238),(1484,8377615653206264646237710774190130),(1485,106389641527148872808988745),(1486,1387164213318983699),(1487,140200082071728),(1488,314473646385444452011713732697),(1490,990902432094724249),(1491,10403119255),(1492,4685981958111746555942),(1494,14093884496543492849695),(1495,65139919988403118505392991128179048454),(1496,1603343596663906340),(1497,84628386437731242943365137),(1498,17114734767),(1499,102816686727344),(1500,7140141070308564444235945855991825),(1501,9408839381174296338594),(1502,855786745887121560),(1503,127558718095469),(1504,2924887),(1505,8855337969872582533217),(1506,2474709016915526179426884984913945),(1507,140203705983159),(1508,4058770141607484768297),(1509,210015244632158),(1511,2924855),(1512,13208332683068834390054),(1514,12618144956902229598230),(1515,918828891447042180),(1516,842274297670394025),(1517,102816686727334),(1519,1416251144520013906949958525865317793982971910),(1520,756674562896945192),(1521,50779570405772536815624232),(1523,51509674117993261889263145027350167556),(1524,74958086829595815662329929),(1525,1080978822957408400),(1526,139653681873022),(1527,1603336999258365957),(1528,12101964894407857209411),(1530,1116981778298609784),(1531,104466155430061),(1532,855786744947392668),(1533,10805772439),(1534,136355146989688),(1535,15705145530),(1536,15705145516),(1537,17114579007),(1538,104465886814358),(1539,14647012054643261980678),(1540,16711950519),(1541,136905372541112),(1542,15237582624166085640230),(1543,3088713),(1544,132503366246454),(1545,130307900031163),(1546,6899875013320668119180),(1547,9150418326557834846357),(1548,6899861494824130789510),(1549,1085496718383685796),(1550,15772115119),(1551,1396168115448373279),(1552,84628386437713650757320721),(1553,1720444884831944751),(1554,1032550196310799577941149106214),(1555,1085498367650930864),(1556,17114292394),(1557,3448953),(1558,2068969203979851894350259825983492),(1559,13208364209366676987945),(1560,21103786607843360405955800021114101766),(1561,93091752708836575162957844),(1562,314473343784951064844527091753),(1563,99135496273106796059893777),(1564,1603343596529418276),(1566,918837135837806678),(1567,7969849226587675009158),(1568,544992183921860649),(1569,106390158108042179981795401),(1570,1400675016026652708),(1571,6899870508621260685452),(1572,779215655341932700),(1573,72542928694232192385818678),(1574,1630311),(1576,1582208708279871308746537518120969),(1577,1603336998922854436),(1578,2271899778577406285425517808394277),(1579,2760969),(1580,13208364209366475726895),(1581,277332120255001184419984195630),(1583,196819964190787),(1584,38387896323316145659248702),(1585,65288783422205408773832849),(1586,10920801280799883444249),(1587,195720318328899),(1588,973114565064578500976355360772),(1589,729669461498568728),(1590,1031445275443667077),(1591,12618144953603694714950),(1592,123158724812825),(1595,1008895387510153312),(1596,1477229061658451975),(1600,842268248611332230),(1606,1022657253912948187419279147012),(1607,206716306907209),(1608,842273196816441398),(1609,4888575758291153446160486982844550),(1610,59152694558651509091994531376534700036),(1611,32039855021072293331976208),(1612,1067457577842213031),(1613,1148520721666203814),(1616,125907236135076),(1618,15705284765),(1619,8264983613270490382432),(1620,12617991831216364118038),(1621,519972560380924870417445831067690667737094),(1622,124826276857168570947543062),(1623,6936836652629889282319551539036176),(1624,1603340847750209572),(1625,7261835532766731215143489757323300),(1627,12618144956902162227225),(1628,129205368479907),(1630,71335294169246013408247942),(1631,1067482316853608582),(1632,103367843486943064869093398),(1633,842262751053283352),(1634,8892402627796157202577),(1636,208914390753372),(1637,18777495598732707710884511605890203654),(1638,1031445275443699845),(1639,10920981420936486068232),(1640,10920981438528873611281),(1641,13208377720163478659113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2432985,get4 s2432985 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2432985 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60c4b78b430e15 0x1bac3a781130dca 0x10c020892b0e2a 0x44e008800d0982) (w 0x1bac3a78b431321 0x10c020892b0e2a 0x44c38f89c30dca 0x4400680470982)) (q (w 0x203c008800d0e16 0x1c2a021c4c10852 0x34021871d0826 0x2d0c3ae41138022) (w 0x60e37e89b50e2a 0x156458882ef11e1 0x97c22084430aa6 0x1c5447488e701d2))) (q (q (w 0x114c01a89b50a62 0x1d7c01b85c304d2 0x1d3c38584c10eae 0x1c741e881130dd6) (w 0x60c008800d0086 0x25c3a78047008a 0x44375870b0982 0x1fec3674035801a)) (q (w 0x11438487151686 0x1bac04b874f008e 0x3401a871f0e16 0x311415b40358022) (w 0xdc4194829b035e 0x2d040e9849507ea 0x2d1407486ff0eb6 0x11c02087090e2a)))) (q (q (q (w 0x1bac02180970122 0x1b94216874f0e16 0x1304008800d006a 0x11427884da806b) (w 0xde01a84c1008e 0x1c2a020c0990069 0x1b9410f8037066a 0x1c54021871d0a0e)) (q (w 0x4400680350e12 0x4c006c0410982 0x37444c8b4e8023 0x11ea009c349164a) (w 0x201201ac457028e 0x1e8a01bc7a31822 0x282020c7f31922 0x9340c3822d047a))) (q (q (w 0x49409787c9076a 0x341d183ad00ee 0x1161a58abc8087 0xa22023c4e30975) (w 0x304c52a823b04c6 0x24600682cd1936 0x304c11d8ba7128d 0x246048897d14aa)) (q (w 0x2b2c38f83ad090d 0x254c60987b71022 0x24600680911466 0x25e00683c31409) (w 0x25a04cc85b05b9 0x2b2a04bc241045a 0x67c0234113875a 0xf920c1c54913c6))))) (q (q (q (q (w 0x2b2c1d48183012e 0x17a448b8c291362 0x25e17d8a230bce 0xc720c1c3e5122d) (w 0x121404cc31b0132 0x245c0b081830856 0x3417d8091012e 0x4ac06a80988307)) (q (w 0xea40c1840311ea 0x288c0b08acb075a 0xbec0488097122e 0x24617d85e9001a) (w 0xefa04bc00d0141 0x341e24099801a 0x60e00686968143 0x12fa0c3c00d04fd))) (q (q (w 0x342c7421f801a 0x9fe00686ba84c7 0x1e3a144c00d0e6d 0x343d64335801a) (w 0xea600687c8868b 0x1cfa1dfc00d0fc5 0x3458c43c3801a 0xf960068808878b)) (q (w 0x208a242c00d1021 0x3442344bf801a 0x1526006884e8983 0x216a2c7c00d10a5) (w 0x3444b4697801a 0x43e006810e8d77 0x212a367c00d13f9 0x3461f46e1801a)))) (q (q (q (w 0x1cde00689708e13 0x5da39fc00d1925 0x343734177801a 0x1d3e0068c808dcf) (w 0x32fa3abc00d1831 0x3433c475d801a 0x1d7e0068cbc8cf3 0x1642241c00d0905)) (q (w 0x344f54591801a 0xc2600683088edb 0x20d232cc00d0cb1 0x3441e4775801a) (w 0x1e3e00688648ef3 0x15ca0f0c00d03c1 0x24440d400d801a 0x15ce2a28aca8123))) (q (q (w 0x4fc242822d0fd9 0x3642918acb0762 0xec629187b70226 0x1edc06c811300e1) (w 0x44e1d882e10132 0x1d72291c0d902bd 0x1d0c433475d80e2 0x1c843978c1305d6)) (q (w 0x10fc22488710ba6 0x221c2e1815f0eba 0xec408985290a46 0x1edc00787ec8227) (w 0x44c291c71f0763 0x8c4007815e8227 0x244089881a82bf 0x44e14989f08123)))))) (q (q (q (q (q (w 0x1de40bb81790751 0x94c053860c82ef 0x283c0a689830b6a 0xa4e0e9829b056e) (w 0x25a306c3b11035 0xc6c12e8157017e 0x227a05fc2f5176e 0xbec1fe47ad80aa)) (q (w 0x1f8e16c8b668f93 0x25a3fdc2d90e8d 0x8b404b480981e2 0x204616888fc901f) (w 0x1a5a0fbc2eb03ed 0x208e18b82e3024a 0x4a41aca2f0b55 0x22b42aa834916b6))) (q (q (w 0xc8414c8288907b 0xa22423c2cd0636 0x1b3a425c8fd00c6 0x213e423831905fa) (w 0x472429c00f18ed 0x10bc568485b8d9e 0x62c17e821e90cb 0xa2410f48978d9e)) (q (w 0x20f4536421f80c6 0x22662728902907b 0x227e42781790141 0xea411f81250905) (w 0x31dc09f48f5868a 0x26403a800f030a 0x170c2ee492b8f62 0x25be16b89d6928f)))) (q (q (q (w 0x136a4b8c1c709b5 0x98a4c1c0e9146a 0x13bc2de4991890a 0x275e1a488609387) (w 0x1aee27980690d75 0xb024efc18b18c5 0x26441fe49e58512 0x14f412543fd976a)) (q (w 0x329c3f3424b846a 0x27ae24a87029323 0x1db63f389770ed9 0x121c12282351949) (w 0xa1c38e81bb00ee 0x1c724bbc7e7001e 0x12143ab812d14a6 0x20544bb87e7001e))) (q (q (w 0x259447d49778f62 0x212c26e48fb932a 0x794086892289bb 0xbdc18c410d8d9e) (w 0x1de40ba84850752 0x90612083449097 0x5d424283a91829 0x26561a2824492cb)) (q (w 0x1ffa3e8c2750fa1 0x1f340e381d300de 0xbec4d849f192ee 0x26440e089649363) (w 0x3c63b874f027e 0xd1412349918fce 0x329411a853d078a 0x26724c8c7e71322))))) (q (q (q (q (w 0x17cc3c981c704ea 0x212441388d509ae 0x14c44bb87cd1582 0x9d45618ad48be7) (w 0x6bc5ce8a7b0016 0x7c44aa48d58536 0x23543c982db0302 0x2b042f984ef1072)) (q (w 0x198c32686d712c2 0x1cb439388ab115a 0x29d42e988730e42 0x209c3b385c31142) (w 0x6bc2988c771092 0x25dc3e6899110da 0x1ffc14d8015087e 0x9c12485210ec2))) (q (q (w 0x8d41a28077048a 0x1ec4007871d194a 0x21d22f9c7e7102a 0x329411a85f31852) (w 0x17ce3f388150f62 0x209e2438bf70909 0x3c2f9892b0e3a 0x17ce3f387b1102a)) (q (w 0x24ae0e081b90e39 0x21c21fbc3f7008d 0x21d24c8c5f31682 0x102c22685d90bd6) (w 0x17fc46782eb0a9e 0x1c3c45586a7115a 0x218444580e90b5e 0x1e4c4bb87cd03a6)))) (q (q (q (w 0x17fe4c888730ffe 0x7c455864d0525 0x24e4465870f0e36 0x21243b381af0b56) (w 0x1f344c8887306aa 0x1ffc2ff80f712ee 0xb3442745ff90da 0x17cc43887e7051e)) (q (w 0x1db417a88c2909f 0x17fc14787b1102a 0x17fe2f988710fce 0x1f9c3d888531029) (w 0x21d644685ae90a7 0xd6e4c0835b150d 0x1ffc02c884f0f25 0x1c4439284ad06b6))) (q (q (w 0x22b438d864d092a 0x20e40d788750e1e 0x25dc3e6886d0bfe 0x153c4eb84c8909f) (w 0x213c10182710b2a 0x19343928b3d0a52 0x1c3c38d8711115a 0x169c28781af10ea)) (q (w 0x25dc3e685f310e2 0x17fc41c886d092a 0x27344f88814909f 0x21cc43681af10c2) (w 0x20e44bb87cd00b2 0x21cc2ff82d50f26 0xb6c08d4875909e 0x27343c980490862))))))) (q (q (q (q (q (q (w 0x2dd406e88611686 0x6bc43a87ff03a6 0x20e4429884f10e6 0x25dc3e6886d0bfe) (w 0x46c47688728237 0x26ba2ffc5f310e2 0x17fc21887931546 0x21cc27a89770f9a)) (q (w 0x2c7c2f988710236 0x2e4a2ffc11b10e6 0x1f9c2f988710a82 0xf1c14785988f27) (w 0x153c25e832906c2 0x17cc4388541099e 0x22b41a4888d0fce 0x323c38c86930e1e))) (q (q (w 0x17fc08d87931072 0x1b0451c845e8fff 0x17f41bf8399072e 0x2b5c46f814f07ba) (w 0x323c38786a70692 0x22342f988490ece 0x46c2ff87931072 0xdfe4bb87cd03a2)) (q (w 0x17cc43885410979 0xdfa1cbc11b0fce 0xe5c194836112be 0x1a4c1a4888d0ffe) (w 0x1e4c41c8c8f0e32 0x1f9c49585ff0236 0x24e208dc8610236 0x195413c435b86b6)))) (q (q (q (w 0x121c38e437f8156 0x3c3b6886f194a 0xa3c08d87b1102a 0x46e3f385f310e2) (w 0x17742ed82ed1439 0xf7646e87ae872f 0x120222fc50d1759 0x16121e4c3c90886)) (q (w 0x1d6c1a845f38df6 0x2dc42218b768bff 0xef426446559572 0xb3c56646c18772) (w 0x1d9e20488448e3b 0x22f23b6c41911bd 0x1ec63608793915a 0x323a3e6c29512dd))) (q (q (w 0x21143f3c76d13e6 0x15043f047ff9066 0x6e436548159726 0x14a425e87e10382) (w 0x16ac38b869f0b0a 0xedc19b881510aa 0x1ec424a884d077a 0x2112365c3bb0ffe)) (q (w 0xb6c42c47b1882e 0x1b2c42c88b30d96 0xadc07488448fff 0x74c26786e90cde) (w 0xee42dd82d90f8e 0xa6c58987f9077a 0x1b2c42c8b130ff2 0x10a442c48158f1a))))) (q (q (q (q (w 0x1b7a40ac8150d96 0x21544268531092a 0xee41db850309fa 0x1b2c42c8b29077a) (w 0x3a4268840e8dbf 0x21141dd83bd0772 0x24cc16787f903a6 0x1e343d887c70f1a)) (q (w 0x21342988bc889a3 0xee428084fb10aa 0x13443658859077a 0x1f1c08d86cb10b2) (w 0x1fe2268c8150dbe 0x71c0e9885d0e3a 0x22b439784cf1796 0x108402c83650d16))) (q (q (w 0x1b7c3e384d11066 0xeec1de83b9076e 0x46c3c686cb10b2 0x46a268c7ff102a) (w 0x13443a3468b9812 0x274c53546cb85b2 0x2c8c08d884518e2 0x98427788551066)) (q (w 0x26d43c683bb0772 0x1b7e36587c709a2 0x16e2219c4330235 0x13443ad46df8dbe) (w 0x3a44e8840e8e3b 0xeec1dc83b70836 0x1c7441980590ff2 0x26d43c686cb0f8e)))) (q (q (q (w 0x1b2e36f82cf108a 0xd9436fcc0f0b5d 0x211238ec42500b2 0x1a9c3b347478832) (w 0xeec1dc85ad0e1e 0x1d1c36588590ecf 0x1ec636588590e8f 0x12123e3c7130b09)) (q (w 0xcd2131c263176a 0x46a3fcc09b0126 0x62408d4427884e 0x10a6214811a8313) (w 0x46a215c42b0235 0x111c08d44498892 0xf8e1f1811a888f 0x46a231c4630235))) (q (q (w 0xfa408d43e787ce 0xfb61f6811a87d3 0x46a21ac4350235 0x5f408d418f831e) (w 0x5ee0bd811a82fb 0x46a0c8c1910235 0x124c08d418d831a 0x1226244811a8927)) (q (w 0x46a246c48d0235 0x122c08d448f891e 0x46e248811a8917 0xfba232c46908c9) (w 0x11a41fa43ef88d2 0xfc623483f087eb 0x64a21cc4690871 0x10bc48c419388d2)))))) (q (q (q (q (q (w 0x124627c84b888d3 0x44a006c2cb0019 0xb5c4ef41138316 0x1ffe0ac8b6a8973) (w 0x1f3240ac2cf1495 0x24c39f47cd8a0a 0x20e62108bb28e7f 0x227a3d6c4210f59)) (q (w 0xbec1fe4849859a 0x137616b84dc87fb 0x2d4a086c2d70219 0x514585484f807a) (w 0x1b6e29886da90a7 0x325a430cadd1191 0x30ac37d486d882a 0x16761f3859c90e3))) (q (q (w 0xee61dd83b9166d 0xef42e188350bb5 0x16ac42c43bb8776 0x226456c48738d96) (w 0x22c04285290a62 0xe141c1837b011a 0x1ec63d8883309a2 0xef41db87c710e5)) (q (w 0x16123d8c8550f62 0x14c41de83b710e2 0xef61dc870e876f 0x262a3e3c70f191d) (w 0x1e3441983b90e1e 0x10ac2138859108a 0xef21dcc4110852 0x21641decc8f0832)))) (q (q (q (w 0x1e361dc87b1132e 0x21c61f184470911 0x22c042878d192d 0xe141c1837b011a) (w 0x249c55b478d9066 0x17ac294885d0b86 0x24442b2827f0b26 0x122408d843f0722)) (q (w 0x21c43c684eb07ce 0x1f1a13fc7b10772 0x134413f43b9915a 0x10a4476885884ff) (w 0x27a4419874710b2 0xedc42644d18f62 0x125436043b789a2 0x15ec0c387e08b27))) (q (q (w 0x217445684630b26 0xf9c2d583bb0e1e 0x215413f84d1109a 0xef4419427f876e) (w 0x124a13fc84504fe 0x1b2c42c43b7888e 0x1d9a13fc27f0777 0x234045808510da)) (q (w 0x9fc1c2838306f6 0x31345a240858776 0x23659c847a8117 0x9fe1e886df06cd) (w 0xabe2d182af0999 0x1faa1bdc849108d 0x214304438391ee 0xeee04289c0870b))))) (q (q (q (q (w 0x28521dec0851389 0x21430a44d1810a 0x164e042869a8af7 0x1842304c08514d1) (w 0x2140474611810a 0x184e0428612811f 0x17f230ac0850c2d 0x21435045fd810a)) (q (w 0x1a6e04286b08c2f 0xe222fcc0850bf1 0x21434e4389810a 0x22604280888d3b) (w 0x2b0a350c08511e1 0x21456a46b1810a 0x5c604281708d83 0x186a365c0851519))) (q (q (w 0x21433d461b810a 0x1b7e04289788cf7 0x2eba2fbc0850bed 0x2145ef4747810a) (w 0x1e360428b4a8ecf 0x2e623d8c08516c9 0x21444d47c7810a 0x5be042816e8fc3)) (q (w 0x2bca378c0850de1 0x2145a64833810a 0x211e0428c54908b 0x2f9a424c08518a1) (w 0x21464a484d810a 0x216604288a290ab 0x332a42ec0851955 0x21410b486d810a)))) (q (q (q (w 0x8560428214842f 0xa4a439c0851375 0x21446a4293810a 0x21d60528170810b) (w 0x16da445c54f09a9 0x111c54d488d8852 0x176305805c9133 0xcbc305c6810b25)) (q (w 0x64414c831c9137 0x29ec53b8a6a8533 0x228e0af8010913f 0x22ce19b84491749) (w 0x149c464c19f0dcd 0x159460d896d0a72 0x170c41a8a8a91ab 0x256c2218592906b))) (q (q (w 0x2b0429585f50506 0x198c39288b5173a 0x108c50c871b0e22 0xc640c8809891bb) (w 0x19c10e48df8ef2 0x1676282859c80cf 0x16d21c1c383141d 0xc72478c29b11f2)) (q (w 0x2ec01448f78312 0xa61f3836f06ee 0x20aa05dc3ed0235 0x28bc2ed436f8a62) (w 0x5f40c8809686ef 0x23e60c385989057 0x2642ee83ed0a9e 0x1352488c2eb05f2)))))))) (q (q (q (q (q (q (q (w 0x644006491986a2 0x58423249278512 0x141c21985be9257 0x10642298b2c8a0f) (w 0x5d417c831c9267 0x25be04c82e085f3 0x161422683c70911 0x2cfa244c555155e)) (q (w 0x80a4bbcc8f0692 0x1ba025c2750096 0xf7a4bccbc71592 0x25da4c0c5310e46) (w 0x265a4c8c5190a2e 0x14c66749978852 0x6c60d88a78933b 0x1bf24d7c44b17d9))) (q (q (w 0x2cac24282f7104e 0x25a413c9af001e 0x93411683a5018a 0x1bf401883b5004a) (w 0x3c03d813b024a 0x23d4413878f17da 0xc43ae4025935e 0x8d403b89950ebe)) (q (w 0xed600780250dfa 0x1b4a3abc12f0ead 0x1c245b682eb0576 0x3141f7842d10fe) (w 0x222460e833503de 0x20c43bd844911ba 0x14842948015068a 0x14ec4438027034a)))) (q (q (q (w 0x1f5c3af853d10fa 0x1dc4ca87610376 0x941c686fd046a 0x7be1da8757001e) (w 0x255416d836f1111 0x1d5c0f7879d087e 0x9c43e8887076a 0x14f429d81a50062)) (q (w 0x1bf403b875f132a 0x9411a87610ff2 0xa3403e4025801e 0x14f41258247097a) (w 0x28b410c407d846a 0x1da406e81c70756 0x1c6c4558663118a 0xb5c03185ab0e1e))) (q (q (w 0x3840e5800a83df 0xaee1508c690566 0x15ec1dd86850089 0x24ba022c0e901ca) (w 0x1eea19ac1ad019e 0x963f8881f004a 0x2f6a1a2c0a50dbd 0x2d421d5c2cb03d2)) (q (w 0x21d408343b59602 0x249c18c4709820a 0x2e223abc2cb052a 0x63c18f475d88a6) (w 0x79c36783168ef7 0xb5c14a84ed09b2 0x2ee23c7c7b70a9e 0x2bba3cec4530eba))))) (q (q (q (q (w 0x184423f865106ba 0x1e3c3cf879d02de 0xac42d5871b0c9a 0x3dc3b684090816) (w 0x1d041aa83510832 0xbac57f84531846 0x1b24356894d05de 0x5bc5a8833b108a)) (q (w 0x3a4158877f0f3a 0x114c364871b0c9a 0x1d0438c87a70e5e 0xbbc2d5870f082a) (w 0x1054229840b05da 0x1db62d5870f0d4e 0x216434c80210095 0x11e41b3839b108a))) (q (q (w 0x9640e58849079e 0x172407680eb0566 0x102c2f0895d0b96 0x1e9c10a876d129a) (w 0x22b435388ab0e82 0x1c6c326870f0e5e 0x16ac38c86c90d26 0x11e2025c453082a)) (q (w 0x1cbc3a143cf815a 0x172c387890e8b97 0x1a4217811e8b97 0x167c2618afe80d3) (w 0x1cbc35384530812 0xab6156840a8987 0x1a9c45684c3184a 0x74c2d9870f0e22)))) (q (q (q (w 0x3a45448a188d33 0x2aa23b6c453082a 0x1e3e22984150eba 0x2d4240fc5170abd) (w 0x2a6438c86c902de 0x209e229870f0d4e 0x20c65b0816f0675 0x1c3c3538827195d)) (q (w 0x2cec26c484988a6 0x11ea43ac1c70562 0x153c26b43cf879e 0x114c20a869889af) (w 0x3a40b746998b96 0xf6c1a6847f1982 0x1a8435186890ab6 0x114c30885fd16c2))) (q (q (w 0xac4263840e869b 0x22b438884c3184a 0x16b438786a7055a 0xf6e20a84530b96) (w 0x5ba207c2810d9d 0x105423d83cf148a 0x172c17682ef08a6 0x1f9c62d87028d47)) (q (w 0xbb435184410886 0x2a9c38c86c90bae 0x1c3c35382ad1532 0x105422985cb0b5a) (w 0x12e025879e8baf 0x297c26184c71849 0xab445682ed05de 0x31aa156c4530d4e)))))) (q (q (q (q (q (w 0x131e3c3877f1986 0x10542d6870f0c0e 0x1e643ce88488c0f 0xbbc27984eb0f02) (w 0x1b2438d864d05da 0x1db420a85ad0e32 0x1e762e58a270562 0x5bc4ee833b0699)) (q (w 0xbb41778453055a 0x1dc4b242ad8d4e 0x3c38a8373090e 0x284a19dc3c70f06) (w 0x49404b825d03ce 0xcec23f81690272 0x102212ec54f09b2 0x1e7412e433b868e))) (q (q (w 0x28c19d82eb0b4e 0xf3c21f87870efe 0x2b7c3978bcb055a 0xa6c53882ab1156) (w 0x1c6436485cb0e22 0x1a9c303876d0f16 0x105422985ad0e1e 0x974261870484bb)) (q (w 0x1c3c2e1829b0e22 0x209a12ec4150b5a 0x114c20a83d1013a 0x175c38c86c90d26) (w 0x10e421f84030652 0x1db412e83550d46 0xbb417785a70c0e 0x1c6436486a70b96)))) (q (q (q (w 0xaac14d88ab15be 0x1c3c39784531796 0xc6a04ec4150b5a 0x5bc23d425d85ae) (w 0x211457f433b879e 0xd3622983d71062 0x206a1b9c0eb0815 0x10263db87ed11ea)) (q (w 0x136618e82710d96 0x21ac34c83a11279 0x175e3a781a50f7a 0x6bc40b85410ec9) (w 0x6943ed87c10d32 0x3542eb813e8c0f 0x10fc2e884d90c0e 0x110412e87170d3e))) (q (q (w 0xaac4558adf0676 0xbbc17687190d92 0x16b43878a7101ee 0x27420a84530536) (w 0x21da2ebc5cb05d6 0x181e48a87a90d32 0x175c3d0804b0f3e 0x11042e8825d09b2)) (q (w 0x27407b833b087e 0x2b7c22987190d92 0x1c5c34f82ab1156 0xa6c2d6870f14e2) (w 0x172c17582ef05da 0x21d40fd45d7882a 0x1a64506875d09d6 0x12c3cf82ad0f52))))) (q (q (q (q (w 0x29c435387110b96 0x1c64364871b0c9a 0xaac14d88ab15be 0x2f2c2a7809d01ee) (w 0x16b4387872f08a6 0x19343c741fb882a 0x16b438c86c90e36 0x5c10142ad882a)) (q (w 0x188432880d104f2 0x193415686b10c22 0xbb415588ab15be 0x27407b85cb05de) (w 0x1c3c35383730536 0x1c6c331892f08a6 0x1baa068c4150b5a 0x1ef43e0800f090e))) (q (q (w 0x15f42eb81fb01a2 0x1a7c175825d09b2 0x11042e8843f0e2e 0x27407b833b14e2) (w 0xa6c38788ab15be 0x16b438c86c90556 0x114c2e582ef05da 0xf6c2f240d1882a)) (q (w 0x1edc142854f05d6 0x8b40b4847f069a 0x110c22087a10d9e 0xaac4558adf0676) (w 0xbbc17687190d92 0x29c407b872f1796 0x114c14d85ad0e1e 0x27406881810f4a)))) (q (q (q (w 0x7ea13cc4150b96 0x9e4025879f0c0e 0xd340c087a10f6e 0x1104068816908fe) (w 0x27407b833b0886 0x1cbc53886c915be 0x16b438787191156 0x172c17782ed0536)) (q (w 0x12e155841508a6 0x32c4a4843f1141 0x240c0d28529125e 0x1c6c33184e50aee) (w 0xdcc30f40d18b56 0x72c02b8051143a 0x14cc2c081fd0406 0x1462a987410f4e))) (q (q (w 0x28e421f8c6d1145 0x3dc49787a500a2 0x12c215864d0d4e 0x1e84387814b0832) (w 0x1462d5871b0cc6 0x8c451981f70345 0x22ac63687070f4a 0x68e0d287a10e1e)) (q (w 0x111c547807d0f49 0x1e8402881a50346 0x146025842b0b56 0x1443db83a109a9) (w 0x3443d483510a9e 0x15ea028c04b0856 0x2444461407d980e 0x2d5461c85290f6e))))))) (q (q (q (q (q (q (w 0x10fc25141a38b86 0x1e840d183290806 0xa6c21585c30f4a 0x22d4392870f0e5e) (w 0x63c0fa89150e22 0x198c3d9891f0196 0x146a0d1c5ab0e36 0x1440d141f78b92)) (q (w 0xf9c5ca40518096 0x12543d487b3086a 0x26243db8c25186a 0x144626855503a6) (w 0x22ac388829b0096 0x1462d5870f115a 0x233c2cf84070bb5 0x22ac0e984cf0996))) (q (q (w 0x16ac387872f115a 0x14641ce884683f7 0x7f451c858906c2 0x46c138843f078e) (w 0x1164203831d091a 0xbac0c785db089a 0xa6c3d382b3138e 0x1934387872f1156)) (q (w 0x1a7c38c86930e36 0x1ea420c85ab0e2e 0x68c02881fb01a2 0x46e2cf804b0856) (w 0xe0429684451471 0x1ac213cc67f0c32 0x2a3a13cc2790fa2 0x1edc1d0887111aa)))) (q (q (q (w 0x176c226845904f2 0x1c3c39787410bba 0x12842d587170d3e 0x7ec06887a90832) (w 0x12c21581a300a2 0x1c0c08d81cb0b3e 0x16ac387829b0b86 0xbac0f7809880a3)) (q (w 0x63c3d0828712f6 0x12c028879f0f4a 0x102c22c869c80a3 0xa9c38440d198a6) (w 0x22ac46282ef05da 0x16ac38d86050e1e 0x12c3a080e9083a 0xc6a08dc0510efe))) (q (q (w 0xb74029810902d2 0xaac2d381f50bee 0xbac4e386050f4e 0x1c6c38788ab118a) (w 0x16220d1c77f0b56 0x2b41ba87b713de 0x1a7c0b481710156 0x1e7c35382eb0e2e)) (q (w 0x1c2406680cf0346 0x1d0438d860505da 0x1c3c45588c505de 0x1dfc074841d0b56) (w 0x12aa0f7c04b00a2 0x15ec2fa81990a62 0x1554279887483f7 0x16243d4854f0bb2))))) (q (q (q (q (w 0x2a605380a900aa 0x1ecc1a881d51031 0x15ec0fd83550bea 0x1e9c3db80a9070a) (w 0x71c38b869f0e4a 0x1e7c3538711138e 0x334067811b0346 0xbbc3a082ed0e12)) (q (w 0x12c38788ab118a 0x1c6c30281ef0212 0x1dfc074841d0b56 0x77c62440a980a2) (w 0x844123411b843a 0x8b4137811b0b1a 0xc640be80970f42 0x2a414a83750532))) (q (q (w 0x1e7c0f781090092 0x1c2406680cf0346 0xbac17782ed038e 0x18143d288c5138e) (w 0x16ac387871b1156 0x1443bf80e9083a 0x123a028c04b0e82 0x2a604c83ed08ce)) (q (w 0x62414a837505f2 0x2a418e411b8892 0x2a6224818905f2 0x2840928c170271) (w 0x196422481890152 0x107453640a98236 0x142c3c388ab0237 0xfcc24641a38556)))) (q (q (q (w 0x77e224842b01aa 0x6240ef82eb0345 0xaac2ea804b0152 0xb7418d41a38b4e) (w 0x6240ef81a306ea 0xaac2ea804b0152 0xf9c24941a38b4e 0x107445341df884e)) (q (w 0x45a0fdc29b03df 0x42030c0d700c2 0x7a436840d78672 0x9e61f480968423) (w 0x5ee0c6817b012d 0x6361ce839906c1 0x47c08b82cd01e9 0x100c5f58093017a))) (q (q (w 0xe341f7842a8127 0x17c08f82110af2 0x1aec0088031005a 0x62c04a86e109ba) (w 0xb4440883010786 0x6d41d587da81eb 0x18c1e140f581ea 0x86207ac0f50423)) (q (w 0x7a437080f50422 0x11942f640f585a2 0x12e440481188423 0x432142c6cf05a2) (w 0x1eea006c00d081e 0xa2415f410d9276 0x34168820500c6 0x4541628bf4840b)))))) (q (q (q (q (q (w 0xb4449186cf040a 0x1b3c102811d0862 0x138208ec2d11246 0x1fba102c90d036e) (w 0x34018890d036a 0xa66168811f0b82 0xb54486820511e5 0x1a5c1aa80f50532)) (q (w 0x47c018811d01e2 0xc5a08ec00d05a2 0x225c08e42058512 0x1304584411d843e) (w 0x258c006411d823a 0x1b3c08a429985ea 0xa1208ac2d11246 0x2434018842f17b2))) (q (q (w 0x210400682d10532 0x216a08ec81d023a 0xb5408e42859246 0xa661bd84e0823b) (w 0xab607a811d0b4e 0xab2162c00d036e 0x3416286e5037e 0x63c215811e855b)) (q (w 0x340df829885ab 0xa6608e85a701ea 0xd3608e893301e9 0xa241f6802b0925) (w 0x6d40db84e10ef6 0x4742d380f505a2 0xae0c7800d041e 0x63c3bd80bb0511)))) (q (q (q (w 0x1c7c0098a6c8177 0x35401584670176 0x63c21582d51722 0x4741688419069a) (w 0x3d40068207041e 0x6d43f240138baa 0xab400680130e16 0x11940c740138532)) (q (w 0xc0416885e9063e 0x1bf418082bf01e2 0xb4414c8013058a 0x4e0068207041e) (w 0x12e41b883a307e9 0xc4217846905aa 0x124a015cc4d0066 0xce168818f04ce))) (q (q (w 0x35404081130409 0x1a1a034c2d100d2 0x132c2d481d9082a 0x1c9445687110992) (w 0x20624a892d0da6 0x2ee20a860115fd 0x153c1708081102d 0x1b3c144824f04de)) (q (w 0xaac0fa80690316 0xd5407a800d034a 0x67c0da8033023a 0x1b9c1b58333032a) (w 0x34103820f0652 0x2b32019c42f09fe 0xb44142406985a2 0xb441f489e48103))))) (q (q (q (q (w 0x3d4626842f06e2 0x81617a87da8227 0x6d600681b51326 0x6d43858a270df9) (w 0x20406e811300d2 0x1414015842f0066 0x3416882070026 0xb1a009c0f5023a)) (q (w 0x674479869705fe 0xc5a015c00d05a2 0x3c434b8221057a 0xb440088031022a) (w 0xac49086cf001a 0x2dca006c21f0026 0xa1c3f7401384f6 0x2fec18f402b8faa))) (q (q (w 0x2072019c2cb057e 0x1f5404f806985ea 0x1a603483168103 0x207417a85490f71) (w 0x9a4420409f8596 0x79404f40f190d2 0xae3ea802b0102 0x24da040c3eb0e7d)) (q (w 0xb343c1409f82ca 0x44e57f87e481eb 0x1fba08ac0d50f41 0x122208ec783136a) (w 0x1b8c21f86f70e6a 0x170c4b08ba9115a 0x1fba0cec1d30a62 0x2d0c3ef41b58d16)))) (q (q (q (w 0x4743f782610a02 0x1fbc0da87d9111a 0x10a42ba41b58fda 0x10a42df420f9686) (w 0x1ef410fc2d90a06 0x1f943f687ef036a 0x99e2db87ee836b 0x100c5f580b7027d)) (q (w 0x1e840c484490926 0x3a420d865d0196 0xd542be87e90fca 0x1f9213dc7bd00b2) (w 0x6d408e827b041e 0xb3c3ec82d90f7a 0x2b14369420f8fde 0x67424a8b6d0fe2))) (q (q (w 0x1f7c27d84ef0fd2 0x1ef40da8267041e 0xb3c3ec829b05b2 0x6763f784290fde) (w 0x1fba0dac4290fdd 0x6760da819d0b76 0xca40238b590fc9 0x29ec1b387e9034a)) (q (w 0x1bec326868f1396 0xf4421087ef0e02 0x11e08e8059033a 0xd240dac4e30969) (w 0x26341b383290fca 0x1640ce83d10842 0x1fc2107c7ef023a 0x74c2aa87d91252))))))))) (q (q (q (q (q (q (q (q (w 0x29ec10081a50cae 0x1fa410786950c9a 0x162429485310a9e 0xf443f7804713da) (w 0x11e08e8059033a 0x17fc3f2829b1305 0x1fbc08e84e3154a 0x99e0e989c6841f)) (q (w 0x1b1c0b4885f116d 0x1fc43ec868f102a 0x1f945e18b4316b2 0xf44210857d0fde) (w 0x9c408e8059033a 0x83e1078355008e 0x4842ba82cf1345 0x26341a387e50692))) (q (q (w 0x1084107866b0c76 0x47402c81f5033a 0x256c3d8420f8fde 0x2e745608b550a56) (w 0x14c444e8725116a 0x334304865c84f7 0x1f6457582858bee 0xd9c0e3832d00de)) (q (w 0x18ac323868d03fe 0x1fa4435881d04f6 0x10843f787dd0e92 0x1640fa819d07a2) (w 0x11c13a820f023a 0x12fc2c787a0808f 0xb643fd8bc30fe2 0x1fbc1aa80470f7a)))) (q (q (q (w 0x1fba023c57d033a 0x83e02387df11ca 0x74c5b68bcf138d 0x1f7c58f875b0fd2) (w 0x1f6416c87bd008e 0x3a43f7820f059e 0x83c16787d9023a 0x1f6a023c7e50fde)) (q (w 0x27343ec81c700de 0x47402c87ef1686 0x25c4478420f835e 0x83c1308aa50533) (w 0x1fbc02387ed00b2 0xd443ef811d0fca 0x11c45c87ec841f 0x2d043f642ad8fde))) (q (q (w 0x15d215ec7ef008e 0x2a945a182c59346 0x1ef43f2811d1546 0xaf41a887df055a) (w 0x1fbc02387ed09ea 0x1ef415e820f0fd2 0x28c144420f855a 0x74419682bf0cf6)) (q (w 0x125454f81c7039a 0x1fa44358349139a 0x2a8c52682cf04c2 0x83c06e80e90fb2) (w 0x1ef415e87df00b2 0x11c3f687dd055a 0x4743f284170fde 0x168c14b4047833a))))) (q (q (q (q (w 0x12ac2578ac10bde 0x4765ce872504f6 0x239a0cec42d1385 0x195a0e8c4531116) (w 0x13543b8826b0a42 0x9d406685f6841f 0x16444f892f03fe 0x1a5433183350c9a)) (q (w 0x11945dd42ad94d6 0xb8c1708125033e 0x100c46482e0857b 0xb1e18581a0857f) (w 0x1d2a06bc0d70805 0x9640ec41bf837e 0xb461a584c9099a 0x4721a6c53f1801))) (q (q (w 0x1fa4435811d8a62 0x2e9a1b5c7bd0e92 0xb041648371859a 0xc044be8a550476) (w 0x24a211dc7db071a 0x30043ed8c290a4a 0x16ac023423b8476 0xdd664c87da86e7)) (q (w 0xb543ef80590f05 0xc401384e503fe 0xdd425e84b5034a 0x1ef43a5834316f2) (w 0x23f40e381eb01ba 0x1f9402382c10586 0x7fc02c87de804f 0x12f425a81a509ca)))) (q (q (q (w 0x7ac1ba874b0686 0xba43ed4031838e 0x25a404d85790a4a 0xb2406e8ba701e6) (w 0x1ef43c1841d0062 0x1f9401382cb059a 0x9e35387f1008e 0x1f6a018c5c31485)) (q (w 0xb241668ba712fa 0xb843ed40f38582 0x1f7c19b88ff1102 0xdd426787e50692) (w 0x9c2aa80f3038e 0x193438788ad0afa 0x9e3f883730e36 0x94c057c0af0fc1))) (q (q (w 0x3ce52185870b0a 0x3ca013c23b004d 0x20d42aa8aaf02a2 0x170c02382ab0e92) (w 0x109c289891881e7 0x301405f82c085ab 0xb541b5878301ea 0x153c15480cb0806)) (q (w 0xc462985a30652 0x1ef443584ab16aa 0x1f6c21f80f30756 0x9c3f485311142) (w 0x1cbc33187250d3e 0x1c3c38d87110e2e 0x169c3a4857d06e6 0x8ec3f880470556)))))) (q (q (q (q (q (w 0x20c1bd8782804f 0x125c2af82a90dea 0x2b042558af70b46 0x1f743a487e910d6) (w 0xd32018c7bd0fda 0x1a72079c3a111aa 0x176c24b843b0226 0x21ac0188c530956)) (q (w 0x1f741d580f30fd2 0x198c387872f0fda 0x1f6c392871b0c9a 0x16ac38888b50ba6) (w 0x11c11d87f10b86 0x24741b881a08063 0x1f6c3d0815d12fa 0x1cda018c0270062))) (q (q (w 0x222079cb9306a2 0xd244c8818d18de 0x22602387dd0832 0x128435387df0fca) (w 0x1a4c38780f31726 0x3ce3f685290e32 0x3d60c4844903bd 0xdec1388a7b0f05)) (q (w 0xd4378411391ee 0x2bfc3a1878f15ee 0x17443f285c30832 0x11c15587490226) (w 0x2bdc01a86a48227 0x1f9457f84150f1e 0x44c3ef80f50ba2 0x21ac29a852f0f42)))) (q (q (q (w 0x193436480f30fd2 0x1c3c38d87190e5e 0x1f743a487bd06e6 0x170c02380270fda) (w 0x3ce018823b0fe2 0x11040b6814715b5 0xf1c23c847f073e 0x153c28b855d0b2e)) (q (w 0x14a42e18aff08a6 0x1b243f28047083a 0x286438787190e5e 0x14a402385050b3a) (w 0xb2c47e800d0f06 0xca07ac90b0fda 0xd240448a83038e 0x1a9c45686930fca))) (q (q (w 0x1f7c4c5870f0e32 0xb2c3c188fd01ea 0xc4079800d1216 0x9c11d87f1008e) (w 0xc60c781de804f 0x282013c205004d 0x55c04b403382fa 0xc6c01983188113)) (q (w 0x3ce35886c08067 0x3d609f89a51801 0x1612089c2630fb5 0x832057c587015e) (w 0x740ff41478546 0x171c2c9401d802e 0x53426841578b8a 0x5f620c87e482bb))))) (q (q (q (q (w 0x11a089c1130f41 0x68c3f8417d82fa 0x1f6402381130f42 0x68e3f2818d804e) (w 0x158a102c44d0fcd 0x8362548af5092a 0x14a4258888b0b09 0x277407587b08477)) (q (w 0xca4201842b081a 0xd241ef81d50aa2 0x102a151c49517a2 0x171464642e982fa) (w 0xd3622a8a7f0c26 0x12042e7829b0e05 0x1f743a4834d0156 0x5ba1a6c0270fb2))) (q (q (w 0x2d445c482e901da 0x1c3c3538749069a 0x27b412a87190d92 0x1c5c34f83d10b0a) (w 0x9c3ec817d0b52 0xcac1968531008e 0xd361c486f285d3 0xcac17484970ac6)) (q (w 0x27b412a895b0096 0x16143ee8711116a 0x16a438b869f07a2 0x11c01387d902fa) (w 0x110c1a642e98a62 0x14c44c0820d15ea 0x256c2c2825505d2 0x1f7402583d113da)))) (q (q (q (w 0x1c5c34f88b501ee 0x1c4439282a30a62 0x16a438786a7115a 0x1f940d187ed022a) (w 0x9c3ec804702fa 0x63c105420d8e92 0x9c3ec886b09be 0x5ec249420b8856)) (q (w 0xf541cb87f10ae2 0x153c2c283c70796 0x2bd42d1859f0416 0x100c19483df1872) (w 0x14c4151820d0856 0x1f943ee87490fd2 0x22ac08a835506a2 0x1c3c39788ad0d4e))) (q (q (w 0x1c5c34f87110e4a 0x5f40d187ed0b52 0x5ee02380270fb2 0x122c61487f908cd) (w 0x1e840c780930472 0x82e3a581150fb6 0x15bc475823b1341 0xf443f883610692)) (q (w 0x1d2c19e820b0096 0x1f9463684030652 0x1a4c08a835506a2 0x16a438b869f0e32) (w 0x1f640be81a30fda 0x68e0bd8047004e 0x82e3ed82391851 0x278c2f681610421))))))) (q (q (q (q (q (q (w 0x1f6c61482fb122e 0x10ac02587f10416 0x1f9401387d90346 0xaf407a420b808e) (w 0x1f6c3d082fb0302 0x12c3f8817b022a 0x9c3ec81a30856 0x3d610580470fca)) (q (w 0x4560138a2b0fb1 0x1f64023804b0fc9 0x2a41c7417b804e 0xbac0e382e112d2) (w 0x11c2d381fb138e 0x1f643f280e90baa 0x3a42068349004e 0x22ac353817b0fca))) (q (q (w 0x5f43d085ad0e1e 0x1f6402380f50f06 0x300c0fd40a9804e 0x113401387d9008e) (w 0x16b438786a70816 0x1f643f280e90fe2 0x1e0c0be8047004e 0x1f92054c0a901ea)) (q (w 0x2a43ed417b937e 0xa9c29580d08153 0x14c451c82ef0e12 0x32a42e940d181d2) (w 0x18fc2bd41a38b8e 0xd3a0cbc1970417 0x1fb434187ad031a 0x2bac0e5800b0bee)))) (q (q (q (w 0x16d45ce87eb04f6 0x1d243de886b00b2 0x1814388817d0fba 0xa5c38c86930c9a) (w 0x11c4c5871b0cc6 0x1fa401387d90536 0xeec0ab8c22841b 0x6ac5c584730fe2)) (q (w 0x1d24497810b0226 0x38414d82970fba 0x11ea108c0270fb2 0x17342e887f114a2) (w 0x126425581130a5e 0x1f6414d87490356 0x20cc3e34239804e 0x44c3f88c2308a2))) (q (q (w 0x8e42fa83bb02ae 0x1d24070821101f2 0x1c3c397817d0fba 0x1b2438887250c0a) (w 0x1c6c33182970e32 0x1f6414d80471316 0x20cc3814157804e 0x8462e18a390886)) (q (w 0xa5c02a810110e5 0xa6c4c5871b0cc6 0x174c29a86168203 0x27ac0ed42399992) (w 0x23c36f86410b86 0x1ed4462883904ae 0x1c06689d901c2 0x1c6c302870f1156))))) (q (q (q (q (w 0x8ee14d841f0b5a 0x1c3c22085d10421 0x7544e342118b5a 0x1bd40058157103e) (w 0x2f2c2fe86130202 0x11e423d8c2313b6 0x14d43f68a51079e 0x33242e980350a62)) (q (w 0x1cbc45585c30422 0x1b2438888b50e1e 0x1c6c33182970e32 0x8ec14d841f0b5a) (w 0x1f64250820d03ea 0x1d243ee8047004e 0x161412a87e08203 0x14c41e889ed02af))) (q (q (w 0x1fc40fa82630fda 0x1d243ed8101041a 0x16a438b869f0942 0x5ac0b68047083e) (w 0x8c03f42118f42 0x7c460e896a8047 0x19403f8c010fb6 0x10bc1a980611296)) (q (w 0x119211dc0d50302 0x15bc4b385ed0ff2 0x8543f882fb11d6 0x11c3ee87490096) (w 0x1f943de80270fb2 0x22b434987db042b 0x1c3c38c88ab0d4e 0x11c3f282d7121e)))) (q (q (q (w 0x85417d88228547 0x1a9c45686930fb6 0x243c38787191156 0x1f643f2804b0fe2) (w 0xa8c10ac047004e 0xd4407a844b1802 0x1044217842b0fbe 0x2d401142e98302)) (q (w 0x4e409a83170896 0x1c3c45588c505d6 0x2f5a011c0270fb2 0x4dc3ef83390666) (w 0x2d606a80f50806 0x11240238023121d 0x9c3f28a63016a 0xba408c80dd023e))) (q (q (w 0xa8a011c18101aa 0x105411d87df06a2 0x8c02381110fca 0x2d62258c010892) (w 0x23ac2b783471175 0x271c17581c703a6 0x1fc445586a7118a 0x243c20a804b0e1e)) (q (w 0x44602380270fb2 0x74c2d588b1138d 0x37408887e48233 0x112c60080b5022e) (w 0xba406a81810892 0x8e01182d70f7a 0x4fa05ac02716f5 0x2d408b806500fe)))))) (q (q (q (q (q (w 0x100c3ef83330672 0x3540c0802301ea 0x28c360402385d2 0x62418b82eb0132) (w 0xcd453d820d04e2 0x1f74011878305ba 0x1c3c455829b0b4e 0x1c6c33187db0c9a)) (q (w 0x21ac02380270fb2 0xbac0fd407f83ea 0x9c3ec804705c2 0x100c373819f0fb6) (w 0x2d601187830fca 0x6fa07aca6d008d 0xe6c419411f836e 0x30e40d182830956))) (q (q (w 0x1d2408f87e90a62 0x1fc209bc1a5008e 0x2d4213809d057a 0x1e0c3ed81fb05d6) (w 0x2d601387d9008e 0x300408881370f79 0x1fb405a84490896 0x1c4439288b5031a)) (q (w 0x107407a85ad0d4e 0x1f64023878301d2 0x33c06687e5004e 0x2d601187830196) (w 0x3940a4845702a5 0x16e02d820081eb 0x193c0058b8b0451 0x1da40a686130af6)))) (q (q (q (w 0x446455829b138e 0x3ca09bc51d15f5 0x10e420140f38016 0x124c23182788347) (w 0x1120dbc82b091a 0x96c0d482b70f2e 0x1a0c15d800b0542 0x30bc54389d90696)) (q (w 0xbbc07a404583a6 0x11b42c240f582d6 0x1e820dfcb6110c2 0x1a5c16e420d8892) (w 0x8c0c488f70636 0xbec0db809b0f42 0x1f6c02385a7004e 0x32c4a4409b884e))) (q (q (w 0xbb406887090fd2 0x1e0c25980e905de 0x6343d087ed0046 0x109c3f287dd0e92) (w 0x181438786a71156 0x16a438887250e36 0x1f64106809b0fe2 0x1e8204dc047004e)) (q (w 0x26c20e87830046 0x242204dc7e5008e 0x2d408a40d1823e 0x3443de81190aee) (w 0x10542d6871b0cc6 0x1e0c074809b008e 0x1f643f287a10046 0x110c41940b5804e))))) (q (q (q (q (w 0xa9c06682830956 0x4141a2810681a3 0x14c44ad80d10f6a 0x95c05a87e9052e) (w 0x1e0c25980e9138e 0x198c3028725116a 0x1c6c38880231156 0x16b43d087ed0e1e)) (q (w 0x12c3a4829b031a 0x1f9420a80270fb2 0x25a04dc0470136 0x4e40388125183a) (w 0x1c6224818901b2 0x1e84011817b0f05 0x22ac01387d90536 0x45665c874a816b))) (q (q (w 0x1c408a82eb0169 0x1f7c22487db0152 0x179a038c7a10136 0x1c453640b585f6) (w 0x26c3ef817d008e 0x42c02a87e080e3 0x161406882550f6a 0x14c410889ed12b6)) (q (w 0x1d243f4807f052e 0xa6c3d080230f06 0x1c9438d86050cc6 0x1c5c34f8711116a) (w 0x5f401387d90b5a 0x1f7c03883d1008e 0x10e4666407f8136 0x11c2d380a9022a)))) (q (q (q (w 0x1e8404d87df0046 0x1fc2054c0710fb6 0x1fc08087ed0226 0x1f7c01187830fd2) (w 0x1fe03887a10136 0xe840d287eb0f79 0x14e44b684bd09f2 0x1c6c32680230f06)) (q (w 0x11c01387d90b5a 0x300408a834302fa 0x1f6c3d080a90896 0x40603f809b0fbe) (w 0x29ac16e83470429 0x300434985a703ea 0x1e0c31981690896 0x4043f687a10046))) (q (q (w 0x9c2d687190d92 0x2a421f8071008e 0x26c3ef817d00fe 0x1c8c5c687e08227) (w 0x12f4273852913da 0x44c3de811f12e6 0x1fb4319816b02da 0x300408a83430202)) (q (w 0x1d24054843f0896 0x1f6c3d080230f06 0x1c64364870f115a 0x1c42d687170d3e) (w 0x1f7c03f817d008e 0x66424f40718136 0x17f438181f7098a 0x3942e185dd04b2)))))))) (q (q (q (q (q (q (w 0x1da415a87f10146 0x1c417582fb0132 0x22ac397807f0942 0x1f6c2d6870f0e22) (w 0x5f401187830536 0x11c01387d90e92 0x8e3d0809b0fbe 0x1e6a013c02b100d)) (q (w 0x97a023c421083e 0x201a038c2e105d6 0x1fe17582f504be 0x316204dc09d0f21) (w 0x10ec23f409d84b6 0x4062288b468153 0x1a6a054c0a90901 0x182c1984113826e))) (q (q (w 0x55409341158646 0x14602887ae823f 0x10a42dd41278f46 0x556342857a826f) (w 0x5ee1e78c230d49 0x1cc20bec2910045 0x6c41dd4187830e 0x8a0c6c2b1133a)) (q (w 0x14c44f64199851e 0x7de0748b6e836f 0x2364467849d0775 0x8360e988ab115a) (w 0xb3c45b809f08c9 0x1ac42fb8b7e813f 0x138c107421185de 0x8561df8022841f)))) (q (q (q (w 0x2e5a114c42911d9 0x184a0e6c49d039a 0x45211dcc23079e 0xd94053801b036e) (w 0x1a84341834f12be 0x2b9a053c3d10d36 0x15fc4ad41158886 0x22d4387872f0882)) (q (w 0x9e638c86c90e22 0x27b2056c0ad0edd 0x1efa141c9870e26 0x59c04b429195fa) (w 0x7ce47981f282cf 0xfc40618095017a 0x8a061c59b184e 0x125430e41bd837a))) (q (q (w 0x119c0b081388543 0x10a40c48449091a 0x23c4548866682c3 0xade3ad88368547) (w 0x1c4439285311581 0x3fc15b88690b5e 0xeec0d481ff00b2 0x3a4412899d0362)) (q (w 0x6a60dc802281ff 0x6e641285a51121 0x2be40a4885302a5 0x1cbc455845705de) (w 0xd9455d83608293 0x1214116896e82a7 0x153466942b7830a 0x115c30d849b1262))))) (q (q (q (q (w 0xf441eb83cd08a6 0xddc2d442bb8aaa 0x162c12a8584857b 0xcae2a0802285d3) (w 0xc62198ca0b0045 0x69403343338512 0x682033c50511f6 0x27437841a1974e)) (q (w 0xd163c98c2e8673 0x187a035c4f700d5 0x28220a3c01d028e 0x3c38a83170482) (w 0x8c3bf8787056e 0x7d416e8c4105d6 0x1e52120c2ab0b4e 0xeea120c241068a))) (q (q (w 0x3e400e86ed04a6 0x2c5a07dc64d01f6 0x233a00ccc650032 0x22ac4568c2f0426) (w 0x46e456811a8427 0x2c2fe801d14f9 0x84a1a2c6830d12 0x84e45e824103a6)) (q (w 0xd2c072827302a9 0x233c24e803f0032 0x276462f88d9099e 0x74c4ce88ab115a) (w 0x42c139817082ab 0x109402c8c6501f6 0x55401d80e5093a 0x317c46c8895133a)))) (q (q (q (w 0x22b4302864d119e 0x16ac387871b1156 0x23c29b40fb83a6 0x2ac153899a82ab) (w 0x18143f5815502e3 0x94c072803b0c9a 0x13400e8aec868f 0x1a0c344800b0bfa)) (q (w 0x39430283470696 0x193401d801904a6 0xcd4005434783a6 0xd1c212834b0d06) (w 0x133c44a803b093a 0x27644678c5f11b2 0x1c6c45588ad0cc6 0x90407d81d30e1e))) (q (q (w 0x235c0358866869b 0xd342d78c4d0822 0x84c12081f501f6 0x46c4d588ce80d7) (w 0x3ee0e980e9083a 0x5c413f80210419 0xd2c3f58059068e 0x225400c8253068a)) (q (w 0xec07288d9093a 0x133c38d860513b2 0x3ec0358423135a 0x22ac467824118be) (w 0x16cc38788ad03a6 0x90407d806b0846 0xd2c1e486a08033 0xbcc0b7804b0202)))))) (q (q (q (w 0x17f430a86890cea 0x1b24397801901ee 0xec2678c5f0e32 0x22540e988cf029a) (w 0x22b446c849b1156 0x20ea010c5af0e1e 0x45c43c842f1666 0x1243d980d504c6)) (q (w 0x1b3c43e8201102e 0x12612782ed04a6 0x1dc0f8880f1329 0x1ecc00780d50dfe) (w 0x1e5c0d2886b102e 0x7d402480210146 0x1c5c34f89ad0032 0x22540e988cf01ba))) (q (q (w 0x1c3c4568c2f1156 0x8b40b340218b5e 0x12c5e5844d1026 0x6044668591004a) (w 0x1c64364872f0032 0xbac0e988cf01ba 0x1c3c45588ad112a 0x150414782470b5e)) (w 0x282438340498042 0x91c02487a50462 0x8c0108541051e 0x93))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,14499438098204019703812),(6,12282306713),(7,102815948365981),(8,1327236),(9,55617339998828973620756616),(12,5608355194442667712553),(14,1333088032240345093),(16,564537231978924368196476002345),(17,172),(18,2080894),(19,136347495350312),(20,42207877501355026656426605706725875808),(21,136351723749416),(23,125357748953229),(24,1085488469965480032),(25,132503903338592),(26,945892580172179104599559045151),(27,12214730806),(32,12215148598),(33,66800715541046731430125701),(34,2194765611098959631999663781142547876599447844327285374980),(35,1116976276981882953),(36,4888466795387002967864296948031529),(37,572023679639806007),(39,10330573038178879610885),(40,85770430783543),(45,732940295017587030204640067600),(46,22972247214594934089785348),(47,62870636635070970534658181),(48,7969898751338826875013),(51,7221169241165227230490913317986405),(52,828762948562583672),(54,900803498022609028),(55,136901748514982),(56,56523554531979459993985049),(62,163421989345395428246471966726),(63,614075992593089521590314131481),(64,8892235959972576501900),(65,15089733908563195240454),(66,231997677084362702660786483859584492475220132701978628),(68,95668317380752),(69,9187509983534218674279),(70,13909281932424078098464),(71,1823983139865886726),(72,16108068976),(73,594277717746996138682736648340),(75,11678236816),(76,12819325072),(77,5608382222087343235096),(78,1612345298024652847),(79,140204444147809),(80,16174686366),(83,2256078885216592594012306679647900652408891305214708269062),(84,12986944727089064575008),(86,12101460469257546768401),(87,911158025127214105867250286598),(90,17114710203),(93,4686022500404601561175),(95,842274297670328471),(97,40047821160970891077406837174342312033),(100,104465886871705),(104,484582197259602949226511099584995154509828),(107,990910678767517844),(109,90720179519637),(111,13577312605484483747849),(119,767606847874486693312988381202),(120,74960780085759623610294369),(121,3456788380181889045237629192571071056377331716),(122,130881457555898974932819993),(127,49183728008897395356710648969299173399),(128,1720444884026663003),(134,9372026963316653744225),(135,8006742712535265517670),(136,562164084473021286455242501238403813654532),(137,124836090516001439758172210),(138,1711434936194179149),(140,544992183451983894),(142,69292256542251642424053376698110124038),(143,10805805211),(144,136904567095398),(147,100066028150905),(155,16711614560),(163,51513588593332880397962078933412388870),(164,8783306003243781053658063379554335),(165,15237582624162864029737),(169,812186592452343420791661600838),(170,4132291374183461552134),(171,7464206541236642041299870907760646),(174,38085332565775194672783366),(175,12550774947),(176,1144051205087068256),(177,828762948092846232),(183,1697249090063267135494),(187,102816686645401),(189,2341916595716194244454351498785419787506798462201709707270),(190,132506722082961),(193,131403519107230),(195,1085462629361893516),(196,10805813344),(198,402913099828518399773955692455541768134679),(199,10805780576),(200,10805715040),(201,5940563246247708852321),(203,252553672100155831744236429318),(204,1974449),(205,124825317342716425280978979),(206,136902688047206),(208,57430876338229554359500903),(209,74961518284327128849875041),(212,15369281699),(216,10920927377740957687813),(218,1121526064956866662),(219,13577312600539970215984),(220,302086991847196984601066487833),(222,15369314469),(223,34897455101274056738788645002210323085754378616838),(226,9150666052577034305639),(230,13208440776058034528291),(232,38551628109337729730389787817808683088),(236,10846928735012546469922),(237,10847144907794660253730),(238,10847144912193109418018),(239,1085488469965537376),(240,732917933985664359310510161961),(241,92919941062758),(243,96218610196582),(244,100616656707686),(245,100616522457190),(246,100617059360870),(247,4464503913093844582425),(249,4705974644994263388395753490677863),(251,129661094579312764018679833),(252,1607847196761096272),(253,544983387828838425),(258,1004369244270026825),(260,102816619430041),(261,1328587180855132166),(263,628948804444712778873999523942),(264,421971237815191811144269818851914223239172),(266,12349530272),(267,14794797680813739851782),(269,9187302804207531491430),(271,136905372278880),(275,8377373015447850240124050794201122),(276,136905372770400),(284,123324453675682881130414146),(285,533626229108552894574685607044835667329030),(286,4219248810406530747288944932692101),(293,8671001141774105477260),(302,104464947347609),(303,4685909891718998056985),(304,136905372803174),(306,107600891978832145730543714),(307,1396172513025007638),(308,4685981958111478079561),(309,8560181062994285076582),(316,13909417050858595246168),(317,8458044609700581005133132505227270),(321,4464621031975742414896),(322,137488699082787992952065555300287105794052),(324,12819292304),(328,7379517376978602893321),(329,421999318507146011408633734137530198048772),(331,1387164213922963461),(332,574464023820078056535775952904),(334,1787965339372404740),(336,38387896287281850947977266),(337,3468081696301247670180745306955938135988797462),(342,18777313014953895289524112007234830361),(343,13208332666024256495639),(347,102815948349597),(348,170428463505415),(349,59485528957200231372036462875813158918),(350,4686022500404601536600),(351,8117540274417870086292),(354,9187509981885890887782),(355,9408681751338779066471),(360,59489565604845652312611438694467174434),(361,63477776662525350198251488616657911895),(362,614090803816402613209521766496),(372,1657386792527724591),(380,102816149659805),(388,132503702012064),(405,16175177957),(407,1459208065542299652),(408,132507124736145),(409,101167352119440),(410,1387138924551544837),(412,886396201584032948441445433350),(413,7139648369266160711198169035374598),(414,15705350341),(415,118761014403205),(416,1044961021390069893),(421,179226167279687),(423,179227241136199),(424,1638599),(427,2039994),(428,6653437521059279943794691339001881),(429,7261835535184361484421271174586404),(436,544994935452770340),(439,544997684097548324),(444,72542928694254735662645351),(445,16174735513),(447,1783487028378583073),(449,31132533358964879061712921),(450,21762362033678585266511876),(453,1121524407165583400),(456,1917132),(459,519972560624353408205409619041224088485894),(464,132506789388390),(467,1080978822956974221),(468,11879686302),(469,102816619503718),(472,131953946026096),(474,84931208228989204689395744),(475,972891882479943776),(476,197370458071113),(477,163424709612943488351884935172),(478,31133492715769044853112836),(480,7140141070308490657255802391437329),(481,100615582777446),(482,15369347237),(487,12986944728738600517649),(492,911225422852347120575190532112),(494,106391228082248849918525465),(496,20106622175040151332010074816420978694),(497,132505178579040),(498,136901479997600),(502,132505178087520),(503,1080978823225868385),(504,941364485729419361),(507,136904566931558),(508,842268249416818790),(509,58493130969887786348735114278743572510),(510,17114734779),(512,104465886863513),(516,131956160733296),(531,14564270176),(532,16711884896),(533,14563876960),(537,136903761928288),(539,38387896287281848330412073),(540,1117012018022514785),(542,15827855906080555753498),(547,14832738400),(548,14832345184),(551,871613154393567495822410063941),(558,12913153249393756520478),(559,7748573753404834130117799375478804),(560,125907303153820),(561,140202699120736),(568,943348697831747054072993947737),(577,8117409660680814149772),(579,990887036516016261),(581,8191345279406278180960),(582,999920078052130912),(583,999920077515260000),(584,1085493417432424617),(585,990910679237263456),(594,15237560103968790954021),(595,436896994691325960),(609,124826276812130378469539927),(611,10201767960),(616,38085332565775194672840710),(617,131407277252710),(618,130857454583910),(619,127554489802854),(621,127556637737062),(623,130855172620390),(625,136904835899494),(626,128108474212454),(627,128108473950310),(628,1144045712696524903),(629,132506789159014),(630,132506788896870),(632,136904835407974),(633,128106594902118),(643,1121506820483260512),(644,140203907735654),(646,10330573032681254363156),(647,9150634524630863642727),(648,100067035111527),(655,1333121018260430886),(657,131953945772144),(661,1603343596932341796),(677,8707642418445713186928),(680,1612350796187099206),(687,13503521126143666995246),(688,1085497267938001065),(689,13503584176538450182190),(690,132507192090726),(692,131407411535974),(693,132507191599206),(695,140203773485158),(697,8855504637150501380208),(699,125907571605606),(700,1144046262788374702),(701,1783450743219552262),(705,4685981958111746252841),(711,140200082014365),(713,1783483732595408962),(718,8892393603552794452064),(730,1333121017790644232),(751,1720444883154198590),(754,71938096822548198619160678),(759,22972247214591635689095172),(760,572023680713662556),(761,1891573973285437520),(762,14647012050793696116740),(763,163424709428498568361369796612),(764,1806001730732261442),(765,15089733908562725355524),(766,1841997538375368710),(767,16711737446),(769,3481897),(770,3547417),(772,163424709428498565612926271492),(774,16107462768),(775,3350793),(777,1765436344710070278),(779,1837526928123854914),(787,3350807),(790,900816142943199364),(792,3514649),(795,36876037982419176286134294),(796,8892402610752518905958),(797,3481929),(801,3350823),(804,1337631218984419376),(805,1844890602695607746580),(806,3547433),(807,3219755),(810,65803925462006429123278181138623102982),(812,132503702012061),(814,250090486333004846809611403272),(817,3547445),(818,12349472831),(820,3449143),(822,93091752708836575162998804),(823,3547447),(828,140203907309712),(830,136904768544952),(832,3252549),(834,3252551),(839,3449161),(840,3481959),(841,3514697),(843,11879653534),(845,1769972933713297474),(846,3911142140323983622210),(847,3481969),(848,262470491963644309505084358662),(851,3383639),(852,74961518225767689847283832),(853,9150427335406491336856),(854,3514711),(855,1058473471150235812),(856,14462819345579271913478),(857,3318111),(858,125907840114851),(862,9408924974860010389606),(863,13355991172),(864,6287710403957583072697317876432900),(868,3514721),(871,11678261401),(874,4464598510128710705188),(875,3449189),(876,4501514516274535235625),(877,1927602769700290596),(879,4648863258642112184326),(882,109962035494984),(883,13221798050),(885,92369849450536),(888,2324532972958062346246),(895,125355198283876),(897,227057339220018),(898,229256362475570),(899,10872914052),(900,5679312400108075778816368307240966),(901,10872717398),(902,100066430844982),(906,89070643478552),(910,4464472393944773500953),(911,131952268050544),(914,3416421),(919,3383679),(920,1085464278830760076),(929,1720444883154165822),(931,7951650389209365051915210374381574),(937,1697917539570991142),(939,132503433453664),(941,16711753830),(943,8707921651519288746124),(944,12550856874),(947,172882219790040760125727359107819190222854),(948,170428463505446),(954,136901479997597),(956,102816686645408),(958,17114194022),(966,21103786597941049091351410189403365382),(969,2941049),(971,89464975159887706387152913),(981,47152018080079915230937104),(982,12101501001654193037329),(986,36573585108039838046822420),(995,1022658160791780352323805003826),(996,17114292380),(998,1085478022457639065),(1008,1807988106798641053702),(1009,16711983273),(1011,544992186069606473),(1013,89464311009554755215458329),(1021,16711491686),(1023,101167351996575),(1025,15386295984712573485092),(1036,1031433177661751398),(1038,1523832),(1044,195728371114020),(1045,11678261344),(1049,30529029805961730265759748),(1050,572023680713678910),(1052,10330613570575056158737),(1054,3732416491514145200980609972494409),(1061,102816686645405),(1062,6287802012729674287392267459231748),(1063,163424407381515613989675089924),(1064,9150440844556307267736),(1065,14094708658021261910047),(1066,7220787909991565470433678442151940),(1067,15906676909),(1068,262470491963644302907209203716),(1070,63473212937124617897047596412019277830),(1074,125907571646617),(1078,2292174755704602402217194485432326),(1079,1085496715363328102),(1089,13577312604388260651025),(1095,13208377720165357772847),(1097,1067422938796097624),(1098,108210298332287599078989865),(1100,1053963821054165046),(1101,32039854976034099578814468),(1102,3416373),(1103,279803768023161510011229995033),(1104,69827109421148),(1106,3481957),(1108,136905372393641),(1109,3383607),(1110,3383655),(1111,2941285),(1113,1031434826123780192),(1114,3416445),(1118,3375225),(1119,2547833),(1120,125732454640982939335729184),(1121,132503903248544),(1122,170428463505430),(1123,17114579131),(1125,66524144762900),(1127,108210298332287598609088534),(1128,118753497489429),(1129,10330793722806957973526),(1131,109961364316249),(1132,13208364209366475661353),(1133,314473646385412901522735702038),(1135,842274297200615520),(1136,3449209),(1137,3137893),(1139,38387896287285699708436560),(1140,36876222431866958167867472),(1143,127558718529700),(1144,3726490023411373490184),(1147,104465417085024),(1148,8892402629995650195614),(1152,12483575940),(1154,136902688047273),(1155,842273747377504358),(1158,136350314561656),(1161,4464548965585007542304),(1162,125355601133605),(1165,10330856800143534194713),(1166,7010605022307299950695),(1167,1387164214258638868),(1170,136355348521080),(1173,14966546529),(1175,169328481959956),(1176,2576128492272046993798200480104454),(1178,196271013724252),(1180,544992186539212836),(1181,8855337961076489511009),(1182,132506722279588),(1183,102816686727318),(1184,16711753897),(1185,57430765657765662059315344),(1186,8892362082203693588649),(1187,210015244632126),(1188,1031445275444060308),(1191,6789181034780524044424),(1192,70124191570778093102628966),(1193,102816619552941),(1195,13577375657532561612880),(1196,62870636617056572025176197),(1197,208914457829467),(1203,100067035119783),(1207,12550750352),(1209,127558718136453),(1210,1071984266005733478),(1211,4464607518428148457545),(1212,108208269816486026841743458),(1214,12550856858),(1215,136905372770488),(1218,170427993702407),(1219,206716306989129),(1221,206716306792473),(1222,99136086609457797950652424),(1223,4464508400198784040980),(1227,136905371730016),(1228,169335864049684),(1229,84628054328766330044620820),(1231,32644797613767974040444964),(1235,2292179710790117344050798605680708),(1236,6715317461001894699033),(1238,19932323928),(1240,140203840200807),(1241,14966800539),(1242,2039961),(1243,1612349146651205702),(1244,108203546837467422882717769),(1246,9150314730021503279224),(1247,11437373172956055093273),(1251,170427993604118),(1252,136905372401766),(1253,1333121018260430856),(1255,104465954087081),(1258,131957435752551),(1260,1396146123604959251),(1261,210015244501054),(1264,6899875012220888047756),(1267,1085471976150343840),(1268,16175112393),(1269,1860053723226349618),(1271,103367843549993459652222998),(1275,11437841569857289994281),(1276,105015642751016),(1277,136355617022072),(1279,96768365953177),(1282,140200283340960),(1283,11812470847),(1284,129757741424773),(1287,1396172513494884393),(1292,206716306989081),(1295,9150404812460417876120),(1296,67078330269751),(1298,129205368479917),(1300,995408229403304106),(1304,1058441031329284259),(1305,104466155413667),(1307,169331434749972),(1308,572023680378044504),(1309,140203706007647),(1310,1058471818326024355),(1311,4103509998749566658334531033603039021064503302),(1312,6789181034780523896965),(1313,63478101039937523131317251725687332870),(1315,1612349146651205670),(1316,13208440776058035019814),(1318,136905372770487),(1319,56221839797618636775243934),(1320,4605276767211846636697727248446603419751333892),(1325,132506520723620),(1326,63473212966840620113051787593081520194),(1328,1338775219638260244997492724252676),(1329,12215083159),(1331,3763523139640452431888),(1333,99136086609449551411879961),(1336,227057674510386),(1337,12138353934861957496840),(1338,38387896287255459245973545),(1341,10920801280799883427865),(1342,84628386437713650757304337),(1346,279807698138960988214537822225),(1347,13208332683067693391913),(1349,14093884496544566927422),(1351,15705145500),(1355,1878060425020194852),(1357,128656552149046),(1358,900805694293991495),(1360,1261056275853246471),(1361,16712007863),(1366,10330856773201741160468),(1367,14093884496544566927454),(1369,128656552034344),(1370,227057338966066),(1375,10920801276951391404057),(1376,1603340847750127651),(1379,12751994929),(1381,131957100478576),(1383,732949363068065809792615391240),(1385,10920927381589449711621),(1387,1860035030454681622),(1391,170436516528135),(1392,89462023455653181838778389),(1393,614084756788930541569180901496),(1396,14093884496544566960190),(1397,84628386437721347741392904),(1400,38387564200845929960104009),(1407,14093884496544365551703),(1411,1932095923094741014),(1412,119307481849976),(1414,2941239),(1418,72846488485888830138253452),(1421,8892362062961031872645),(1422,314470925933361365286138486806),(1423,16711983305),(1424,102261494194247),(1426,15237474524030059487254),(1433,13577312605487772540976),(1441,3800421132487614603289),(1448,106389641527148872540430368),(1450,1603340847750348841),(1451,13208440776058035019846),(1452,99135717634043377827258376),(1454,111225861386506744732852297),(1455,75264081708555525170733222),(1457,13577312601638340780073),(1460,1657386792527208457),(1462,1603343596663906345),(1470,3984960646211910893609),(1473,12483739699),(1474,196819494387719),(1475,51513264129248584031846933647941877780),(1477,14647169694374115295238),(1485,106389641527148872808988745),(1486,1387164213318983699),(1487,140200082071728),(1488,314473646385444452011713732697),(1491,10403119255),(1496,1603343596663906340),(1499,102816686727344),(1502,855786745887121560),(1503,127558718095469),(1504,2924887),(1506,2474709016915526179426884984913945),(1508,4058770141607484768297),(1509,210015244632158),(1514,12618144956902229598230),(1516,842274297670394025),(1517,102816686727334),(1520,756674562896945192),(1521,50779570405772536815624232),(1524,74958086829595815662329929),(1527,1603336999258365957),(1528,12101964894407857209411),(1530,1116981778298609784),(1532,855786744947392668),(1534,136355146989688),(1535,15705145530),(1539,14647012054643261980678),(1541,136905372541112),(1542,15237582624166085640230),(1543,3088713),(1549,1085496718383685796),(1551,1396168115448373279),(1552,84628386437713650757320721),(1553,1720444884831944751),(1555,1085498367650930864),(1556,17114292394),(1558,2068969203979851894350259825983492),(1559,13208364209366676987945),(1560,21103786607843360405955800021114101766),(1561,93091752708836575162957844),(1563,99135496273106796059893777),(1564,1603343596529418276),(1566,918837135837806678),(1568,544992183921860649),(1569,106390158108042179981795401),(1571,6899870508621260685452),(1573,72542928694232192385818678),(1574,1630311),(1577,1603336998922854436),(1579,2760969),(1583,196819964190787),(1584,38387896323316145659248702),(1586,10920801280799883444249),(1587,195720318328899),(1588,973114565064578500976355360772),(1596,1477229061658451975),(1607,206716306907209),(1613,1148520721666203814),(1616,125907236135076),(1622,124826276857168570947543062),(1624,1603340847750209572),(1625,7261835532766731215143489757323300),(1627,12618144956902162227225),(1634,8892402627796157202577),(1636,208914390753372),(1640,10920981438528873611281),(1641,13208377720163478659113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2432985 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7f43cb825302a9 0x1ac0d2804880d7 0x53401d89ad0afa 0x22ac44a81d3119e) (w 0x1262d7870f115a 0xec40488a090e3d 0x10f207dc0231036 0x101c1de81230882)) (q (w 0x18d431180ef022a 0x6407b8c070016 0x317c38888b50e32 0x233c0a6803b099e) (w 0x168c455889503a6 0x22b446c849d0b3e 0x46e0d685af0e1e 0xf5c344860f00b5))) (q (q (w 0x48e59985890696 0x454268810110d9 0x3dc08d80eb0246 0x22d439789ad0032) (w 0x317c38b869f0e22 0x233c0a6803b099e 0x167c455889503a6 0x1c3c45688d90936)) (q (w 0x2efc2c2411b8b5e 0xd2c1aa83d1038a 0x94c13a85fd0d12 0x48e0fa85a70246) (w 0x17d400e81ad1195 0x59e12982750af6 0x3ac0b3811b03f9 0x6407b80fb0246)))) (q (q (q (w 0x317c38b869f135a 0x233c0a6803b099e 0x1274455889503a6 0x16bc38788ad11b2) (w 0x59a010c0490042 0x1260a6803b01d6 0x12407780c7125d 0x7f403582170c4a)) (q (w 0x6407b8021034a 0x317c38d8663135a 0x74c467814d0076 0x12742d188ab112a) (w 0x16bc38788ad11b2 0x1261fd847e8043 0x3ae45f87931129 0x69452d812310cd))) (q (q (w 0x30bc4318837125e 0x198c075814d007e 0x1c5c34f871b0c9a 0x189c07780c70b56) (w 0x107c267834b0d12 0x23642d1801901ee 0x22b44678021082a 0x8645f81d3117a)) (q (w 0xa4a063cca10045 0x3be0d7801d803a 0x3ee1a48753191d 0x19bc326801d123d) (w 0x30bc0d786e90cc6 0x14f42b9401d83a6 0x20fc45987b68237 0x1dcc00e88790042))))) (q (q (q (q (w 0x6407b81d301f6 0x283c17588c2803b 0x840c7801d1156 0x7601188bd0032) (w 0x283c175818f1185 0x219c01080191156 0x7645e801d0046 0x3aa06fc27501bd)) (q (w 0x840c78271140e 0x1c5c2d540eb8032 0x315c1ec40fb8c06 0x37c2c4835d00b6) (w 0x1c5c456869f099e 0x74c07585ab0e1e 0x74010801901ee 0x3ac100401981f6))) (q (q (w 0x6607d81d30032 0x763bf80e90f5d 0x16e19283270999 0x5bc05280ab0401) (w 0x1adc2218112814b 0x3a402484810152 0x2ae306871e8153 0x6206fc5c915d1)) (q (w 0x155415e40eb8aaa 0x44e122802281f7 0x247a091c4150ff9 0x193433181d301de) (w 0x1c3c45589850e36 0x54460f40ef8536 0x96412d876882cf 0x7c6116802282e3)))) (q (q (q (w 0x1c7a106c2fb0631 0x244011800f0a96 0x23da109c7b71036 0xbd448e421785d6) (w 0x9061468022845b 0x8a122c28b0045 0x6ec01141c18382 0x9662a180228377)) (q (w 0x8a131c53b0045 0x91c011424d849a 0x9fe2a28022848f 0x8a03cc0790045) (w 0x924011407b80f6 0xa1e14380228493 0x8a118c2310045 0x90c011407780ee))) (q (q (w 0xa2e29e80228487 0x8a119c2330045 0x9f40114235846a 0x8fe11f802284fb) (w 0x8a115c22b0045 0x1cc011422f845e 0x1d603a802280e7 0x8a146c94f0045)) (q (w 0x2894011428f92a6 0xd164f080228527 0x8a1a3ca290045 0x230c011434b8752) (w 0xd4e1e28022869b 0x8a1aec3e50045 0x273c011436196be 0xdc635a802286d7)))))) (q (q (q (q (q (w 0x8a1b9ca410045 0x28cc011423d847a 0x996132802286eb 0x8a1bbca3d0045) (w 0x215c01143818e62 0xd061a080228713 0x8a007c00f0045 0x2b8c011438d9636)) (q (w 0xe662488022871f 0x8a1cfc6af0045 0x251401143a9988e 0xefe51880228763) (w 0x8a1e2c75f0045 0x10c01143c98906 0x7860f080228087 0x8a1e5c7790045))) (q (q (w 0x214401143d9890e 0xf7e437802287b7 0x8a1f2c3f90045 0x57c01143e792a2) (w 0x5de0bb802282bf 0x8a1f4c84b0045 0x1dd4011424b8496 0xfce504802287d7)) (q (w 0x8a1fac8df0045 0x4c01143f991f2 0x61e0c380228027 0x8a1fdc6a90045) (w 0x46c01142b7856e 0x1ea44d4877e8047 0x101e0b686b08237 0x306a205cb4310c5)))) (q (q (q (w 0x8cc293440d89f2 0x103e10987d28467 0x102e400840b0f29 0x20720f9c1f30441) (w 0x1f3a110c5a707fa 0x25a1fec4f50a06 0x149a20ec527045e 0xf8c1db422f845e)) (q (w 0xb8c5d382c6876f 0x10c632c881c858f 0x10d660585a70f52 0xc2604c81910611) (w 0x10d44da897f0815 0x10f41fe85b8887b 0x29341f587b287fb 0x10c21f5c9c907fa))) (q (q (w 0x140c0f943fd8b4e 0x5640c980b9012a 0xc844da83fd0632 0x1e7c4e481370332) (w 0x22a43cf409587fa 0x1e9204ac3fd012a 0x6bc1c187a3176e 0x66418c82eb012a)) (q (w 0xff44e4843507d6 0xd5c32c877e812b 0xa204ac9b5012a 0x5843bf40298866) (w 0x2e64da8221098e 0x31344da82210051 0x46c10b83828053 0x15f420581af006e))))) (q (q (q (q (w 0xb3c4cb81990172 0x18da0acc9b5012a 0x20dc2e1829b01d2 0x56441d88430fee) (w 0xb3c4cb80b90442 0x106c5e24159812a 0x170c24a829b02c3 0x1f3c3df87c50f96)) (q (w 0x2e411081590fae 0x254167821f132e 0xa44cb40b98452 0xa610f80b90a02) (w 0xbac1ab82b70639 0x1f2c12f879f0332 0x1e0411087d70052 0xb6416787bf136a))) (q (q (w 0xa6c01b4029812a 0x99c62682a28173 0x10b43ad849503a6 0xa620acc0290a02) (w 0x1ea41a8826100b2 0x245400e81590236 0xb643bf87a30f66 0x26d404a82cf0052)) (q (w 0xd4408d82c482b3 0xb3c4da8159163e 0xa6014809505b2 0xb7c1c8844b0791) (w 0x26403a8187046a 0xd5c15b82f9069a 0xe42014c0290332 0x159419e40958526)))) (q (q (q (w 0x74c0d84159896a 0x6a40634045808a 0x61e0e4819a818f 0x1ea20cdc3a10d79) (w 0x2a20e4c80d07d2 0x5b461080b51706 0x2bac12a803f02aa 0x72402c8c650e3a)) (q (w 0x16642ca83c709ee 0x840e9805b0a9e 0xcac16e81990336 0x9407b80290afa) (w 0x1c3c45682ab03ea 0x1b2438d864d0c0a 0x66e21185ad0e32 0x205c5c183e10089))) (q (q (w 0x3dc16e820d0ea2 0x74c02d82ab03ea 0xfc543876a808b 0x22ac014804480b7) (w 0x664012871b0c9a 0x108c2d6870f115a 0x309c05183f0808b 0x2bac12a81550b36)) (q (w 0xd5402c8c650a1e 0x74c0fa80290afa 0x8402d80450a9e 0x1934302870f115a) (w 0x66421185ad0e36 0x16e05a87a4808b 0xb742c742178a12 0xa40cc8045042e))))))) (q (q (q (q (q (q (w 0xaac0fa802501ee 0x308c37840458336 0x61a0cdc5df08a2 0x164c42c87ab053a) (w 0x1d043d380350336 0x19e20c3c1af0e5e 0x540c387bb047a 0x67c66483c10386)) (q (w 0x108c15582f5044a 0x6643dc82dd068e 0x12841d183930052 0x193438780f703ea) (w 0x2e7438c86c9116a 0x198c0d787a50e22 0x85e21f84470e36 0x9208ec1af0239))) (q (q (w 0x61e1558b9f030e 0x1b040a485f700d5 0x61c01b80b9008a 0x67c10b81c3002a) (w 0x89466483c1049a 0x6643dc83470846 0x2e7408e87b70052 0x193445a86c9035e)) (q (w 0x1c4438c88ab0cc6 0x1d043d3870f0e36 0xeb41d7843f0726 0x560fa84a1088e) (w 0x17bc227868306b1 0x168c14b88330016 0x2e745d884ab1582 0x1cb439386630dae)))) (q (q (q (w 0x174c34986ad0d92 0x1edc29886d90db6 0x6bc2d587b90052 0xe4c00a87410f4e) (w 0x1e9200ac447087e 0x3c1c7404582ee 0xe4413183c480d7 0x243403b81350086)) (q (w 0x604007806b137a 0x10e014879b103a 0x5e40f882f717f1 0x964547406b8d9e) (w 0x294411d417784c6 0x1c3c39780350d36 0x108c50c87190d92 0x157a0bcc593053a))) (q (q (w 0x1bc4379811103aa 0x8ec1e7808f0016 0x177c228810104b6 0x1cbc211803502f2) (w 0x33425282a8811f 0x1d043d3808f053e 0x14bc2e685d10a62 0x1c6c331870f0a6a)) (q (w 0x4462d587190d92 0xbac17d85df0049 0xcf40da41798f4a 0x16ac17287b9046a) (w 0x1cbc4708179155e 0x171c3d286c30d8e 0x14c43d9852908a2 0x5e60b4844107ba))))) (q (q (q (q (w 0x174c39586c907b9 0x5a422085c702f2 0x108c0468a1882f3 0x1edc08f8178811b) (w 0x110404687b90052 0x1dfa046c16908a2 0x1ae3d2808d00d6 0x1eea046c0291275)) (q (w 0x24143fd808d0f92 0xfd2046c1370f4a 0xb64046411f850e 0xa41a8820e811b) (w 0x2bac51f4179811a 0x18ac37c84410886 0xf44210827b0f1a 0x170c53a853100b2))) (q (q (w 0x23442e941878536 0x1c9445a82a916aa 0x198c042419f913a 0x1b642e9832d0e5a) (w 0x19720dac5310b86 0x18243d780cb0836 0x1e9c194832d0806 0xcd4042420f80b2)) (q (w 0x83c5aa86dd0cc6 0x9d40e581b5087e 0x199c3238a7b03fe 0x14c40c38429033e) (w 0x1edc3d387410b86 0x1e7c02c829b0052 0x1ecc48a8085811a 0x2343ad87a902f2)))) (q (q (q (w 0x1eec16787a30efe 0x160c04587b282f3 0x1e8c0bc80290f6e 0x2343cf87bb059e) (w 0x1e7c16781790236 0xa44d8411b811a 0xfda0bcc11b0f4a 0x23427185ff04d6)) (q (w 0xd2c502418782f2 0x231c3be84631056 0x9d414241b58f4a 0xd9c2da89cb065a) (w 0x18c4349860315d6 0xf4402c86610cbe 0x129c2fb420f8842 0x272c4c68275069e))) (q (q (w 0x108402c86030c76 0x2e740e585fb0d12 0x20e210bc20f066a 0xab42fb834f01d2) (w 0x1a2410b862f15d6 0x108402c81cb0bf6 0x83e1078b9d066a 0x83e107801d11e1)) (q (w 0x1e9c3a08915036a 0x61c3d987a30236 0x1ea402c80290f6e 0x1e7c3bf81790eb6) (w 0x9aa08dc2cf011a 0xb6c08d417986a2 0x432090c1210237 0x484046808b0052)))))) (q (q (q (q (q (w 0x4da045c11b026e 0x27c4d4410d8236 0x4343bf808d0f3e 0x22c2dc84fb0f52) (w 0x16ea045c1210236 0x46c04585a71612 0x1cd4618885c8117 0xbbc6688b33022a)) (q (w 0x1bdc39086690936 0x99c58e88db0c8a 0x170c14d81d3195a 0x8b43d1409f8aaa) (w 0x46c3cf85830f4a 0x1eec04587b3011a 0x24fa086c0290f6e 0x1e9408d806f017e))) (q (q (w 0x67404287a8817f 0x46c3bf80bf0f46 0x23404587b3122a 0x112042c10d0f76) (w 0x83a022c0850236 0x1d0402c81371352 0xa43db811b0f4e 0x1e8c046879f0efe)) (q (w 0x1ea408d819c810b 0x23448a89b5010a 0x832042c08b0f66 0x2143d2899f04e2) (w 0x14c448a811b0f46 0x1ecc02280290f6e 0x216046879f0116 0x1b4c456897906ad)))) (q (q (q (w 0x16e205fcb6d092a 0x1e9464d80b509a6 0x1ecc0228085017e 0x1e7c01487b70116) (w 0x1eea022c11b011a 0x63c104405180a2 0x15ac0f885e4810b 0x23602887a28117)) (q (w 0x2d613f828b151d 0x2fe1e8841f06cd 0x31c38380b507e5 0x25bc1208246816b) (w 0x57c230410d8462 0xca05ac7a5016a 0x7c461440338612 0x1e9417d831d1056))) (q (q (w 0x3342fa411b8332 0xbcc0b68673020a 0x19c04b81410dbe 0x1dfc00e89bf052e) (w 0x7543cf82950f9a 0x1d0414d8c2f03ae 0x181433188ab0f4e 0x175438887250e36)) (q (w 0x2a742b6811b082a 0x125426581c7136e 0x1c3c456854f0f5e 0x1ee402d85090b56) (w 0x7605a87b3008a 0x2f6c16682cb058d 0x71c17d801d0f46 0x22b42a784950996))))) (q (q (q (q (w 0x16c28485ab0e1e 0x2d43d980450f72 0x1ee4028801d8f4a 0x54547405b808a) (w 0x1eec2e180b50f66 0x1e9417a8293003a 0xecc21c83e2802b 0x1aac5478243162a)) (q (w 0x1c1c373802d057e 0xa4c02280db06ea 0xb616687a505ea 0x1c1c12c80790499) (w 0xa4c0cc8375151e 0x5401687a505ea 0x560fa82cd0efe 0x263c088806b01a1))) (q (q (w 0x7fc3bf804d0846 0x7b406e81690d9e 0x2f6c49f8317038e 0x19343a080150066) (w 0x16ac38887250e36 0x1ee40cc801d0f76 0x6bc3d282f5008a 0x8b2016c0b50f66)) (q (w 0x7d43d2802d002a 0x1eec02287b9024e 0xbd40934015803a 0x1ee400e87bb0f4a) (w 0x81c2cb402d808a 0x2cc0608177049a 0x1ffc0f2819309d2 0x3414989e717b6)))) (q (q (q (w 0x1e8c3ab83ab0596 0x543cf802d00b6 0x560cc801d0f4a 0x1da200ec1c709ad) (w 0x5c42c3825104a6 0x1ee43e48050805b 0x1e8c019c7a5008a 0x14617780ae809b)) (q (w 0x13602682cb06d5 0x23202dc553014d 0x1ee402682fb05ea 0x772026c7a5008a) (w 0x18f455f8a7b04e6 0x19e5ce800b0bde 0x19c3bf810f0411 0x168c0cf82a9003e))) (q (q (w 0x12ac17a85cf0736 0x30e43d2836f1582 0x1e9c3a08b6d0a62 0x1c9438d864d0cc6) (w 0x543db85ab0e22 0x1e7c02287b90f66 0x1e8c05a804d122a 0xce0c480158066)) (q (w 0x271a022c4490029 0x69c0e588cb15c2 0x5b45b4810a809b 0x1ae16c811e80cf) (w 0x4203cc0d50029 0xd2c034408d801e 0x2ce0a880ae80d3 0x298c17340b5813a)))))))) (q (q (q (q (q (q (q (w 0x35616d819c8183 0xcea06dcbe30f89 0x214c5a8410f806a 0xf5c3f0411182ce) (w 0x264172411b813a 0x486014840e823f 0x6ec1d441278faa 0x167c04e85e0826f)) (q (w 0x2b7c19d8c230aba 0x22ac456872f0d92 0x310204ec70f0e32 0x524010809d0bb2) (w 0x1c3c38d87190d92 0x2760c789fe8043 0xb0416181ed0111 0x10c07b82dc8113))) (q (q (w 0xa400a881d0cb2 0x52614383168087 0x62400783d90dc9 0x235a0b3c015101a) (w 0x1054042417781ee 0x20340bb878b106e 0xa4c19f8390810b 0x203400a800f0dca)) (q (w 0x276c2028836801f 0x104400782eb118a 0x16ac387872f1156 0x2ea007c0850fee) (w 0x12c43140858b86 0x259c29340bb9002 0x541fd881c830f 0x64e14583f28313)))) (q (q (q (w 0x20720d3c3530aed 0x6d600a8189056e 0x72e1ce839511d1 0x45a09fc13f0029) (w 0xa5404e41d794c6 0xe401e81fe83bb 0x81e11a852683db 0xec01e89c70e99)) (q (w 0x20bc014882c841b 0x1e6c0148798841f 0x87e51d8024842f 0x23600a80d90119) (w 0x1dca110cb4310d1 0xb92112c7770052 0xa441f4229846a 0xee44dc423d9082))) (q (q (w 0x2de05b83a68487 0x27ea011c32b0045 0x9141d842538052 0x1862178060848b) (w 0xde212ac2950b39 0x10944cd42618426 0xa660cc8408850b 0x226a00dc01b00b9)) (q (w 0x6a4086405d8646 0xa8e21187b4821b 0x72a156c2b918d1 0x10a416a41cb8886) (w 0xae65508708856f 0x67a11dc0350475 0xc2c012419f835e 0xb162f180248587))))) (q (q (q (q (w 0x92163c5090049 0x15b401242d58ace 0xb9e180802485bf 0x9217bc2fb0049) (w 0xc0c01242f98622 0xc06182802485f7 0x92181c30f0049 0x15bc0124305861a)) (q (w 0xc2e23180248613 0x92186c5eb0049 0x17a4012430f8bce 0xc462ea8578804b) (w 0x52196c5d509d1 0x49400a412d825a 0x4ce0998014824b 0x52098c1310029))) (q (q (w 0x112c00a412f825e 0x1ee03d80148677 0x520c0c1810029 0x61400a417f82fe) (w 0x4ae0958014830b 0x5206cc0d90029 0x1dc00a40d381a6 0x1d603a801480ef)) (q (w 0x520bac1750029 0x4e400a417382e6 0x4f609e80148273 0x5209dc13b0029) (w 0x108c0684015826a 0x4d616f830e81a3 0xae219fc26307f1 0xae61dd88c50a1a)))) (q (q (q (w 0x32da0fcc1f9095d 0x49417243478d4e 0x2abc0598a8a86ab 0x22b4397869f111e) (w 0x2ce2aa87210e52 0x194c32782270d35 0xb4523827703aa 0x161c24a88ab115a)) (q (w 0xa9c00d810a83ab 0x1b4c5d8801b8952 0x11d423b81d50c52 0x256c24a858507ae) (w 0x42e29885d3022a 0x100a0eac7030ded 0x42113c079008a 0x364008427782be))) (q (q (w 0x4ec11f82e486b3 0xdae03a813e847f 0x33121bcc0750275 0x4a400a438389d6) (w 0xb5c0c08320871f 0xe56173830e8727 0x25a1cdc2e70049 0x18c17dc30105f6)) (q (w 0x7ce136832d03e6 0x9b61d682630721 0xe42017c02f027d 0xbc113432d846a) (w 0xe762d18bee805f 0x4fa170c1f105c1 0xc3a069c07701a6 0x90418b43a7858e)))))) (q (q (q (q (q (w 0xb9c16683c30316 0xe8c4ac824c8317 0x137a039c073075a 0x262a0c3c309030e) (w 0x2fe02c80bf181e 0x5ea184c2fb074d 0x1cbc38c86c9006a 0xc2c012417b8e1e)) (q (w 0x1d404b43a38d2e 0xb8e09282e2874f 0xeb609f80770dfd 0xb8a170c30505c1) (w 0xbe416042e38606 0xbe60c280968583 0x5d40c2834b0665 0x1ec09f4215842a))) (q (q (w 0x61418e43038676 0x5ea199c34b012e 0xebe2e1844108a2 0x123a1d8c045091d) (w 0x11424943b3858a 0xf0e17b80248773 0xc3a1e2c2fb0639 0xcb43b0430f85ee)) (q (w 0xc74185834a865b 0x1bfa1e4c2f7004a 0xf6609f80d902be 0x57c1eec0770021) (w 0x4a41bc43e1827e 0xf621f4c0450253 0x1e401743d980ea 0x8fa017c0450856)))) (q (q (q (w 0xf6404c423f824a 0x114019881707b3 0xfc606c86fe87d7 0xcc1ba83ad875a) (w 0xc5a1f5c3eb008a 0x205a1fbc2870596 0xc041a543eb87d6 0x8a21fec31b07f7)) (q (w 0xcec1a58391024a 0x25a114c31d075a 0x6140ba83ad85c2 0xc0c17b80948807) (w 0x205c17b837507e2 0x25c170881687e3 0xfc61f8818502ea 0x26d410480bb10f5))) (q (q (w 0x218a05dc3f107d6 0xfc41f582eb04be 0xd2c11883548413 0x2002114c31d0452) (w 0x2ec3ca835d0412 0x108c44942098452 0x1d411a887b0492 0x10fc19d83910412)) (q (w 0x8a41ec80990626 0xfac1e580bb0f2a 0x1b0a05dc81707e2 0x20ec2298b51068e) (w 0x10b443c880110c6 0x8262088029059e 0x1aac09b83450dfd 0x4ac08982bf0412))))) (q (q (q (q (w 0xc64172812f025a 0xfc41f5809903e2 0xd2c0c0879502d2 0x2ec0c28175012e) (w 0xb0c14940bb902e 0x5fc0b983ac8413 0xc7c20080a082e7 0x9641c840a1859a)) (q (w 0xc2c1cd417f84c6 0xb0e16c85068453 0xbd41fb8bd91055 0xe0c18443138596) (w 0x4d618281348613 0x4fa182c18f005d 0xb8617182e1074e 0xa9615285cf0e09))) (q (q (w 0xeb20f2c1e50581 0x13b42cd42c185c6 0xb3410a42e3858e 0xa40cc8a1e868b) (w 0xd2c1f483c486ab 0x10a41e4848d0616 0x75a1aec033008a 0x89c249813906da)) (q (w 0xcc2158079005e 0xfec190402f808a 0xd7401782dd07b6 0x8a41a5402f8066) (w 0xbc173831d03af 0xb9c18d402f8066 0x2072113c18f059a 0xfb41dc422985ee)))) (q (q (q (w 0x10ac0c782fb06db 0x201416a88988707 0xe9e019831c8737 0x287a1cac2df0729) (w 0xfb41d843ad8b4e 0xcc419f8a9a8773 0xfb41d883ed058a 0x1a5c1d342c5900a)) (q (w 0x9401782290616 0x26cc1bc42298452 0x64417b80450663 0x7bc409437985f6) (w 0xf162d083b18fe6 0xf142e9843f0251 0x16ac38888b50f0e 0xee405d82130a62))) (q (q (w 0x1a5c04e819105d6 0xc0417382f70452 0x4a61bc82fb005e 0x4a401783a3074d) (w 0x4a614383a6805f 0x219a0c8c30317f9 0xb02114c8690052 0x5cc17043798146)) (q (w 0x50c15a4173887e 0xa6c016816f028a 0x55e0ab858a8287 0x1c6c33180d11865) (w 0x108c2d687110e4a 0xb8603b890c82df 0x2821d1c43f1225 0x6dc42040a185ce))))))) (q (q (q (q (q (q (w 0xee64da8840836f 0xc74012815b05f1 0x60a09ac2f7026a 0x9418d831902b6) (w 0x184a0adc2f7061e 0xbea0c1c6df055a 0xab618c8321030a 0xc6e17d81750635)) (q (w 0xf1616b82db0fa9 0xe3a17cc17505f1 0xbdc18082fb00ea 0xe4e1438392871f) (w 0xb1e16381990611 0x180c3488cb30955 0x1254333866b0e4a 0x22b4326835a8613))) (q (q (w 0x3be387871b01de 0xd6e3b48a611189 0x32c07c83a3027d 0x3f41b240f98846) (w 0x1ae43418049069e 0x3a40708b8b0016 0x95c0cb40fd8356 0x41c4e388c51072)) (q (w 0x22ac49782a301fa 0x1b2434986050e1e 0x198c14d82970e32 0x3f621185ad0e36) (w 0x5d40c281e5012d 0x65e17382cb07ee 0x1b542558adf1065 0xab40c083fc83cb)))) (q (q (q (w 0x1e0416c879a86cb 0xa1c3c043a3878a 0xb021e2c365055a 0xf6617b831d0482) (w 0xb5c1f4c1810f82 0x100c181809487d7 0xfac263878705ee 0xbdc201831687d7)) (q (w 0xf161f583c487e3 0x22121f5c21f08f9 0x521fdc1f50086 0x561a5812505c2) (w 0xc243b4815d138d 0x4960d781d316fa 0x243411a80c100c1 0x57c5fa830317fa))) (q (q (w 0x50c1f5415d903a 0x6dc2c282750a9e 0x1b4c36b88ab0df6 0x50e42083d10eee) (w 0x247c2c2801d028d 0x22ac331864d0d3e 0x174c390872d0e52 0x50c56084ab0b3e)) (q (w 0x574420851307a2 0x6bc0fa86db0d92 0x207417b857d105e 0xfec298802f024a) (w 0x2ec3bb88070302 0x20740af8bf502e6 0x761e282db059a 0xd7c3268ac71395))))) (q (q (q (q (w 0x11f423c870102d2 0x1e2c1e8858503f2 0x6bc36d86c90eb6 0x4f20a1c44d0a62) (w 0x50c21f84c71256 0x942a7871500ee 0x49417b815f061e 0xb3c2988785103a)) (q (w 0x7439e879b042e 0x761e280bb005e 0x7600e815b1039 0x200a077c1af01dd) (w 0x5940304125916a 0x9418e834b0156 0x604163881b05ee 0x15c36f835a804b))) (q (q (w 0x50441f81cf002e 0xd2c0cc81fd1396 0x2ad41c7831d04e2 0x193438788ab0b9a) (w 0x1c6c33182a90196 0xf140d7801d0b56 0xa6450340178176 0x49400f843f06b6)) (q (w 0x9400b8c67095e 0x8340c087110e4a 0x2e4154870f1156 0x3bc0d7871b0cc6) (w 0x7416685ab006e 0x161200bc0bb078a 0xa0c1e882730ac6 0x1bbc340801f065e)))) (q (q (q (w 0x168c34d85930552 0x20a4255895b0886 0x30e41b78b6d0a56 0x198c0d780170a62) (w 0x1c4445a87250e36 0xbc2d587170d3e 0x5e05d83c5003a 0x4403984c7027d)) (q (w 0x2541208075030a 0xb9c3c3815f0582 0x169c0fa801705ba 0xab200bc3c5003a) (w 0x56c3c3401d8332 0xaa00bc01706ca 0xe5404b401f859e 0x66418e8175030a))) (q (q (w 0xf62030c2e7004b 0x36418140738806 0x834221811c812b 0x1be44558663024a) (w 0x14c40d786f70e02 0x50e039881c827b 0xab4120831b0695 0x56e06c890c828f)) (q (w 0x5763a282cb0419 0xb8c1e380f901f9 0xa5c040884d101a 0x2e0c0518075118a) (w 0xbec3e0880b0fe6 0xc7417582f705ce 0x4d45ff40818332 0x6642cc8259067e)))))) (q (q (q (q (q (w 0x6140ba809705be 0xc34226847f078e 0x61418a809705be 0x574040816902ea) (w 0x198c38788ab081e 0x16b438c86c90e36 0xb0440d40818846 0xc7207cc2410332)) (q (w 0x206a07ec0f905ce 0x61404b83950806 0x7d416e80fd02ea 0x2062d380f70102) (w 0x42207ec3bb0305 0x5b41eb8b690152 0x2a645580af01fa 0x6ac05482a70545))) (q (q (w 0x2e0c016829702de 0x198c38788ab0fe6 0x1c64364871b0c0a 0x1c9463387170d3e) (w 0x1c4445a853112b6 0xb0407ec4230b5a 0x5ba0b2c0bb005e 0x198c6198173819e)) (q (w 0x22d4298895b0e36 0x60e21185ad0e22 0x151c1d2805f0021 0x1d41268113046a) (w 0xa1c07e815f02ca 0x15f42d380f705ba 0x22ac0ae8183034a 0x20421185ad0e1e)))) (q (q (q (w 0x2ec01780170286 0x2acc04a86ea80bf 0xb2c3e0815f0412 0x4b4172405f80be) (w 0x3f41d481f1012b 0x6942d380f705ba 0x100c3e041658306 0xc5404b81650596)) (q (w 0x57402f8175030a 0x108c2d6870f1156 0x2ec00b81430102 0xf455f405f805e) (w 0x60c067844300ba 0x2d54336836f0a56 0x14c44ad805f035e 0x193433180bb0102))) (q (q (w 0x1c4445a87250e36 0x5c0a184230b5a 0xa6c054405f805e 0x161c3df814102e2) (w 0x83413882870696 0x6cc0d583f11156 0x22ac10680fd0306 0x1b2438d86050e1e)) (q (w 0x319c38b869f0e32 0x1c9400e840f0a62 0x20621185ad0e22 0x25c4a1891b0025) (w 0x5a40ba8185034a 0x1f043a883f70306 0x108c2d6871b0c0a 0x103c04082e7177a))))) (q (q (q (q (w 0xfc2009c01d01ee 0x20600e881b01f2 0xfc0008a6b00b9 0x14ac0c1895b0886) (w 0x204298836f1872 0x1a4c02f8013035e 0x1c4438c8725116a 0xbc0a184230b5a)) (q (w 0x1efa000c0170176 0x11dc0ab401385b2 0x1c7a00bc16b02da 0xbb41c2402f81b2) (w 0x13419a80f280bb 0x20e4105405f8536 0x2064ec80e103b6 0x262054cbd905f1))) (q (q (w 0x3ce1908319030a 0x3e6019804503bd 0x276a009c01f0025 0x15a413740fd8d62) (w 0x50e14081e7046e 0x55e04b81f105c9 0x170c24a81d516b9 0x2ec14d85310002)) (q (w 0x5b453987ac82cb 0x2a5a02ac42100aa 0x14c42c286f9054e 0x28644f5870e8367) (w 0xa6c00085c30176 0xfb404c8812836f 0x276c0fd844d091e 0x114094803305d6)))) (q (q (q (w 0xda0e7c72f0002 0x16b438781cf0eae 0xdac04c41cf82ee 0x4a40198787098e) (w 0x3e420781cf008a 0x170c0b041cf881e 0x2ec24a829b0002 0x2ff20b0c79b10d2)) (q (w 0x20741ef809902fa 0x8f40b084ed0252 0x584129825482c3 0x103c09081cf004e) (w 0xe9a013c40f03ba 0x103c0cc802713f2 0xb741fa87c082c3 0x73e0f8896e82fb))) (q (q (w 0x4840cc816102f9 0x3e41828027081e 0x90c4094027881e 0x24020b0c0010176) (w 0xcc424580bd051a 0xfdc0f4828906e6 0x293a05ec0330596 0x7a40b182fd05fe)) (q (w 0x2ba0b1c2cb07ee 0xb407482ef13de 0x58c5c187f303de 0x1d440bb81611026) (w 0x22ac2988787101a 0x1c5c34f870f0d4e 0x9c05d80330b56 0x2d455741618002))))))))) (q (q (q (q (q (q (q (q (w 0x170c24a8555106a 0x1c3c39788ad0a62 0x42d587170d3e 0x36438640b58176) (w 0x5f61ee813e82c7 0x83405a83e506b2 0x10fc01981610626 0x1c3c45585311142)) (q (w 0x401380bb0b56 0xc1c5d382e482c3 0x4fa0eac1f1120e 0x1ac0af815b05c2) (w 0x5840228033103a 0x586181839080d7 0x1ac04ec2870139 0x1ae45c58c5280d7))) (q (q (w 0x39421d845d0d3a 0x276c06f81fb01c2 0x1cbc45588a1056a 0x1c443928c670e1e) (w 0x2ec29880010b56 0x1afc26a40df8536 0x14406f40e581b2 0x1c3c4558531005a)) (q (w 0x42d587170d3e 0x153c0b180518176 0xf940be84c701ca 0xcc10680b509e6) (w 0x2284387843f1156 0x14c4000806b0b56 0x37e18980270176 0x35a0edc4f312e9)))) (q (q (q (w 0x13cc2a781db01ca 0x1fcc21f80b500a2 0x109c45087870ea2 0x2ec298800100d6) (w 0x2f2028c0df004e 0x22843a8843f016a 0x14c403584270002 0x37c02880270176)) (q (w 0x1140198188804f 0x27403582c3004e 0x5f406c86ea804f 0x1f04022803302be) (w 0xa741bf4027804e 0x2afc1428bef04a2 0x1c6c326860514f6 0x6bc2d184ad0646))) (q (q (w 0xaa405d87110e4a 0x193455f803d0cc6 0x14605d81af0e36 0x4fc03a8289074d) (w 0x176c2a782b680d7 0x1a742d1843b033e 0x20a42958c530956 0x15f41b7853116da)) (q (w 0x1cbc2e181af03ea 0x16ac38887250e1e 0x27601380bb0002 0x27414c80330759) (w 0x2f601381f5008a 0xe9a06bc3031595 0x32c03540df85ea 0x9c06f880d00a2))))) (q (q (q (q (w 0x9e02282990066 0x2f401380df0f0d 0x16ac022809d0532 0x5f406c80aa804f) (w 0xcc01380f90c1a 0x1c32013c09d008a 0xfc52140518082 0x1b5c5e4872f0df6)) (q (w 0x148a01fc5550da6 0x57c486406b81b2 0x207404683e08157 0x9e0138033008a) (w 0xd32046c69b01f9 0x27440d40bd8132 0x1e41f083050062 0x2074013818f008a))) (q (q (w 0x63c022807907c2 0x153c1fc4027804e 0x4fc03b80aa8063 0x2ae11f834a813b) (w 0x198c36b8cb10551 0x14c42e9872d0e4e 0x37e00085c30176 0x184c0298275159d)) (q (w 0x1ccc08740e58c7a 0x6d40cf843f0d8a 0x9c05d842f01aa 0xee400085c30536) (w 0x1e6c3ad878a81ab 0x14c453a80d501f3 0x2ec14d80010b86 0x43e4da81b481ab)))) (q (q (q (w 0x15c380864d1395 0x2ec01382751106 0x1ce40768b0680af 0x1a6c02b80fd0d42) (w 0x239c22084430aa6 0x14c453a83d111d2 0xa6c22985c301aa 0x15e01380010176)) (q (w 0xcec44283df17f9 0x15c10b810f136a 0x26d43c24057903a 0x19404c40d5900e) (w 0x54060831d022e 0x21045fe815f046a 0x43c4da80790676 0x104420980f90302))) (q (q (w 0x9c06a881d00ae 0x1e444da886880af 0x26d439e405780ae 0x14202bc0570eee) (w 0x14c4450843f01a6 0x12c3c280370302 0x19605d80270002 0x9e444189310119)) (q (w 0x14c40a5852b022a 0x42e180270176 0x22d4392870f0e5e 0x23638b869f0e22) (w 0x14c40468411033d 0x6bc38880010b86 0x30f2046c29b0176 0x204c0c080790606)))))) (q (q (q (q (q (w 0x1943fe85ab011a 0x15c032879100ae 0x1d34025876280cb 0x9c000805700ca) (w 0x1961c987d480af 0xf440e8408d936a 0x14c433e878b0f22 0x85c3c084f1033a)) (q (w 0xe8c2e1808d0f36 0x402b80270176 0x42f880ba811b 0x34e1c987ca8183) (w 0x3b600080270096 0x3b407cc3930f7d 0x161202bc08d00ae 0xb408a811100b6))) (q (q (w 0x2ec29883d104f2 0x22ac00085c3004e 0x1c4445a870f0e5e 0x1a7c38c86c90d26) (w 0x264045405b8e2e 0x22e0ba8185012e 0x1e14000809b004d 0x5f202bc08d00ae)) (q (w 0xa3c04b408d887e 0xa4c0b08175030a 0x26e263878705ea 0x70a02bc057068a) (w 0x57c123838100ee 0x3b65fe8253046a 0x160c4428199103a 0xc0c4da80bb03ea)))) (q (q (q (w 0x194000818100f2 0x19602b89b501aa 0xda40778531006d 0x35605d81af0b56) (w 0x2882077c06500ae 0x42e180bb092a 0x15c03280ef01f2 0x1e4422982a080cb)) (q (w 0x170c05d82170536 0x354077c0270002 0x356032878500ae 0x57c12381bb0e29) (w 0x3e61438263046a 0x7c4172812d04c9 0x5d40c280970132 0x131c39280f902c2))) (q (q (w 0x2d438887990f0e 0x3543c082870b56 0x19439e878501de 0x15e02b80bb092a) (w 0x15e02b809b068a 0x1b041088ac10319 0x1c9c33386470dae 0x174c09280cd019e)) (q (w 0x2ec0d7853101be 0x42e1829b14ea 0x1d1c295869a80cb 0x196c32f872f114a) (w 0x26e01380010176 0x3cc06ac1750695 0x3dc16e881d0796 0x7b2077c05703ea))))) (q (q (q (q (w 0x6bc03281250c8e 0x832032c0bb0a62 0x170c32d809b1156 0xac407f409b8002) (w 0x199c32386c10422 0x170c14d8a75023a 0x9c03284430002 0x3e605d8b9d066a)) (q (w 0xec01c803d11e1 0x1104221809b01f2 0x170c14d8a7500ca 0x14c409e8883035e) (w 0xe601380010176 0x1c9c2f786d71581 0x1e3406680cf0396 0x170c06f86d90ba6))) (q (q (w 0x14c40d780270002 0x73c04b403d8176 0x10fc1f08175030a 0x1ff420b8453007a) (w 0xe43a6804102c6 0x15c0138001103a 0x2e7461082108073 0x198c302866f066a)) (q (w 0x97c0748aff0e76 0x42e180bb082e 0x81c2a78867004e 0xa406b403d8052) (w 0x7c404a82488083 0x6141a58099012e 0xf4020406582ea 0x2074048806500d6)))) (q (q (q (w 0xa401c8037044a 0x3b201cc05701de 0x6d4442833b0332 0x1c4000403d83ea) (w 0x1044338235004e 0x160c014809100ca 0x1ac00080bb00ae 0x160c40e803d0052)) (q (w 0x290a01ec0bb0002 0x4f42aa84ab11c6 0xf401b874d0a62 0x9c2e18057035e) (w 0xe405d8001092a 0xc7403f88688073 0xf602b80270002 0x1ec035c1370021))) (q (q (w 0xc5404b814317fa 0x3cc01e8175030a 0x1f5440e828707ca 0x1f2c4a08836807b) (w 0x22ac106878d068e 0xf8421f85d30e42 0x15c01380010b86 0x16da038c0bb0a62)) (q (w 0x22ac106878d0716 0x10fc1ff85d30e42 0x15c01380010b86 0x1baa03dc0bb0a62) (w 0x2ac18b82d902be 0x9c000825f05d6 0x1f2c1f2870a80ff 0x1c406c807b00fe))))))) (q (q (q (q (q (q (w 0x181441c407180ae 0xf445a887670d9a 0x405d87c50f1a 0xf94035407b804e) (w 0x3a4177807a80d7 0x1d143e5845304be 0xafc208842d00d6 0x4ac096812f0226)) (q (w 0x26404b81f105ca 0x5a40ba81850696 0x15c013800100e2 0xf601c803d06ae) (w 0xf940ad808b0321 0x49c40e819907be 0xe401e8121081e 0x11bc1538104807b))) (q (q (w 0x2abc5d882b108d6 0x18143928a491516 0x1c0437c88ad0e5e 0x2cc2e9810b0dee) (w 0x125401385c302ca 0x42aa80bb0a62 0x8345868b8480d7 0x1ae05d849500d6)) (q (w 0x92403a8133023d 0x2740c88263046a 0x94c03240718332 0x20740af815b00e2) (w 0x1ac090840f00e3 0xf602b8039007a 0x1efc3f9828701e5 0xe401e88070026)))) (q (q (q (w 0x20cc2f784a88027 0x5b402e40398176 0x3844c788c5020e 0x9c21180010072) (w 0x110c2e881e48073 0xcd402f83c10882 0x2e741068183006e 0x1c3c4558423035e)) (q (w 0x1c9438d864d0cc6 0x286438c86c90e22 0x402b80bb004e 0xe60d58038807b) (w 0x45402d8183054e 0x170c211853104f2 0x22d439286051156 0x1c3c07a804b0e22))) (q (q (w 0x1c6c331829b052e 0x2ec00080271432 0x263c20388c480b7 0xebc06680e10d36) (w 0x28e46648535011e 0x1c3c45585c30846 0x1c643648711116a 0x1c6c331829b052e)) (q (w 0x2ec00080271432 0x34401c816e80bb 0x17422084430ba2 0x1c4439286051156) (w 0x198c14b870f01ea 0x2ec0138a190e36 0x231201cc29b0002 0x1c070808105da))))) (q (q (q (q (w 0x23a003c0270002 0x108c51c8cc90a6a 0x1c4445a870f0b86 0x9c50c87190d92) (w 0x1f1a02ec0bb0002 0x17440b788331716 0x1c02e84410886 0x3d430288ab0072)) (q (w 0x198c14d82970e1e 0x40138a190e36 0x9c0db805b0176 0x117c03381be800f) (w 0x9e408a8183054e 0x1c01b85310182 0x181445a869f041a 0x1c4438b88ab0e5e))) (q (q (w 0x2ec50c870f0e36 0x170c02b80270846 0x1e009803d0002 0xb2c17a80a907ed) (w 0xbac0b483f68027 0x422885df08f6 0xb2c10a4039804e 0x9c5f08000807b)) (q (w 0x14c42978a5d00b7 0x110400085c30176 0x1432035c0270886 0x29741788183054e) (w 0x19d402d89db1846 0x18142e184230bf2 0x1cbc22184410e36 0x9c50c80bb0e1e)))) (q (q (q (w 0xa94255407b8002 0xf4035807b092e 0x1c3c39780070556 0x15c50c87110e4a) (w 0x5ea035c0bb004e 0x16e013800100b6 0x1baa03dc39d052d 0x93412380770462)) (q (w 0x1fc14f899880ff 0x16c03d805d019a 0x14d40cc803d0f82 0x174c664840f0a52) (w 0x2ec003806b0182 0x1c6c33185c30846 0x286438888b50e4a 0x16e000802700ae))) (q (q (w 0x16c3a280130ea1 0xa941b4405b800e 0x286424a87110ba2 0xb42035c0bb004e) (w 0xe24a800317de 0xb2c00982d31025 0x1c64364872f0846 0x2e1405a840f0332)) (q (w 0x1ac24a870f115a 0x9c02b8a190b86 0x1fa03dc0bb0002 0xa7406682a9034a) (w 0x8ec229800300ba 0x164c34d86430d0a 0x198c39784230472 0x1c6436487250e36)))))) (q (q (q (q (q (w 0x332405a840f0332 0x1ac2e985350a52 0x1f0438888b50b86 0x125438788ad170a) (w 0x401380571432 0xf3c0cd40038176 0xd403d800308a2 0x16c24a8b8500d6)) (q (w 0x1c64456872f0d92 0xaac05d8a190e1e 0x15c0138423000e 0x19b2001c0010b86) (w 0x108c22085d102e6 0x19340d781ed0cc6 0x2ec0138a190e36 0x2b4c12881b080b7))) (q (q (w 0x17429a819b0d42 0x174c66480350782 0x2e740f6818300b6 0x193445a86c9035e) (w 0x1c4438c872f0cc6 0xc50c870f0e36 0x108c05d80070556 0x42e18057004e)) (q (w 0x45ea87ca8007 0xeac49f80dd004e 0x24fa02dc01f103a 0x1c0440e8605155a) (w 0x20da035c2e900bb 0xd3c03586a100aa 0x114c22b846d08de 0x7c0ce80010242)))) (q (q (q (w 0x164c342802b004e 0x14341da87c480ab 0x207417883ab02d6 0x308c01581210556) (w 0x14c42e1805513b6 0x67400081210176 0x17e433a801f0056 0x15601384430882)) (q (w 0x20cc02d8bc10955 0x15406680cf1716 0xac05d81210a62 0x9c22084430b26) (w 0x1d14009835680ab 0x1ce4356805a80d7 0xe2c2de405580aa 0x15202dc4110842))) (q (q (w 0xac00f805b00d6 0x9c02b8003000e 0x16140d9805c80ab 0x14c400f846d08de) (w 0x9c01581210176 0x1f14009881c80bb 0x154c02e88e707a2 0x67402d8055092e)) (q (w 0x7c00085c300ae 0xac0908531004e 0x15605d8003000e 0x1814392801b0955) (w 0x1ccc1eb847707a2 0x17455788e70e76 0x9c22185310b86 0x4842aa80bb092a))))) (q (q (q (q (w 0x15545d080010056 0x42e1805700aa 0xac0908531004e 0x6e05d8003000e) (w 0x1e3411d8453106d 0x1c84397869b00d6 0x170c2e9872b0d92 0x2ec09085310002)) (q (w 0x9c02b805b033a 0xe45cd87c480ab 0xe6013800108a2 0x5b43f08c790eb1) (w 0x9c24082e90b16 0xa1c0d2821a80bb 0xf4402a87c50a56 0xd401c805d079a))) (q (q (w 0x1cbc02b819d00b6 0x1c9c36b868f0e42 0x1cac36487290d3e 0x9c00085c30ba6) (w 0xe605d81210a62 0x2e142c380350235 0x15542388a8b12ae 0x1a7c3648039092a)) (q (w 0x1ca439588ad0e5e 0x14c400d85d30e42 0x1c015801f0242 0x42e180bb0006) (w 0x114c114401b804e 0x28da00fc0270002 0x1c9456084ab0106 0x297439d87330cc6)))) (q (q (q (w 0x6bc0008617003e 0xc0a01cc2250176 0x94c5fe815b00ca 0xbd414988850c72) (w 0x16e167819c80ab 0x7c5e5854f00aa 0x5ac0aa401f8002 0xb2406e8c210212)) (q (w 0x80c0ff8251038e 0x193400f823d00b2 0x1b4c36e872f0c0a 0xbd401c84970956) (w 0x170c11285d1103a 0x9c22184410002 0xc00381af00ae 0xcca00fc0bb0036))) (q (q (w 0x1d0c61182f10282 0x16c43481d508a6 0x42e182ab01ee 0xe640e82f5004e) (w 0x1ddc4208c31113d 0x147a02ac0270002 0x614044405d8c92 0x174138831700d7)) (q (w 0x154167806f038e 0x6bc229846d069e 0x440e82f50a62 0xc05d801b00ae) (w 0x11042c98685000e 0x230202ac0270886 0x2ec0d7802704f6 0xb3c035806880bb)))))))) (q (q (q (q (q (q (w 0x5040b5805d1082 0x276c61182f1010e 0x17e433a803900aa 0x110c22085c30556) (w 0x400f881d05ea 0xc00d8057004e 0x11b42f94039800e 0x154c2958bcb0dae)) (q (w 0x6bc01380010072 0x2ec00f85310036 0x19340f6811c8073 0xe439d87330cc6) (w 0x15c05d81af003e 0x7e01384430036 0x105c434805b106d 0xc02b801f0842))) (q (q (w 0x92200fc007004e 0x56c11882e50262 0x19444281910332 0x1040f5802e8073) (w 0x19401c802900de 0x242017c2f50526 0xbe40e802f04a6 0x3940ff81030069)) (q (w 0x2b042ac800b185a 0x1ccc36b81ed1486 0x33c39386470df2 0x174c09286c9019a) (w 0xbc29886db01be 0x1c1558057035e 0x42e180bb0006 0x7e00f801b004e)))) (q (q (q (w 0xbe17a82930071 0xc5a01cc88504a6 0xa4167809100ca 0x207414c82f50072) (w 0x1060018007087e 0x104298803f16d9 0x42e180070556 0xfe05d801b003e)) (q (w 0xbd401782cf1239 0x24401480388083 0xe640e81f50082 0xe4298893516d9) (w 0x170c00d801f007e 0xc00380010176 0x9c02588248007 0x1e00187f50002))) (q (q (w 0xeac3e181af10a9 0x286438887251016 0x1d5401383450f12 0xdf41918009000a) (w 0xc00380bb070e 0x1c009880a800b 0x6bc49c40078006 0x2ec00280070f86)) (q (w 0x6e2002c0030646 0x9c19383250b86 0x1fd414d87890002 0x208421089a6800f) (w 0xc8c192802700b6 0x2ec4da8789064e 0x2d5c4578c668013 0x26d400385310012))))) (q (q (q (q (w 0xc94002882f041e 0x600080bb0006 0x5642ca40038942 0x41d0832b0332) (w 0x26cc049848a800b 0x1e4022813907c2 0x2003c18f0856 0x78c40c400986a6)) (q (w 0x139c4b9801106a2 0x2009c00110ca 0x13f4000401b866e 0x9e27c8000803f) (w 0x201cc4bd0001 0x12d4000403f896e 0x1561a180008083 0x202bc27f0001))) (q (q (w 0xa2c000405b8976 0x1a64b9800080bb 0x2035c3710001 0xd04000406f86ee) (w 0x1fe19e800080f7 0x2040c8ef0001 0xe640004083871a 0x2261cf8000810f)) (q (w 0x2045c2450001 0x31c000408f89c6 0x2561d080008127 0x204dc9490001) (w 0x1394000409d8aee 0x2ae27380008153 0x2059c7e30001 0x24f400040b58496)))) (q (q (q (w 0x3064f480008177 0x2063c1a90001 0x8c00040d18712 0x35e1f980008047) (w 0x2001c00302a5 0xd8400040dd924a 0x3960de800081bf 0x2076c1c10001)) (q (w 0x158400040ef881a 0x3e6086800081eb 0x207ec1a70001 0xefc1c840018326) (w 0xf9c316831081ff 0x22400880ab12ea 0x40e0558069050e 0x16e044807f00b5))) (q (q (w 0xb43758a670e39 0xf4408880670096 0x131c0b180d90842 0xb740d181c90196) (w 0x1c2c0748b8680cf 0x36414d892f0dd6 0x5f406584c702c6 0x10fc033803311ae)) (q (w 0xe429485d30122 0x1c3c39788ab0b86 0x22d438d86050cc6 0x1a7c38c86c90e22) (w 0x3f408185ab0e2e 0x1fe02a801080cf 0xae2033c00500ce 0xd9c1ea805f019a)))))) (q (q (q (q (w 0xcd40bb80bf00b2 0x1f0440687870296 0x1814331870f1156 0x1c64349871b0c9a) (w 0xca440d87f30b56 0x8340ca803901f2 0x3442d5870f1156 0x1407e810300ce)) (q (w 0x35c48640058012 0x207201cc00501ba 0x1401c80dd01f2 0xe604a80ba800b) (w 0x5e202fc0c70021 0x25406080390026 0x4440534013800a 0x107c0a5851504f2))) (q (q (w 0x20dc3e58391022a 0x1b2434f820d10ce 0x22ac39788b50d26 0x1c3c38887190e2e) (w 0x12c2e183030b56 0xe604e818100f2 0xe2033c41f001d 0x4c00280090726)) (q (w 0x16e055805a8073 0x256004809d000d 0xe600980050072 0x2d440a288830de1) (w 0x114c3a185d10ab2 0x1efc3fe8c43010a 0x1c3c397874d0726 0x1c5c34f87190d92)))) (q (q (q (w 0x2743fb81230b5a 0x3b402840a7900a 0x4c01c8005014e 0x4e0098005012a) (w 0x1740af8015048d 0x60440e8191046a 0x3b4486401580f2 0x4c0028015018e)) (q (w 0x11404d8006800b 0x16a003c42b00f2 0x11c3c5401381ca 0x1741c8401582ee) (w 0x39435f826a8073 0x44a023c0ed018e 0x78c00840518162 0xd44055806909b6))) (w 0x1404e814705ba 0xd3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1925253),(1,99143871094920108889940038),(2,1116992771669672002),(3,16107380832),(4,165),(5,14499438098204019703812),(6,12282306713),(7,900789752583364680),(8,1327236),(9,1384550),(10,9150485864056416378969),(11,7464206541237269428756760838217734),(12,544996034964021289),(13,1646789),(14,16174743678),(15,16712016041),(16,4203938216590089765073433504088909126889185304),(17,1941616),(18,132503903330430),(19,16175145129),(20,2040049),(21,136351723749416),(22,13578199816264370020399),(23,9150648012888616140912),(24,1085497266528305263),(25,1319008),(26,945892580172179104599559045151),(27,12214730806),(28,1941708),(30,1499305),(31,15839592612),(32,15839592644),(33,132503366336632),(34,1810528),(35,127555563987046),(36,7140274776597630137997032073461790),(37,572023679639806007),(38,93702672037591191327629337),(39,10330573038178879610885),(40,792727003912609929),(42,1613957),(43,1941709),(45,11342741606),(46,1941739),(47,1351812),(48,16174735486),(50,15839223969),(51,900789752583430233),(52,9150404805862273892418),(53,1679523),(54,900803498022609028),(55,15772024995),(56,16644972664),(57,1532030),(58,1187981),(59,1155205),(60,1253525),(61,15570935941),(62,163421989345395428246471966726),(63,1613986),(64,15571034276),(65,132501755494533),(66,572023680512303191),(67,16174842025),(68,15772483748),(69,16174940329),(70,89071180480605),(71,16712015974),(72,16108068976),(73,1605795),(75,11678236816),(76,12819325072),(78,13490225254),(79,21103786600415719358541737084374401030),(80,1085468126248902782),(82,732874407416674859949769293830),(84,15638012006),(86,12101460469257546768401),(87,911158025127214105867250286598),(89,2039977),(90,129205166964876),(91,131955422724237),(92,12214730803),(94,132503701815440),(97,40047821160970891077406837174342312033),(99,1351843),(100,104465886871705),(104,237),(105,10268360744),(106,1450145),(107,1933445),(108,1220741),(109,60452489658759507140681768),(110,16644939896),(111,1121497474097553574),(114,1384613),(117,4686017992406457573417),(119,132506923114660),(120,74960780085759623610294369),(121,12550865072),(122,132506990543017),(124,15839223971),(125,38387896323316145659297880),(127,112161327448227),(128,1720444884026663003),(137,96768433094796),(138,1711434936194179149),(140,544992183451983894),(148,12752068704),(150,10805797005),(154,132503701946494),(157,120957017735308),(159,120957017686156),(163,1507454),(164,104465954054304),(171,855786744142053520),(173,136350314700920),(174,170436717772807),(175,1532067),(176,15704785044),(179,120959701614664),(184,170431751839791),(186,1319071),(187,109959283679257),(191,1974509),(192,1319065),(194,1319057),(195,71335294218790557849731174),(196,136354207105144),(197,100615582629990),(199,10805780576),(200,1117021361186963576),(203,12282306686),(204,1974449),(208,57430876338229554359500903),(209,74961518284327128849875041),(226,9150666052577034305639),(230,13208440776058034528291),(235,100617193242720),(236,10846928735012546469922),(240,89467521238477271565762601),(245,100616522457190),(249,39715433032383527419405056704624402535),(251,129661094579312764018679833),(258,1004369244270026825),(262,20805238791),(265,16107511920),(271,130854635421791),(272,74957828498595596609069081),(275,100615582629984),(277,11745452195),(278,842274297670336615),(279,130857723322543),(281,130857723322531),(291,129754184630436),(294,129754184581260),(302,104464947347609),(303,4685909891718998056985),(304,8855337975371818467431),(307,1396172513025007638),(308,4685981958111478079561),(309,8560181062994285076582),(310,16175177949),(315,1532036),(318,1450159),(323,1450153),(324,12819292304),(328,7379517376978602893321),(329,15772139707),(343,13208332666024256495639),(349,59485528957200231372036462875813158918),(350,4686022500404601536600),(354,3874390892834631538197670201655350),(362,132507192090750),(367,132507191599230),(371,12819292286),(372,1657386792527724591),(379,12819325054),(380,1425569),(381,12818972798),(384,12819095678),(385,13758627988),(389,122606217838688),(390,130856783429758),(391,15973441662),(406,13691740343),(410,1387138924551544837),(412,886396201584032948441445433350),(413,1810637),(418,1499289),(424,1638599),(426,1085467577030017176),(427,2039994),(430,16711139424),(438,1085486268190695520),(442,12752216227),(444,12550389777),(445,16174735513),(449,1085472523825430624),(456,1917132),(457,1384601),(459,519972560624353408205409619041224088485894),(461,72241472002579081741467702),(467,12752126048),(468,842269348928454796),(472,6863008517076749271065),(473,72241435226220261983371360),(475,1085486271210717280),(477,163424709612943488351884935172),(478,31133492715769044853112836),(481,14899699838),(484,102815075647584),(485,12550865056),(493,1116997173407645848),(494,1327245),(497,132505178579040),(500,92369245421608),(502,132505178087520),(503,1080978823225868385),(506,102816686669920),(507,104465886945440),(508,1085498367919390878),(513,12550676606),(519,16107044904),(526,1071986469458133136),(532,16711884896),(533,14563876960),(539,38387896287281848330412073),(582,999920078052130912),(585,990910679237263456),(609,124826276812130378469539927),(611,10201767960),(648,100067035111527),(680,1612350796187099206),(713,1783483732595408962),(762,14647012050793696116740),(767,16711737446),(770,3547417),(774,16107462768),(805,1844890602695607746580),(806,3547433),(810,65803925462006429123278181138623102982),(817,3547445),(818,12349472831),(823,3547447),(832,3252549),(841,3514697),(845,1769972933713297474),(847,3481969),(857,3318111),(868,3514721),(871,11678261401),(879,4648863258642112184326),(882,109962035494984),(885,92369849450536),(888,2324532972958062346246),(919,3383679),(929,1720444883154165822),(982,12101501001654193037329),(1008,1807988106798641053702),(1011,544992186069606473),(1013,89464311009554755215458329),(1021,16711491686),(1038,1523832),(1050,572023680713678910),(1054,3732416491514145200980609972494409),(1063,163424407381515613989675089924),(1068,262470491963644302907209203716),(1109,3383607),(1110,3383655),(1114,3416445),(1118,3375225),(1129,10330793722806957973526),(1131,109961364316249),(1132,13208364209366475661353),(1173,14966546529),(1187,210015244632126),(1211,4464607518428148457545),(1214,12550856858),(1219,206716306989129),(1241,14966800539),(1242,2039961),(1258,131957435752551),(1260,1396146123604959251),(1267,1085471976150343840),(1275,11437841569857289994281),(1276,105015642751016),(1333,99136086609449551411879961),(1336,227057674510386),(1338,38387896287255459245973545),(1342,84628386437713650757304337),(1346,279807698138960988214537822225),(1357,128656552149046),(1361,16712007863),(1367,14093884496544566927454),(1369,128656552034344),(1370,227057338966066),(1379,12751994929),(1387,1860035030454681622),(1400,38387564200845929960104009),(1407,14093884496544365551703),(1424,102261494194247),(1426,15237474524030059487254),(1433,13577312605487772540976),(1448,106389641527148872540430368),(1452,99135717634043377827258376),(1454,111225861386506744732852297),(1457,13577312601638340780073),(1473,12483739699),(1509,210015244632158),(1524,74958086829595815662329929),(1528,12101964894407857209411),(1535,15705145530),(1542,15237582624166085640230),(1560,21103786607843360405955800021114101766),(1563,99135496273106796059893777),(1568,544992183921860649),(1573,72542928694232192385818678),(1583,196819964190787),(1584,38387896323316145659248702),(1607,206716306907209),(1640,10920981438528873611281),(1641,13208377720163478659113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2432985 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x25607282dd028d 0x84a034c069000a 0xa6c5384027804e 0xa6c55a88bc8137) (w 0x170c034882f0fea 0x16402d87c2814f 0x16b438c869306c6 0xc9404e882102ee)) (q (w 0x1e2441780950646 0x68a02cc0a700d2 0x3fa02dc05501b2 0x1a603581eb018e) (w 0x42017c02f1039 0x1a4008409581ae 0x164034c0d101ae 0x29e02b839080b3))) (q (q (w 0x17fc3fd826b0101 0x20602c808f0b6e 0x164040808f1545 0x20604d87f480b3) (w 0x1a4002882f117a 0x2a4023809c800b 0x57c01c8094808f 0x16403c81810606)) (q (w 0x4c0c38bfe8073 0x16403c81810606 0x1a602e8bfe8027 0xe403483510025) (w 0x16403c81810606 0x782009c005008e 0x62c02c403980f2 0x35a002c013000a)))) (q (q (q (w 0x12009c001014e 0x55a002c059136a 0x11e0c281750132 0xe4202cc36d0179) (w 0x2754172406980f6 0x4c008407b9256 0x6e00d80930027 0x22b426183390e85)) (q (w 0x25f2047c0050e5e 0xbca049c0050342 0x19c410086550ab6 0x2c2fa805302da) (w 0x27640b8814d0776 0x74c00c8c410232 0x1c3c4558335009a 0x1b2438d864d0cc6))) (q (q (w 0x2e00285ad0e32 0x1f02026c14d0dbd 0xe9a029c7870016 0x52204ac2e703ae) (w 0xb4057409b85b2 0x1444036821c805b 0x93402a824700ea 0x6c0bf808701ca)) (q (w 0x84c02ac005052a 0x4b41d4406d804e 0x11e07282f9008e 0x14a4123822b0025) (w 0xf6c17c824f015e 0x20d45e582eb08ae 0x83438b869f03ea 0x16ac387872f1156))))) (q (q (q (q (w 0x1407282870aaa 0x64403a80b4810f 0x57c18e815b0132 0x20740728287008e) (w 0x1b61c9806d010e 0x5fc02980650795 0x14c079881a80a7 0x206a029c01b002a)) (q (w 0x9f40cc82f90796 0x22ac106803700a6 0x16cc38780b914e2 0x14e16e801b002a) (w 0x14e02980711109 0xbac1ed80d50631 0x19600282dd106a 0x207433280d50795))) (q (q (w 0x201c3ea85c3086e 0x1416e805300ca 0x4375405380da 0x23401040659566) (w 0x1418180f900ca 0x19c02580231026 0x1e40c080f7006e 0x8605c801b0b56)) (q (w 0x141e882bb0f89 0x12c56385888097 0x155441a8aaf05d6 0x22b40c085c30042) (w 0x83438b869f0e5e 0x16ac38780811156 0x14c03680050036 0x1c45f488848043)))) (q (q (q (w 0x1400d80211082 0xfa025c03d0043 0x1bc1c8403f818e 0x66402d801100d6) (w 0xcb440640538036 0x1eb404740658036 0x1440987510692 0x170c01a8065065a)) (q (w 0xcec21f872f0556 0xd41968786806b 0x1c3c00a80530676 0x16ac38c86c90d26) (w 0x42029c0210036 0x5fc017405b80b6 0x16a017c02100a6 0x1a4c364860d006a))) (q (q (w 0x542d5870f0e32 0x6c01788850f32 0x8601083450042 0x2ccc618852d16b9) (w 0x45406d88370ec6 0x1cbc2e180851796 0x1c5c34f8711116a 0x16ac38788ad18be)) (q (w 0x8400285550036 0x6c01080f10096 0x9c02a4021800a 0x1e62017c01d05ba) (w 0xbc207882d0016 0x1c3c4558037041a 0x6c00a80210b5e 0x4d416587c0806b)))))) (q (q (q (q (q (w 0x762078199003a 0x24401f807f0081 0x740fa8061038a 0x1401080350036) (w 0x30c16a81f2803b 0xb5c0138295063e 0x17a01ac0050036 0xbec03a824d0106)) (q (w 0x5fc0cc831d0602 0xd24024403f8302 0x19dc61b83d30d66 0x1b2405282f30dbe) (w 0x96c0a6864d0d26 0x107c620871b0e32 0x261c08c801903a6 0xfc3b9840f107e))) (q (q (w 0x1407b801b006e 0x30c16f86ce807f 0xb5c0138295006a 0xfa01ac0050036) (w 0xe201fc01d0042 0x1c6c326840f0302 0xb9c0c080a10b56 0x76010801d007e)) (q (w 0x744428021005d 0xb9c0128884805f 0x9600e802f0042 0x941bd80350085) (w 0x76010801d110a 0x1d410c85110225 0x60412e82fb00c6 0x1414380e505ae)))) (q (q (q (w 0x93403b86e4804b 0x6c068837501ca 0x6c40682f7050e 0x3941ee824c805f) (w 0x11e201ac375050e 0x5e1e88b51002e 0x14a42c2854f043e 0x204c1e881f5006a)) (q (w 0x1c5c34f86c903ee 0xe600285af0e32 0xd402b805d1535 0x22ac10680390fe6) (w 0x234a01cc5af0e1e 0x1f84062816b029e 0x162c174801707de 0x1d4126852900ae))) (q (q (w 0xe417d80a3030a 0x1c6c302857d0036 0x1c5c34f87190d92 0x16bc38788ab041a) (w 0xf4414380e503ea 0xe601a8786802f 0x1e1c20184c702c1 0x1d417d403f80ba)) (q (w 0x5c01f824d0072 0x5e14380e5005e 0x1e2c3fb800b0f89 0x2c3e5402f8036) (w 0x1c643498bf103ee 0x2e002801b0b5e 0x2c1488b590ff9 0x83438c86930036))))) (q (q (q (q (w 0xf442d7870f1156 0x2fc400b802f000a 0x83400d87190d26 0x2e2d7870f1156) (w 0x4646208cd10099 0x1e045b1803983a6 0xf4400580050f0a 0x8345f88017005e)) (q (w 0x22ac32686930d3e 0x1c3c38d87190e2e 0x8400d80150b5e 0xde436f400b803a) (w 0x31042ab880d029a 0x1fdc3e280190232 0x1200bc0050036 0x2d8c03987f30072))) (q (q (w 0x1a7c38d864d07d2 0x1c3c455820d0e2e 0x5c00285ab07a2 0x16ac38788ab041a) (w 0x74010800b004a 0x2c01081968017 0xbe1738092802f 0x29aa01cc01b101a)) (q (w 0x1a4c3e087871642 0xbc00285b10e32 0x5c00580210072 0x5600d8015003a) (w 0x5e17381810191 0x2e0058021002a 0x8417b80dd0069 0x56005881d0016)))) (q (q (q (w 0x201c00a82210fa9 0x2c00d88410f36 0xbc40e4015800a 0x8400a802b03ea) (w 0x943ea40158016 0x6440048088804b 0x7d40e2818100f2 0x1400d857d004a)) (q (w 0x740058021002e 0xa2402a4009802a 0xfb401383930252 0x3bc0f9400b8116) (w 0x5e175825c802b 0x2c1d389f906a9 0x103c0cc80090066 0x165400a831e803b))) (q (q (w 0x9c072800d05ae 0x66400e818f0f96 0x14004840f02fe 0x204c2948034801b) (w 0xcc1fb87fd005a 0xbac3e587630aaa 0xaf40a88005106a 0x22ac2aa85c3106a)) (q (w 0x16a438b869f0e1e 0x24002801b11ae 0xa006c0d3001a 0x1a040b3834907aa) (w 0x14b429983970b26 0x1142e1801b005a 0xbac143831702ba 0x140198555128e))))))) (q (q (q (q (q (q (w 0x1bc4056804e8007 0x38c24e8257109e 0xd245928977099e 0x57400187850fee) (w 0x22ac019831707ee 0x1c64349871b0c0a 0x22b462f87170d3e 0x1cbc4a382eb050e)) (q (w 0x11642aa85a90e1e 0x235c2e180fb08b6 0x7400480050036 0x14cc34d4003801a) (w 0x95c0ec80af0c7a 0x133c07480e7093a 0x2bc459289770aa2 0x1d143c089470692))) (q (q (w 0x1a7c62f80030f8a 0x1c3c38b88ad0e5e 0x235c00e85550b52 0xe002801b001a) (w 0x63c21580590f81 0x3182005c40f0016 0x5600280170b86 0x6c00a8419001d)) (q (w 0x1efc166883c801f 0x22b459284cf0562 0xd242d88c610e1e 0x170c00787c50832) (w 0x2c00285550036 0x240068003031e 0x1462087f28007 0x2c17583a68017)))) (q (q (q (w 0xb74433819907ea 0x2e00181f50012 0xa242ee83ed0061 0xe9c0bf82eb05fe) (w 0x1cbc2e1800d8332 0x2443385ab0e1e 0x1ac008400b8016 0x204c149839100d2)) (q (w 0x15f441a81c505d6 0x6c00181f50016 0xd54130400b800a 0x3e00280330036) (w 0x3c006860d0025 0x1c3c39785c30012 0x3e00181f50b56 0x2c94669803b0de1))) (q (q (w 0x1140b38349150a 0x20d407588d70012 0x1cbc2e18aaf08b6 0x22b4005800f0aaa) (w 0x6c00185ab0e1e 0x27dc01b400b800a 0x66400683a70172 0x22ac3978007000a)) (q (w 0x362e185ab0e1e 0x34003c57d000d 0xe00580030012 0x3d42cd826d0765) (w 0x2e14a82fb07da 0x2e0c17583b10f0d 0xcc00183c907b6 0x2404a400d8012))))) (q (q (q (q (w 0xc32006c00d0006 0xabc15982eb040a 0x1c3c56b88ab115a 0x1464783490832) (w 0x84c00589e6801f 0x2e0c7802705ae 0xb5400082330dd5 0x5fc21583b71566)) (q (w 0x6005818f081e 0xf8c04b822f0721 0x219a005c3f907da 0x8c005883f001e) (w 0x642a7830d0616 0x2a6a005c00503a6 0xc2c1f683e3083a 0x3e0bf830d0b32))) (q (q (w 0x46215839b0919 0x4422687e70ff9 0x1fdc4028199001e 0x6c0c780010016) (w 0xe0c2074001800a 0x1400082eb1882 0x418082fb058a 0x340018007031e)) (q (w 0xc00682270012 0x1140c440018012 0x2401980010012 0x1f14023809a8003) (w 0xd5c39d866f04ce 0x97c0748aff05d6 0x400d878b106e 0x2162001c0050aaa)))) (q (q (q (w 0x22b439781cd0202 0xef2003c0050aaa 0x22d446c8101022a 0x191432388ad0e5e) (w 0xa9c05980db0fd6 0xa462580cf019a 0x6c3b185c30aaa 0x26002800104d2)) (q (w 0x88c28880510131 0x39402380df062e 0x1400f82d9050e 0x30c40d6864a8017) (w 0x1e0028c0d000e 0x14cc394869f16b9 0x3600285c3022a 0x22b4003849b11b1))) (q (q (w 0x140e985550536 0x29f403e87ea800f 0x3400386290c8a 0x29d404f82ef01c2) (w 0x2400580db086e 0x20943b184211026 0x170c00182690f22 0xa41308c4b0536)) (q (w 0xe002801b0002 0xb3c01e822d06ad 0xe00280010006 0x4ec06c82771365) (w 0x123424980b7027e 0x10a400d8033008a 0x26d400080290006 0x1ec1e140038002)))))) (w 0xa41ab82f7061e 0x1600280010006 0x14000800306b9 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h30 h52 h58 h59 h62 h64 h73 h96 h105 h107 h109 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2432985 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4044,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z995 u28 28) u52 52),(R u106 Z2161 106),Z3333⟩,⟨⟨(R Z298 u69 69),Z4159,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1213 96),(R Z2461 u64 64),Z3635⟩,⟨Z557,(R u96 Z1586 96),Z2690,Z3832⟩,⟨(R u96 Z796 96),(R u37 Z1876 37),Z2863,Z3940⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4079,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1021,Z2241,Z3413⟩,⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1250 57),Z2541,Z3670⟩,⟨Z599,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R u101 Z2729 101),Z3873⟩,⟨(R u65 Z849 65),(R u101 Z1932 101),(R u57 Z2925 57),(R (R Z3961 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4111,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1106,(R u62 Z2332 62),Z3505⟩,⟨(R u71 Z369 71),(R (R Z1389 u89 89) u123 123),Z2594,Z3757⟩,⟨Z705,Z1757,Z2792,(R Z3897 u14 14)⟩,⟨Z909,(R u101 (R u71 Z1997 71) 101),(R (R Z3104 u122 122) u128 128),(R Z3983 u29 29)⟩⟩,⟨⟨⟨Z182,(R Z4140 u107 107),Z182,Z182⟩,(R u71 Z1165 71),Z2408,Z3569⟩,⟨Z496,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2674,Z3786⟩,⟨(R u71 Z746 71),(R Z1839 u52 52),Z2830,Z3920⟩,⟨Z945,Z2049,(R (R Z3236 u59 59) u64 64),(R Z4006 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4049,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1001,(R (R Z2191 u41 41) u59 59),Z3351⟩,⟨⟨(R u7 Z312 7),Z4166,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1220,(R Z2482 u128 128),Z3651⟩,⟨(R Z571 u28 28),Z1591,Z2694,Z3840⟩,⟨(R u96 Z800 96),(R u37 (R Z1888 u5 5) 37),(R (R Z2884 u52 52) u64 64),Z3946⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4091,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R u106 Z2261 106),Z3432⟩,⟨(R u7 Z341 7),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z2562 u52 52) u58 58),Z3719⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1712,Z2753,Z3877⟩,⟨Z868,(R u101 Z1937 101),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),(R Z3968 u14 14)⟩⟩,⟨⟨⟨Z141,Z4118,Z141,Z141⟩,(R Z1126 u94 94),(R u106 Z2368 106),Z3510⟩,⟨(R Z410 u41 41),(R (R Z1393 u89 89) u123 123),(R (R Z2615 u52 52) u59 59),Z3762⟩,⟨(R u7 Z716 7),Z1773,(R Z2801 u126 126),(R Z3901 u22 22)⟩,⟨Z918,Z2022,(R u57 Z3116 57),Z3989⟩⟩,⟨⟨⟨Z187,(R Z4144 u107 107),Z187,Z187⟩,(R u71 Z1172 71),Z2435,Z3575⟩,⟨Z503,(R (R Z1499 u89 89) u125 125),Z2678,Z3792⟩,⟨Z758,Z1850,Z2837,Z3926⟩,⟨Z952,Z2055,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4011 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4055 u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1011,Z2223,Z3382⟩,⟨(R u71 Z319 71),Z1224,(R Z2486 u128 128),Z3656⟩,⟨Z580,Z1597,Z2698,Z3859⟩,⟨(R u96 Z804 96),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z2904,(R Z3952 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4101,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1054,(R u106 Z2265 106),Z3437⟩,⟨(R u71 Z361 71),Z1358,Z2579,Z3739⟩,⟨Z683,(R Z1737 u42 42),(R u62 Z2764 62),Z3881⟩,⟨Z880,(R u101 Z1941 101),(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64),(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z157,Z4122,Z157,Z157⟩,(R u7 Z1135 7),Z2385,Z3545⟩,⟨(R (R Z462 u14 14) u42 42),Z1428,(R Z2620 u59 59),Z3774⟩,⟨(R u7 Z725 7),(R (R Z1813 u97 97) u107 107),Z2807,(R Z3907 u29 29)⟩,⟨Z924,Z2028,(R u62 (R u30 Z3178 30) 62),Z3994⟩⟩,⟨⟨⟨Z284,Z4149,Z284,Z284⟩,Z1182,Z2440,Z3608⟩,⟨Z525,(R (R Z1574 u29 29) u32 32),Z2682,Z3823⟩,⟨(R (R Z782 u14 14) u32 32),Z1866,Z2845,Z3930⟩,⟨Z966,Z2059,Z3318,(R Z4016 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4060 u29 29),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1017,Z2231,Z3388⟩,⟨(R u71 Z328 71),(R u96 Z1228 96),(R u57 Z2497 57),Z3663⟩,⟨Z595,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R u37 Z2706 37),Z3863⟩,⟨(R u1 Z827 1),(R u37 Z1908 37),(R Z2909 u128 128),Z3956⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4107,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1067,(R Z2274 u107 107),Z3469⟩,⟨(R u71 Z365 71),(R (R Z1366 u28 28) u59 59),(R Z2590 u113 113),Z3753⟩,⟨(R Z701 u94 94),(R u106 Z1753 106),Z2780,Z3885⟩,⟨Z897,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z3977 u14 14)⟩⟩,⟨⟨⟨Z161,Z4126,Z161,Z161⟩,(R u7 Z1148 7),Z2394,Z3551⟩,⟨(R u106 Z484 106),(R u96 Z1438 96),(R Z2643 u113 113),Z3780⟩,⟨(R u71 Z739 71),Z1820,Z2815,Z3915⟩,⟨Z938,Z2033,Z3231,(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z292,Z4154,Z292,Z292⟩,(R (R Z1206 u22 22) u32 32),(R Z2456 u64 64),Z3613⟩,⟨Z547,(R u96 Z1582 96),Z2686,Z3827⟩,⟨(R u96 Z790 96),Z1870,Z2856,Z3934⟩,⟨Z976,(R u106 (R u105 Z2148 105) 106),Z3324,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4045,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z996 u28 28) u52 52),(R (R u106 Z2169 106) u122 122),Z3335⟩,⟨⟨(R u7 Z303 7),Z4161,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1215,Z2463,Z3644⟩,⟨Z561,(R u96 Z1588 96),Z2691,Z3833⟩,⟨Z797,(R u37 Z1879 37),Z2875,(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4082,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1022,Z2242,Z3424⟩,⟨Z334,(R u57 Z1251 57),Z2547,Z3689⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),(R u37 (R u1 Z1666 1) 37),(R u101 Z2736 101),Z3874⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1933 101),(R u57 Z2927 57),(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4113,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1109,(R u62 Z2343 62),Z3506⟩,⟨(R u71 Z370 71),(R (R Z1390 u89 89) u123 123),Z2606,Z3758⟩,⟨(R u7 Z710 7),(R u106 Z1758 106),Z2795,(R Z3898 u14 14)⟩,⟨(R Z914 u90 90),(R u101 (R u71 Z1999 71) 101),(R u62 (R u57 Z3106 57) 62),Z3985⟩⟩,⟨⟨⟨Z184,(R Z4141 u107 107),Z184,Z184⟩,(R u71 Z1167 71),Z2418,Z3570⟩,⟨Z497,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2675,Z3787⟩,⟨(R u71 Z748 71),(R Z1842 u52 52),Z2832,(R Z3923 u107 107)⟩,⟨Z947,Z2051,Z3257,(R Z4007 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4051 u29 29),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1004,(R (R Z2193 u41 41) u59 59),Z3352⟩,⟨(R u7 Z315 7),Z1221,Z2483,Z3652⟩,⟨(R Z572 u28 28),Z1592,Z2695,Z3841⟩,⟨(R u96 Z801 96),(R u101 Z1889 101),(R (R Z2885 u52 52) u64 64),Z3948⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4093,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1050,(R u106 Z2262 106),Z3433⟩,⟨(R u7 Z342 7),Z1341,(R (R Z2563 u52 52) u58 58),Z3721⟩,⟨Z679,Z1724,Z2754,Z3878⟩,⟨(R u26 Z873 26),(R u101 Z1938 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z153,Z4119,Z153,Z153⟩,(R Z1127 u94 94),(R u106 Z2373 106),Z3512⟩,⟨Z440,(R u96 Z1425 96),(R (R Z2616 u52 52) u59 59),Z3763⟩,⟨(R u7 Z720 7),Z1787,(R Z2804 u126 126),(R Z3902 u22 22)⟩,⟨Z919,Z2023,(R u57 Z3117 57),(R Z3991 u107 107)⟩⟩,⟨⟨⟨Z188,(R Z4146 u107 107),Z188,Z188⟩,(R u71 Z1174 71),Z2436,Z3577⟩,⟨Z509,Z1553,Z2679,Z3801⟩,⟨Z765,Z1856,Z2839,Z3927⟩,⟨Z958,Z2056,(R (R Z3262 u123 123) u128 128),(R Z4012 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R Z4057 u29 29) u107 107),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z1014,Z2228,Z3384⟩,⟨(R u71 Z320 71),(R u96 Z1225 96),(R Z2487 u128 128),Z3658⟩,⟨Z583,(R u96 Z1637 96),Z2699,Z3860⟩,⟨Z806,Z1905,(R Z2906 u128 128),Z3953⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4103,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1056,Z2266,Z3439⟩,⟨(R u71 Z362 71),(R (R Z1363 u28 28) u59 59),Z2580,Z3743⟩,⟨Z687,(R u106 Z1749 106),(R u62 Z2767 62),Z3882⟩,⟨(R u26 Z884 26),Z1957,(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),(R Z3974 u14 14)⟩⟩,⟨⟨⟨Z158,Z4123,Z158,Z158⟩,(R u7 Z1137 7),Z2388,Z3546⟩,⟨Z477,Z1429,Z2627,Z3775⟩,⟨Z728,(R (R Z1817 u97 97) u107 107),Z2808,(R Z3908 u29 29)⟩,⟨Z926,Z2029,(R (R u62 (R Z3179 u58 58) 62) u64 64),Z3995⟩⟩,⟨⟨⟨Z285,Z4150,Z285,Z285⟩,Z1189,Z2444,Z3609⟩,⟨(R (R Z541 u73 73) u107 107),(R (R Z1577 u29 29) u32 32),Z2683,Z3824⟩,⟨Z785,Z1867,Z2847,Z3931⟩,⟨Z969,Z2060,Z3319,(R Z4034 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4061 u29 29),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1018,Z2232,Z3390⟩,⟨(R u71 Z330 71),(R u57 (R u26 Z1239 26) 57),(R u57 Z2499 57),Z3665⟩,⟨Z596,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R u37 Z2712 37),Z3864⟩,⟨Z833,(R u37 Z1910 37),(R Z2910 u128 128),Z3957⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4108,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1072 u69 69),(R u37 Z2278 37),Z3477⟩,⟨(R u71 Z366 71),Z1373,(R (R Z2591 u113 113) u122 122),Z3754⟩,⟨(R Z702 u94 94),Z1754,Z2783,Z3886⟩,⟨Z902,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z3979 u14 14)⟩⟩,⟨⟨⟨Z163,Z4127,Z163,Z163⟩,(R u7 Z1149 7),Z2401,Z3563⟩,⟨(R (R Z487 u73 73) u90 90),(R u96 Z1439 96),(R (R Z2644 u113 113) u123 123),Z3782⟩,⟨(R u71 Z740 71),Z1822,Z2817,Z3916⟩,⟨Z940,Z2034,(R (R Z3232 u59 59) u64 64),(R (R Z4001 u22 22) u29 29)⟩⟩,⟨⟨⟨Z293,Z4155,Z293,Z293⟩,Z1209,(R Z2458 u64 64),Z3620⟩,⟨Z548,(R u96 Z1583 96),Z2687,Z3828⟩,⟨Z791,(R u37 Z1873 37),Z2858,Z3937⟩,⟨(R Z991 u28 28),(R u106 (R u105 Z2152 105) 106),Z3327,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4046,(R u1 Z7 1),(R u1 Z7 1)⟩,Z999,Z2177,Z3339⟩,⟨⟨(R u7 Z306 7),Z4162,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u96 Z1217 96),Z2468,Z3645⟩,⟨(R Z569 u28 28),(R u96 Z1589 96),Z2692,Z3835⟩,⟨(R u96 Z798 96),(R u37 Z1880 37),(R (R Z2880 u52 52) u64 64),Z3943⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4087 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1023,Z2243,Z3427⟩,⟨(R u7 Z339 7),(R u30 (R u26 Z1293 26) 30),Z2548,Z3696⟩,⟨Z628,(R u37 (R u1 Z1672 1) 37),(R u101 Z2742 101),Z3875⟩,⟨Z864,(R u101 Z1934 101),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R (R Z3964 u14 14) u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4116 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1123 u94 94),(R (R Z2351 u14 14) u42 42),Z3508⟩,⟨Z386,(R (R Z1391 u89 89) u123 123),Z2607,Z3759⟩,⟨(R u7 Z713 7),(R Z1761 u97 97),Z2798,Z3899⟩,⟨(R Z915 u90 90),(R u101 (R u71 Z2000 71) 101),(R u62 (R u57 Z3110 57) 62),Z3987⟩⟩,⟨⟨⟨Z185,(R Z4142 u107 107),Z185,Z185⟩,(R u71 Z1169 71),(R (R Z2430 u107 107) u109 109),Z3572⟩,⟨Z499,(R (R Z1497 u94 94) u125 125),Z2676,Z3789⟩,⟨(R u71 Z749 71),(R Z1843 u52 52),Z2833,(R Z3924 u107 107)⟩,⟨Z948,Z2053,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R Z4009 u22 22) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4053 u29 29),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1005,(R (R Z2194 u41 41) u59 59),Z3353⟩,⟨(R u7 Z316 7),(R u96 Z1222 96),(R Z2484 u128 128),Z3653⟩,⟨Z577,Z1594,Z2696,Z3854⟩,⟨Z802,(R u101 Z1892 101),Z2886,Z3949⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4095,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1051,(R u106 Z2263 106),Z3434⟩,⟨(R u7 Z343 7),Z1353,(R (R Z2565 u52 52) u58 58),Z3722⟩,⟨Z680,Z1728,(R u62 Z2755 62),Z3879⟩,⟨(R u26 Z878 26),(R u101 Z1939 101),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z155,Z4120,Z155,Z155⟩,(R Z1128 u94 94),Z2382,Z3515⟩,⟨(R u26 Z443 26),(R u96 Z1426 96),(R (R Z2618 u52 52) u59 59),Z3764⟩,⟨(R u7 Z722 7),Z1788,(R Z2805 u126 126),Z3905⟩,⟨Z921,Z2025,(R u62 (R u30 Z3167 30) 62),Z3992⟩⟩,⟨⟨⟨Z189,Z4147,Z189,Z189⟩,(R u71 Z1175 71),Z2437,Z3578⟩,⟨Z512,Z1571,Z2680,Z3816⟩,⟨Z776,Z1857,Z2841,Z3928⟩,⟨Z961,Z2057,(R (R Z3263 u123 123) u125 125),(R Z4013 u22 22)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4058 u29 29),Z35,Z35⟩,Z1015,Z2229,Z3385⟩,⟨(R u71 Z321 71),(R u96 Z1226 96),(R u57 Z2490 57),Z3660⟩,⟨Z593,(R u96 Z1638 96),Z2700,Z3861⟩,⟨Z811,(R u37 Z1906 37),(R Z2907 u128 128),Z3954⟩⟩,⟨⟨⟨Z87,Z4104,Z87,Z87⟩,Z1058,Z2267,Z3445⟩,⟨(R u71 Z363 71),(R (R Z1364 u28 28) u59 59),(R (R Z2588 u113 113) u122 122),Z3746⟩,⟨(R Z699 u94 94),Z1750,(R u62 Z2770 62),Z3883⟩,⟨Z891,Z1958,Z3098,(R Z3975 u14 14)⟩⟩,⟨⟨⟨Z159,Z4124,Z159,Z159⟩,(R u7 Z1139 7),Z2389,Z3547⟩,⟨(R u106 Z479 106),Z1430,(R (R Z2641 u113 113) u123 123),Z3776⟩,⟨(R u71 Z733 71),Z1818,Z2811,Z3911⟩,⟨Z932,Z2030,Z3211,Z3996⟩⟩,⟨⟨⟨Z287,Z4152,Z287,Z287⟩,Z1201,Z2446,Z3610⟩,⟨(R (R Z545 u73 73) u107 107),(R u96 Z1580 96),Z2684,Z3825⟩,⟨(R u96 Z787 96),Z1868,Z2850,Z3932⟩,⟨Z970,Z2061,Z3321,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4062 u29 29),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1019,Z2233,Z3401⟩,⟨(R u71 Z331 71),(R u57 (R u26 Z1244 26) 57),(R u57 Z2503 57),Z3666⟩,⟨Z597,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R u37 Z2714 37),Z3866⟩,⟨(R u65 Z840 65),(R u37 Z1911 37),(R Z2911 u128 128),Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4109,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1103,(R Z2299 u41 41),Z3500⟩,⟨(R u71 Z367 71),Z1384,(R (R Z2592 u113 113) u122 122),Z3755⟩,⟨(R Z703 u94 94),(R u106 Z1755 106),Z2786,Z3895⟩,⟨Z903,(R u37 (R u7 Z1974 7) 37),(R (R Z3102 u122 122) u123 123),(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z164,Z4130,Z164,Z164⟩,(R u71 Z1161 71),Z2404,Z3564⟩,⟨Z493,(R Z1444 u90 90),(R Z2645 u123 123),Z3783⟩,⟨(R u71 Z742 71),Z1825,Z2824,Z3918⟩,⟨Z943,Z2035,(R (R Z3233 u59 59) u64 64),(R Z4003 u22 22)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4157,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u96 Z1210 96),(R Z2459 u64 64),Z3632⟩,⟨Z551,(R u96 Z1584 96),Z2688,Z3829⟩,⟨(R u96 Z794 96),(R u37 Z1874 37),Z2859,Z3938⟩,⟨(R (R Z992 u28 28) u52 52),(R u106 Z2154 106),Z3328,(R Z4042 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4047,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1000,Z2188,Z3341⟩,⟨⟨(R u7 Z311 7),Z4164,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u96 Z1219 96),Z2470,Z3649⟩,⟨(R Z570 u28 28),Z1590,Z2693,Z3837⟩,⟨Z799,(R u37 Z1882 37),(R (R Z2881 u52 52) u64 64),(R Z3944 u29 29)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4089,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),(R u106 Z2260 106),Z3430⟩,⟨(R u7 Z340 7),(R u30 (R u26 Z1305 26) 30),Z2560,Z3716⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R u37 (R u1 Z1678 1) 37),(R (R Z2748 u113 113) u125 125),Z3876⟩,⟨(R u26 Z866 26),(R u101 Z1935 101),Z3052,(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4117 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1124 u94 94),(R u106 Z2366 106),Z3509⟩,⟨(R u1 Z389 1),(R Z1392 u123 123),Z2613,Z3760⟩,⟨(R u7 Z714 7),Z1765,(R Z2800 u126 126),Z3900⟩,⟨Z917,Z2011,(R u62 (R u57 Z3111 57) 62),Z3988⟩⟩,⟨⟨⟨Z186,(R Z4143 u107 107),Z186,Z186⟩,(R u71 Z1171 71),(R (R Z2434 u107 107) u109 109),Z3574⟩,⟨Z500,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2677,Z3791⟩,⟨Z754,(R Z1844 u52 52),Z2834,Z3925⟩,⟨Z950,Z2054,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4010 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4054 u29 29),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1009,(R Z2195 u59 59),Z3359⟩,⟨(R u7 (R Z317 u5 5) 7),(R u96 Z1223 96),(R Z2485 u128 128),Z3654⟩,⟨Z579,Z1595,Z2697,Z3858⟩,⟨(R u96 Z803 96),(R u101 Z1896 101),Z2898,Z3950⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4097,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1053,(R u106 Z2264 106),Z3436⟩,⟨(R u7 Z344 7),Z1355,(R (R Z2567 u52 52) u58 58),Z3724⟩,⟨Z682,(R Z1734 u42 42),(R u62 Z2758 62),Z3880⟩,⟨(R u26 Z879 26),(R u101 Z1940 101),(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59),(R (R Z3972 u14 14) u107 107)⟩⟩,⟨⟨⟨Z156,Z4121,Z156,Z156⟩,Z1129,Z2383,Z3519⟩,⟨(R u26 Z454 26),(R u96 Z1427 96),(R (R Z2619 u52 52) u59 59),Z3767⟩,⟨(R u7 Z723 7),Z1791,Z2806,Z3906⟩,⟨Z922,Z2026,(R u62 (R u30 Z3168 30) 62),Z3993⟩⟩,⟨⟨⟨Z191,Z4148,Z191,Z191⟩,Z1177,Z2439,Z3579⟩,⟨Z515,Z1572,Z2681,Z3820⟩,⟨(R (R Z779 u14 14) u32 32),Z1865,Z2843,Z3929⟩,⟨Z964,Z2058,Z3317,(R Z4014 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4059 u29 29),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1016,Z2230,Z3386⟩,⟨(R u71 Z327 71),Z1227,(R u57 Z2493 57),Z3661⟩,⟨Z594,(R u96 (R Z1653 u94 94) 96),(R u37 Z2703 37),Z3862⟩,⟨(R u1 Z814 1),(R u37 Z1907 37),Z2908,Z3955⟩⟩,⟨⟨⟨Z88,(R Z4106 u107 107),Z88,Z88⟩,Z1064,Z2268,Z3467⟩,⟨(R u71 Z364 71),(R (R Z1365 u28 28) u59 59),(R (R Z2589 u113 113) u122 122),Z3752⟩,⟨Z700,(R u106 Z1752 106),(R Z2776 u22 22),Z3884⟩,⟨Z894,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z3976 u14 14)⟩⟩,⟨⟨⟨Z160,Z4125,Z160,Z160⟩,(R u7 Z1146 7),Z2392,Z3550⟩,⟨(R u106 Z481 106),(R u96 Z1437 96),(R (R Z2642 u113 113) u123 123),Z3778⟩,⟨(R u71 Z736 71),Z1819,Z2813,Z3913⟩,⟨Z935,Z2031,Z3226,Z3998⟩⟩,⟨⟨⟨Z290,Z4153,Z290,Z290⟩,(R (R Z1203 u22 22) u32 32),Z2450,Z3611⟩,⟨Z546,(R u96 Z1581 96),Z2685,Z3826⟩,⟨Z788,Z1869,Z2855,Z3933⟩,⟨Z973,(R u106 (R u105 Z2145 105) 106),Z3322,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4064 u29 29),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1020,Z2240,Z3412⟩,⟨(R u71 Z332 71),(R u57 (R u26 Z1245 26) 57),Z2511,Z3668⟩,⟨Z598,(R (R u96 Z1657 96) u128 128),Z2722,Z3868⟩,⟨(R u65 Z843 65),(R u37 Z1913 37),(R u57 Z2923 57),(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4110,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1105,Z2329,Z3501⟩,⟨(R u71 Z368 71),(R Z1388 u89 89),(R Z2593 u122 122),Z3756⟩,⟨(R Z704 u94 94),(R u106 Z1756 106),Z2791,Z3896⟩,⟨Z906,(R u101 (R u71 Z1988 71) 101),(R (R Z3103 u123 123) u128 128),Z3982⟩⟩,⟨⟨⟨Z179,Z4131,Z179,Z179⟩,(R u71 Z1163 71),Z2406,Z3568⟩,⟨Z494,Z1487,(R (R Z2646 u113 113) u123 123),Z3784⟩,⟨(R u71 Z745 71),Z1833,Z2829,Z3919⟩,⟨Z944,Z2048,(R (R Z3234 u59 59) u64 64),(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4158,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1212,(R Z2460 u64 64),Z3633⟩,⟨Z555,(R u96 Z1585 96),Z2689,Z3830⟩,⟨Z795,(R u37 Z1875 37),Z2862,(R Z3939 u14 14)⟩,⟨(R (R Z994 u28 28) u52 52),(R u106 Z2156 106),Z3331,Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
