import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478341 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 131956697071716) (lf 286725) (lf 286725)) (lf 1126004373065261226) (lf 105785658228184424664121374) (lf 3277119)) (node (lf 14295474325) (lf 1613893) (lf 16175145191) (lf 3178861)) (node (lf 6509797401) (lf 15906480325) (lf 811091) (lf 126454038577176)) (node (lf 7449468971) (lf 9076798002144061472918) (lf 2040033) (lf 12885549120))) (node (node (lf 13490069641) (lf 12953559197) (lf 15504023779) (lf 3162443)) (node (lf 1677910037) (lf 125358017413317) (lf 109412288176133265261609002) (lf 3506547)) (node (lf 1351717) (lf 53331750395921) (lf 17114783959) (lf 126454307012636)) (node (lf 62126769446957) (lf 136903762026649) (lf 3416479) (lf 15435874371))) (node (node (lf 1695919) (lf 34638576148511) (lf 1062977070777794724) (lf 3473749)) (node (lf 12550660251) (lf 12101532530700077006856) (lf 15906726117) (lf 3473791)) (node (lf 15637733513) (lf 14430150867) (lf 8523833451) (lf 131952938975276)) (node (lf 1540260) (lf 9224371956933029675162) (lf 3293455) (lf 14362001487))) (node (node (lf 1269911) (lf 9371810785588751483038) (lf 9076870067985174806694) (lf 3440993)) (node (lf 778271) (lf 1925325) (lf 110621361578709332567638062) (lf 16107044871)) (node (lf 1417261) (lf 990910679573217476) (lf 1810621) (lf 139650191573046)) (node (lf 105015642742935) (lf 15101305037) (lf 3178801) (lf 125358553464916)))) (node (node (node (node (lf 4630814725) (lf 136354877866086) (lf 4630814725) (lf 4630814725)) (lf 35738222026797) (lf 9371954918371161129118) (lf 3440961)) (node (lf 47832447000599) (lf 55531042054213) (lf 16712016101) (lf 3309935)) (node (lf 4362280977) (lf 663631) (lf 2056439) (lf 94568469331996)) (node (lf 11879702695) (lf 136903762043093) (lf 1843393) (lf 123158187999296))) (node (node (lf 24740957888517) (lf 1548445) (lf 1876069) (lf 3342667)) (node (lf 118757524684948) (lf 98530627489893313900199942) (lf 16040943843) (lf 3424633)) (node (lf 15369347237) (lf 62128917192721) (lf 16577650871) (lf 100067101294636)) (node (lf 11216124826914795126800) (lf 136903761928345) (lf 3547567) (lf 13422420040))) (node (node (lf 139273) (lf 69823216672815) (lf 61029942616103) (lf 3424599)) (node (lf 1946378261) (lf 8560226109437932765320) (lf 15906676909) (lf 10469212167)) (node (lf 1044931881714614408) (lf 1761491) (lf 8255135803) (lf 105565330604086)) (node (lf 12617810068) (lf 51133398294557) (lf 3211543) (lf 15301640271))) (node (node (lf 46731190542357) (lf 4362592317) (lf 57731273498697) (lf 3375461)) (node (lf 6375858207) (lf 128657491869900) (lf 132507192058031) (lf 94568200896536)) (node (lf 59926403964965) (lf 1761367) (lf 69826438225983) (lf 12482895930)) (node (lf 135252212498582) (lf 14832803997) (lf 3359031) (lf 139652204838996)))) (node (node (node (node (lf 319495) (lf 139654620758136) (lf 319495) (lf 319495)) (lf 1423172670715281436) (lf 1585320401457348688) (lf 3195205)) (node (lf 10671562903) (lf 46734412128261) (lf 16712016073) (lf 3441009)) (node (lf 10625612833327407104016) (lf 1712335) (lf 2056403) (lf 10469531676)) (node (lf 16040452267) (lf 136903762043081) (lf 3187075) (lf 136352327729216))) (node (node (lf 647185) (lf 35738356244527) (lf 13134550210374361710628) (lf 3211601)) (node (lf 1269787) (lf 117661570236615) (lf 62129722712165) (lf 3539321)) (node (lf 56628540137507) (lf 101553901350691461298454544) (lf 206716307046456) (lf 109962706092076)) (node (lf 12953460881) (lf 6376104027) (lf 3227913) (lf 123158724870216))) (node (node (lf 663569) (lf 106115691405487) (lf 13208364209916567371814) (lf 3178845)) (node (lf 4093878293) (lf 647245) (lf 62129856929895) (lf 12885426183)) (node (lf 32438747504683) (lf 46734814781461) (lf 2056379) (lf 13893025846)) (node (lf 31339772698647) (lf 51132995575837) (lf 3195163) (lf 16107044943))) (node (node (lf 10537345173) (lf 11806208975238779568176) (lf 66528037642341) (lf 3506533)) (node (lf 14966579351) (lf 7315529805) (lf 62129856946257) (lf 10201096216)) (node (lf 90671650296583557193433100) (lf 1540278906820018198) (lf 1720444884026638398) (lf 123157785346106)) (node (lf 66524816023577) (lf 53332690034775) (lf 3506487) (lf 136353804124246)))) (node (node (node (lf 40133852274697) (lf 12685107357) (lf 7181475939) (lf 3342663)) (node (lf 118209782161559) (lf 125907840344261) (lf 7315742763) (lf 3359091)) (node (lf 3422871587) (lf 1712209) (lf 16712130791) (lf 116558702215196)) (node (lf 35737416622125) (lf 136904298930389) (lf 3260675) (lf 14227767363))) (node (node (lf 9961593105864873607174) (lf 35738356211743) (lf 1062977070778040516) (lf 3293523)) (node (lf 10671595675) (lf 44535120453701) (lf 62129722662957) (lf 3359103)) (node (lf 12282355879) (lf 5839167571) (lf 16712130793) (lf 117659287601196)) (node (lf 3691405347) (lf 8255168603) (lf 3162383) (lf 136352864600136))) (node (node (lf 14027202705) (lf 105015911309487) (lf 9076870068535266394278) (lf 3318163)) (node (lf 990895282651824268) (lf 876635) (lf 69826572574767) (lf 14362001415)) (node (lf 58827831877675) (lf 12544200348022960848916) (lf 16846250171) (lf 125356540198966)) (node (lf 11437260579666835947542) (lf 123709890977949) (lf 3227943) (lf 17046683727))) (node (node (lf 14295474325) (lf 565315) (lf 136904835916005) (lf 3457383)) (node (lf 6509813785) (lf 6241755149) (lf 13577312604388730732592) (lf 116558433779736)) (node (lf 3288719403) (lf 9076798002144061571270) (lf 2089201) (lf 136351925076026)) (node (lf 94905178124558541550665770) (lf 69825498701855) (lf 3391803) (lf 131956428636256))))) (node (node (node (node (node (lf 1161964990027055108) (lf 136354743648356) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 1126004373065261210) (lf 105785658223678075989245982) (lf 3350935)) (node (lf 1237015) (lf 46734412161093) (lf 16712016103) (lf 3211631)) (node (lf 4362313745) (lf 13758931085) (lf 811059) (lf 131951596797976)) (node (lf 4228243495) (lf 9076798001593970114710) (lf 2040001) (lf 13893107776))) (node (node (lf 13490135177) (lf 1581245) (lf 15772459235) (lf 3195211)) (node (lf 10330428896601853558792) (lf 125358554316997) (lf 16040960235) (lf 3252619)) (node (lf 55528357404707) (lf 62128917192777) (lf 17114783927) (lf 131951865233436)) (node (lf 62125695672337) (lf 136904298930377) (lf 3449251) (lf 16107044931))) (node (node (lf 113261375897744) (lf 69823216705591) (lf 1892455) (lf 3490133)) (node (lf 14698373275) (lf 119310502125705) (lf 15906726061) (lf 3506559)) (node (lf 15637717129) (lf 14698586323) (lf 8523833435) (lf 136350985551916)) (node (lf 1540244) (lf 1810525) (lf 3326223) (lf 14362992726))) (node (node (lf 1728667) (lf 9371810785588483047582) (lf 1908841) (lf 3490145)) (node (lf 6375596059) (lf 1794255) (lf 110621361574202983892762670) (lf 16643981319)) (node (lf 26941055131685) (lf 990910679573217428) (lf 137454792966332) (lf 105565599039546)) (node (lf 104465886920854) (lf 123709890863261) (lf 3211569) (lf 126458065109076)))) (node (node (node (node (lf 78582687194285503361908741) (lf 139653412798566) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 35738222026781) (lf 1843297) (lf 3522881)) (node (lf 47832447049751) (lf 46734143692805) (lf 15638241481) (lf 3342703)) (node (lf 6509764625) (lf 647239) (lf 2023651) (lf 100066027552796)) (node (lf 12819243183) (lf 119311441764505) (lf 16712081633) (lf 125357211287616))) (node (node (lf 42334217805837) (lf 12684992669) (lf 57731139264581) (lf 3391821)) (node (lf 972861642219094152) (lf 98531217785703672605851654) (lf 16040943787) (lf 3449251)) (node (lf 1876133) (lf 101553310987325458780586000) (lf 9372063017957162926262) (lf 102266124582956)) (node (lf 12953460911) (lf 9150593986187843240136) (lf 3383707) (lf 13893173320))) (node (node (lf 3288473609) (lf 69823216672799) (lf 61029808365607) (lf 3473751)) (node (lf 6241361947) (lf 8560262138234951729288) (lf 15906480301) (lf 11543085063)) (node (lf 127554490237064) (lf 1794259) (lf 2089211) (lf 12214362166)) (node (lf 1499191) (lf 53332555767885) (lf 3227927) (lf 15302516836))) (node (node (lf 46730922074117) (lf 4362592313) (lf 66528037642343) (lf 3391845)) (node (lf 12819095707) (lf 1679437) (lf 140203773485287) (lf 100065759117336)) (node (lf 59926672416805) (lf 52232641372183) (lf 1720444884832075870) (lf 13893058618)) (node (lf 35737953558553) (lf 14832738461) (lf 3408183) (lf 123159664394326)))) (node (node (node (lf 581639) (lf 12953559227) (lf 1013431976714764496) (lf 3211591)) (node (lf 12282175639) (lf 55531042021381) (lf 9150666052579048063176) (lf 3457393)) (node (lf 10625756948515482959888) (lf 1695943) (lf 1859795) (lf 109961632350236)) (node (lf 16040452263) (lf 119311441666201) (lf 3195139) (lf 139650862661696))) (node (node (lf 385055) (lf 35738356244511) (lf 13134568226422339960868) (lf 3342673)) (node (lf 32437673631771) (lf 126457663258823) (lf 62129722712109) (lf 3187075)) (node (lf 56628540203047) (lf 123709085524113) (lf 25233924152) (lf 11543371820)) (node (lf 16174686353) (lf 6241869907) (lf 3293449) (lf 125357748158536))) (node (node (lf 5436219409) (lf 140200686117051) (lf 13208337187768711561254) (lf 3195229)) (node (lf 6241361941) (lf 745549) (lf 69826572574827) (lf 13422362631)) (node (lf 58827026571307) (lf 1531274456545771588) (lf 17114816747) (lf 116560447045686)) (node (lf 34638307680279) (lf 12839366271999406604316) (lf 3178785) (lf 16107823216))) (node (node (lf 1253525) (lf 106115691421873) (lf 62129454227529) (lf 3359079)) (node (lf 4362330141) (lf 6241755205) (lf 13577312605488510992464) (lf 109961363914776)) (node (lf 90673421238057828838834188) (lf 1540282755446259734) (lf 17114718399) (lf 125356808634426)) (node (lf 1405189058262908952) (lf 69825498701915) (lf 3211577) (lf 139652339056726)))) (node (node (node (lf 9739988966106397196292) (lf 1548475) (lf 6778806307) (lf 3375433)) (node (lf 12282224791) (lf 125908377215173) (lf 7449960547) (lf 3391859)) (node (lf 6644097059) (lf 53331750395977) (lf 16712130775) (lf 117658213859356)) (node (lf 62125695688749) (lf 123709622493337) (lf 3285391) (lf 14362001475))) (node (node (lf 1433745) (lf 69823350956087) (lf 1062977070778040484) (lf 3375445)) (node (lf 12550643867) (lf 12101532530700077023300) (lf 62129722466349) (lf 3383707)) (node (lf 15503646887) (lf 6107603027) (lf 16712130777) (lf 123156845821996)) (node (lf 3959840803) (lf 6376087579) (lf 3211535) (lf 139651399532616))) (node (node (lf 1237141) (lf 140200551866551) (lf 8781695141208057757862) (lf 3342687)) (node (lf 253979) (lf 12175328519692063703106) (lf 69826438324327) (lf 15033171975)) (node (lf 10994736881380318601250) (lf 1531274456545656852) (lf 16846119099) (lf 126456051843126)) (node (lf 11437233557518980268054) (lf 14832853205) (lf 3309863) (lf 17047347326))) (node (node (lf 1745045) (lf 581699) (lf 128108608659657) (lf 3506535)) (node (lf 6510092319) (lf 100344827939109294114897932) (lf 1007715) (lf 117657945423896)) (node (lf 3288719399) (lf 8191327264458147414166) (lf 2089185) (lf 139650460008506)) (node (lf 94905178124558541550665754) (lf 69825364451415) (lf 3522875) (lf 136354475212896))))) (node (node (node (node (node (lf 2483200005) (lf 139653278580836) (lf 2483200005) (lf 2483200005)) (lf 1126003273486385306) (lf 140202699612375) (lf 3375425)) (node (lf 30238650343447) (lf 55530505183301) (lf 15638257865) (lf 3244399)) (node (lf 6509797393) (lf 15906611405) (lf 679987) (lf 136349643374616)) (node (lf 7449468967) (lf 123709622509781) (lf 1974497) (lf 116561118134336))) (node (node (lf 109961364504713) (lf 12684992669) (lf 15772475619) (lf 3244363)) (node (lf 119307280490633) (lf 1630279) (lf 15906726115) (lf 3375481)) (node (lf 55528357404677) (lf 53331750363153) (lf 16577781975) (lf 136349911810076)) (node (lf 62126769446929) (lf 123709622395033) (lf 3514795) (lf 16643981379))) (node (node (lf 1187857) (lf 69823216705583) (lf 57731273482311) (lf 3359063)) (node (lf 981886983952629915) (lf 119310502109321) (lf 16175177957) (lf 3539327)) (node (lf 96768164659336) (lf 1745107) (lf 8523833403) (lf 139649520484396)) (node (lf 1343636) (lf 53332555817045) (lf 3195157) (lf 15033172047))) (node (node (lf 115459056910484) (lf 9371806279240076607646) (lf 62129454243941) (lf 3514795)) (node (lf 4228112407) (lf 1925327) (lf 132507192090855) (lf 17046683655)) (node (lf 26941055131661) (lf 972894631594852500) (lf 2089087) (lf 12482797626)) (node (lf 135252682399910) (lf 15101304989) (lf 3260721) (lf 131955623329876)))) (node (node (node (node (lf 73735) (lf 136355548954736) (lf 73735) (lf 73735)) (lf 33539064438813) (lf 6510338141) (lf 3547567)) (node (lf 10256632915856673923078) (lf 55530236715013) (lf 16712081641) (lf 3375473)) (node (lf 6510092313) (lf 778319) (lf 2023635) (lf 102265050841116)) (node (lf 11745452199) (lf 123709622509769) (lf 16711950529) (lf 126456722931776))) (node (node (lf 9887797112474236461060) (lf 1564735) (lf 13134568226422340206660) (lf 3457357)) (node (lf 118757524684936) (lf 98531217821735768159698950) (lf 15772442795) (lf 3473785)) (node (lf 15369347237) (lf 101553901283135817486237712) (lf 2039929) (lf 105564659515436)) (node (lf 16174686383) (lf 8265118743802991411352) (lf 3178761) (lf 116561655005256))) (node (node (lf 5435957257) (lf 96111964126363120197550110) (lf 61029808136231) (lf 3490135)) (node (lf 51129237069845) (lf 8560262142083443769480) (lf 8855504637150434525356) (lf 12214255623)) (node (lf 127555161342088) (lf 1744981) (lf 2056427) (lf 109963377180726)) (node (lf 31339772796951) (lf 53332555767837) (lf 3277079) (lf 15435874383))) (node (node (lf 46731190509573) (lf 4362592305) (lf 62129454243913) (lf 3424613)) (node (lf 14966579355) (lf 5436448837) (lf 9372026984762365821102) (lf 102264782405656)) (node (lf 33538124849165) (lf 1540282755446358086) (lf 1720444884832075838) (lf 116560715481146)) (node (lf 66524816023607) (lf 8265136760400524181660) (lf 3424567) (lf 125358687682646)))) (node (node (node (lf 1122313) (lf 12953559227) (lf 1859683) (lf 3227975)) (node (lf 14429659287) (lf 97926681079912863791333380) (lf 1925227) (lf 3482023)) (node (lf 2617548835) (lf 1827023) (lf 137455464104146) (lf 10469629980)) (node (lf 16040583343) (lf 136903762043033) (lf 3227907) (lf 13422362691))) (node (node (lf 647199) (lf 69823350956091) (lf 130307497681093) (lf 3195219)) (node (lf 50031738724379) (lf 126458200178887) (lf 59930565189677) (lf 3219847)) (node (lf 10846928735012479320070) (lf 8855446076609906966672) (lf 206716307046456) (lf 13892943916)) (node (lf 8855301943827497320592) (lf 8255152219) (lf 3326217) (lf 126457259802696))) (node (node (lf 11879456905) (lf 106115691372719) (lf 13208364209916567142438) (lf 3277149)) (node (lf 6241624093) (lf 745551) (lf 69826572574823) (lf 1695751)) (node (lf 32438613270563) (lf 1531274456545771540) (lf 17114816731) (lf 117659958689846)) (node (lf 34638307581975) (lf 12839352759550854397980) (lf 3277089) (lf 16643981391))) (node (node (lf 14295441557) (lf 12953575613) (lf 66527500738633) (lf 3408231)) (node (lf 6509813789) (lf 7315497029) (lf 13577312605488510992432) (lf 10201194520)) (node (lf 90673421238059478307602444) (lf 135804653084887) (lf 9408965512754617893054) (lf 126456320278586)) (node (lf 1405189058732695576) (lf 69825498701911) (lf 3277113) (lf 125359358771296)))) (node (node (node (lf 9740205138888510980100) (lf 12685107357) (lf 7181492323) (lf 3457353)) (node (lf 14429905047) (lf 125908377247941) (lf 8255299691) (lf 3424627)) (node (lf 3422904355) (lf 62127843418185) (lf 16712130743) (lf 123155772080156)) (node (lf 62126769446959) (lf 136903762026697) (lf 3326211) (lf 15033172035))) (node (node (lf 1695889) (lf 69823350956079) (lf 1044961022799544484) (lf 3391829)) (node (lf 14698127515) (lf 12101532526851584983048) (lf 59930162339885) (lf 3408255)) (node (lf 126456052433063) (lf 6107619411) (lf 136905708339416) (lf 125355869110316)) (node (lf 12684927125) (lf 104576584825608357357961242) (lf 3244303) (lf 14227767375))) (node (node (lf 1269909) (lf 140200551833775) (lf 9076843046387410583718) (lf 3375457)) (node (lf 253975) (lf 1695949) (lf 69826438291503) (lf 15301640199)) (node (lf 129205167038635) (lf 121510599237843) (lf 2056381) (lf 131953610063926)) (node (lf 11437260579666835849238) (lf 14832853149) (lf 3195179) (lf 117661971955796))) (node (node (lf 10537345173) (lf 680003) (lf 15638257893) (lf 3391851)) (node (lf 1946361873) (lf 14027432133) (lf 1007699) (lf 123155503644696)) (node (lf 4228259887) (lf 9076798002144061571222) (lf 2089153) (lf 12885450816)) (node (lf 94905178115550791936065562) (lf 69825364418591) (lf 3195197) (lf 139653010145376))))) (node (node (node (node (node (lf 4630683653) (lf 131956831289446) (lf 4630683653) (lf 4630683653)) (lf 1548349) (lf 8265145767599913156766) (lf 3408193)) (node (lf 47830836387863) (lf 42336097181701) (lf 16175145189) (lf 3285391)) (node (lf 6510092317) (lf 1695823) (lf 1666398938913718322) (lf 139648178307096)) (node (lf 7449600047) (lf 119311441764553) (lf 1974465) (lf 117660629778496))) (node (node (lf 24740957921293) (lf 1548461) (lf 128658297356515) (lf 3260747)) (node (lf 84122707067016) (lf 56630687899719) (lf 15906726059) (lf 3408249)) (node (lf 1417381) (lf 62127843385361) (lf 16577781943) (lf 139648446742556)) (node (lf 11215908654132681342992) (lf 136904298930329) (lf 3522821) (lf 17046683715))) (node (node (lf 139277) (lf 69823216705567) (lf 61029942616135) (lf 3408215)) (node (lf 1286173) (lf 128107668906121) (lf 15906676941) (lf 10200743943)) (node (lf 127555161342116) (lf 14698602707) (lf 8255266875) (lf 102266795671606)) (node (lf 12617810068) (lf 53332555816989) (lf 3227925) (lf 15034081376))) (node (node (lf 1220629) (lf 1581121) (lf 66527500755045) (lf 3195235)) (node (lf 6375596055) (lf 1925339) (lf 140203907735783) (lf 85772107743256)) (node (lf 24741897609229) (lf 990909030104334484) (lf 69827243663455) (lf 109963645616186)) (node (lf 135252682399894) (lf 14832804045) (lf 3326257) (lf 136353669906516)))) (node (node (node (node (lf 188423) (lf 139654083887216) (lf 188423) (lf 188423)) (lf 35738221912093) (lf 6510321745) (lf 3178821)) (node (lf 10256777031044749778950) (lf 55531042086981) (lf 16175145161) (lf 3408241)) (node (lf 6510092305) (lf 909391) (lf 2056419) (lf 105563585773596)) (node (lf 12819226795) (lf 123709622509721) (lf 1144050660901912768) (lf 131954281152576))) (node (node (lf 253969) (lf 35738356244535) (lf 13134568226422340206628) (lf 3178833)) (node (lf 118757524668552) (lf 127008023060679) (lf 1941613) (lf 3506553)) (node (lf 1368103) (lf 101553901350691461298487312) (lf 25233924200) (lf 11543273516)) (node (lf 12953460909) (lf 9150593986187843141784) (lf 3211529) (lf 117661166649416))) (node (node (lf 401425) (lf 106115691405495) (lf 13208364209916567371846) (lf 3359067)) (node (lf 1946329101) (lf 8560262142083443753096) (lf 1957999) (lf 12482723847)) (node (lf 127555161325704) (lf 51132995625029) (lf 2056411) (lf 12214460470)) (node (lf 34638441930775) (lf 53332555702301) (lf 3522841) (lf 15436734566))) (node (node (lf 1243008891927830532) (lf 4362575921) (lf 66527500755017) (lf 3457381)) (node (lf 12819095703) (lf 6241787981) (lf 1974385) (lf 105563317338136)) (node (lf 59927477723173) (lf 1540282755446358038) (lf 1720444884831944766) (lf 117660227125306)) (node (lf 66524279136281) (lf 1826911) (lf 3473719) (lf 126458199326806)))) (node (node (node (lf 40133852209157) (lf 12685107373) (lf 6913040483) (lf 3260743)) (node (lf 100615985504407) (lf 117111747322053) (lf 7449976939) (lf 3539313)) (node (lf 2886000675) (lf 1958095) (lf 17114800375) (lf 13892812828)) (node (lf 1450033) (lf 123709622493385) (lf 3252619) (lf 1695811))) (node (node (lf 647215) (lf 35738356211759) (lf 130307766132933) (lf 3277139)) (node (lf 1270046982769180699) (lf 1646665) (lf 62129722662989) (lf 3416479)) (node (lf 10847144907794593103878) (lf 1728595) (lf 206716307046456) (lf 116559775957036)) (node (lf 3959873587) (lf 6376087635) (lf 3178765) (lf 131954818023496))) (node (node (lf 14026940553) (lf 106115691372703) (lf 9076870068535266394310) (lf 3277151)) (node (lf 990895282651873428) (lf 876623) (lf 62129856897071) (lf 14227767303)) (node (lf 58826892337187) (lf 1531270608053633044) (lf 17114816699) (lf 123157516910646)) (node (lf 11437260579666835947558) (lf 15101305051) (lf 3211559) (lf 16644694136))) (node (node (lf 1286293) (lf 106115624304816) (lf 66528037642313) (lf 3424615)) (node (lf 4362330137) (lf 7315628109) (lf 13577312605488242360368) (lf 13892780056)) (node (lf 130304812916909) (lf 119311441649815) (lf 2089209) (lf 131953878499386)) (node (lf 1531963) (lf 53332690001951) (lf 3359035) (lf 126458870415456)))) (node (node (node (lf 10268844169) (lf 12953559213) (lf 106993846205060452603936802) (lf 3490121)) (node (lf 1253401) (lf 116561924391109) (lf 7449960491) (lf 3473779)) (node (lf 6644129827) (lf 62128917192781) (lf 17114783975) (lf 125354795368476)) (node (lf 35737416605713) (lf 119311307448473) (lf 3350935) (lf 15301640259))) (node (node (lf 1695903) (lf 69823350956063) (lf 1062975421309026468) (lf 3424597)) (node (lf 120409073885339) (lf 12101532530700077023240) (lf 13429720636300764741676) (lf 3441023)) (node (lf 11208532105) (lf 12470404365078758056002) (lf 2056315) (lf 126455380754476)) (node (lf 12617810068) (lf 14967070875) (lf 3260687) (lf 14228774996))) (node (node (lf 1728661) (lf 140200551833759) (lf 9076870068535266164902) (lf 3408225)) (node (lf 516127) (lf 1794253) (lf 110620845065368920025317422) (lf 15435874311)) (node (lf 128654538801323) (lf 119311307415701) (lf 1941693) (lf 136351656640566)) (node (lf 11437260579116744491030) (lf 15101305045) (lf 3522861) (lf 123159530176596))) (node (node (lf 14295441557) (lf 811075) (lf 132506789404873) (lf 3441003)) (node (lf 4362313753) (lf 14832738501) (lf 1007667) (lf 125354526933016)) (node (lf 7449485359) (lf 9076770979996205891734) (lf 2040049) (lf 109964048269376)) (node (lf 94905178124557991190806554) (lf 105784551419033653416149022) (lf 3326269) (lf 126459138850916))))))
set_option maxRecDepth 524288 in
private def p2478341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24f620b844e920f08a404081c28c7b00e431786b30b710d3e2a5863d0f260d3c444c8110b4323ec3938581020e1ff21a7c54b0fb623d41a787bb111216844024889898e04ac49e45e98452241a2d0c951111216822d5c5e90b56257e352853292af048442b49518a9618f44a887928b43152c2d08471101e255c4aec5850ff9255e2a5863d0f260434383855d102516862a5863d0f261684407855d10261614383866b821a1ff2310c13b03c9168e07f87268b43152c29b86a70d5216842d1866b0c121a4431084b912ad256e03b87268c43152c31e8793069e1eec2a8877b124e202c242862112af235c3a246218a1e142410481a104e213d411784cf0c421d8231ec54b044607044ad88a9100a23ec39381210386019c09387450b06204440987070ec207bc2c385890a66203c3fe86a708e212e41e685a10c7a19ac4ab835492b7088c2a581c30382016c093874511522014090850903d204ec40585831022119c2c3880f09722566297882f124d255e280842e92ab016c0e1434f8aba152c1a788a910090d3e2a5834f08ea11cc408857f101d254e2c087fc91130484444434f8aba152c1a788110a9623ec40985830e4e1c1c07f8792929b019c0e2469991f61c9a2cac09d03d10d3e144854b0fb623d417587a70dca1f6429f88fb0e4e14bc35286a70b56168434c863d0cd6165409081c5116a019c3a2835706b6049409185010a0a0cec4a6834e92a307c40f687070ec2215c40988fb0aa2153c2888509037a024c0f38065117703ac0624597824207122cac66b0c7a22ec218806d0a02106420d800306a616541e485970c4b189416d494f83de14d24a6c4b5106122ee31e866b1175252e20b842c929312441d4853c928f0a242398432928b0f3449f4943882e12e421748bb917610c24a0c2890c8524fe144835a927b143c245843a927702640f3493988fa10ea49bc46f0a69189e263843a8b370b6c2cd8626926b02640f4493187b624c2322c6bb0c8918062df86870c0124ce03d836692630d0c1b3492f88420a6c23d843c925b08ec138492b86860d820d6c1ad0085188609d84588b23164431082da869f141c1a7842c925313541fa8570924f105c2174925834a248e19484f892430ad424282b0923f125c24d842c81db03b41df8408923b0ce41b7491b857a013415d4919882e114248bc54503f1245627f856e92271f942c287de8c7f1aac31f491184860762487c4d509e5243629481e692170abc1c149098c460b6a483c077038d24161f4834106c5240e1fa856e920301f40e148ff840e204a47ec25b03cd096609c825903c512662c0878882b705c40ba849902b523ee11488f980ee070a47bc229102523d62a6854f05d123ce09c8042825b04b4264843a888304ac14d84c5088123c6262843a91df081c107882b0dd123b634888eb8b461aa429748e98a46097c0f348e7829e062409e48e591aa14f2471c43111bf237c33546178d0e185a470c12710ad237e2d086a70a5d2376157852506fd236e356883f1199236630485a30d5214ca46bc1271169235628c851b0569234e285843a91a3229437c48cf8b061bba466c41708ce10c2337c66f0d2a1902465c31106260b32417c82f0cd506ae0d5804291931a3c463c6b70cd5231611181c091870d0c1b148c1859a0b2c17e82a2917f168c330464386720d5a305c60b0c8614c22e8c6b50ba122f603d88ae917714041ab465f8cbe18f245cc66b0b421a9c29a45dd8d6a177245bc8390d4d22d611381c0916715fc38148b188d614c2457c34500c919b6355866c915b15ec3c448ab844622a609581c0839304ac0e448a78dde22961118876914701fc1cf80aa9143122c095814a913f01fc1b148658982219244ec56b10f2197244dc2430add226601c82db0b761ad4311489787be0d8a44ac12b0f65198e332866291270e8429e465f8d6e197a448c34106fd223e43c868c911b04ac445c07b038922262ae81c0910f154410d88858386218e02e82028d73218c35c46778d5619da441c09303cd220611181c290b701fc1ef839b10b521fe244853c90fb041c389487b8ac2070a43cc6bb0d7121de03d81c2895b12b421348758aa21452439c6ab0d5121c61a2851490df108423e845890db0fbc2b5486b8876157c0e045ed8d5617b2434c13b03ca117422f8425032a13b2433c6bf0d561922432c4c705d1218e35d860490c30d041bc485f88ce21643d9485d80ea216e1a2836290b304ac42bc0730389215634c8506803b00e400e85b90d6616b2429c081038d21461a483828b8718642cfc0390b3e170a321c5a90d6116962d28642909f04ac0e2434b86961452426c3c100c20e0a339c6bb0ce5212e35d85e89093016c0f44847812607a2422c6a90d561822421c0030072164c35a85ba9083000c2cb8594907f1a54337483d8b52182a41dc3db07ce0ba241cc6b70c7920de14f8438906b019c0e348338446204a418c2db0c521676001859f0b3920be35b86a6905b00e40d485e18b721acc2f0482b824e0702414c48102760532413c7670ee61db41448352904b140c0eb482381120dc226bc13309ae114211cc08b07ee08e4410c36f0a0a076240fc29b06c1207640e87ff08d6200240ec47108ce201a40dc75908e21d7240cc8130e09205e3bc8743101a08241178815834209c2409c0730385) (ReplayFast.packedGroup 6 0x134c2b6421f8442087c3844a0180ee1c724ffc309061a10424fec27d04f20d4a4fdc309061e13ca36ec7c90f3e1b7444c49f9908a09c24fbc3470a29242e292890a93eb13442274241848207624e7c9c5139e12dc329463d89ea13e40c2863d065527ce1f7856e93e3020c0f349ef849609242dd48f58dee23d2434c4f910d20ca42dd43d38ca20f4a4f6c22304521c3a4f5c57d0b121ff2456c8ad0f2525764f4895d101d27a62bd85790ff1195e184830f09ed0bbe17782ed06b5183e11382290e11030631485910b3a183c0dd80c1052919461aa82f306ad0f4e2cd865507a50ec61d885a70b7e194432b83ff0672190c1aa82f307a5279e2c485870ff127961b5844e877b0cec05a83c907620ef24f1c27d04f20d5a4f0c7c50b0a1f424efc9df0f2615e43c749df8afa161c40749dd8992158a1d8c33b07620d524edc33b078a0fcc1de44398a8a039c21c40df81be03842b749d9861e0c342b549d784fa09fc31149d58a8a0fe421c486989f213d418f886893a7151412289d189b215b24e7c9c508660a3c32949cd899e116231ac6350d7d272e25b8624939308d4484427583ca07a413a8954938f13542b549c589621064217447b86760f141aa4439848e15ba14cc29908f610e24e1c0b107de0f024e0c88f09e926fe2a684c10ac526f61e483549377003c00680a2865b0cb42c8862e9373151411a8902936f04344dac0ff0e3926ce463842e9363232427a497180d20f341aa496d8a8a240a490c42108f210ea484c5450d75239622b845d032613b246ac56b10ce0db235cc545046a09c435c86ba864b0c9418d86b290d3134c3294843854a0aea35dc4d50ad91ade2cc861505551ad620b84528d670fcc1fc88988d5725b41c146a38f060ba2350c4b9128d1a7e18f88988d3b04840e044998b06126234dc1511085170e18585c305591a560d084f889d713ac38482090e190c06210829f887a10ec180829e89d7082c107872a84b3147c275845681231e743e286db108501d603a80930122029c12c801f00851a4e0d7827686fb0dec1be852505651a1e2118514860b0c1418083668cff156c06182028cfb106431145c187e60fd4314859b0b821674060c41b0c4502461a280910182019222dc45b0a16117a33cc52710d1199e18988e48ccb153c4b8465986262482301c31311a90ad618982b485630c4c15842b386260aca156c30b05590aae18582aa85530c2c15442ad84f60ab2155c27b05550aa613d82a88bff180c2ff45e78c06179a2dac6030b690cfe32c833e8073196401c45b38cb216ca001c6870005176635185d88b971a8c2e545c78d46171a30ac6a30c29107e35a841e8b7b1ad42de46538d6a24222c9c6b50b25184635a86528c1b1ad430845fd8d6a17f22e2c6b50b89169e35985a68017183400545df8c1a177a31ac6ab0c6918b635b862c8c571adc31545b98d6e16e22fcc6b70bf11936332864c8c3f199430f42fb8d2a0bea327c6950d2518e634a86788c3b1a5430e43bd8d760ef2283c69f0a0d18de35085068c6b1a74283462d8d36141a250c67f094118ae33e84a0883f199c20f43bd8c9e0ef219fc639067d170631b833e8b7b18d419f42fb8c5a0bea2dcc62b05f500e62e080388b4f16e401c45998b7a00e2005c5a70015000e2cc800292cf003c4b342db861e0b6a00ec00d003925c61a18970924f119c4934911836e2442450c023114104d60088134811b003c0464137802204da19fc27d067d107e13f841e89c30c3c270432d86120cb214ac2790529137e18784de89c70c3c2714403861a100a1ffc30d07fd100618684008037003400d42ad80260ab2155c01305550aa600982a886570c24195432f86120cba198c3090661023e007808e866b0c4419a4409862a1022276c31709d9101e18a840681db0c5407649af89aa24624d6c77508de1d9a4d5c525055e115a300c33901120dba165c2af059516fe2df8038849b180412645938b26000a4d4c5f90d6e1af24d3c6ad107e10ca2fdc60d0bf517de35d85f6934b02740f348558d4e11bc29746238d76215216dc2db09be188c35a86828bcb21e435245d58bca1a1c2ea49a381320dea4d0c023015d267e235852e933b0abc3c6499b8ab2129c100499988ea14d24cbc3fd07f622624cac35106a50e061c080388ba7104415c836c822300e408883818b721acc2e9437b86f614341c046018c0200e22dfc6870b7d22de19c88b70a650d4628083510861264e19c835491e7079c0f2809711e5264604980a6931f11ac23b87b4931b08b4267856c90db008c0564255899e21b20d8c25704aa010a0d5c1b10355262e12e825f0085262632286a4930f13f41a9498586720dc24c1c32309f126062108456804300840a643f1867a0fc41b6417b82f6075a4bfc4710a5d25f609d802302991aa635486ab0d2116c635185b0916f22dc1a948bf8a3e139c22b4649917e1922314c62905b525ee10c88f892f3085c0e34977895e158a4bac3e906c50b161b182c506cd25ce1a0838706c525c61ed83c092df078c09f81c492db144c230496b87521244165c023059525a627e835492cf0214421494b8512252a4b2c2250381258e04481d892c30a9c22945e1834e178401c483b8a961f6c2a6834f0fd220ec47a8511053a24ca2e7c07b06c516a62d485ce8b7716ec01c4951854e)) (q (ReplayFast.packedGroup 6 0x145c28d87f300f21fa43dd851910160a9c19c81c500ce0e64402846905120d5c31d86410ce6187435a82bd025e00540a543998a160a7a0aec15d040901e61cc886b073a0adc28680790a760bfa1cec3990102145c1cc850d0f760e744ba486b82560714040839990ee145c39383990ffa088c41bc1070f2519fe095880487330e6428683df0b9d030e06182e70cfe2ad41024251840a09440af476188da0a9c322867314ae0dc231bc13b0a4e18da33bc24f03c919be1fa83f31465066e25c819b09e918de23e8a388bd319dc35f890885c3108422b88e505c2128c41b449988da135446a43ad882a04bc22e41f595aa235c39681f5116615fc5738499075a2b6c25c8aaf0386070447c887700ce04845728ad3128a19bc4a343ad83ea22cc2bf8ae7064616042bb8761091204ac43585e90382071429e8ae50abe086c03d805b00be24845348ad3075a0acc31b8545079a0e0c26a83ef11392b56086858115a92ba60838a1a95cf1d740f5878e95cb1c2c0f5870e8d6b11a435a4ae385420d9a570c34506cd27ce4f9838292c311a420b896083a307442294adf87ea240c27e836c95bb07a407781e495b71e2c0f5875895b328440e146378f1a07ac3ad44d186e2193431b44a189a205642504ad791f21c5a56ac75703d61e22569c75303d61e12568c06703850bfe17f8364936702040e2468f8d1e13ec4d948b38efe07ac3a64055828e01540da483f80ce165a2b9c13b08b207940f480ef0ae5095615789ab04aa0de230bc117026917d611e84dd0ad90e8e04d88e883eb0e441d186fb11660adc29685770e0e160437e83f515a2070c45486ff00ee1b9c03386fd0df6235c0e086e9024212e403d86f906720f3408383550c8e07d432085f5107e185c55882aa95a3088c3778acf84522ade08386e687db23e41f643a387462ada566c24312d92b2e464842e959304343f54ac580b6079a561c219038528d6090812b15621fd21d1c1eb021a2b0c5628a3507462b1e11489b6958b07ac5624ac395862b1628e85810ead2b0e51a83a3038603fc5004ac18aa2086c1014a1b91f61c2a435c50b10d518d62a289b9036e18d2478c12b11e122ce55688b3092207ac50d810d15792afe10388f89437162c1d18a1b0eb92af62bf87f895771e140d0873695731e340d0873e90f701ec43d4ab78932160c47d81010e1d1d863c981eb0ec12ad60c7815e894f129c0af4ab393de16ec1fc856e9563105c232842e839f0fd43228879123a073c4814aaf820227b2556c5830afe1e3a555c55f08752aa60db824303bd2a9e20b846508a12a960d086e895471244550c023029d0d6613e827906b12a7e10d82230ef208d43c84897870a225a02ac14700aa052a0c5c13b03ca07a407784830a7a027413a8577031605341618a73153e15ca161c2c305612a7e09d81e900b62a7610d81c2831704ec0f281e901de062c02d81c30436098252ac71705d1197e32f84109483146452a48d5854e0fd452084fb0a022352119c1ed0a6608ec11948658fae219222fc525090a0abc22f49f78aaa14844fb4a9b841a07ea54cc357152f14042164a958a062a3c29a4a9386461042504c41914112a4604c8529071622421e3c3c707e61042547c82f085d2a3609d852703c91396272842508b12a2e2c38776809b012c02684f8917322e44934a89832e0532527c483149d2a1e11088f8950b14141b849c1938215b2541c6bd118e10b2051c0a3150301ac2c94a7f8d7613544e043918a360e42324c649082129f604181e894f70cf41fd84d5054e235253cc491073a14f253bc4d909a6226253ac32308da243a539c48308bd15ce2b9819504c1214604e885088ab04bc22a4391872228d2538c46d054e0afa2e9c6630ba60d4a324c64906d924f623284d5127926be23289ae92a313544a84a6f8242222a536c1ed0a6129ae02d837e94931aec27d844e8be317c42f6864d0d7e2922534c5830ec616043b888fb14cf041c3864a6591c21caa2dbc13b03d100b62d385b7005902b6056805b015d21ae095886a8cbf197c1a94a5b8a82296a531c33906d9186e339861a939712c44e54a61810602b252fc34106c1297626a86bb0ae215043594a5b8a86226252cc2850575295e280844e94ab120c29e4a53884a1452528c3db06c5293e24882b2949b150c2b5469f86521a7a525c08912c614141b74a4986de13f44814a4791ae1caa522c4b909e9290e1fa84109483113c33d86770c9a1afc1b684fd1449191e19c835506da20e43234a3f8cde0d4a413c339069a209a51ec4d712cd28ee1a0851485ff0d8c17f82a09473108422e437d81060fbc1be4a37890e23c251ac4910a79218628d838910c106360c6815e836702ec10141ad836606b210bc127042e0702519c2a9146318543124a2f89fe15b2516c33d106128ae0dc859294530a6c21e851306c9289e110870c911f15ac44784f2944b0fd42b54a2386b611ec1418898944310b42808352943f28040e1489d913a104250ec8f90e11286e28e853c9433089447c4a1780ce0d5a50ac0b513b5284e2f28532942301dc39042338bca15ba06dc23301b5283e0dd841b0c59036e06d81fa941b1064216424189b6113a042c1b7010a0902505c12f03c92826312841b1081281e36487111131274632989ef13a22262502c2430ad907fe12181fe9407) (q (ReplayFast.packedGroup 6 0x6aa0d6c0250359053601282e880eb009403a4079804a06c202cc0251315015e01288f28087009433c4041804a010a01fc05700b2053201ec3e907b60f9c52a40258fa6009401e87d70a6614bc4cf84770f9e1eac128875103de07b437b88330f0500f603c826514661f4c2c187830aca0c4c020803f062e0fd417287cf130225d428c848308ae1f2c3a88263082a143c01e86f705ba0c443d587bf06460a2419c865f0c6a0f343b58717043a06ca188c4830a32224a183c3f50be10b9613285830f0628cc3e984990f562b6c16ec4910752232a132c313062a1f0c132839506f509d642888c909e501e62c087c6807b160c0868782804b00943eb803d0ed601e43e789750b0615445198565008200fc131821704362b5203cc7d3004a1f5c51984d50d5a193c35388390d4a21e43cb86d506260c1c18a82750ea20b743e380790f8621841c887bf0f5611b419184f70b061e0c11d81a5033a15b42b8840d14ba13f4141835280f300943eb8a330fa60b743e382750ea21a9443c8929047601e216ec0250b021f5a13ac0250fae147413a89a30f86160451987d30f8e12644a487aa84eb00943eb82658b061e0c37b8581021a1f1a01ec0250fae00f403cc5830f0500f601287d714661514352887910961f4c1898315062e08d44e480790ade1f3c4ba877909061d440978457036e077c2898083070616043e183f50f8d0096358883d0d4a212c3e98311062a00f43c1826504ea1d440f682dd0ed608bc0db81d7025e0b8c39a8227024e0b940cb8a190e2e041c3e38413004a06fa172c7d30d6220f401e878304ca09d43a882dd0ed60b8c39a8127058e082c4b2871685c7068410482c685bb154410d856304361f4c27782e505ba085c17142758fa613bc17282dd11ae09d43b585510436158c171c1c10256133213ac7830d4a21e40fb86210fb615ec3e38107021a1c5c47b86f684cb1f4c01e87830d6220f4352887905c60b7413282750ed6235c39a81a104120b1c3a886210fb615ec2b083ec8c431dac3c187d3008200fc2b289c904c22a343e742c783da08bc138427595f6058410d855100820b940e1815f00ba0812132c78307d20f7c38b81070f8d09462428a38807b00f457840a583de258a01ec6210aca09d412887c2804b00f40a28147058e02940124251808200fc17282230d5609942a882170386017412846ab86260c5432042758fa6188411686a510f21aac3a8824f0ed624243e78527027609d2355c03f0c42159402081cb04ca154441986ab0ded1886310850910661bdc4a187c30d57088c353883903861aac033856315da2b5a4a1c2230c421a9c46387d30a4a1f3c23588a911ae07043e587350242250a355c7d309de0b9416e88a911ae1332349c08303c51886310876b042a1544100821500820b94349815e8c432a9c31087510d4a21e442587d306260c5418b81b715e620cc37b81ef12c607643e1808307061aac28887cf0aea24243ed4aa78c421a944258833025e1d4417286f703de2a9c3b58551042a080446b818c954f06dc57981d68c431f4c57587db0c421f3c26a86a50ce607940978aa711561f2a57ec34505fd01e63e9851900f21aec3e74afb842e1cd257cc47114d92bde02482c095eb0a9c1b649758276120c4ba46ab86260c5418b86aa95e7090c578c57d0fb5018603081e295df0fd448e4aed8786264c3df83df02021f1a575c315062e152c291857495cf13f44e349a386260c541ca89a2930311e44c04ae581060dca55ac12b146d02ae04980aa86f702541bd493b8a5224ea3e9c7d30b0a2ad24bcc12712f12b6e08686f695ab01041728ada956b1f1c55a810d15aa1bda56dc15f04012b5655a82e305ca0b7408388f714a92b4e087859e956b1f4c2c387829557049c0df4a7b80ce29de09081be93eb06dc4fa4a73888604f2465c023119522e623388b893030c4c18b85191301295e0f8827092b3119c4ac4a39827625d2355c5250d5528ce2bb87da936326c45584a2d80fa06fa511c6bd0ad9208e19c8822942b0fec2b74a07872a0ea415849f58486075a4f5c8770ea526c626a89b093b7119c29749d988ea275e1448a9893a315bc0c3856a8ab700e434442038ab602fc10149cd84a2080a1c0c381022526b609789cc932f007c05345c193ae170231ec0110c790b8628c82e08cdf09ec33748978682225a0c5c527031525d6189831708b5170618685c0818309e4060495193b227421acc359144518f632b863c87630c341d842558a4a0952192c30d0649252e1878a768d3f0c2434f4921861a265a1dec54907791ace18686b28cdf0c3433748e58a8629ea46ac27d145922ce38a8a06915b11944a8486b8a922852061c55b01852146234894a83eb027c0fa47798a3229ca33fc54313b50a6621082988b87004c2e145958a521652320c52910a116364f588ac84b3109412c453b8e6a0ba229cc9ad0a2f29a43bc439d8676167430c8629055227d203cc517073a1e4c03c8a870e4e163408087fc8a17088c3c9439d80f2145c47d85a280f314e429d85170e0e01e4301839d0cfe0704320850b155519fe1ce85170e0e14ec03c86030256190601188c0873b145c383853b0a361fcc03c87e90a32202c3dd839d024219fc1538339082e11a414484310cd219c4322861f0b4a0dc415e83570106005403380aa873b) (ReplayFast.packedGroup 6 0xf34454878b08ea25140338a770cf1103656d840d037307b40dc440d95b610341d582b703721bdc47b89288def14cc35288790c8a212c11d83f50dee1d442b88915089a075a206cadb000606e647d853880070da404f88f70372000c40941b98a661a9442589111026086c53340038436041c3868003081a2592001c23b0a661a9443c884b001e1a9c41c89fd01ba043c4c381d70a0a06e41a98355000e000a4c3c21d130e0d5427e8a330ada17340c285be930f087404785c90b9a17142df806f030a001c4c340038006173406e808e843b0c3c1868570817f087405f4ae591ae1ca256fc8e10e512b6e0768ae90e912b5e113887695ab0fd45494ad38562116a1bec37d0add2a9e466878c8d1714ec4df873c86431a7c26f82db0d160c842cf48af89aa22ba52ac94b14b615b251fc5710ade150c4a54a3994b618b2519c339011d057605d815d029928c62a2851694471724047431387b60c4a066c0cd06a52856210812c93e7090c3c18762938f019c54e49a381f62b4a4c3c9870ad9003e007801103b90b862bf82e0932b172c0474797851e22dc17b8432817f02fc3cb43ad836e15144fa83ad0c59262e0288380930304842184735899e04bc22d46f786d214cc352864510f21cd43a8890306160aac2a085430dee184c1e5865292eb170c52c49658a8a08ca4a9c23b046a1d1a46dc9370512236a4a4c289119909d626a8323097209d24a1c0ab11e7008c474c07f038a04ac57e40ed81da01cc04980a89177187435648af8ce621e422884fb138d02ae03980aa912b2b9c1b747bf8a5e17944e341e788de0a9c0f34683912a14ba0f3c52f03ce1a9230dc7190f7e1d420f3c64515ca079a14fc0730283026405440ed8ba603b43fe8793101622bc3f9868300e60e843f4833907521eec0e2812102562014234889302820f343934141812614741d487bb054e0e843f48997014e00540f4812f027204fc0a0804101720194289829f100a11a414489610c360af2341c073012603b42e9880b0f2622bc47488110fe61ff43ec87a70f760eac23782a700fe0714090812702561d1440284170a5e1a9435386450ce6231c1f88961089e10c44938185050a12e425a86530d061382457c7fd07260acc47988ad820e1c9a283c7f905eb105c45686390a0d03b607680730a3a071404981e9035b04fc05340ed812601cc0d685d30f1203b41c987eb073e1f7c19c87fb056e1b6c3e287f7038a0484093812b0e761fd4233852f0d4a1a9c43c88c7124e233417a84b50526070c10d87710a8a08d450a80c081db1fec3fb82b30f6211bc07687eb07560a9c03f81c3038a048409587f5115e14bc35286a70ce6231c35a88cd025e0a040f188f7043624c445d48bf84e2013c0cc838084c7164c2eb813483cf21e413141ad812606b43c885d30f1a079c3c383f5117e01cc474c023014d22fe3c387910efe0eac23782a711d601fc29781c50d4a04ac32286730f160db435a84fd025e09442b741e78ba61e34294838b0726079c3c282b30efe08b4479846f0e1e14bc1e686a50d4e21e441c88bf06aa0d4c0338289109e1e2a0d6c0930359225633186ae835b06b447b8539820e1c92076c07301d906b62e98895004614e40d687c68a7314e401188e90a5e119c0d6810710b21c7a49fc12b120b086c0e048e98d4a21e43c188f7020e1b5244ac5390ba60eac03f81c3038a04ac44a88f7120a23a41fa8929820e1c6a482c7ef0a5e1a9443c89b904361dd2474c5d30a720eac03f81c5025622542978539075601fc0e2812b0d4a19143398879120a23a4116823503c61dbc3b38773025e2582482c539075601fc54e4895912a1ed423a87fe912b11bc23388948a73174c294838b0726079c15988f30a720fbc3204539845a14e43f187ad08de14bc35288790ade151443ec7830ed914e629c87c7820e1c8229cc5390d7e21cc297846f10f914e62b785710a8a0c3c3c1870d0ece14e43678765079a1f1c29748f380fa03b2131c6450ce60db427e85010ade098c22948eb88de20a2474c56f0a8a1d9c3b782a715bd232e48e88c9931214ca45fc33709fa27ca449c417051228fc218482991d61afa3edc5330bca1b523ebc41d09b618b451147d3863610423e7c72507421c623e5c27b04fa1e6c1fa836c8f8f1abc331810f0d4a21e4208856f0ae203ec18d84dd14b51f0e02483808f7f1c8415387128f57003c00983728f2f0f7406b47838436204a3bcc9b90ee51dae07981030b311d461fa8a628d6f0c2c35b473590f2191413d8adf0f351c5e0078013130a1b6237bc6af0cc61a9443c864507ea240c56f88b7082215042a182ab05da28c236ac71b13721c321aec3db07ce0d7431a814c8d571a94343c879137119e614488c71072265449f465f87ea25b4433891c8cb30c1426645d38276149c423447986721af436188390c9a174a170c47905c103b61a4809d00ca03b432046358a9a294a310c081120917c601188a288ff0af448d801a812f025c474441380ce029a201c237033a09c20d6c071014d01660d6882880af016402b43ed8d0e0b921bdc4610cb2116218bc4c1087d0c56210851486270f9c0a642e985d2200423a87b685d311dc23887b285cb0a740a642dd88fe22fa132c22b13b9098e0978251845a078a0d9c57712a506c605a88988357196c2014025804a)))) (q (q (ReplayFast.packedGroup 6 0xeb62418275075a12362c28702875b1c1446b86e9035a11ac24686ff02560eb44148908891b068425c8a7f1362151409083ac8907160413a444b90ea017c54e4399854e135423688e509ee13d422782f1064e107444c41e3873221fa0d6c23b035a254c3c186ea835b08d4116844b08f2204c11681bd012606b40f14479910e1bb2225c23510ae2414376441f958e1bf2209c84b10f227d44d6856c881b031c50043d391ae1ba21d6c9050dda07c428b42758aca099c13a43a990ce245217ac529134905961f5816484eb0bd413a83a9045226d21d4c27501fe0ea21d5c22d110d0ea617a8a1e872b0f4c4b442fd91ae1cea17ac10d04e90b8646b8a1c85bf235c3a1423385be08ca13ac0030dfa09d416fc077156d09d600186fd04672b3c0e141d1954a09c20c1c18308a1067e210857282cb131c2b141498b6a18ca00ac015029104f61f580918996158a01fc54307e615ba001c0030f261ff4409803b845222b2001c00301da00fc048803b0ff5024607680030eae1e2401f807f05fa07b447b878300fe2b5c275873b0e3a1dc411d838b073e0ac43d880910fee04f43fc82e308ee182a09ec545090214cc352884b10f227d439a856c812307b40db854504761b6c3ce87c508de14dc35286b1109617dc43c883d13ea244448b8a9b01b617d42b682710262020c24f816502c602d4064819f014e024444c8015050e002a065c4d50ce621e4524403f80061e24076875704760744065857f027a1fe452087f7007e1ec42368783102621643b882270fea151413a873a8197000c3ef878901da1d5c11d87fb03da1e0c3b880cb05be008c47b871d041614cc35286b1109620f44fa8271025e2a22065c7570f061dc40db854503da08ec36d879d0f8a14cc35286a7109621e441c88c7019627d4119856d06d20ce409783fb099e0614158862d0896046c24d87f7026e116c2eb84630ca6164c20f8651000a1e5a16fc463090a123c53687f70ff21a9443c89c883a3000c3c480ed0eae0b7c1ca83a9140e1fac3c187711026081c113873b10b21fd43d887df067215140db83ab051208ec17081d10fee146455e81a108e612e44e084cf08ae10543118669085907461538469082e18b4268867503a10b860db85450fbe0ce43d882e10fea0eac55e81b70a8a08ec0d082f504e21fdc30286070a32212c1d643ab8906123428387f685c30b8455e87f703421ae218bc423062d0b7e001878901da1d5c3fd81ed0a661a9442582df06d20eac0398023153a1dc44888083014d0b7e001878901da032c3c1877081971d5c0f685330d4a21e4425823b0db61f1404f854513ea24442b68439030a23dc38e89950ed5000e00182df1026081c03f80ed0e9227b454e82270ec61cb412181b7066a1514368877d0f020e2c1cf87870efe0fd44b686c50d8617ec3318a9b122e041405980b502a2056444c80cb0fa50e461a18a5086b311d448f431188fa10f201dc3a1062215fc09e803b11d10b7e00182df066b01fc17ec8f3015d0b7e08380ed00060e2c574834d11ee1f3c0f6807f153a1f6a0dcc481037100ee1d08023092225ac166829700750a4609e851b07222184448887f01e2102416f83db0542297a0b4c725024e28b2001c003081904f652786668007000c56d81690f021df43688813040e04f42bf878f14821e3410d822713da13543b1872d0a8a090c0db86bb0d8a1af42fd8839122e07ec0a8815502b202cc05a869f079a227408280c90d6616641ad8291108104f6409816900062b6c1ca83a90f0e1dfc1fa821b13da1d8c1e689f308f225b201fc023092225ac16682fd00770cd401d813d007d05a6083816884eb06840efc4b914fd05a64098adb0476000c0b4857f1482077c114871b0e461c8410d849914d21c4c32f802314c1077e001881302d215fc520851b072214f443f846304521c4c39187210e3e09d43074169872a0ea450382290436183c389871b0daa1b0c360864d0c9e186c170857f0e3e1c8c0a5c47309720c8c34a4003881a05a456d80ed00061e4440989ed04360f343b1824302960fd432f896d010611e4436877e8297204c10d8763036e090c113872d13da081c3c3814b0d4a14bc1ac877f0046104c097853914c2077a29cc3590efe118c2a283cd0da21df43c085eb0bde17b42fc86bf1536245c4ea856d016a05440ac84cf0a721e2c238846705b60c840158679851e12f417d45398256053c0c48a730f1a10844d544138046118c450878b1182119c4ce435988c611d423784770f161e343c781b9884223c20a5c1b704861514103884b0bee21e454d891702a205540ac89d50f0e090c2a286d10f02027c0a58aa9011e173408285be829715b426786d10f0204bc0dc877f0046117c3c686bb0f1e123c0a581bd015d06e61e68105019200e41ac85db1072215409b400395b606e440982290a72204c10d8229020e000c3ed416982d210363c288130452041c38c416995b610343c8881313da086c1e687630826089c0b4872c8827090c2a2879107561e1c01183f5067219e432f8533039e020c31d841306a919e619c86a50d4e191441c891d06aa020c209416987261dfc37b820713da086c1e68763048606dc42c878b051211d429786a50d4e17dc41c88c70cf2245c1a98169152d1bde45486f70f161a9c494c4750a5d1bde41c88f90e1e) (ReplayFast.packedGroup 6 0x1bb20c4c1b70a8a06244fa423f829e11b402a823d01721bac11f87470d62082c41e827103422b7a0a7c46d00aa08f424180b90ebe145c37187d5036e1514105814f0c0a212c2fb887913ea07e44e989c9022e04dc2ec876a829f11b424180550ebe13bc05c8817044e2062096c84b09aa0dac35d4055825a053c02a860910e6120c05c8533033d0e6623e8a1486af087439586cb06ad015609688ff00a90dee09d85270a1e24d41bd405583a2053c096823d090602e413881a100aa284c1e9827086af1514070856e83a31e0c096419f91ee1c9206dc9a901b5053e096846d029e1814304887910e608fc28b89c906ad053e09684ef08da23fc11e80b904ce09c40cb81a107321344231846b08ee11e40e88129029e067c011898e89a302e429886a510f20f4e0d088d70e5627242e9873e873304b447f80b9047a09c40d0848305bd04b613a840b047a120c05c870509a204b429986ed0a8a1bd436386a50d6221e441e89d30ade038410483d281c309c402780e0825b1344376823d041604b426886ed041608f41cc44d188da25ec373439d86720e720cfc527033d132e2a087d6893f12cc24f40578a46015a165c4850595128610e8a5486430c3c190419f88fa067a1c4c30913150b8630782e085230e24148427f84fe282218ac5270629127e2a384a085970e4c165413d845604f2188c4210621126e00986b68923148c47e430386060a82236c46d040e083c40983d288db11b411e8783025911e6231881d12fa0ba20e8c197157225f4398412d88c6120c05c870508d611c438086ff0a661084358812d107a0742236c23d0f0623bc1ccc0b909061c1429886b1107a09c40d083d2847b08f41cc82350dda23dc386423d847608d411e82f18dd61e0c3a3423f817214ca11ec46d047e08f411a822d017209d420583990dda1da43b286cf11ae0a0c546872b0ede1dd40d0853308d61a9435681030ce6193c1784399846a08b43c1847885e3169c31784d5073213d427b82f1065511b6241846d0e090f8e27e83e288db2a7c40943ad81ee0eb21ffca2b03b10f8e3288a5a86d715c406584ff0a8607641b583fe87b31aec20b8a82872b15042a18394875b15b42b784d907610e5627e8394866700343e143018a5224d2166c20f125907ce2528426836b26040e241ad87fa1662070c0e10701050e10c8142831307e40aec117026d054613c827f0859050e03b80bb01ae0f641f1815d0ab2053205cc043090607c405c81c3019b08a405440b983e201dc054c0ff0e49026e04d80b900c9010e13a81ad00860544248833304ea0d3405480ad060102a613a83ad04ea02a42c281b481530adc06681ed1026086c28b8545044e1d0c47d8725100609d423981a109722704267818910ae06f405780a9028604fc04a8ad283130a241c78189067207cc4ab8946819b0b3413a80cd075b06c4056c3a5004602b2066c34d0ebe1d2c3a786cd08860adc3c18a1b0e8e03343ac8301825611f418040cd88ee14bc35288790a8a15b44e9820b0d5e187c35388c7107217dc14483ad019a13c415d80df0206170a066c42d1532140c28080cd03f50cce13a804302a212441d38a4082a3010c0d6849b090605443ad81ed101105460a882cd836a078e2c28274836b20340f6875c82a305440d88023036a2284095848b11cd06d60da81ed1006204c23281e2836b1354277875f0eb2206c3c1874712121b04327846915c906c63a681ed0f71054626a846d0f0606d40f687a50dc61f5447d88130a2e1c9410382270a8a24240db87430d8a1b040d085fb0c9e13d4081891703f612cc25d80f302a206c20f1c2270e86068425c8a7f043628c20dac75f0f061d1c2a2829e83131fc40f6875482ef162c1d3812b091221fc0f18aa311a6180c01188a1031222a41668177066606d20f1c12b0912078a24dc04304ea124637581ed0b021c12234c1a1148905a62c2880c8087010c0b484690ba609d405587b488d321641ab82750506174c36f87cd0f421ffc3f7828908ea23dc29787210d4e0eb641c88c70672190c1a9806700da0f441e481c5141226021abc2750b02174c40441f38ce216941ab80d306a505a602181ad090607cc42c8168853f1aec2f2899e82d309d40b482830482151405587830ecd090613a88f701561e5436987b30f5e1c4c23383390a5e1a943538879107215b42fa856f09b6040c490822587a20a3c1a941f3808606b413a81f305062164046c46f0a5e1a94339864503961c5c12081e7054e023427d8567089d02361fe83fb054e0ce4237852f0d4a19141b88879043a1abc30f86a7118e15b42fa84db054e215c237812112921e7c112808c848311bc29786a50c8a1c5c43c821d0d4e231c3c187ed0f3623dc46b876f0512233438d87390a8a049409185f510821daa0f9c4830086072c13a81f311ee17cc39282830fe221641204283871e0a7a120c803051211a420b87d50f4a0ce41538073038a048421888930cd20f441e486730482194a112c5c90b9a194c2df8283123505a63dc80ab874a008c05540558e4a1d0c1128168808709d42b2826709061c1446b86e9075a1c04293813b03ca161438180430dfe04ac23e886f032a0152021c527027607a404184ef09221bcc2428043054a0abc37d897f13122612248c4b908e20a2429786a71072231c54c883f0d41)) (q (ReplayFast.packedGroup 6 0x80410184ab0322057c09e814c831b0224465411f80c208c441c85bb0b3e0ec4540865b037610042a483bb0c5a047c0fe4189845a27c20a1c1430af62b220a1c143045e08b417a857b02f704343ab41698af615dc11f4143875615ec08687708237039407488ca81a72a0451580d30c5903b63e080ec822728643a24103821a1f12079c8c914c503b63cd86d9113102ee05d888504321c9c2bb872481c307c40f581df0ebd02ee2ab895b0175034e08d81da80c7018c28a40bb8aae2b0c39340618176023c0f885330d6220f403080ff033e09c402a827501ee102c2c280d281ab06ec0aa891681a7013c29986a510f2087435388390f461b843bb87230a8a08a42b6817f15a2034a030c0bb011e07c429986a710721ac441e86a510f209d4205805511ae03fc2c287230f461b843e8874107ca0d8403082710332013c07b89c701a70e541d8856e80c3086c2a8822d04762b04100899b0eba063403040bb84ea015405d820f11ae16143a040d18a9a153c0a640bb80aa09d405d85850eee082446b8740817709d402a80bb0b0a1c8a05dc20704ea050c05d83e506c215440708ac0815b0e84046c8590087010c37c808d11ee1c62046c0430df209fc13a88ff011a238439b408d8fc2023405585850fc902ae0478471034227e4298408d8dae1ef404781ed0ea60a0c3ee881304361db42a285d30fc6023405586a50f5a21e4056856f0bea040c2ec81ac815b21e433985f501da25840dd8134811b023c0f68753125202ac3d64043808603cc13a4043874223fc056808d04fe023c021827508160344299804300aa1a94358884b10f220f4007821d04e2013c089818909fe05ec1c040d1815a023413f808f008609d420585330d4a212c43c800f043a1a94358884b10f220f40c488be815b078c1d08055074e09fc1d0827508160344056823c81a301543e886e1011e010c23a82890a62034435386af1072231c30f80d301a9044e027856d01be05fc089408d811a09d402a8388811b09d404680f380aa1614400408d84ea161404640d581e6040c1448475035206643b585c30b620aec23f820500da0bba069c2891282034c45b40d18d4e20e4358883d04e2034406a835a811b09fc047827500860e8429986a510f2087435388390d6220f4356804300aa102c47b8723074e083c08182710506066404685d3100d023607980550dc2169c317808f0f4602340b4833107c6296c06780d30cf10e9e4708740835321440b58948822706a42ea811284ff08d413f887d0df109fe11d827500aa09fc1c4c5850eb909fe11a822d04ea0e84047804311ee1e0c1be870d0a661a9c41c88c701561dcc367876907121d9c413828912820f441e4806700da09fc0da43a180aa123413a438988ce11d454687b486fb1bb449d876e86d70d0c2e743618aa2086c2b14357891604ac03d8a28866b0d142e740db81120fd406d433386c20a5e14b814c860f144c2e7429189aa11a2120c46507b108ae2a280b307f2245454d40cd868208aa047c483011e033411fc10d0ff5036e18389630752292a066c0db10ee120c066808e81b7120c06d87e6847b1eb402a87b684570e142e742058b4e18bc19741a58112212c32281a483bf099c0fa400d8026003415f41d190f2212c2a2837d12210696542896282ef022442580a90e6a0772076c5f70ce621e40fc89610bea185a047c08f0aca099c0d280ed0fce216c00140ed834a03b41d0833481db023c0d280ed0aca099c3a9823b00060e9c409858b02ee29043f287e10fc6119410d82270a2e1cdc55d854503bd069638288fb0dce160408386fc831701ec54e40ed811e1594133818b034a1f9c4a1839b01d906960c582670aca1604076418b811e159437c87050a3a29e4379857f0b021c0c0c586fd05221c0424c86fa831f11bc23387b282d309d4141808d0481053e009801108a5036e02a8168811f120c02a81e310190156047805503e214cc0c780db033e053c358883d00ce067c0e18207102a183a0cfc23511f61c320c7c08f01b60eac4e3814f80aa07c429986a710721ac42d489bb13c601540f8853302121a9443c821d0d4e20e413a840b072a0eb2096c5270b6d0386102818f094d036e07f80548153212c43c8a2f12c5023e02a848311f602a202ac0b9029e015430488730a66120c0cf405583a2053c02a8275081608f424180b901c204b406d8901017208f40e88483025a1c14374808f08d611c438083990dfd023e0e886ed00aa1bac0db84830e0a02e411e82750816053c070812d0dd21b1c06d83e50a621a9435386af0d5a212c43c861f0c9e27d448889d3139204bc21c870107321bfc04781a5047e12bc2b1850f0a120cca06dc207045609c4399872b0d961ca40d2819d036e15141c080db06ad04b60d08271040e082440986ec81c31c5437387250d9214cc38686a50a8a21e42b789d311fe0382047c8c710f211c437886f50d8e00e42cf85bf0bb6196c2e6812d146604dc08a811b011e1e5c51c43338dea1b1c1c4833309ee133c22c8461090a0a9415f86f2847f14c435286ad1096193c0c4838909f1067e0cf87048313037406f84ff03b1053e05c846d029e08fc46c8188847f082c107836a831308fc236823d017209c420181a106d608fc0a7823d0172257c42585f710f2003c10e876b0bb227240c4436b94ca) (q (ReplayFast.packedGroup 6 0x6f43c4808f036506f600185830ff50256157809480070bf43c483331026086c11387710e76107c09587f5037a1d5c00182e304df211457c400385fa0ccc4f48002837b107c1998813037a0bf4049826f0005107e42b8332880f0e1c203433385fa1e2437e80610fbe107c43b42fd8446204c4f3822305fa22a43fa42fd866612e417e433384460ccc3ab86fd03de11c429a86a7118e20e443b87df1102280403381c115320a4c14786db0f3a1f1409089c5085e140420d89bd10610cce111882b0382070c455873b0fea016c25c812d12fe20bc51a431386260cca18ac3450629115606a80b2846308c41598a90819719cc26a846b054e115406544438bca22c21bcc98d03c90c7603f8274816708340594251870e0de2065c2a708de13543b0808304a2032a08dc31d0235091622184ac819b091406641bb83760332094c129019904f6221813c8827104c066417782ee033222ec5d301990dee1bd80cc83e7110c0f9412d825a033222dc63701990e661cc80cc86230c4406641b9837203321aec35d0199116631a80cc88af21bc0664439951a033202cc05901990c5618a80cc85bb0b7406642cb85960332213c90b0199095612a80cc884b117c066442393560332210c4e501990a6614c80cc84b30964066440d925e0332203c8dd01990abe15780cc880b13a4066413b82760332200c51f01990f8e29280cc87b3120406643d388fa03321ddc48501990ec629380cc875b118406643ab88b603321d4c45901990e9e22e80cc8743115c066439589ce03321c4c443084d0e0621280cc86af108406642b588860ad2198c44309250ace22182b2852b110c295428788e213da004c8b9001210b2056c06101590a0e23b852e82fb0c8c1e38ad507ea0f3c08280f5129605f427b427f929605f427a427586820e2c1b140cd85061e3413a87e300c21c043c180cc84eb01ec54e80cd819a202414182748433108c55a40cd8eea0a1c3fb80cd043215ec405421985061e343f1806105290336141878d04fe1d6c0f680cd0ffe216c38082190a6e0cc41cb898f0b0a201a198c585100e0d5c4c742198d4a212c141878d04fe1d6c11781b7014a03fc3f78721070a1882066c2830f1a09fc3ad83df045e06dc198807f0e020864352884b014a03343f7421984fe1d6c141878d03da0862198c2830f1a09fc3ad81ed045e06dc44b87ef10b61c044b1884b0d4a08664cc82190f690a1e1418286864f151444d428384460a0a18bcad106a90a0e2c487f70506040456c42f583de14ca13fc27f1102284417a827f062e16243fb431782021c0217ac83304fd0b7e039899084ff09fc143857b0fed09fe3c6827f05be03fc39042df8f1a09fc03089070fc509fe40582870fee1e34380827f00860e6c4a14295815a1f8a143c78d050e1f8c48387c6850f1e34030870111ee1f1a141c8130e0108ae123822a84eb09d43c6427f90b21c0213ac08f0aee202a137c99700ad09ae352853684b7001c14a41298a3e04a2122c421127108fe23a8473047b2ab43c84231804602644514095869202541bf40b38a8a07ec48b80b30d3508661cb83df0669080e1b38305054107f632288791129074612181d083f3151450241eb84321c3a0f1c5810aee000a0efc5590a2906ee2928a3a835b062c0cfc3a10df1038e12381fb01c615ba0ccc4c70299060612281f9030215b20c4c36f06da022c24d417d8ad615c40be8a5a82f7023c3a185830e59047e2a5811e82bf02041a283e906cd04f6553878a8253154c529411b802e0a1c1604113863a0c9c25040f7861e156c27040d384f609f41b840bb836e08bc052406b82520c5a030c06100d6044c0bd813d0e4d01ae089820700c201ac0f880e10176082c28b8955092102ee05d851704120b8205dc25b017501ae035817b022613ac0b080d3041602fa069c11309d6058452340c7836e0292035c15f00d502fe46b870880d701ac06940a18af21c8a035c0610312044c103806b01ee0424086826f069e15ec050840d12f102864f487570a661a94425873b017e019c05081c703b2048409587f508e212e454a40bf8e76031c08d8a01017d046e4f485330d4e231c41c86a51096046c1e183eb13260d540a687eb066e141429081d7033218d409987f682371b6c3ce897702361fd40b2c165137e053208dc4710235066636d87c50f3a0f0c1f58355029a0cdc19d849500ee18d444c81c70fee12ec51a4191941e0a5208dc5330d5a193c27c86a7118e20e4352884b02362a64177863d05260cac0eb8a2b0c6106262bb811302f61c9410782de82f72afc089415f84b6221a089c06102be044c0f88888822701840af817b00d614cc08686b101fe20f4393827112ba0684089417b80c2057c335840b02be01840d9881082d30d1c202884c82bf15ec47d89b6828713040a6413d8416083c09e877a80d703fc03580610d3104f610b8744823f08a42b1411b88ea14d441789d6820715ec203406b84d609a40a1806b01a715ec4db406b80d608b4030852302d20d3c19c8369018e15ec299811b0d4a1a9c2fb86450e2e04240c488cb130a0fbc13d8575027a0434186811f0ee101ae0b4857b136e031c0bd810906d214cc35286450e2e212c353811b00c208dc04481030c0226142dd859f04f6196c086808910720ce41d8840100d60ee4069413d8452) (ReplayFast.packedGroup 6 0x142a01dc859102601fc1a288330f26138417f803b0735138603f80af80460e7c057409b83da23641634071812601c44cb809b008113461168235110e1db2196c2ed06590dfe02d805f06fd079e1fa81e6895b0494146843089571e14253c8330df1126602d812c892b010c0f880aa891302d42344405880a0e541304473885e249c20a8472814b16ac05244838bca15aa240c661082111f61d8884683330ec40cc444388861aea23cc3bf07ad11ce1d8851482cb03440b2403587c60d0401a41bb860e06ea22ac84104b10e8626783a0806300c422a417d806205f2236c031139502ce01880b2865b00c41964469806220c2102c0310409115e018882c888300c452d443f8062268a126c031049904460188110873b00c41ce443b80621782206c03115650f860188a5c805b00c4016434780622352187c03114790c360188868861700c44f7430980622262060c03101810c0601889ce85bb00c42c842d78062166a16ac0310ca50b460188628853300c42cf4297806216ea01cc031007109ce01885a684d700c4312425980621662128c03112cd0076018801c843b104c35241998276115a068c12b10760344047854f0a9a143c45587910d46122431340d1838a143c06884c7033220ec2a881c1116a081c111821d0eda1e1451b80cd0fca11b435c81f100e61be210ec1c10446143c06884c7033220ec2a8853f0a1202b43b18a37019a1e3c14f822d04862b143a441998a9a153c172850f0256066421f41bd8dd20184396412987a604ac4548439027609cc0a3409587c60252076c35702560f4c21d40b9868204a41ab81bc806f04ac2064035855e0942018c03500622782001c3e1000500c601a8031091a1f62018c4830f0200d401880550f7a0d041ef83850b9d00d601a84ad0de900d601a88330f0100d608682588063129c05c82d705aa0b4401b803500620a5c3de80ed08c611bc23584670f521f4422086dc81db087407687810f8202e413581f104b103b63e080b9090203b4352829901710a5e3e080b9061a0c2c53186450d4a0a5c3c082998b0e267c3e84297843a018412cc107068e1bd210ec7c1043a12143c0421d843a02e4186830b04b21ef419c836d0c8a1a944cf89e084b302e44f0846b04b20e6c13581f10de9096605c825904d703b4135425983da07c412c421d89161f52076c30d061611ca05cc0ed0fb20b7414c86f501721ea410e821b0ed2088c3c082270e66081c07687d9052e068423b86570d1a1a5c322883d058e1d3c186830b027604b4180808306e61f0214cc2d7006200dc01a82d105aa087411488b3044603fc3c042978aee1f5210ec297043a1f5214bc0ed0931087607687d90a9602e43d48579091a1f4423b847d0a5e12bc35784950ac503ce45d852e81db03b405c87a901e611d4186830f043a088c10d87810ed208d4414857084b31d3c4a186f4843b070407980b90f5203b412c87d112521a9443c821d045a10e43a7823b0b0e1e0212cc47502420c341878309024e1ccc25c888f0d1e13ca076c2d705aa0b4401b803500621b7405c87a9025606e406687d1095e03b4079c7d5011e160c3c040ed861a0c3c1848477111e15144828768817303b41dd80b881db120c3c084a708020ec43ec874f03da284c23c40b984b203b4241878101721ef42558391068a0d9422c829681db096405c807b0f7902e62418781094e0b5c16a82d1006e00d401880b900c203cc07686f484b3120c3c0830d06160c2426887bd00c21bd414c8259074a0e4c3e083390c920f341a3c8f70e290a66241878109a21ef403080730de909663ec84d10f7a09642a58515082a0d5c14c87c881db0254076429989a21ef43ec84830f02129c0e181c5044e0484399829905bb15e43e8429980c21bd4238846909722b2a12cc4830f02018437a84a705ae0b541688037006a00c428984e101e603b4157834704b20b740a687d105321f24234869110e62be40a0874e88d311c4187846911c21cca079c30d061603ca270c1ed08ba1d3a268c4d100fe070c241878105ae0b541688037006a00c411488b3020e120c3c084ab09b70f7c42e44d18fb21bd424684ad890604343c044ab873e0e5c08686f4894f120c3c087d5011e12662bb87d88907120c2c187d4890312042c387d08007000c0a644838b0e1f4424084850a5e1abc24184958cc60f0c4ff448184460b5c16a82d1006e00d401884808907161c3e882230d4a125443c84af0906158a24ac2d705aa0b4401b803500621ab432789fb090311c445486dc84ff27ec13f4455841a11520c0c5450301038e2a280e284c700441314313872e0c4a205c39709010ebe20583ae8813102c2c743d788161022001c3d700050e161c28002871f0e3c001438d871a000a1d2c3a500050f861f0800287cb0f94001439b8736000a1efc3df0005124e2c28002891b15ec001448b8b02000a242c58900050e5e1cb800289070c34187853f0a9615ac3ec4299898e0a62240c5110a9a153c18943a787c60abc1d3447d88ee23b44fd44738c8a19cc1b6850108e511e611d821c88e70c2c187844e88db2aec3f244138486104a230c3e3055e29aa22fc48f1541107e1d88676875b13ec547852e8667133c1d640958726025212ac3bb04a90bf60498073132e01e44b780a6837b27dc17241b386ae1452001c0030ff6))))) (q (q (q (ReplayFast.packedGroup 6 0x5761a680ac82870ec42e783e707b6116429d41418702077a081c21f143903161ed892a81671d0c2bb817b0e8900a617e86e8804f00a401381b7016502761d7848c804b0d1448385230a962a7428a838905ce12a406288bd03c20274081857480430ec409d83bb03ca095c03c8025004104e60f68207043608a40a08115027203ac23881070e3d04e60d081388283157c114821b040e04ac0668139022a07b423581a101d504e6083860e822b041c39140eb8a6e1ac441e82c714cd0266263814280e30a9415a8985076229f2032c1150a52026409681e9121a01cc09c814107260acc0a0838f01320d2403880650c8203ac1df84790922031208ac11500af015c00fc01f05bd052e4cf86a9029504fe09d8846822b045447b871a822b0bf43c387f3013e045402189430237041c1cd411585fa1e1c427807f015a1f7203ac2fd0efe045404f82df003e015c3dd8859008608c44a187af073614bc03a86a50d0e1d9a08ac46f10bd035608a839a8167035405941158a5e17944b6411180c20d341a780d10085042e0978463099e11241f184e881eb000407a84850e1d03d607a86e7011207bc29986a510961abc30f86450d921c44000823b034a02a40ee8821054a11340c283fd07f605dc24984630e46042414b894b0936046c1ff40f58002027c419870f10ae04ac02180db8736136a057c3a5134101460f7818c806300c410981ea8063289c3b1400180a20004121823b045a221c018408b89a6252c34f8411079e0442031c411020a0f52028c3f501120bd4352864506e60a9442581ef0002018c0ed812f00a221e41b784fd144a133c1d584630492092c3d586af0cc61ac408580390d12176c18585fd09360cf428083690f961ab432786a7118e177c121823b026e057408a808b01b605f44a582f705f20c3410881730875022e23184df092e10bc1e983d91001018e28281d306dd014603185650a5a072c1b482950002090c11d822d00a22a2c3b14051805e22a4028406380020fd44cf846b0d4a07f40ea88ae80a315440178ac10402091403140318dda00bc4094001800202ba017c21b04461d8a000c00103da07bc0188223067200bc1fa8369011618ec32e86a50a5e267c237846701ea1af4361864d0f9624743a881cd088a132c31685450a8606241e683530822014419640f584460ce41fa8acd120615c40c485430a82137422383cd01ea191c324835300ce014417681c90db9022e00081ed03de00c41118339005e0fd41b4864510f2073c3e587ab123a1d4456685710116062426e8447079a14bc35386af1072198c1a9841100a20bb4220402f827e151401780af067200040f681ef0062088c4558189079a161c174852f0d4e20e41aa89c7104d04fe01780af000207b40f781cf0d4a14bc01888ab0b0e0ba2017c00103da07bc0578031056e0d341fa8369077600bc3228879039e1f2c3a88acd0ae2150c2a082a50556133c11188ab0c260eac0c482d5079a0bac0e181c100ce04fc4c982a3059218fc18c8480805f18ec00081ed03de02bc0188339044600bc2a28189079a0c5a0c4c8130dce25ec376402f800207b40f780af0062088c352852f0cba18ec15b833907ea0da448186bd0d8619343e5891d0ea20734155862d1156184c3068189078a0f2c16a8419005d06261aa8353082210ac176825a80630ce4368877d0dde204c4f6822704360f3439687630a8a06dc56681cf0d8a18ec08285fb06aa01b401840db88ee1a0c56a40af800207bc0f684ab10ee02bc11186ee815f000403d81c5025621dc0f688a50f16086c3b18acd0d7e21cc49480af0efd0006000895e808f13142b1402f90261bfa000c0db07ea0da4425864510f2003c3e58821120615c448a808b09fa150c2a084cf03ae14cc1b6812f030a1abc152844d0c3e198c1d5832108c6104401782730072062422085ad0bb60bcc160801b000204da017c3f510f2240c29986af0cc6150c425800f06d219143e585710a822084045891503ae061427e836d089a0c84208812f099e0a941d584630d5a193c30f86b10bbe2b34017804f00920414087804705820bcc16882db05ae0b7413585ff09f2195434083d505120a2c25f8841022a045c10881708a170144208402f805e0fd41b485370d4a1abc356864510f2198c32787cb120615c402784fd0a8615041b6832105561044309861505aa1a1417b84f909bd141e2a2852f0d4a21e4481871b0ade0fcc2b684cf13aa1abc30f86c90e220a7c09d89d309a612842e18321084a296438945038afa1c9c242852f0d4a19cc32285870e4613fc29483b10e3626bc1fa812f0d26247227fc439141626ba20fc13b083d13a61ab83a881470944051829687a304ec2ca403b80761c1c1e887e9114a1e4c43b82290b450a6e095829b06ae10f2272c10109090f4601d870700c21e4c2428a8702021c9a01dc07300761eec4d0803b0f760e9447b8727106620da02cc13b15ba01621e4c4bd096a13a201dc4e5102200ec3f48859100a1e9c372828908ea13fc3538839118e204c11382290e8a1c9c00284b9097a12d44078351079a124a002c475051210b44eb8433141a140420d800506a616741e483d105a113fe272881110b224a440244f187b204ec21043519072231c1a9835b067601b41a884e9824611a2273c839118e2882272c8130b42) (ReplayFast.packedGroup 6 0x42c121809f01c6245c0c08a9b072e058c05a877f022613e2085c79308021452084c0d90b2e11c400b84b9068a11cc46386a712fd03663c789df0926027c3a4859701b211d4233877f07620d14162805881b3027c3a4854501b210a45708281027a10c41d8841510e1036646386a701b21e1c4b9877f047e14ba06cc8c70d4e19a443c89030a5e08b42338438813f1df436880010f0e25cc1a082750efe0d9c377823f0a5e0a040f786a50d4e1abc425887901f2231c30f809e81af068c49140bd8e0e000437d405389aa0aa430c8615017a243c27a8053063e0a6412583e0817b12cc25d866f149a09aa05dc4bb09e502e64838a870f0902c61f489bf010202c406b80bd05c902c61f4893102c902962a28412802f02c400b8101014902ce0db82430a8a07ec4e18326802f005c242872c8163005c396822310261ba2054c6731096135c09982371049005e0548267037a005c3c1872a81531cdc0a18017802e041c052c8fb0e110096030810f01ba09642e385cb14660d4c1aa800700dd005e00b83df0e6e02b42468744802f009428881110a9a153c39b801706261cc2012c025034900de0308042804b12343a2854501660094394822f03da099c02a8737016202a4398844300aa1cdc1cb85450166009439481ed006e0eec18381bb0e7a1ce457c86a51096104c052850d113e1ba2058c48d0e8a015439b860f01fe036c37440a9802e26fc05d409f864e27d400c81f8810b176412c4017810a02cc0128729013e1ba40f780170e7a2664395821b0aa2158c35280b10e7202a43a2857d091a043439640a9804a1ca4374808910f2191442580b303de1cbc3658001090a124c3968741099a08ec08482eb104202a40ee83fb07fa061425040b1810a1cac00b821b0aa2158c15b834100f6080a042c0250e5202cc04f86e903de005c39e89990d5e187c35388c70d4a21e442582b70e5e1b2c04280a50e720d04058874513ea07e419381d1070a006414089328033061423a8359064a0b0415d8019017102ee04f86e9004a1ca405981ef0e7a2664352884b014a1ce41a082b70e5a03fc384860f01020d9c18180d8817311342e140b18afa1cb407f87090102047c2bc8658814b009439480b303de022405d891102721d1200bc017068a24ca00bc2e5002e02e43a280a50e56086c06140a5813e1ba40c586a510f21ac428480250e5206dc1218545014a1ce41f180b10d76081c02387408163027c37480250e5206dc12180a50e720f8c2a28343016607bc15b85fb03f602c40b486650d4a0dd40e8401781721d141a18281013e1ba4012872901a2145421a856304361cac0db80250e52090c05287390a8a02cc0f7872f03161a94357884b0bee21e430f81d913ea15b42b78083021606141f783c1070602c415281ff12360af408b801704a1062e0128729016607bc29b847708de06e43a040a5804a1ca405981ef014902e605c835f06d502e646180b9091905a6059846f004a253c39440b98aaa02cc04f82b70a5a0ebc2908169056602e204fc09f00fe2b8204fc09f0e7a0344059818b0e8211dc15b831d05621ce4012872905020a740c6868b0ac6067400083230e8a15f439681ed0a6e1abc356861f0c9e0aec1538401039106761cd807f07210636059831d0e720adc0128729033a06343a2419d80fe0d1404f873d05020344059818b0e8211dc18e873906c60e6c191819d0d5e187c15d82a7080206ca0e4c4af086e10d41d084f2833b009439480b30a6e07b4111872c813f07243a2809f027315f4396409f8316027c0e48745004a1ca405981390919027e0e487450a9602cc0c5874108ee0c7439c809f004a1ca439786cb0ac612342be84af12520c8c39686a50d4e1abc35681ed10961914463861f0c9e08e4492898309e6067412c8297007216c4344807f039e0a0414683671456006c19b8a7109c6127433e41cf885a283420b84e2839302cc15b831d0e720094394818d8002040a0c5c31d0e7202cc0128729092600042bc874482070e6c474402989ea062c2794025804a00a40c680250202040a02dc05b110106d606881b2831b1214012418b80a610ea0bec12f123204ea0aec41709aa24f421682b909e502762278453030a04d204bc28115c100960c6873102ba1cdc39680b3004a152c06885510e8a1cf43958475046a21dc30780ff0dd2250c06a8064804b057439b83450e5a057439b818d0e6202cc0128745012e0ec4294846f0e72027437481f10a6e1a9443c81c90287062c395409d813a02ca04bc72d02ba1cdc0c680250e8a1cc405980970dd21174032809d83ce036a04bc15d0e6e1454396818d0e62025c03d884f0e5a057439b81f3013a0fa407f8708813b05f42b14097816607c428a8415028606cc03d835d0e7a0d9c23a899905021a9c4638431024203fc0e74025816614b40da80250286117404e40258a460754374807f109e025c012884683ab02cc0da852d013e12341d7852300f60d941c883ed05fd06d639881b500f6213c1d180250b2906d62918515082a02cc0a181b300f60e2c1ae873d0dd20d9c23a81f113320a0435388c703690636396815d0e6e05ec0c641d387be0e5c19a41cf8e12183c42941cd8ada15c427d89e4839327244dc81a589261d020c6c6e910ee05f607f860e82f70e7c4a1415d837a1cb40ae80570e89)) (q (ReplayFast.packedGroup 6 0x59c21941398b0e1c0c06886ff11ae005c03c86eb0aa21bb42a58707048623d417580910d8e1bc40c681390e09063625c84710a5e1a9435688790c9e274c4ea803f0942068c186416f909621e44fa856d025e0cca09cc5770b061c1c076c0b10ddd01e6022870500f215dc3834079808a1c1405888ce808b024436386f1029a1bbc0b186f9031a1c0c06986ed01da067c0ce852f0d4a1a9c43c88c702de1c1c2a289d313aa04e437f8439045a01e401f804506020a5a0cfc14d0dde067c2be8706833f06343818091133e1a9443c814d0dde034c376818b12121bec11689a481db0534076419d88ee0084379418d829a161c377418b88d60fd42a287be82df05342be86ee82c7229c0a6c233012103b609088c50ddd024624684850e0e024437740b1831a2b3c048409795ae005a048c091011e034437f819f08161bcc23a852f0d4e231c1ef88d7002e124c38184b9012e222a048c19f07be024437f84930e06023c05883610dda151411a829f01d902c60b7819f07be024437f84930e06023c25784c10992131c00b814d0342058c37984770a5e1ac4356883d0c9e13d426a80b103760ac20b7c19f09261c0c0478385072e0ac437984770a5e1a943588879107a02c44e481ad0dd902c60cf80910dfe124c381808f08b61bac0f6816f0992157c00b80b103420b34373416f833e0f7c2498703011e05bc1b082270dda0b8c00b40918122124c38140918122062c37684b9011e11c429786a7118e067c1ef8905012f0484219807b012d063643b819e831712e404784710a5e1a9c46386b1107a067c17186eb018b0d1453784728123005c113819f002e05bc26183df0122053406286f3072e062c1c840c5833e10a415b818d054203120c6c19f068610a40b8818b80f6067a0c3ca6f085d06164ee80168307235c00b417f844e005a0b8c39707be2b8a0b7c3df0ac505ae27c817f09e505a6241852e82c70d0c40f415f80c21bfa0adc3950755053e37d80610fb9052e0f186ee8293107424f413983320ec409d8378823b0ca40278286823306dc1218916822f27442858296810f021c13f40a9880602a430240198032160c3924113882e0a24147839c80331c7c00c857d0e4d03de0f781128033006424240e38682038a00cc0f70e160064089c8330dcd006607a871b048615140db87110d9207bc17a84430d4a1a9c357884b10f203e4463861f03ae0c9c0fc812f099e134c212871300320a2414682850b8103de238826713da15f424288770e4e1c642818471045a01e4022850681e7185423640e78afa00ea069c24f110d027620b8475013a237c07b409d882e11d447182a7082e11d409180d3013a192c322861d0d4a24dc0f681f10225034e153802d082e11d433a867b0ce6231c30f86a5085a0aec48d8937133e12f40f8832f029211fa04ec2a708ea0274079891a813b25841538475082e113c0c28123005a02740f685350d4e045c46384b908590276153844f030a053c04e81630bb609f4069803901ce2bd208bc2a7082e11d435286a70d5e191433988c70c3e053c227842d05760d6425e8347040a2bd40738370821712d425e82d481ef11d4256402d820e11d4297810b05020a240b4802d082e1a94339811f021a00cc1468279029e212c0b580f700ca286c09981dd03ae28ac51140f78df2057c373402d882e11d429786a50ce6053c0b284750a5e042c3528673082e00b422782b908a205a41468285051209e40a786af0cc603dc08b85db023a188c08c8592823b14bc3578663023a0cfa08bc4750a5e1abc33184170d4a19cc0a7810b04f20a241428169005a113c15c80f708a20a3408b8623023a16f207bc61101ee0b542a083d5082203ec21f81aa823b0edc1d98410822f0464515813481ef0ee41da841081d70fcc526402d829611d4297810b050a05a41468289082e1a94339814f0d5e198c35885df107a21e409c82d901f6043c086816501ee00b42ee83f30a8615bc134826d046a045c09080ea822f19cc20b815b02e2047408b86230d6a0ecc15c841082d707b40f88a1b00ca1be448386e6827311d4297810b04f20a1420b86a50ce6053c09c84b508ea14bc20b86a502161a9c14688c7124e048c0b58673029e09e42c9416b8a5e1a94339814f02cb03ec0b2416988ea14bc35388c70d4a191420b8673029e042c13c8285054e113c1f88961030a04e425a892702460a34425859304c607b411c8165821e0a5a0b1c2a7089e06141314139887e0b42085c41708ea14bc3528673029e1a9c4638431085a0484092812302d605bc25a84bd0216164c09c4143878a0d4a075c16301d61bac0a181ed125903ae47b870b0e3201fc54e81ed01d504e6086810f01f6041c29786a50ce6053c357861f0d4e20e4358883d0b5e0a5c23f801b054e0b04207811f04e207b409c8a1b02c7019437c89b30dcd050e38185790e0d04e61a9833b08d1047e0c381828227027423f85b30bb5042e23a852f0d5e187c13d82790576103c23a852f0d4e231c20b82790862048441c810713fa1c444d98798821312f425a883908ea0a244fe835081c70e140e840d981a20f94132409f813e22343c5409f8aba158405c870f0efa1b441038017005e01ec06c84b908e204243a481b7068a0d8c1b382810a5e1a9435386ad0bee21e4463864f086610b420a84fb082e) (q (ReplayFast.packedGroup 6 0xf4133801880bb161c01e403185021ab432786af0c3e210c0e44019803200c201ec70f00ae1c7c0318727017e047c392805d011600f423386ad0c9e0a44249872281171c3c045810d0dcd022e02b871f007a047c392870f017e0054016871309c21c62031c11f0e4a015c38f803d082e119c00a871900ba1a9c4638187017e015c38f84b90141017608f872500ae1c7c4ed803c80af00544468718808b01ec08b403d802a1c6443b821b0e1e005438c80570e460f6438680450e160ec421c813b025a13c402c80ef080a00f41d483ab060e0ddc161404583721c7c00a8719023e1c940f6822f036e14cc352884b03b2020c02e84750e2617c4022805f8682101a02ec0150e320f6402e811f0e4a07b411781b70a661a9442581d7025e108401e805f00fe0d1413a83630e360e7c06a82b102b61c9a02fc6e7021a124a02bc05f0e3e015c387811f0e4a005438c8877040e183c10d84b903421c34031870b087204ec116808b0c12295c23e8162811704b407780150e321c3c08f87250cda21cc06285330a9607c41308163032a0dea031c26f058d017e387811f0e4a005438c8877040e04ac307890501a20684386831501361c2a02bc0150e32047c392846308e211dc38f829b0e25009623888c71072251c53d89d6802b005402b870b004a017c20f870e80bf009403087830dcd017608f872508020f8c39380f50e35015e01281f70286009400a870f042a154408f8725153a022c431805f00ba094c0758727028203d41f1871a804b00541a6811f0e4a00944f68061015a1b9c393840100ae07b40314057804a0d344f680ad0e4e183c386811f0e4a14cc358883d00ae1c2c17180a080af009402b89ec80df151c33e4025804a1c3c069870d004a1c3c2be801500de1c2c094801880df1c9c00a811f0e4a03d438d83e30a8a03dc00c853306ae0f4c10e4063827e1c2a012c06110261b9a00ac0150e1e0184373802500c6039408a4063802a1c3c03081f7024d009601280150e1e036c030822f0271009600a870f023e1c9406d81ed0a661ac441e86a510960184138802503ae06dc09c4025802a1c3c03086e7032e042c087802509de047c39280db03da14cc07d86a7118e1b24097813302ca115c037814708be121c38981a90e3d009600a870f023e1c9408580db03da14cc35388390d6220f4352884b0222018437386c90e4611ac0548145045e06dc17182c703ae07640cb812f004a02f40bf83c3030a018a0a2c70d002a1c3c0a1c061024d04e6386812784360622085c0150e1e0d34056848d0e4d036e38580150e1e015e03086e7069a02b402b872680df171408f87250a661a9c4638839002a1c3c0308711024204ac38f88b9119a042c149806f08f5005600a826713da22a200ac01501a7161c3914015802a006438640158e3e15f4393811f0e4a119c242852f0d4a19cc4d7812f0d5e187c35388c709de099c38886c901a61c2c07b8001007e0adc14488db10a20c8c198812109720b0406d8014806300c443b411f8b0614b4387808f0aee1c9a08ec11d0fc1044e1498112823b057c3c540d9817a071204fc161013d005e06c8016822f2aac00b406b80d6005a08ac8e1002d03ce1cc801681d705844e640c382c2030a072c16109d5036e0d780168193132400b40bd824e005a05cc34507be071c1b18305025605c205bc0bd019202dc05c81010e45032624280bc80b7016c09640bd8f1e02e408a80bd0fca1e3c056895c817b036c381878f017203fc39140b991ee1c0c543878f00c208a443b87e4816f20cc381408b842e005a03cc5e9135d018e0a2814700460cc2029c0650e91001e19d83f30a860b4c0b4852f09b21a9435386af10f219fc41c866301be045c23d81431526142c12c860d0ba2001c0648841032202da027c4d508d605a2026c5411405011637380890e35006e00d88ab0dfd006e03c857d0e0e161c2c187030e0a011400d404b8a1204e2022c2b708e2024436380b10dde013426a84170096072c02285290df625fc1fa818b0d4a1ab4339887903fa193c0e680e5023a047c126404d81621bbc2b28091009a1bac05e83e30272059c37682150896085c54e838100ba2732026c3b10089012e23880910dd6000413386c70de2267c01fc41709aa1a94356867310f2193c49e84d701d60aa402986190c2a179c23684f309ea0ca40d3401b88e2024437582670de21bcc19182830d4a1ab433988790c9e006c26a841714ea03ac27b84d7096212e425b82d50bc6013c0d3401b8de6024437582830d5a193c35786630c3e0c8c238800104ce1b1c378803f0496092400d83f3078e104437383c50171006e191804b09a615a400d8af7011500fe04886eb05061ab432786af0cc6187c35388c70d4a21e4191847100021bc401f804d09f61504025856700360aec21680f30559006e1428289051a0b5416b86130b5e1954156806300360afa025c4f309ee11b430a85b1055a0aec15f828d0096006a026c6eb01220a0c3528879007e1ab432786af0c3e0c8c23880010de215bc2b683f909b205b415d82c1055a170c079804c82db0a244684167830601e437580910d8e1bc445286f902ce161c3814167848612e4238818d02ce14bc1e5828f063e1a9c46385b902da10ca0b3c243097211c40c6852f07960a3c18f86a50d4e17dc46385b90232) (ReplayFast.packedGroup 6 0x13bc03a852f0d6216a403c869d006501e636381ef15a226ea032c833007f001401c8001039600b400c84ef00ea007c296877d0da21dfc3c3807901da013c17a86a5007e00d415780e500be00cc080802f00c901e640989ed00fe025203bc6b3061228fc1e3822d022209da00ec019000a13bc01c80750646007c25c89290d5a193c27984d30d4e014c003804302460494234400f871a0d2412a400980720064002801f12fe1ab432786a7118e1ac42d486a50ce6212c27780750972135420b89590012135c27a84f3085a048c0d182ed06560c3c00e86310496003a019c039003e006425c84ef00ea001429786a7118e054400386ad0c9e035c02186a510f20eb44e2830112a200cc206405982a6055c22a4039800a00e404785830081004600f8019000a090c03c801100ed00e60028059011e0104272803880ef007c00c8465082e06dc00285450972242403c82410d7a1b04098862d0c72044a01ec423007a0e9c0c980fa80b30014047803b0081014e14489a70a5d00de08180e4803302dc24980b70b0e0064002802d00ee039404f88768033161c0468101000a03b44098005069a00dc03b808d005e081c002834d006e007c3be86d100321dfc247802300a602543c380010e920ec402c4053800a0d3401b801f0efa1b4400c877f079a119c29786a50d4e1abc2fb886b118e010c33180a105020a4c04980a906320464521805280330f3449480190d4d017e43c884b04860c9c48880bf00bd01de05b8005011e161c11e4043879612f403b400581ce034c00f8183011a010c041877f0136027402084b90efa1b4414186a71072231c002807c8107010c046818301a6007c04d8083013b0404377408380fe010423884b900ce01f6072809f1025019e01182b700820f3429786a50d621a9c32285df1072139c14082cb0f0e264c0338813040e165c033807d010501fe08086ef0082105c23884b90efa1b4404e80e500fe0e7c1a28365050210b446386a7133d027623884b9079a267c4ac86a50d4e048409186731072139c089894d06a9020e08280cf014e05d40b9808302f2049a021c0430119026e05580b681270b3c07882c880cb0484032401d803a028a03ec0dd07ee247203bc28f09cd01d600f8471016d01ce3538839118e0012032c077037d011603e80ae8083047c3c8403d894a128c211401f803e1e2c242803d0082040437f4041803e20cc3c5403d803e1e2c01dc0771101007e00f8803011e02f200fc26700ca047400f87830ee5007e01e8045003e1d640f6822f11b2032a00fc26700ca026c08e80eb11060194133811d013603dc01d801f0081019601e806501fe1bfa032c87b00fe00f41a2811b06c500f6133803d002a070a022c26701b2025c039811c807b01f401e811c80570c6c015402d806e023c133802d03e221dc076807f068a01141cf8108808b00dc43b8015043605fc022810707bd0116047803704ce07c4076807f068a0c741b3836305020e6c0228065012604b403a809d11d61de2022c08f03da14b40d887470eaa1d643558928805b00b40748036805b00b406d808f008a032c3048873020e124c1748536808b05fc02280368197083c08382710926068405b402d806e03a411a823b01b600b407f82f0805b08d4116808f030610e4443818f0ece1dcc0168531092603fc35280b701960df2084c56106c5036e06d8037020e03a600a803d0385036e0e98036816302c400bc061002d013e06d86ef0dd607b43824035870e00d2015c4bd079e00ac14282fa8073088c40c40298396047c3c884710a5e1ab4327887913a619cc2a2877d0da21354484804f135e08b4074813503ca176c2ec852900721e1c1fd846d0052068c27a40f187260ad202fc3ef0106109a01ac34100be00d423080f107220422060c10f0181049e19c849b06e1047e093811f13d9049e0e18077023f122c080814a822f040400a40c181821a8a08ac2a5055e208c3c3401584520052088c221002901de03b801480fb01f400a410f87d60052086c5650811042e2b28260821315941eb40fb8aca13b201dc25d007503de12f803a81eb100401d40eb8a4600ea013c20d004d01c61b480708013105c004400f801e0ffa04fc34d013d038625380e481b7038406d4037806e005a072c0170f09036e3a481f503de1e4206ac493016d0216042813681a7123401d40bd8aee00ea055c5790075005e00b808d91f6005200bc017008700ec083848c802f005c3b68043002e1db410d84d1017a124c0c180b7011a02ac10788f9002902f600b876d12f6041c00a408d802e1db404781f10f0602c2021c93f0fc1005e00b820904160b8200bc017021a023200bc017008621640484017811e244c11a80170fc212540c14017811e244c11a80bd0d8a20f407f8a57002a068400b40bd811e07c42498267122608d42a2856d1392133c07983d306ae06640d0805d04e21814425841312220f8c05e408d811a02c2003c3c5000d031e0f782f502ee1a92060c3dd002902fe28685130a8a05ba05ec7dd01121d4a056c243018d02a60aa815908d1006641c88c700310286368877d082e119c09e842d024a0f2204dc78b006e1f82045c289051e0a4c060408180d20ef2031c14f0f0d01763a4875300aa1d7202bc08f0f2100f60408014803304240024015802a1c6402e872300ae)))) (q (q (ReplayFast.packedGroup 5 0x46356864f0d4e231c35286730032001401c84ef00ea007c25c815c8017001401c801f003213bc03a8007005a12e429786a7118e20e4368877d00a6002c4ec8121002a20d2007c6d10efa0adc40989ed006e002e039852e8013001401686d10efa001c00e80e510ee006400284ef007201d40038323003e12e449486ad0c9e13cc269816b01ae1abc33186a510f217dc01686d10efa27b4017802b078e08ac359827e800f002400384848013001c002802d0efe00243a4800b000a00b401c801909de007c4bf86a50d4e1914463800f087204b41dd813b076203bc0088787109201c454e83ab032a042a008c3bb074e10941c0819501f5003e3398005005a0064277803900ea007c25c84d5156205f4091869d005200ba004c005005a1dfc00380090017074c0724009803e00e400c800509de01d429681cb0016013c29886ad0c9e1a943228007012200b43bf86d10efa12e400483bb022a003c3c380510112031c1fe8569130a092427a81a30935003e01c8019000a13bc03a85310d4a00b41c683e300be00bc007812106fe071a007c6a7118e1a9443c8019000a00e42778075003e12e421783ad082a003a005c005005a1dfc00383a50016136c072400b800a00b4409802f048606dc2a282070efe008c00383a5008a1b443be8019007213bc03a801f069a00441dd80950f0e0ce4460852f054a1a9435886a70bee191443c806f1072283c54d8181004e298c11280b509122484045812500da01240054007806600d400c8039003e12e40038013118a220409089590931004e11189ea800f0064002803909de01d400f852f0d4a19cc00380130d9a1b4c49e8020800f007c00c84b9007213bc03a8223102614bc35388c7000e006c375804b0a1a23140908472800f00ec01c801909de01d400f84b9000a14bc35388c702a2001c356864f01ae010c41c86a510f225c403484fd0a022a6406f842f0526252c091846900b218aa01ac033000a00b400c803909de01d400f877f0e9200d4076803f01ca2abc43b403f8032007c25c84ef007201d4002852f0d5a193c06b86a510f219cc32286a7005a1b443be8007008600fc3c383f5010e2bba01fc005005a1df400c801f06d214a427f822d009a09ac30a82a9127a0f4201ac4b902f6204c07289ed00fe019a019c065007e088c0028039000200cc01a88770fb900d6111803510ee1b5a01ac2230d3a00d203cc4d9033500d600c8039003e12e44ac8019000a00e42778075003e12e41f1801b05ea07bc35286a70d5a212c43c80f9118e193c21780d7082a106c22580790ece00d43b6407993ea274c0424033807e019411180390032) (q (ReplayFast.packedGroup 4 0x286c0048023003602dc006802700220a040128013001e00dc00a802d01ca14cc35886a7107a20e4002806105c6204c3768875038e0cdc50b400580460d2c3514001803200240728023004e006c00680250022017405b800100aa1e1c1f180310efe11dc0028282804b0034012403180460eec01e4005864600c4002403b80d6001201cc0c9000900de0798004806b02640024033836a0012016c0d1000900ae023800480530864002402787a60012012c0cd0009008e1ab800480430c44002401f909e001200ec8650009006e55a8004803322ac002401389820012008c43d0009003e2638004801b04ac002400b90b20012004c88d0009001e0478040800b060c00484850012001c00c803909de01d400f892906461abc30f800d114a00e400f80190972001c49486a70446009400880e1000a016c0094005803e006425c832309de00e403a800512521ab432784f9032e13cc269802101ae1a9c46381510d5e198c30f86a510f2004400080f912ea01da004c019007213bc03a801f097214bc35388c70016039400480c50aba21da004c0050072007c00c84ef00ea001c01680090972003c048852f0016039435282b70a5a1d24027801b00f60072010c019000a00e4277807500f2007a00ec3df0ec60d8401780b88037212c05680e30f0d) (ReplayFast.packedGroup 3 0x2ea000c0010a5a001400380bc800b160c000c001076204ec424801e8003000406980050002121402b40058046009400280f5005a0d2c01a40058012000400c80e501aa0154002802f040e124c02e80250026000c01a800d004e00b40078857009d003e01185330d4a17dc43c80a50a1a02ca002c00100320024249805d01aa039402a80270046204c027809105ea1a9442580050ec6029405683e300c500160128035018600da000c00501ea00b40008023004a0d2c00e40058002006402b400180320004005804e8003006400080f5000a00340108281001203941e685330d4e20e41a983370065001600c800101ea))) (q (ReplayFast.packedGroup 2 0x1a9435386ad10e621e441c864f000a24143b1808113a62424123814901fa0c22001c01901da000c04b80168007000400c8007001e1e3c046852d01da00240728069133e1a9c41c802d007205fc2b1810d0786000c1ad82810075003e27780d50032002405880ed0052040400c802d002a0304015400585de) (q (ReplayFast.packedGroup 1 0x5c0a6400180320004377800d0382045c2c64001803203b404680ff00320004003800f0f1e11ac26a86d10efa03b40468003001a00240728069133e) (ReplayFast.packedGroup 0 0x580090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478341 : (runProg 6 (evenMask 217) (s2478341,get4 s2478341 0) p2478341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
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
  intro h16 h44 h58 h59 h62 h64 h73 h84 h90 h92 h122 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2478341 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4154,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1495 u89 89),Z2406,Z3610⟩,⟨(R u90 Z485 90),Z1712,(R u84 Z2680 84),Z3810⟩,⟨(R u16 Z771 16),(R u101 Z1937 101),(R u57 Z2926 57),Z3955⟩,⟨(R u7 Z1145 7),Z2221,(R u128 (R u126 Z3302 126) 128),Z4068⟩⟩,⟨⟨(R u84 Z186 84),(R u90 Z1538 90),(R u121 Z2516 121),Z3661⟩,⟨(R u16 Z547 16),(R (R Z1761 u66 66) u97 97),Z2722,Z3840⟩,⟨Z864,Z2026,(R u121 Z3037 121),Z3975⟩,⟨Z1197,Z2265,Z3331,Z4093⟩⟩,⟨⟨(R u71 Z332 71),Z1565,(R Z2593 u122 122),Z3712⟩,⟨(R u73 Z637 73),(R Z1844 u44 44),(R u126 Z2784 126),Z3884⟩,⟨(R u84 Z1006 84),(R u121 Z2093 121),(R u57 Z3116 57),Z4013⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2325,Z3388,Z4116⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z1603,Z2646,Z3760⟩,⟨(R u16 (R u7 Z714 7) 16),(R u101 Z1892 101),Z2830,Z3931⟩,⟨Z1076,(R Z2164 u122 122),(R u128 (R u126 Z3200 126) 128),Z4049⟩,⟨Z1384,(R u126 Z2369 126),Z3545,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4159,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1502,Z2432,Z3616⟩,⟨Z503,Z1726,(R u84 Z2688 84),Z3824⟩,⟨(R u16 Z775 16),(R u37 (R u7 Z1962 7) 37),(R u121 Z2935 121),Z3961⟩,⟨(R u71 Z1161 71),Z2252,(R u128 (R u126 Z3306 126) 128),Z4072⟩⟩,⟨⟨Z264,(R u126 (R u90 Z1545 90) 126),Z2541,Z3670⟩,⟨(R (R Z595 u80 80) u92 92),Z1787,(R u101 Z2738 101),Z3860⟩,⟨(R u84 Z903 84),Z2031,(R u121 Z3041 121),Z4000⟩,⟨(R Z1205 u20 20),Z2269,Z3339,Z4103⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z1571,Z2601,Z3719⟩,⟨(R u16 Z653 16),Z1867,(R u126 Z2797 126),Z3897⟩,⟨(R u84 Z1019 84),(R u121 (R u73 Z2106 73) 121),(R u57 Z3124 57),Z4035⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),Z2336,Z3424,Z4120⟩⟩,⟨⟨Z453,(R u16 Z1609 16),Z2650,Z3775⟩,⟨(R u7 Z725 7),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2839,Z3941⟩,⟨Z1083,Z2170,Z3231,Z4054⟩,⟨(R (R Z1391 u89 89) u92 92),(R u126 Z2374 126),Z3572,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4166,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1523 u26 26) u62 62),(R (R Z2456 u44 44) u64 64),Z3633⟩,⟨(R u73 Z520 73),Z1730,(R u84 Z2693 84),Z3828⟩,⟨(R u16 Z779 16),(R u101 (R u71 Z1988 71) 101),(R u121 Z2940 121),Z3966⟩,⟨(R u71 Z1171 71),Z2257,Z3318,Z4076⟩⟩,⟨⟨(R u7 Z306 7),Z1555,(R Z2565 u58 58),Z3690⟩,⟨Z599,(R (R Z1813 u67 67) u97 97),Z2754,Z3864⟩,⟨Z932,Z2036,(R (R (R Z3074 u58 58) u59 59) u64 64),Z4005⟩,⟨(R u84 Z1225 84),(R u37 Z2278 37),Z3353,Z4107⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z1581,(R Z2616 u59 59),Z3742⟩,⟨(R u16 Z664 16),(R u37 Z1873 37),Z2807,Z3909⟩,⟨Z1025,Z2126,(R u126 (R u121 Z3138 121) 126),Z4040⟩,⟨Z1349,Z2347,Z3443,Z4124⟩⟩,⟨⟨(R u73 Z467 73),(R Z1628 u64 64),Z2658,Z3782⟩,⟨(R u71 Z749 71),(R u37 Z1908 37),Z2862,Z3946⟩,⟨Z1097,(R (R Z2194 u44 44) u59 59),(R (R Z3236 u59 59) u64 64),Z4058⟩,⟨Z1413,Z2383,Z3578,Z4144⟩⟩⟩,⟨⟨⟨Z159,(R u90 Z1532 90),(R u57 Z2493 57),Z3651⟩,⟨Z529,Z1750,(R u37 Z2710 37),Z3833⟩,⟨(R u1 Z825 1),Z2011,(R u121 Z3027 121),Z3971⟩,⟨Z1184,Z2261,Z3323,Z4085⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1559,(R Z2588 u122 122),Z3704⟩,⟨(R u73 Z626 73),Z1819,Z2766,Z3880⟩,⟨(R u84 Z948 84),(R u57 Z2067 57),(R u128 Z3083 128),Z4009⟩,⟨(R u57 Z1250 57),(R u37 Z2290 37),Z3382,Z4111⟩⟩,⟨⟨(R u71 Z370 71),Z1590,Z2642,Z3756⟩,⟨(R Z704 u80 80),(R u37 Z1885 37),Z2815,Z3923⟩,⟨Z1032,(R Z2142 u58 58),(R u121 Z3149 121),Z4044⟩,⟨(R Z1364 u59 59),Z2359,Z3501,Z4130⟩⟩,⟨⟨(R u73 Z473 73),(R u37 (R u1 Z1666 1) 37),Z2675,Z3789⟩,⟨(R u16 Z765 16),(R u37 Z1914 37),(R Z2885 u64 64),Z3951⟩,⟨(R u7 Z1132 7),Z2217,(R u128 (R u126 Z3292 126) 128),Z4062⟩,⟨Z1469,Z2392,Z3591,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4155,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R Z1496 u89 89),Z2408,Z3613⟩,⟨Z493,Z1723,(R u84 Z2682 84),Z3820⟩,⟨(R u16 Z772 16),(R u101 Z1938 101),(R u57 Z2927 57),Z3956⟩,⟨(R u7 Z1146 7),Z2222,(R u128 (R u126 Z3303 126) 128),Z4069⟩⟩,⟨⟨(R u84 Z187 84),(R u126 (R u90 Z1539 90) 126),(R u121 Z2519 121),Z3663⟩,⟨(R Z570 u44 44),(R (R Z1763 u66 66) u97 97),(R u101 Z2729 101),Z3854⟩,⟨Z871,Z2028,(R u121 Z3038 121),Z3976⟩,⟨Z1198,Z2266,Z3333,Z4095⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1566,Z2594,Z3713⟩,⟨(R u73 Z644 73),Z1853,(R u126 Z2788 126),Z3885⟩,⟨(R u84 Z1012 84),(R u121 Z2096 121),(R u57 Z3117 57),Z4014⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2329,Z3390,Z4117⟩⟩,⟨⟨(R u73 (R u65 Z431 65) 73),Z1604,Z2647,Z3762⟩,⟨(R u7 Z720 7),(R u101 Z1895 101),Z2832,Z3933⟩,⟨Z1077,(R Z2166 u122 122),(R u126 (R Z3209 u122 122) 126),Z4050⟩,⟨(R (R Z1388 u89 89) u92 92),Z2370,Z3546,Z4135⟩⟩⟩,⟨⟨⟨⟨Z61,Z4161,Z61,Z61⟩,Z1503,Z2435,Z3619⟩,⟨Z512,Z1727,(R u84 Z2689 84),Z3825⟩,⟨(R u16 Z776 16),(R u37 (R u7 Z1971 7) 37),(R u121 Z2936 121),Z3963⟩,⟨(R u71 Z1163 71),Z2253,(R u128 Z3307 128),Z4073⟩⟩,⟨⟨Z267,(R u126 Z1546 126),Z2544,Z3672⟩,⟨(R Z596 u92 92),Z1788,(R u101 Z2742 101),Z3861⟩,⟨(R u90 (R u84 Z905 84) 90),Z2033,Z3050,Z4001⟩,⟨(R u84 Z1213 84),Z2270,Z3341,Z4104⟩⟩,⟨⟨(R u7 Z340 7),Z1572,Z2607,Z3721⟩,⟨(R u16 Z656 16),Z1868,(R u126 Z2799 126),Z3901⟩,⟨(R (R u84 Z1020 84) u92 92),(R u121 (R u73 Z2109 73) 121),(R u126 (R u121 Z3132 121) 126),Z4036⟩,⟨Z1341,Z2340,Z3425,Z4121⟩⟩,⟨⟨Z455,(R u16 Z1612 16),Z2652,Z3776⟩,⟨(R u71 Z745 71),Z1905,Z2843,Z3943⟩,⟨Z1089,Z2188,(R (R Z3232 u59 59) u64 64),Z4055⟩,⟨Z1400,(R u126 Z2375 126),Z3574,Z4140⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u90 Z1527 90),(R Z2483 u80 80),Z3644⟩,⟨(R u73 Z522 73),Z1732,Z2694,Z3829⟩,⟨(R u16 Z780 16),(R u101 (R u71 Z1997 71) 101),(R u121 Z2942 121),Z3968⟩,⟨(R u71 Z1174 71),Z2258,Z3319,Z4078⟩⟩,⟨⟨(R u7 Z314 7),Z1556,(R Z2567 u58 58),Z3696⟩,⟨Z602,(R (R Z1814 u67 67) u97 97),Z2757,Z3866⟩,⟨Z935,Z2055,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4006⟩,⟨(R u84 Z1227 84),(R u37 Z2281 37),Z3357,Z4108⟩⟩,⟨⟨(R u7 Z344 7),Z1583,(R Z2618 u59 59),Z3743⟩,⟨(R u16 Z665 16),(R u37 Z1875 37),Z2808,Z3915⟩,⟨Z1027,(R (R Z2138 u44 44) u58 58),(R u121 Z3142 121),Z4041⟩,⟨Z1353,(R Z2353 u62 62),Z3469,Z4125⟩⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z1634,Z2659,Z3784⟩,⟨(R u16 Z761 16),(R u37 Z1910 37),(R Z2880 u64 64),Z3948⟩,⟨Z1101,(R (R Z2195 u44 44) u59 59),(R u128 Z3246 128),Z4059⟩,⟨(R (R Z1418 u20 20) u26 26),Z2385,Z3582,Z4146⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u126 (R u90 Z1533 90) 126),(R u57 Z2497 57),Z3652⟩,⟨(R u73 Z531 73),Z1752,(R u37 Z2712 37),Z3835⟩,⟨(R u1 Z827 1),Z2022,(R u121 Z3028 121),Z3972⟩,⟨Z1186,Z2262,Z3324,Z4087⟩⟩,⟨⟨(R u71 Z321 71),Z1560,(R Z2589 u122 122),Z3707⟩,⟨(R u73 Z631 73),(R Z1839 u44 44),Z2769,Z3881⟩,⟨(R u84 Z952 84),(R u57 Z2070 57),(R u128 Z3084 128),Z4010⟩,⟨(R u57 Z1253 57),(R u37 Z2291 37),Z3384,Z4113⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z1592,Z2643,Z3757⟩,⟨(R u16 (R u7 Z707 7) 16),(R u37 (R Z1888 u5 5) 37),Z2817,Z3925⟩,⟨(R Z1049 u5 5),(R (R Z2143 u44 44) u58 58),(R u121 Z3150 121),Z4045⟩,⟨(R Z1365 u59 59),(R u126 Z2361 126),Z3505,Z4131⟩⟩,⟨⟨(R u90 (R u73 Z476 73) 90),(R u37 (R u1 Z1672 1) 37),Z2676,Z3791⟩,⟨(R u16 Z768 16),Z1931,(R u57 Z2923 57),Z3952⟩,⟨(R u7 Z1135 7),Z2218,(R u128 (R u126 Z3293 126) 128),Z4064⟩,⟨Z1470,Z2394,Z3596,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z43 1),Z4157,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1498 u89 89),Z2420,Z3614⟩,⟨Z499,Z1724,(R u84 Z2683 84),Z3821⟩,⟨(R u16 Z773 16),(R u101 Z1939 101),(R u57 Z2928 57),Z3957⟩,⟨(R u7 Z1148 7),Z2250,(R u128 (R u126 Z3304 126) 128),Z4070⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R u90 Z1543 90),(R u121 Z2525 121),Z3665⟩,⟨Z587,Z1765,(R u101 Z2732 101),Z3858⟩,⟨Z883,Z2029,(R u121 Z3039 121),Z3977⟩,⟨Z1202,Z2267,Z3337,Z4097⟩⟩,⟨⟨Z334,Z1568,Z2597,Z3716⟩,⟨(R Z649 u69 69),Z1859,(R u126 Z2790 126),Z3886⟩,⟨(R (R u84 Z1017 84) u92 92),(R u121 (R u73 Z2100 73) 121),(R u57 Z3118 57),Z4016⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2330,Z3413,Z4118⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z1605,Z2648,Z3763⟩,⟨(R u7 Z722 7),(R u101 Z1896 101),Z2833,Z3937⟩,⟨Z1079,(R Z2167 u122 122),Z3211,Z4051⟩,⟨(R (R Z1389 u89 89) u92 92),(R u126 Z2371 126),Z3548,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4162,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1508,(R u16 Z2439 16),Z3620⟩,⟨(R Z514 u9 9),Z1728,(R u84 Z2691 84),Z3826⟩,⟨(R u16 Z777 16),(R u37 (R u7 Z1973 7) 37),(R u121 Z2937 121),Z3964⟩,⟨(R u71 Z1167 71),Z2254,(R u128 Z3309 128),Z4074⟩⟩,⟨⟨(R Z269 u5 5),Z1553,(R Z2562 u58 58),Z3675⟩,⟨(R (R Z597 u80 80) u92 92),Z1791,(R u101 Z2745 101),Z3862⟩,⟨(R u90 Z908 90),Z2034,Z3052,Z4002⟩,⟨(R u84 Z1215 84),Z2271,Z3351,Z4105⟩⟩,⟨⟨(R u7 Z341 7),Z1574,Z2613,Z3722⟩,⟨Z659,Z1869,Z2802,Z3905⟩,⟨(R (R u84 Z1021 84) u92 92),Z2117,(R u126 (R u121 Z3136 121) 126),Z4038⟩,⟨Z1344,Z2342,Z3427,Z4122⟩⟩,⟨⟨Z458,(R u16 Z1614 16),Z2653,Z3778⟩,⟨(R u71 Z746 71),(R u37 Z1906 37),Z2856,Z3944⟩,⟨Z1093,(R (R Z2191 u44 44) u59 59),(R (R Z3233 u59 59) u64 64),Z4056⟩,⟨Z1401,Z2377,Z3575,Z4141⟩⟩⟩,⟨⟨⟨Z141,(R u126 Z1530 126),Z2488,Z3645⟩,⟨(R u73 Z523 73),Z1735,Z2700,Z3830⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1999 71) 101),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z3969⟩,⟨(R u71 Z1175 71),Z2259,Z3321,Z4079⟩⟩,⟨⟨(R u7 Z315 7),Z1557,Z2573,Z3699⟩,⟨Z609,(R (R Z1817 u67 67) u97 97),Z2760,Z3868⟩,⟨(R Z938 u20 20),Z2061,(R (R (R Z3076 u44 44) u58 58) u59 59),Z4007⟩,⟨Z1232,(R u37 Z2284 37),Z3359,Z4109⟩⟩,⟨⟨(R u71 Z366 71),Z1584,(R Z2619 u59 59),Z3746⟩,⟨(R u16 Z668 16),(R u37 Z1879 37),Z2811,Z3918⟩,⟨Z1028,(R (R Z2140 u44 44) u58 58),(R u121 Z3143 121),Z4042⟩,⟨Z1358,(R Z2354 u62 62),Z3472,Z4126⟩⟩,⟨⟨(R u73 Z470 73),(R u128 Z1636 128),Z2661,Z3786⟩,⟨(R u16 Z762 16),(R u37 Z1911 37),(R Z2881 u64 64),Z3949⟩,⟨Z1102,Z2202,Z3263,Z4060⟩,⟨(R (R Z1420 u20 20) u26 26),Z2388,Z3585,Z4147⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u126 Z1536 126),(R u57 Z2499 57),Z3656⟩,⟨(R u73 Z535 73),Z1755,(R u37 Z2714 37),Z3837⟩,⟨(R u1 Z828 1),Z2023,(R u121 Z3029 121),Z3973⟩,⟨Z1191,Z2263,Z3327,Z4089⟩⟩,⟨⟨(R u71 Z322 71),Z1562,(R Z2591 u122 122),Z3708⟩,⟨(R u73 Z632 73),(R Z1842 u44 44),Z2772,Z3882⟩,⟨(R (R Z969 u67 67) u81 81),(R u57 Z2076 57),(R (R Z3102 u92 92) u122 122),Z4011⟩,⟨(R u90 Z1331 90),Z2299,Z3385,Z4114⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z1597,Z2644,Z3758⟩,⟨(R u16 (R u7 Z710 7) 16),(R u101 Z1889 101),Z2824,Z3927⟩,⟨Z1058,Z2144,(R u128 (R u126 Z3188 126) 128),Z4046⟩,⟨(R Z1366 u59 59),(R u126 Z2365 126),Z3519,Z4132⟩⟩,⟨⟨(R u90 Z478 90),(R u37 (R u1 Z1677 1) 37),(R u84 Z2677 84),Z3803⟩,⟨(R u16 Z769 16),(R u101 Z1932 101),(R u57 Z2924 57),Z3953⟩,⟨(R u7 Z1137 7),Z2219,(R u128 (R u126 Z3294 126) 128),Z4065⟩,⟨Z1472,Z2401,Z3599,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z44 1),Z4158,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1500,Z2430,Z3615⟩,⟨Z500,Z1725,(R u84 Z2686 84),Z3823⟩,⟨(R u16 Z774 16),Z1958,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3959⟩,⟨(R u7 Z1149 7),Z2251,(R u128 (R u126 Z3305 126) 128),Z4071⟩⟩,⟨⟨Z261,(R u126 (R u90 Z1544 90) 126),(R (R Z2537 u81 81) u97 97),Z3666⟩,⟨(R (R Z593 u80 80) u92 92),Z1773,(R u101 Z2736 101),Z3859⟩,⟨(R u90 (R u84 Z901 84) 90),Z2030,(R u121 Z3040 121),Z3979⟩,⟨(R Z1203 u20 20),Z2268,Z3338,Z4101⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z1569,Z2600,Z3718⟩,⟨Z652,Z1864,(R u126 Z2796 126),Z3895⟩,⟨(R (R u84 Z1018 84) u92 92),(R u121 Z2102 121),(R u57 Z3123 57),Z4034⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2333,Z3415,Z4119⟩⟩,⟨⟨Z440,Z1606,Z2649,Z3767⟩,⟨(R u7 Z723 7),(R u101 Z1901 101),Z2837,Z3939⟩,⟨Z1082,(R Z2168 u122 122),Z3225,Z4053⟩,⟨(R (R Z1390 u89 89) u92 92),(R u126 Z2372 126),Z3551,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4164,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1514,(R u16 Z2450 16),Z3632⟩,⟨(R Z515 u9 9),Z1729,(R u84 Z2692 84),Z3827⟩,⟨(R u16 Z778 16),(R u37 (R u7 Z1974 7) 37),(R u121 Z2939 121),Z3965⟩,⟨(R u71 Z1169 71),Z2256,(R u128 Z3315 128),Z4075⟩⟩,⟨⟨(R u7 Z304 7),Z1554,(R Z2563 u58 58),Z3689⟩,⟨(R (R Z598 u80 80) u92 92),Z1799,Z2753,Z3863⟩,⟨Z917,Z2035,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4003⟩,⟨(R u84 Z1219 84),Z2274,Z3352,Z4106⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z1580,(R Z2615 u59 59),Z3733⟩,⟨(R u16 Z663 16),Z1870,Z2806,Z3907⟩,⟨(R (R u84 Z1022 84) u92 92),Z2122,(R u126 (R u121 Z3137 121) 126),Z4039⟩,⟨Z1347,Z2344,Z3439,Z4123⟩⟩,⟨⟨(R (R Z461 u9 9) u26 26),(R u16 Z1620 16),Z2655,Z3780⟩,⟨(R u71 Z748 71),(R u37 Z1907 37),Z2859,Z3945⟩,⟨Z1094,(R (R Z2193 u44 44) u59 59),(R (R Z3234 u59 59) u64 64),Z4057⟩,⟨Z1404,Z2382,Z3577,Z4142⟩⟩⟩,⟨⟨⟨Z156,(R u90 Z1531 90),(R u57 Z2490 57),Z3647⟩,⟨Z525,Z1749,(R u37 Z2703 37),Z3832⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z2000 71) 101),(R u121 Z3026 121),Z3970⟩,⟨Z1182,Z2260,Z3322,Z4082⟩⟩,⟨⟨(R u7 Z316 7),Z1558,Z2579,Z3703⟩,⟨(R (R Z620 u5 5) u9 9),Z1818,Z2765,Z3875⟩,⟨(R Z940 u20 20),Z2064,(R (R (R Z3078 u44 44) u58 58) u64 64),Z4008⟩,⟨(R u57 Z1248 57),(R u37 Z2287 37),Z3372,Z4110⟩⟩,⟨⟨(R u71 Z367 71),Z1585,Z2641,Z3754⟩,⟨(R Z701 u80 80),(R u37 Z1880 37),Z2813,Z3921⟩,⟨Z1030,(R (R Z2141 u44 44) u58 58),(R u121 Z3144 121),Z4043⟩,⟨(R Z1363 u59 59),(R u126 Z2358 126),Z3500,Z4127⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),(R (R Z1653 u80 80) u92 92),Z2664,Z3787⟩,⟨(R u16 Z764 16),(R u37 Z1913 37),(R Z2884 u64 64),Z3950⟩,⟨Z1117,Z2205,(R u128 (R u126 Z3291 126) 128),Z4061⟩,⟨Z1447,Z2389,Z3589,Z4148⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R u90 Z1537 90),Z2511,Z3658⟩,⟨Z546,(R (R Z1760 u66 66) u97 97),(R u37 Z2716 37),Z3839⟩,⟨(R u1 Z830 1),Z2025,(R u121 Z3036 121),Z3974⟩,⟨Z1196,Z2264,Z3328,Z4091⟩⟩,⟨⟨(R u71 Z331 71),Z1563,(R Z2592 u122 122),Z3710⟩,⟨Z635,(R Z1843 u44 44),(R Z2778 u62 62),Z3883⟩,⟨(R u84 Z999 84),(R Z2086 u9 9),Z3105,Z4012⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),(R u101 Z2317 101),Z3386,Z4115⟩⟩,⟨⟨(R u73 (R u65 Z422 65) 73),Z1598,Z2645,Z3759⟩,⟨(R u16 (R u7 Z713 7) 16),(R u101 Z1891 101),Z2829,Z3929⟩,⟨(R (R Z1072 u69 69) u81 81),Z2158,(R u128 (R u126 Z3199 126) 128),Z4047⟩,⟨(R Z1367 u59 59),(R u126 Z2367 126),Z3534,Z4133⟩⟩,⟨⟨(R u90 Z482 90),(R u37 (R u1 Z1678 1) 37),Z2679,Z3805⟩,⟨(R u16 Z770 16),(R u101 Z1936 101),(R u57 Z2925 57),Z3954⟩,⟨(R u7 Z1139 7),Z2220,(R u128 (R u126 Z3301 126) 128),Z4067⟩,⟨Z1473,Z2404,Z3604,Z4153⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478341 ok2478341)
