import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2478313 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 116561118134336) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 3288703017) (lf 68725987057755) (lf 141304359002337)) (node (node (lf 1253525) (lf 139653278580836) (lf 1253525) (lf 1253525)) (lf 11732417495893935505438) (lf 9445746397716005191840) (lf 3457321)) (node (lf 1318945) (lf 128106595147913) (lf 15906726059) (lf 3375457)) (node (lf 10920688686960707141640) (lf 12544200348022960848916) (lf 16779067602) (lf 15435874311))) (node (node (node (lf 1188963496839159814) (lf 17046683715) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 797232803100295312) (lf 139103053766869) (lf 3252619)) (node (lf 31337759301653) (lf 17114325151) (lf 1603340847750594596) (lf 3277119)) (node (lf 106113677910169) (lf 1925325) (lf 68726792429613) (lf 3457383)) (node (lf 58827026571307) (lf 119311441649815) (lf 8523833435) (lf 126454038577176))) (node (node (node (lf 647185) (lf 15034081376) (lf 647185) (lf 647185)) (lf 1360022) (lf 69825498701855) (lf 3326221)) (node (lf 972865490711134344) (lf 141300197728433) (lf 13208400242012121219110) (lf 3227975)) (node (lf 1351717) (lf 15906611405) (lf 7449927727) (lf 3539313)) (node (lf 97318390292645) (lf 136903762043033) (lf 1711436586065690716) (lf 16644374568))) (node (node (node (lf 5436088337) (lf 138552693194836) (lf 5436088337) (lf 5436088337)) (lf 12953559227) (lf 53332689952801) (lf 3522841)) (node (lf 6375612447) (lf 125908377215173) (lf 128108608659657) (lf 3424597)) (node (lf 56627600613411) (lf 123709085556881) (lf 202317522141232) (lf 3408255)) (node (lf 91277957943850287122169894) (lf 8255152219) (lf 69826438225983) (lf 12482797626)))) (node (node (node (node (lf 1220749) (lf 126456722931776) (lf 1220749) (lf 1220749)) (lf 35737416572945) (lf 8389369947) (lf 141304358772929)) (node (node (lf 1237015) (lf 16913465468) (lf 1237015) (lf 1237015)) (lf 106115691405487) (lf 1859683) (lf 3244331)) (node (lf 53328528793625) (lf 8560262142083443769540) (lf 15772442795) (lf 3490145)) (node (lf 92919941079177) (lf 972894631594852500) (lf 141303956185305) (lf 92369177608216))) (node (node (node (lf 11342651529) (lf 14362935382) (lf 11342651529) (lf 11342651529)) (lf 3959840803) (lf 139103053717709) (lf 3350935)) (node (lf 10330320810210796666888) (lf 35738356228129) (lf 1603340847750348836) (lf 3408193)) (node (lf 123705863905425) (lf 128657491869900) (lf 130307900350637) (lf 3457387)) (node (lf 58827831894059) (lf 972895731106496662) (lf 16980599019) (lf 94569274638376))) (node (node (node (lf 1302673) (lf 15436734566) (lf 1302673) (lf 1302673)) (lf 171528109367336) (lf 105785658228184424664121374) (lf 3260687)) (node (lf 3959644179) (lf 1153027620231053472) (lf 131407277777123) (lf 3195211)) (node (lf 55528357437477) (lf 647239) (lf 140203773485287) (lf 3449251)) (node (lf 8707655931444491223180) (lf 136903762026697) (lf 141304224768189) (lf 105564659515436))) (node (node (node (lf 11879456905) (lf 126458199326806) (lf 11879456905) (lf 11879456905)) (lf 16980123837) (lf 1585320401457250336) (lf 3391773)) (node (lf 6375596055) (lf 15369674949) (lf 128108608430249) (lf 3359063)) (node (lf 10847144907794593103878) (lf 5839167571) (lf 974931) (lf 3539327)) (node (lf 11745452199) (lf 14967087323) (lf 14093884496544365527102) (lf 116560715481146)))) (node (node (node (node (lf 1613989) (lf 1638467) (lf 1613989) (lf 1613989)) (lf 97318524526761) (lf 68725987057741) (lf 141303956119745)) (node (lf 10256524826167014998022) (lf 12953575583) (lf 7181492323) (lf 3457325)) (node (lf 6509830169) (lf 8560262142083443769480) (lf 7315742765) (lf 3391845)) (node (lf 128104447402121) (lf 52232641372183) (lf 16712007896) (lf 10201096216))) (node (node (node (lf 110511187435657) (lf 2031816) (lf 110511187435657) (lf 110511187435657)) (lf 1540260) (lf 1135028616763703500) (lf 3547567)) (node (lf 10330428900450345582600) (lf 1441187619047669808) (lf 130307766132901) (lf 3522881)) (node (lf 1008911880453079192) (lf 7315529805) (lf 130307497500845) (lf 3285391)) (node (lf 102816082665643) (lf 119311441764553) (lf 17114816731) (lf 13423149096))) (node (node (node (lf 1695919) (lf 16913129596) (lf 1695919) (lf 1695919)) (lf 67624193450011) (lf 140202833862871) (lf 3211543)) (node (lf 10404369013426501148690) (lf 680003) (lf 131407143526567) (lf 3342667)) (node (lf 125905692598437) (lf 1695943) (lf 7449976913) (lf 3391869)) (node (lf 3288719399) (lf 123709622395033) (lf 141304224653501) (lf 117659287601196))) (node (node (node (lf 7674638256168252833928) (lf 125359358771296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1564735) (lf 123710025212065) (lf 3522851)) (node (lf 12819112095) (lf 127008023060679) (lf 136904835670185) (lf 3539287)) (node (lf 126455515512999) (lf 14430150867) (lf 1007667) (lf 12482723847)) (node (lf 16040583343) (lf 14967070931) (lf 141304358756543) (lf 126456320278586)))) (node (node (node (node (lf 319495) (lf 15301640259) (lf 319495) (lf 319495)) (lf 97318390276241) (lf 8389369941) (lf 3162371)) (node (lf 14429708439) (lf 12819325103) (lf 15772475619) (lf 3211577)) (node (lf 35736342700049) (lf 876623) (lf 7315693645) (lf 3539301)) (node (lf 1044931881915957384) (lf 122610110882003) (lf 8389615723) (lf 116558433779736))) (node (node (node (lf 3020038157) (lf 14228774996) (lf 3020038157) (lf 3020038157)) (lf 12819161239) (lf 69825498701915) (lf 3326217)) (node (lf 119307280507017) (lf 1441187618644951072) (lf 1062975421309026468) (lf 3227973)) (node (lf 2885984291) (lf 5167947789) (lf 7449960551) (lf 3441009)) (node (lf 1417261) (lf 136904298930391) (lf 1711436586065690716) (lf 117659019165736))) (node (node (node (lf 3288473613) (lf 123159530176596) (lf 3288473613) (lf 3288473613)) (lf 1126004373065261226) (lf 9371954918371161129118) (lf 3408153)) (node (lf 1279072873855795220) (lf 1459212463857246274) (lf 1044962122311188646) (lf 3293521)) (node (lf 1417381) (lf 6510223437) (lf 202317522370640) (lf 3506557)) (node (lf 7449468971) (lf 8265118743802991411352) (lf 1153060609606779068) (lf 16644407340))) (node (node (node (lf 1677893651) (lf 139653010145376) (lf 1677893651) (lf 1677893651)) (lf 69823350956079) (lf 141302345474209) (lf 3309863)) (node (lf 14966579355) (lf 119310502125765) (lf 7449960491) (lf 3244383)) (node (lf 22542605918217) (lf 1744981) (lf 13651140118577370775602) (lf 14227767303)) (node (lf 3288719401) (lf 16846119067) (lf 1153061709118423230) (lf 12885450816))))) (node (node (node (node (node (lf 1220745) (lf 117660629778496) (lf 1220745) (lf 1220745)) (lf 35737416605713) (lf 6510321755) (lf 141304359002305)) (node (node (lf 14295441557) (lf 16644882534) (lf 14295441557) (lf 14295441557)) (lf 11732696719620923834398) (lf 9445746397716005126304) (lf 3522857)) (node (lf 2214846489) (lf 128107668906181) (lf 16040943843) (lf 3408225)) (node (lf 10920724719606218145800) (lf 1531274456545656852) (lf 8523800679) (lf 2031623))) (node (node (node (lf 1188972292932182022) (lf 1638479) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 864788446912544912) (lf 123709890928845) (lf 3285391)) (node (lf 31338296188951) (lf 9371810785588751483038) (lf 13134568224772871192612) (lf 3326271)) (node (lf 123705863954585) (lf 1794255) (lf 59930162339885) (lf 3506535)) (node (lf 32438613270563) (lf 122609976631495) (lf 8523833403) (lf 16644243480))) (node (node (node (lf 647199) (lf 15301640271) (lf 647199) (lf 647199)) (lf 12752044182) (lf 69825364451415) (lf 3162383)) (node (lf 972865490711117960) (lf 141300197728417) (lf 13208400238163494748198) (lf 3260743)) (node (lf 24741763391523) (lf 8707854109071898083468) (lf 8523735087) (lf 3359091)) (node (lf 130304007577765) (lf 123709622493385) (lf 208915598770268) (lf 138549740404776))) (node (node (node (lf 5436219409) (lf 139652204838996) (lf 5436219409) (lf 5436219409)) (lf 12685107373) (lf 53332555735073) (lf 3162395)) (node (lf 4228112411) (lf 14295834821) (lf 128108608659625) (lf 3473749)) (node (lf 56628003282983) (lf 123709085524113) (lf 202317387923504) (lf 3441023)) (node (lf 11879702695) (lf 6376087579) (lf 14093884496544902529118) (lf 13423296570)))) (node (node (node (node (lf 1351821) (lf 16644571200) (lf 1351821) (lf 1351821)) (lf 4362477609) (lf 53332555767885) (lf 141304224751841)) (node (node (lf 17044108140563) (lf 17047683198) (lf 17044108140563) (lf 17044108140563)) (lf 106115691405471) (lf 6913040483) (lf 3309867)) (node (lf 53330676293663) (lf 7969930299079227113608) (lf 1941613) (lf 3514795)) (node (lf 128104447402149) (lf 990909030104334484) (lf 140754200363224) (lf 94568200896536))) (node (node (node (lf 13490135177) (lf 15034024032) (lf 13490135177) (lf 13490135177)) (lf 3959840787) (lf 1008927827197329612) (lf 3416479)) (node (lf 10330428900450345598996) (lf 35738356162593) (lf 130307766132963) (lf 3440961)) (node (lf 123708011454617) (lf 1679437) (lf 139104127639725) (lf 3162479)) (node (lf 58827831861283) (lf 999917878962077846) (lf 16980599003) (lf 102265856147496))) (node (node (node (lf 1433745) (lf 2031695) (lf 1433745) (lf 1433745)) (lf 171527639466008) (lf 105785658223678075989245982) (lf 3293455)) (node (lf 6107389979) (lf 1153027620096835744) (lf 128108608643271) (lf 3244363)) (node (lf 1315075283132653602) (lf 778319) (lf 140203773452463) (lf 3187075)) (node (lf 8707709974640019669132) (lf 119311307448473) (lf 139105067180221) (lf 13423181868))) (node (node (node (lf 14026940553) (lf 16644751446) (lf 14026940553) (lf 14026940553)) (lf 139101174472877) (lf 1585320401323032608) (lf 3440925)) (node (lf 6375858207) (lf 1630279) (lf 136904835899593) (lf 3408215)) (node (lf 11745435815) (lf 6107603027) (lf 974899) (lf 10200743943)) (node (lf 16040452267) (lf 14832853203) (lf 14093884494345342271550) (lf 117660227125306)))) (node (node (node (node (lf 882795696851353736) (lf 14227767363) (lf 882795696851353736) (lf 882795696851353736)) (lf 106114751783085) (lf 6510321741) (lf 1157564759124213952)) (node (lf 10256777031044682629126) (lf 17114341567) (lf 6913024035) (lf 3522861)) (node (lf 4362346513) (lf 8560262142083443753096) (lf 59930565189677) (lf 3424613)) (node (lf 792726454291169416) (lf 12618104422856248672326) (lf 140754200363224) (lf 13423018008))) (node (node (node (lf 110512261177481) (lf 16913072252) (lf 110512261177481) (lf 110512261177481)) (lf 1540244) (lf 1135030266232471756) (lf 3178761)) (node (lf 119307280507029) (lf 1441187619047669792) (lf 1062977070778040516) (lf 3547567)) (node (lf 1008911880453079184) (lf 5436448781) (lf 139104127393965) (lf 3342703)) (node (lf 102266259734699) (lf 136903762043093) (lf 17114816699) (lf 11274936360))) (node (node (node (lf 113261375897744) (lf 17046683727) (lf 113261375897744) (lf 113261375897744)) (lf 11585104751532957909034) (lf 140202833862815) (lf 3227927)) (node (lf 12483543195) (lf 811075) (lf 131407143297191) (lf 3178833)) (node (lf 1384613) (lf 1827023) (lf 7449976881) (lf 3416479)) (node (lf 4228259887) (lf 136904298930329) (lf 141304224522429) (lf 123156845821996))) (node (node (node (lf 1812127763) (lf 126458870415456) (lf 1812127763) (lf 1812127763)) (lf 35738356244527) (lf 123710025179345) (lf 3309861)) (node (lf 14966595743) (lf 117661570236615) (lf 1117020816129425576) (lf 3359067)) (node (lf 1384489) (lf 14698586323) (lf 811091) (lf 12885426183)) (node (lf 1450033) (lf 16846151899) (lf 140203773386943) (lf 16644522042)))) (node (node (node (node (lf 581639) (lf 15435874371) (lf 581639) (lf 581639)) (lf 106114751766673) (lf 8389369933) (lf 3187075)) (node (lf 117658348617879) (lf 12819325087) (lf 128658297356515) (lf 3277113)) (node (lf 53328528744465) (lf 12175328519692063703106) (lf 7315693613) (lf 3359079)) (node (lf 1044931881915941000) (lf 119311441748167) (lf 8389615707) (lf 117657945423896))) (node (node (node (lf 5167751181) (lf 14362001487) (lf 5167751181) (lf 5167751181)) (lf 12752044182) (lf 53332690034719) (lf 3178765)) (node (lf 720660063086346376) (lf 106115691421873) (lf 1062977070777794724) (lf 3342661)) (node (lf 2886000675) (lf 7315628109) (lf 8523735147) (lf 3457393)) (node (lf 26941055131685) (lf 123709622509721) (lf 208915598884972) (lf 123156577386536))) (node (node (node (lf 5435957261) (lf 125358553464916) (lf 5435957261) (lf 5435957261)) (lf 1126004373065261210) (lf 9371950412022486253726) (lf 3424537)) (node (lf 1279072873855746060) (lf 1459221259950268482) (lf 1071984270166769830) (lf 3342673)) (node (lf 15369347237) (lf 6510223377) (lf 202317522370608) (lf 3539325)) (node (lf 4228243495) (lf 9150593986187843240088) (lf 1139548160517701820) (lf 138550008840236))) (node (node (node (lf 46730922074131) (lf 126459138850916) (lf 46730922074131) (lf 46730922074131)) (lf 69823350956063) (lf 141302345375905) (lf 3326247)) (node (lf 12819095703) (lf 119311039013063) (lf 109412288176133265261609002) (lf 3277151)) (node (lf 31339370061863) (lf 1531274456545771588) (lf 2056419) (lf 14362001415)) (node (lf 4362477615) (lf 9224371956933029675162) (lf 1153061708313116862) (lf 13423345728))))) (node (node (node (node (node (lf 1351817) (lf 123158187999296) (lf 1351817) (lf 1351817)) (lf 4362477613) (lf 68725718605909) (lf 141304358969569)) (node (node (lf 14295441557) (lf 138553901154406) (lf 14295441557) (lf 14295441557)) (lf 11732696719070832476190) (lf 9445746397715736690848) (lf 3162411)) (node (lf 4362346527) (lf 119310502109321) (lf 16846282987) (lf 3440993)) (node (lf 10920724719606218129416) (lf 990910679573217476) (lf 8523800663) (lf 16912449543))) (node (node (node (lf 10268844169) (lf 1695944) (lf 10268844169) (lf 10268844169)) (lf 864788446912512144) (lf 139103322218709) (lf 3293443)) (node (lf 31338296188949) (lf 1581121) (lf 1603336999258325028) (lf 3350935)) (node (lf 123708011454623) (lf 1925327) (lf 68726792233005) (lf 3539303)) (node (lf 58826892337187) (lf 999917878962176198) (lf 8255135803) (lf 138548666662936))) (node (node (node (lf 647215) (lf 15302516836) (lf 647215) (lf 647215)) (lf 12752044182) (lf 69825364418591) (lf 3211535)) (node (lf 1269787) (lf 1153027620231151792) (lf 13208400242012120989734) (lf 3342663)) (node (lf 55528088969251) (lf 1695823) (lf 69826438291503) (lf 3391859)) (node (lf 130304812916909) (lf 136904298930389) (lf 141304224768237) (lf 139649252048936))) (node (node (node (lf 11879456909) (lf 123159664394326) (lf 11879456909) (lf 11879456909)) (lf 16980091067) (lf 1585320401457348688) (lf 3195163)) (node (lf 6375596059) (lf 15369576645) (lf 136904835915977) (lf 3490133)) (node (lf 56628003266595) (lf 1008921229322191048) (lf 1007735) (lf 3473791)) (node (lf 12819243183) (lf 6107586587) (lf 14093884496544902529086) (lf 12482895930)))) (node (node (node (node (lf 1351829) (lf 138551351017536) (lf 1351829) (lf 1351829)) (lf 3288670225) (lf 68725987057749) (lf 141304224751809)) (node (node (lf 47830433718291) (lf 139654889193596) (lf 47830433718291) (lf 47830433718291)) (lf 140200686117051) (lf 7181475939) (lf 3326251)) (node (lf 2214797329) (lf 8560226109437932765320) (lf 7315742821) (lf 3539297)) (node (lf 97318121824393) (lf 990910679573102740) (lf 17181909224) (lf 102264782405656))) (node (node (node (lf 13490266249) (lf 15302459492) (lf 13490266249) (lf 13490266249)) (lf 12684927125) (lf 1135030266232520916) (lf 3482023)) (node (lf 10330428896601853558792) (lf 35737953509409) (lf 128108474425541) (lf 3473729)) (node (lf 123708011454609) (lf 5436448837) (lf 139104127590605) (lf 3211631)) (node (lf 10994736874783114616866) (lf 999917328870719638) (lf 16980598971) (lf 105564391079976))) (node (node (node (lf 1433759) (lf 2031823) (lf 1433759) (lf 1433759)) (lf 1531963) (lf 123710025195735) (lf 3326223)) (node (lf 50029859659795) (lf 565315) (lf 131407277777063) (lf 3260747)) (node (lf 11611218085) (lf 909391) (lf 1076488969238724782) (lf 3219847)) (node (lf 1433647) (lf 136903762026649) (lf 139105067049149) (lf 13892943916))) (node (node (node (lf 11879587985) (lf 138552827412566) (lf 11879587985) (lf 11879587985)) (lf 16980091053) (lf 123710025212121) (lf 3522845)) (node (lf 10805829787) (lf 12027664488512300269574) (lf 136904835899561) (lf 3424599)) (node (lf 15503532199) (lf 5704933395) (lf 1007715) (lf 11274616839)) (node (lf 12819226791) (lf 16846135515) (lf 141304358887647) (lf 123157785346106)))) (node (node (node (node (lf 73735) (lf 14362001475) (lf 73735) (lf 73735)) (lf 106114751783081) (lf 8389402717) (lf 1157564758855778496)) (node (lf 10671562903) (lf 140200686117039) (lf 15504023779) (lf 3359023)) (node (lf 6509830161) (lf 647245) (lf 68726792478765) (lf 3457381)) (node (lf 1044931881915957412) (lf 12618104422856248672278) (lf 2056315) (lf 10201194520))) (node (node (node (lf 110512261243017) (lf 17047289982) (lf 110512261243017) (lf 110512261243017)) (lf 1343636) (lf 1826911) (lf 3211529)) (node (lf 88520954929289) (lf 1441187619047604256) (lf 1062977070778040484) (lf 3178821)) (node (lf 1008911880453030032) (lf 6241755205) (lf 1067481769849749676) (lf 3375473)) (node (lf 128654538801323) (lf 119311441764505) (lf 16846119099) (lf 13892911144))) (node (node (node (lf 1187857) (lf 17047347326) (lf 1187857) (lf 1187857)) (lf 11585104751532957909018) (lf 140202699612375) (lf 3277079)) (node (lf 14631026843) (lf 1613893) (lf 1071984270166999238) (lf 3211601)) (node (lf 15369314469) (lf 1958095) (lf 7449747505) (lf 3441021)) (node (lf 7449485359) (lf 136903761928345) (lf 1153060609606910172) (lf 125355869110316))) (node (node (node (lf 82814444134824463330082835) (lf 16644833376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35738356244511) (lf 123710025179297) (lf 3211559)) (node (lf 10671579287) (lf 126457663258823) (lf 1049465172316979368) (lf 3490139)) (node (lf 26940786663461) (lf 14698602707) (lf 811059) (lf 1638407)) (node (lf 35737416622125) (lf 14967070875) (lf 1153061709118554334) (lf 138550948364346)))) (node (node (node (node (lf 1122313) (lf 2031683) (lf 1122313) (lf 1122313)) (lf 106114751733905) (lf 123709890978005) (lf 3195139)) (node (lf 1253401) (lf 17114325179) (lf 1876069) (lf 3359035)) (node (lf 53330676293657) (lf 1695949) (lf 8389501005) (lf 3408231)) (node (lf 1400875) (lf 119311441748119) (lf 8389615675) (lf 123155503644696))) (node (node (node (lf 1207006484530069517) (lf 14362992726) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 1556646) (lf 69825498701911) (lf 3195149)) (node (lf 972865490711134356) (lf 141300197744829) (lf 1892455) (lf 3162439)) (node (lf 3422871587) (lf 7315496973) (lf 7449960495) (lf 3482023)) (node (lf 11068532859376786292772) (lf 136903762043081) (lf 208915598884956) (lf 125355600674856))) (node (node (node (lf 3288473609) (lf 126458065109076) (lf 3288473609) (lf 3288473609)) (lf 1126003273486385306) (lf 1843297) (lf 3473689)) (node (lf 1302559) (lf 125907840344261) (lf 1071983720075411622) (lf 3375445)) (node (lf 1876133) (lf 12396644407632502292496) (lf 1657385143260282928) (lf 3359103)) (node (lf 7449468967) (lf 1794139) (lf 1153060608667254972) (lf 139649520484396))) (node (node (node (lf 5704425491) (lf 16644866148) (lf 5704425491) (lf 5704425491)) (lf 69823216705583) (lf 9445746397716005191888) (lf 3408169)) (node (lf 14966579351) (lf 128107668906183) (lf 16040960235) (lf 3318163)) (node (lf 31339370061861) (lf 1531274456545771540) (lf 2056403) (lf 15033171975)) (node (lf 35737416605737) (lf 1810525) (lf 1148555359906676926) (lf 12885549120))))) (node (node (node (node (node (lf 1613961) (lf 125357211287616) (lf 1613961) (lf 1613961)) (lf 3288702993) (lf 6241869909) (lf 141304358969537)) (node (node (lf 1745045) (lf 139653412798566) (lf 1745045) (lf 1745045)) (lf 12953575611) (lf 9445746396616225063072) (lf 3195179)) (node (lf 35736342749209) (lf 128107668971721) (lf 16040943787) (lf 3473761)) (node (lf 97318121824421) (lf 990910679573217428) (lf 7986798679) (lf 17046683655))) (node (node (node (lf 11342585993) (lf 14228717652) (lf 11342585993) (lf 11342585993)) (lf 864788446778294416) (lf 139103322218701) (lf 3326211)) (node (lf 84626873552489231146975240) (lf 35738356228145) (lf 13134568224772871192612) (lf 3375425)) (node (lf 106113677861009) (lf 1925339) (lf 139104127639781) (lf 3359083)) (node (lf 58827831877675) (lf 999917878962176150) (lf 17114833147) (lf 139648178307096))) (node (node (node (lf 9961593105864873607174) (lf 15435874383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737953443865) (lf 105784551419033653416149022) (lf 3244303)) (node (lf 3959676955) (lf 1153027620231151776) (lf 108203214782563297027211302) (lf 3162443)) (node (lf 55528357404707) (lf 663631) (lf 110621361574202983892762670) (lf 3252619)) (node (lf 8707709976289488486564) (lf 123709622493337) (lf 141304224768221) (lf 102266124582956))) (node (node (node (lf 10805715081) (lf 125358687682646) (lf 10805715081) (lf 10805715081)) (lf 12953559213) (lf 1585320401457348640) (lf 3326235)) (node (lf 4228112407) (lf 15369609413) (lf 136904835915945) (lf 3539285)) (node (lf 10846892702916925472774) (lf 1728595) (lf 974947) (lf 3506559)) (node (lf 16040468655) (lf 104576584825608357357961242) (lf 14093884496544902398014) (lf 13893058618)))) (node (node (node (node (lf 1613973) (lf 139650862661696) (lf 1613973) (lf 1613973)) (lf 4362477585) (lf 6510321749) (lf 141304224555201)) (node (lf 47830836387863) (lf 12953575599) (lf 6778806307) (lf 3391789)) (node (lf 4362346521) (lf 8560262138234951729288) (lf 8389501035) (lf 3375461)) (node (lf 128104984289447) (lf 1761367) (lf 17181909208) (lf 105563317338136))) (node (node (node (lf 92919001391241) (lf 15436677222) (lf 92919001391241) (lf 92919001391241)) (lf 12617810068) (lf 1135030266232520908) (lf 3514795)) (node (lf 10330428900450345598984) (lf 11806208975238511067168) (lf 130307497681061) (lf 3506497)) (node (lf 1008894837821472912) (lf 6241787981) (lf 139104127590573) (lf 3244399)) (node (lf 10994736881380318601250) (lf 123709622509781) (lf 17114816747) (lf 11274838056))) (node (node (node (lf 1695903) (lf 16912449615) (lf 1695903) (lf 1695903)) (lf 34638576050203) (lf 140202833862875) (lf 3490067)) (node (lf 50031738707987) (lf 581699) (lf 128108608413863) (lf 3293515)) (node (lf 11611218085) (lf 1712335) (lf 1144045712696787118) (lf 3375485)) (node (lf 3288719403) (lf 136904298930377) (lf 141304224653533) (lf 116559775957036))) (node (node (node (lf 14027071633) (lf 139652339056726) (lf 14027071633) (lf 14027071633)) (lf 1135012671898730668) (lf 141302345490653) (lf 3359011)) (node (lf 10805829783) (lf 12027736546106338197510) (lf 128108474212521) (lf 3490135)) (node (lf 15503581351) (lf 6107619411) (lf 1007699) (lf 11543085063)) (node (lf 16040452263) (lf 14832853147) (lf 141304358887615) (lf 125356808634426)))) (node (node (node (node (lf 188423) (lf 15033172035) (lf 188423) (lf 188423)) (lf 106114751766697) (lf 6241820749) (lf 1157563659344150720)) (node (lf 14429659287) (lf 140200686117023) (lf 15772459235) (lf 3457327)) (node (lf 6510092321) (lf 745551) (lf 8389501029) (lf 3506533)) (node (lf 1044928033423917192) (lf 12618104419007622332438) (lf 8523849851) (lf 13892780056))) (node (node (node (lf 1155085) (lf 14227767375) (lf 1155085) (lf 1155085)) (lf 12617810068) (lf 53332690034775) (lf 3227913)) (node (lf 119307817394327) (lf 11806208975238511067168) (lf 1044961022799544484) (lf 3195205)) (node (lf 2617548835) (lf 7315497029) (lf 1957999) (lf 3408241)) (node (lf 128655344124075) (lf 123709622509769) (lf 2072701) (lf 116559507521576))) (node (node (node (lf 1140957193) (lf 117661971955796) (lf 1140957193) (lf 1140957193)) (lf 855787295844155546) (lf 8265145767599913156766) (lf 3375385)) (node (lf 2214813709) (lf 55531042086981) (lf 1071984270166999206) (lf 3244369)) (node (lf 15369314469) (lf 1712209) (lf 7315529777) (lf 3473789)) (node (lf 4228243499) (lf 9150593986187843240136) (lf 1153060609606910140) (lf 126455380754476))) (node (node (node (lf 1220629) (lf 138553498501216) (lf 1220629) (lf 1220629)) (lf 69823350956091) (lf 141302345474265) (lf 3227943)) (node (lf 12819095707) (lf 126458200178887) (lf 1925227) (lf 3211615)) (node (lf 31338833174565) (lf 119861130461395) (lf 679987) (lf 1695751)) (node (lf 3288719405) (lf 14698569883) (lf 1153061709118554302) (lf 139650460008506)))) (node (node (node (node (lf 22541666230281) (lf 16912449603) (lf 22541666230281) (lf 22541666230281)) (lf 864788446912544936) (lf 139103322218715) (lf 3227907)) (node (lf 18143619768341) (lf 17114325167) (lf 1603340847750594628) (lf 3522875)) (node (lf 53330676293649) (lf 1794253) (lf 8389500973) (lf 3424615)) (node (lf 32438747504683) (lf 122610110881943) (lf 8523833451) (lf 125354526933016))) (node (node (node (lf 11611021453) (lf 15033172047) (lf 11611021453) (lf 11611021453)) (lf 1556630) (lf 53332690001951) (lf 3244301)) (node (lf 972861642219094152) (lf 141300197744817) (lf 13208400242012121219142) (lf 3211591)) (node (lf 87650737709102135901454371) (lf 15906513101) (lf 8523735143) (lf 3506545)) (node (lf 11068532859376786243596) (lf 119311441666201) (lf 1711436586065690716) (lf 126455112319016))) (node (node (node (lf 5435957257) (lf 16644735060) (lf 5435957257) (lf 5435957257)) (lf 1126004372998013082) (lf 53332690051153) (lf 3490073)) (node (lf 4228128799) (lf 13758963909) (lf 136904835916005) (lf 3391829)) (node (lf 1368103) (lf 123709085556937) (lf 1657385143260282928) (lf 3383707)) (node (lf 7449600047) (lf 6376104027) (lf 2089087) (lf 105565599039546))) (node (node (node (lf 5704458261) (lf 138553766936676) (lf 5704458261) (lf 5704458261)) (lf 69823216705567) (lf 8302034753247350751392) (lf 3424553)) (node (lf 14966841503) (lf 119310502125705) (lf 15906726115) (lf 3342687)) (node (lf 10920724719606218145828) (lf 1531270608053633044) (lf 1859795) (lf 15301640199)) (node (lf 26941055115281) (lf 53332555817045) (lf 141304359002361) (lf 13893107776))))))
set_option maxRecDepth 524288 in
private def p2478313 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28d60a4899e8ae315c42ba85c114671c542504a318a72225a517c4910926225a516c40d06f928ae2b7837c9453057c1204a278b8228964c7837c94471844510c3b90b1d287e2dd8a1d920a158a109c21b0426014a50dc11108d5256e2dc871592b61c523a4c2670461197e4aa865e8cc3145c2dd465b8e92196a318c6310cc128661e2858e942313c441a46458c8a011a4f1c08710c51a0624584be8c5702142e6c15304690c1e31582310b4e222c50887c513ea203c41a85c90b9a09b43ee868113c60c1c2758149110127a6272858a93b30f3c2c7462b8282169c50887c513ea203c41a88ed0b9209b43ee89e3143221e408b862b0d010c1e2c7830713b218aa4f1c2470f4e222c388c3d50b1d18ae44584eb13c62204354851b0c561c444f44a198b4e20d450c83cf111528662d385c90b1e222a340c5a70b1a222a316c62d0d01285e1388a1582be08f2509c0470da61d2c3214a118b4e20d444584f10b1a17244484a0f8d620ad2506c1411191282e0b6823c941309b44494a078c1a16324f2c57313c9229e45381848cff1d2433f4a0582aa08c2501c90f08d528063058878914f229c33f49ff8b1a172411949fd93ea203a4fdc141046127e603b823493ef054c46448cb828208d2365c6cb06351b7e46586de93eb09a447749f3801a08c24f8c4f113df0f542c849e989ca27a425049ed803a06124f5c11d015527a6245888693cf122c4f2c51b0941278e27887c513c3082c15c49df8782163a4eec4eb0b15276e1e9858e93b3040408781170f4e21e41e984868d9b025c11f40b5816a064a311c31b0c461b324ebc1e9036d2756385865e93a70b9425b49d1848208f40448271139f02ac4e6c2af1397229c32d49c98b8215b425049c782ae065c00384b6918b048c46249c5812e09024e1c5850b2e10f420689c18bce25e42de49bf894215b42dd49bb8b02097c1b989ba937b096412b85b5137703d406a49b9823a244c2dd46e98ebe1ba24dbc127043a0b224dac261046126ce02382851363192439886a0935f03cc4d6c06d00a5262613489889357125417084e1096d26a6172830c934f16ac25982dd06510c4618480070621113622683750749269604a8052934709a42ec46c780da079c029461b8c361b1c18d49a18a7e10f42f4499f891612824cec20f06b6158a4cdc2f709d20bca4ccc25b07ea17f209ac5970b7504c609880490269265e1b483948bd7122c2c184c08bd317ac2b285e8932b168c12949938ad615c42f34991916a0ad24c7c7550dc31d24370495d81de25724c6c367074d262e29f85589313180c48b49878a421a42364c6c906352616131825a9307055411a49818c020a2e22885f885130a24145497f887a179a4bec29d047d25ee13882b492f323cc3a74977852a0a5c0294921881a11aa38dc9210e3525d6143823e92e705ac02949718bfe162a4b7c3d50b2525b624a84b28cd31d4c334496b82da065a4b4c26d046107160e2822292cf169c2ea46c38e621b0a4b2c5b304bd258e2cb85210b7525862ce85bc92bf15bc2de44d389a617f24aec47b02651a460df86910b75256e39e875692b305340cd428b8516014a4abc7150e7a1b8a4a8c16b12a12556385875892a703c40294951851e08ea4a7c34f06a20c42336c6310cd91a463ab873d0d21253610a805292971cdc4a4c7530e21251e146825a928b09a4118494386d20dfa4a0c40f070519963a686648d1f1d4c347490992121b7a45cc8b90e2124fe29785d6927b13ac2c846878e9a1a1a49dc8b90cd124e63058592926f0f541e5885e8e271d24389493590b2218c302885e92670f541df886a91ab149c46a493189be162a497c75d056924b604d823e9257178c494c8f30e0112ae2558580924f03e406a4925810a08ca491c3b30b1d24863af8734923f150429c891d808e0c6c322891b8e9a1b2248cc23d048203ec04d49178b4e175a48ac4df0b19244e45a82b89223119c487c6af0e131c2c384490d879a1642485c4670ea31d44484c7530e05241e0438234920b22cc39b49038ab6178c480c8f30e69233e0ad82308ebb233c3ae471f8e921c7a47fc08504d208ca47ec40f022e119a47dc08511f3057411a48f782ba08c247ac70f11e71d7c3ae48f1848e0ada477c23111db003411948eb872a23a613888e7811208fa472c53f0ab5238e21e846691c307f446fc10f05712376043823691b705b411e84d909b612640f8854e91b30e5446bc7630ddb1d2437648d58a5a0ca2469c3730b01234628585d6919f1d7c35348cd86e20e92465c7530cb11d0e2bc85bd0e861d7c3a748c9810208d2463c4190b79231609480528c67011c01186430e9618ca326c6c50c53011c314864c91871054233489d913a0df2460c077046522fe08b82b2917b0f04414462f8c5e1b9245bc11d116d22ee45a82b291731d4c35448b7856616f445ac6a911671d4c3a848b1879a163a457c10f056522b604288ab82b208d2069c37501a60fea454c75f0e35229e3a486aa914b036406480c711470004023861d0e9a191231fc0db01b2188601e80c90c7e187e00086210c3d228639e87148d6318c43584429884210a4194489f8542014a44ec6a911371d4c36f489982ae12d244bc0010636187c3a386ca912b16742dd4893829a08c2448c1530461104e1ac841308d5223e201843708cd) (q (ReplayFast.packedGroup 6 0x17fc3058ac10416091c55986ab0cfe05fc0af8918958f05744e9439b848e082c305839b0e962ae455f8141156a08d408e8077156e2744355865b13d62b16044823f158707b40b84abf848e082c2ff860b157e2b061388277047a21e40af811d02fe18b435682b8957f091c10585ff0c162acc35386ab11e6196c33f817f02be09040448abf15762af443c4abf90e62af603f89ea9577168c54b4ab989d60ef42c8474b8bfe20bc41a85830a7e168c13b85e50eba2aca1cdc39b0e962a6c5584ab7848e0ae255ac14110e205244b487d295630504416814912d21f2a3a5c38f048e082c2ff860b0c1a2ac42c484e5105620d408e8277056e1aa435586af1136196c384874a95632a6c5584ab3848e22ba558c247041620ac41a811d04ee164415b86ab0cfe05fc0af8241047a02641d082a303e2136a557c4d509b207bc2a74aad8bc6235c1c941e783ce1532555c5370ab52aa62d18277154f0ac406ec75d152d02460488aa701ba27d43c740dd8b1e0374550c79d152b0f3c3c940dd8b1a163c22e83d909ca13ac3d0879f1542122c06e8a9509421c644a486b10e6e156c29b853f0f4e0c1c2fb811712f52a9e2c78aa5877a1e4a551c70908d52a86100820b03861e2a54ac141029225a43c540dd8a16146c2ee826d0f1502463c6860d0c1617fc3c7879d0f4e168c13b8a950f360da42c2843d0bce1da43b3869f0d2e265c1c98089047e09040f682a301ba024454fc4bd02e1024613b85a3153e024432a86c305dd2a7e115807304a92a5630685ff153e1e3c10587a70a7e2a5c3b286950ab61e4c1de859109d61e7c28d8a94953f1e844ffca9b0f25172629d86c88737125426f8591153e0e6c2c085c913e627fa54fc4df092a17fc26c84d502de153c27e8a9d82ba12d24bfc58512fd2a6e1de8a9989ca164254bc5830a7e179254ac78b152705644b44a918c4a1b0417749dd877a2772547c4e509ad2a364268964951710e4220891c9513007c08d80b08c8f068c2498646950f103c23341ff83fe00e40df4a8586da0df2517c60d0bfe203a0e1c26d0bba279c16581c312d1279e3ff89648b170ef42c5499b89ca20a24c6c359123925962ec85dd0b5216ac2998328928f0bc426a857f07491d7e0fe82b08ea723cc2f2474d90da0ef4419474b821e01fc414882b081e27ac233837d011210d44c647478c1a182c4024745833e228a39ec50b0a36177413488068e7708042b1472b8292279a110c04904411ca620a811701b11c9e0fd850f12391c8631486fe8e170a744b246fd8b66096237ac02700e11bce2d989468ddf145c3de46d98b8616ec204841b0b321b2a352c35113350bde1a882f685e70d4417942f586a20bd2177c34905dd0bb61a482ec85df0b3c17742ed859e0bb2313c6a50c4d1a8e35286a28d1b1a94346467b8d4a19ea333c6a50ccd190635286408c731a9431c431b8dfa0c6a023c6fd008d000637e80008d9f1bf436c46778e8e19da329c7470ca51b063a386c08d931d34364461d8e9a187235bc74d0d6d18f63a6863c8c871d2c32146bd8e961caa342c74b0d09198e3a586628d671d2c35e413f8d6604fa341c6b30d051a4e35986928af31d4c2bc464f8e16193a03ac70b00e91a5e38586ee8cdf1cf4337464b8e7a192a34ac73d0e7519c639e872089f71d7c27d43e78ebe0f9a0f0c75f03c1191e3af86468af31d142bc44fb8e4e13ea337c72909f50f9e37983e68c9f1bd41f3431b8d9e0c6a0f0c69503c1192e34b81e0827f19c409f46478cde04fa03ac64f00e9011e32580468c87190c02346258c8e011a000c6250001189e313800093330b4c517495d8b6a2662319c0150c6501be037895c82d300640b441678032059a048c01701210b6e16682da8a8f0d342a3444b8696112a223c34b088d11261a5844885b30b3416c4023802a008a010c01500410bbe00d82ee85db006c176435d868e0d72049c01701250a0614e82808d8f0d5436349af86a626ba1b2c34f06c915361aa854c88b30d4c22c454f86aa153a22dc35308b5115e1a9845694a707ac5294a7d86a60d3c53e4a838a7e2a0624584c08e6328ac2de46498c92011a140c5b30bf907e62f2855b03f2178c2ad80eb041a1cc4140491b8636246c37b461d8c3a000253fc027032529f623f88408d3f1acc34f469d8ebe1a72269c4d3048929ee21a83a494f3026411f43ed87da0fa42fc4a7788a217f253aca250b7927b64f680c294e71114221891c94e314dc26e4a6f82a212ea536c5970b7929ae17883aa88630c7419184309363186c35a47319362011a324c7310c910fbe1f683ef04b529a63f687f7087a1faa533c2d500ee0e02532c36906f9298e1aa835109b525ce11f823d012a25ca530c16b0479297e1f583e907492976148828f00a5253610e894c8a0b17ec2fc83550a0a08f40b6854c913f0a7c44f4955812e0302372c6e512aa170a52dc5bd0ade0dea52cc56906f90e5e1b4839694af001405d4433892a1352216c433063e10b252ac089086a0e9a529c507036929460198198949f165c2f346198e96186400046b98e8e1ae231bc7470c6d293614e85f694970ea41d5837508b129262ce8a47882a16f2368c6d10635291613182369487184c2c74a4181de08fa51fc3cf147b182c2c74953848208fc0f689529477000c51cc005046928de516898f0b79) (ReplayFast.packedGroup 6 0x5242ad81ff037e06f4250817f03ba00ec0d181a7091605a44528675080e1b220e3c80b0416043c12382b90d5e1c2435686950baa142c426852d0a4e0ca40e388831552156c44585370bea10d42278a8710e9071e405824704160ae441886ad0d2a1a9c479849509c216041ba83f110d6071c4458aab0be9071e13b85a3095616142f288750a6e120424182fb09a9019603289f5101506b616e84e10965022e29f890280eb00dc16a8357068501963d182470fe6212c3c1881d0416022c43e80650fb214bc28d81490d521aac35686af0d1e252433f8695037e06f4250817f0ac6016c0d1819f0aea15cc24581690cea19e430e804700f201d2032c08b10fa082c3d18247054a1fcc426885f04da043c15c86a70d5623cc33f8831035a15ec2be85950b4e16a42d583070b8a1854194827706be2bac03284af038e137429b85e50bd2161421a886b076e0e920e3c2fd05e211fc4358435158901960af816f02fe06dc0a081c70396019411244af89ae136429b82f10bca0fee2c2886a835b082c123810f05721abc38486ad0d2a1aac32d86a91292226c33486a70d3a01fc0dc884d10961e0c40e85db0a1614ac299855b06520f741fd88750c02222c13b85a30a76150c25785810912128424f814505ae1b443468627035a08ac12944af87ba212c3c1881d06ce0dd443580b101560dfc00f808f09470b5c48e43fb80fe103c55980d908ce0d9c062843507f50786480855a8117082c3d182470fe6212c3c1885f103a128c3ec852f0d4e1aa435586690cb612bc0a1808b021e01fc41884e111062aa4445860110ea2a2420780b1114a05e40cf82730a820782045c85f0f4612bc0a0820b0a5e1aa444d82470116174425a84bb092a0b5403f88831552222c300894110e9022e42f87a3095e050c0a08247041614bc35686950d56196c426884b0f06207411b8077134e220c554888b060e18042ed88750a1614b4293899d13d6158c2ad832906b2150429c83dd0da218a40458626934f08dc24a800f096d12be41884af09c2269c4414aeb9552220a257c4af0ba2269c44184951539269e03f810f041614bc355867f0d5219a4123884b0f062074554818502fe222c00f816302c2180457644af9062213425785db0af616a44d344af841614bc355867f0cb61aa43478669048e21344258783103a142c2e2852d0a4e06fc0de83290346067c0d38aeb0b0212542578883046e2aa403b81851116007c300810f15db21d420788a495d70f74123884b0f0620741ba886b021e01fc0ff803b01561b4404786288a5f091c3af82b904ee0474445860110e9128e136815b0a5e08dc2ed857b001e12e2048c09109452ba613b88ae9363156c13885370bed25964fa880089471fa43cc8ae912ca1f3c2c7858d106e204c477826904022004123810f05721aa4357868f12921c2441384e509d60ef41e7885d10b6215c42c848b0a3605244478413037a128c0d389b105b1259641c826d12c92ba6306860b0bfe200442c8863048e047413b820b056e1a9c47984ab1576215c42e8a9b104d18ee30d863a95cf0b2c163829104252b964398adf10d12b861d0824080eb03240458074815b005c00a80ac95932b241d4473d8d4e23cc2f4439b89d61f8a172c27904f618920e1c61b0da50246172839b0122163c477826915c209a40e187c90b1e163439e83cf0ff51cf6401836907b2201427284eb10121cf4403848b02922acc571c95709412b861de87fa873702441cd858f15b21aa444d87e3079e0ef43f687eb15bf0da45594ad9848e237e10588de87370e6c0484ac58b0a179a255c5a304ee25fa1cdc4ab048e082c2c7858d11be1a9c35586ad11e6196c33f869515b20c1c2ea850b0ab614dc56283cf106a0e6c087807f0bee0a7c48a8add82e22742562c247021e0f64272807f01562b144e84adb8292128256cc58d0b1e091c10585a304ee2aa456c83cf105e24541cd4ab1830a060c0a0815f046a090403b808901590e6e1238ab1021e01fc1cd4ad987b21394434897f10e5279627e854c895723bc123820b04da163c2c683b9077a043c15c86a9113620ac4f284bd15522acc27a830706ce12ac2ea49e58d52252444d882f0f962454559882d156227921cdc17f02be2742172c5ff0c16183404882e50fbe1fb41058247023a0e6c53482b90d5e2b5e207870908cd2b5655a86a895a71ba432b439b8c1a1f7c30587ed023a091c105839b0fe21f8c55c87ef091623bc13682b90f8e1aa40a4851b157f2524250439b95361f8a172c60d01220b943a38a2f0b460e6c40485830a7e2afc401843d0bc61d9c34b899715a30224561c23f1586090255fca2f0c1a202429f8abf100e122c477826d0f920804567c149159b146c2508acb9296156a564c09908b20e9255fc60d15721fea39fc7090e7d0e6e3a38a2f0c1a0e6c40183690b0a10f455f897f04e208fc0448395156a1baa55fc74706d21d8455ac89b156701fc207837c8e97057425b439b8c1a2a6c3fd42e58122091c10585ff0c160e6c559874b157e05041188969046a174403b8ab509d60b9425d4ab384160e6c12385ff0c162acc0a0823112d208d42e8807715822ad655a811d156e1a9c35588f30cb627ac044823f04e22b24565888102921f72565c5a312fd2b2643381490fa12b0624a84df09692ace105839b048e))) (q (q (ReplayFast.packedGroup 6 0x103c03f8b6715661b8438286e70c6202ac044846b01621b8c45086dd115205cc1bc842d013a29545b48583111a181c098897d00c92da61ab801d091605e416a830b05d628a426141798916129424f81790aa213025b3c48b109e207c3c283670ad20dac1b6836910da275439187171462129424f81450a32143444b4a3189160b5c51882ed0d7e18740a2813c9463130c25f816114612956568858e93ab275438480ab14aa119a5b1c64d05d92b4643b840f022201fc5b287c316c62b425b2c4f110652d8e207811100fe213c40f8785048e203441984e509d60ef4442887f10da122c3a682fb0b0e1b7437186e11152228438284a5038e128423582d70aa20d6c233888f098210fc0b1891c95a320cc272874d0dce18c456880aa96c304dc260474d94ca1d325afc38516bb003c1c349a594ba08f411f816f13492c962898b249147023c04688a296b70b8425b8b598afe0e225abc9130b852d5630386110fee1fb420687e316a7165c27584e50fde1fc428b848b0b721d3c3aa875711521c4c59ac695166a12825a8c135169f24142ad4b4d823a1034105824705721f8c35484eb11661fbc28b85c296972d0c2908b4991421d5c2dd4b478b0a10f42f14b458b7624142ac4b2f8a2e2cba594c07f08322ca45894b438a422b6a5a0c51f0402287a591c26716452cfe2758b3d879e1642495c92b08c92cee1ad811b1241040e063810301b1247e2b1855b06b60d6448f4b33848e1034599409f881a0da42c2843d145a0e5404f84669673181c2c64b37881a16e43aa86e10e262cda597c247165d2cde1188233028201dc250857314592cd629f85830ab605d426048b7881a22da599c59d023a082c598c9130b792cbe2ce8b2d841626e2595c0cb01c12ca63aa86e107052c9e20c85c2964b123456d4b23858e0b2c10d89768af322cc44a448f8452123c2bc4b2182b612e258fc6cb091e187a58ec51f0f8e099c28b851f0fde233c3e34b1b83fa2c6608e82b8962f1a1c3224b1591662c4e2ce88c696231e1c410891c961f099c47b4b0d868e0d2c2324b0b85a20b341bd4b098da60d72583c347069a1562577c48f15dd12d624a84e1096902b605689b112392c1642188190efe2472581c2050f512c0629c84be95ff0a4c2fd413d838e04f428c86c895fb1cb42a34afb852608fa509ca1306b92be6428832895ef04741594af58d622ba2086c01f021a02c2579c15f0981279e4f387c895e3080410587c895df05142504119803e04640584115822a11aa2e4c5630b920d6c3224aed87fe119a575c017002a02ba56bc347069a1582197c32f065a0e0a562c347069611a21bfc2290c390cd61be833506fd2aae1b580cb080e0f7c1f34a8787be111a4d8c2d1059a0dfa083c10704ea0aca4d3c10701d202aa1efc36b07be0df2070c36b07fe10e41f340df81be03842f34941869a0d2c2f140758b46110403a45c98ac6156c1ac85c89207168c13e85430bc904f60e384a905ae1b22032c0650f8604f43e0467b81b60e0c01b82d50025172e3da8328827b1eac3db8789027a19ec3c487b70b961ec2480c14112d1172e2c783bd079e1ee43dd8369023a172c3e283070bb21754136850b0f52081455986e70dc61ac434a89b1056919ee4fa87ac827b1eac306860b0bfe1eb43dd87c5023a172c3d887b90f561f142d187ad0f5e1ecc54d8ab90f7e1ef4048853f0b06122c3b08765129219c425f84c105da057c36286c1047a090433d80fb054607340b3813d026e15e425081c706d6146436545cb895610f456b8766812309dc55d406580ca024444444818eba0aca048c7f50f4a2184048858d0b1e120441983cf09d621dc2e5887e89032184048858d0f4a12044468293059208f40f18833114b13940b8448180fe163c2c684810e7f21fc33cc4eb106519d639f856089030bec2408877079e20ca240c8330b46213c40f878509ca0ef4442886d0a7e160c2458369087a12042f186dd0e1e1d841bf81ad038e15e416b82290456225a048c7a5012222343038605101a21dc123820b023a0ae4354889b1066172c43f8ab910da0da43028ab310ed1886105817e8b97203403f820b048e047415c86ab0cfe196c558801f0d5e1c243548669103e1e144e8815f02fe05240a2840f01b2104c31080da81230244100820b0fb620342e2c2670a5f056411840918bbe1e94048880d0c26091c5548885095f20cc241c3cf153102463d2861110ee024443f8111081e20cc55c886d087a1204380846681230bec41987a50c2221dc048886d06d2120436e8ab28123184443b85a3109e207c3c283bd0b221394442853f0b06122c241815f09821c74454867112921cd43b281c70942158404885e30a320d6c13e8a8a890708f415e88ee890310f42c286e911e6265c474809087e309c411f42fb8282052411882670fb502462d18abb12fe221454d886c80cb024403242dd8a7e160c2f142258aaa17a20e3c50d091a12820d6c36b07fe0df20b4c53b0a1a156a03ac27f0bcd019603287f3109a1e8c42f81690af616a42d58307065223bc134826d0b96202c3ec8247041609dc55488af11061aa4356868f12921a5441881ad10fa146c0a48563037e01d4254416990961e0c40e85d90baa09a4136850b10161f64123820b021e01fc15c86a90d561ab4334868f129219fc34a81c710fa) (ReplayFast.packedGroup 6 0xcee35587050e721d8c15b85e912fe042c08f85430a76168448e85c9131a0cec232419983321f8a214c3ab149603fc53c4199896610a42ff87f703321fc429f89f50fbe13c427587ab0fde082c2458a93159e1f1a259c5910fc610a42ff89f50fbe2e043f683d5077a0f243c687eb14d21fa408e8369081e2acc484846685ff08f41208271011223642f4422585ee0ef417a4199844a10a42ff89f50fbe1f8c272859107aa1e3412384b30f560bfc0b68199047a09040f280fb054512ce3f3824711b61eaa1ffc16d04810aae2598ac0844b10a41558589170227d43ef85ff0fee1fb450a81170ee21f843f285eb06b60d643f183d5077a0f243c687eb0fd20da45c686a70e0219d423383ff14521934376876313c209ec11282b693c316144f0891d05de167c29d8aac8c9b1f8c1de87eb0b0a0f243f483d50f1a1dc43f28a31132e0bbc047864c945316143b887e10fca14fc5ce87670eca1a5c33889970112023c48e8491145213025cec53f13422d1c13d859f12392e363f183bd0fd616141e487e907aa1e341ac835b0ee21f843f286e911e628c44cb808f13c20bbc29f89a1168e09e45b8c59f1741278636286c10c520b942a185e88bd711a4380870d0dd21ac42f585370a7e1fc45b8816d13c21eaa5b8c4db05d61f8c518c3bd07921fac3f485850e0f0da41c945eb88d21c3438386950c621c0447988a90bd2158413881f3041608143d587c70bd600743f183d50f1a239c05745eb8332066c0af816d02a21fc42f587ee942b10a41558b810bfe29a439fc3bd0fc519d613c81fb056d0aae5c089f50fbe10a42ff87f70fda1dc43f087e50b221cfc3f184eb09ca13c43f787f10f5614fc10582ab087a10e433a811f06b62dc42b046758416160c29f848b04f209ec1728b630d8222a41768735146205a44c642ab93ea1f7c21485ff170216443f184f10f56082c3fb84e50fe2160c29f84eb0fde122c39f827904f609c43f687710fc21f941558675131a167c286808a8ceb160c2d085e3142a1d92155cb810fda27d43ef84290cea082c2ff87f704f209ec3b887e10fca158415587370bc625242cf85a1173a2e3233ac35b0ce92e9e04b87ea8ceb047c107867508d10aae3b387650e121a5423482ab0ac11cfe2c8873f0f562e9627887e297470dc41c2473f8b221cfc5cfc39b0fdd1cfe4fa87df085217fc5c085910fee1fb45cf873f0a7e2e1a5d0c5a112391cfe3fb87ed0bd21f8c220843d04161dc43f284e50fe2160c245873f0ac21cd43a088a90d622d8c08f82b68e7f082c1ad84610e7e2d8a5cfc20b0ed21ac408b82b6973b146448e4b9b89321602003c0830712001c05f4b998b42178a4c6c35b131928563388a15098110a621487e2941f283c3864b9789ce1632518c71b0ac110a621487ab13ab13c42c649018a36156a214c429172d177644d837c885327d43ef820b17021fb408e824716e2240421485dd0fde0e6c2c645dd8a3615f613687c6885327d43ef824717021fb408e89010a16082c3b887e10fca10a42ee85d70fd20ff42be83070b4e01fc3f1858d073613943f787f10a7e160c518848b0ac2119c1ad8a69087a11041de8b6313aa1c8a480c58d12022e5e3c6858f172b0f543f14901972a1f1c4fa87df04162e043f6811d048e1f8c27584e50fde1fc42458b710ab614dc29f87f7060e17dc13888f10d52252448084a0972b1f8c4fa87df04162e043f684eb09ca1fbc3f8848b15b61c6438986b10e72156c29b853f0fee0c1c2fb827111e21c443c648f1823a23c25c9c3c90b1d1c6e38d84be845f02041174b918c1a163a5c7c56f168d2e362508adb028225a43e34b8b86d20df41c98b8991361baa4abc95706f52e1e3f88b8589ca1f8a5c1c60b14311b7e087837d0dbe02aa5c0c60b0b1e0f3c3f1489989da2262259c01109652dfe1f585808853175c2ee85a908512b4e1ca8ad3015510a63f3842896fb17fc2fb4b7b8c1616325bcc1e1168d2dde1198b758ba6163a5b9c5ff0b1d2dc65b682b8914f229c15c4b4d8fd21eac3f687ef041610345a685170f1a170c060875b0202283a5b7c4f10b212db634a86ac944b01fc20c8a2516252dae102851f056a295645a85ba91bf0ecc466465783da07bc2fb417b8ad20da41b684c30c3a1afc176417983d206d2053c0a714a904fe0a682630461029e09f817b0b121844302880d111a20cc27284eb110a21fc123810f0416122c29f8583106601fc32b8b6b0112029c46f801d09161a9c35486ad1152252434a84bf0ac20bac1ab817905aa0c2a39fc73f056d2dae11f824104e2057c15b84c10e7f19c435646578b0614fc10586570cb622a435584c1142e0ada0bdc17b0e7d2da607e809a82f705ec24e8173027e12f44ec84f496cf0d742ae4b6581b2036c0718ad1807a19e631e864485f70bb436086ca827f04fc0bdc88509ca20ca09fc73f0cf22b4443b840f0222213c40f8785091620cc27887c3048e20342c7860705f6223429f858302f60d641ad8a3108ce10e4220843d16c61c9438e871f113625243b18ab3038e15dc2b7836d0da22a2c54b862702c6075c09f4b63898212fc0b18b629463103c03f87010e0622a444d894907062acc0d68a6506da28c20bdc46b0e021c1c4548695098205ec2b046798cf229565b287c28cf321dc568867910fe20cc27288850222)) (q (ReplayFast.packedGroup 6 0x1fd420081f906de10dc2cd845d0c0e1fdc2c28a4b11d62d1c3b0889b145a1fa45c383e10f5523ae3fb81990fea14fc2a887f10b721394475874e94971fdc22e846512561c0429f8a4b0fe104265a681090f5605b43f88b550fd21f8c5c3c4f1163923d615988f505710e6e1cd8b4c96ab07e42c3845d071e17243c681990fea0da42068a2d0dba1b9c37088f30d621c1459d8a290fbe181c3fb8a690b2e14fc2f14a2980ae07e42e4878d0ee21f9408e82b30572119c47ac1fb145104265a6815f00ae07e42e4878d0ee21f9408487f70c0e1f7c105811d05721a9c35586ad1152196c33f86950156023447a8b550fe2288e0cc87f50ab605fc28585170282288a5aac5871332130247ac20b05721abc38481990fea10545ab855108d511a6171838c87c323d458e410996aa1f7c0fc843d0b0a06643fa85970b921e343b887e10fca11a408d810907c204d43a788f30bc62e162a1853b123911a60cc87f503f2165c5aa87df00ae17243c687710fc21f9423483e1026911a621e85850e9e1d6c3ac88f30c621c242f180ab08d2150c29d808f131928de1b4840d146d2d560cc85df08ba0a943094b1d87921642485c90b0b7928ce4798a4e91eb06643fa859709d613943f788f50fe12266001800d032d015e0cc87f500ae1f7c30387f70b2e07e41c7861114d21fb42e4878d07c2226420a85b891331d6438485098222230a1f0c199163a1fd21cdc1990fea181c3fb85970c221fb40fc85c90f1a05b43f8853f168e1d843b3889b11661a5c384809f0fd2021c11982670b76147c3e3405783f217243c681990fea0a9412387ab0736015c120823f02d60f841388231046a01dc04387e904de10640878a650dce1b84358866d0eaa0ad406d85bd0b8607cc01b85950a1616040e48509036d015e2e4878d048e1eac0cc87f5054a07e43f087e501122d340b687f10b0e0f84118823500ee021c3f4826f0832043c0dc8a650dba1b9c37086e90c6219b43aa89970152036406d85bd0b860f8c02b43e18b921e3412387ab02da1fc40cc87f503f205040a681550f8e1fbc290848b1466181444c87ed054e128438787130dd21ce41f04a33891606643fa87f7146604d25a6c5c903f20e3c48c4899891606643fa85210c0a1fb4102811d094222e415a463b89ce136a1cdc5c90f1a091c3d581f9071e18ec120839b02da0bda31dc36703321fd415281f9071e17243c687e10fca02240a98231046a1cfc03b87e906ee09bc1ee8419021e06e41be86e70dc218c433687550152036c2de85c300af015c19e803d0b3218ea1cdc57f0b921e3412387ab03321fd4120823f02da09c43f8839b0fda18143fb8597152e1d8445981350a16145c44c87ee873717243c682470f561cfc1cd87e88e7f021c2e6439b8b921e3408e823f04e20d9c0cc87f503f21f9c20689c30fee227c3f184f100660e6c2358357061a0b541bd86e70dc21ac43aa82b50aae170a1cdcab50e0507e60fc873f0fd107e63f5839b0fbe181c3fb83b30b221f8c0cc87f50b2e1f7c3b887e515721d4427287ef0f561fc428b848b0a7e160c326870f0e2623cc39c81f88bbb17743814b378a2e2cda3a8c3bd16dd1cfe3f5839b0fbe06643fa86110fda103430387f70b2e16f43a887ab0eae1a543aa87130e9e22a45a687ef0a2e1cfc3f8848b0d02262c24f82eb0fc60d5c16a83bd09e20c2239fc4e70e7d2d363f58ab90fc51d460cc87f50fd62d5439f439b87361cfe39f85908bd71d442e14463877216421cdc1990fea17243c685eb0fee18143f6811d170a1fc45d287ab048e082c15c86a90d5a0e6c4a486950fde145c245855b16ae26742a0841108c517ae0cc82a50bbe17ac30945c98b9218443ef83d30b2217ae33a87e28b932e542c885eb0b921f7c5c280970332184c0038b3505ea13ac18084f103321fd41f88b4c966b025c1d585f1047d172604b87e70c0e10a459a85c88bd716442f58b86970316e43a884648bd71fac2c887ed03321fd42f585970fee181c3ef87e309d613c43f787ab0a2e236439b88b316a710542e145eb8b221fb43f181990fea17ac27584f10fde1eac28b85bb120a2362340c5830a7e1a0259ac4cf04812786042815b046919d60cc87f5090613ac27887f10fde1eac28b89e0800f0dc404b80068bd71f7c27287f10bd619d45d34acf88de2d7a55bc11d04162ada47ac48b0a2e14fc32688f50bc5292e27288eb8fda06643fa87f70b2e23cc3748591077a0f243f58a690fd20da44bf858511d528c611a814109421c542e14a29887a10fc4d94a2395821fba50ac0850469278610589d90c0a1fdc484c53f16a12366105855b0a82158c245899d06b2118c38787130dd20f82231c7710fca2d0c2508141046a01dc08b84150b861d6c358866d16ca0ad21f0c5630b0e1dc43f087e50d561d542e185bb08be0f84231856f072a247c07382b48ceb06643fa858709d61fbc28b848b09e21eac1ea87710fca1f7c326870f0e2623cc39c86750fee1d26303858e8ceb14fc2cb81f88c9b06643fa8b4309421f1c0a087488bd706643fa84bd0b921fac2c387e309e213ac1ea87ab0fde163c24585170c22181c3fb8a690a7e165c2f187610eca25243388b348b930f040cc87f50fce163c51186070fda10a43fb82f509e21eac20a8b528b3f2a5c2b684be896715544c6859f0bc9) (ReplayFast.packedGroup 6 0x147c5b580890b8615bc1ca843508be0a0429b855e81bb2e1c42b40a1970202844b5875116de0f3c43284f10b1a047447780dd10da103417b8869031208d403b87eb0d52196438182b5124209c41ab823f011202a400e800f061906260a0815517ae219a06ec5ff10de099402b896b0b4609dc06e886881432e04278824f0b1a2dbc2ff8511023a06245da8bd90fb6053411a807712d6103c4428587103e213c3c2874d01421b8c21f84370d2a247a5ecc2a50372054c278858d0ea208c45ce823f047a05ac04d802d0092088c0cd4bb5849e13c42c685ff0312142c5ec851b10fe05545da84ba97b3142c12784f10b1a17fc0c4881f109e1e14288811d16de2e043ed814d027e08d402b807712d6103c442858717b212ec43f850d0e9a028437386e1087e10dc3588705056a11ac139898c97b305345dac00f04690626288824f0ea22ed40c4851717b205345f24bd98faa05545f2418997021444206811d06d2170c3ad87550eb21ac43708709056a0dec490827105aa0d5c12784f10a221d445f2823d02da062417b830c976b0da45da4511849e13c42c685ff0c0a0da443b8511176b147c372c07f08321b941be4b11828205544cf8870933301fc5ee45118fa604fc5da424f854a2e04278824f0a2222445b78bb3079e099402b896b021e168c13b887301bb037415a494385aa250a288c87904a30f3c5b7424f854a2e042788be917662244429811d02e60994136805712d61f7403f840f110e2fac138827504e608fc044824f0cd619a432d870301522f64235424f8f0e214c06c80db0192032c1278251007200ec5888633133214e4288866f0cba02a25f5c11d06d22b5415a4be9823a0a945c084f1176622445f0c26500ae12ac13b892e814b16b4132825a81470da45f080a501462e245164be5978215942ce8be500ae10d414e8281027e08fc5d28a530e152f9e154890a97cb04745f04be3963a1e625e0cbc104692f8620680a097bf0da45eec41914e92f6e21e8ae097b3017c3194b8182a62e02050c4670e021c0c374889b132e028453242ff86d20bfa5e7c7db0bfe1f7217fc587087a2f3c29f815f05fd2f5e245851717a22f5603b8a3097a7201c10287d497a3145c5e287170e2618bc3aa8b8c8fef145c3fb8bc4979f14fc2c28a810e4e1c7c0448763047e09c44d04b899712265a5e6c8010c1a21825e5c74710ed2f261b48bb6978f17fc2c64bc58a2e267a2eec5dd08cd2e060f984f1005a066a2a9c597087a2f145a385550aa62e025e2c7610ece22cc38485b90aae11925dcc5170b2e2ee25e1c58315052f0603b8a36977f161442c8861087a2ef620a87709777103c3b84bb38b222ecc2c64bb98b722eb62c18bac976f09845daca2500ad2ece1e786129763147c3e44baf86aa0d4c2fa4bad8a7e2e3e3a788a915011c9e21e853f15021c8c38f86970ec62e3c1ca45bf841e03642df80cb0e4d073e102878a80b30d2c30e861f0dee112c13b8253056a073c02c8624975700cc0cd4ba9931a155427d4ba784ca09a43f9827710152e9607a809a83531b2c0d48624974302f400180c0899f133c17a47538b2e160c29f813516a21d3c1538752832f10645324069832a01a40cb454f972e05b42a74b9f8b2e2b8620a890a8bdf165c523454f893208f42f7854e8c7705b4570863a92d7139c2c88b9702da298c120823d12d60e8431d85ef11b525ae0b6824109ce164448c80b902a625aa5cec5ff053a09ba155c49509be2abc26a84fd055526b6273859091ab213446a40ed81da26b25cac4e905e2136a5c6ca2b0b712c7e2468b1e96ab14fc2604b4d843a085452e8053048702541214a698c321ad416c4a4b8a960a542fb4a2983a611ac233806301d61892511c6770c4907460ea81d109811ace35986d2943b000c11a495f8766164247ac37107660e1a475c6051441236631186fb08951fde38a81348fd722cc44d840d12be28b23f2c75d15ed1c9e28e87268fc713941ec47e1823a1eae20684668ee3179c494846683c307842f24675952e14fc0f0464d8a7e23cc5a345c98c0a276a200c4ed0b210e6e26f8590833310fc21b891c80af015c2c6858f03321fd41cd87ab08021f8c1e783c909d613941de87ed0fd21fbc3f887eb081a122c518807714ca1b8c45086950c9a23643ef441184ce021c119440180ae16340cc87f50a2e2e7a1f0c20103f10e6e02b8ba50b190dbe276858c83f328742e14109873e08fa02bc0570fda18443ef87e30cea015c3f68b3d0fc5015e0fc838f0b921e3422e80570fbe181c3fb8a690b0a04241b7807f07361fa2084c4010b921e3408483e100fe1fa21f0c1f900ae1f7c30387f70b0a11741c78a6907370e6c3d583e10fc5015e0cc87f5082a17243c6811d03321fd4200805703f21dc43f087e5082216f42e185650ade166c47587010e1a1ba435882b9041e1c9c47a808f072923ae0cc87f5082216f42b685650b8617243c6811d169a057c02b81f90ee21f94235846706b615442ab88f50d4e1aac35688a90cfe1a5426087f102da288c3d544118b921e3408e80570eb61d6435887090572083c514440188ba07e41c785c90f1a06643fa84110a3a0d6447587590e1211942358a69023a1002475c1990b861fd2200c6070fbd0dbe0fc85c90f1a06643fa84010b3610dc1b787df023a242a1b7c7e30332)))) (q (q (ReplayFast.packedGroup 6 0x29f25d8c61114311b7e01780ba8b7f16742df44b3868e12ca17dc07f0dbd089e16782fa831f139c0c7421f843e012c113433b887a0cea59ec3471679247e56b891e8e4f161c3934a29958a28a25c2c34d170926361a3898c83330d2c0cc48a3802e228a045c583011529ce1a58a72955716945554aad8b0a2ab2545c34b15150bee1a582fa975f15fc5af4a69859a29a2591c60716452eae0b980648233091c08c4b2b8b4a2caa323c2290c8d053e10c814e805b13bc016415789de055a070c5a101c12ea63f38328973b213419447f380ae1fca5c0c85506512c061b5836d0c4e1b1436882ed16011b7e20c86de96f3040405e4aa386ae2a8a5a4c52b0bad2cf62ab8ba8959b217c1b8886a94ff21342778a5b043b08745d543a7850e08f20a7c14f14fd0bf61d682fd074d0bee21e843905f52afe28d81f70ab5149e29385d6836f06dc0e44a5b94ba29e40294a4d82d60a6411e4979843a009c0cd493992f22aea490c8b30b8118ee0a982350447000c0cd418f8c7616420bdc24101f608f202cc17b06de028402c882c8213062c48c40598212063c0bd858f172e1c6c050851712420e3c1dc83b31272015c2ce8775102220bc41587fb104e0644245811d081a09c42dd82231462242c3a7875b0eaa01dc34e88a90d6219b43708a27035a0ad42bb856906da155412980db0206130409d8058931f16cc5264921831e05ec49080a1172e163404382350282062c11e829d00ae16744c74921831e145c38d80a1104e20a4239c3690dc908ee1b4841900fe289a0c7c18f047511562d385f90bea07c4239418f8b4e05ec5cb858f0142063c48283b9076611542fa84738a9a0c8419384fd08e511562c783b30772169c5cb836f073311541cc858109360c8427f8473885617520c8c905047e0e7c282418f8b9a24142d38baf172e163c2c689210542026c1208191031e227c043800907b211cc2fa854d064e140c23ac3770b0111ce23a847300e12486482823f16d2141211dc0a1106504260bd8293120a14141a9858d021208740c7805301fa08ea084c2930a0a163c1648a41021224b238dc0a10f2519e638d855882f702840bd8792855b226c4598a5a844710340fc85c3055a1d64384892082f7088c0508153046a139c27685ff02f6021c053886082f708d403b86050c0e208c3fd8775102220ac417882d023a122c28b817b037204fc02b8a49082a1d6c3aa87570cda1c4c34a872901b6040c24f899d01960ce448f803d03f619e20bdc231046a1f2c28b848b0c0a20ac40887750c0e01dc0438415104e2e743f586e5047a2f4438e815f028e05ea111c0a10445270e08e89210fd61c0a4d4c56d157d17ae08884150bd611aa111c1530445263e4ac882e91332e943854223846a25ac04385910c0a0f6449c8898832b06540348222920b05ac14f823c9133164430283d9046a08c444c816b120924e614e81091271241630385ff04de24144c78099104a014a4c7c23f104a227a4acc51716922f1249cc5b3053a0a0411e823f02d60e742a6892b8a061602482c219004e256246bc3cf0c0a164a016c02d13511b0e16a864d86ae0074186455f8b0614fc28b82bd0ab609c439a823d1152057c5404545920a16e2288c53f16f109f62c182790a8a17920abc02d02ae066a06ec98f145902863a880a10f362e0427880dd0f4e09f43d284c70f3a14444484551822e103c2ee451184d20fc43c744c7879e24e21f8c11717c109f605084f104fa2cf43ce42bd8b2e145c33a427d814203743d387510f3613c45f18249887a16140c486ed132e02241f889c28313103421e85970eaa1c143b185b908ca15445a340dd8ea202843cd84f116722e1c2c6878f0f3218142ff879d0f4a05cc1258699081a0da43c8879512d6045c3d080dd046a2f0403b85990b3628b436486e10e0a104a06ec14102aa2f5c3cf40a18ea213c4050858d0b222e1c1e780dd145e092459c818911190926401855f1002201403f851081bb13c42c883cf170e02843a885df01ba200c5d98801100a224421e8265081e04444b5805708ce20242d1864d0e0103760b980a104921a6c36184f10b220f3c2c68b870ea2281c4488261057a25ac02b823f047a168c044815f159a131c4308857106e1de442e80dd0b0a10f429f841504fa09fc495835b0c91131e13080570b46131c43688850b0a10f429f899711ae178a263c26100ae168c1338bc9081a1f4443482ed0b7a147c2c1853f0dca1d3c2b988a9098d2b36432885917961d361b4899881471614051455f901e2f1c4064511881a299451b86e10b3a1d5402b85c3027e2ec20c4c75109e22ce4437886306d2054c5db823081bb21640888bbe814710f405140a18ea22e04050818901b9071628b8b50831313c45c3858d16de0f3c42c811d12d621740c488610bfe218c5f08231029a1f3c29f814102aa216c2458acc831313c42c68b6f079e0a942db8613170e21643a8818904e208fc11e816b038a216c28b851102a608c4137809b174a16cc38580fd14a617f2288c779106e06e40a6813f046a015c03b859d04e610545248a1f0eb60d6c1ac824f8cda2d920e2c75109e205541188235013600b400780490336071425d418989e216345b783cf054a16dc3098b8712d621742c38859056a1ab434a86a911661a9c3748a4900ae04fc14e87cf047e) (q (ReplayFast.packedGroup 6 0x12d2489c11712262122546c52b06512a162d38b7c94c715942b5825504a6032406580c70c3e06a2171c2e30711297602987cd14f1296e0258132804b00940614a47812a014a500c03100a527865a785ba89b7136426d823d03e2153a316c62d030527663d385850f35233646685830b0a21a24e3c7a70b061e824d2c5a70c0217d226bc4dd0d4a135a4d0c549093213724bbc86b0b0e220a4b9c4270a5a259a4a9c427083e2e724a7c65702e1253641a84f10f89236e4688a8491af22043028870919b233444348d18c22181c43c48cd8b0e21ba462c8c514022232462c5ff0c0a21da452c8630bfe218244fc20516312156401858710112146417858710510546285851f158205443e9484d886a242a424c565148d00b60168bf4908b00b44a640ed805a03b2420c02d169920f60168a5a885300b42144839805a2b9a412c02d16451ffe01689a4865300b41944213805a084a3f3c02d14b91f36016889e8f2f00b44bb46bd805a25ca339c02d12a518ee01688c4851300b414444e3805a236a029c02d00a5120601683ef06510d7e271835e858305b427483b705e2113426c849905822e721afc495138d0c8e27384e50f610c262b3851b15b50b7e5468427083e2e742d48b4885830b7c1af8308809f220c4358acd10be20c4178804f119a2b241f985808297194c04940518d7a1b4a027c57f05e20ec44668ac907d22eba016c84d009e2104028802d16f62142028c14b00a1013e16083230ce620943e6838f009e09c449643238c760c8c3ff8673104a1f343cb8051023a028424089a08f9b014427883d5129d1ed63058a208ce720f40288751104918ee016885110aa169c5fc43558cee0b921a9c53b0cdd0d4608f820f057104561ad8114864b23442ad4323982600b6016884c863b055448342c18fce2122016c02d02a60142016c051005a052e2788824805b00b43ff805102961632111c2c10445052e11882c10c75000600086730295014602887b4805b00b44ec8848805b01443da832506460c740168ba9027e1f3428f820506aa0d4c140890910a90d3e102851f16a100b641c884500a21ed41a8834f005a209241ccc030a2e16ec3a788f300a21ed445289d910922564048814110aa21340438839104a13c43a888d7107a2f0442049d98fce2132452cc030a2e16ec3aa871313b2229442449d99806232c4ac48a580a21ed41a8835502da137424488cb09411f9e02887b502da139c531477784160ac2219c51f0b750146028884c8863000c1854051914a27643ff820b11de10cc424805110a2182c2ff8265108221543f38117068b09dc4978aba80a310cc42488ef13b21ffc10588a506a60d541a2884500a2098c3e6851f08622b643cb88fb107210642e187570d2a156c29f8c0088631aa435688b30d2a170c2ad84150a7e2104302885480a31f9c1a288450b6e10cc42489d90ffe082c452817300a2013c3bb88410c0a2154151853f04ee2aa455d8b51048e1da428f8c090f2e1ac43e68589056a278408084308eef0d1442289d90ffe209427589ef180e1e5c5998838868b10cc42489d90ffe082c4528777068a122c28b855f10aa18144208aff0fce16745a589590b76287c0a0875b0eae0d6c1ac86b10cda1a542ad8415022e150415a89f916c92bfe1a98355050110ce47789d90ffe10cc4228aff0f9a09b413188510fce145c2ce85bb0eb61ac456c8797010222aa57fc8ef13b21ffc10588a515fe214430585ff1082215408b8be1107a2a6c4124aff886621141a8835518062bfc5a549d98b8a229430388550c1a21442cb861110820d441aa87cd0402147c20a85c30eae1a544ec88450abe2d2c4248aff8912307c26a49d98866239442448a593b2210451088a493b32bfc3ff89d90416308c3cb810f0b1e308441e82b90d52226c41283c915be20e2452cc230b1a05cc028804f0136209445282409847308c2c74c21984a163a57fcaff10aa163c2c68c21108220941de83c909ca20f441c884905fe13ac4224c218b1e0f3c41249d9904a30844ec88409843163c610883d184b0ef44124c218b1e308442a8aff0ffe091c3cb8c2387aa2092610c58f0b1a20941e484eb09ca20e442282ff109110ce26f8432983f1394412452f84c614ba60ec0810465306e13282329833056c5224c17810e22aa60ac8b31491304e4fa8850982322cc5364c0f8472137257fc35306aa2bfa606c6b11817045c15c4c09886601440b8823c980f0d441a783c905c60c22602c2090569300e191832506a60c741aa859d0b2e2ea4600c28110a92ffe0018192929f00d44a7443386a20d542194bfd84ca22425fdc15f13892fe61aa835310aa17fc2fa4bf792be2c741794bf582f629340294bf3879e0ee41794acb881a2d5a23bcacb133d11b623684770be92fc61e784e506252fbe0ee81d5030111fe1e9847e94f722a4479868105ba0bac53d4b098c362c225f6c87d0a2e22225f5c3130616139417b4be984161eea5f2c59712fd2f8e28b84a897b30f041ea82f297af17fc2d383418bae0d042ec4bcb8fb218143ee4bc98aca16ea5dfc7870c0a1df2542c80f0c0a201203dc07b15091bf614686fc959714fc5654bb784e2293a5dac52102921a425d9c5e703be178a5c6c89b11662e3232ac6490caa024a519caf714661a9a53ec415022e10f43b844318862) (ReplayFast.packedGroup 6 0x91c085c10b0f5202843e549f3881e01fc13b89f298a323bc132826d039e047403f840f18a2091c4258ba70fe61f642d18c538ee210e40854c51974e2a22626c63115db239c0554a89881e01fc4f9c11d13e5042e2d1811d081e042c10282b50d4e1aa435586af11e619a444d865b0e12240c06d8383081600e41668c3b0c66005c05449f3917e22ec4e6c6af0e1204744f94209823a2a2410489cc91771aac357865b0e1222ec0584a03841e0d6c50182b68217110408587710e062a9644d8a2a93e711ac57686a70d521aac479889b0cb62bac1c18a2b065e0b3461d493b857224ec06c44a785a60b342538818815f18cc05741cf87ae073c3d18c4f07ae1e8c47b879d0b6e27cc1328131175615442e9843d154a163a4f9c3d7039e1e8c4f98c4d189f1c6c3c44c4d98361e742db823304da04c43c58bab022e07f45bb8be1154b2a943cd4c4b8d5222fa624c26d056207f43c541cf87ae1e7462288f7081e073a47bc27700ae0cee13289f31835073e62283d70f3a073c3c48551087a311a0e7c1cf00ee31141eb879d0ed61e443ca820b06761e6c3c9800d04622a6c13287a11866015a19dc36906761b841be41cf988a0f5c3ce88f7039e1e2460d805717f32fe4623c79b0ea21e4a0e7c79f0ed61e44119826d04ca073c3c580570d4e1aa435781171656146c2d188f30d1e1c2420981ff187523de1eb88f713061e2247bcc4507ae1e742db817311ee0994098805700ca2fe44eec5d30f3627743c94c4587ae1e8a0e7c26d039e0ac2621c1db09811b6e31c86da9877179461d85e69883043c20c8672987f1ae416c43ef8bb20d041f7842a987b150c325440b88160d642354c3b88822e1261cc61d0c6a008a61bc6270dfd30ae0ae89aa8b3f14fc45488f30b3d2d76309892289672d745d1410b8882042a0eac46b03aa12ca12ec34d069617a207bc25901ee09725f3c117082a19ca5b8c8bf0eba2aea2a8c40f022e1dc42b7855094b72e145b885e481ef03dc06a473d841614fc39e82b6947713944f749c18b2e2f9c2cb89c09177017c23545518b46154402b8077183519ce45d8a6c8ce30b5c53944a58962175a214c01107110f5e05f842907ae222c4bf8a42817f28ec05f430186020bd205fc3d7085219c405f859109ca20d205fc42910c602042148879081e19c41eb858f0b22221c11a80bf0186019c0a0806f10de0da441a84eb17d6220416a848b094919c6445842993ee0f5c3398a43085220143dd867307ae164461087ed0ce2139441546d395261f4a338c2770b46082c3be883f10e614fc04886750ed21d9435886710d2a0ad42b08113020a0cc441584eb06ba21c43698a8102c6190a214c67307ae163c2148612925f122c5a544298ce60f5c2c8897f184224bc40087fb09ca13ac214880905ff201c17f880292ff02145bb8c2a925f19cc1eb85911842015c2d18277186e1394214892f087a25fc3b487670d621c2408b82b511fa082c3db492f925e1ee2214c591012e10a411f830114b6030261bc67307ae308402b82770b4630c4414843d12fe1d9c38488fd104d24be13b88690122082c08b892e986b082c2af4c3384162aa2214c097085130c60408066985f0fdc1bb4c2d80220e32615c38d002208d2614c2630fb519ce33988749323098c11946739016264461487c1010a1fcc1eb806710d612ac3b088b3046619cc52488889853264404283d700ce21ac60d8c2a984f122c5a1499181022642609c265046126461eb899100ce217c444824910d526461eb87c100ce08cc4358673822e2642033c097017e02f4033867295db10e45764a5b81e2296c15143d793ee0f5c60983d51069304e44583d787ae202c1ea87fa9777020447c43d787ae2eec4abc3d5105512964ab84a4977721d41ebc3d70f820f543d843d787ae0f041e68bbb184a307421e8c2718262182613c26d0f9e045c0fe8be097770f545dd8c27049220ca5ddcc210fe6168c13b8c27087a045c5dd4c2787aa22f21ebc3d71852309c615c43d18262222613c3d7184d30a6613885f010a045c4c88232984f21ac1da885e87af30a41eb824911110f5e1eb8c2698530f5c08b8c2713223072613c86b012e2b0a612c86b079a215a0f4c1e902e12b8621e811715c1308e0ac826e94af295c11a4c2184ca3072604c10502261892548c3491521042e085846687af0f5c0b68241016617321ebcc0910ea202c445811707ae24cc49b843d081e119c38086e911e6265c25580890fe608fc138808117ca2e7e60d888887af302443a880b022e222c3e083d710be0ed4042823310d610f44c88b9f111126465d3826d04ca1f643f981fd125e12aa1ebc8751016045c44587c106f2103c1eb8097048208fc0b78271010208cc11a8a570546099413188890fb2165c2de81fd1321307e21e8c13822e2e7a53ec59714f930261ea87fb07aa20ac1ea8835079a0f541e08829104e1ec421e8369022e103c105855108ce01dc381823311662f845368832980f2a4c4304a5781e2295a26dc16d17b2139c26d4c0380aa014a600c27717f322fc5fac75d09552e6e2d48b9a9783218c2c28856975f20d42c288289753200c12387b887f70fec4454b7d8a5212e2420c16d10812c861748b2096f7049c0908052969f22342c18884969b025c4ba4b2390f216144324aff911a16144364ae791aa))) (q (q (ReplayFast.packedGroup 6 0x62c040815d000a030c23d863b02de199234dc78d0f4a003460d4209839e09dc46482088afb05242a8c51b08ed08263c68c130f49073e10481cf18390f960a987c0839f08242cb81cf054e09ec13c8271014615f411683e50aa205043e0824b0f06212c0aa869b10fa192401c89868aa305041e9824b0aa21a6c3b687b302ba192437780390d210f961168597054e09ec13c827704e2028c35e84190b7a1d6c3aa86930d061c4c425823d02be057443e8bb50a4200e41f246bd847e08f404b88c70ce70f4c2c889db02be05cc0a0875b0d06060400e80c308f618ec0b7815d0ccb13d40088bea8afb232410445518d7a00bc09480c287cb05245928aef030206f40d78015162d08262cb81cf04e210642de87550e2608240a083e50da61e240aa879f0a42267c50587a087cb08240e782a704e208f40af8c4f0282165c20c85bd0eb61a0c3ca876b02ba1e7c5da803905ca18dc01081808413165c0e784190b7a1d54370875b0cda27e43ca876b055209ec13c827701b6036401c86450cca0df4068c3e506da03420e7c277039e23bc0ea857d0fe907561328c28839f09dc477817d04ee1fcc15382710146098c3ec8597083216f43ad868307a608f40af8081046a05040858181003a057406187d50c76157c0b787d682fb1e34131878a8217054c0ac87a88147028c47785df054a075443b83d70f3a043c08587bb02fa073c588887483ab177c15280a311de0f5c3ce810b0f7605f462081cf84e209dc3f6826510ee043c2cb841900fe16f4626875a82fb21d4050882a8217028c15285df07ae1e741bc82470216073c0be87d302e6075443b813100fe315a0eac5df054a028c1eb879d048e042c620417d84da05f20e7c9fb0bbe0a941bc80a307ae1e74123810b039e05f6620887682170a942ef83d701461e7412382770fda23bc132826310ee1f4c087859703fa106459840a382fa19cc0ea80a3021608242a846538f8228243ec4551823a050444488b710961f042d18a09046a1f6403b840f18a508260be810b0ce6177c15283d70da62a220bec2a50bbe0f5c3d1810b8ce6194c02b817d02160a942ef83d713e62fe43c4410b82fa194c02b8673014607540a082a50bbe0f5c104823500ee1f844b48551069610e408547e1854a177c5f3420982fa0a942ef83d7189d05f6329817d0fc219cc05181d502820a942ef83d706f208d403b8af7041227341fe813117551f8615285df07ae1e4405187a50ed605f432980570b4619cc0ea8141046208d44b48c4900ee1e2c35386a9022e103c4798b2b0cd2036c01c803b187505f632980a303aa050415285df07ae0de4123817d0f4a08c44b4878b0262052408b8bab0f3e2f844ee4653814607540a082a50bbe0f5c3294673814607542ef82a507ae19cc3f048b79112304c3f947e184ee1fcc0a08c1311111b4e12387a28ce709dc2ef805702820a94329c23104ca2f9c3d240a383aa050405186730b2e1b4a051c65303aa19cc20689c10882028c43582470f82212c08e8597028208d403b87eb0d521964381876108d61f842f2855505691f86123827104f208f411f8a7902d6022402980a900aa18ca339c653054a177c62246538b2e07540a086730ca61b4e45b811d081a165c13c827b149a08d456287e108d601dc21e87eb14ea1aa432c836d163227ac03186548ce710342cb85b703aa0504329811d138219cc11a80770fd61aa438187610da5194e2db82a50bbe0f5c46741d58bbe0a941bc81cf03aa194c1eb87a5054a2f9e3098abd814e1632329c5df054a0de40ea81cf07ae194c467c2490f3629b43c9477184c6233a329c653081a165c2ef82a506f207540e7811d138219cc2de874f0eb61d6447986b10e121b4e2f282b50aaa11aa32ac0170ca919ce051840d0b2e177c15382770bc21fcc2de852f0eae1a54339851f0ab519ce1528abc8ca7177c152837903aa0f5c33986d3081a165c08e8a4d08d6194c0318770957b1f4453687ca8ca71f8421e840d023a2b1413d85970b7a1d6c3aa86310dc22bac03d82e50ca6024c55e4a6d877a290a526c40d18221c0a3b8c5bd116a2c62369c5df054a0de40ea83d70da619ce3398249188d1b4e2cb88b68ce707540e783d70f4a1e24206867304ee015c536875b0d62045c15c81fd0a5e1e2a339c3d7039e1b4a0eac1cf07ae19cc0ea827104ee0aa43d18247109620743c188890fe61f042cb840d0146242c536886b0bc21d3c3aa8a79047a293445486e100a6057c0b6807b00aa220c172861f092613020eacc45023a20743c188890b2e10343b88439088229b43a7875b0eb223cc35887090bca075415a467387ae073c5f3867318aa1e8c444840d14da1d6c358889e98ab09dc3ec813f0fe53146334865897cf0f5c0e787a30f8201fc44487eb0d522b62339c6d3023a103c33988888da72f9c3d241cf87ae073c6288c55021e04c447b86d3048e1eec504896b0fa621cc10282b50d4e23cc55d8bfd00ad1b4e08786d3162328244b587d310e6081455482af00ae1aa4132894904620554588851b10e11b4e03f86d318af23bc13287ed0b46043c3dd81fd055e1aa433486a711e61df440b85b700ca17941fe893b0206036c065803900762e1262acc5110e9111e390844698a3073c1eb811d11de09b41328c5100ae168c13b807f081e1dc41a5843913e6) (ReplayFast.packedGroup 6 0x11143d0469f93ee1e4a34cc833105a1f2c222c2050abd05f6051817d138205f42228a3f01451466619887a830b30cc3eb4021829207f413b851b0ebe1aa435586ad0d1e19fc34a81ff037e06142b1833300421b6c1ae4445814605f400684450c16177c28c882f04162aa402b858d0b5a1a7a339c5a90b560ca2247ca8d0f951116105882d0eea20444118699014605f4305800d0b1a13d451084bd094623dc1b486730562007c35386a90dd223cc19d80570b46240c24785e71146111454883968ce7082c33946eb883e0ca228cc51912611a7e609826509491a66051817d0c1616dc4ed87e089c720ec1b48349069a0d2c55644af801a31020e6c10f00fe138c463417d82fa073425780a28ce719cc35582b08ce7196c33f8ab08ccb09c433288c882fb07340be871f014519c616682d3093d05f61c0817c8a332fcc155417d839a05f43c485190145197e04080c282fb05f41058597001a0b0415841838a2e16e43ad86830042060a0bec27704e2165c0e6800d014608f40af817d07a62324477822d0bd105f610588c70eb61a0c0bf8141046a08c403b817d17be05243cd879f07720e6a2a8c10b046108261318c1c839b07343e182090f7d138e32f80aa841314fc2cb86990b761d3c45488f301222a5c02b8271047a057c54087bd0ee20d3c3d441cd839a08241c088848413073400680a304162aa402b838109c615f410444e383aa23ba1c0c59706ab2b64160c8b5118d09f61aa8166839b09f411a815d04fa08d40a081cd0f861efc3fb87bc839b028c0e683cf04fa08cc00680d700ce0b04442887f041630cc2be81d500ad0b061198235001a028c2cb82c110f60e04105851704e216ec339823c84fb0034051827d167e041441987b1041614fc554805716a21dc428f87ca84fb09f404080d685d7082c55342c1841614fc2af8c3316a2015c28f82630fa909f60408788839b092c1e9878901af1e943d08c350f3d003634f800d1062091c3e0827d14121f644258783103a028c2ef82a5040a1544441816d09d2138c160823d048205ec0f282eb10d609c40448c1b046a0da43f982a3028205541cb85a3039a21f437886eb0a36123c06b4551848e1f0450487d9040a16dc0878345116e05040aa855110f9079611e817b02a6304c15181e517fd111e09f8b290fe509f6006809d0d3e222412387c1014611744188987139a091c3e08155046a01dc2cb884b0f0619c42dd874f0eb61d54479866d0dc2024454b82dd04fa1fcc13d82a9027e1f6420c80d901b629941f18039088d19c62cb8670930f1a7c0068831013a222412387c1014621f44c389cd910605b416089188ce3147c3ec87710ce21fca34fc0a30d3e182c4e6836f172e282451e83cf105e1f2c416853f040a146c15e84770e6a05044798c130122015a4e6c00d048e028c34f89c1947a1d961e787b08ec7304c02b469f801a177c04e80a30d3e0284467882f1066165c4c3882d08020ee4392c74d10511a7e12387c30d3e1c7e24187b08d3f091c3df87530d33165c377851f0f521dc402b8671918e09dc49c45e982de18ec0e1451d805e030a15ec2051201092e27a8590801b0af44fb82bd17760032089c3d3073504164418b3f105d003600682bd020a028c089824b014617a425185190ce221f4418888915261f640408c1b0a3a1fcc0e685a303fa028c1e8802b0186040415a86a70d5223cc34789490bce110c222814910961e0c40e851b027a07fc32240d78d621a7c34982b5037e302406b861f04560952338c3d3090628f441945e9910622142d0c60b13b5044e15e80a30496003415e81050702028c28c808109460a942db82350466044c418851d02de08f414c8c228a3b0f4431d80bd018602545004113846a05042cb80a3090620443ba882d0416145c5a8853b0a8616ec3a7875b0eaa23cc3588713149e044c33884a88a331f0419183d30b21128e435848310510e062cb87bf0f02211c40d887b10d2082c28b81e10a76150c1c08235028216ec50f874f0eb61d5447986b10e26293c15a84a90886111403084a287030da440d87810b2e01dc20c88c70e9e1d6c3aa88f30d621b8452781130ce20e021ddc3d30801070e00280c2820b0af408281c30775143620b82d706f50eee44489f717762a4c3ec87c103fa15f443e424b877630c2089c1131809041615e800d01460f4c51e810502e62dbc200824b0d3220cc4c3881910861472082c0a3057a0f4c51e800d020a070c104c87f167e20ca0e1c00d041105de16782d3097d041605183d3147a11744c38785103e213c3e1820b038604145418bfb10d90416105853f03862a0c0af817702c608f40bd84770a1a14640828abb0bd2015c5398299180504163b487650d621a5415a8561020a044c50941c38a7e1c94454871f0d621cd43b182b50ab615840b48a97022614641ae85a10385261e28b8752857b0af43d1471b82da26b41dc8918857b1c6c15e48cf89ce26b45f984e28a3b165c54b87530ec2147428788b30d921fb620285bc857b028c3c482bd0fc31e9454a8a3c857b028c15e86bd8f421a6e2418792857b165c0068a97057a1d8458a878c857b082c15e879f0ea61dc428f878a8413165c104874f118d08264798a96839f147c484400d839e09dc13880a304121a6c33287f3001a2e7a332c23f07a608f44ed80970b22)) (q (ReplayFast.packedGroup 6 0x28243ec82050bbe0a9400682b70d4e23cc05180f782da07942e640a391062aec19d87f2813309dc5fe87f280d3003c2ef81090b06161403486db153625ac3d840698f7225ac466400f8416008403480a30ad2026400782a310e9003e05185df004200b403483fb0b06220c04c80f70fe615ac12381730b6e02741bc88af0d4e1aa4418869d12920bc41db8995089a0674086887d06121f6413682df02b208dc00780090232072c2e78064823311ec218410d82ba2b9a07bc26501ed026605180690b06220c2ef83fb005a0de4152827104ee2e9c3f985ad013218541f740a380d205140c18119021a1fcc2d180a30042091c105802d115e1a9c355883111e619fc17883b70bce179421a8537128e0e94270857f10fa13740af817f028205244b487d8821b1fcc40e878310d600842d182470416043c457807f139e1a9c35486ab011e23cc334889b0cb6240c2f385e5021a110c12e8b8507060ce406d4119830601a4051802d04ca046407bc099053216b441882f1076e113407b81690bae176c213846f173a29ac24c8507181d05a62808b9d0a6606d208cc18300d20514435811905360a640298055004200b413285ad048e082c087807f056e1aa444d883102d213844a1869e82d30084123810f04160adc35686950d52252444d86a711e601fc4e7808f011a0da4425881d0f06028c22e802d10fa299419a816907fa097420385db0a860b4c285827c82330084034886b005a09942d68183097a212c40e8783028a091c105809d06f2029412c8ba5185e06741228581021e01fc0af8495056e273c43e86ad011e30f408c418380d20084123820b1106060c55487f2830701a44418145014609e41c7818305360a64029805508ba14fc01082470416043c15b86a70d5a167c34a82ed0d660cc213cc069110605144358021048e082c087807f056e273c39e86a70722167a0a2c2770fe60b9413880a300d200b40a28099814a20c417883b7089a035404c80f914d50516172802d0b5a0de413880a5185e160424a8021013a2e94122815f00d221ac034884b103a1e0c17284bd04f209ec43e81198042082c0a2802100fe0da4123820b0dce1bc43a0833506fa05a42038119123a197400f862c828b01fc12386310d060e04086817f028a228a172c2770fe609c40c1c069005a099405280c5005a16b401082470416220c29f810f030601fc2ed83fd1275060e105850b0ab611143a0411986d2091c08c833505ca1c941c940698042082c01685df021215a42c1833b0fe609dc03481830f6a2a6c41582a395aa23c20c1c5df004200b408485830b0a0cec3f9827700d215a412388af0d522ad42514069841623343da887311e220bc3548ab9129221ec1848a930fad00b60c185830bbe0a9435e83fb110622ec3e0816d047a05ec0a9802d054607c45ca8830805b05b4016806909d220c245dc1830d7a22242b2835500411af60c185850bbe0a9435e88bb0e961ee4467ca9b0f6122ee35e81830b06177c46686db8f7e1d4441746bd8042060c2b286bd0b0a1b6c54d835510651b6e2b2835510d91af601081830aca177c1aa8b4e80431af401085850bbe22ec01086bd0b0a160c36d46bd8042177c35e46db916e21a44cd86da89b7136c4d64113922a044c30948bb87f630c44998830916f0f0461844a389462c8a3a5c8cf0c262e5a36dc86b13de20a235ec9c713b227fc3d1469f892a1d2a12ec407082e0972327c36b0c9d008634f89f702121f0400686db0fe61a7c051845d0306042435e8bbb004221f23b4c3690ed115f6100857c8fc3047c50147698ad22c0212ec25d14b503ee07d8a568237046c45d47638b0a29f22cfc5830b3d0b4e1698b1e800f0f04003472580362a4236fc1270dbd1c7e30089728db71a7c61081828d7b2a4c3ec469f82121e8a198c55b0ac20cc41ae42b18132014a0c1c18305610f7e0448381821e01fc05542118422014a172c9a707be02b20c1c00d05ca3104172818304ee165c084800d0fe6043c463875b0d620ae4102813f0fb10b960c1810913ee1e8a158c1091111060e084888902121f041c081090f82060c0848bbb0f45060e084800d10fa2fb442587830416165c09a8a1f0eb61ac415882b904e2018411e82e502be106431b8182888b1ac456c417d8a7e07141058136821305f408480a3088a11de305836e888b05f408480a309da09442c883bb10661e4c1dc85970e49062e2cb89988213062c222810910f5111605184450c162e5c0be41098316028c222860b02fa003451085a1054a1634504810917a62aa402b418b814611140be818b08ed1a661e789e888ef182c5cb8477105d131e087807f139d04260848c128317062c22244af89fe126a23bc4f1098d062e051860b02fa09442c68a0903161f2c102851b08ee19d40a085a30ec5062e1388277047a015c0c58c1284fb127c2ad855905ae083c58441378a7e145c2cb81350fee157c5a2874f041e07ec1a388a911e62a0c2f28019026e09f2222c44502fa028c34c817d001a028c2ef869f0d7a015c13b84ae8d3f015c0488af50ed11a6634c82510d3d1af646788848d3f177c467882e8d3304fc1288698888b05f4051844500ae1a7c0be89f70d7a028a34fc5a302fa02443b088b30db627dc34f46db962621fa34fc6610f49111609f869f13ee120c3d2879f0f16) (ReplayFast.packedGroup 6 0x9b408e87a9040a2f82084c1cb00d20a640358247013a02642db82a504ca23dc3f9813115ee07845d586a910ae0ff444d810900fe296214cc5df053108de1e4893c813304142ef8069054a184c04c84eb0b190266082823709e2177c03482a50c262c740b9800d10c2216c5cb809910b908de034810500d60a8c1e48236856f165c33042a3801a218442d88590f6e165c28b8247165901a60828a3f00d102466198b03155101a60828b3f00d21fcc035810505460f3c15b8ae90d4e23cc0488a9911090ade08283cf0b4604140358ae90d4e1aa447988b30122198454c887a821b06e4137406984c601ac082810f00d207543ea810d04a21ea2034c10504a20414151820505721ab434a86a911662524034887f0f86146c0a481130ac60af4254801d06ae14fc16a8bf1110901a6082896300d2120c43d42a3820a01ac04e82470142120c3e186ef0ea61efa082c10510610a6e2d180c70882264c12a40938caa024c0cf865106fe094a13ec73f0f81062e035824703161f020f0c2770535060e1028344826f003442f411990ca21a457b875d01210416082873f030504160f08137020a060c2ef87b5076604641cd82f4826f09f408281e10f6a177c00687b706e20ecc4af8923026e0b7c27a427d80d6078413e810505460adc3f982470bbe060c4158b71105e0ecc1b881370b22248c16fc4cb0b02171c5af42b783060ecc1b88c13010e10a2151c1e10f6a04120f0c10500d60cec0f087f285371f9425541e183c21ec441482471706300441542999646042442c41e18bbe2ebc0f0427d91ee041213dc5250a2a1b4213cc08718310416082883084bb09bc47741e5829a241a0c5c00d02d31cfc42f4145828a2222089c14902d10416419811303160c7408281e5046f177c1528a4283cb04140c5811300d60ecc0f287f304ee08dc3dd87630f7108de13b82f304ba137c24a84d50a6e08da12ec24704ee177c466882b146610f4414424b892212fa11bc5970bbe043c11b82b30d4e1aa447988b30bca21245914237854a091c5d487630f7507961d981e5183e20a20f2c7bb0ee21f4c0fe8247021e0ae435488b30bde20aa082c18b078a044c200810503160f140c58113073608dc60b81e4846f044c1cd87f300d6091c13b8236820b062c08983c50736041211bc59705d620ba082c771020a01a43e541e58f7e01a43d4418b80d6209c0848569031507860848826839700343db4183801a209a0bec15f1785044e089883282d307f44534113905a0514089806b02fa1ec40b4896b105d05a64148597097a05a4570882a82fb177c152818316ba165c04e81cb0e360784138817d021e2daa0f0c923076616441b8823d099e2b3c46f41cb8e7e1efa0c1c4bd05ea237c1d985df026e0dc4567892282fb305c3d44169878a1cfc1254145821a01aa09bc3b302330dc446f8ac907d212ca089c1130bbe0a9408c8583001a1d2c42e41198226042442d810910c2177c152874b02fa2172089c06b001a218442d87b7021b165c28b8a5515b1020e041846881af0e142568580817f052428d875f117212a2035c00d00d6035c05f885f0c561f0205fc0d700d60034152810d017e0f34315897f0f8502fe2ef87b710c2136c2d0885d0b0602fa086c00d01ae01ac2ef82a50b6e165c086808511620f34486823500ce23ec31581410f7a1bbc30985bb01321d543df871309ca12840ac82f309121ea42f48a71069d04362ef82a50f6e136c42e858307ae0eec04c885a81af01ac00687990f46028e3c48b870f2502662c1813680d700342ef82a500d60264051885f1112021411a80d718620fec1eb84251859035e2ef83b5078e0fec1eb40a3813200342ef82a5014616841eb80d701ef0f344bf40d7916e2f02051c00d00d6026405185df054a21844428085116224341e688fb000e08d430984e510fe082c57f82f302b210a433287db0bd215fc28d84dd0a6e0af40f087370ada252456d40a38bbe0a942c183d70b42218404288fb046a21fc0ac857d0fb50266006806b0f321e8c3d2820b01320ecc0438b7711e902665c1879d0f36021c1f8823280d7028c2db800d0bbe0a9403583d70c26161404c885f07f60ed461840998b1e0f04612406b814602642db800d0bbe0a9403580d711f6217a06bc11311f62172035c0a30132165c00685df00d6207442f8783110622b443e820b010a0f1c3ec823500ce2d2c4b18bb5069e2d042f4886b07f612343a7833300b6150c11e88f314e62eda035c59707a6035c042823500ce01ac43d88670416120c2c2842902b20bcc2bf87d50bd2147c11e84dd04e214dc0f0406b87a6021403382350466165c2db85df054a03dc241842902b20bcc2bf83730bd209bc11e817b09ba09c414c805308b614dc31d80c300d611fc1fe85bd0e9e1d5447987130bca161418487d081ef021411a814107a6019c2cb81730496082c28b8a1f0b760d5c3aa871309520b540158bea81af217424188268147026400687990f461e842db85df054a1a6c52183c90f25026604c808111f2026404080690a7e082c0e288ab0fa902660068799097a16dc06b80690f16056c48340698a7e0d3a00dc01b0032130a016c10f15b22c0c15c402191d20e02007c6f90c6e008a006c00f005a177c15280690f8200342c180f7110500360108069005a003c3e0810f0132))))) (q (q (q (ReplayFast.packedGroup 6 0x9e414586011111093e436860104ca0d042eb85d904b2140437541cd881e03620dbc2590bee0d042ec85070901038e2d385b30fe9005e41d80e28013013c00b8009036d06b648282848013005c3f9827504e600242ca81cd049e0b3c1aa804f0f761ecc3b6811d081a242c2de87550eb21b843848b3b0c921ec437d81ad15be1ee20d6c40d071e2a6c55c844b0f7e1ef437781ad09162f52167c87516661f02127c1cd0012005c3f98595049e0d540e4c1c90f71093e0e680090b2a23ac1aa87c0839b002413881cd047e02244828595013a0b3c2db82a50c2e21d4282811d081a21320e6c271047e005c3f981cd11d6212c12741cd920a027414281cc85d705040aa895910f90a16302850504bb114c04d424f84e2002411f890502e6005c3f982730b5e16c42db82a511d60ac43c18b9d00aa0f94477832b046a01dc137810f162610640dc824f0eb507360e4886a8013005c004804f036f222c3f981b7039a16dc1528a6d106906de027888b0fe616740db81cd90de07261b48a24836f118c1aa804f1299002600b87f304ea09cc138823f0112002412381cc8013072411f80890fe60a142ce825d001206dc3dc87bb05cb01fc51b41b7813a0b3a004c1b9047e0224152809d021608d403b810f026200240db87bb0f661fac4e1865906b60b4631980a8836f1d4448282b104321bd41b2833f064206da167c059039909762db82a504b90a9e11f85f9073e163a142c09d04f218142fc81d788a624b20e4c7f30b3a013c3c1884b021e01fc58984190eb61d543ac86b10cda1b8438480db01b2299401b80cb039221d414c846b0896016c39041c990d611740eb82e515b21f040a68a0b120a29742a6821909fa141c0e4427b848e2c6a0ebc7d908ba0e3c17285370a3e08144f0401784e2005c1a5884b03ae20fc08e807f0531075e02788530b660d2c1a4827910760da403f841917ba15945c5418b87ea249a00bc10f002d039e140895d124d038e40a877b1239017e2d985f714a6096200bc24d04e2013c04e801701ce091c03f841901c61fac14c86590e0603ac235823f011202a400a805f1366077c0eb818b103a1ebc02c88208317106403f87eb0e0611ac32c80a900be0a640c58369086e1b9413d86390045062e03f804f0316149428a8285020a2362142c75b0eaa19b43708729145a06b44d880d10cce09ea0c5c41900fe170c37287550eae15bc168857306d61b84337844b065e246a071c04f002e039c153841900fe09c40c5836914ca266437286dd0dce15942cc859b0a4a1ba433680d901c608fc04482cf132d074e52985f68317106403f824d04e2062c28f85c30eb619b406c80db01c600e44d984190b861d5c34a81d283c3141c0bc41d383be156a073c41900fe0a14126804f03a6073407381e0859f11241cb86f7059e1b22172c87514ee21aa171c28b10d5005e027809d002e091c29782ac85bf106403f88c70b2a261406280d90cd61b8451542ad8fba1f6402c87a8802f09c415686a9002e074c15c42ad883201fc027889b0fd62994151c4190cd222cc06c88c7018a16544c287dd0fa61f445e5828a802f106403f8017050b0ae4354805d913622cc3984017839a005c20c807f050a1d6c3aa86310cda1b8405880db0706017419c8b64850b073400b841900fe231c2e18a2b0dce18c433680b101b6017419e8b64839b07342b782fa83c3106403f82850d42078432c8aeb0162017432442998fd61c0c3d542798c0a0a2a13bc59b080a193a0c5c7830f0e1df45df818b0ef507864598105113616f42e182ad1616166419b8622831716cc14541058b361fb2035c9410b2e213a027c18b009d01a604382e2809f23bc03488750bbe041408c81cb00d6043c084837904ca07843f98345009d04160348109020a0ec44358119039601ac08788ef03c304640348ba704ca0ad45fa87f28397082c10286528317041408c8109078610940c1c08708d104de2d682650bb50466084810502320b840348889026e21d41bc806b031605143e0824703062bdc35388f317ca2b340438388830701ac0348105021204640c581450f82091c444813710ea09dc3f982790fb207f40c18b1883170424034888900d604dc43a811d0b2e04142ef83b110d60fec21e8bbd0212046403482770fe609e43ec8069026e21d40848105076221ac21e888900d6047420a88c30e0622cc0c2c51f0b8504de03488890232041408483c30b2e01ac0a281370f82091c1758c2b110504de03488890232041408483c300d604dc3ec810f028a1f0412381fd0572060e35686950a3e05744d588e5110505162778155010e2d6a08cc06910fa04643ec8109028a07943e0414580d2051209bc2770fe6021c4c8411980d222244b1875b0d620464084806b11c209f208cc069031504260348136817f0f2427582e1061e00140018b5a8133120c048c919012205c2034c06911dd024648c804d03da24b2034c10501220ef45b7809904ca1fcc13b82a500d201ac04e8131021e09b40828091077a16dc2c8858f09d613942e9806517460b540848247030a02fc28c41098f52060c3df4091820a01ac04e8091014202640348b6f07920a64006826510ae07843f940918396041408483c9013201a4035826504da164447b87f309ca024408c81e110e5072e04c806900d60a941238ba90f76) (q (ReplayFast.packedGroup 6 0x23412387c1009e0a9404e816502da282c14e87cd0fe6053c0f5830712321f040b681fb12a6259c5048a0b0f9a0ffc4828451134a0f941af81950a6a13241b08581073a11f20fdc54909322e6c4d085f50746135a0a7c2470f82043c004804f013a16745b5814f0559059604682470f8224140278379013a07ec0f5830702ca27942fa8451089e2354257847482cb023404e82470f8211740fd81eb009e0c1c12687cd00aa0a743f98a09055a072c441881d10961e0c03f85d507fa109c20f8b9d09ee097403f810f00121b9c371866d066e036c08180c9019600ec48e88970a82059212ec41f084e2e741fe8a6506fa21ac1b384510b02140c4d2424d84ba08fa0fdc84b0f0601fc08780090832093414e87cd0fe601542ce8b1316522dac3ad86b10cda0ad406d810303f60ce4568424d920a08fc2828089086a1144435897717122992046c2a5013a0234098807f021e0024027837910ea103c069830705661aa435586ad0d5e19a432d86950e12036c1c080b111fa11ac01b81cb0516022400e843506ae1f342fa845500e214dc1ff821f04da0c92069c87500fe00240108c4a811b0a1402782e3060e0de4069808d084e107c5ce837717350236171804f060e0a142ec8967049a17d42a4808d04da14d424a883109c22b1a046c2e30e3e0232126c2e312ce013c1838009021e01fc14280d310d612f440e884b086a113c22988d5067621f402a808d173a13dc24c852b067e1f642038417040a1b2415786bf0c6a1a9c35486ab0dd2252432d80b105de008c1848706811b21f417189670a16013c1838009021e01fc14280d310d6212c3c1832b049a1f6410282af0d521aac44d89490cb629941c084070112023416983ff15b61f02069c4510bea15244a984510bea15244c087cd053a0a8417e80d317390bf6228836108fa0edc4184165833e0594325428585c601fc0878009061e21ac14283fd03960bf2142c285053e0c3c4bb886b1106013c171830712ce142c1a8835513ca17d21aac50b0f9a01541b4881d10961e0c027830708ba01fc0878009086a113c5698b9d011e13dc29584ff0fb20cfc1028407082e0abc48e86c90d5a150436a869516cd0d4614287cd00aa0a7c187886b06d225dc441881d0f06013c171830700fe043c00483210e3e09342a6887d0fb217d41028435055e2b4c35486ab011a252432d872b133e02c40a38c38850b0c3c435836912ee013c171830700fe043c142430f809e0b8c183807f021e002422889810bea0a7c2a6832709fa140c18785d507fa09b419fc7d9040a0abc19f858085c701fc08780091112106415982c10d5216542ce889b0fe6299414e82e28677014c3e6854b0bed0bf6157833b0d5106a61d682fd05e9052e1be807b06d6052c0d442c185820aca154c29d05510d3e11f8241053e05c21a2c29d04790cf60f7823c804322243f588748013013c010809d067a002412387c505a3028441a40098012013c19e802105a2103c127c8790b1e0f3c41a4009867a013c0048021111a09c446288ef04da1f74127889e85a301fc1688271047e02241c086590677226c53242d185a20084027886f00122234152833d0c160cec2e988ee8677223419d8379013a04c4032875110690cfe1b3889c867b0084027888a866f043c03f80d885f725342c642d18042013c437888b0b1e0ef441a42a98bfe17e45b4897c849b109c299896681c713c42c54021809e02740048021048e07ac18382a904e2038c132826d0fe60ab41398275054e093417842a7847e02240278307013a212c40e87830f8201fc505890504ba103c15382d10e1a18c433680a901b600e431942d1881e23f4447846b086a26342fe84f70a990a9e3e0890500fe1e0c425823f011221ac52e80550c521bfc153870d0c620b42153c07f009e23f4225863307c60bec054425d854e21d4300825d0bf1038e11880e307c907ae44480590f8506de1ad846a81c717fc0f54021836e00840714331978e2dcc27883d883d717dc2ec83ed0682175c27e832883af141c0f5854c8043013c183838f04e2027417881cb03ae180443a8b190d56196c01041d7813a09c41c7804f060e0bc40e585f90662075c43a4331809e0c1c58c890f05150c7639c855c861f0d042eb84fd17390bee62881cc850b17e421a88e715a5038e004884f0f0a06dc1c78271111208fc04482850b6216bc0718af904e60cac17d811d00fe0e0420786590cb619a4355889f06a22d9217dc009009e231455e41ad835a08fa142c09d00122224138823f174a0224027884f0f0a0a1408e830f0fea09cc17d430f801209c44c287db0702272c44f4285847a08fc43b88c50bee163432b84cd050a05c217dc07f0702103c32c865b0cd21aac382889f06a2104c5b242a79302093443a41b784e2013c04e81b7060e0a9c43582f18bfe08fc5b485f8854f06dc13882a6859f0dac1be42a7809e0c1c126898110ea072c58c824f8d56196c127417f829205fa145c5f904f310d447e424f87be08fa0a1c14302c2191a126c5ff054d06de0db824d001221b4444800906f20a9404e88eb03aa1d4441941d5826210b403241b78fe6093c087800901c607541388265036e17fc43a8271014a03140e58b190d5219a403f81cc83ab00241388877023a23bc0ea889f0d5601fc32d8aec849f00240718271049e) (ReplayFast.packedGroup 6 0xf243d8408f929e2462038c73f0065017e0438a30806701942ef80010f9e00cc49a8073114900ce00080650f6e017c04e8033066209444134033800201943db836f00be043c3e7809d10c200cc01bc58d0b1e13c41ec80370359017e00080650f6e01c42ff805e80e300043e785df10c201c449a8073882a003a038c00100ca017c3db4065800209f442f405f8002038c413400f8a3e003c44f403784e20a7415987f30af21aa2019c8610a42216a011c6051431008616b819880130a7402f4001809e02740008009048e1f14168888a80130004027802110f2008c41a811d00120acc35489491136222c039888d00662b7c43740338f8a2ae454d8881110e1cac54987dc8047013c000802110f205cc08e800905661abc384840b0d56196c354889b0cd21a9c02780011042214c03f840f039a036c47e80b1134e1f841c18a2b07c6008c31986350c7a1adc364803d05b6123428981a10a7a13ea010c001009e00cc010888b013a026441a40338002013c445825110690086000804f11160ee422e8009144216444628a110f8a1ddc35488b3106a2cfc4408517164d003e45a85c280030de404e800f0042091c0008033006e07ac03285ff0151019602c86050d321ec2019c00f013a008402c8247009e00041bc82a5006604c401b81eb060e17fc178845505520a8422b83e900c900de007809d0042016412380010f720da40e48071053a015a019c09d00b2091c30287650b1d00060078021013a016412388cf001e02740108059048e23ac3dd83790f7e0d3c00081eb0bfe11541cf8b728003103c3d7876d00fe043c00489c30fd61aa438e87b1056a2ae410285570aaa1ef4372848b17a215a41b68b6100010086004810f00fe00dc0498021001e0de4152809d011e25ac05485ff03aa00cc052897c8153163c3f1858c811f02a40078093006e013c1bc809d05ee031418382f106620a8404740c5881e0024087807f00420de404e80a70566164435486ab0d5e0f6444d865b0e120e0c05886c308d502a60078009021e01fc01b80930042013c1bc809d10ee0c1c1788331178e0a7c4158be909ca2b72049c00f015201fc0878009153600840698037001e013c054896b153620ac2078009021e01fc010858d014e0c1c3d8820b0126274421a84cd0be902a603f810f001202a4062834f011227ac32d86ab05650316004810f00fe00dc010800f009e1d4406280d38bfe20ca062c3790b1e16341b780a7060e0e6422a40a9801e00dc027810f015220ac5f483bd157216445b9858f11ae029c20c80ad8a2e2d5a054c037001e1d4441540a58112082c263409392220aca046c07f032d00de0078605009e01fc08780090b1e16341e78037172e137c04683070f6220b410582af13a21aac0af84cd0cfe2694236817f089e259c3e58533091d023603f810f001200840534037809e003c302858d0b1e0f3c475809d006e01cc053830705e20aa415087cd0fe60154046808f81360d3a046c36900fe043c0048477141220bc41187cb10a220b410282af13a21a9c35486ab02be22a444d865b15020cd455583810a72150404780ac80e701fc0878009004100de00786050b1e0f3c475882880671f0c010c41905660b0455286a8801f008403f810f0012013c1bc809d0f06212c40e8037048e1f040398875081e023450482ad03960ad441886a70d521aac357869d0cd2226c32d8709066e036c1c18a2b11fa11ac06280e507c600e416a843506ae029414e87cd0fe600cc064800f071e0f6c18986a50615003e049844b001e02a2052c10f00120ad4356804f060e029411e85fd0fe6057c29b82a7033e192a046c2a50c2d01ce04e8021006e091c30081eb0f8201cc0b68a0b053a1f340a787f280e702740108037048e18040f5804f0f8224140878009110601cc14e85f10f9a1fcc0a7859d144a08e41758b6b06ce0da4156886b0432009c0d4819a80e7106412387c1103a212c3c1807f021e0024027809d047e01c42bb85690ade15cc1b58369118e2dac435874f0eb60ab4158869d11521ac4336813f088e015415a833701b61fcc0e880c70672094c48e81ab0c7d01c620c824700fe043c027809d06fa289437286e10fe6147c3aa82df055900de40e884b0f0601fc0878009009e0a9404e82b30d4e1aa435586af0d3a19a444d865b0e120234098887501a60e0405888fd0826103c08d81cd060e022403980e9003a10d406d846b070628ac01b883106ae0b5409c83ff02ca0a743e687f300e2087c0dc863f045229940a5825282cb09142fe84d3099a0c3209cc35705661aa433480db006e0074355867f0d4e1a7440e8783054a220c0b2817302e20a743e687f300e2087c0dc863f02c208a4310813904a505c612285fd03de05c20b2c81d0f061f040118a090c6a25f412087d90d6e18743f9815f05b6051c323408d80fe002408782b30d5222cc44d804f08ba180444484191626170c53287f30a3e0a741514021811a091c3e08905054a0274010816d14160a743e687f3029e07ac504883109d2054c0ca4021811a059443a840f048e1f040878009009e0de404e802114120ab422a8205086a283c2334021811a220c0b28875081e091c3e0890500fe043c004809d03d6008414c86a90e3a1c0c21a82b508d614142aa8557053a1f3437287f30ad215cc579814e82cb))) (q (q (ReplayFast.packedGroup 6 0x3651d800c812312f404841ad897a06b219dc4bd13c90ce625e834e866f0ffc0064335935a0032180c4bd06010aae155800c86672e6c006433190820032197c4bd12ed0cae505800c82a305440064323864600320f4c4bd03d10c96547800c863f153c006418f831e0032187ca4b0019089625e8224861b2abc006430b92da003217eca9b00190bde5cb800c85eb0e6c00642f18ffe0032177c4b500190bae560800c82df05bc00642e3899a003216fc54b00190b4e2a4800c82db05b400642d1897a13d2160c4df00190ace273800c856313a400642af89ca0032156c4e100190aa625e854c854f136400642a389aa0032150c4c900190a6e268800c853312f424d428b892a0032144c4bd05ed0a1625e84f284fb12f417a426b922a003212ec2610de5094e0ad849716f909462ce8432849b00d404b822912a22dea125c7590e2e2722122c26b169108b62068960816f2dec05b895084530efc4aa421b85960b1c10d8288843f147c39d412f80960134097420f87921d22104c3bd0b1d07ee2c7858d07aa13d20b8c26111da26d2074c2cb058e0a44422408f8dc205c2033c2691839008e04382e90711003644188ef00ce21cc006885d1762008c107400d80ce21cc006808f0b1d00363028611110e0034404408f80ce21cc1e983b90f4221a4000807f06d22024130826904ce1fc444287d70b3a106428f8a2680cf1174047885d00ce098413482670fe222143eb81fb030a1d5437080e916de20ba0fdc59d10361e043df81fb0e92221c58982010a3e2d044f085430e9e14ec34e88f31656263413f829a83f711740c287550dc203a641783d5077a2b943d0408f841209a4404804f110e169c2ff80e9124607ec0b9808e841308245c3882e841f221c0278808841322143df82091012098413387f10fae10542ce8809108e206c3c08201030a147c3a787550eae23cc3898695105e2c741e484eb0e92158c2ad887b110e0d6c1ac85430a762d0c1848075151624742b980cb07cd08263df8885041e1e84123820b0411083e442804f110e105408b82a50f7e021447d823510f60504561820b0a2e07ac2e18a310d5205643ad8489056a1f5c137869304e206f42d9819d1375019e404820f110a00043d0821f13ee1efc43d840d10361e0410585170b8607e43a7875b0eaa1d5c1ab835b06b21ba434187130d2a20bc2ad83d5119205041168ac317c6071c250806701120b542b3886917d600744cb8bef0331087e0008bbb0f41083e40480010f42013c4438b7307aa20ba104c415022e0ae45ab86a90a2e147c459887b0fae29243b887f083f71efc3d0803380b200ca04cc8b31292052404c41eb929222cc4e441e5876a019a0eac5a3034e0d4a0c2c4150309074e0e98c26818f168c12a8995018e03243a241d38a42256a0e8c5af125617da0e5c2d9035e1a3435d41c98a4606fc19c84a8835b065c14e897d0b660d1404a815f03d2130412f853705020fd403141638a82058c26241ab8b2206a627587fa832f025c4be417f883216e43ac807f0c5e0e0a0b8c70511c5053e38a8c26820b021c47c40db820a20340a78801010a23ec403851701b61d54389823502822f144048a3b0ff5053e3fd811b0ee61ff43fc88070ff627dc51d87ad1012122c082880d029e201420681710a2e036c3a787550d3a22a43898b43178a127c57787c902820b5c10487690fbe16740bf8743045608d431380770d8a28dc176880317f6130a0bfc7730ffa1fe442a86cd04e21f3402a8a6282e3203c2c183d6829f28ec40485c9101e160c3fb855f0a7e0adc0ba8b8e820b1fec51d880907aa2dcc40785830b420f5a06dc13516a6203c2e48804807b044420c807f0ffa1fe402e870308d6053c37386e10cda1d5406d81050b8616f402d83330b321b44320851f0079053e03f8419022228ac2de805d0e0611ac3aa8ab3011a0cbc0a7880a82cb1ae436b414f8e2615cc401871d0ee61ff43fc87fb15362ae43a88809100e1eb43b4851715dd053613f825501ca179a0a5c539049504e62768a6e823713ac4f74107809e218c00087a681d30f345b940e3863e0c9c29a40d3840205fa057c7470bad02ae45488f31786285c54b40a9809e1f6430687c8813314844df4073853a0a1c446804f1019018e2fe860508ad00de2d981d30e1500ce000803300e600dc03187b704da17fc2d38bd70bae176429584210b95018e04c80378152034c3dc87c301561fcc2ce87b3006e01cc01187bb021e1054524890b0eb61d6421f86b10c621c2457b8b1908d609c41398063047e022405740d381521f0c05587f30b3a1db43d98073006e00cc0dc83b301a61ef437786610eb61d54358866d0e26041c08788af057209cc10786450c7a23ac2c887bb082a042c19182350f7e01dc24580db093e0ce401e40d380e602a455c87b0815700cc0dc82630aa102a601b81e5006502962ce87f2806f00cc00087b7006e01dc0a68234806f000443087b700e600cc00088130ef220dc2ef809d027e1fcc08780a9006e24d420a80a5117e305435440a5821e09c413a823f011202ac32c865b0cd222cc35580a4806f0dbc01b80c58a2e216a054c0010ea2209a052c5bf05710266504803280e71f04019800103ca217a038c087148900ce03280330bfe181403887a90f8601cc3dd403380ca00cc038858f0127) (ReplayFast.packedGroup 6 0x5e00b80c68693005c44b4347802e1da219dc01716c504f600b813c8637005c18d4319802e186a18bc0170d910c5600b862885cf005c3224047802e011a137c0170c85088e00b86ca8443005c312421182ba0842026c04d04410846339857b0a5a0b9c25c414b887a0b7208cc3f707f21602035c78b00021f22022c44b002e1be437b86c10d920bb40a5404384d2180c4c482c5058e08544d7833b0bf5005e00b884a808320f43f38a6080470d8c0968022802f208c00b88370422213c0208043008a01ac4f78794808b010c0208017106e15944f785910f2a0ef400084e30445010e00b88370422213c0208119081a13ac157884304de145c2b28545160d0106104883b0b1a13ac15788430b0e09ba00bc82310960844427834d068e005c3ca800d11f6210c28b826f0aca2d1200bc84b07920c6418b8315008a010c0208349002e2c1417a8289017d005e42583c907e2005c1374349802e0d241a7826f10850d3e1b8884b05c2021c1a7434985fa212a00bc84b07920d24108884f06320c5c18a8045008601045b787b307f6005c1ef87fd048e082c48943fb8b0e0fc6157859087bf212c10788530b060bf21d8c3b100d10d261a481198422212c1c283610ffa0464429434987da212a137c211109e0d341a4834704dd0d2e1b2858e861f0e6c1ef42198702163a108c21110960c3c3fe860d04310c3e425804f10a617fc10882198412208a108c21107e2212c27888228423086441d858707f6210c245821111521cd41f887b305a20d2c18787fc869720ec10c858707f6210c24582110e461a5c1a5883710960f245c843fb87e2212c275882287e3212c5e38853009e281c3fe434b86960d2438343ef8726163a1f6c37f0b1d086610c882287c71834135421987c61ff4425804f055e214c4f789710f2a0f2410c43e390960abc50343df87860ca21edc3970bb1092e28b824a867f181c19f414d8b460532073c29d01cd0f2e2ff826a806f0a7401b40f181e22902019c09d0065020e1e5808287b31174309413388ba04ca1ebc45d085d0f4e22e842a87a3117430b413188ba04c21e7c45d08b10f1e22e84568047121401143c5890e008a094c129004504b609680228247048c0114125824a008a1e1c41f00450f0623c802287771074011412b8256008a1d7c3af00450ede1db802287730f44011436386c6008a1dac47100450eb622980228747113c011439f88a2008a1cec42300450e6e213802287330f1c0114397884a008a1c9c3d300450e463008022870b184401143838c12008a1c0c3b900450dfe1e2802286cb182c01143618c0a008a1afc60f00450ce61e18022861f082c56b430d879e008a111c8530c0e1ff2035c223004616dc000840d0ffa2c34303870110a623cc035430b8c0e25ba137c517091619e2111c84b0c0a1844429804f0ff90866000883684230d241a684be83ef0a8c18684fd0615074628582ea8383086410840b596f605ac05a8950835b085c13382c482cb06e4133855082a30cb416c816506b9049e093851c8047008c43a40ed85ea2f64155402380461e740768c1c825f09c436640ed80461e7446480230f3a03b4006882a81db0574438835f0a2e0504011879d0b6e122c3fb8bc510f21c3c38988a90eaa054c0fd88d1179205640d6826e80470d7c0118859000220140768871025e23bc130805716520b540ae8350825f23bc011885906be0004402841904c2015c2ce82670fa607040a88173013a147c10085c10eaa1b8404688650b1e242443c8293025e0ce20e0c15100462164000880506be236c29f88ef04ce1f4c28f820116a103b60118859000220140a880ed06be07442cb88ef03820d7a0e8c0ed02a2008c42c8001100a0d7c43c88d1032223bc0e0c2670fa610640e941918b2a16743f9826104620a3437e82c50bee070452940ed80462164000880506be06442ca85970b3a21e446887f3061e098414686f3058a03b4163419186be145c011885906be08ec43282fd10550546011885900020d7c3dd819105ee236c2cb815110e220ac28b82fd047621920a8c35f0046216400087bb03220bdc46d859702aa05441a882d502fd06460118859000220143dd819110e213b40aa8a0506de088c4c141918f76064443c835f0b2e008c42c8001100a20ac3a88865011a1b8c45081d104ce08ec29087d283a30d7c1188141178906463dd802310b20004402809d0e922ce430384f103220f62097c39f073a17ec0e881e7055204bc164419185260642011c36506c2008c438837f10f2013c40281f70afa10443e941f786be145c02788050b2e1df441f87bb1122099c2af813512b21f4c10381f70e9e051c45488f317862a5c16e816701d6288a1bfc02310e20d8404e8749100a00cc3dd848b06f20d7c40b883f021e082c28b824715b22d5c354841b129222cc24f8c3f0db10d861b28591055e20aa011c3650045073e10081ce80470bd40118289017e20aa011c37100450d7e43a835f100a013c46283610b1e0d961e4882a806705cc019436190ea0d7c402804f118a2164000879d12ae163a1afc9f510ed0d563f382c883c70afc121884481df0ef453d82fc80db0b1c0f180ef00da014a1a9c3c1166a163a1a8c28b058212da06fc44101be119a1a7c3c907110cfe2c4830c83cf12f40f341fb897a07ea0ebc4bd03ad)) (q (ReplayFast.packedGroup 6 0x1f1c47d87d5009200343e540498b2e19843a788f3115214fc2c1848b0abe2d1c03a820d067501163ec87db01522f3a017c361070a00ba021c7d9009e00cc3ee402f8fba013c3e44017856e1d3c3ad87550d261c4c00b40278f82054c06087c101f605ac013815f017a02d43d18945111200bc435888b02d221f453f8830805f222c4a288890b2e241c3a6885e804f1f0407d816b0182019405e80b50f46177c149804302f6222407a802f00920e3c1f28027120e217c07285ed008a1fcc13080e704b90116022822c81cb0a4c021817b15f6177c0d682c504c206cc072404981ea01240c640f5818202f43e082930086222403280fb02d605ec57d80b50f46014c52e80f510d60f9412e89070fe6217c2ce82e4805f012406080bd0f820a4c021806501f605ac0bd8afb0bbe02d43d1802f031a0e3c01383e501cb2224483885f008a08b43f9826113790116206881d0e9e1d6c3aa8759115219b43708709032a01dc51682cf022214242b481cd0826039402241958eaa1b843ad866d00fe044433d418d81822bec05a809a830f22644be417b87060fec1644169975a0ada03dca6500f630dc54341579272094207dc3e501f5049e290823a81f71f040328a1d032503063e080b50f46202c000816880cb02d43d180c100ca202a060c7c1108a0a4410b87d9016a1e8c53c886b02f6061c060894510be222428f89b50fe603a62ce823a8183061c48340bd8f8205b405e880b009e222c0bd89050182070441887c105620f940ca40c19016013c445832b0f9a05b441882b114a102f63e08831017705b4158823d05221f9c4228a50817327d444440b786ae0c7205ac9f70f8101be1cc8397185900fe11c81ed00a6280401f402b906a00ac366806f138900ae015823f048201be0f680b480570f542c782a5010200ac4648011018601bc5f540b5953e0032059c095047e020407d40558a36267c4a582bc807f04a4060403587260d842c7402f83ae00a62fe82810b5e275a009c1530025008649988bd1061004e0098021005202ea009c0350042004c017818d06a900a601a816b002600a201ac013004203a414c88450576090a014c095047226dc0294021842a02d2009c02102d6004c0408b7b024e291c05e402183c600a2009c0b9006a004c0f18192802702e449b893306d20bbc1ea824d065e1e0c40e83b9006a02dc0af816b0176022404a80b3108a014c0ab897900aa21f418187270026222c01f86030fb2222420781850e9e1d5437488a90dc20e54540837b0a72150401040bb810202ea05cc0b90fce0afc01781930472020436f40b9847e025405c884503361624418430b90b6218428b8b5285f70fa41e3405d88320172177c16d0662054c014c02903250a660c980b5005e0d52091c1290246014a101c363078907d610181f50441085610a8b7a80c30184233425b96f2119a12bc26504d21f7a030c06108c903be077874e848b056446e422b855e0c2a0d8c88d04d2223418382fb0bae176428583fd03621f745c98863140e082427582af10de220451a87170c5e230453241b1911a0c1c2ec8245127e0d045c083eb140e0abc14c858082cb054c4fb87a702ca0004483886282cb27f4446880f02ca222c46d81b082cb05cc11581650fb908ae0c287550dc220d444589f70f4e2e1c3a88863011a21ba0eac5210b8506c60b982fa8347103c2e14191872e17520a8c695114212a40a8856283170f4c2ea414d91660612004c85f03620022064ca010cbd016e1cd85d48013016c430800912c90316278830d0b25016e42f885b018a1f3c28d87791026062c431859703221fa4128874f0eb61d543ab88a911e61a4c38980170f6e0bdc245853f12121a0416e849f03aa2d14103832d044e054200bc8f30d3a165c28d814904022d045a58bb506122c9457781c916a215d42b9805b029a2e1400b80c9081217841f34191801205c4400418b90be00244008b390322216c06287cf104e13c4157892f0f6d002642f885b009e218c00487e903161e6401987b703462184597822a8347062c3cc804f10c6217c01987b710b603143e780090fd21de440981a30457209c10dc30d0b1d068e1238149040a146c08e8b1902261a9c35486ad003e1a7434789490d2a06f40e484a9057a068c0d3819f14d20b6429b822b0d6a2a1418c826f04e2169406682548317062c42f400990be03143e7800904ca218410d87990317062c2c7421b809e218c42f80330f6e084e56c80990d5100260278863018a0022084cb6d0569032606480cb069103ce16282c7024a2112062c0c510bd03c60ad82ee818b03c428580f310c6042443080c503631634275882681e7013c079412d824a04b410987970589062e49b8826821309b448b40f1980e03c4079c5c5100103c60c580f10fd216742dd875b0d62217c2c6858f01e604243cc803315b21eda079c85f104e24dc2788799156e1eda078c0f310020a1c131821b058a03c410940f3831603cc2d9829d0bf103ce1fb886301e6013c400418b809e218a079c18b04c60974143825b0b6a06c41e780f3043506c60c58263050e095c0d883f907f70494096805287f3098c10d43f7931e17cc13185b30316096a179c30d07020bca1efca3901850d3e244858081b3032403c80d8869b0b64111c6b904450426084885f126a0fba063c61f0441) (ReplayFast.packedGroup 6 0x1dc0b0815b0146277c08d82b1014a07b20b0c117081a000428b802f0b861d5437081610f2627543c44161881a277c2c783d5145607b20adc0010f3e04fe2c783d5105902be0f18003048a04fc083815b044202bc0dc408f811e29920adc24503c604fc08380030f3208e40db87a50f4e099c1488597166e1e7a09fc245059e01dc0f180030c0e17fc09f819302b61e643d28161022e1e2410587910ed616741168a370eb61d5c3cd86b10cda1a5415a872904ea032c3c98ab905fa085c3cf415b83c6000c000811d10c21edc123841515b200bc354882710b622cc0ad8ab90b8602440e8419383c6000c0db8801015f064c057413f859e01dc0f18003027e0aec129803303262002129c7f30f321e942ce8a37188d091604082ce842f145c48f41ed946e20a2015c04f0055077e306883280f701ec42d40a381461e920d4c24704162adc4dc89a90d51064e09c80f3807a2032056c139048900be10580ac8007000c1b083ed00060d842c7802f01e606dc0018361001202bc03f82630fe604e4406859d07022f7c40140f380060d841f7836100120004550858e815f0564118407b83be201a017c00306c2099c01782988007000c079807b050e203c0db80af101a165c2c7838106fe200c156800881e701ec1438003042a06a42c6400384ce08cc03d821900060fbc129400384ce0114079821705960fec00181ed03250ab628b823a84a7099c03d82ad0122094c48c428787da163c1c98106815f04e44f3830f0b520a1c057407b80f6058615b87f280f70b3c03d804f13c601ec027816506f200ac083407b859e01dc1c28365101e036c0db87f90ee620342cb82d7162610643a7875b0eaa22a4479866d0dc2040c046880307020b9410a82f50802160c16e87ad02c201ea172c59701560bf43fd42d7870a021c0dc42cf82b208d20dcc107100104b65bf847481c706e4071402f825a00ba122c245005d0afe590802e809b06e40264037837200da15dc893005d0ade297802e83c306e40f0402d837200b2158c771005d05e60dc8178855b20e40174299904a00ba148cb0f005d0a1e295802e850314a40174217842e00ba0dac1b9036909b6298802e84c7098c017415982b200ba133c267005d097614383a712ea098403641f3851607ca129c16f07f507c60f882a8827f04fc017425193460d041e942438f4608e4121858d055e1e4a11cc5ff0c1a08e2121c7a30b1a090c3cf84eb0f25090e3d1858f0b1a090c24e82d1077a0242121c7a304a21e9c1218bc684a31e8c027878f0c1a09362c6824389e21e4a120c201120108a611487a284731e9c027878e84532a841a5422786e20ec20adc15b005d08862e2802e83e7057415689d28337094c017407180e200ba09cc26d005d028e05187930f1e04e41108788827313ac3cc8415127a0ef43cd836902aa089c0f98205033600bc182813f02721e34285859d13f2289a051c0a304431e3c105822704421e62113c11705721aa44598185005e10542e1850b11362c4c46387f30ade1e4c0ad8c1909d6299c25d42218f1e045c10582b90d5222cc0c281e282c714fc1ad8359087a110419d84911516089c0b142159102013c403420d8b2e04445ed41f787860e6c5ce40f181e200ba0f1cc17005d077e000879e83af00841e481c58f36000442b40e78a2e039a0e0c51f07c106de06d878e80c32ecc03082e682c3124c0b08b548367103449041ad851607da0cbc4fd0545065620685b8831b03f41e34121824203f45d0417d882a045c5ab41678182059a0bdc48b05ae0d1a0bac439173105ae0ef8c42823f076c0b3410b8e7e1eb207fc5a90a4d03ee22f855881f3105450d40f587ea03e41e340e5823e06da06ec0850719030633b822080db01b4162406b86e210a2032c32b02fa08f2022c173021500fe1dc803e80870f241f8402f80861f54060802f013a01ac3e787d9046e1f2a021c0c10f9200bc02187a9048e2bc4032811d008a1f6c28b841516ad03063ec80dd0f9e030430387dd008a1f6c03284150f961f6402287db07922c745c383f109d61ea429f87d5038a1fdc0ba8bb881bb01143ed80c10fb2181c3ee859700ca103412485bd0fa21d3c3e58ab905fa02ac3ea40c18f961f6406e87d509d6030206ec7cb0fb203743e880e517261f3a073c5970aa61442072c02f008a1f6c28b847281bb1f2c10487d8818316343ec40458f9616dc01789f5013a01ac3e7804517261f6205ac21104d212944a24065816a1f6403280bd870a163a05ac7d9061a1f2a032c7d90f92013c3ee8361005e027403583ed0f9d01262cc853913c100be3ec8065005e1e2c3ec80490faa046c3e5404980ca01143ec80b50f92181c3ee85970f1601243e7840d13ee1ea428b85b90f961d3c3aa875707aa22a4389869507e214fc5e18bc502ea156a05ac78b0fb2019402285b7054a0f644fb87a900921f3c3e5878b0416046c1ea87d50b220abc24580b50fa20da428b840d1462170c03b80dc816b0f542c882af06a6065c18087c7045208b4080875b0d6225ec36640a981fe0bea03ac33d055101963ec878b0f960f542c787d880931e2c3ec88b10f161f64486878b009223ec3ea404980ca1f6402280490fba0d840428517046a05044cf87130eaa2d4a032c7d9055e1f2a024c0450fb227dc3d4876f009e1f241c2892504c2)))) (q (q (ReplayFast.packedGroup 6 0x40c3cc40f990be013c015800906c203bc42d851b029206a43cc800d104d03be001885e81db0a7401540e7873e00aa060c37307320eec1c34031877200c409480c2816310341b48117030a1d6c3aa87590d261b84384837b06fa01f447e846b111e01dc21f832d05b61ad435c83190c3207d428a81a5119606f2055c0b3078d024e088807f02fe2e3416a86590e0602c432680f881130a0415f406f82b62032034c261058d018e2468513094100de05787fa806b0714401402991de006600c87b70f8201bc3d6804f005600a43e1809316e500a63e0806f0f5a013c00c87b7005223ec3de890d005600d40018a15030a05043aa8713178a0c8a014c0690b6e1f0403787ad009e00ac001810d0b6625f414e8345030e2e940bc81e1005200dc19380fd00c501a63e080190f6e0dc41d980690f6101be3e0800300321edc13482610f861fcc2ce87b1041e00ac03787b903da2ae41b8818501de1ef2037c0430b3a1db41c78289017e1ef44ac81690abe051c0ab811f03b6081c13f80c080cf0214037823480331f0400180190f86147c03380890f5a09840f687f30f7210642ce85c10eaa1b840468789012f00d400340898f82013c000802b006a1e22033c7c1000600643e1851f081a170c3aa87130f62019c3d680010f1227bc00684eb0f7a28345e240678f621f0400c87c30006147c20685c30eaa1b843a782610fe616740108789133202341b387b9077a2ae410482fd0e921ef453d822c8043001c1ea874880331f041bc87b10f6e09a43d6804f000200ac3c485ff0e21001e0158007009e027403381b6800f0064003802b009e02740db82250006146c0448597032a1d3c3aa8757115223cc3898695004200342c1848b0a7e267c4c582dd152e006c0bb816b02ea156c0dd844116790086001851b0112165c0ca874f012e008404e804f036e20443ba88290b2202ac1918017169a1fca044c8330112000a04bc003049220cc044c9f7001a15f43e14019800e00ac04483d50726000c00c882d01da14fc04b883300422d1c28f81b30ec100660338018812f00ac2cb88328113006405e802b000e022408d800d000627dc3bf88190f7a022c5c8887e811708042cb851f032a039c0454089811202f400c40898056013c06d808901da20b2044c00701f600ac13e8089012e0482044c583081a20a40c48369087a052c37086ed145a1d9c4cb80770e12022412d40fb90662e4400cc02b009e036a003c02b009e02740038107027606dc49280fb04d2006447d887e8033027402781b7124a09a4001820100321fcc2d1851b02c6010c2888675025e21b20b1c09d009e06dc4928269106504ee003802b009e04ea083c0070056013c083813b979a0022083c0070056013c04e81b7124a09a400987c2800f001c1e6810387aa209a003c02b009e036c00380fb870a22c40044007800e22c400480078b6e0f64003802582e21fca003c02b000e204c3bc85b707b2165c001851f00261edc100801710b60bd404580e7030900661308924800f001c2db83d9005600640428024800f001c2db83d9002600ac081841501f6170c015874f11e6052c0d680431059040e2cb87b910ce0bd408182dd0ec222cc07d8b5282070bd429f85830ef6205407d84150b861d3c3ab88a90d2a058c2ac40fb8a3e000a073c53f0b061d3c3ab88a90d2a058c2b040198a7e160c2cb85170916006424f870f0e2623cc3aa87390bc603ec2dc40198916145c29f85830b2e0b3420a85b917721d3c3ab8759003222a447986950e12039c06f84bf0bc62a5c0ba8559123e0bb423086c11451034e0f4823c8057059444580d30f4e086401580da81a7222c04e8103027622040d880d3020d06c640788db03da16341f6886f10c60da412e80b500ae2894446413b8206222c09d88db049d04ee44581650f8a000c081809d020e04ec109888c82770dfc1a541038362203c0b287c5013a041c445800310421e1c03c821501a708dc41a40798402091c60586ad0d2a1aac33f86a912921a3c33480010292146c0e484a901a609040de81ff05b2077409d84f90d6a29a41a6868504de01e42018103035d06c6445800303622204117860d111a06143aa88350dc21c4c2758217163a218a117c58d09d620d20d8c88b000605943e2822d0b1a06c40c28755106a1c4c61382ae845b05943e28003029218344468415030a092c3aa88350c5e1c4c10b8c270086218a0d8c1b11069086610c8225870a0fba10cc003054a08644468269145e281c49283070bae094407184b1045d086600181850eaa1c4c10c8881023620d210cc00302ca1f14613800d1069085e00181650f8a0234437883515720bf4613888083db0e1410c414b8b2e052a0f5c4a1093e051c534403f81661b3401f89c4835b0b045fb81ac83c70d8417982aa82430ea41d5837502420f3a0e8c2250b2106b617481ac832f0a2c17a826b067e065c17540258b1e08cc17882c3004906fe0a4852103d506e60ff81bf037a09d413982e70076069c18b413982720f6a0c9c5ab134505864fa883282b71e940008860815f1e4c000882680fb0db403e837c814b0abc2c640a38222023a001c22103260b3c040800303c602bc004800100b3090c3d2400383c602bc004800100061634122879304120abc0488059020d000e2db800303c602bc0048001059e) (q (ReplayFast.packedGroup 6 0x2e72033c03100a6007a018c01f032e003c03387c11112217c20c803100e220c40b2825d047a1fcc2ce812703a621ac0b780e7076e008c41e4071803e065c034c26700d900c620c801f032e003c02887a3025601a43f9859d03a620c41788081006101a60b4806880cf007c0cb800f00060024014809703da05242c7858d0a360c3403380a703cd019e3c98829024e02342b68ae280a7065c1f64051800609143d1401f80a6071408d801f00a200043d1819302e6009c06280ae80a71cfc00f405193ee007a01fc0191249007e01481c500a2014c0f3810f007e019c0078379003e000c444830701f604e200fc51b03fa052408982b9003e0544356406783ba1b4a029c1c5007e003c028851700a6064c3d18ad90d5225244598099137e22540a080710fe5014e28b83ed04161e8c56c86a90d5a22cc34a88950ab61fcc29b810a80a3014401f806701622222028c5b7007e0e6402881f1010a030411a805301ba0f040e14051807e0714028800e80a702140598233021a03540ed40518732082c042824502920264354867d02020ae201fc1c5001e046c01f800103ce01440f0403f838a025c122811b001e014444480fb007d014628d81fd029210640df81c10e6e0af40ea875b0eaa1a4c38981ff037a0724592872b03b20d740288546807f20c401f809710620ee4122800f012e146c18381fd0166032429b80530e560a141448713016e0c42029c3b902e20624091805303ee080a064c3b902ea048c06441db81be042c07681db04bd07c60e2824500061b4a0f3c2290f4907860e2800100061e8a0e2c03d1015042e06f810a827f0e14062413182ca29841fd40e98296079c19540b1832622c2052c26902c601b2045c26900d9003e007887c80f710d4052406d82ca01b2007c8ef001e201c045838500f621fc001851f012e1e7c1f6885b03da219c13080e90fdd022e03d887f000602c43de82010a3e003c40388190efe06143aa87570dc21a5441680210f3e04c442d808d10ce082417e808b02ad04c61e480430ab614fc0ab858e816302c45c3882c816301ec43f800f100e000c28f885b01621e7c010882c81631b9441683690ea2219a04ac0e307a501ee00789f5100d003e43e81c5012a219c45b887d009e0a943cf807b1246056c0c9887f082a003c41682470ea21ef204ac87d038a081402782a5016202543cf807b021e0ae435488b303ba071443e804f030a21fc0ad858f079220b204ac87d009e071404b80950d5222cc09f40b190fa013c0e281310d5222cc0588097027f061443f815b027d02c615280b082630a9404a80b18f3e01ec12381e0812b21f40e28205009e0a9404b8117056a09c411f809513ee02044648233028200440f8887f021a147c0c280b101be1d6c42d8693079a2d640de88d3033a04c20f8c23d060e056c2c681b103f60b8a058c8190efe02c206ec085046a004406e41e18e7e1ef20eec37f0326163a0edc1e104790716001887c836f039c0d9400f801e21fa0c3c165032e0b22080c10113d900ce000803282eb05d40d84179830e05e402941ab82e6009a0aec1650365040e08181d68263035412f410b81da06c201ec03d0236042c001815d026220340d581b7100e309c2be87130eaa163c0c288da836f1fec01e8237023506ae01e811b00861fea0aec03d02ba046a0c5c0df01da00aa098c03d023604c40d5815d87921fea098c03d02361fec0218807026200f408d83c900062dbc2be87ac82631fec517803d1726046a07ec1af0d0e2bf2079c73f0235036e1d480fd0389029629b81ac807b1fec06d80a501b61fec157803d061a164201ec1b700fe036c01e840f02222034517808f05fa200a06dc0db03b61fec00180f3077a2dbc3d68131145e203428f81a30eaa1c4c51a81dc826308243fd40f3900606dc0ed80f301b6076c1bc8307145e04c421a81b503ae0c8419384fd031504c60db807f03b6044420783690bb9036e0db81db0a7e057406d8803087a09244068257081e04442d1846712522d1a06dc15d03b61fec00180db06f21fe43b983bd16de1eb4045880d04ca04c45ba8baa82bb000c11881f10f5a05742be880683e3076c3fd8a050ea20bfa0edc7fb061a076c5b787ac83b7076c3fd830d000615f40eec93d100d076e3fd830d11b6163a0ebc1b503e206ca0e2c5df079d00ae2fe802a836b17d401541b38bf200aa0d8c5f7005506b62fd802a83530eb40154197870600aa0c9c36100550626169802a830f0a5c0154179852a00aa0bac29f005505c616f802a82d30a340154165852600aa0b1c6030055056e2ff802a82af181c015414d8b6200aa0a5c5af0055037e2d9802a80c3037c030413b8ae60d1a024c50f009100f6000803c825f0b040cb40078796001a044c497011103e61e180f882530ef40eb41218456001a08fc0331799046e0198800820f0ff42e140dd87320372081c3a3005503ee1c8802a80db08f4036823e81f30d7c0c940ef836a097a019c85f009e00cc49a80088067000c0278033114a0022019c14d00661edc07786a904f61e6408d8826806703bc027802b00661e64081840081df209c42f804f005603bc3db803313e21e62077c0ef10be013c004802b06c217fc07c885b0a3628d43898755061503e642f804f005603e42ff800881f3218442f804f005603e43db8033066a) (ReplayFast.packedGroup 6 0x402781c5001600fc05d8028807f00042cb800f0cc21d5c34a87550e261d3c47988a90062013c0e2851b0a7e122c2c18c2712b2157c16e801b168a05dc55f849f040e06ec196866f00522a2c09f400b8062002c1868001009e02f40e2400b8062002c0188001009e071401f800f0afa0484157840f140e016417e8045822201fc020403f8062000402781c5007e04fc0144041811e21b201fc0010062013c0e2802100521d442788a0710c21e94436840f00fe028a018c00f0a36000440e87830062165c330875b0eaa1d5c34987130d2a00fc1bc80270292080400b8aef048206f459284a90392150c0e5403f806200042cb800f0cc21d5c34a87550e261d6c349874f0f06207428d885f004e05241008017168207fc5778241037a07240318543035e1a24345861f0d9e011c18d80cd01c20d72018c001009e02e40e2402b801e000428d874f0269007e1c2821a8017047c00440058082054c10e4001800208840058201001e146c0a4800500020a9400f802b082a061404c857103f21d3c3ad87550e6e0d6434e86930e2609040de86710942071c57781d90ada15cc2a3872d0e661a1c18b86a3035e032c12a83e708760a0a015c0050002007c018802b007e22242c6892302ca08fc11e82e3036206b40a6818c807f022c000402b800200c40158009007e222455e87a4807f000400f830704d200fa018c15702c62222015c001003e00ac4198163060e09a4022803e805700040028121014a2222005c029000200140b2832a800b00ac0058001003e003c002804b02ae00c4444404b801e007c000800b005600140b980310f4a22242c6858f05a2029c1e480088063053c0c24005806201b4014804b0222146c24582610fe6009c2c689d5102201340c284150b3a17ac4ac874f0eb61d543ba8359028e22a433686e10e26036424f800503d50136053873f10c1012e12687a28063055c013400b8062002c0b988310002055c0fd400b801600a2022c8ff000100c600780010042002c00f87c1029200ac4448067178900ae05280008017004c000400582f62aca000c1c50056007c08b8005001e00c4000851b040a27dc022811b10662d4c20a875b0d620ad4138832b0916017a000c031003e045c015800502e6003c005851b040a000408d8b87004d00061bc800100de1e8c0508aca80630014005803101e601161bc80ae806300140b9802702b62752017c11b0002090a015c051038a00140228001120e046a008c1730006009a005c9f7000b00a400581c5048e007c08e800f041600140a4851b1816044c3548015129201e416684a8800b002c00281c5000202b408d400b838a014400f8117000a090c00580f7010a08cc05981e50022174c04188308023007c183800f009a0bec1e380e30ba9002e00281c5001e007c0288243022e05240fe8307023600bc005872b00aa1c6438b85370d621c2415a827104f200aa005c15b00d6007c00788310f062074207851b022e0524025886b06d2002c1ee80e3026e1fcc00886e70e3201f428681c7006100460fe86b10d2606e415a400b860e056c035837706660d3c60e8b9d09421744464801100161c5c551834280d7174c60e402f803e014400781c5000a090c08b8307005e1754071806b106202cc026804b078d01ae4ef80ab009900be00f8051001e07140028243022e0c1c01788310166013402582fa809b07f40da81b30a6e09c4084824080970efc618402f803e07ec4ef858d005e0a84096403f8682175c04a85d8805f06c40da89df015100160148005003e003c017880d0f0a207c03c802f00062222017c005038a007c1238415023a00bc0074005809a001401f8788800b01ac3d2804d010a007c0288889124a0f340598235021a037c0398011000a0e241c680c306e60f5c09980d50642012c077406b809a007c007806b00a21e8c2908793008628d4033c71300cd01ae0268085046a05040e282330166007c0078051021a14840fe80df01da08f420a81d50eb61d543498713037a28d40ce806b04be0a6c08c80d480cf1d540c2404d80520714026800f003e07c40a4806700de2224419800d00aa14dc038810d11dd01c603980d300d5019e007804d038a07c40a481fd0236007c206852103aa1d6c3aa87570d261c4c34a81bd146a129c033876b048201c4577806303b203f2033c00f003e10340ea87570d2a14843aa871300ce05240fe875b0d2606f40ce84a700d61fcc046878300e3052429081fd081a07543ad8693037a067c0d387550e262bbc51a87570d2a01c43ac408d801e052400f852103fa10340ea875b0d2606f40cf81a70eaa1c4c57784a7146a1d5c34a8759001a1dd4038c99d0482151c397872d0e66187c09e8315019e10ec13b406b81be03b40c5825f0d9a03d2033c5370481013601481c5003e003c02881fd009a01bc4448833001a1cac6068718809b01440fe852102f900c65778348803f00c400f82690062007c0b28307032e0b1c02681ad076a1762018c01f032e00c40b28131030e21140d481ad01d20572026c2c7058a04943634019803201b2018c01f032e003c01880670f822224038808d013a09743f9859d125e007c0b2823f047a065c0b7808707f608d4164806b009a026a035c3af00d5025e13080df04b102360338031003e1e8c0958399010a0f7a040c39d0776))) (q (q (ReplayFast.packedGroup 5 0x61428f82010eae1d6434a8709111e142421f891e800b222411380050f46001c11081110f062074013885f00fe00940b2823d03d2025c3f9805d1626289438e87030e9e102c0a1813a804b073c0034005804a001200ec00711220242006c1570b1900061c5857f06e60264000804b0651001e00b8079001a001c00e802f0079007603c8071001b005c006808f00e600da006c07900ce01ac2c6859100c2003403c80670b2216340ab809d002e209c419800b8006061428f874f0eb61d64479866d0e121e4c20781150b2e01fc088899902fe142420581cd0ad2002c3ba84410d6a198c137890301a1003603c80670b2216340ab809d000600340268065028200c401482010112103c00e80450f4900762078079001a000c02d8597030a1a443ad87550eb2092401c803b0d261b8438488150f361dec0de8ab300fa14240bf836b0882002c00e8222811301e4026800d00ce16340ab8591013a005c4308799041a215a030cbd905460cfc27e806080cb01e4033806501360be42c84079811e20c202dc50b0a3e01e2023c083008e016a01fc14d00860ca4025803e80030224000409d83c6000204dc12f0001026615f8000812b066c000408f83e60002046c0b50001021607f800081070844000407981e20002003c007000101ce5dd800080e30f8c000406b85160002033c2c1000101961a8800080c705140004061953a000202fc0bf0001016606b800080ab2354000404f86de0002026cab90001002e00582da809709b400040478a5a0002021c2e9000100fe25c800080630554000402b85c20002012c4ef0001006e2758000802f0414000400b893a000600580010442005602781c48027297c007c0db0749002e000804f038a004c007801700161dd44088014802700c4000804f038a003c01480170b2e004c1c282f70916160c01588a911e6006c5e18a9705ba05ac07589590abe051c10381668027005c01480310016004c0c2874f115223cc0008597001e01941388be5152e20a41d983348027000400b8597005200c402781c50016003c28d8827032a1d3c3aa87590dd222a447986e10e12004c3c98065013e09c41478829152e0cd4159833702da063c1d0831f054d00760d081a5018d005e000804f038a002c0b04015802e0092005c015003a002c0218030803b00042be800e802b002c01883c916de00a2005c031001e146c000800b0b2e19843a7875b0eaa1d5c3ac88f30d261a0c38986950e1200fc1578047029208045a081ff06122d0c5778b25048206f425381c909520d5c24485370a860b5419282a302be060400a801d002e0c4c0d782f30d0e10545458060808f) (ReplayFast.packedGroup 4 0x1c00481d70af600fa004c015000b01cc002800b03ce005c006800f0012004c134801c8027003c0028abd1111003e002800e801b001400581ed001a2224005801e801b002c0f6800506be2222002c07300160884002800d02ca065c11e825d0026008c02980570012167428f8793047620a2009c00701ce06dc0d6814b03de0aa2006c007001608840068385009e073c014400b80e6002c01181570026002c0118157082a09743f9859d009e00640b28221000a1e4c088851f0402242c03d89e0801701cc0028023001600942c6808d10650096005800f804600140ef400b800e001413e80230016003c3c9820d1051002e01180050016209a011c0051061008600383270205004e002808b1065003e46f83710766257c007801307e6016200fc04704d203e40428328800b27d4002801f111201cc0028017001a065c00487a300461fcc2ce802110d608ec28f80688047065c130806c8043001c0068005032e0edc073802302f206dc0d6814b00e900361108007039e009a002c005004200943d2802f10c201fc2078111000a006c0268041001900be002801b16390096003800500361054001804d03a2003402f85970a7e061428f874f11e62d1c42b879b012600940508028800b01cc44481ab000a21ac00387a30f820884088881d0f06)) (q (ReplayFast.packedGroup 3 0x240ee88310006003c000800706720034016851f0d5222cc0838182800f001400b800b000e01ba005c00f002e00cc1214007800a005c01b8005002e046c00780330002147c0d187550dc21e8c00d800700ee28b41b481290b21001e0028007001e005c019811b081a000428f81a30eb21c2407287570d2a08143d1876b0f2217343c4821f0092156c1ac8541009a00d40cc88fc8007003c12380268003002c00780510066000c0438011012a0204000401180a2003c02180328017000c41880050006003c0288033015a2224008802902b200ac1e8809515b21abc3848509086a002a007c0050389003619c80628017) (ReplayFast.packedGroup 1 0x1cc0028001000e003c01987a30012064c10d80368003001c00481dd000e00040048889010603ec0c8802100a900060038009000207743d14001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478313 : (runProg 6 (evenMask 217) (s2478313,get4 s2478313 0) p2478313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  intro h14 h30 h36 h44 h52 h56 h58 h60 h64 h66 h90 h91 h92 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478313 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4070,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u56 Z1195 56),Z2332,Z3293⟩,⟨⟨(R u90 (R u66 Z480 66) 90),Z4157,(R u90 (R u66 Z480 66) 90),(R u90 (R u66 Z480 66) 90)⟩,(R Z1574 u27 27),Z2484,Z3512⟩,⟨Z758,Z1854,(R u101 Z2736 101),Z3758⟩,⟨(R Z993 u52 52),(R Z2142 u58 58),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3929⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u36 36),Z4101,(R (R Z163 u2 2) u36 36),(R (R Z163 u2 2) u36 36)⟩,(R Z1231 u120 120),Z2361,Z3322⟩,⟨Z549,(R u91 Z1598 91),(R (R Z2563 u52 52) u58 58),Z3610⟩,⟨Z790,(R u101 Z1892 101),Z2771,Z3789⟩,⟨Z1027,Z2205,(R u57 Z3117 57),Z3955⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4119,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2392,Z3380⟩,⟨(R Z597 u92 92),Z1647,(R Z2616 u52 52),Z3645⟩,⟨Z864,(R u101 Z1939 101),(R u56 Z2813 56),Z3832⟩,⟨Z1103,Z2259,(R (R Z3183 u30 30) u58 58),(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4138,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u90 Z1527 90),Z2444,Z3439⟩,⟨(R u7 Z714 7),Z1752,Z2676,Z3710⟩,⟨Z921,Z2052,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3882⟩,⟨Z1151,(R u37 Z2284 37),Z3231,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4074,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1199,(R u14 Z2339 14),Z3300⟩,⟨⟨Z493,(R Z4165 u60 60),Z493,Z493⟩,Z1581,Z2488,Z3521⟩,⟨Z765,Z1865,(R u101 Z2745 101),Z3762⟩,⟨Z999,(R Z2167 u122 122),Z3095,Z3940⟩⟩,⟨⟨⟨(R u66 Z181 66),(R Z4106 u36 36),(R u66 Z181 66),(R u66 Z181 66)⟩,(R u57 Z1253 57),Z2372,Z3328⟩,⟨(R Z568 u44 44),Z1612,(R (R Z2567 u52 52) u58 58),Z3615⟩,⟨Z802,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2786,Z3806⟩,⟨Z1038,(R Z2220 u123 123),(R u121 Z3136 121),Z3980⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4123,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1416 u26 26) u27 27) u60 60),Z2406,Z3386⟩,⟨(R u14 Z605 14),(R Z1657 u92 92),Z2621,Z3663⟩,⟨Z877,(R u37 (R u7 Z1971 7) 37),Z2843,Z3861⟩,⟨Z1125,Z2263,Z3188,Z4002⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4142,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u90 Z1539 90),(R (R Z2460 u44 44) u64 64),Z3452⟩,⟨(R u7 Z723 7),(R u66 Z1758 66),Z2683,Z3716⟩,⟨(R Z943 u27 27),(R u57 Z2067 57),(R u57 Z2921 57),Z3886⟩,⟨(R u71 Z1167 71),(R u101 Z2304 101),(R Z3235 u64 64),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z4079 u36 36),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1209,Z2343,Z3309⟩,⟨(R Z514 u27 27),(R u91 Z1585 91),(R u57 Z2499 57),Z3531⟩,⟨(R u14 Z771 14),Z1869,(R u56 Z2757 56),Z3776⟩,⟨Z1006,Z2188,(R (R (R Z3102 u92 92) u122 122) u123 123),Z3946⟩⟩,⟨⟨⟨Z185,(R (R Z4111 u36 36) u60 60),Z185,Z185⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R Z2380 u78 78),Z3339⟩,⟨(R Z572 u44 44),(R (R Z1628 u30 30) u64 64),Z2580,Z3619⟩,⟨(R Z807 u78 78),(R u37 Z1908 37),Z2798,Z3823⟩,⟨Z1051,Z2251,(R u121 Z3143 121),(R Z3987 u36 36)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4129,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1463,Z2414,Z3424⟩,⟨(R Z625 u5 5),(R u37 (R u1 Z1677 1) 37),Z2633,Z3670⟩,⟨Z903,(R u101 (R u71 Z1997 71) 101),(R u56 Z2862 56),Z3874⟩,⟨(R u7 Z1135 7),Z2267,Z3199,Z4009⟩⟩,⟨⟨⟨Z386,Z4147,Z386,Z386⟩,Z1553,Z2465,Z3486⟩,⟨(R u71 Z739 71),Z1799,Z2693,Z3724⟩,⟨(R (R Z966 u67 67) u81 81),(R u121 Z2093 121),(R u57 Z2925 57),Z3907⟩,⟨(R u71 Z1175 71),(R u101 Z2313 101),Z3247,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4091,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1220,(R u14 Z2348 14),Z3317⟩,⟨(R u91 Z538 91),(R u91 Z1590 91),(R u121 Z2525 121),Z3582⟩,⟨Z775,(R u37 Z1880 37),(R u56 Z2765 56),Z3783⟩,⟨(R Z1021 u92 92),Z2197,(R u57 Z3110 57),Z3951⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4115,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u91 Z1384 91),Z2385,Z3359⟩,⟨Z581,(R (R Z1632 u30 30) u64 64),(R Z2592 u122 122),Z3635⟩,⟨(R u1 Z817 1),(R u37 Z1912 37),(R u56 Z2807 56),Z3828⟩,⟨Z1076,Z2255,(R (R Z3179 u58 58) u64 64),Z3991⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4133,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1495 u89 89),Z2432,Z3433⟩,⟨(R (R u14 Z675 14) u30 30),(R (R Z1734 u2 2) u36 36),(R Z2644 u123 123),Z3694⟩,⟨(R u90 (R u66 Z907 66) 90),(R u56 Z2025 56),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3878⟩,⟨(R u7 Z1145 7),Z2271,(R Z3207 u122 122),(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R u14 Z441 14),Z4152,(R u14 Z441 14),(R u14 Z441 14)⟩,Z1562,Z2477,Z3505⟩,⟨(R u71 Z746 71),Z1846,(R u37 Z2716 37),Z3753⟩,⟨Z973,Z2117,(R (R u57 Z2929 57) u58 58),Z3921⟩,⟨(R u56 Z1189 56),(R u101 Z2322 101),(R Z3260 u123 123),Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4071,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1196,(R u14 Z2333 14),Z3294⟩,⟨⟨(R u66 Z481 66),(R Z4159 u60 60),(R u66 Z481 66),(R u66 Z481 66)⟩,(R Z1578 u27 27),Z2485,Z3515⟩,⟨(R u14 Z759 14),Z1858,(R u101 Z2738 101),Z3759⟩,⟨(R Z995 u52 52),(R (R Z2143 u44 44) u58 58),(R u57 Z3010 57),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u36 36),(R Z4103 u36 36),(R (R Z164 u2 2) u36 36),(R (R Z164 u2 2) u36 36)⟩,(R Z1232 u120 120),Z2366,Z3324⟩,⟨Z552,Z1603,(R Z2564 u52 52),Z3612⟩,⟨Z791,(R u101 Z1895 101),Z2772,Z3791⟩,⟨Z1028,Z2207,(R u57 Z3118 57),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4120,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2394,Z3382⟩,⟨(R Z598 u92 92),Z1648,(R Z2618 u52 52),Z3647⟩,⟨Z865,Z1957,(R u56 Z2815 56),Z3833⟩,⟨Z1115,Z2260,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3997⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4139,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u90 Z1531 90),Z2450,Z3441⟩,⟨(R u7 Z719 7),(R u66 Z1753 66),Z2677,Z3712⟩,⟨Z924,Z2055,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3883⟩,⟨(R u71 Z1161 71),(R u37 Z2291 37),(R Z3232 u64 64),(R Z4053 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R Z4076 u60 60),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,(R u56 Z1200 56),Z2340,Z3302⟩,⟨⟨Z494,(R Z4166 u60 60),Z494,Z494⟩,Z1582,(R u57 Z2490 57),Z3524⟩,⟨Z768,Z1866,Z2753,Z3763⟩,⟨Z1000,(R Z2168 u122 122),(R (R Z3099 u122 122) u123 123),Z3941⟩⟩,⟨⟨⟨(R u66 Z182 66),(R Z4107 u36 36),(R u66 Z182 66),(R u66 Z182 66)⟩,(R u57 Z1254 57),(R Z2377 u78 78),Z3331⟩,⟨(R Z569 u44 44),Z1614,Z2568,Z3616⟩,⟨Z803,Z1905,Z2788,Z3818⟩,⟨Z1041,(R Z2221 u123 123),(R u121 Z3137 121),Z3983⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4126 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1418 u26 26) u27 27) u60 60),Z2408,Z3388⟩,⟨(R u14 Z609 14),(R Z1658 u92 92),Z2623,Z3665⟩,⟨(R (R Z885 u2 2) u26 26),(R u37 (R u7 Z1973 7) 37),Z2850,Z3866⟩,⟨Z1127,Z2264,Z3193,(R Z4005 u36 36)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z4144 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1541,(R (R Z2461 u44 44) u64 64),Z3454⟩,⟨(R u7 Z725 7),Z1765,Z2687,Z3718⟩,⟨(R u91 Z948 91),(R u57 Z2070 57),(R u57 Z2922 57),Z3895⟩,⟨(R u71 Z1171 71),(R u101 Z2307 101),(R Z3236 u64 64),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z4085,(R u66 Z87 66),(R u66 Z87 66)⟩,Z1210,(R u14 Z2344 14),(R Z3314 u120 120)⟩,⟨(R Z519 u27 27),(R u91 Z1586 91),(R u57 Z2503 57),Z3534⟩,⟨(R u14 Z772 14),Z1870,Z2760,Z3778⟩,⟨(R Z1017 u92 92),(R Z2191 u44 44),(R (R Z3104 u92 92) u122 122),(R Z3948 u36 36)⟩⟩,⟨⟨⟨Z186,(R Z4112 u36 36),Z186,Z186⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R Z2381 u78 78),Z3351⟩,⟨Z576,(R (R Z1629 u30 30) u64 64),(R Z2588 u122 122),Z3620⟩,⟨(R Z808 u78 78),(R u37 Z1909 37),Z2799,Z3825⟩,⟨(R (R Z1070 u69 69) u81 81),Z2252,(R u121 Z3144 121),Z3988⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4130,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R Z1469 u30 30),Z2418,Z3425⟩,⟨(R (R (R Z646 u69 69) u73 73) u78 78),(R u37 (R u1 Z1678 1) 37),Z2639,Z3689⟩,⟨(R u90 (R u66 Z904 66) 90),(R u101 (R u71 Z1999 71) 101),(R u56 Z2863 56),Z3875⟩,⟨(R u7 Z1137 7),Z2268,Z3200,Z4010⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4148,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1555,Z2466,Z3495⟩,⟨(R u71 Z740 71),(R (R Z1813 u67 67) u97 97),(R Z2695 u120 120),Z3733⟩,⟨Z970,(R u121 Z2096 121),(R u57 Z2926 57),Z3909⟩,⟨Z1182,(R u101 Z2316 101),Z3257,(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4093,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1222,(R u14 Z2349 14),Z3318⟩,⟨(R (R Z541 u67 67) u73 73),(R u91 Z1591 91),(R (R Z2537 u81 81) u97 97),Z3585⟩,⟨Z776,(R u37 (R Z1888 u5 5) 37),(R u56 Z2766 56),Z3784⟩,⟨(R Z1022 u92 92),Z2198,(R u57 Z3111 57),Z3952⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4116,(R u14 Z267 14),(R u14 Z267 14)⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2386,Z3372⟩,⟨(R Z593 u92 92),Z1634,(R Z2593 u122 122),Z3641⟩,⟨(R u1 Z823 1),(R u37 Z1913 37),(R u56 Z2808 56),Z3829⟩,⟨Z1077,Z2256,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3992⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4134,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1496 u89 89),Z2434,Z3434⟩,⟨(R (R u14 Z678 14) u30 30),(R (R Z1735 u2 2) u36 36),(R Z2645 u123 123),Z3696⟩,⟨(R u90 Z908 90),(R u56 Z2031 56),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3879⟩,⟨(R u7 Z1146 7),Z2272,(R Z3209 u122 122),Z4015⟩⟩,⟨⟨⟨Z444,Z4153,Z444,Z444⟩,Z1563,Z2481,Z3506⟩,⟨(R u71 Z748 71),Z1849,Z2722,Z3754⟩,⟨Z975,(R (R Z2138 u44 44) u58 58),(R u121 Z2939 121),Z3923⟩,⟨(R u56 Z1191 56),Z2325,(R Z3262 u123 123),(R Z4067 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4072,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R u56 Z1197 56),Z2335,Z3296⟩,⟨⟨(R u90 Z482 90),Z4160,(R u90 Z482 90),(R u90 Z482 90)⟩,(R Z1579 u27 27),Z2486,Z3517⟩,⟨(R u14 Z761 14),Z1859,(R u101 Z2740 101),Z3760⟩,⟨(R Z996 u52 52),(R Z2164 u122 122),(R u57 Z3011 57),Z3935⟩⟩,⟨⟨⟨(R u66 Z178 66),(R Z4104 u36 36),(R u66 Z178 66),(R u66 Z178 66)⟩,(R Z1233 u120 120),Z2367,Z3325⟩,⟨Z558,Z1606,(R (R Z2565 u52 52) u58 58),Z3613⟩,⟨Z794,(R u101 Z1896 101),Z2773,Z3792⟩,⟨Z1030,(R Z2217 u123 123),(R u57 Z3124 57),Z3958⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4121,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2401,Z3384⟩,⟨Z599,(R Z1654 u92 92),(R Z2619 u52 52),Z3651⟩,⟨Z868,Z1958,Z2824,Z3835⟩,⟨Z1117,Z2261,Z3186,Z3998⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4140,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u90 Z1533 90),(R (R Z2456 u44 44) u64 64),Z3443⟩,⟨(R u7 Z720 7),(R u66 Z1754 66),Z2681,Z3713⟩,⟨Z930,(R Z2058 u120 120),(R u57 Z2919 57),Z3884⟩,⟨(R u71 Z1163 71),(R u37 Z2294 37),(R Z3233 u64 64),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4077,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R u56 Z1201 56),Z2341,Z3303⟩,⟨⟨Z497,Z4167,Z497,Z497⟩,Z1583,(R u57 Z2493 57),Z3525⟩,⟨(R u14 Z769 14),Z1867,(R u56 Z2754 56),Z3764⟩,⟨Z1002,(R Z2169 u122 122),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3944⟩⟩,⟨⟨⟨(R u66 Z183 66),(R Z4108 u36 36),(R u66 Z183 66),(R u66 Z183 66)⟩,(R u90 Z1331 90),(R Z2378 u78 78),Z3335⟩,⟨(R Z570 u44 44),Z1623,Z2570,Z3617⟩,⟨Z804,(R u37 Z1906 37),Z2796,Z3820⟩,⟨(R Z1046 u5 5),(R Z2222 u123 123),(R u121 Z3138 121),Z3984⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4127 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1447,Z2409,Z3390⟩,⟨Z612,(R u37 (R u1 Z1666 1) 37),Z2627,Z3666⟩,⟨(R u90 Z901 90),(R u37 (R u7 Z1974 7) 37),(R Z2855 u120 120),Z3868⟩,⟨Z1129,Z2265,Z3194,Z4007⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4145,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u90 Z1544 90),Z2462,Z3458⟩,⟨(R u71 Z733 71),(R Z1787 u36 36),Z2688,Z3719⟩,⟨(R u91 Z952 91),(R u57 Z2074 57),(R u57 Z2923 57),Z3899⟩,⟨(R u71 Z1172 71),(R u101 Z2310 101),Z3245,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4087,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1213,(R u14 Z2345 14),(R Z3315 u120 120)⟩,⟨(R u91 Z525 91),Z1588,(R u121 Z2516 121),Z3536⟩,⟨(R u14 Z773 14),(R u37 Z1873 37),Z2762,Z3780⟩,⟨(R Z1018 u92 92),(R Z2193 u44 44),Z3105,Z3949⟩⟩,⟨⟨⟨Z187,(R Z4113 u36 36),Z187,Z187⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2382,Z3352⟩,⟨Z577,(R (R Z1630 u30 30) u64 64),(R Z2589 u122 122),Z3632⟩,⟨(R Z810 u78 78),(R u37 Z1910 37),(R Z2802 u120 120),Z3826⟩,⟨(R (R Z1072 u69 69) u81 81),Z2253,(R u121 Z3150 121),Z3989⟩⟩,⟨⟨⟨Z334,Z4131,Z334,Z334⟩,(R Z1470 u30 30),Z2420,Z3427⟩,⟨(R (R (R Z647 u69 69) u73 73) u78 78),Z1712,(R Z2641 u123 123),Z3690⟩,⟨(R u90 Z905 90),(R u101 (R u71 Z2000 71) 101),(R u56 Z2869 56),Z3876⟩,⟨(R u7 Z1139 7),Z2269,(R Z3205 u122 122),Z4011⟩⟩,⟨⟨⟨Z410,(R Z4150 u60 60),Z410,Z410⟩,Z1556,Z2468,Z3500⟩,⟨(R u71 Z742 71),(R (R Z1814 u67 67) u97 97),(R Z2696 u120 120),Z3739⟩,⟨Z971,(R u121 Z2102 121),(R u57 Z2927 57),(R Z3915 u36 36)⟩,⟨Z1184,(R u101 Z2317 101),(R Z3258 u123 123),Z4063⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z4097 u60 60),Z141,Z141⟩,Z1225,Z2356,Z3319⟩,⟨Z546,(R u91 Z1592 91),Z2541,Z3589⟩,⟨Z777,(R u101 Z1889 101),(R u56 Z2767 56),Z3786⟩,⟨Z1023,Z2200,(R u57 Z3112 57),Z3953⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4117,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2388,Z3373⟩,⟨(R Z595 u92 92),Z1636,Z2594,Z3642⟩,⟨(R u1 Z825 1),(R u37 Z1915 37),(R u56 Z2810 56),Z3830⟩,⟨(R Z1098 u30 30),Z2257,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3993⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4135,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1498 u89 89),Z2435,Z3436⟩,⟨Z705,Z1750,(R Z2646 u123 123),Z3707⟩,⟨(R u90 (R u66 Z910 66) 90),(R Z2033 u36 36),(R u56 (R Z2882 u52 52) 56),Z3880⟩,⟨(R u7 Z1148 7),Z2276,(R Z3210 u122 122),Z4016⟩⟩,⟨⟨⟨(R u14 Z447 14),(R Z4155 u60 60),(R u14 Z447 14),(R u14 Z447 14)⟩,Z1568,Z2482,Z3509⟩,⟨(R u71 Z749 71),Z1852,(R u101 Z2729 101),Z3756⟩,⟨Z981,(R (R Z2140 u44 44) u58 58),(R u121 Z2940 121),Z3925⟩,⟨Z1193,Z2329,(R Z3263 u123 123),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4073,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R u56 Z1198 56),(R u14 Z2336 14),Z3297⟩,⟨⟨(R u90 (R u66 Z486 66) 90),Z4161,(R u90 (R u66 Z486 66) 90),(R u90 (R u66 Z486 66) 90)⟩,(R u91 Z1580 91),Z2487,Z3519⟩,⟨Z764,Z1861,(R u101 Z2742 101),Z3761⟩,⟨Z997,(R Z2166 u122 122),(R u57 Z3013 57),Z3937⟩⟩,⟨⟨⟨(R u66 Z179 66),(R Z4105 u36 36),(R u66 Z179 66),(R u66 Z179 66)⟩,(R Z1234 u120 120),Z2369,Z3327⟩,⟨Z567,Z1611,(R Z2566 u58 58),Z3614⟩,⟨Z801,(R u101 Z1901 101),Z2784,Z3801⟩,⟨Z1032,(R Z2219 u123 123),(R u121 Z3132 121),Z3959⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4122,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1411,Z2404,Z3385⟩,⟨(R u14 Z602 14),(R Z1655 u92 92),Z2620,Z3661⟩,⟨Z871,(R u37 (R u7 Z1962 7) 37),Z2832,Z3854⟩,⟨Z1124,Z2262,Z3187,Z4001⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4141,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u90 Z1537 90),(R (R Z2458 u44 44) u64 64),Z3449⟩,⟨(R u7 Z722 7),(R u66 Z1757 66),Z2682,Z3715⟩,⟨(R Z938 u27 27),Z2064,(R u57 Z2920 57),Z3885⟩,⟨(R u71 Z1165 71),Z2299,(R Z3234 u64 64),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4078,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R u56 Z1202 56),(R u14 Z2342 14),Z3306⟩,⟨Z500,(R u91 Z1584 91),(R u57 Z2497 57),Z3528⟩,⟨(R u14 Z770 14),Z1868,(R u56 Z2755 56),Z3775⟩,⟨Z1003,Z2170,(R (R (R Z3101 u92 92) u122 122) u123 123),Z3945⟩⟩,⟨⟨⟨Z184,(R Z4109 u36 36),Z184,Z184⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),(R Z2379 u78 78),Z3337⟩,⟨(R Z571 u44 44),(R Z1627 u30 30),Z2574,Z3618⟩,⟨(R Z806 u78 78),(R u37 Z1907 37),Z2797,Z3821⟩,⟨(R Z1049 u5 5),Z2250,(R u121 Z3142 121),Z3985⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4128,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1461,Z2411,Z3408⟩,⟨Z618,(R u37 (R u1 Z1672 1) 37),Z2630,Z3668⟩,⟨(R u66 Z902 66),(R u101 (R u71 Z1988 71) 101),(R Z2856 u120 120),Z3873⟩,⟨(R u7 Z1132 7),Z2266,Z3198,Z4008⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4146,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1550 u78 78),Z2464,Z3477⟩,⟨(R u71 Z736 71),(R Z1788 u36 36),Z2689,Z3722⟩,⟨(R u91 Z961 91),(R u57 Z2076 57),(R u57 Z2924 57),Z3901⟩,⟨(R u71 Z1174 71),(R u101 Z2311 101),Z3246,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4089,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1219,(R u14 Z2347 14),(R Z3316 u120 120)⟩,⟨(R u91 Z529 91),Z1589,(R u121 Z2519 121),Z3540⟩,⟨(R u14 Z774 14),(R u37 Z1879 37),(R u56 Z2764 56),Z3782⟩,⟨(R Z1020 u92 92),(R Z2194 u44 44),(R u57 Z3106 57),Z3950⟩⟩,⟨⟨⟨Z247,Z4114,Z247,Z247⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2383,Z3353⟩,⟨Z579,(R Z1631 u64 64),(R Z2591 u122 122),Z3633⟩,⟨(R u1 Z814 1),(R u37 Z1911 37),Z2806,Z3827⟩,⟨(R (R Z1075 u69 69) u81 81),Z2254,Z3158,Z3990⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4132,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1494 u89 89),Z2430,Z3432⟩,⟨(R u14 Z654 14),Z1729,(R Z2642 u123 123),Z3691⟩,⟨(R u66 Z906 66),Z2011,(R u56 Z2875 56),Z3877⟩,⟨(R u7 Z1143 7),Z2270,(R Z3206 u122 122),Z4012⟩⟩,⟨⟨⟨Z440,Z4151,Z440,Z440⟩,Z1557,Z2473,Z3501⟩,⟨(R u71 Z745 71),(R (R Z1817 u67 67) u97 97),Z2700,Z3752⟩,⟨Z972,(R (R Z2112 u73 73) u97 97),(R u57 Z2928 57),Z3918⟩,⟨(R u56 Z1186 56),(R u101 Z2320 101),(R Z3259 u123 123),Z4064⟩⟩⟩,⟨⟨⟨⟨Z158,Z4099,Z158,Z158⟩,(R Z1230 u120 120),Z2358,Z3321⟩,⟨Z547,(R u91 Z1597 91),(R (R Z2562 u52 52) u58 58),Z3596⟩,⟨Z778,(R u101 Z1891 101),(R u56 Z2768 56),Z3787⟩,⟨Z1025,Z2203,(R u57 Z3116 57),Z3954⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4118,(R u66 Z285 66),(R u66 Z285 66)⟩,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2389,Z3375⟩,⟨(R Z596 u92 92),Z1641,(R Z2615 u52 52),Z3644⟩,⟨Z833,(R u101 Z1934 101),(R u56 Z2811 56),Z3831⟩,⟨(R Z1102 u30 30),Z2258,(R (R Z3182 u30 30) u64 64),Z3994⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4137 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1499 u89 89),Z2437,Z3437⟩,⟨(R u7 Z713 7),(R u66 Z1751 66),Z2675,Z3708⟩,⟨Z917,Z2048,(R (R u56 Z2883 56) u64 64),Z3881⟩,⟨(R u7 Z1149 7),(R u37 Z2278 37),Z3211,Z4050⟩⟩,⟨⟨⟨(R u14 Z453 14),Z4156,(R u14 Z453 14),(R u14 Z453 14)⟩,Z1569,Z2483,Z3510⟩,⟨(R u71 Z751 71),Z1853,(R u101 Z2732 101),Z3757⟩,⟨(R Z992 u52 52),(R (R Z2141 u44 44) u58 58),(R u121 Z2942 121),Z3927⟩,⟨Z1194,Z2330,Z3291,Z4069⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478313 ok2478313)
