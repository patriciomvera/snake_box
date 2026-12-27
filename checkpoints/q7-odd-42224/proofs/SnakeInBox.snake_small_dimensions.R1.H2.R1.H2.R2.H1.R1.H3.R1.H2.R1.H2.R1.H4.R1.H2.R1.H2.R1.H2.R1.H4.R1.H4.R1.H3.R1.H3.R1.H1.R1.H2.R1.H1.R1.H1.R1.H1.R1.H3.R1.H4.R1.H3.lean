import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2449823 : Store4 := (node (node (node (node (node (lf 286739) (lf 100617327796375) (lf 6778806307) (lf 3227987)) (node (lf 14026940553) (lf 7896134315035445444742) (lf 1080992019110232232) (lf 17046929534)) (node (lf 6375596055) (lf 101553901283135817486237712) (lf 9445818464107209818288) (lf 125357748158536)) (node (lf 97318121824393) (lf 4501428942933745877018) (lf 141304358756543) (lf 97318121824393))) (node (node (lf 13221601413) (lf 1564735) (lf 1062977070778040516) (lf 3219847)) (node (lf 1253509) (lf 7969930299079227113608) (lf 1639370194860933196) (lf 1573036)) (node (lf 1297089471455674384) (lf 1794259) (lf 1859795) (lf 17047347326)) (node (lf 129754184655018) (lf 16980386013) (lf 141304224555201) (lf 129754184655018))) (node (node (lf 92918464454789) (lf 106115691389105) (lf 9076843046387410583718) (lf 2064519)) (node (lf 118209782145171) (lf 7315529805) (lf 139104127393965) (lf 13893025846)) (node (lf 15235113123) (lf 9076798002144061571270) (lf 17114783959) (lf 16913317990)) (node (lf 1450033) (lf 105785658223678075989245982) (lf 3211535) (lf 1450033))) (node (node (lf 1695889) (lf 55530505183301) (lf 7584161865) (lf 16912678936)) (node (lf 1269787) (lf 778319) (lf 140203773485287) (lf 16107700336)) (node (lf 100616656707747) (lf 5973286937) (lf 141304224768237) (lf 100616656707747)) (node (lf 132503030833297) (lf 53332555735073) (lf 3309873) (lf 132503030833297)))) (node (node (node (lf 1597573) (lf 9076653869361651925158) (lf 15504023779) (lf 3244381)) (node (lf 7674638256168252833928) (lf 44535120453701) (lf 7449960547) (lf 13087604776)) (node (lf 14966595743) (lf 132506252353737) (lf 974947) (lf 139651399532616)) (node (lf 1044931881915957384) (lf 16846151899) (lf 9445881521099733975230) (lf 1044931881915957384))) (node (node (lf 1368199) (lf 8523341871) (lf 129757943210180) (lf 1409159)) (node (lf 30238247673875) (lf 745551) (lf 139104127639781) (lf 1695916)) (node (lf 123708011454623) (lf 14698569875) (lf 2023543) (lf 16913186902)) (node (lf 129754184654988) (lf 16980353229) (lf 3187075) (lf 129754184654988))) (node (node (lf 110512261177481) (lf 141300197695665) (lf 62129454243941) (lf 11543969816)) (node (lf 1253401) (lf 14027432133) (lf 69826572574823) (lf 126456051843126)) (node (lf 335877) (lf 9076798002144061472918) (lf 16577650871) (lf 17047715966)) (node (lf 1369155862660497424) (lf 140202833862871) (lf 3211543) (lf 1369155862660497424))) (node (node (lf 927837191354318982) (lf 13758963909) (lf 132506789404901) (lf 12215091254)) (node (lf 120407060603027) (lf 1827023) (lf 9372022478413690945710) (lf 1597519)) (node (lf 127005875314855) (lf 123709622509769) (lf 140754468946140) (lf 127005875314855)) (node (lf 132504104607889) (lf 436899747296051232) (lf 3342661) (lf 132504104607889)))) (node (node (node (lf 1597587) (lf 9076653868811560468630) (lf 15504007331) (lf 3178861)) (node (lf 45081721749523) (lf 3246987285079943315464) (lf 16846282987) (lf 117659019165736)) (node (lf 12819095703) (lf 8265082710607389065360) (lf 67078128943186) (lf 15301640271)) (node (lf 1400875) (lf 1810525) (lf 141304359002353) (lf 1400875))) (node (node (lf 40133852209157) (lf 106115691372719) (lf 4353927054535982596166) (lf 13422878792)) (node (lf 47832447000599) (lf 1925325) (lf 132507057823949) (lf 15436447846)) (node (lf 106113677861009) (lf 1761367) (lf 974903) (lf 131956428636256)) (node (lf 4228243495) (lf 1826911) (lf 3285391) (lf 4228243495))) (node (node (lf 95118293082253) (lf 1153027620231053472) (lf 62129454243913) (lf 109961363914776)) (node (lf 396334361072549896) (lf 15906480325) (lf 69826438291503) (lf 1597632)) (node (lf 30239321546787) (lf 6510288983) (lf 8523833435) (lf 30239321546787)) (node (lf 106114751783081) (lf 140202699612319) (lf 3178785) (lf 106114751783081))) (node (node (lf 5435957257) (lf 15369543813) (lf 132506789404841) (lf 1278031)) (node (lf 10805813389) (lf 62127843418185) (lf 508967238281003088) (lf 15302418532)) (node (lf 8486285992611741450374) (lf 15101272217) (lf 69826438225983) (lf 8486285992611741450374)) (node (lf 34638307581975) (lf 8302034753247350751392) (lf 3162443) (lf 34638307581975)))) (node (node (node (lf 565253) (lf 106115288604825) (lf 7315693667) (lf 3309935)) (node (lf 10403111059) (lf 128107668906183) (lf 1941613) (lf 131952670539816)) (node (lf 1318945) (lf 5839151123) (lf 2023603) (lf 16107823216)) (node (lf 129204227498147) (lf 16980353243) (lf 141304358904001) (lf 129204227498147))) (node (node (lf 40134926016521) (lf 140200686117023) (lf 4353927053985891008550) (lf 15033491552)) (node (lf 100615582834835) (lf 1925339) (lf 132507057627309) (lf 12886392886)) (node (lf 1335331) (lf 4353854988144777773078) (lf 7986798679) (lf 131956697071716)) (node (lf 16040468655) (lf 53332690001951) (lf 3178761) (lf 16040468655))) (node (node (lf 647199) (lf 1630403) (lf 57731273269289) (lf 123155503644696)) (node (lf 88520954929289) (lf 8707854109071898083468) (lf 140203907735787) (lf 14362869846)) (node (lf 56628540137507) (lf 5973401625) (lf 16980599003) (lf 56628540137507)) (node (lf 97318390276241) (lf 9371950412022486253726) (lf 3326247) (lf 97318390276241))) (node (node (lf 9731940489) (lf 1468220762757857351) (lf 128108474212521) (lf 15302099044)) (node (lf 4228128799) (lf 53331750363153) (lf 141303419363565) (lf 17047249022)) (node (lf 2751782921) (lf 1794139) (lf 572024230268092478) (lf 2751782921)) (node (lf 64874877337622) (lf 9445746396616225063072) (lf 3293515) (lf 64874877337622))))) (node (node (node (node (lf 141839281831940) (lf 105015642742935) (lf 7181492323) (lf 3277139)) (node (lf 11879587985) (lf 8486430125394151096454) (lf 1080992018976014504) (lf 11544100904)) (node (lf 3468267126628559306774) (lf 123709085556937) (lf 9445818464106941382832) (lf 126457259802696)) (node (lf 128105521225897) (lf 14967087323) (lf 140204578693311) (lf 128105521225897))) (node (node (lf 1613957) (lf 4228309039) (lf 129757943210210) (lf 10201653272)) (node (lf 1286277) (lf 8560262138234951729288) (lf 132507057873125) (lf 1597612)) (node (lf 106113677910173) (lf 1728659) (lf 1859763) (lf 125358687682646)) (node (lf 1062946280693907596) (lf 15101304989) (lf 141303419248833) (lf 1062946280693907596))) (node (node (lf 110511187370117) (lf 106115691389089) (lf 9076870068535266164902) (lf 17046757502)) (node (lf 118209782210711) (lf 6241755205) (lf 1957999) (lf 117659958689846)) (node (lf 1017911383730471075) (lf 8191327264458147414166) (lf 17114783927) (lf 139653412798566)) (node (lf 62125695688745) (lf 123710025195735) (lf 3244303) (lf 62125695688745))) (node (node (lf 1302663) (lf 55530236715013) (lf 7584161833) (lf 139648178307096)) (node (lf 6107127827) (lf 909391) (lf 140203773452463) (lf 2064576)) (node (lf 127004935774371) (lf 15101272279) (lf 141304224653533) (lf 127004935774371)) (node (lf 106114751733905) (lf 436900847076180048) (lf 3350935) (lf 106114751733905)))) (node (node (node (lf 1204359) (lf 9076653869361651925142) (lf 15772459235) (lf 3244383)) (node (lf 1204243) (lf 40136939708425) (lf 16040960235) (lf 109962437656616)) (node (lf 10671579287) (lf 132505178546321) (lf 1007715) (lf 14362001487)) (node (lf 1044936279962468488) (lf 14967070875) (lf 9445881521099197104318) (lf 1044936279962468488))) (node (node (lf 1630343) (lf 8523341855) (lf 1892455) (lf 12214919222)) (node (lf 47830433718291) (lf 1486246157188972620) (lf 130307900350637) (lf 14362706006)) (node (lf 106113677893785) (lf 14832787653) (lf 1040503) (lf 139652339056726)) (node (lf 3288719399) (lf 14832738461) (lf 3195139) (lf 3288719399))) (node (node (lf 110512261243017) (lf 869299194036617376) (lf 7047274597) (lf 100065759117336)) (node (lf 18143619768329) (lf 14832771277) (lf 62129856897071) (lf 131953610063926)) (node (lf 827433) (lf 9076798001593970114710) (lf 1144050110474928310) (lf 827433)) (node (lf 97318524526761) (lf 123710025162911) (lf 3326231) (lf 97318524526761))) (node (node (lf 1187857) (lf 15369576645) (lf 128108608659657) (lf 1573020)) (node (lf 86871888846994) (lf 1958095) (lf 1974385) (lf 1695939)) (node (lf 100617059360931) (lf 123709622509721) (lf 139105000063196) (lf 100617059360931)) (node (lf 12282388643) (lf 123710025212113) (lf 3211591) (lf 12282388643)))) (node (node (node (lf 1597603) (lf 106115288719529) (lf 15772442787) (lf 3195245)) (node (lf 1237139) (lf 3837319124235667931144) (lf 16040943787) (lf 123156577386536)) (node (lf 14966579351) (lf 8855378520966094717072) (lf 2056439) (lf 15302516836)) (node (lf 1342130966160039970) (lf 191321265094732) (lf 141304359002337) (lf 1342130966160039970))) (node (node (lf 40134925950981) (lf 106115691372703) (lf 4353927054535982596134) (lf 1105999)) (node (lf 47832446984211) (lf 1794255) (lf 132507057823917) (lf 16107536496)) (node (lf 123708011454617) (lf 52232775720983) (lf 8523800679) (lf 16913268832)) (node (lf 7449468967) (lf 53332690034775) (lf 3293443) (lf 7449468967))) (node (node (lf 95118293049477) (lf 9445602264933327044768) (lf 62129454243881) (lf 10201194520)) (node (lf 48380659310600) (lf 13758931085) (lf 110620845065368920025317422) (lf 13423345736)) (node (lf 30239724216359) (lf 53332287348761) (lf 1040507) (lf 30239724216359)) (node (lf 132503030849705) (lf 140202699579551) (lf 3211559) (lf 132503030849705))) (node (node (lf 3288604689) (lf 8412634141899923931268) (lf 128108608430249) (lf 1695900)) (node (lf 121506840682637) (lf 62128917192781) (lf 508967238281003056) (lf 15436636262)) (node (lf 8486322024707295297670) (lf 14564270233) (lf 572024230805094494) (lf 8486322024707295297670)) (node (lf 65425170161703) (lf 9445746397716005191840) (lf 3195211) (lf 65425170161703)))) (node (node (node (lf 9463472261) (lf 101717040758936) (lf 486445941139456068) (lf 3342703)) (node (lf 1253523) (lf 128107668971721) (lf 62129722712165) (lf 16912810024)) (node (lf 53328528793625) (lf 6107586579) (lf 2056419) (lf 2064463)) (node (lf 95669055742114) (lf 14832853149) (lf 141304358772929) (lf 95669055742114))) (node (node (lf 40134926082057) (lf 140200551833775) (lf 9076870068535266394310) (lf 15301927012)) (node (lf 118207768879251) (lf 1053962173398220994) (lf 139104127590605) (lf 13087719478)) (node (lf 319523) (lf 4353827965996922093590) (lf 7986798647) (lf 16913301604)) (node (lf 11745452199) (lf 69825498701855) (lf 3211529) (lf 11745452199))) (node (node (lf 647215) (lf 1728707) (lf 7584161893) (lf 125354526933016)) (node (lf 119307817394327) (lf 1695823) (lf 140203907735783) (lf 15033958496)) (node (lf 56628540203047) (lf 6510288969) (lf 17114816747) (lf 56628540203047)) (node (lf 132503030833321) (lf 1843297) (lf 3195179) (lf 132503030833321))) (node (node (lf 14026940557) (lf 1468229558850879559) (lf 132506789159081) (lf 15436316774)) (node (lf 6375612447) (lf 62127843385361) (lf 141303419314385) (lf 13422420040)) (node (lf 3288670217) (lf 6376104027) (lf 572022031244836926) (lf 3288670217)) (node (lf 105015777091763) (lf 1859683) (lf 3342667) (lf 105015777091763))))) (node (node (node (node (lf 1106053) (lf 135802505322663) (lf 6913024035) (lf 3342675)) (node (lf 14027071633) (lf 8486466157489704943750) (lf 1925227) (lf 100066832859176)) (node (lf 10805829783) (lf 132506252353741) (lf 9445818463007429755056) (lf 131954818023496)) (node (lf 828759099802173576) (lf 16846135515) (lf 9445881521099734106334) (lf 828759099802173576))) (node (node (lf 1122439) (lf 4228309023) (lf 127558718603460) (lf 1278087)) (node (lf 85772108710020) (lf 8560262142083443769480) (lf 139104396091627) (lf 13423181896)) (node (lf 123705863954589) (lf 14698602707) (lf 1728691) (lf 126458199326806)) (node (lf 1062946280693907596) (lf 139103322218701) (lf 1157564759124345056) (lf 1062946280693907596))) (node (node (lf 110512261111941) (lf 141300197744825) (lf 9076870067985174806694) (lf 10470227992)) (node (lf 6715326495144419672198) (lf 7315497029) (lf 62129856929895) (lf 123157516910646)) (node (lf 335907) (lf 9076798002144061571222) (lf 16577781975) (lf 16913399920)) (node (lf 62125695639569) (lf 140202833862875) (lf 3293455) (lf 62125695639569))) (node (node (lf 1695903) (lf 1459208065542299652) (lf 62129453998121) (lf 11275567144)) (node (lf 1270064574955216914) (lf 1712335) (lf 8855513644349823500462) (lf 17047224446)) (node (lf 100617059377319) (lf 14564384969) (lf 1153060609606910172) (lf 100617059377319)) (node (lf 132504104607913) (lf 436900847076180000) (lf 3178821) (lf 132504104607913)))) (node (node (node (lf 1335431) (lf 9076626847213796245654) (lf 15369789603) (lf 3318163)) (node (lf 1812127763) (lf 44535120453641) (lf 15906726115) (lf 11274936360)) (node (lf 12819095707) (lf 132506252353681) (lf 1007699) (lf 14362992726)) (node (lf 8560118009301034123400) (lf 16846119067) (lf 9445881518900173848766) (lf 8560118009301034123400))) (node (node (lf 1122313) (lf 69823216672815) (lf 61029942616103) (lf 1572999)) (node (lf 30238650343447) (lf 1695949) (lf 139104127639725) (lf 15033794656)) (node (lf 106113677893777) (lf 1777861) (lf 974951) (lf 125359358771296)) (node (lf 4228259887) (lf 16980353181) (lf 3227907) (lf 4228259887))) (node (node (lf 7379382255801213173892) (lf 1153027620231119024) (lf 57731273498665) (lf 12886147096)) (node (lf 48380659310614) (lf 15906513101) (lf 69826572574767) (lf 16912924726)) (node (lf 827397) (lf 1777753) (lf 2056315) (lf 827397)) (node (lf 106114751783085) (lf 140202833862815) (lf 3195163) (lf 106114751783085))) (node (node (lf 2214731785) (lf 13490495621) (lf 128108608659625) (lf 1597596)) (node (lf 119857371898002) (lf 1712209) (lf 62129856946257) (lf 14362894422)) (node (lf 127005875298467) (lf 119311441666201) (lf 140754468831452) (lf 127005875298467)) (node (lf 12282388627) (lf 123710025179345) (lf 3227975) (lf 12282388627)))) (node (node (node (lf 873787397950718084) (lf 106115288719513) (lf 8634112179769926238370) (lf 3342701)) (node (lf 1269907) (lf 3837319128084159971336) (lf 15772442795) (lf 125355600674856)) (node (lf 14966841503) (lf 1728595) (lf 2023651) (lf 15436734566)) (node (lf 96218878664867) (lf 15101305051) (lf 141304359002305) (lf 96218878664867))) (node (node (lf 22541666230281) (lf 140200686117047) (lf 4353900032388126785574) (lf 1695879)) (node (lf 47832447049751) (lf 1925327) (lf 139104396091597) (lf 2064556)) (node (lf 123708011454609) (lf 52232641372183) (lf 8523800663) (lf 139653010145376)) (node (lf 7449600047) (lf 69825498701915) (lf 3326211) (lf 7449600047))) (node (node (lf 112711552966797) (lf 1153027619828400288) (lf 7047274569) (lf 13892780056)) (node (lf 10805780631) (lf 15906611405) (lf 110621361574202983892762670) (lf 1572943)) (node (lf 56628003282983) (lf 5973401673) (lf 17114833147) (lf 56628003282983)) (node (lf 132504104607919) (lf 8265145767599913156766) (lf 3227943) (lf 132504104607919))) (node (node (lf 5436088337) (lf 1630279) (lf 132506789388489) (lf 14362574934)) (node (lf 14832345229) (lf 53331750395921) (lf 508967238012370992) (lf 16107724912)) (node (lf 1384489) (lf 123709622395033) (lf 572024230805094462) (lf 1384489)) (node (lf 64875347238950) (lf 9445746397716005126304) (lf 3244363) (lf 64875347238950)))) (node (node (node (lf 1122437) (lf 516123) (lf 130307497681093) (lf 3252619)) (node (lf 1286291) (lf 128107668906121) (lf 62129722662989) (lf 139649252048936)) (node (lf 53328528744465) (lf 1522266157846519826) (lf 2056403) (lf 2064591)) (node (lf 128654538793122) (lf 139103053766813) (lf 141304224686305) (lf 128654538793122))) (node (node (lf 9740205143287027277828) (lf 140200551833759) (lf 9076870068535266394278) (lf 15436144742)) (node (lf 100615985504407) (lf 5436448837) (lf 139104127590573) (lf 109963377180726)) (node (lf 2886000675) (lf 4353854988144777674774) (lf 7986667575) (lf 139653278580836)) (node (lf 16040452267) (lf 69825364451415) (lf 3326217) (lf 16040452267))) (node (node (lf 1216014783430770704) (lf 1859779) (lf 7047258185) (lf 126454038577176)) (node (lf 12416458905) (lf 663631) (lf 132507192058031) (lf 15302393956)) (node (lf 10846928735012546469922) (lf 53332287234073) (lf 17114816731) (lf 10846928735012546469922)) (node (lf 106114751766673) (lf 53332690051105) (lf 3309867) (lf 106114751766673))) (node (node (lf 10805715081) (lf 1468229559387799623) (lf 1080992019110461640) (lf 16107405424)) (node (lf 2080595991) (lf 62128917192721) (lf 9445818464107210014896) (lf 13893173320)) (node (lf 468400752277372936) (lf 6241869907) (lf 141304358887647) (lf 468400752277372936)) (node (lf 105015777091735) (lf 6913040483) (lf 3178833) (lf 105015777091735))))) (node (node (node (node (lf 1335429) (lf 7010591510958326464662) (lf 13060772241828668530722) (lf 3178845)) (node (lf 14027202705) (lf 1646665) (lf 7449976939) (lf 12886278184)) (node (lf 12819112095) (lf 132505178579089) (lf 1007735) (lf 16913072200)) (node (lf 1044936280432255142) (lf 14967070931) (lf 9445881521099734106302) (lf 1044936280432255142))) (node (node (lf 1237127) (lf 8523341879) (lf 129757741859012) (lf 11275395112)) (node (lf 1237015) (lf 647245) (lf 132507057873069) (lf 1409103)) (node (lf 106113677910169) (lf 14430134419) (lf 1126035161941164210) (lf 131955757547606)) (node (lf 129753983303820) (lf 139103322218653) (lf 1157564758318907584) (lf 129753983303820))) (node (node (lf 92919001391241) (lf 141300197744817) (lf 1908841) (lf 92369177608216)) (node (lf 7895918115861830975622) (lf 7315628109) (lf 69826572574827) (lf 125356540198966)) (node (lf 827427) (lf 9076770979996205891734) (lf 16577781943) (lf 139654083887216)) (node (lf 1369121227842846736) (lf 123710025195679) (lf 3326223) (lf 1369121227842846736))) (node (node (lf 1695919) (lf 1459221259950268420) (lf 7047028777) (lf 1409180)) (node (lf 120407194837147) (lf 1695943) (lf 9372026984762365821102) (lf 13423370312)) (node (lf 127005338443943) (lf 14564384921) (lf 140754468946156) (lf 127005338443943)) (node (lf 132503030800529) (lf 436900846807679008) (lf 3227973) (lf 132503030800529)))) (node (node (node (lf 1335443) (lf 9076653869361651826838) (lf 15772475619) (lf 3342691)) (node (lf 5570224147) (lf 3837319128084159971396) (lf 15906726059) (lf 13892911144)) (node (lf 14966579355) (lf 8855446076609906966728) (lf 811091) (lf 15034081376)) (node (lf 1044936280432255112) (lf 9224371956933029675162) (lf 9408965512754617893054) (lf 1044936280432255112))) (node (node (lf 22541666164741) (lf 69823216672799) (lf 61029808136231) (lf 1597575)) (node (lf 47830836387863) (lf 1794253) (lf 139104396091621) (lf 15302230116)) (node (lf 123708011454621) (lf 120960776290500) (lf 974935) (lf 126458870415456)) (node (lf 7449485359) (lf 139103053652125) (lf 3252619) (lf 7449485359))) (node (node (lf 7379454317793297612932) (lf 1153027620231119008) (lf 7584161895) (lf 13087473688)) (node (lf 48380189523976) (lf 14832738501) (lf 69826438324327) (lf 139650191573046)) (node (lf 1368103) (lf 53332287348809) (lf 8523833451) (lf 1368103)) (node (lf 132503030849709) (lf 140202699612375) (lf 3244315) (lf 132503030849709))) (node (node (lf 3288473609) (lf 15369609413) (lf 132506789404873) (lf 13423050824)) (node (lf 10537361549) (lf 53331750395977) (lf 62129856716849) (lf 15033983072)) (node (lf 127005875364007) (lf 15101272265) (lf 2089087) (lf 127005875364007)) (node (lf 1499191) (lf 9445746397716005191888) (lf 3342663) (lf 1499191)))) (node (node (node (lf 73733) (lf 101717107875993) (lf 1876069) (lf 3211631)) (node (lf 1466515) (lf 3837319128084159954952) (lf 9224444023324234498218) (lf 126455112319016)) (node (lf 8191210140627843104918) (lf 6107619411) (lf 2023635) (lf 16107044943)) (node (lf 129204361732267) (lf 139103322218715) (lf 141304358904033) (lf 129204361732267))) (node (node (lf 40133852274697) (lf 140200686117039) (lf 4353927054535982366758) (lf 14362402902)) (node (lf 10256777031044749778962) (lf 1794243) (lf 139104396091565) (lf 17047060606)) (node (lf 8264866511433774596240) (lf 4353854988144777773126) (lf 8523800631) (lf 126459138850916)) (node (lf 12819243183) (lf 69825498701911) (lf 3350935) (lf 12819243183))) (node (node (lf 918820095555379332) (lf 1614019) (lf 7047274537) (lf 117657945423896)) (node (lf 10268893321) (lf 14832738445) (lf 132507192090855) (lf 1695936)) (node (lf 56628540153895) (lf 48934106505241) (lf 16980599019) (lf 56628540153895)) (node (lf 106114751766697) (lf 9371954918371161129118) (lf 3309863) (lf 106114751766697))) (node (node (lf 5436219409) (lf 56630687899719) (lf 132506789388457) (lf 15033663584)) (node (lf 990879889489084556) (lf 62128917192777) (lf 508966138500743216) (lf 2064579)) (node (lf 3288670247) (lf 1008925627905540248) (lf 572024230804963390) (lf 3288670247)) (node (lf 64875347238934) (lf 9445746397715736690848) (lf 3260747) (lf 64875347238934)))) (node (node (node (lf 1155205) (lf 67074370387994) (lf 130307766132933) (lf 3187075)) (node (lf 1286297) (lf 8560262142083443769540) (lf 1639371844329750604) (lf 12215222326)) (node (lf 1297054836638023696) (lf 1761491) (lf 2056371) (lf 17046683727)) (node (lf 96768634470540) (lf 15101305037) (lf 141304224686273) (lf 96768634470540))) (node (node (lf 9740205152083120300036) (lf 1144019320927797406) (lf 8781695141208057757862) (lf 16107233392)) (node (lf 118209782161559) (lf 6241787981) (lf 130307497500845) (lf 12214460470)) (node (lf 11476983971) (lf 135804653084887) (lf 17114783975) (lf 131956831289446)) (node (lf 16040583343) (lf 69825364418591) (lf 3162383) (lf 16040583343))) (node (node (lf 1433745) (lf 1613893) (lf 7047258153) (lf 131951596797976)) (node (lf 7969822190145161576584) (lf 647239) (lf 140203907735727) (lf 15436611686)) (node (lf 10847144907794660253730) (lf 6510288921) (lf 1144052860663447770) (lf 10847144907794660253730)) (node (lf 132504104607917) (lf 53332689952801) (lf 3178801) (lf 132504104607917))) (node (node (lf 11879456905) (lf 127008023060679) (lf 1049465172316979368) (lf 2064540)) (node (lf 4228112407) (lf 101553310987325458780586000) (lf 8892402629997261095088) (lf 117661166649416)) (node (lf 101716705222823) (lf 6376087579) (lf 141304358887615) (lf 101716705222823)) (node (lf 105015642841255) (lf 7181475939) (lf 3342673) (lf 105015642841255))))))
set_option maxRecDepth 524288 in
private def p2449823 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x52310c6ed0029187e37980148c3b19b400a46138de20052307c6f90029183634480148c0b1a8c00a46038dce0052300c6eb0029178e3748014856f0adc00a425984b2005212dc25b0029095e12b801484bb097400a457f8bc615fa2ecc5e30bb1172e2f185ca8b7b178c2de42ab8c1a0aaa02ec60d00b9000e3068002863b187418e45d58c3a17522f6c61d0bd917e631087bc8b5718842d545c58c42184a2dac61f0b69101e3078406863b180418e45c38c0a0c722dfc60306390aae2fc82aa80bb171402e45b58b7e01722d9c5c300b9000e2d980028aff16d400144f98afe122c27c84e68f63085c3d845f385c617ca167c257059d1e1612e87848e9f14ec3a747c986422032021c37300851ed612c87b48f5f11dc3d7430185ba0c02269c2e309a5135617184d487830b841e042ff85ba0bfa189c2eb0f910136012804c86230b94189430f85ca0c420ddc2e5061d031e01380c6818b009c062413f837604fa0b8c02902e1139617584e487af0ba41eb427384ae09ca273c2eb09cd105612e841487b30ba41ec43d585d20f52142c25905090a0612c828089d30bac274428384b20a0a027c025009d0266013809890c708d42cc825290c3132442fc3fd086521761e483f290b7151413f843a90b302c40fc45ab8b56000a42bc04103092156264857490a7117c231873890a313c427b84c7038a1de2083c1990341020e0418106909f10340a1484d8a3610f21b4c0c1041507861e4830906d20fba0e7c1e1039e01a230bc199028516b607280030b5a173a2f9c2ab09a617cc310861690970ec41a048498a92030c10548478a3e16221c2c38507061622422c51f0411210e05f83429083191c0a5865a877f086c12a43bd877e0ef43bc483f881a109a2e8c5d100b920f620485450889047e02e811f0ba316fc30f85d0907712cc214483985d20b941fb434982ae132421b43438686145c1a448378a8a09fc1a448358436092a3b1c52b0ec520ce0a586ae906314bc29886c2905f0884128482d88de136c281482b823209423d8c20b041202f43d847eb8a561faa414c233046201a2413c51d0b091c0e381846708aa1a5a381c7030d151e4e0f18792847b08ec11e80688b1b011c044458b8b1a144c2c5482585ee13da411c0a707620d12410c04903190ece18b83b3066d179e30e85e6903f06ac279481d8162033a40dc04b03192066053833a902f14fc26d843a902b14fc20885268f2f084c3cb481383ae09322fdc5fb0555204624c856a901f145c197480d87320e3a405c2f9052920262908444900f144c1044805815a02a43b0480385ee0a5a400c14b0e7904460b081108fff02c429ec53d03ed1ff60ee81cd00d11d560e3875500b91fb61ae87f28f6f155439086f90fce1cf43ae85610f6e1a043f686e48fcf1d742b085550e421be43db851b0bed17062e0805c8ebb155439086f90f6e1f9c3ae47fb84ee043e1fe843081db043c07647f989821f823fbc16904111fd623484228fe70bdc1f447f1818208323b1c5310d9d17d62fa82aa8be30aac3b185f08fdf00ec06947ed82961adc34e805503ae06a23f5c52d0e851fa623684228fcf130435b40d981b206123f2c4c10ad91f8e0b082088bef09bc21345b1855616c42fb47e180aa06a23efc153044607d23eec03b06c2033a3edc0a701991f66232848985ee0a52167c4890ace0b3c3db47d78262078c10c82528fab09bc19747d3881209ac23584248fa309c421247cf86420cba248c4910a4d074e0e980688f9b128c136c40b0841010e021826d05451e962aa87a483ab07a40ea80688f970c2c03447c9810606e403445a98b5217c415547b5850a11cc14044898ada15a425284b50f69121e2438489083515ee1498071051d15e62bd85070af11f1e0eb81848f8b14dc11381f68f4304cc3d047c384d610823e0c4c909e11efe28d856a8eeb16543ba47bd8be60aaa3ddc2270dc91ee61db85768f6f155c3dac55905751ece11b823900d11ec60b280688f5f076c0c747ad863e15041a347ab881210823d4c4bd08451e9e2aa85648f4b136c2c347a384fe15141a347a18b4209523cfc26b08491e760b081eb04191e6e11a85430b0d1e6600a825704b20a8a3cbc1650f2b1e5411881b78a32083a083c1b7020e01a23cac231040d1e4e0e880688f2312dc2b3475d8ace15b42ab875c8f0b10343c2478f8a820d123c6c27f088117362e486210b991e2e3c581d703b61b823c5c6a103ca1aca2edc1930bb6174a3c4c4bd0acd1e1e23c81888bb718842ed42a586120a923c2c09b00291e0e2c986da8f03079427e477f83ca140a3bec2270aed1dee26584c50ef3017415585c10c4217ca088c209041a04440634777875a15a23bac5550acd042e18f83468133042c04c80c48ee70edc1f24771863e0d123b7c3ad0ad51db60ab84328ed70d6437f4769863e0d02381c4570e0516e601680d0807f017401f85bf0c3e16e22e3c53b03f116de2f7817380ba16dc2e3413f827e05ca3b3c129026a01a23a8c53b0ea11d9602881a88ec716a4308849e8ec3000c02e85ab0c4217022d7c0030b5b16bc2d6475f864a0d2a3aec39907520aea3adc003055616b430e85f48eb30c340f385028eaf086412a47558b7e187c2ef475388e205a40c6475182ae07d23a7c15b099610ca3a6c35106be195a3a5c26b065d) (q (ReplayFast.packedGroup 6 0xbac174858492af01240c742cf895e0b3c2b3851b084d255601880d292a707ac0b6820c803b007406f47f183d6096203fc18700fe062a248c49109cd1dae0f687f0840f19cc3b541b7836e081a4a8c2770a6a0edc218850b0ae51dfe2cf877e88871514239827f0885253e01d835d01a5253625e8774904f0b9c17482eb0a82209c1a54329865202541c7494b80220024052494985ee0f8a107c21903c607444148069017a083a4a3c0bf0a920d9c08549458a7e25123d0c21903ae1e823e5c499072215b23d2c555022a14fc3d281d5046e1f2a4a2c4e3046e161a4a1c217017a037a4a0c75d0ad123f60a385ae908f15542c88568905b04b409180688f9720b408a87ca80df01bc03884f6862708d42a1824f049a211c189438587060e1447e8584927f0f242cb8584822b136c29f8585022a161a49ec07100da0f9a469c8d3066d24ee13b83369273076c27e405f80be013249bc277067924d608e80d0926714ec42c48cf919e0342498c2210232092a497c0a7041924b60518272908f0414084884692571334263877892530bdc22887c0924f014c0d4848f833e123c0ce4925829e10da491c03905f6248622882770529247e22485330992043a430c44910c11fee29a84c90ff5211e423820a923b07ac2a3816d0421246e17b83e692330d1c1a08113018b024c062491790aa142c218491587620f9a489c277086d243e2a7890e9117126c4454911863e0cba487c5510ef12436130828e9217029c1a149098a1e10c2483c5510ae5177617e85dc920b09d419e490384ee10c2232c2f708ca13d2480c559073215a247fc3b707c523f611b84e491f704b447cc1e304a923de2578567059e146c21048f588121102479c0a7076217ea478c75d116523be2d588ed8bd609e20e9c1e703a523ae13c85ed0be916de219843102aa16dc13c48e9820a0312473c32f11cb008c13948e3805e034a3adc31706321d6a3b0c1eb03da095a057c0af01561d82470c3c90ed1237e29a83b70ae5237606083270f451dee27b84f305fa0bcc3bd48db844e21ca46cc2270ea1235e11282230b651d960ee876491ab093c12a81dd0f650ffe1ff841a916f02b445b48d38a1e10d2468c4d90ab61612467c1f102f923362a3841102da10f245dc8bb0495232e11385749193089c10f41c9839205f2463c07301a5231608d80ad01a1230e2638574918300ec14a48bf85ba0b841f148bd85ba0b8c27848bb8eca20a245cc5df039122de11281f6916b1c740098009002219b23dac5590aae195400487b4916712bc2b248b18aae15643e448af8aae15643ecc8ab0fb11fce3f988ad896e130445448ab895e12ec454c7190026002400880148fb31ce438984b5002600243ec48a7914e226e25b889a914f1acc25786ae8d471a8c35048a581fe03323dac6550aae15643da486f89ee21bc17e85c09147005c0be48a1880a10d244fc5950b421cd23c1c7830dc9227616e82e309e9226e25e87389133096c12e8526912f0b7417083e6912b1c7c2ca86d4912716ac2e945d18ba21b942c886e08ba316542cf87468b5b12f42b5422b8aa603ec11580cc87030ed41c0408d86fe0232115c553020208aa07dc0f901f615da090c5d10241023604685ac91230b8c1708572911f154c1dd822a90df13dc27982f310dd08a62a98229099a15d23dfc7bf084d22263478888911b130c21e488b893a17d2444c009002600443064887899214cc2b94885841a0914108422b845615da441c557095215aa440c255049e08cc3fe487f844221c23e4c6d70f9121f622287148ed700243b5487b860216a42fe48798916139243bc093018d21d636080130012004431a48738aa61ee2438c55310a906e60dc84e485f30be4177886690df131c2fc486d84ea0a3a3dcc5350f712156299885490d716cc2f6827a834701ec0d14869896e15b2433c3b507761de2432c035101b0474069480990120d2a3f9c6a90d6612d43dec0090f791f6600886128f93004c00880090c491a8e2b485590ada130425686d70f92004c35145dd85e61de20c9c3b104ea0d0a001c0030bba064a3e4c5690ada155c2ac84c100111ef600880130c09173604680e50b9a02da3dac0130022193a3b5c0130022187237cc03b06ba1f620a8c15302a2201237bc2df0b6e09f237ac53703e91bce29f84e108751bc627c87608ddf075c10c824a8ddb1c3c1af86548dcf1b9c38746eb8cc60d7c39a46e98c720d7c32746e786a21c32368c6d10ed61942368c35506c2195a35dc35f06b619422fdc343068a151414145bf8816149a2d8c52b0fd605b4307404180820222200c3b5076e17ec2d885bf0afe1004288443f8cca052c33c4057887e145422140218042015a351c0110c491a261ad87f2802b18fc00a46398c721aea336c6410d45193e311864e8c6b18ac34446258c5a19b2310c6370c41187e31e861e8c3b189430e46138c76184a307c6430c1d1836313860c8c0b18a430246038c62180a317c5590f91178e17387b4857718d415d44f98c66178a12cc02b04b106fe0df84f8827f00a409f428585ce0a12140c2e705010a0e17382828c0318d4300427d85be09f213dc2df04f509e616f8278857718bc15d401380260aea004c0090575004600882ba802b1bd400a46bb8dde0052351c6f70029193e32780148d131aec00a466d8da2) (ReplayFast.packedGroup 6 0x1941748365018905fe38e83ad0ce5018632a8719034e1c84289871d0ace15a424c817f0a8a1c5422784c909e60704128871d00ca01840c183ad026d060e1d0871c82ff1c341ac82b50e1e069c390870d076e144c38e805305ce0bac2b4839107ca046412782510426060c0bf80570a950ad638e82e905ca0ad205cc1a70e42006c38e8053043202e42a485470e1a1c5430087a10d51180638c84c9089e1c3c37383b711be142c28684330672053c159c0a7036d069e38e82e905d6267a05cc6c10e3a1c640d382b30aa61f14438814f0aee029c38a80b90e1a0edc41c870e855b1bf43868719055a1c3c1bb82f7076e0f8c1c8832f125a19ca16dc57f0bdd006e16d801b0d821c7438c82e705d20bac0d386010caa1ffc0fb870d014e0d2c05c851d0e2a163c43887208c03014c33986a902561bba16dc01b0d82053c159c71d034e07d200dc71d00a61c6417382e9136a084c39087e305661c5400d854d110e0b6c45682018c02028c339401b8e321c744da872100a6084c15987150992113c17382e90036053c21983fb0a16221c16d8201063e149a145c28b019d0b6e38e82e505d21c341db870f056b2684339401b80a6084c3f18067056a08240ce81ed0c02014c35481d7033e006c0c242b380a60b9c17581690412148c22240c5818a0d0a105c213036d014e029868e81730b9c17482eb1011014e38e86d700a61b0405c870f0a62069c3a881f5134e1c5438688730e42165443e89a2834f0ba41758221044e267c39040b98e3a1b5c2d080530d820b9417483a107de0dbc4c286fc80a71b5c38e82b3056a0ab44db851f0a3a144c2aa8721034e085416d870d0e261c3c43982210416082405c89c10e2a1aa40b680528e2726f40d342db85ce0ba44d641a78e3a26dc2aa87210a561c6428d86d702ea13ac15982b505ca0ba41568229040e1aa44d0870f111e069c16d814b0e2612f4213842304d612040b689aa85b71aa415682b3056a014e0298206834f1c3c32a895901160b6c4dc4053856a019c0ce860100a6069c25e89ae93831c64264855310e2237c110870f0b4204cc12749bf875a16b24dec6d70e3a20e62d08371107126ee1d08568936f1c7415982b5055a081c35483ad136d26e64c188650b6526de2d689ae936b0ba417585550a86163a4d9c50d110d26c6053833c8dcf1b9c37649ad817e0d2a43ec5130a360b9c175814f02ae21f24d5c2e705d6146c2898444934f0b9c17482eb0ea207d40fb8715029e029c40447198e321b5a4acc2e705d20d341ac89aa8e33269c38c82e505d625642cf871c92630edc3dc893107c91b9e17382e9069a1b9a4acc9ad0a01209e17382e905d614a4295852d0a6214bc39087150d821c342c58959104e146c1018444930b0e8417282e907de0fd41b18371069a046438689850ca926be0a58712935b077c35446e790861b9a41cc133107126ae38689a98a921da24acc54312b1269e15982b50fe61c724d2c0a903f1268e29f89589013151440449a18b4204bc1d383f4933f16542c5499d90a61a6239bc14b0e6d142628481f49097247c44382751095208e41185768bef12fc2fb4999895626624c2c0b11309266e26084ad0025266625f8012932f09a41d5832e932b159c16a8568901700e440546f5844e1bd243ac399075221d24c9c4bd0ab215aa4c8c4ed099a0fa41f1811d10cd263e2a883b50ae613b41f1498d8a060b3427e40f581ea1a7c3de86cc9317014c0d449898aee06d42b9498784aa093c0f487b281eb03d434f44a38946108a07ac1df01ea06a425b86cc930b00ec0684983829205142d74981842a082a446c53b02ae07e225cc14f1119129e25c84a7116925fe01a8934925700dc49543858aba0e124b4c0290056015a44ec2e705d6015a200c2e10801214645e88508ef722743bd492b86ba202a17cc2e105f10e1615c8384924f0b8c49545dd85ba17721dec2e10779219e17088668f1b084c3c648eb85c223aa47dc21311f5212600389268f4b16443d24111801a04423fdc2131091112622487fa820f12ac083485783b2215a100c5190401256e2cc895a8477150c11d493f8a8224fa3fac4090fe916c62d887628ed715243b548ad8a9225a2455c4ad1159227e25488aa8f07227c3c147bd8b3e21a2379c40f0de50b4e35487bc80430b4c01045e38056178a142c02b05090a0e015828292ef1c84004897692fb12b42b3497b82ae24ca4bcc395073e004a4bbc721002600443074975895a15b2484c45104ee242419d49738a2a108a4b7c1690a8e23d24b6c4bd035125760f188568923151c0b481eb0fc604442088231063e1244222478d88e6151c0b4827f0f1a11040f181d112dd0a661a582990689011602281848f1b05a4239895d0f1923ae1db83b511d52576291851502d211cc4ae426d84d611e413648fb92da23ec414497184e2109c3df840b07320ea400448f588da23d2100c52504020d2a4b7c523031521260b281d1030d0a060158280831720a4424806880ff01fc026818a92db093412781d1105925ae208816308790446007811092d30c9c060834a92cf07b40634965804e00a4106423b82ca08ec104411183d604423f1c1eb0fc525764ae8209031a01244144963872215a24b0c1eb03da18924afc22710e1257601280290319256e11b84df0b0d2186299886092b3))) (q (q (ReplayFast.packedGroup 6 0x3ac326416f842a24fc0b7879481bb14ac39580eb0cc6037405085b08e5714ac07586630a5e1cac1b388090a5603ac3318763042a14bc39580bf003a16c6295852f0e561d8c05f8529128e026c3f885b10419269e10b8169036d268e0b4820e83cf15740f349a187a601a20c6c169041e06324cfc09b04b125961a5855907ad24fe098812700d124e623889389103059c03448638022193a422c0090022004c309475383a61d4a173c4bd084d08f64b2823d05cd1c862df894a8b27198c29b864a85cb11b43e8423b8ab2252a0f3c3cf0b1103ae294872101d6164c296853105ca166c42285070d920f2411a82130b12162c3f1851f0ab6079c11d48458a6214a4390859305ca03ac06488630b360f24422859b11021b32431c59b0a5224fc41842e58a561c842c9876301d60b94321868f0d010b961ed87830e9108ee11d818b09ca0b940f18862927f05a411a8213108a06dc10483cd12cd21160b48235042621142c4484d89b611c442645e3888a178c21e46e7872a1b9a426c84d127d164e37180eb0a56164c37242ad8b2a155418941e78016001430f4193814e064a075c1e70a5a0ab407585310d921d043908213046a165440986b08e4b12a421345078a5a14bc39241e781d60ab439080c90a52079c29885070d8a267c39945078a6203ac15685070d9a16542aa88758ad2159c34f84ad10e9141e39082ad01d6079c0b48235042606dc053802701861c3c283499f842605a411a81b7004e030c38782090a3e165446a8253026e01f40c246f382d2061a283c35f0496046406641e781d60ab439080c90a5214bc4188169046a084c10481b70a3e07b406381130b1204362ca872881d714c4297852d055a1c8429486df0db21ae437181690aaa03ac370847109b625a40f340eb8e420ab437186db0a5214b436f85310d7214bc36c831f0aaa05a428386f30da60bdc230899b0ad6126427b84f10382130c35084c1095a1f241e7838f0652163c070810d01d60884077821f0322067a4cdc3ad0cd51ece23684090fa2261c29346f38aaa0c7c1b2827f08e6110c1a086f3079e15f44ca87c883cf16443d981e70a0602040c44999875222b24cbc9970e721174382499788c2116c380498782d21fc447a498580c20192375c16500d112464a58424855b1fac3b187211012084c0b482ad08e207940c342ad8a5614bc39586430fd61d8c390880900361c24064816904261dac03f873d08ba1bac39a874705ee1a0434782ad030a028c016860f052a09d42484979863e0d944cb482d873225da3f8c1ed0fe11c86390882d0a561a7429886850a5a1a5c34d85950f3614bc3488529046a15542c483cf132a2222373c39f06c61b9c004801104b21da23cdc55b0f3525c60048011002618823f3c7e70f121ada456c0110012004c31c487d89520e74169472190fa1c84456487d915a21f42ad855d0aaa146c45a85f70d6903d607a86ca92b3028c31c494b84e209bc47bc2bb0022004c12b487d915a23dc390c72110f924b60a5872c91f7004400980090c3d1c8641685950e4123de456882d11ee19fc41685950a6214b42b483a9073219ec10386690f3713843cd48f78a6214bc296852911aa1b343a0872908120c7c29381ed03d6028c33648d58b2a1dda456c52b115a1edc3a448ad8a5622b43a448bb8146183a456c52b100214ac35b89bf0d0122762068526885309bc25f84288b27164c440c555137521f60a5873a905b20b437148398026180a416c687105a14b436f482d9012209c20485310a5e155429486d90d720c7c29381eb03da20a631280a30cd5209e0a586dc901314ac37247fd804e00ac1a347b3847a16242c383d309be01a2189c3130f351ec60138029036d1e963ae87768f4310242124793829e1e3611081b68ebf0f3c3af476787521f22390c14b087e1cec2aa87768e3b20cc34147198a420cac21343c187d20dec1e047158932108a139c3ad0ad60ad419784c104e51c4e1d181a7863e069a00dc01b0f191c3e00d87928e1b006c4cd46fd80362662376c01b130d1b9e00d89788daf006c45d46c1803625c2107c01b041d0b3e00d82ce8d53006c4a5418b8036062a347c01b11f519ce00d882c8cab006c3d24601803623522a5c01b11ed074e00d81d28757006c440400980360022008c01b00210e6e00d87fc8027006c00942eb803620a2041c01b010508f600d823c85d3006c3d942e780361ec20e7c01b039d075600d81d485cb006c3b34069803601a215fc4ad12ed01fe236807e856b008c19742ad80361e4c12380c3036d01fe20487d100fd08fe408841a84030e2429341a786ca1d2a0c1c3910ad505fe15c839900c9031645386b509661d1205cc723097a1aaa033c3e5057e0f9a032c67f07560e6c45a4061875a0e641d482068037006c38e88270a561c842ca86d68037006c36b405380e213d200dc01b0e421c742aa85950e3a1ddc339401b80360884029871905ce019c03282e905d615bc030870d047e21c42a488ad0e2a05a422284110401018615a801b044221cc387401b8e3a014c00d8517034e1c8405c865500c2168437680c50e1a05fc360854b016207e40a7889d08da11cc156417f834e1c8402982130a8e180438a40c58172006c2a48719034e1c842a28715089e1c7403085a10e1e144c0bf856b09321f0417b86fd05ce) (ReplayFast.packedGroup 6 0x161a474c255049e08cc387448f873601a4028848f0ec920fe2d0856c8fd3075c109863d097a264c4c587e10dae06843398197032a26c237ec6fd107d1aa61ca86a8869f0bac12542db86720cdc05582da8067119c297815704ee0d3c3fe83b3086e0ee420284030a1207e40da80b300650e2e20487e881db0e2c076434781ba23ca193c4710de502ee19380bb068d00ce40587790b820bbc2d58033052902de0fc81f501fe02da06ac0d5012623a24edc1eb02851f263e486a092830f6c3c183a11281242e15d80130012004412b825b065d05e60bc890a8f3b14d43ce48198a4a0c5440c820c93b3132c0aa843693af07140be45f3844e17ca465c553119524d601b893493ab12644c547c9895a1f224d5c4591355274e3c5898a86170c2c28149d1876e0cf24e7c56903cf0e640f349c58b3e0b3a262c4c5138912ee28d88b10976109a4e6c5d10f491c362b6870d0ad1267e1d687770ada1c362ac870c92a70d8c48848d187420cba44fc0a3013a1892440c1610f61217623b899e909b187c22586128ffb14bc13b845508691b9e161841a83c30d8c1e4831f0f1e15043fe889f11a21b9c42e81e107de0414141830d1102213247ec91b0e0d23860588728914b12ac4a9436983da0da242ec36310b910864a58420913f0d8c47047f3829a23f23ecc34b0c6d0f6645587f3094a1aca1c4c38907b1124e44f87d9094a1ce20f0c59703c106f624981bd09c903e607c88a48283050429349cb8002057a4e4c00b000a193a3b9c1f503ee056c0ac880486a70d4c3b948f7856a0cbc13488f6937f0cb428e85570ab226fa4e3c557106112c61bc894a884312c421049c5880610c2228c45108a61a2a25cc5370971270e0a7886092b302744ac45f38aa617cc3e249c1865e0ad404e82568947102c251478588f21e143cf49bf92960cba4dec09d0146193a24ac54702d2084220ac495028210524c8c15303e903f607e81f68f5311b43d4486b8a7621aa0c6c5470319113629d844c847b150c11e454b8b3e152a46ac55511a921d64698874922f131c4c8461b81ba186a17ac2e305e90d3e29c834e831b084c0c645f185ba17c2409c5331025242629989168f67151c3d948638a7224223cac0050f29113622688628f6300343d8423d842e08f24d1c547134521362a0884c937703740fc46ed8b321bb2172c51905c91e8623687a093270e744c945f7881a17da4dcc0dd03ed26de06e81f490630e8441840c5882e0312253c4b7094d1ea620487a8936b118c0be42ff89e613d416082fe9367009c06180689363004430f49af89760b4a41cc011001220e2103c5570ab2081a3f2c3a50fc926b609e815e935700ec0be49a18a06141425284e883a711ec0e9895702ca061a4abc47b03a6255c03443bd85e20ef2152c47b05491fde2a387f689731bd425c8574933f12cc28242d785ae06a2148c291052e115413e44b5896a15b24ccc7b5098219223e4c4c10f9117fe2de85fe927b24f4068431d863a14424c3c14f005a06224a9c40b08450ebe1d78949898215aa4a2c551076a15da3c2c0a10f09245e2648916924f058c0c4472588161c92243c45d090d24762bf85c291cb2394488410f8896043a485c13b02bd23ce2a9851091a70b8c170857890fb027c33f434f869e116413b88d290470edc1a789488c37208c0fb45f391e615da269c2d311061aba17ac5dd09a617cc30d82f502e517c616085f0902713244094875924e243c2ba486b82ae115c21b85c704ea242a431c15710bd00f6451803c90630e644cc416f82de1a8216dc2db04f51f5e03987d6904f0be41474815885e15e205fc2170a9202fa409c4330a16221a3cec9b306711cae04d80a10c4902fe05f879d01361caa3c9c45504ee1e4a404c569132a21f42b3479393621e4a3b3c3990ecd1fc607f8338853f09ac23a829e8fd70edc19c47d780ee0f9a3d8c18503960764034479b82ca06123c9c3370a1a143c2bb879308691bae3d886eb036d1e5625981cf035116c604f866a8a0f15ac2b484af0b4d13fe25e883e86270b7c435416f8ad215ac25b85a681d7151c4a940dd81ba141c29685310d9203ac32e80bf0fd614a40b78235130207b43ca416f8a5a1b7c06ec53101ba0c4c36640dd89fe0c4c06e80eb02de05a42d88235042606dc05f86608b6305bc0b484ff0a5216c405f82170f3505be189816f0d3513fe189852f0e510c4e29883130a52037441880eb0c9605bc342862b0aaa1ae42ca8945043224fc27f82390e1e095227fc7d7068b26842c4431381ba0d1418984fe8f371dac106879583d61cae4a380a104b10b9629182e5130d13fe1a2872b09fe03721a2c0dd02de03ac323864d0b2a08d410988130c91079e1d4876282df079c29886cd0f2a14bc1a281e701ba08d410a87b10e5214a405f898102de007605f8367128e00743f8479581d619840f3c0dd068a16542aa853103ce21d4189c235042a1ec415641e7862603741a285950aaa14c407585290c9608d43cd81e7132a1d8e004801310c50c4e06e83450b2a155429780eb1062195c11a82150f620c4a1a2c72b068a03ac1b3864c8e5714bc36c4345868a209a27fc555063e251c050809b04b21fc440a4081810213fa2c1c1190d110d162d880dd0a6214bc29486d90d720c7c0508409017e251c1a287f10a4e160c48e899e8b63)) (q (ReplayFast.packedGroup 6 0xb2075c0eb0059138e4d1802c85cb0b9401644e18de600b226ec9390059136e3a9802c89af269c01644a58f6600b2244c7a1005906360c6802c8903178c016447f906e00b203fc07f0059006e00d802c8887110c016438588560e1223ec85b005911ce3d5802c88e31fd40164115822a00b2237c655005911b646e802c88d72334016446988561c0a222c83d0059110640b802c887b1f4c016443b8f4600b20b3c1670059058e0b1802c82db05b4016427f84fe00b2208c4dd0059103e271802c8813138401643df89ae00b21eec411005905a60b4802c873b14fc01643678a8a00b21a1c47100590cfe236802c867311cc0164303885611fa152c54700590a8e235802c854311bc016413f885604fa0b8c42b02e10a2621584e4850b1114016405780ae00b2141c43d00590916220802c847f10ec01641bf89b600b20a8c40f00590246204802c80c710ac142402b885613a2014c42b08f9009e2158282802f11a4016400d88561202005c251049e075c10d4005801a001400580170c3a18b432086050b42148a012c0b10f89005e0df85310c82187c00b802506ce18dc0068005001618e431481bf001a001400580270c1e15542ca8569132a0a92013c3b70ef900960488637002e0d94318831f004a08fc0068005001618e43208027093200a42ec863e804f024431b801706ca18c418f823f001a2724002800b0c72054431f8027075a1872013c0630056009c3d3856b0a2625920a8c02b004e1fb448d8391076215ac289834a805300ac013891b07620d2c2a28541005a24a43214025837e14c411f800d13920a240658005001618e40488637002e00ac013831f06ca18c4012834b0a8a1504016864308aa089c08e81bf0c6626dc3b98019052e0a4c1ef8814804b024431b801706ca18c40df8531047e00344e48289019602a4002800b0c721874316811d0052009419f8245136e054431382a10312075c31442a1837e26dc09d8633088e0a8431d814d0ee615fc31e85ef08e209f4244863e8543111c0df802b005218cc47a802d0ee6006414b847705ee18fa0a8c1bf0c6605240a84245837e0914113864285130014005800d0c3a06fc12287c50c8502460df8531047e00344e48017000a002c31c833106ee0244307861d048b0914316421d823a24f2048c287037e02c41db87ff13a20ce4116822f0a1a07e446f842f098618f4189896912fe11cc3134017837e14c411f800d05422724002800b05120a8c31b80b101f21ffc0fc80cf019a06c409d806d002e1bc410e831901210a8e2a0834285130c0c0df8531001a0a844e48005001618e43218289054618da1a1c02b004e042a199c5dd023a0fa2144c1bf0a6208fc3ff80b103f206c41db89d1045e0d4c1f18339023a143418b88df098610bc31e82f5062625a42638289090e18fc234863a860706fc298823f001a0a844e48005001618e415183030c6d0a8e015802706860ec40df810b0a820a8a181c1bf0a620034002800b016203e406780cd00da0f7419c853d063207e40d8801702761bc215dc0ad02360332152c39912fa0aea150c00d000a002c150423f847e1902151c77d0c8508fe0068005001608fc31883610c460a8604f861c847f0a941a682a10c7608fc151845f0c4d0a861d0834d00560094135874b05420c841818883057508fe1528941069a06fc298823f0c6e1df419987c4847f0e840158027063e042c4a987a30a26097c11f802c854b0d34031802b001a0014013800b0c720d441ad86370c620c7c08583430f46144c2a083d7005a0e6448881a704be18ec426823f87fa08fa151c44700560094151826b054a18ec22d863e837f187c320867b0c5606fc2a186430aa6152431b8529001a0014005839d0b42167c31c863f076e170a1cec62b037e150c32185530a9218dc2948513001a001400585670ad226541d3839d0c720aec1db84a50b8618fa33dc00d000a002c30e465d8a26167c3c841bf801a0014005861d037e187c00680050016183c122c6410b2a15541228628837f187c320862b001a001400585530c0a06fc30e4245875e15a44be839d057506fe06e83ad0f7a18fc29181bf048a170a291c3ad0eee15b44ba855909820aea122c3b1005600a40068005004e002c2d082450c7208441db85250fb106fe0158029004e08340db85230a3e08843bb876f10aa06fc222863c8c3f0034002800b0c49176625b86288b8700ac0148027110e15dc2b9863d0442130c2a384450a4608420cec013033903b604a80ec805b1b7c3a086b1005a1cba27fc3510fd500b60168741075a19ea203c8b710ca1f7c37b86f881b724fc06d8796869f012c10c818e805b00b432e809f0cf500b636f867b0e821ac4051809d11aa187c3a1802d0d2e1cdc4418993129613fa016c0dd13c21cfc1af82290aa604e435887410cf61b7c0ba802d0d92089c37a87c50efa236c2ba815f01520ed426385d30bb2170c2d58511029a101a016c1d70c7a1fa40b082130f8e061c016847d01a6012408c834e93c3278c33d89e10e810d162a082e90689278e36f859f0e810c7606e831c93c30eb443486b08f4f16443d34991845a26424efc5310efb154c3be49dd875215b247dc30906de0a7a3f2c099068503e605680f90a791cbe39785a10fca27742b48567072e12b447d49dd8ab2155c47d49b18a82) (ReplayFast.packedGroup 6 0x2642157c2af084103f629b80fc81b3086406c43f38a7224ea1f8c45313b10fbe29a89d086bb0d7449a40bb86da02ea002c2130009078608881e087db166420a43eb88ee20ea02cc59f00b10f6e1ed85a4826f0f6c09b437787b60dda1ebc3db0b4d0c3e1ed830e83770f6c0dd43d587b60f5a1e6c3db07a90f2e1fb864087930fc432043c787ea19021e2c3f30c810f0e1f78640875f0fe43204135826a1902092c1250c8104a60948640874f0f0c3204397872e19021cac3950c8104ce099864086c70d8c320436b86d619021bac3750c810e961f68640861b0c343204309861219021d1c3eb0c810e861e58640873f0f343204371878e19021b7c3c50c810d3e1e48640860b0c143204337873e1902171c3a50c810b861d1864085bf0e9c32042dd8b461902154c3710c810a9e1d08640831b1674320416f8b361902097c12f0c8104562d0864082230dbc320405b8c820e841b781e10ad1006e00d86d480b316442ce816e8037006c34681150df60ebc02c82a302961c4202cc1150df60ebc02d855702a20634388811100b1063625487c282230eb4338405b81ba0634388805b00b20ea41cc811080b70b84171854d0aaa15cc38f40598ad2006c346845f05520a9c02d805905ba167c44a8717102221420c6c1150df60ebc21e401b875e006c27486a68223004c008800909f1006e21c864101ba045437d81110daa0d3438883af0ce20b7c00d86bf0d4e075c0c642df869a190417082e305be1c2c19b88d50a1a237c38f41118daa044435f84390c821c441d781150df60ce406e86a703ae06341af834f0ca506360c6871708de19dc38f418d85c20b8c16e845b11960f8c27888950f95044621c8641075e045437d833905c20b7c16e80dd054a05a436a818d0426006c088874d0e1620641f18671072218ea21cc0dd0a9625020f0c51d0aae1564321418386ce09fc12241158306126431c811483071b540c186410e360e8441f41158306190421c868d050e0ebc38b83430b621c7c0df85970eb20784140844100ae146c0b3811500d107862cb81e08b6303742a5418388721a3406e83db06b616c42b7816f03061c5c0f286778e36234c44b859f044220aa0c1c35b05c20b7431c84990e3622441f1854d030518e623088bc8b631c7c33886d511aa1c6a2a5c553112110e616e82df0872194c04f86708873119c36243af8daa10e438f83af07fa1a9c388894d0e3510e61d7850b05c20b8c06e8572875f037421c871108960eba21cc0dd08721c5c22783ae88731b24346847705c60b7c06e83af087211540a786fb0c7215bc38d854b0cee16c22a5c54b0d5205ba31cc4770dae18e435446d78c821b5c329835f0daa1c7c2cc8641117e0e44478871a8daf1b5c0ed86a68daf012c3c3467783ca19da354c6a904d623ec1b7839f1222018a354c26b11f61f3403181a70e261aa2364c0dd08ae0eba362c3611181141e1aa893a875f0b7c1718430857f1dbc1d782be897726542b484ad105912e611384b882df1b8c4cd86e309761b740b786e3116219ac44f86a10ff2267c0a585a703b61a1a25dc507137e12ea007c00f000e0292358c357124104c62cc813083b307640e5806881b318cc0b280d90f2d0d164ad83448d5b0d9c13f89188d2f11d43cf462d89860a12098c62d049a04c4174418d80960632349c51f130119ee10981e5064d19de10c881a8cb3024429340bb84fe02ea32ac3650875190632086ac8c8720c447b426d895209b2320c641013e19da320c7330caa20c432c86430ad219043c146438e66155439a86418c8219da11dc4bd0f7e08ec2d644cd845a133440f89b68c831ccc36d86430e62195441886410d26075c06e87f9115a156419089930ede1cb424c845b029a051c33d841b04be0cbc4ac82290d1e1b144af815e8d1f084c0b08185030e0a74014867387ba19ca33dc7330caa1b6c32186410d26075c3fc88ad13261cb42ac8731028e053419080dd07f60ff4114815f0d8a19cc4ac415f8dea1f140af80a9112519ce15281eb0a4d195625686548c87167c25b87bd138e159a320c6410c8619562ab876f0ced190e418856b0ab2052c396894b0f7d190625e892c848f086412386310c7f02f40db45478992113c13b89250a8d18f606e88ca86270a1c1894005800a23a206dc00501b50d160028344891f001424745f3800a17ca31dc005138118e600287848c6f00144ab41d3800a074a156c0050559138e00284e28c67001449f44db800a136a0c6c0050319006e002801a8c630014387462d800a1bb2315c0050dad083e002820e831700140c54629800a1a3a313c0050ce511be002846e8c4700143b04601800a180230fc00511310eae00283aa873700141cd4257800a095a12ec00504b90ade00282b68bf700143cc425b800a096a2f1c0050bf50bae00282ea8107001404142e9800a0ba20e7c005039d075600281d480d3001403445dd84f222822ecc16300ad170e1d68777115e15b207ac6b901ea19a207dc3bb01f60f922bfc3650681151e13b84550992218c053878d121110ae002825704b60d3446886e8882b137c11b858a837310ac0dc438b885610520dec42b037900b61c5802c864f0c9c0164545885621e225cc4b9005914fe21589a0892b1254016453d92d600b2294c7f70059148e4b7802c89d31ea401644e5924e)))) (q (q (q (ReplayFast.packedGroup 6 0x199a0cdc287069a0d541b0835b0d5619240cd81c70d6a24440e888e505a215b20e8c911063e19c411d826f06fe07441d3846f03e1071e1ad82a70d69066e1ad81518d6a0454350407789e601dc27840b58b9207140bb8597016e02d40fc40238a62115c3b6401d8952008c15186a50d6e1a842a982eb046608c411080dd0d6a007435981d500b2066c3dc857702a21aac1d88027063e15241a581fd0cce189c12a419b80b20a9c33b830d03c60ebc1b1838909ad054635980590aa6037435085750aee130c1d881e30f721aac18f81c707520e6416983d90aae054424b86730335071e35980590d4219c40e3866683c70a9c33b830d078d007635082210d6a154c06e8855003a045433381e3038f18a438e401d84421a842a98575098e0a942bb822908c20bac035835b0f72223c43382f9076a1aac37b8591051e0c7c1e185df058609842d286890d5e071c08c823b0cb21be40fd801d0c910a8e35b86a10aa6088427d856510aa1ad438e80dd0aea130c11d82a30122110423e87b90d55159635986b500b2159227dc6b70d42154c11982310442084c06f88550c6e1aca06fc1690672037a011c02309f61ad22b2c71d0ce211d413583a907321f3416944fb89f61acc35089c50e3914661b087ee89f71acc02c86a10c52199a271c2c505820a5a1acc4830d4d008e01186b480ef01dc2d8402389521adc271835900460c840e887190ad5008e35086b709c6110428c80dd0a7e13ec35081ed0a4e19641fd844f099210cc0a782090422085405380c10d561d34011453f83d6227228cc6a1054a152426486ab0aa6237c08a84d78eee199a220c11508810d6625486b70e3a1a84357845b01ba007c109864909ae0a942a484c90d560d241ac81b7014e1e741db86a889af1a8410986af0fc6135c0f684fb8c0a028c33344e38d42147c28986b504761abc38e821309af14a44e1820889531a8433383cd91aa1ad21c1c1d504a10d260a7885f02d10aa61b18910848f10c421a81b302b908f63ae8440840b0ea416941838672060a101c40d0ac907fe229834883c708ec40441d1895226ba0e5c3990f9d063e2cf853e83031f5c2d8413185ba19dc129407980f225b206fc21304660bac318882081b70d541fc40bf817e007c36c40d98aaa110204dc1cb0f350106119863e803f007c00281d101b1007e00f804102ca18cc10b809b01be011c0c082eb0495026e02081650c66085c05e82030c62092a020c217048e061402382eb09c5008e1db879c803f0aa40ff84d7042e0dcc00f81e3048e08f40b080a10705007e09884d706e6036c0ff821704960bac11a804707b606140c78161040a00a411d801f0136187a00fc023003e01040dd82cd05961efa098c37309ae036c10b81e50dda04c41758047030a063c0b084fb0b1a007c1c1c027128e026c3108603082a183a107c383079907fe10b820f0a32061406c81ff049514660f581ed03ae0284302420f8a321b240c0820e8d93011c175821709c7036412544d7842e05a42718185008e0bac06b84d68d1b0d8c18f85410d190f0e16282c1051d096e191825a83e30aa40f883110785060e1ee8163030510b60a78447098610b41b386c88e07044418483ae8df71bec01286448df719fc46d82a7055219ac0998115078a0ec44ef46f380ea047c1f246ed84321bb2378c5ed0afd1bb60f2824a83a3074431941f186e61d2a03ac07507c9015e0a781f1120a015a374c591117112be257856a80eb01d41f146df85ba04cc12944db876e1f5a03ec4c300d6084c2cf8005010a01f4280877f09b6126423d83fd09a2133c337841b04c2219a36dc5530a561b6c3dc86750aee0ed42ba84c3111e21540b48229098e21d437b82f50886243433746db86be0d4432280bf0ce91aa61098115000a1aa4094863104991b5e10981e50dae0b7412646d785ba1aa2019c0cd0066033a36ac2dd0f01177605880ad0a96151c2f685dc89771d7425d85668d93024414146c5806a275a2e7c05907ad159623c879e86ff0a9c2b240e587760ed4433849d0b49000e2a980030b5e23242e7837f01c91afe22a8902884301ac210441586aa0edc20a46a985d604d400246a7850208fa176c2ed12291a361a78340839f073c2804677825204d40344671847622ca303c3930b3a181a329c541069e162221cc2dd026a04a421c449189461242321c321072a1d2a320c7470c7301642fcc7a50d0101e603c818489d30d9c18f84e88bcf179c2bf45f584ee0bdc490833b067a00c418c83b90b8316bc2a5406d898608fa019c06d0241006e00d80328b6f006c44545b5803621ea210c01b084116ce00d890e823f006c08f45b180361d522d4c01b0eb502be00d80ae8b4f006c2db45a5803621ba2d1c01b11ad048600d81208b43006c3bc42ab80360aaa2cec01b0b51166e00d85f882e7006c0b945978036170202ec01b00b9164600d85b48aff006c2fa454b803616ca2a3c01b100900fe00d803e8a6b0c141d7445f822a117a1c3c229111e0bdc147829700721bda11dc5570ab2252c28d8061084e08ec4d74201870e0802283c36b1085006e00d871a89f30a8c04887c289d309fc2bf446f878a02141e1445f85c615b2220c2a70ad104261e183af021204d421cc06903aa104428144218a761dca20ac5330f250fe6299854687ef14e428343f58a6e) (ReplayFast.packedGroup 6 0x15a2194c2e306521ed41a04349895a00721a0c97d00390ca61cb832886771ef400e432985c61d8a18cc4c100390c5e0c688b285bf0a9c0c682de860f16b400e42fb863e096c101828085f30a9c2b541af89ee06bc27842e589660072087c52d021d0b7e434801c839f12dc00e4159839e00720aac45309920bdc17e82f3045a0b7c40985790ae60554285850d0a9e16cc218859b02b223b216fc45309920bdc17e82f3076e0eec2d3840310ce23ac1f842d381460274309403984fa1bdc2f5803909c6166a164c94d00390a7616e84390a0a0f1c1b881d484b3004c004801104b10a661ee825c843b08ec3c4418f85ca14a20acc3b90fe104f61b1845f00b60a9c4724137882e0d8c18f884b110e152440783b111ca178c16480d5079101d64c480750b2d04161d5801c80ff05a403f40f982ae14ec3b685c7080a151a079c277125614e449980b102b2056c2fa40c1860e1412042c1df003901f643b821080c317b42a540058cfe19e400286810b2a1554022c01d0ad225f40304005808a001433486fb0cea089c29888710c7a130c0fa814f08860b0a024c1d7003901160028669044e1bec2a9853102ea01144af87c5136e277c44782290c7a0ed426385cd043e04f42ed89ac808b1bec33a82270aa614c41af885501fa1f140fa89df0c7a02a40a784c3098e110c33780f904c609842004005803e1914109801d03ae0ab435486810092092c03e8005008901f6109801f02d20a9429481b70fc607b4082861d12ba04da024c45b04420bac03586da808b218400ac14f030d00160028015008a0b4c33e4045802a11e411d86a90572084c4388221003a075c2d680f304960e442c1866e802b111c35482b90a66223c2a980050426005439c8679099221c411488df04421c8c2a487e306d2184c0ba801d00ee075c4ea4015800a00a414384470d520ae4299855306be084c0ba83fd068e007418a81d700fa19f404284cf002a1c9c1db87b9062e08841258119024604b403383e70dd616d4053821c802b075c1098549008a0884118823305d615dc42480490762220414c80c1002901162a481d70426092c3f183690c4e00540b28044810b0ff42238533069210c446f857304ea1c9c1d8854906820a740c2407d8a66223c2a984c90452247c11688df00ee09e42f685b6800b0ae429986a904260ab42cf81e5000a18a41268221046208cc1758085031e111c23b86790aa615dc03e85748573084c156863904260ab43408213055a1d1c22782d30e7a1adc1fe82b885a70074079c23b0426075c25e85ad12da03cc31542b984260ab439e81d70c520eb415c84990ac2106c15f825f06420cbc34780a3013a183a15cc3ad0f6e15aa154c6dd0e721cec33c859f0b850a0e2f38266845f0d8c3b44205840a0fa2116c3b5120d08161bd83e682bb06c40ae41c7897a00720c0c66311b6195a0a8c3f909fe05a449740a58a9214fa04bc2fb09ed007635081510d4a199c35a801d05be0aa4220401d82a21a940e383610d6a199c350801d0d3e0eb446a80a50d6e0ac415c855701fa134c102876f045e117417b8499012e08b427884f70ae206020e3c1c70c9108be35a866702a21a94350801d0d3e14c41d688d5014a1adc15882b90aae220c46d84d3040a15ac355845d09d60bdc24c848b091a03f427884f7125207d40d98367029e0a0c142848304ea05d40e8c92b0b6100de01b85b082a31ad40a886ab0d42007434f805b11b61adc46a866682a30d940a886670d6a1ddc2ab855912f20b4a0a8c6a102a21adc2ca86b482a31a840a886b30b3e1ad20c9c463099207420a8c3290aa6054400e869f06ce12e43e2852105f105460a88331050e007434f8447063205d423c83390d5e13241fe874f0326247c117827900ee17b424d849d0b6e23ac2a8888683271324298890903ee064c2bc4329803a257c34f4319803a1a7c34188d913be1f141d880a708fd0be6053843a83a3055c0e841ff8a6207fa07ec11b045e03f2102c6a10d66167c1ec85670ada155c10242c3863e0d8c2f942a98aae0292151c31f0d59016e08a805a84df0c7c1b3861a83f704443214103889e1dea01ec03d136903f605680fd0776040a04bc8331106025a0e8c813076221aa0cdc4f1035e16c20bcc1790baa152a052c097014903e60d9845d090e0be414b828f006e10bc37b40a58d5e071c324801d0d3e199c35088d50d6e18f44ef80038dea06cc3e280a9029a14c445b814b0276000c267815e812f007434f81c70c92066c298809709521adc11380a50d560aa435a863d03a21acc2648489080e1a0a04bc94b0d6a03e404b81fb0d6d07f604c85e283f7071c3248513003a1a7c1138553014a1aac1b38855095e1aca07cc0970d6e0c8412f81c70c92066c07c86b50476149c20e856a81f3147c00e869f044e029435585530a6207dc37a85750aee029c21681b307620e3c1a580e104ea23242bd8293027a00c42a340a5803a1ffc34f4097864209c412f81c70c92066c2ae832d01f207ec2938097014a0f3435041fb8642007434f81c70c92066c143853101221034013860512320ca435583b1016224da07cc01d0d3e14c41ce854108aa1aac0588277126605640ad80f90676033c2bd831900621702036c499083e107403684f083e3106c1ff83fd09a9078e1d883f683a3016433841c7813e)) (q (ReplayFast.packedGroup 6 0x55c0fc87df003201843a24035806a1f5c46740b38dc6055c22b81ef0232032c0be81c102ea20d2043c1570ba201ee36289830b4501860ab86c507ce246c27788a30bb9008e3a882210a62055c0fc86f50032130c011808700c21d2408a823c80c314c40fc86f500c2162c1a7807b06de0d3c29881f9065215540588775132a0d244b84087844219343dd86e3016201842aa86530db101ee47086608047055c3a886f50032130c01187bb0dc6018406c4023803a0884099807b00c2162c1cf802280f71d2408a84ba80c31e0c0b786e2807b1914058867480470e6c128401b905e1d4200cc0610032006c01e836b0a621d44110802310d6142c1d8834f074215cc3a386e502660b741c140618032006c01e836b003a11340c9886b069e1b9403081150e910186275836b026601843a4873b0a820d3c1e283cb070a0b2c45a84ab0ab6194c2c282e9037a021c0d1406189d61d7410e873d0ca61504300834f05d208dc1208585079601ec0de85450349014e10e801c807b006c226806108ae055c01e817d00c6070c0e287510b8e03fc05989830a9500f6030801b003203240ab84570a6202dc21b805309ea0a3401e85ff05fd02de226801b003a02dc37186dd097a08ec17c40b78032006c099844d00c2018c0e087510442055c22b8251022a05bc3a481ff111a0cd440940638e521c8c36c80b9047604542b34053838a014a030c063003600640ab84570a620184394874512261c1c1ba8309089a0a7c39d4061816e23643a3844d0e72018400e40b782ae1bd400d818d0eba02b60e785668037006c1a6815708ae14c4011844d086e171c2858275014e02b443583b10ae602dc3d6873c816f008c285853100360d34056886b076215cc0ab84570b8e0d4400c80c906b610dc13c85ef0b9602dc04580a704ea042c05085410e12183c0d3826b0e920e6405ac6fd003902b60ab84570b8e006c1a880230a620064064835b086e1d4407f83fb089a1c8c37f8697015a1c9a039c729034e1c1a038c09f0cf100be1e083e6803701c400d802f00e502b622b8175015a06b40e281730bde09e414382f7001a1c54278402f8046100c22b875102ae171c07f8531086e113400c80c9005e02cc05681ad038a05ec0b985ef0c2a09e417b84f109c61282056c46509ea09e417e85ef0b7a00f2017c1490046100c20284570ea2055c2268019019216ac0174073803a2364030874680e3006c2758071059e23642e84071803a1d4411080190dc6077c03882510b320c8a038c12b0cfd01863a2894d0dc100be2988061035a02d200dc44d0e76113436e802f089a115c3a882210a62055c21b82750046100c2e380a7003203242ca801b00c208840e08251025619e2030c46502fa13cc27a8071058200f425085c50b75006e2ca873900360184039825103be20ca039c633024e0fb4107884680c315041b6810a80371ce42ca855502ea1c04181801b0e4615044d8875f068a136424981e901822112017c44d11b21cf200cc15708ae171c0f3853112f601841af8437134a02b401184050ea2098c0d682d704f200ec01780731006006407c402f88ae055c13181ad015a0a3c13c85eb0bde16ac0b9802f118d0a3e0d680ad0dd201ce03987ee80c3079c154828f06c20182147c2a908ae079c0ab86c509d60a3c0ba80610046171c143803b13560fec20180ad001a070c2a5801d01f217b400c829105e2109445284b10b41018622b81570d8a14c44d28023086e171c202826304f202b40e1806085530a3c20b817503de0aa4143802706f60a9c11d83170e4e003418f8363123225cc24983a70fca18ba1bdc28f05521ca414380270d1a0c8e46c874885530c8c153823b062e0aa2191c7070e521d1423a826b03f6069c3e6833711690aa639381a70e090a3e0f3828f05510b5e2f7886502e50aa622682a8851f055c22b8531051e0d7c4d285c7004610dc36280b1015a101413181c30a9603e42f6802f04f20bdc00c8296851f113439d86dd0046055c22b8531086e10140ab84570a6226940fc80b104c614c40ab81f9015a02c42848221080a04540e081c3038a152c2a385ed04a209e408c836111c5098e4d588a311dd079e330844d0cb61d44113801d0cc6253432641818332195a01cc3290ade0394325818111b614dc16b8553044e00740f3831f0b3e197c22d83230ca20bdc1ad885513be08a42ba89450762131c01c89b9136e029c1a58275051e0984131859b0802174c4e54039911e08a417b838704c2219c428803910150c8e194856f01ca192c0c0831f044e154c1b2861a85af00743da84c105ae197c191864703ae1f8432242d78982077c16b87bc86470dec191865086f70ca42aa80e50c9606042aa866301ca164c2a6851b0c96089c46c827f0dea15d40a7862c864708ec2aa866301ca153428d864b0646236425c4323850e13ac0ba848283cf25f44e740e583ce039442041e78476007425e876f0c8906661db8553110d039632680e50cb60c8c00e823b097a075c2d686c10342079c0cc864e8647039432d823b03da0c8c2df81e7060d039632680e50cbe0164314864481cb193410982ad0cc6154c194817501ba116c44782290c8a0dec11082eb0aee15d403584c70b6203921bdc2130fc626f21b4c2eb04990ca619481150c99063e06f818e86530ca42b683291332) (ReplayFast.packedGroup 6 0x12073c0e7000903a6074800485e315bc1eb42e98ade0f6a173c56f0abd0b8e2b783d4805715bc01542e18ade139a02ec58f00b90b5e2c2805c85ab162402e42d38b0e0172168c58b00b90b3e1cf805c82df05bc02e42cb88120172164c3d100b908e611c805c846f08dc02e42c3879e0172160c3d300b90afe207805c846b08d402e42bb8b02017215cc4df00b906fe0df805c856315f402e42af8b320172156c59500b90aa61ce805c853f157402e429d8ab6017214bc54100b907ce2a1805c82ab0d943b8411f823e048203ac0fb00e902fe299815480af07cc02b407f817e01fa148c5390d7d0a3e1af82ba83ff14e40ff426588c209920d9c35109b5063e109818e816f02dc0d94041842a0102146c0031339003e1b0800e84db145c1d183a511cd02fe05f852306620a020fec36f00b9076e1d481da839316544af805c83470ac41574183869e0172021c373008505f60f282dd04d90546380865b06c2037410982ad00ba00143148049039205f424c85630ac224a40a8867305a505f602482130306068c0be8627009a00720e3c51f100d054629283150a2e14740a8856b0e460d241928844827b0b74239841107be19dc4a58395053a0c340348371065a0f1202ac0550009026e1d381fd071d024e29882c2801f1c1c1af80c90da20d3404d82a711ca071c18f82b5001e10ac04985e3074e220c41c400f8192003a04dc6d30e0e0d3406486d1063e0d7c13f809b027909fe19b87d484e714f42ec8367050109b60998756843b09ac0fd80b4835b1a8c171839711621f242b34197800a096c31d405d8e92081c10e874700ba116c22784610e7a10f4384405d80ba1a0201fc03f019d01760cb809f0cc60d7c10e87470e9206b434e86e50092072413682bb038e1dbc39e8499029a06ac02e80d3823a01bc069405d80ba16c4412426d8aae15644bb41d984760c1a0cbc749035a1a743678197051a084c13f8339009213820cbc27304da06b434e86cf051e05a41468213003e00140cb8377063e1dac3db86cf0ce622ea0cbc7b7032e0c840ec428d851a09b2147c26d04fe0a362e785f884e708ec139826d04fe173c3f3427f835a1a7415c86ce84e706b434e86cf0a460cfc04884a50fa20bea136c749040f00143c187a483e30b8400241c784760eb4183416b82d6042c427409f813e00120d6c0050e920eb43db8307100104be2a387dc815b04bc00240218cc21ffc3944005804210fc056867d0042001433541ab816613cc0d581ad136d01762d8859100ba01dc27b85e50c320bcc0f841c1899a16c427b40ad8cd619fc2cf80ad0cd619fc2cf8557040e261425a406d84be21b403640218cfe08ec3358307130a014c2cf867d0042199423182c90d0214ac1c881150e4a069c12f826b0cde00341ad8823070d008633f823b0cd60c1c4c2840b05921a0429580530b3e19f408a81c702ea01240e0802d04da02ec264844f0cde0084447822905ee01ac2d884f484cb0bdc1ad829684c70b9423842418a5608a20f8c26503e108f618f8654823f1bdc37c811e84631b142a3422587be1b5210ec6390e9104c60f2847704261fec098420f86c60e5447241ff88b2240a086c10d00d107e6001869883cf11dc25141df86921d9a0eec5570681026e16882d5065d007604d801c83b7252400e41d9857e00720ebc1d90039073e32e801c839b137400e400b801600720e4c7f900390706173801c836b220400e405180a200720d9c85d003906a6386801c834f229400e41a587d600720d1c98b003906863ca801c833f10a400e419784e600720cac4a70039041e083801c8327215c00e418d8bee00720c1c62b003905f63b2801c82f71bbc00e414187360072093c7af003904360cb801c8217065400e40ff839a007207cc4ab0039015602a801c81b312fc00e40c18342007205dc1a9003902de0ed801c80f3077400e4003800619f2028c4130c2d000e37080b70e8a000c09781150181000e04f865f01761d1c3a280b700a21b2c37a863d13be053c00e878b000606140c38739113611e403c89d30099014604f865f01761d1c3a2878b003a18a41af80b701b2092c315822105d608cc1188561115621cc028848f0e4e067c0f58549064a050206cc1190c4e0334053879681831e2c12a40bb8dc223543a240b980a2007205bc6e101ba084c365809f0cbe1d1400e89cd03ae154c11385770c7a02dc3b785570ab21fe445440b78006229a059c1b3036a26da043c19f0039010e1b380bb04fe012c19c8183008617ea03dc7b10039018635c80bf0d0d00f62648018806b153c46140238a621f7c3a88221044a008c01a8061007a01ec04380c90032130c2aa85950b160ec44b186f2810f21f401a407b8ea2088400c84c306a221f42aa85951362235433a403d807a19aa030c1570dea1a0401ec09f006b055c37a80350e92055c37a80350cc614c44d284570ea201ec3204035806a193432288d50cc100d6298845702ae008c3a8822103f21bd43ef801909860d7c043858b076200d4059855513621e9401e403582ae08941f38067006a018402e85910bc217f4180803b0391021e298815703f202c40538751044200642618087076202dc2a0858f0a3a1e3c1a58365004d02de08686d8810f14c40ab89a508ae1d4411081f90dea021c37185990166115c011835f0a62))) (q (q (ReplayFast.packedGroup 6 0xd7c02b869b00161b3411a8213015601c2005c0350252022c04f86610016015c15780bd0e8a0534014803f05ee0d7c0a6828f018e033c4dd89b906ba06c40bc40c7828e02c405487f30b56182c2f5802f04fa032c14a403f86be1c1c08189bb137206c4066811d007d00a60948035013e1984045835f0016053402b82af017a1d1434d804907fa1d3c06382870052051c069811d0a8e033c4c389ba818f0ff43a7814d028e0d7c069811d0a8e00fa005c05702521a6c024809f0cc2022c1af803500fa084c07882a901ce1d1405e800b0232048c096824300d2031c15f81670a360b4424083b1088623f2005c6610d9a0534005822101d626e403580b9028e02ec2a384990355039e154869b009203a40df81b9035a0d0c14382cd032a039c050830f02fe03b416b40d3819a02a42a385af01a60bf410285b681e30124330807d04261b340a68125001604b4091806901460274078866d0216021a094c057008b0ab43db8044824b088421080ea8207029c058823d0e5103be091825881d306fc34d870703ca0542073c1bf055e048c09681d5025102660758123049d01f61268255025a03aa01fc35f051e00fa02bc6e3036e00d4045816506be015c1fe80c90dc6116c3db81f702ea0bcc092856b09321f241bc8321013a028c31280d301321ae40f9896102c2149c1c580e7071e0aec16482c300f9039e07380ef03ae021a04cc74f051e16c40814057806a022c0b2835f01321b6406486e30f6e07dc17981db0ad61f2419080e90672015c35c86730505015e3db81250a5e116c0ba88b70ffe0a141108223040e0ec4158805681d30ddc47340998116059401a845b0dc607dc18f82a90f6e05d4179856b09321f24161862f09d203a436980990d7219cc414409985ee03240f7853101320d2c13a88b709ee06bc0e842078f6e0aa402e84c3059601dc3b388108337066c27b41f782e21a1a0bbc31902ed06de3db85d10249059604f864c822708244b381b6818f0afc089408b840e022a05ec03508b60a32045c16502de07dc05e82350426031c10681e50c620b3c168808b01ad02f605e816504f607da05ec0bd02ca07dc0b78135826a03aa05ec16503ee1b3413d8165044207dc10c86610a6202f213dc16f04f3012413340ed81da00120fbc69b02e3052c01a40bd8ffe07dc3944041817a01040b881eb1301060e0f98235042a04cc0c14267815a09420f6c2a9053a0b2c16941dd853e0a7445a41cd866e14d206ac36301a9060e1068141059e02f434980d681ab060c17180d50789072604283be838f0a7414441c1898601720dcc1bf0686140a0d6c1bf039905de1a4888882e70ca433041658dc61e0c0d64151855e0a840258129931a0842063c23502de084c00f81f3025219dc0b287970412071c0f680d70306031a08fc2150dbd022e28f829d037214a2038c0490426092a01ac73b0dba00d436381dd0b3e1ce408a82ad00e203241af808b0d2a0124109815101be092c055c119025a048c3ed86ea8117077408a82ad00e2167c39c824101ba223c1af885310ca05240a281730bde02bc0458199099202fc13c84f502ee10da045c1dd055a04542cf873900e20374447824102920514057870106be21942a585af011605cc2f780350d8e09ec046872301560fba046c31f011a028c2ac8673056d02be1af886502e617a43ee8217129e02bc133811f058a24a206fc22110e2037a0a8c0350d8e07742cf873902a2045201ac1dd055a045446d87230b3e1ce406e807106be03f418f8553044e07243e2863d13be09044a2803506ce09bc05382f507620d941a58701132e09d437c892b104e21d416281c080e301c432d41dd83ba0d2418c890110890186024806083bb077448089dd108907f60fe80d683ef07dc05382e2850b14c442c40d18566034212ec105024604b40a0836884b304b40344135826a23e211cc35111fd08de19582710c461c82108c2a9037e03ac0508210842f00ec1324211837e0abc169420d846a05bc129418788c2061c38341b5858622d20c3c44f08b610f439d404380921c1c06e82e908f6061c0a780430246092c1108233136e1b32021c14f0e0e18dc0e981670d9a0ff421a88db04f1004e1b28043054500460c18297045d002600482590026004412e828482270aa416940198d36006436640eb847208dc03440d783e608d416a40a18552146c14f829d04b208fa046c23d022613a203dc59f067607744c24061843204ac12a404b85420c2a019c0610dc21b4c025864d001e14ac0b081eb00a204e42a9822904561b8c4c281a903b20bc436e8033029a029c03d8143032202341108495089204dc36c408d8aa6087c046857680f707ac28a83dd10fe0842030c16103d601444c286e300b206a2025c17503de018410b80a10e5625840b0804b00f61b4c10680eb06aa07cc1fc841501071b8416f86e280f702f406b81b4809705841b9804b00f6061405e8943010606da171c31f06c60a5c0c181550bc5001605c800484b7028c12d429384ee0d5c1494283813a20a20adc15b0241077e1ab881c80630a0c2d080311019049635181df0acd044e08982e281ef0f14237812500d1001607b8004824b049400241238246001205cc0b90009028e051800481e303c4002412d825a0012095c12b00090bce1d68004813b027400240ef81de) (ReplayFast.packedGroup 6 0xb6016800081a7067c000407380e60002068c1d90001033e2448000819b14fc00040cb84060002064c4f90001031e11d8000818b07ec00040c38d2e000205ec445000102de19f80008123024400040b5887a0002059c0b5000102ae05b80008153069c00040a1834a000204bc1a10001023e3928000811b252c0004083818a000203fc107000101f60c6800080f71f440004077824e000203ac0f9000101c606c800080df09c400040678846000202cc4270001012e206800080870b94000403988ee000201bc26b000100d60b7829f03f900be000818f042601fa010c2630001005e00082dd002e0b94042813d09f9004e0b7803e8017231400581df04fa1bdc2f6811d0c1600ba005c153038626d2004c0010122005c0d182a9037e0abc10880a1047e0b5c0f4804b05020b0c2484005882e000600080050016002400086e280130bcc351805905e100060b8800b0a5600d401c800500020bcc19d80bd00e2154c120888f001213240878887045a01dc24e849b11d6219c303811d0fd90026005852b0072001400082f3067602f444780710482154c00980c900120cc443988df0442130c0108037008605dc1bc85a5036616c2021c2a50092084c0b48042806f004c152800105e60cec2b5851b0a3e14742ab8559006e22241ac805504d20b6419780a3013a0a6c235860c80430004038800b0aa60014295803500720d7c179833b0012237c26384c310e608841db833100260a94447824109321274276856b122e0f9c28d851f0c0e047401b83b306260d62004c00b0a56001400082f3067602f444780710482004c0108499001205dc348807706f2023426385a50d1616c403780968013000401083490632126400982a5001614ac01c800506be0bcc19d80bd111e01c4120821302d2019c002800b00ee16c426185a506f20022033c06b023a01bc17580d08043000417980130ad6147c0338049004200da033c00105e615ac2ac85570a3e15b400988890d22015405d807901fe09240c54037842614a2009c171001614ac01a8039000a0004038845b006e019c2a98241111e053403b84c9098e051c0af8013023a165c2d885ab0b4a038c18d8380802700143f6801280cf002c2958035007200141af800105e6126424e849b131e15ac2a680fb04820ccc2d04037801614ac01a8039000a0d7c000807108b601d402b8241111e053403b84c9098e051c03d801305ee246c10284f7076e00da009c00506be002c29586bd00260edc03385a905b501ee01a814d028e00141af845b0356034a01bc037012d01d600082f3001614ac01a807109320b1c24d856b0c0e15341be84190a2101c603d81f88087092c0918112800300d40a5800b000a00e403e835f0a561a6c02482130aa602ac49887290a9202a400084cf0aea08843f1808a800300d401c807d0d3602a41fe80050016084c12e82e90086154c1af8049015624c439485490a56020c275800100e2106c15e826107c61c1c1d881550186074a038c049007200141af84990be20fa408c80710043008405d4043889619ea000c07d001614ac002803906be1a6c0558083006a0534109825d05d213ac2a9804903de1674155857f0b3618442eb85ed00ea127c2008001064e0ff42258043068e106c123808f051502ae01a807d0016001434d85530a5607bc05483fd08960d1c1be80ab0726181c30484cf0baa10cc2ba88df02ba000418e40ab858e1b9a054c00b000a084c12e867b05d1020e002800b076a25141f28221023201c203ec035029600e401a86cd001600140a688db0a56020c01a83fd000a002c11387c511e6051c4a2807c810700e401a86cd0016053431e86f5016604ec0af4039800a002c01c80a90106027c07281cf0a92060432f40a98072002c041809f0c960bcc19d895f0cbd00e601c82a50106027c0724039800a002c01a8083013e192c46d8038812f001417b835b006a0a54132827d04c21bc204ac06109d60ba2041c09f0cc100e601c83670cad016e2618158806704cc00f82150d3604540824025838a025a010c0b905d500160b880050d0e001434d8115054e24040bb856c800b027c002802100161b8c0f082a7004a00d422d864d022209040a6856b09321f2419081cb0506097c0a3841b07fa057c33986b8804300940058049000a008410980df015a092a010c00b0222016c366822712be154c1378020800b027c002800b02e6020c00580330505022e04e80a30cd90016012800b02e607c40028241012a022a04cc0930d99022e01a814d03e2002c0a3815f0d9a022c08a81a8812b002c2a9803512be04dc48f86bd04ee1b0a002c0ad0016084c354807104420bac2a98855000a05a407080950326087c33682990322276a045c09d014618d2041c0990d7100960fc82df01061a6c0be82df0016198436b86cd011602a405580250e5102ae1a18363018e083c05581950449031e16e8337060a0422055c2df041e22d2054c03505be1984366800b0a561c1c00783fd01521ca4058827705221ffc2b8833c81530c7c1b1802705ba07c405681cd078a0ebc13689188127089c04980208133009404986d880271a1400986c2811b0d94236808c81170b7405681f10e0501f6054891c80af046c08e83e1033500fe03e807901320502014c2af010a01f2005c035029604a404f86610116)) (q (ReplayFast.packedGroup 6 0x438380190d361ca426181570011002e0018005000e05bc10c8135043204cc0b7804904a50026000852d03ea1ff4110850f03c60b42003c0050006001c00484eb001d00260038005000600240fc82df001a1a6a003c001000614b40028017000e05cc00587070d9a22dc00d801502de09e4009401b80020884075812503ea01ac0ad8954802b000c005800500521d12007c02f0001003611a80de800f000401380110da100160018007000a000400684c902ea14b400b802700161c1c00c82150aa6036c2b980630762141a006c00b0e8a000404282dd001604cc296800f0d9a047c2a9800c801f006c0004005800e000c0048001002e05cc00784570a5a002c3838015000200ec26482770d62001449184c507e20ef200ac5530002018c2758015110d0026001801702ea002c3a282dd010a02b4133800904660bac18680b90112025c027400d80860b74110823305d615d4186805a800f000c00680010016007c005800703f10036001800b0d36000400b801d06621b44006852d0006002c22784c902e61c1c13b8863121210dc05380b10442053c10586cc803b000c006801d0002002c00fc0330079007600180630006002c00e869a802b0ec4056801706c60c7c0f8801501ca0f2403c8310803b005c02480158002009c1b1831f03e2039415a819700fe242c1d3822f1352144c04d400d83f2000c16f80078d360b74055830d0072018413c82eb0069000e0018045000e000c00a800d03e608d4000812b042a0092006c001002e00ac00a84eb001a001c00180010042005c0f980270cc2000434d86f904ee1ca418f87dd014e0d2c05480d303690056003801f002e084c00182350092092c09680ef003a028c0264007800601140018007005a0052003c02b0006005c35d80070062008c00040318002113c00386cd00321a6c2658157111a05240a28230800f0084330800105ee01240ba844f09d6005c00380eb00d604b405c80bb093201c427b81af006206ec2d88089023604042dc400780020bdc024844f09d61b340798729052e00dc24c800709e20a7c16181c0806f000414b80bb018202e402a81bd006e077402e403785860b0408688b48063000417b844f1236015c1f1402d8002012410c812b02f603ac02380b9030a04fc043402b8056000c022402b813e000c01580170d761d1411a82af00860214128811901de0ae428082ed05a100ae00180f5005200c40fc40298052086c01c80348043005c38340158d3600b4000400580020fcc28781fe8007017c04f8003000a000400b84510d7613ac006869b00421264015808a800b027c3a28001002a000c00b84690d761a6c01b803f0cc200041c88533002e1c1c3948065007609dc149895106a608e424283b309a2046c1778004807f005c1bb80430146065c025805904be198400080170e0e1ca401d8292806f022c2a4831f0086021402581eb014a01fc06c80bb05ce03bc05c838d04020bac03489b3022d00ae02580668007000c00a821309d60ba412e4003802e005400f8213000600e40f287fb0002028403b804301c601bc026802b0101005602f809f002a000400b86bb0e0e1b3433080190d3605140a484d10ea222340ab85470ae21f5c4d54015806e025401b800303ca00e4095821901ea1bb41108015136d00de01b8001007b257c36640378072000c01ac00103ca005c02180a1017601bc06080b9027e01340c4401780be005a011c64b0046191a018c023000100be0b7823504ce03fc0a082cf01ae071c168401380021a6c366821b007a004a00bc017006e04440f880e104b60cba00bc09f002d00b601186cc804b092c07f80410281005e00b8001006e0a1c045804b0166030c190817f0e8a01cc0cc81f3053e0332010c001017e1f0200bc001002e00dc14386610d9a1a6c0ab828500e605fc059808a802f032c045400b822a014a004c2dd0391001e03880751169000604f80070016002402280c7054a03441cc87670002023a004c6610dc6002c0038235001200d40b781ed002e01c445a4017811a024402c400b80be198400580dd000e1b8c01780170d361d140c38021093201c403a88b5018a003c383802504521464115812080431b8c0648707005e1a6c152809103e2022c3ee807d03d605b40a180d900a2029c02c819d110a0cb410080f6801719843718009800e00bc05a869b0e0e119c004849900e201d40418065116a085c17b86f90642097c2788275065e130c045837702da02f2004c707000e00bc34d809100421d1410b825f00b1001e02f8007001200fc37140098cc2001c01880b50e0e1b8c36682a900121d140c382f7005a1a6c37c803b0015001e003805f85e6034201cc039000500fe0b780b5055202440f8803f01aa086c14080b700f6033c04e824502c6095a016c02d00da033a018c34d0e9a0a8c35d40078dc6027c01086cd0e8a00c405a87070e8a061c33080910272001c34d83f50292017c24c8025025d017e383866100b2097c10b80928063198405a87070d9a00c434d83f5028a052404c80fd015d00c604880b700f602743364007800e02dc02480a9016e09cc272805f05c1000611b8000800b001401840af800a02ba072c27f00010296052800080db01b400040e383ce0002070c21d0001037e098800081b305ac0004063800a018a029c0530001) (ReplayFast.packedGroup 1 0x5f0dc6000c0028007000205bc0c140018002000c0028017004e002c00680110011003600280450d9900260b78017008a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449823 : (runProg 6 (evenMask 217) (s2449823,get4 s2449823 0) p2449823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h26 h28 h29 h33 h58 h60 h64 h74 h93 h94 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u30 := (R (R (R (R u26 (R (R Z1311 u10 10) u25 25) 26) u28 28) u58 58) u154 154)
  have u18 := (R (R (R (R u26 (R (R Z1312 u10 10) u25 25) 26) u28 28) u58 58) u154 154)
  have u32 := (R u30 (R u29 (R u26 Z1501 26) 29) 30)
  have u14 := (R u30 (R u29 (R u26 Z1506 26) 29) 30)
  have u62 := (R u30 (R u29 (R u26 Z1507 26) 29) 30)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2449823 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1381,(R u57 Z2497 57),Z3701⟩,⟨(R u71 Z367 71),Z1813,(R Z2698 u124 124),(R Z3979 u14 14)⟩,⟨(R u7 Z723 7),Z2034,Z2909,Z4108⟩,⟨Z1002,(R Z2299 u173 173),Z3247,Z1002⟩⟩,⟨⟨(R u65 Z68 65),Z1553,(R Z2588 u122 122),Z3868⟩,⟨(R u106 (R u74 Z481 74) 106),Z1866,(R (R Z2778 u22 22) u62 62),(R (R Z4002 u22 22) u32 32)⟩,⟨(R (R Z782 u14 14) u32 32),(R u121 (R u106 Z2096 106) 121),(R u121 Z2942 121),Z4131⟩,⟨(R (R Z1124 u82 82) u94 94),(R u106 Z2367 106),Z3306,(R (R Z1124 u82 82) u94 94)⟩⟩,⟨⟨Z179,Z1637,Z2644,(R Z3936 u62 62)⟩,⟨Z535,(R u37 Z1908 37),Z2799,Z4040⟩,⟨(R u65 Z856 65),Z2217,(R u121 Z3037 121),(R Z4160 u62 62)⟩,⟨Z1182,Z2408,Z3384,Z1182⟩⟩,⟨⟨(R u71 Z322 71),Z1724,(R u60 Z2664 60),(R Z3958 u62 62)⟩,⟨Z599,(R u37 (R u7 Z1973 7) 37),Z2843,(R Z4075 u32 32)⟩,⟨Z945,(R u60 Z2243 60),Z3186,Z945⟩,⟨Z1224,Z2450,Z3550,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1389,(R u121 Z2516 121),Z3745⟩,⟨Z386,Z1819,(R u37 Z2712 37),Z3986⟩,⟨(R u71 Z740 71),Z2054,(R u57 Z2920 57),Z4113⟩,⟨(R Z1019 u82 82),(R u101 Z2316 101),Z3260,(R Z1019 u82 82)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u29 Z1568 29),(R (R Z2593 u82 82) u122 122),(R Z3902 u22 22)⟩,⟨Z496,(R u37 Z1879 37),Z2784,(R Z4007 u22 22)⟩,⟨Z794,(R u121 Z2109 121),Z2999,(R Z4145 u62 62)⟩,⟨(R (R Z1128 u82 82) u94 94),(R u106 Z2372 106),Z3318,(R (R Z1128 u82 82) u94 94)⟩⟩,⟨⟨Z186,Z1650,Z2648,(R Z3941 u22 22)⟩,⟨Z546,(R u101 Z1932 101),Z2811,Z4045⟩,⟨(R u26 (R u18 Z878 18) 26),Z2221,(R u121 Z3041 121),(R Z4167 u62 62)⟩,⟨(R (R Z1206 u22 22) u32 32),Z2414,Z3424,(R (R Z1206 u22 22) u32 32)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u106 Z1749 106),Z2674,(R Z3963 u14 14)⟩,⟨Z632,(R u101 (R u71 Z1999 71) 101),Z2858,Z4083⟩,⟨Z952,Z2254,(R (R Z3207 u94 94) u122 122),Z952⟩,⟨Z1228,(R (R Z2461 u64 64) u176 176),Z3641,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1393,(R u121 Z2529 121),Z3810⟩,⟨(R (R (R Z410 u10 10) u25 25) u137 137),(R Z1840 u164 164),(R u101 Z2740 101),Z3991⟩,⟨(R u71 Z748 71),Z2059,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185),Z4120⟩,⟨Z1023,Z2329,Z3292,Z1023⟩⟩,⟨⟨Z156,Z1584,(R Z2615 u179 179),Z3916⟩,⟨Z503,(R u101 Z1892 101),Z2791,(R Z4012 u22 22)⟩,⟨Z801,Z2170,(R u60 (R u57 Z3003 57) 60),Z4149⟩,⟨(R u7 Z1146 7),Z2382,Z3324,(R u7 Z1146 7)⟩⟩,⟨⟨Z287,(R Z1656 u94 94),Z2653,Z3948⟩,⟨(R (R Z571 u28 28) u140 140),(R u101 Z1937 101),Z2824,(R Z4066 u32 32)⟩,⟨Z919,(R u60 Z2229 60),(R u57 Z3117 57),Z919⟩,⟨Z1213,Z2424,Z3469,Z1213⟩⟩,⟨⟨(R u7 Z341 7),(R u106 Z1758 106),Z2680,(R Z3969 u14 14)⟩,⟨(R u74 Z689 74),Z2023,(R (R Z2880 u64 64) u184 184),Z4092⟩,⟨Z966,(R u106 Z2262 106),Z3231,Z966⟩,⟨Z1358,Z2483,Z3661,Z1358⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z1437,(R u18 Z2548 18),Z3824⟩,⟨(R u65 Z424 65),Z1852,Z2753,Z3995⟩,⟨Z758,(R u57 Z2080 57),(R u121 Z2938 121),Z4125⟩,⟨Z1056,(R u106 Z2361 106),Z3299,Z1056⟩⟩,⟨⟨Z160,Z1589,(R Z2620 u179 179),Z3926⟩,⟨Z522,(R u101 Z1901 101),Z2795,(R Z4035 u32 32)⟩,⟨Z811,(R Z2193 u171 171),(R u57 Z3013 57),Z4154⟩,⟨(R u71 Z1165 71),Z2389,Z3351,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z315 7),(R u101 (R u65 Z1698 65) 101),Z2657,Z3953⟩,⟨Z577,Z1957,Z2834,(R Z4071 u32 32)⟩,⟨Z932,(R u60 Z2233 60),(R u121 Z3137 121),Z932⟩,⟨Z1220,Z2434,Z3506,Z1220⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z1787 u3 3) u33 33),Z2689,(R Z3974 u14 14)⟩,⟨(R u7 Z713 7),Z2029,Z2887,Z4102⟩,⟨(R u18 Z973 18),Z2276,(R (R Z3235 u64 64) u191 191),(R u18 Z973 18)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u155 155),Z2487,Z3668,(R (R (R Z1365 u25 25) u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1384,(R u57 Z2499 57),Z3703⟩,⟨(R u71 Z368 71),Z1814,(R Z2699 u124 124),(R Z3980 u22 22)⟩,⟨(R Z728 u143 143),Z2048,Z2910,Z4109⟩,⟨Z1014,(R u101 Z2304 101),Z3253,Z1014⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u29 Z1564 29),(R (R Z2589 u82 82) u122 122),Z3896⟩,⟨(R u106 (R u74 Z484 74) 106),Z1868,Z2780,(R Z4004 u22 22)⟩,⟨Z787,(R u121 (R u106 Z2100 106) 121),(R u121 Z2943 121),Z4141⟩,⟨(R Z1125 u82 82),(R u106 Z2368 106),Z3310,(R Z1125 u82 82)⟩⟩,⟨⟨Z182,Z1638,Z2645,Z3938⟩,⟨Z538,(R u37 Z1910 37),Z2806,Z4042⟩,⟨(R Z859 u82 82),Z2218,(R u121 Z3038 121),Z4161⟩,⟨Z1189,Z2409,Z3385,Z1189⟩⟩,⟨⟨(R u71 Z327 71),Z1728,(R u60 Z2665 60),Z3959⟩,⟨(R u29 Z618 29),(R u37 (R u7 Z1974 7) 37),Z2850,(R (R Z4077 u32 32) u62 62)⟩,⟨Z947,(R u106 Z2250 106),Z3198,Z947⟩,⟨Z1225,(R (R Z2456 u64 64) u176 176),Z3613,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1390,(R u121 Z2519 121),Z3753⟩,⟨Z387,Z1822,(R u101 Z2729 101),Z3987⟩,⟨(R u71 Z742 71),Z2056,(R u57 Z2923 57),Z4116⟩,⟨(R Z1020 u82 82),(R u101 Z2317 101),Z3261,(R Z1020 u82 82)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u29 Z1569 29),Z2594,Z3906⟩,⟨Z497,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2786,(R Z4009 u22 22)⟩,⟨Z796,(R u106 Z2148 106),(R u60 (R u57 Z3000 57) 60),Z4146⟩,⟨(R u7 Z1135 7),(R u106 Z2373 106),Z3319,(R u7 Z1135 7)⟩⟩,⟨⟨Z187,(R Z1653 u94 94),(R u60 Z2649 60),Z3943⟩,⟨Z551,(R u101 Z1933 101),Z2813,Z4046⟩,⟨(R u26 (R u18 Z879 18) 26),Z2222,(R Z3050 u124 124),(R u26 (R u18 Z879 18) 26)⟩,⟨Z1209,Z2415,Z3430,Z1209⟩⟩,⟨⟨Z334,(R u106 Z1752 106),Z2676,(R (R Z3965 u14 14) u32 32)⟩,⟨(R (R Z646 u69 69) u93 93),(R u101 (R u71 Z2000 71) 101),Z2859,Z4084⟩,⟨Z954,Z2256,(R (R Z3209 u94 94) u122 122),Z954⟩,⟨(R u121 Z1276 121),Z2463,Z3644,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1425,(R u121 Z2532 121),Z3811⟩,⟨(R u74 (R u65 Z415 65) 74),(R Z1842 u164 164),(R u101 Z2742 101),Z3992⟩,⟨(R u71 Z749 71),Z2060,(R u121 Z2935 121),Z4121⟩,⟨(R (R Z1046 u5 5) u22 22),(R (R (R Z2354 u14 14) u42 42) u62 62),Z3293,(R (R Z1046 u5 5) u22 22)⟩⟩,⟨⟨Z157,Z1585,(R Z2616 u179 179),Z3919⟩,⟨Z509,(R u101 Z1895 101),Z2792,(R Z4013 u22 22)⟩,⟨Z803,Z2177,(R u57 Z3010 57),(R Z4151 u62 62)⟩,⟨(R u7 Z1148 7),Z2383,Z3325,(R u7 Z1148 7)⟩⟩,⟨⟨Z290,Z1657,Z2654,Z3949⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R u101 Z1938 101),Z2829,(R Z4067 u32 32)⟩,⟨Z922,Z2230,(R u57 (R u29 Z3118 29) 57),Z922⟩,⟨Z1215,Z2427,Z3500,Z1215⟩⟩,⟨⟨(R u7 Z342 7),Z1761,Z2683,(R Z3970 u14 14)⟩,⟨Z693,Z2025,(R (R Z2881 u64 64) u184 184),Z4094⟩,⟨Z969,(R u106 Z2264 106),(R (R Z3232 u64 64) u191 191),Z969⟩,⟨Z1359,Z2484,Z3663,Z1359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1444 u90 90) u124 124),(R (R Z2562 u58 58) u178 178),Z3825⟩,⟨(R u106 (R u74 Z470 74) 106),Z1861,Z2754,(R Z3997 u62 62)⟩,⟨Z765,(R u57 Z2083 57),(R u121 Z2939 121),(R Z4128 u62 62)⟩,⟨(R (R Z1070 u69 69) u93 93),(R u106 Z2362 106),Z3300,(R (R Z1070 u69 69) u93 93)⟩⟩,⟨⟨Z161,Z1597,Z2641,Z3928⟩,⟨Z523,(R u101 (R Z1904 u69 69) 101),Z2796,Z4037⟩,⟨(R u18 (R u1 Z814 1) 18),(R Z2194 u171 171),(R u57 Z3014 57),(R Z4156 u62 62)⟩,⟨(R u71 Z1167 71),Z2392,Z3352,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z316 7),(R u101 (R u65 Z1703 65) 101),(R u60 Z2658 60),Z3954⟩,⟨Z579,Z1958,Z2837,(R Z4072 u32 32)⟩,⟨Z935,(R u60 Z2240 60),(R u121 Z3142 121),Z935⟩,⟨Z1221,Z2435,Z3519,Z1221⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z1788 u3 3) u33 33),Z2692,(R Z3975 u14 14)⟩,⟨(R u7 Z714 7),Z2030,Z2902,Z4103⟩,⟨(R u18 Z982 18),(R u37 Z2278 37),(R (R Z3236 u64 64) u191 191),(R u18 Z982 18)⟩,⟨Z1368,Z2488,Z3670,Z1368⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1385,(R u57 Z2503 57),Z3706⟩,⟨(R u71 Z369 71),Z1817,Z2700,Z3982⟩,⟨(R u71 Z736 71),Z2051,Z2911,Z4110⟩,⟨(R Z1017 u82 82),(R u101 Z2310 101),Z3258,(R Z1017 u82 82)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u29 Z1565 29),(R (R Z2591 u82 82) u122 122),(R Z3898 u14 14)⟩,⟨(R (R u74 Z487 74) u90 90),Z1869,Z2781,(R Z4005 u22 22)⟩,⟨Z788,(R u121 Z2102 121),(R u121 Z2944 121),Z4142⟩,⟨(R Z1126 u94 94),Z2369,(R Z3311 u124 124),(R Z1126 u94 94)⟩⟩,⟨⟨Z183,Z1639,Z2646,(R Z3939 u14 14)⟩,⟨Z540,(R u37 Z1911 37),Z2807,Z4043⟩,⟨(R u26 (R u18 Z866 18) 26),Z2219,(R u121 Z3039 121),(R Z4163 u62 62)⟩,⟨Z1201,Z2411,Z3388,Z1201⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1734 u33 33) u42 42),Z2666,(R Z3960 u14 14)⟩,⟨(R (R Z621 u5 5) u14 14),(R u101 (R u71 Z1988 71) 101),Z2855,(R Z4078 u32 32)⟩,⟨Z948,(R u106 Z2251 106),(R Z3205 u122 122),Z948⟩,⟨Z1226,(R (R Z2458 u64 64) u176 176),Z3632,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1391,(R u121 Z2523 121),Z3756⟩,⟨(R u1 Z398 1),Z1825,(R u101 Z2732 101),Z3988⟩,⟨(R u71 Z745 71),Z2057,(R u57 Z2924 57),Z4117⟩,⟨Z1021,(R u101 Z2322 101),Z3262,Z1021⟩⟩,⟨⟨Z141,Z1571,Z2601,(R Z3910 u32 32)⟩,⟨Z499,(R u101 Z1889 101),Z2788,(R Z4010 u22 22)⟩,⟨Z798,(R u106 (R u74 Z2158 74) 106),(R u60 (R u57 Z3001 57) 60),Z4147⟩,⟨(R u7 Z1137 7),(R u106 Z2374 106),Z3321,(R u7 Z1137 7)⟩⟩,⟨⟨Z189,(R Z1654 u94 94),Z2651,(R Z3945 u32 32)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R u101 Z1934 101),Z2815,(R Z4048 u62 62)⟩,⟨(R u26 (R u18 Z884 18) 26),Z2223,Z3105,(R u26 (R u18 Z884 18) 26)⟩,⟨Z1210,Z2418,Z3443,Z1210⟩⟩,⟨⟨(R u7 Z339 7),(R u106 Z1753 106),Z2677,(R Z3967 u14 14)⟩,⟨(R (R Z651 u69 69) u93 93),Z2011,Z2862,Z4088⟩,⟨Z958,Z2258,(R (R Z3210 u94 94) u122 122),Z958⟩,⟨(R u121 Z1277 121),Z2466,Z3645,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1426,Z2537,Z3817⟩,⟨(R u74 (R u65 Z418 65) 74),(R Z1843 u164 164),(R u101 Z2745 101),Z3993⟩,⟨(R u71 Z751 71),Z2064,(R u121 Z2936 121),Z4123⟩,⟨Z1050,(R u106 Z2356 106),Z3294,Z1050⟩⟩,⟨⟨Z158,Z1586,(R Z2618 u179 179),Z3920⟩,⟨Z512,(R u101 Z1896 101),Z2793,(R (R Z4015 u22 22) u62 62)⟩,⟨Z804,Z2188,(R u57 Z3011 57),Z4152⟩,⟨(R u7 Z1149 7),Z2385,Z3327,(R u7 Z1149 7)⟩⟩,⟨⟨Z293,(R Z1658 u94 94),(R u60 Z2655 60),Z3950⟩,⟨(R u74 Z573 74),(R u101 Z1939 101),Z2832,(R Z4068 u32 32)⟩,⟨Z924,(R u60 Z2231 60),(R u121 Z3132 121),Z924⟩,⟨Z1217,Z2430,Z3501,Z1217⟩⟩,⟨⟨(R u7 Z343 7),Z1765,Z2685,(R Z3972 u14 14)⟩,⟨(R u74 Z696 74),Z2026,(R (R Z2884 u64 64) u184 184),Z4096⟩,⟨Z970,Z2267,(R (R Z3233 u64 64) u191 191),Z970⟩,⟨(R (R (R Z1363 u25 25) u28 28) u155 155),Z2485,Z3665,(R (R (R Z1363 u25 25) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u30 (R u29 Z1450 29) 30),Z2573,Z3854⟩,⟨(R u106 (R u74 Z473 74) 106),Z1864,Z2765,Z3998⟩,⟨Z776,(R (R Z2086 u33 33) u42 42),(R u121 Z2940 121),(R Z4129 u62 62)⟩,⟨(R (R Z1075 u69 69) u93 93),Z2365,Z3304,(R (R Z1075 u69 69) u93 93)⟩⟩,⟨⟨(R Z163 u3 3),Z1598,Z2642,Z3930⟩,⟨Z525,(R u37 Z1906 37),Z2797,Z4038⟩,⟨(R u1 Z823 1),(R Z2195 u171 171),(R u57 Z3015 57),Z4157⟩,⟨(R u71 Z1171 71),Z2394,Z3359,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u101 (R u65 Z1704 65) 101),(R u60 Z2661 60),Z3955⟩,⟨(R u74 Z584 74),(R u37 (R u7 Z1962 7) 37),Z2839,(R Z4073 u32 32)⟩,⟨(R Z938 u3 3),Z2241,(R u121 Z3143 121),(R Z938 u3 3)⟩,⟨Z1222,Z2439,Z3524,Z1222⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1791 u3 3) u33 33),(R Z2694 u124 124),(R Z3976 u14 14)⟩,⟨(R u7 Z716 7),Z2031,Z2907,Z4104⟩,⟨(R (R Z995 u28 28) u148 148),(R u37 Z2281 37),Z3245,(R (R Z995 u28 28) u148 148)⟩,⟨Z1373,(R u57 Z2490 57),Z3689,Z1373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1388,(R Z2511 u33 33),Z3742⟩,⟨(R u71 Z370 71),Z1818,(R u37 Z2703 37),(R Z3984 u32 32)⟩,⟨(R u71 Z739 71),Z2053,(R u57 Z2919 57),(R Z4112 u62 62)⟩,⟨(R Z1018 u82 82),(R u101 Z2313 101),Z3259,(R Z1018 u82 82)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u29 Z1566 29),(R (R Z2592 u82 82) u122 122),Z3900⟩,⟨Z493,(R u37 Z1873 37),Z2783,(R Z4006 u22 22)⟩,⟨Z790,(R u121 Z2106 121),(R (R u121 Z2945 121) u122 122),Z4143⟩,⟨(R (R Z1127 u82 82) u94 94),Z2371,(R Z3315 u124 124),(R (R Z1127 u82 82) u94 94)⟩⟩,⟨⟨Z184,Z1641,Z2647,Z3940⟩,⟨Z541,(R u37 Z1913 37),Z2808,Z4044⟩,⟨(R u26 (R u18 Z873 18) 26),Z2220,(R u121 Z3040 121),Z4164⟩,⟨(R (R Z1203 u22 22) u32 32),Z2412,Z3390,(R (R Z1203 u22 22) u32 32)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1737 u33 33) u42 42),(R u60 Z2667 60),(R (R Z3961 u14 14) u22 22)⟩,⟨Z629,(R u101 (R u71 Z1997 71) 101),Z2856,Z4080⟩,⟨Z950,(R u106 Z2253 106),(R (R Z3206 u94 94) u122 122),Z950⟩,⟨Z1227,(R (R Z2460 u64 64) u176 176),Z3635,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1392,(R u121 Z2525 121),Z3774⟩,⟨(R u1 Z402 1),(R Z1839 u164 164),(R u101 Z2736 101),Z3989⟩,⟨(R u71 Z746 71),Z2058,(R u57 Z2926 57),Z4119⟩,⟨(R Z1022 u82 82),Z2325,Z3263,(R Z1022 u82 82)⟩⟩,⟨⟨Z155,Z1572,Z2613,Z3914⟩,⟨Z500,(R u101 Z1891 101),Z2790,(R Z4011 u22 22)⟩,⟨Z800,(R (R u106 Z2164 106) u122 122),(R u60 (R u57 Z3002 57) 60),Z4148⟩,⟨(R u7 Z1139 7),Z2375,Z3322,(R u7 Z1139 7)⟩⟩,⟨⟨Z191,(R Z1655 u94 94),(R u60 Z2652 60),Z3947⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R u101 Z1936 101),Z2817,Z4049⟩,⟨Z917,Z2228,(R u57 Z3116 57),Z917⟩,⟨Z1212,Z2420,Z3445,Z1212⟩⟩,⟨⟨(R u7 Z340 7),(R u106 Z1755 106),Z2679,(R Z3968 u14 14)⟩,⟨(R u74 Z683 74),Z2022,Z2869,Z4090⟩,⟨Z961,(R u106 Z2260 106),Z3211,Z961⟩,⟨Z1341,Z2482,Z3651,Z1341⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z1428,Z2541,Z3820⟩,⟨(R u74 (R u65 Z421 65) 74),(R Z1844 u164 164),Z2748,Z3994⟩,⟨Z754,(R u57 Z2076 57),(R u121 Z2937 121),Z4124⟩,⟨Z1053,Z2358,Z3298,Z1053⟩⟩,⟨⟨Z159,Z1588,(R Z2619 u179 179),Z3924⟩,⟨(R Z515 u3 3),(R u101 Z1898 101),Z2794,(R Z4016 u22 22)⟩,⟨Z806,(R Z2191 u171 171),(R u57 Z3012 57),Z4153⟩,⟨(R u71 Z1163 71),Z2388,Z3328,(R u71 Z1163 71)⟩⟩,⟨⟨(R Z295 u69 69),(R u101 (R u65 Z1692 65) 101),(R u60 Z2656 60),Z3952⟩,⟨(R u74 Z574 74),(R u101 Z1940 101),Z2833,(R Z4069 u32 32)⟩,⟨Z926,Z2232,(R u121 Z3136 121),Z926⟩,⟨Z1219,Z2432,Z3505,Z1219⟩⟩,⟨⟨(R u7 Z344 7),Z1773,Z2686,(R Z3973 u14 14)⟩,⟨(R Z702 u94 94),Z2028,(R (R Z2885 u64 64) u184 184),(R Z4100 u62 62)⟩,⟨(R u18 Z971 18),(R Z2274 u124 124),(R (R Z3234 u64 64) u191 191),(R u18 Z971 18)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u155 155),Z2486,Z3666,(R (R (R Z1364 u25 25) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R u29 (R Z1473 u25 25) 29) u157 157),Z2579,Z3866⟩,⟨(R u106 (R u74 Z479 74) 106),Z1865,(R (R Z2777 u22 22) u62 62),(R Z4000 u22 22)⟩,⟨(R (R Z779 u14 14) u32 32),(R u121 (R u106 Z2093 106) 121),(R u121 Z2941 121),Z4130⟩,⟨(R (R Z1123 u82 82) u94 94),(R u106 Z2366 106),Z3305,(R (R Z1123 u82 82) u94 94)⟩⟩,⟨⟨(R Z164 u3 3),(R Z1605 u93 93),Z2643,Z3932⟩,⟨Z529,(R u37 Z1907 37),Z2798,Z4039⟩,⟨(R u65 Z849 65),Z2202,(R u121 Z3036 121),Z4158⟩,⟨(R u71 Z1175 71),Z2401,Z3382,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1712,(R u60 Z2662 60),Z3956⟩,⟨Z597,(R u37 (R u7 Z1971 7) 37),Z2841,(R Z4074 u32 32)⟩,⟨(R Z940 u3 3),(R u60 Z2242 60),(R Z3155 u93 93),(R Z940 u3 3)⟩,⟨Z1223,Z2444,Z3545,Z1223⟩⟩,⟨⟨(R u71 Z366 71),Z1799,(R Z2697 u124 124),(R (R Z3978 u14 14) u62 62)⟩,⟨(R u7 Z722 7),Z2033,Z2908,Z4106⟩,⟨Z1001,(R u37 Z2291 37),Z3246,Z1001⟩,⟨Z1378,(R u57 Z2493 57),Z3696,Z1378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449823 ok2449823)
