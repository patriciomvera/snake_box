import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2080779 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16644636744) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 6107603027) (lf 3178765)) (node (lf 1187857) (lf 97318457409680) (lf 53332555767837) (lf 3490145)) (node (lf 711652314142883974) (lf 68723570860077) (lf 1908841) (lf 16912539772)) (node (lf 53330676293657) (lf 57729796874311) (lf 811091) (lf 12080119860))) (node (node (node (lf 13221568645) (lf 15436873824) (lf 13221568645) (lf 13221568645)) (lf 1400875) (lf 117112149942421) (lf 3244331)) (node (lf 3422773267) (lf 1482805) (lf 139103053717709) (lf 3539313)) (node (lf 1269787) (lf 4362592287) (lf 1925227) (lf 15436283928)) (node (lf 11476967587) (lf 8560262142083443769480) (lf 140754200363224) (lf 109963377180726))) (node (node (lf 79790579942186610048679940) (lf 130304007577765) (lf 5973385241) (lf 3375425)) (node (lf 46731190509573) (lf 104465887019174) (lf 12986944727638820388896) (lf 3383707)) (node (lf 51129505521677) (lf 581699) (lf 7315693613) (lf 16644276252)) (node (lf 55528894275589) (lf 7315628109) (lf 14020088513050138345532) (lf 123157785346106))) (node (node (lf 9887797112474236461060) (lf 16040452267) (lf 136903761928345) (lf 3391829)) (node (lf 117110136348821) (lf 94905178124558541550665770) (lf 13134568226422340206628) (lf 12482723847)) (node (lf 4228112411) (lf 117111478853765) (lf 909419) (lf 16644374568)) (node (lf 125905692565637) (lf 1695943) (lf 210014103650366) (lf 13423370312)))) (node (node (node (node (lf 1597573) (lf 15302516836) (lf 1597573) (lf 1597573)) (lf 8486322024707295297670) (lf 14295916691) (lf 3244303)) (node (lf 3288604689) (lf 3959857203) (lf 68725718556701) (lf 3391845)) (node (lf 2214797335) (lf 68723839311925) (lf 7047028777) (lf 98966247473176)) (node (lf 88521357631641) (lf 99135754491495030974873608) (lf 2056419) (lf 12080242740))) (node (node (node (lf 13221666949) (lf 16644866148) (lf 13221666949) (lf 13221666949)) (lf 102816082665643) (lf 990910679573217428) (lf 3375413)) (node (lf 14161191059) (lf 11363464594523139899412) (lf 9298167940976811344076) (lf 3252619)) (node (lf 10404368998033204142098) (lf 96111964126363120197550110) (lf 7449960491) (lf 94568469331996)) (node (lf 15235080355) (lf 1679555) (lf 1007723) (lf 123157516910646))) (node (node (lf 110511187370117) (lf 1062944631225090188) (lf 53332287332425) (lf 3522881)) (node (lf 99516071190675) (lf 855784546461073558) (lf 9445746397715736690848) (lf 3506559)) (node (lf 121506572230805) (lf 1728707) (lf 59930162339885) (lf 100066832859176)) (node (lf 125905424130211) (lf 14832738501) (lf 139105067180253) (lf 138550948364346))) (node (node (lf 112711552966797) (lf 1450033) (lf 104576584825608357357961242) (lf 3539285)) (node (lf 7822230218758660702340) (lf 855786745484361882) (lf 130307766132901) (lf 1597575)) (node (lf 12819112095) (lf 7822338331541218279556) (lf 131407076245678) (lf 102266124582956)) (node (lf 8412490009117514285188) (lf 53331750395977) (lf 3195139) (lf 15301640259)))) (node (node (node (node (lf 1597587) (lf 2031823) (lf 1597587) (lf 1597587)) (lf 128104447402121) (lf 12544200349672429731908) (lf 3326231)) (node (lf 11879456905) (lf 12550840499) (lf 139103053766869) (lf 3539301)) (node (lf 119307280507029) (lf 33538661785629) (lf 136904835915945) (lf 10201096216)) (node (lf 123705863905425) (lf 110514274869385) (lf 1859763) (lf 125356405981236))) (node (node (node (lf 188423) (lf 16913465468) (lf 188423) (lf 188423)) (lf 129205167022243) (lf 6376071239) (lf 3522869)) (node (lf 1220629) (lf 99517749035156) (lf 6510338079) (lf 3375485)) (node (lf 120409073885339) (lf 105015575691422) (lf 16846282987) (lf 10469507100)) (node (lf 55528088969251) (lf 1925327) (lf 16980599003) (lf 138550679928886))) (node (node (lf 110512261177481) (lf 7449468971) (lf 136904298930389) (lf 3342663)) (node (lf 117110136283283) (lf 4362526761) (lf 15504023779) (lf 10470088732)) (node (lf 990878240020267148) (lf 55530505183301) (lf 139104127590605) (lf 13087604776)) (node (lf 99517413531813) (lf 14832738445) (lf 139105000063196) (lf 647232))) (node (node (lf 1302673) (lf 3288703017) (lf 1810525) (lf 3490135)) (node (lf 3691192343) (lf 1126002723126591642) (lf 1044961022799544484) (lf 14228185172)) (node (lf 1318945) (lf 1630279) (lf 7315529777) (lf 13892943916)) (node (lf 1368103) (lf 53331750363153) (lf 3326211) (lf 2031683)))) (node (node (node (node (lf 1409392645) (lf 15436775508) (lf 1409392645) (lf 1409392645)) (lf 8560081976655523119240) (lf 12544200349672429617172) (lf 3359011)) (node (lf 14027202705) (lf 12282388643) (lf 123709890928797) (lf 3441009)) (node (lf 972865490711134356) (lf 1564735) (lf 128108474212521) (lf 13892780056)) (node (lf 3422904355) (lf 8560262142083443769540) (lf 140754200363224) (lf 102266795671606))) (node (node (lf 1368199) (lf 90673421238059478307651620) (lf 1540282755110715414) (lf 3359035)) (node (lf 46732801122323) (lf 4228309015) (lf 1843297) (lf 3473789)) (node (lf 981886983952621714) (lf 4362592289) (lf 68726792478821) (lf 116558702215196)) (node (lf 55528894308389) (lf 1053962173398220994) (lf 2072701) (lf 109963645616186))) (node (node (lf 1155085) (lf 12819243183) (lf 136903762026649) (lf 3195211)) (node (lf 99516071190661) (lf 4362510361) (lf 15504007331) (lf 12080021511)) (node (lf 2214846487) (lf 55531042021381) (lf 1135037413930598604) (lf 116559507521576)) (node (lf 125906229469349) (lf 647239) (lf 7449862207) (lf 15301640256))) (node (node (lf 1433759) (lf 3288670225) (lf 68725718605909) (lf 3375457)) (node (lf 87421443301523) (lf 68723839311931) (lf 1071984270166999206) (lf 1884167)) (node (lf 53328528777241) (lf 1035941177349128326) (lf 1657384043480219696) (lf 16644407340)) (node (lf 127005338443943) (lf 123709085524113) (lf 3514795) (lf 116561655005256))))) (node (node (node (node (node (lf 1106053) (lf 138551887888456) (lf 1106053) (lf 1106053)) (lf 6715398561535624495238) (lf 5704933395) (lf 3293453)) (node (lf 5435957261) (lf 97318457376912) (lf 68725987057741) (lf 3514795)) (node (lf 819742003734659206) (lf 68723570860061) (lf 7047258185) (lf 85772107743256)) (node (lf 53330676293649) (lf 44535120453641) (lf 811059) (lf 12080144436))) (node (node (node (lf 10000375941) (lf 16644833376) (lf 10000375941) (lf 10000375941)) (lf 58826892337187) (lf 121510599237781) (lf 3309867)) (node (lf 10134659219) (lf 3557187621) (lf 121510330736797) (lf 3359091)) (node (lf 32437539397651) (lf 4228341815) (lf 7449976939) (lf 16644243480)) (node (lf 12013838499) (lf 8560262142083443753096) (lf 2056315) (lf 12214460470))) (node (node (lf 84122371432581) (lf 130303739076749) (lf 6510288969) (lf 3408193)) (node (lf 46732801187861) (lf 104465887019158) (lf 141302345474209) (lf 3408255)) (node (lf 85837127663781805736280084) (lf 811075) (lf 8389500973) (lf 138548935098396)) (node (lf 88253503491431971867082756) (lf 14027432133) (lf 1711436585126035516) (lf 125356808634426))) (node (node (lf 86321394720901) (lf 12819226791) (lf 1117015867454554312) (lf 3424597)) (node (lf 117110136283269) (lf 94905178124558541550665754) (lf 13134550210374361710628) (lf 12483354682)) (node (lf 4228112407) (lf 125908377247941) (lf 909359) (lf 138549740404776)) (node (lf 125906229436549) (lf 1827023) (lf 141304224751841) (lf 1695939)))) (node (node (node (node (lf 1204359) (lf 1884239) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 981901281160872082) (lf 3326223)) (node (lf 5436088337) (lf 3959873587) (lf 123709890978005) (lf 3424613)) (node (lf 2214797333) (lf 35738221912093) (lf 136904835916005) (lf 100065759117336)) (node (lf 123705863954585) (lf 99135754527527676485861384) (lf 2056403) (lf 13893009460))) (node (node (node (lf 13221798021) (lf 138553766936676) (lf 13221798021) (lf 13221798021)) (lf 102815948431523) (lf 972894631594852500) (lf 3391797)) (node (lf 10403111059) (lf 99517816152213) (lf 1826911) (lf 3449251)) (node (lf 87421711769747) (lf 105015911309487) (lf 7181459499) (lf 98966515908636)) (node (lf 15235113123) (lf 1794253) (lf 1007707) (lf 125356540198966))) (node (node (lf 110512261111941) (lf 1062946280693858444) (lf 53332287332377) (lf 3547567)) (node (lf 117108257235091) (lf 4362526773) (lf 1859683) (lf 3539327)) (node (lf 720662262378037388) (lf 1859779) (lf 139104127639781) (lf 102265856147496)) (node (lf 99517413499043) (lf 15906480325) (lf 141304224653533) (lf 548928))) (node (node (lf 253969) (lf 4362477615) (lf 14832853203) (lf 3359063)) (node (lf 7822230220957683957892) (lf 1126004372998078634) (lf 128108474179749) (lf 13422362631)) (node (lf 10671579287) (lf 8412634141899923931268) (lf 7449976913) (lf 11543248940)) (node (lf 8412526037914533249156) (lf 5436448841) (lf 3227907) (lf 15302418532)))) (node (node (node (node (lf 1597603) (lf 16913129596) (lf 1597603) (lf 1597603)) (lf 128104447385737) (lf 12544200349672429731860) (lf 3326235)) (node (lf 14026940553) (lf 12148170915) (lf 139103053766813) (lf 3285391)) (node (lf 119307817394327) (lf 68723570810925) (lf 128108608430249) (lf 13087473688)) (node (lf 1008894837821505680) (lf 128107132035271) (lf 1728691) (lf 15436513332))) (node (node (lf 581639) (lf 1053937981860438178) (lf 1540282755513466950) (lf 3359031)) (node (lf 46730922074131) (lf 99517749035156) (lf 778331) (lf 3391869)) (node (lf 102815008776339) (lf 4362592317) (lf 9224444023324234498218) (lf 13087506460)) (node (lf 55528894275619) (lf 1794243) (lf 16980598971) (lf 12482773050))) (node (node (lf 110512261243017) (lf 7449468967) (lf 123709622493337) (lf 3408201)) (node (lf 86321931657349) (lf 4362526745) (lf 15772459235) (lf 11274616839)) (node (lf 990879889489035404) (lf 55531042054213) (lf 139104127590573) (lf 109962437656616)) (node (lf 95119098552453) (lf 15906480269) (lf 140754468831452) (lf 1695808))) (node (node (lf 1433745) (lf 4362477613) (lf 53332555817045) (lf 3359067)) (node (lf 2080563219) (lf 35738222026805) (lf 1062975421309026468) (lf 15033491552)) (node (lf 35736342749213) (lf 12027628456416746422278) (lf 1657385143260479568) (lf 116559775957036)) (node (lf 100616656707747) (lf 5436416017) (lf 3350935) (lf 2031811)))) (node (node (node (node (lf 2483200005) (lf 16644735060) (lf 2483200005) (lf 2483200005)) (lf 1044928033423917192) (lf 119311307530437) (lf 3309861)) (node (lf 7674638256168252833928) (lf 12282388627) (lf 139103322218701) (lf 3457393)) (node (lf 972861642219094152) (lf 4362592315) (lf 136904835670185) (lf 116558433779736)) (node (lf 6644129827) (lf 7969930299079227113608) (lf 17181909224) (lf 12214337590))) (node (node (lf 1630343) (lf 90673421238059478307602444) (lf 1777753) (lf 3522875)) (node (lf 46731190542357) (lf 11437260579116744491030) (lf 12986944728738600517712) (lf 3506557)) (node (lf 1286173) (lf 4362575905) (lf 59930565189677) (lf 123155772080156)) (node (lf 55528088969221) (lf 1679437) (lf 1711436586065690716) (lf 12482895930))) (node (node (lf 24740957921293) (lf 16040468655) (lf 136904298930377) (lf 3244363)) (node (lf 117108257235077) (lf 3557105689) (lf 15772442787) (lf 12080701492)) (node (lf 4228128799) (lf 117111747322053) (lf 1067481769849749676) (lf 123156577386536)) (node (lf 125905424130181) (lf 778319) (lf 210014909087838) (lf 1884224))) (node (node (lf 1695903) (lf 4362477585) (lf 51133398294557) (lf 3408225)) (node (lf 100615582834835) (lf 33539064504365) (lf 1044962122311188646) (lf 1884295)) (node (lf 35736342732817) (lf 1646665) (lf 1007715) (lf 138550008840236)) (node (lf 127005875314855) (lf 1008921229322190992) (lf 3547567) (lf 123158724870216))))) (node (node (node (node (node (lf 1204357) (lf 14228774996) (lf 1204357) (lf 1204357)) (lf 8486285992611741450374) (lf 745555) (lf 3162383)) (node (lf 2214731785) (lf 1466419) (lf 68725987057693) (lf 3539297)) (node (lf 1253401) (lf 35738221977645) (lf 7047258153) (lf 92369177608216)) (node (lf 87045020344130017658339344) (lf 48933703852101) (lf 679987) (lf 13087703092))) (node (node (node (lf 11074117765) (lf 138553498501216) (lf 11074117765) (lf 11074117765)) (lf 10994736874783114616866) (lf 119311307415701) (lf 3457325)) (node (lf 10403094675) (lf 3557187605) (lf 139103053717661) (lf 3391859)) (node (lf 50029725442067) (lf 4228341807) (lf 7315742763) (lf 138548666662936)) (node (lf 15235063971) (lf 12175328519692063703106) (lf 1024123) (lf 13893025846))) (node (node (lf 92918464454789) (lf 792728653582860428) (lf 6510288921) (lf 3473729)) (node (lf 46732801122309) (lf 100617260679318) (lf 141302345375905) (lf 3441023)) (node (lf 85837127663781805736230924) (lf 1614019) (lf 68726792429645) (lf 94569274638376)) (node (lf 95119098552483) (lf 14832771277) (lf 141304224768237) (lf 15436562490))) (node (node (lf 95118293082253) (lf 16040452263) (lf 1008925627771322520) (lf 3473749)) (node (lf 6641530511650192507012) (lf 94905178115550791936065562) (lf 13134568226422339960868) (lf 524295)) (node (lf 6375596055) (lf 125908377182341) (lf 131407411994799) (lf 98967589650476)) (node (lf 6641602578041397330052) (lf 1958095) (lf 17249042656) (lf 14228676692)))) (node (node (node (node (lf 1335431) (lf 1884367) (lf 1335431) (lf 1335431)) (lf 89464347790445215167578120) (lf 1744981) (lf 3227927)) (node (lf 11879456909) (lf 3959840787) (lf 139103322218715) (lf 3457381)) (node (lf 88520954929301) (lf 68723839311917) (lf 128108608659625) (lf 102264782405656)) (node (lf 88521223381137) (lf 119310502125765) (lf 2056371) (lf 116560312827956))) (node (node (node (lf 7231862348606289805445) (lf 2031846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129205167038635) (lf 990909030104334484) (lf 3424565)) (node (lf 14161207443) (lf 12148162724) (lf 6510338139) (lf 3187075)) (node (lf 102815008792731) (lf 105015911309471) (lf 16040960235) (lf 100066027552796)) (node (lf 8338730055520019054755) (lf 1925325) (lf 1007675) (lf 15436529718))) (node (node (lf 92919001391241) (lf 1433647) (lf 48933972287513) (lf 3227975)) (node (lf 99516339626131) (lf 3691421737) (lf 7181475939) (lf 10200743943)) (node (lf 990879889489084564) (lf 1613893) (lf 130307900350637) (lf 11274813480)) (node (lf 125905692565667) (lf 13758931085) (lf 140754468946156) (lf 1597504))) (node (node (lf 385055) (lf 35737416605737) (lf 14832853147) (lf 3408215)) (node (lf 1237015) (lf 1126004372998078618) (lf 1062977070778040516) (lf 13422878792)) (node (lf 12819095707) (lf 8412670170696942895236) (lf 7449976881) (lf 13087637548)) (node (lf 8412526040113556504708) (lf 6510223437) (lf 3252619) (lf 1884227)))) (node (node (node (node (lf 873787397950718084) (lf 123159530176596) (lf 873787397950718084) (lf 873787397950718084)) (lf 792726454291169416) (lf 12544182333624451366932) (lf 3522845)) (node (lf 11879587985) (lf 12148170899) (lf 123709890928845) (lf 3375473)) (node (lf 119307280507017) (lf 68723570810909) (lf 136904835899593) (lf 109961363914776)) (node (lf 1008894837821472912) (lf 119310502125705) (lf 137454121795762) (lf 16644472884))) (node (node (lf 1122439) (lf 1053944578930204834) (lf 1540282755513466902) (lf 3424567)) (node (lf 29139004465171) (lf 12148048020) (lf 778271) (lf 3416479)) (node (lf 120409073868947) (lf 35738356260897) (lf 1941613) (lf 109961632350236)) (node (lf 29140078370853) (lf 1925315) (lf 16846250171) (lf 12482797626))) (node (node (lf 7379382255801213173892) (lf 7449600047) (lf 136903762026697) (lf 3424585)) (node (lf 99516339658901) (lf 3691323417) (lf 15369789603) (lf 11275395112)) (node (lf 1302559) (lf 55530236715013) (lf 130307497500845) (lf 11274936360)) (node (lf 125905692598437) (lf 8707854109071898083468) (lf 8255299679) (lf 14227767360))) (node (node (lf 1302663) (lf 35737416572945) (lf 68725987057755) (lf 3490139)) (node (lf 3691241495) (lf 35738222026797) (lf 128108608643239) (lf 15301640199)) (node (lf 53330676293663) (lf 927851487757353094) (lf 1657385143260479536) (lf 123156845821996)) (node (lf 127004935774371) (lf 6510223377) (lf 3416479) (lf 16913031292)))) (node (node (node (node (lf 10000343173) (lf 138552693194836) (lf 10000343173) (lf 10000343173)) (lf 1044931881915957384) (lf 121510330785989) (lf 3522857)) (node (lf 1204243) (lf 12550824099) (lf 123709890863261) (lf 3482023)) (node (lf 972865490711134344) (lf 4362592311) (lf 1049465172316979368) (lf 123155503644696)) (node (lf 87650737709102135901454371) (lf 8560226109437932765320) (lf 17181909208) (lf 12214362166))) (node (node (lf 40134925950981) (lf 130303739125925) (lf 6510288981) (lf 3244351)) (node (lf 46732801155093) (lf 105015642742935) (lf 12986944728738600517664) (lf 3539325)) (node (lf 18143888236557) (lf 11806208975238779502624) (lf 8389501029) (lf 125354795368476)) (node (lf 55528894341157) (lf 6241787981) (lf 1711436586065690684) (lf 13893058618))) (node (node (lf 24740957888517) (lf 11745452199) (lf 123709622395033) (lf 3342667)) (node (lf 117110136316053) (lf 4362412057) (lf 1876069) (lf 12214255623)) (node (lf 6375612447) (lf 125907840344261) (lf 1135037413930401964) (lf 125355600674856)) (node (lf 99517413499013) (lf 909391) (lf 210014909087806) (lf 2031680))) (node (node (lf 1695919) (lf 97318524526761) (lf 53332555767885) (lf 3440993)) (node (lf 100615985504407) (lf 33539064504349) (lf 1071984270166769830) (lf 2031623)) (node (lf 53328528777233) (lf 44535120453701) (lf 1007699) (lf 100067638165556)) (node (lf 100617059360931) (lf 1728595) (lf 3211529) (lf 125357748158536))))) (node (node (node (node (node (lf 1335429) (lf 15034081376) (lf 1335429) (lf 1335429)) (lf 8486322024707362447494) (lf 14698586323) (lf 3211535)) (node (lf 5435957257) (lf 3691421747) (lf 68725718556749) (lf 3375461)) (node (lf 1677910037) (lf 35738221977629) (lf 57731139051561) (lf 94568200896536)) (node (lf 87046200935750735069642768) (lf 44535120437257) (lf 1666398938913718322) (lf 109963242962996))) (node (node (node (lf 11074183301) (lf 15436906596) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318601250) (lf 990910679573217476) (lf 3522861)) (node (lf 12013707411) (lf 3557072917) (lf 139103053652125) (lf 3424627)) (node (lf 50031738724379) (lf 4228341791) (lf 7449960547) (lf 92369446043676)) (node (lf 11476983971) (lf 1695949) (lf 8389615675) (lf 116560447045686))) (node (node (lf 92919001325701) (lf 1062946280693907596) (lf 5973286937) (lf 3506497)) (node (lf 86321931657363) (lf 104465886920854) (lf 8302034753247350751392) (lf 3473791)) (node (lf 121506840682651) (lf 1630403) (lf 68726792429613) (lf 98967321215016)) (node (lf 99517145063587) (lf 15906513101) (lf 141304224768221) (lf 16644522042))) (node (node (lf 95118293049477) (lf 16040583343) (lf 6376104027) (lf 3490133)) (node (lf 7822122132367603810436) (lf 138001528610971) (lf 130307497681061) (lf 1105984)) (node (lf 10805829783) (lf 8412670172896167502018) (lf 131407344681134) (lf 100067101294636)) (node (lf 8412526040113757855906) (lf 1712209) (lf 17249009888) (lf 15033983072)))) (node (node (node (node (lf 1335443) (lf 2031695) (lf 1335443) (lf 1335443)) (lf 128104447402149) (lf 46734814781461) (lf 3277079)) (node (lf 10805715081) (lf 12282405043) (lf 123709890977949) (lf 3506533)) (node (lf 84122774184073) (lf 68723839311901) (lf 136904835915977) (lf 10201071640)) (node (lf 123705863938201) (lf 128106595147973) (lf 1859795) (lf 123157382692916))) (node (node (node (lf 73735) (lf 16913318012) (lf 73735) (lf 73735)) (lf 102816082649251) (lf 990910679573102740) (lf 3473717)) (node (lf 7748434236364146507923) (lf 12148162708) (lf 794719) (lf 3219847)) (node (lf 102814874558611) (lf 105015844126878) (lf 15906726059) (lf 102265050841116)) (node (lf 1351717) (lf 1794255) (lf 16980599019) (lf 16644489270))) (node (node (lf 110511187435657) (lf 7449485359) (lf 53332287234073) (lf 3260743)) (node (lf 117108525670547) (lf 3691421721) (lf 6778806307) (lf 10201653272)) (node (lf 990879889489084556) (lf 46734412161093) (lf 139104127639725) (lf 11274838056)) (node (lf 125906229436579) (lf 15906611405) (lf 140754468946140) (lf 13422362688))) (node (node (lf 9961593105864873607174) (lf 26941055115281) (lf 14698569883) (lf 3424599)) (node (lf 2080579607) (lf 1126004372998013082) (lf 1062977070778040484) (lf 1695879)) (node (lf 12819095703) (lf 8412670172895966150788) (lf 7449747505) (lf 109962706092076)) (node (lf 8412526040113757855876) (lf 6510223433) (lf 3293443) (lf 1884355)))) (node (node (node (node (lf 1089541) (lf 125358553464916) (lf 1089541) (lf 1089541)) (lf 1044931881915957412) (lf 12544200348022960848916) (lf 3178785)) (node (lf 14027071633) (lf 12550856883) (lf 139103322218709) (lf 3408241)) (node (lf 720660063086346376) (lf 68723570745373) (lf 136904835899561) (lf 10201194520)) (node (lf 1335331) (lf 128106595147913) (lf 141303956185305) (lf 138550545711156))) (node (node (lf 1237127) (lf 1417261) (lf 1540279456575832086) (lf 3506487)) (node (lf 46731190509587) (lf 1499191) (lf 122610177917086) (lf 3441021)) (node (lf 981871590655615122) (lf 4362592305) (lf 7315742821) (lf 13892812828)) (node (lf 55528357437477) (lf 1925339) (lf 16846119099) (lf 13087752250))) (node (node (lf 7379454313395251101828) (lf 11879702695) (lf 119311307448473) (lf 3490121)) (node (lf 117108525703317) (lf 4362510377) (lf 15772475619) (lf 11543830572)) (node (lf 2214846491) (lf 55531042086981) (lf 139104127393965) (lf 13892911144)) (node (lf 99517145063557) (lf 663631) (lf 8255299647) (lf 15033172032))) (node (node (lf 1433735) (lf 4362477609) (lf 53332555816989) (lf 3318163)) (node (lf 84022336846697872777953286) (lf 35738222026781) (lf 1071984270166999238) (lf 15301927012)) (node (lf 35736342732825) (lf 8486430125394151096454) (lf 1657385142991847472) (lf 15436447788)) (node (lf 100617059377319) (lf 123709085556881) (lf 3449251) (lf 13893173320)))) (node (node (node (node (lf 11074084997) (lf 125359358771296) (lf 11074084997) (lf 11074084997)) (lf 1044931881915941000) (lf 121510330785941) (lf 3195179)) (node (lf 1812127763) (lf 12550824083) (lf 139103322218653) (lf 3506545)) (node (lf 972865490711117960) (lf 4362592303) (lf 1117020815994978472) (lf 125354526933016)) (node (lf 11208532131) (lf 8560262138234951729288) (lf 16712007896) (lf 13087719478))) (node (node (lf 40134926016521) (lf 130303739125901) (lf 5973385289) (lf 3350935)) (node (lf 29139004465157) (lf 855784546461073558) (lf 12986944728738332016672) (lf 3359103)) (node (lf 51129505521685) (lf 565315) (lf 7315693645) (lf 15436316700)) (node (lf 55528357404677) (lf 5167947789) (lf 1711436586065559612) (lf 116560715481146))) (node (node (lf 42334217805837) (lf 12819226795) (lf 136904298930329) (lf 3375445)) (node (lf 99516339626117) (lf 1531963) (lf 13134568226422340206660) (lf 12214919222)) (node (lf 2080595991) (lf 125908377215173) (lf 1957999) (lf 15436415016)) (node (lf 125906229502117) (lf 1712335) (lf 210014908956734) (lf 16912449600))) (node (node (lf 927837191354318982) (lf 97318390276241) (lf 68725987057749) (lf 3473761)) (node (lf 100615985488019) (lf 68723570860085) (lf 1071983720075411622) (lf 2031751)) (node (lf 53330676293661) (lf 48933703852103) (lf 1007667) (lf 102266661453876)) (node (lf 127005875298467) (lf 696403) (lf 3227913) (lf 15436677192))))))
set_option maxRecDepth 524288 in
private def p2080779 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ad430446058d061812338c6830ce1195e34186568c331a7434d44698d8211a20cec6c10339161e35385868c131a942c344698ce611a2302c67508d1067630c819c80df181403745ef8c1201ba000c5ef000117c62f8800091df14b42b348dd8886256a45ac00911f9215e14b88dc84c30f9413043c3916a0f0a2b4c75710ad0afe2a7890083270d1c47740f7852e0afa04bc0970325010601880f6805f00bc020437380660dca1fdc3e511e10da61a2836880af00d402b4055806a01521efc3df07f5040601b8100820700dc08142078072081a102c0390409080e01c8202841300e4104440b8692102a1b3c34506cd0dae1a2836a86db0d141b6456787ca159a25bc3e50ad10f8e1f184b686f30d1c1bc4375868e0dd21bbc34706ed23e60a488f88bd317a4000496d808a085213cc5730af2158413c88888c77192c31d46398d8218e2458c095116125ae2c184e092d309fc03f484f8d82213a4b3c22b05d525962da82ea87a30f3c1e88246925f24bc2df4963852e16d411682ea92c304dc176495f896a12cc444495d881e104230bc61700dd256e25d837d0865061603781850c2f1814356861685df16942df42e985de16341744959895e1f021b7c34506dd25364a6836f0745103e2c0840f09c5255e1f283e109f9230616182c101fa23024aac1f70581254e2af85dc878b0f241e2839892a3034c08f494f807200ec27e48578ea2215c393494d868a0d1c1cc494b809a026a21bc3ff086d25261f7857891eb134427b404b809623d2152c585054a10524a3c1c5045609124a2c22b0359250e14482ff055125062d285de927f01940c681528cdf12bc25d45ff8d5217fa32ec4610a36014c1d145f781e205e421a84bd0bee19ba1d2c65d074924f62f2859c9277129421448af858a0b0c13188ae9273164c15949378562164c215493587fe10fc1a984151166137a499c4610a36014c1cf493188fe104a497c8e5082524b62de88750af124ae0f988869173137c346c8b90d1924a629e85bc8c0f181c037492781ba0aba492c0e1055d248e03482489243192419e49038aae240a48fc1fb0581247605182ae92371634156491986e213ea32dc65b074921de43b890a920f16bc2c484f7120e13ea48bc51b122b11842cf491386a6140c2724139815604e2488c4811215243e27185810829242e224890a921b0d4c44f490b86a61062484c45f0b39241e1328566920b07cc160490380d2092a09cc16b02712406116824891fb23cc0ed88fc91ff0a3c16248fd843613bc27883cb00420da2428c18b10a123ee270857b0b7919ae17582e90b6e05ac09b41ef8d8219aa0f3c1e7000e07ba47cc0a511ef11b409b48f583b6086a479c1db06ca13c2298c5310b2923c604a825b00fd23be1bc851306e9199e2d285bc8a4f0a2417f82a90cce16f2130c52d0ace099c13082ea8a47148c29384de91db0ffc21a48eb8b5a0b822bfc57f0bbd23a63ca81b91051239e132825b0439239635b86638d56198a0c9c1670325237646e807f11c704b419682ec91bb08a446e48e186be13b246fc40108f2105a32cc6590749237619582ea91b711542cf48d985ea1f2246bc28f055d23560e2821491a708ac17848d1852e0cb416148cf895e177a466c27d00fd0afe0fb832b057d232e28d85a09193163c21448c7860a0bcc3b448c5843a067c10f48c38a36167a460c1f700fd22fe18283090ef522f626884ec912b07ec10d469388be2252327c6930c9d22ee2d285470b79064e26281928c4b08ec31285bc91731a7435c48b783e60a6416248b5868a0d1c1cf48b38d1a1a7433248b184b222be0b4807e8c2b0f7c1f083a08bf717ec30a46258d721a7431248ad8af21394455c6970d131ad434448a9838e0ab2453c2930559229614988a383960ab2450c40708510f0e1d0839f07860dba2fbc5f70cf9227e1ff841490ef1304330c8770cc1227614a889b81920aba30fc6af0c3d17d634485f50d2e15e244cc2910559168623085a08fcb1f9400a489788b622562f185a09127118422b881a8d171aac34547b78f6e1b8c00a45998a16166235fc6bf067922462ed888f90da19e2446c295055d222e2c884f0911301bc1d286070d5e1962443c2c1058a05bc08048858b1e106c27848838b66220625285ce90ff142c2cd46818d061a0243ec59709d610aa43dc4590b3d21e625e86b38d6621de35a867a90eb210c34b487390da1a52438c29501a20aba42cc59105591afe42c86be90df12040bf84bc90db1b0435f486b81c60ad2434c28f0585219e2d9859490cb12bc25e46358d5618d2431c28f03f60b0427d84fd09ae099c2b34861886a217e362885d8d5619ba42dc4070b292166360864090af127424783b88c6317ec31846a38b0e16fc35186c10d61215606584090851214e24485be90a3064403f484f8d46161a328c0e10565182e32885f380de17cc305484d80ca01fa425c4850979212605882ae8ccf18b435b45f98bf2199a423c3ff0825211632188438d6a1aca420c4590b3918ce36086328bdb000403785e90d5e181a2f5c0010bda17aa41fc69d0d1919262fd8648907b1ad4330483b80020e942f586a90cb518b62fb862c8c571ad4315483983a20ab2256c7b90f861efc1a98410876b0ed400a447788ee12b425e483786be109a41ac2cb0f2920ce16582d30e11) (ReplayFast.packedGroup 6 0xf742b949cd899e27324e9c8130026002400886ac8da3201436847f58b6216bc38c80090fe927462d785b112e91abe357876a939f09c413b876a939b06c427049cb819a272606f87b68feb1c642d785b10fe9271606680df0d55270e1a4834b0b2927061f6847d097505760ad815d0bbd0c9e2d684b1064d0c960d884cf081e213a09cc5ad064a158c2ee4025804a1d8c3b081390e9a1e143a449a18eae27024adc55f09f1161e2c386c482731d2c4de87470eb21c144e589a102721c9c0bb89bd0e8e271c2ce843b0b361c143ac828f109227143a983ff0a0216b418d89c90eba0d4c20a865f0cd219944368649107e177419e856d1202139209cc28f0eae04e415788a512b6270a4e2c59d0876116c3ad81811389272e3a585e30e9a1d6c0c0844b13892726285875e938f0a3c17a82f7130a0abc3a28727004e03344528672938b0a3c1ff899d095e1b243388681086a12f40768481058a1c9c4c282af033e009c4e1c0cd0ce526f64de87049383002400980110ce526f616c874c804b00944de8724937f26342bb49bd85ba1f7a4ddc45b12f926e614782f505ee2614157877b0e8607740e580cd0d5926de14782c5123a221a4dac4af0bb525262848948804b00944da45378a6e13342704327864e177a4dac7dd05ba1c8a4d9c357111126c603c8071050526be439857492f3099c2b3460d8b5e152c2e84025804a1832368c0090da1183638d82dd0fa900964bc802505b618324d6c50f0f8925ce3e98972935713fc40647e780121f9a314c62903de21b442787db0866176c26589a986e2157c27b49a78a161f124d1c31f064217ba4c5c665107e138a012c02512f2262c4d18780934b143c3c949a393161e6c4d0c6af0273166c14785d30b9e261415785af0b6213a4013855b03d20f4c007819f01ce0b1409c814e933f15442a58974933b16b418d88ce92eb1e2c4ba499b836e13824ccc2c1058a05bc4cbc0a3020126563d2801300120044353402592f21834012899385ba1eca4c8c19f040900964bc860d13161e6c3c085ad004a1f6a4c6c6810d3d009614787e1004a233c18c8869058207fc4c282af004e028c35240258fc212bc1ff828f08961b0c364883d0ce223b407682c3058a098c19781ff02da2634398814f130a0abc012898f819a1a924c6c44b01761204209498b85ba18324c4c2630409261e268850b09dd0e361c684ec930b0a3c15641df83be0ab2307c4f709f609942b3460d8c1e18324c1c0b9018a20ea4c0c5db10be10ca4bfc2710a820fbc456464f88e611f41d2460f85ae1c3a306c70b0e1218342ce828f0c9e1c7422d871507fe10ec307871f10fe1c82307c3530c1e2404489868f0bf2212420a464f8b36167425c84650a1e1c82307c5350ba51836385828f0e1a178c387871d0b5a0c6c1ff843d095e177c36586c90d8e18ec33886810c3223b421980ed05860b14131832f02aa09dc18d85ad0e160a3c38b86cd0e4207fc4bf80410c1e183432783410a120fbc25f85770306158c2f7497f813a0a3404f86ab05c60bd415681dd0e0d25f6287859e8c9b17bc3268340921f141c1a9890e8fd700243f5497b8a1e13e23f1c0090fc523c6408895b11e125e63c282d50e1d09be137805b047525de201841292eb004c00880090d3925ce009801100121a92357c5cf0b62174c2ab854f0fa6256c00986ae8fdf1ef43f749718a82244a3f7c95b0fdd25be14a80cd055d089600086230449256e2e785d30b5e16c42ab8008920306bc15648fd8b5a233a478c5cf0ba616bc2d885570fc51fd600980110d551fce4ac84bc8fdf173c2e985af0b62155c3f5c01300221eda3f3c013002219da368c0130da11f96265884e8fc7004c00886a88fc3178c3eb47cd8a1e1f6a3cfc43d0e391e1616882d30e0914a629488888edb142c26884f109de1d461e583688bdb1d543a785ec8e67019412247138b1610a237bc297038a07cc16282c101fa0cac03f804d04fe085207cc0cb01f603e408b80f7009a01fa379c22b12ca004a378c3f901351bbe14f829d076508fe11f823d00591bb61e783cb085911b6096832d05d104ce29e875c81f30a7c20480f9026602ba09ac46d0b6e04d4374c29d05e11b5e2c5842a826b16dc1d98135053e0bc209ac13507651b46008869a8d8312bc4a046b58fa608b400487d3045608b4357c0110d49149e2d38526802b1bcc00a46ad8e021ab2355c6cf0d551aa637f86a88d4f1b7c35346a58dce1a9234ec6db0d391a6e37887e48d071bec34d46778da21a0a33ac6f70ced19ce36a86748cb31b5c339463f8dda19620c9c3e103250ee637783b8868f00ec1a343d984ce23ba1bcc3e106f10dd61f0837486ef0f841bb43738dde18fa1a0c3d906820dca1dcc6e90771004e00983b8801300241dc401180220ee200ac7e700291ab63fa80148d571c4c00a46a98fe60052353c79f00291a963e680148d3b1e1400a469b8fde0052341c733002919de3f580148ceb1d4400a46738eda005232cc7e1002918fe3f1801487670ecc00a4347868e00521a4c34900290ea61d48014868b0d1400a434b869600522f8c63f0be1184e31f86128c2318fc30840018cee0002301c6770c051836354860c8c9b1aa4326464b8d5e19622f4c6af0bd101be356806e8c3b192c30e46278c96189a2c3c6ab0b0d195635586548c13)) (q (ReplayFast.packedGroup 6 0x167c43987b900d61f243718375139217c403587c90b0a199c35b868b0a0216943e285110e9609dc43a892d0abe0e1427284df0c02132c4ed487393761f12337c06b0c6f12e42f24635890a0bba300c1af03721dfc51689f685930a640ff82c88a430fbc25f441b90da254a1fac5e110e6287207ac6370c6a19c43628a3c80d701ac3e2406d85820b1418c80ed10c21782035c7b300d61ee4287859f08c21c3416e82d305b226dc3a587990efe0e5414781fb043a0b04162825902de0cba035c06b0cde1ecc51a87c10f7a1b843da87bb06f60fbc07a843b0b2e2704483841b0f86140c4db870d08b225643df83ff04d6182c03684f70c1e157c29083f5111216ac239889080db1ecc33780f50b2e0dec4e089b70e1a1ef4483841b0f8618043b4859109ae01b43bf82cb05ae1e643a581fb09fa25e416049b785b227fc3bf441b89a219bc2cb87b309f613dc307852d136e261c276845906ca067c20d870d0f6e1654169829b0f311806281860093ff1ef416e82d30e96218c3cc49c18dc60dd24dbc4d1075a152c330c987147613b2300c7b304e610ec51a87c107de15042bc86970d321a7c34486810c021efc4898353037a27b43bf460188761f0422c870d12b2060425f40f58f6628d43e0859f0a02142c28887c30e960b7416b82d10e1a1dfc3cc828f00da1da40db897f06a61efc077c0dd11ad01be037860100c101b615681dd114a226c3db406b8cde1ecc51a87c100da01ac25886610cf219fc0f7886d0c321f1407783ef01ea167c280850b0a221f0c3a5827705ba0b5c16885790e1a1dfc3cc8541051e261415787690396009c51740f589621ecc19085e10f8a157c21d8597149210ec1bd84b10f660c842f087c50abe233c2be81550dc60dd421a84f701da03d42c8879904020cbc16140ef8f8a1ee4287859f087603ba330c7b3146a19843e081750962167c3e2850f0f720fbc22184be8cc31ecc51a87c102ea12c4371843b097e0fbc3dc84610e1a0b7416982d90e961e643bf87c503f626da135c31f0ac609ac4ff85e08c1711f41a789c10683198420840ef8f7211543df84610e1a1b843dd8a4711da0d04077860a948716a45214a498dc613f41b88375148f11543df8a4587fe10ca4dfc1fb0f890fd61fa818304f626fc25f4a438b562222520c0d5055d28fe26b8594947b10d42be88ce930711cc23e8982947700ac1b4466f8cde1d2c513c7c5144314442cd4a1d87de14242bb47ef87de1fba505ca270f851fce16887988fdf1124260466f8cde14042cd47eb907a104a337c7ef0e1a21043df859d07fe28d43e084610f720fbc21d859b0fd614d42e9866f08e219ec41e87c50a1612b2337c5d308e219ba3f7c7b3146a1f040c087eb0a6a28742e98a210f7e11c4397844b14161fca3f5c59b0f6609dc51a87c1147a1da44c9870d0b3a210423087bf0f72288c1f7872f0af21fbc34b87eb08e228ea51ec9ad0f721ecc13b8a350f820fbc2bc86970d1217c40db89130f7e0b74420870c946314443e24a218f7a174c2e68493094e28c243bc0bb02f2120443b47eb8fd6173c2e985b114411fae3de8493094e28843f585af0b9928ee41e8a368cdb20f43364a398bc6167251aca350bc6166a51ac7b30bc628d43e24a3787fe10343dc843f095928d6288859d0e96117c16e870c946714542764a318b5e1faa517c0c90f6d28b606880e30f6d288e24083ef089205fc5114a1d8b9a174c2d78a1c94570a4c4954a298352167c10b821b08aa024402a4a1d8f7a124450e4a2790fe1f12512c4970bc6173a511c4c1131a15e20f0c1cd03c20ed2510c7bd0a9615443f54a1b856224dc14a82931435287e26884fa943b12843f54a1b86ca0d1250cc30905f21dfa2c2c2f90b09285e0b889208c8b0cf42bc86190c8921161398543067a21142de49b993720bcc3cb4a158f660c0c17f83010e6227be4f7876a934325d416b89a0942309745084967853a259a509c29f025e0bb2508c1a70465283e0e88898941b07444c24a0b890202ec33d883d13e1266e213842900520daa36bc6d707921c4a29dc53b1335272e14c829b0689272629e85f09353176c4d3c8730ae521d6333861390ea15d22f8c9a70f851616184830d061e1dfc3b4872f139207740e587b7139622322a2c83f0d7216f229cc5bd10ea15ca207c1ef10da10cc4d485da864b112423f85bf0d6e1a2c33186b106a6141c485861308f210442a285390b0a100c20783a5064a06ec2f849e9817612244f489e0941313ec27b8a0784ca080a309c3530a0e149626f8581082104a6171809f05c20b8c29281290c260e9223cc40108f2279c2df4a058a8609c44964a038a2a280622d859e8ea3261c3a884f093ff21cc2bb4891912212ea4fec72912de19624fdc72d01be1a9a44fc441113d27e606682b293ef0a3c15849f585aa0b743cd49f3852a0a4c35449f18882211a4f7c28f130a0abc01381cb131d26964d2878693db198c34584e509be06bc2c082b513d702c420a49e98d6e198c20c49e78d6e198c20849e58e7e033434149e3880610524cdc4cd133505960ac8165097927862d3830310a5277e26684de8cb7196c26785ea93bb13640ff84f893930ab415a8295052627224edc1ff09fd276614a86aa85ff0be417f878082bf057c17149d78e76033406f801493ab0a5435343d787ae) (q (ReplayFast.packedGroup 6 0x169435b867d0d8a16ec25d856b1369247644c85848bef146c2fb859f08b61fac48e87d50fae26144f281c703ae05e4352896f0e61263e1ff8a7c8bef17dc2dc851b14c522a614988a88cdb037c33645f7923a146c3cd87eb0b36230c52d87d508b629c44c784af0bee1cc415682b512de0a4c06f86a48bef0ffc2fb4a7790721dea48ec2d314ee247253fc53d10e924763f587a7123a2062455c8ab09c10e761bc839c94fb02ec244892e94ef0b4c53b88c308b61ea453cc969104129de0c08a7913cb0a3c4c282af038e075c53b891d13c929ee33a80cd0e7929de257844114ed29e6257818108820b4c53b8a72944f16cc5134a738e5a25bc2c382930d4e27ec336c1d70569161e396896f055a0abc0e389fa821716b44ce828b0b0d042625783ff14e6042c084866d126129de24081068a5309442944a75861a22ea539c44508fe041e25e86790cf607bc41e88ed020e27c21cac7db04e61dda022c51b0b3e07ec10e839509fa02b4022466d8cda23b24c7ca7107fe075c0e3879b0d4a12bc14a898f0bee1cc2538c7e11049087e169821e94df0a5418b82af019a1cc2536c67903de23b2535c2d90fa9263e52b81c703ae263c1574a698fd61c6a462c1fb0e4117c62f884bc8413231410442b9895e07bc43688ed0572233a2b8ca210e4114e62d284af0ae226d42b7856d0a7115c636186c910861a042dd85710975299e24087f294cb1e4c16c87da94c7167c2cd845b0bc9298614a86a494bf1e2c16c87d294af295c52c879a94af0b6452b45f7890217da52ec28b06460aea52dc7d508821c3a3cfc79f0882111440a479f8f3e1c6a52cc781059e1c3a52bc8330ef9087e139876682d7146c029821e820305ac080411d853207fc162401d8232007408e496b8d1625ac15449bd937a295616b8a5385b61c3a528ca4f0e9a0b2c3a44a4f85ae2936166879a94971d6421e875a94931d4c16b87ce871b134427d84f907b20e341ba4a4787f20e8a51dc48913e128de14c8346946b0f8c2634005800a003c0f54a31842e024410d4a2d807628b4443821b043a0014007827f03d928be2a1852692d307ec288859f12d2253c51882c1058e164414c803709f60d1c1ba8a2d08c2086c10e88e7145e0402518c5110b3e253c0fd82670dc613ec01d8375145a118410d821d1462221a4a7c1fb0a221acc27c894f06ea1644230888692d32474288859f03f6255c002800b001e0a6c16282c102de28d435984f9145a134410d821d03da09644b44a3583f602b23ddc17f095e0c3c2d284850f750c5618a83070fbd02b614d82c104ce0b1405686e30a6314c42b34a3185320a5c1a38601145f074c038828083b713440ed81c9068e13ea022c03503f614444ab86b309f616242c884d9058a0b044e1816f04ce011403f491d923a07ec14782c5006e14442cf8887122a04541ba889509f6075c0e38589138528b61ca8374923b0a3c0fd891d0589289e14882ec8fcf1cdc3f34a0b8ba617442cb890686830d0425d49ff8b4a14f428187bf0ac2158c2de840f0d620fac1f9886d12be177a4edc5110b3d274e408854b0aa21f8a4e4c5b30b6e274a4e0c25f04c606b2453c1cf114d26fe20a89b78b02137a4d7c3ef0975196e266865a8f8f03f408e4167823e059c08d415b83721392043c06b0f8d02160438085097d01ae0ad879900d60b4c3d949ad8a7a199a4a9c181089611fc25e47f38bbe223c25e47bf935e17723dcc0d7085d01ae03587b9135a1c3403589150f7101ae38687f30e9601ac4db46b98a2e167a035c06b0f9210ec22f84590f7e1ae44a949b79462167a4c9c5e510811fce3d9815b0fe525e6285859e895b06bc4fb415b92f21d2c0ad89930e19056e0ad859d087601ac3e4884108c2117c3df87b90f820ffc2568a0a92f3056c51349598a2e166a256c3530a060dec29e84dd081a11fc25686650cc620fc35b84df0af616ea439c68b10e521e6058811e90e71adc333484b863e0c8444447eb8a36236a3e1c5630ac222223ddc8790b7d1ed627d84fd0dc7135c2b346e1803a009c10d415b82b61eca2e1c1791095056e0ad870d05b21dfc14785c30dc20b122e1c15b0e1a0b743a582d90efe170c370c15b0e1a0b744df874a8b87056c38685c3051e1b8c44382c101fe18043e286b38a2213f2300c267065d170e147806b0f921614371837906ea064c0fd89bb11860e54160821d04361f0422a831904d207440c087bf067a1da42a1847f0c86210c2e145f18fd619ea207c53d0a0624b2164c6b30b85056e3e2815b0f66117c2cf88730f72140403587c90b4a16142f886e10f6a1eec28585110f861d2c29e82770cce21d449686b10d6e158c2b083f307d607bc436868b12be250418c832111121014219843506fa03b423c84e5059218043df415b8be201ac3e487c102b611842cb84590f721efc23f83ff12b216941f784bb0cf219ec41e87c5146e1344207495387fe1f0423f89590b4a16fc35886b70d7607bc331866f8d022374208415b8b3e14042f8806b0f921f14287850b0a221ee43e1874b0a7a19bc0ad86b98b0a1eca29cc5bb0d6612ea0adc7c107de01ac3e486e10f6a1eec2de8539125a1ac435c86bb049e21b430c868112b2233c29084bb02b6120c23a82788cdf01ac2d287c88be319bc3e088730f7217c421f87be8be31ecc33787c10876) (ReplayFast.packedGroup 6 0x211207cc00b01f1193600688b487af003437b416388fe16942df86b110da26d421e81ef07fe12bc21986b70cc6104435d868111ba233c12a88ed02c60f7401884bd0976022c326427987ae09e24e4c1a5145125fe284897e8dbf0cfc36f42b9887a0ae23e1c3dd0f85182e224860a92bf0f6c4af42bb8b1e0aea45ac00f145517b636985ec8de70a7437948af898222ba025c04b1169076e28681da812b003404a452584fe1492059c105016527162c28a1493730be44dc49a981aa27123f1c8110fc5064e2da89c8807700ec0c9437980760de21bbc03b06ed1bc603286f0934f069c102496d8be6193a24ac0d903ae0ac2245c22d05e1025e029811f0742025c08d4483891612540094107820e120c23a495b85361aa21bac6ff06ea24ae416891983f6087a445c53109fd221e14b82c090ef269c2f0452583a625b2241c2d90fb911d6083879480971464025421f8a1a287a083c525020e087a10bc5a50a7a120c23a87c31351041e083837b042e041453286330a2207ec27d84fd0b2202b4435c4c1110d198626884f70c1e0eb429686608ea313ec319c03b06e901565188055043514962928107042e041431987468d9f0a5c0fb832b058118ce36d837b06ea1e4c28881fb09fa13ec0568591110d161e2d985d08a4b0b74243c2db0f0111e634786810a410e3626c834a8577109c214802901460d2a145c4af0a41041e083821f0e8e0b743c0421f820a26f2083c105008a041a10bc105106502ce0598a21125502ce419821f0166253c28b81d7056a0ab4014888a816720cc10f81d7008a085c367892b0a22167c21d80b30502178c48283ef051621dc4358644851719b44ad40b38a22167c10b847900d616b428185b913ca14f41c685e50d621adc22880b30c661a2c32283750f360d4c07883230516137c15d84cb03e213ea23cc1d711310e364f28928843f20cc0228217043e121c14085e508f2253c1c6806b11521a94292859f0a2224aa292c43b08a219141a989e912de256a1c6c479129e0a044198045042e161c507876b052214f42818a6f11761adc345838d035e244c49586450a2214921c6c2b1071a03444ad8645089a246223cc833008a145c0ec84790a4b11442cf447988f224aa243c0451066087c292876b090e161e45486a4890f011410b87e11066121c4a78541052a0abc156896f10e202c40d7895b0c8a244445989128a4b22945308838890f20cc14a80450bc6145c0ec82b10b3e0e760688464843f085c1698587090e24141ce894f0a06149410f87670a8227e445486a68a4b22944ea8838890f085c2f18281123a02cc4a7839d8a2e0b4c1ce447989a21d42059c5a505a61e7436e87a30a0614f433386b70f5a198c34585110b3e10ec228864512260d4c4df801b08f2277c26f85250166133c243883a8b0f0b4c0d781c703b20744353894f043e1d9c14a85030a82161c4fc89050bc60a0445d86b70f5a1a2c28889130b3e114432249f985a629cc51188710c8927960eb866d12b60c0c156829100d5256e39682d30e610256007809487e30fc425f45878616161a36fc35106aa20ea367c6e70dbe0b4c36749558fa61c6416987a482df0b140b782c09067295c419494f8fb20b4c3d549398e7a037c53d492b8fb60b4c3d649198d16198c1a980bb137d24163d482d30fad19163d382d30fa917062058594889f06041f786448593113c1f782c88a4b170435b86630d16149244bc50306a6198c34589bf054e244a3dac409127218a60e381d7069117de215842907920daa260c03700720b121cec2b511520ab42c8829509e200a4353438d852a27e2164c179090a0b2426042818f620b4c3ef42178f9e0b4c3d04109842e28c414041078f9e0b643c340ff842e007c10e4095853224aa028c299120901164f285f714ae279408485f70a3603fc2d28797112e1e3c22284af0db616b403585a3052e1fac2cf878d0f020604083847109021cac2e88261071a01440228099012a02340a9814f014a03a44a7802907390e3614b878b0db6215c022828104b22552084ca5913ca03fc2d6806b05b2168c2fb851b052e297c373859f02120cb4195807f14ca07ec3da838d1459042614b82c301560bb207fc9e50bee295c07f85f713ca28043f58a690896146c2cf83ff095e1e040c086db008a297c083847109021cac532851b03f624642af894f05360b0416288b10156028c0a640ff8bee279450087eb14d2112c52f851b05b21b9c2cf84af07fe03fc035829702121f6c0fd89190582157c196832b09fa28b403f410987fe12bc225810881ff1fac53483ff095e0b64225851b01fe1f64084ca6503f613444ad891881ff1fac534804507fe0b6437380bd0896297c28d86290ed609f413f807f02120a6c07f87db14d707ec1624629851212bc17d81bd0c520aa2084c2d90fd629a4225851b0b3e12bc1ff87db03f6253c2af8918808b0114532410188960422055c0ab020129a6535878c9403296428d8a0114f129664f285f714ad27964f2898192d21c8248cc06d1302164448c49e58bee20ce385883314b117de2fb851b13ca1c9444b871d095e276405888a9138a1c0c3f5871b0f3e1c3c1ff85f182fe12042f849e58bee279438e8a5b88b6230a4f2c5f714d20ffc21e856b0cc624c405889d9856a0abc0e381d713b115ae21e847f095e)))) (q (q (ReplayFast.packedGroup 6 0x1bbc1218a59035e23341b68147150e0b5c3ec41518612058a0a3c133028d053e115800d09b207fc00386ef04862964466851f0ea1051e3ae87590e9a1d4c18488731225026e04d8147053a08ac26c81ff035a072c23680ab0486003400386ef001e102c2ca825306560b9c03f8151031a03a20a3c22b001a001c37783d1028e248a04dc22b0486091c0ff84d906da16e4055800d000e1bbc04d83d10952004c2da852d10ae277427f814f072e1bc20a7c8cd001a001c377822b04862964123809b07a2004c29689dd09b207fc514851e81370034003822b053a13640ff81ad0396090c123846d0156003c0a7815301d2094c19582e700fe09844ee84ff058a043c31983930135094e0ff82c0849f094c127820c89530f4425448ef86da06940e58a87149e16e414e8a63058218cc19588ef09fd298e2878a62950f090c1b68a87045606941238269151a2a145144a8d8a0a14f42da89630a660c642af85a50f7d28a651489dc909b08ac1218247001a001c377884d0de52a2e42682ea950f072c527ca4f0f020b443be4a2989fe143c319488b88be131a1b6c243001a001c377836d14d208ac44582450396251c3b1879705ae1f7a445c007001a1bbc115824306da29a414e824111161d8c20e812d05d20bc4458819312cf0f3c0a7488b8fbe0b5c3cb829d05590db6514882f048608ac1248a291062003400386ef0156091c0d2819f053a003c1b687338a1e13e412d840b0b2a16d42b3436d848608ac12481c5048e06940cf836d01320a0c12d8a7c86db28a4121822b049207143b181cb0f2e003400386ef14b202ac40e880305b61c941b68247034a067c14e888b07aa004c37981930dd214cc458816d0abe21340a982c507c604441ff843f098e1ccc036488b9452090c1158249038a1d8c0e58797001a001c37782db0e4a20c412381a5033e222c4b386f30b6a12742f28a8509fe288c2ce4a8584b6159a445c2430456092400680070dde02ac12381a5033e0a740078259081618cc4454a298456003412185b304920a740d280ab000e1bbc00785c08e6712bc4124651859a1eba1e6c7af05a21f72055c29d015619443ca83cd119a1ccc05582d70fb9090e00680070dde01a412186f2919b07d44a2473381561d8220ec00d128e09fc46643d9905214f441843cd905a02ae055800d053a194411584551452162c175858f04861fac20e819f05e205b41e6824707b2236c1bd87db0ebe0b5c4d243d98a1e0f6427c44a390da1b02210c39309f20de21e6c455116209641e6439b87460e6c2878378883b02ac22a8a290b1e0a74115858b05d6090c178816d001a09144e088b1079b01fc048809911b6143c1bc839b084210740a940ab84560a7400680ab08a20f342c7858b05d60bc4121816d094607144a3827f138201fa251c00d000e1bbc115829d015611441e6858b05d6090c52c858f09321ccc2514a59839a29641244733853a08ac17582f102da00341f1873311620964263809900fd1cce115829d048e09140cf8a828947114454240ab853a08ac00680070dde02ac06b8459079a163c2c582eb05e2090c0b684a30e66091c1228a59033e2a1a544c2770e8d2a1e22c8a83150b14742cf473382da22c412c807f0122047a251c243128e0f5c42640ab89460a74328822b05d202ac3994a6f87de103a399c2c31065128e121822b14de09240cf8733001a22c4251816d04b20a74007886b066129be399800d048622c4251816d04b201fc13f82e714de001c3778a59150a1794543851d0b352a1e14e84d903fe2a0a23ac4750e112a1614e865110652a0652f85030eb9128e115800d000e1bbc0a786e90946004a52cc54d14b129863ad87a905a21f5a399c243053a08ac00680070dde29843998247048a13a40cf81a50a3a2a0400984a307962a14039807115060a742c5842d0662265c1624a8595060b9c0a7816903292a0e1308a7c950314b453ec63309fd090e115800d000e1bbc14e806900ca004c26d86e90b6a05b442b83311382099c12185328e6708ac00680070dde0a740e289470e6601a400984db0dd227040b6807e94c32984537c00d000e1bbc2d984a50ba229a62ab854f002529862f2859a8ca3072c3284a598aaa004a514c00d000e1bbc14e83cd1452004c26d85b50b2928ae46787a8909b096419846d7853a270419843cd8456003400386ef053a1b5c1e681cd09aa2704515836300261534374824902da2132515c4d5039a109c27984a30a9a004a1e6c6d70456003400386ef0bee0f3421384a30292248e3748012879b08ac14e800d000e0dac1e583c9079a248c12381a51162053c17385948daf08ac00680070dde259c37986d70946035c07084270796248c0e28a2b14b226f43a34a5f8a0a14243fe4a5985ba295e16b8708945b14f42724a2b937a1e02514c35b0946109a511c4610c65287e2e683cf0b9d234e14882ae8ddf04c42db86ef11a5285622a88368aeb1a642ba4a0186a621124fdc2b5055a0a4c4fd49f9895e1fca4f4c547036e18924eac29313a909562ef82550bb51ba62da86e892cb14bc4b2406380c6054a4f2c31d0f5524be24483ff087e24ba30bc16f058206b412f832e830f185c0c349c9833e1ab24bfc1cb03ba1ab24a2c29d09b207144a24219811e086246ec58f09d922d600389c8908b06dc4bf46f7861a) (ReplayFast.packedGroup 6 0x111407880f48327144443d40f58fa620341d787a5063a03a41f083e50d6607c407a819314ba1ef207ac4af01e90656074851b08c20652141c0e9144220320c9c7a503860e9c0c9881301d201f403d87d306620b2c3c58a0f083a0a0c2e8434f869e104220ec29101d20ec41d38a0f055a07642ad439783ae0fb20e1c0e910220e5c2dc841c8003000430d81c281d303a43ab441d901a1444510859f0bca117c4aa43d18bca25621d7c0e90eae07ec2888956872f03a43ab83e107ca20340fd86b3102103a607488108727150c2de438f895e23b2122c3fd086903a607483970f15081606e845910f6286c43e81cf03c6080e204834881d31f4c105820301d20e4a101c7d3071e0ebc1d883a7040a204c2f1880704060a3c4c282af048a02c406880c9019a20143cf87e706df0ffc25785f0840720343e9820b07c201f41f288a5040613fc2c882ad055e091406483d0840b1f4c1c983af07620e9c14789850b4a0dbc157824501a2032406688050e321f9c220898e81d30a3c03e898511ae009c20e8109114e0814074441d87c20f940f4819f034a26aa1f6c0d905690f56287899087a7035446b43d185ba1c621d5c19f10d50e3e1c7871905ba1f4a1c7c38f1212201a1c9c2d10f490e3e1c787a505aa1c641c983ab108220121d5c39707561e2a1e3c3530a7a10441ddc8e50b750eae1ff83ef08860ebc1d883a7095e2034084880914020d4c3b88341090222743f38245073b035415a438f8b360e741c787f6873b12bc1cb878b0b3614042ce880d021220241d583ef06f610ec25c83af07620e9c38c8465073a09243b887e704e215040bc8579131a14821d5c80d021220241f784af0b3a10ec14783af07620e9c420880507fe0d4c1a0848114821f9a1cec98511ae091444e839c872f0b5c3e9419d899e06721c9c7f70b420e3e287880c8213142c084436f875e0ec41d3830f123a1f9c4b7824486770cec19987f2856703ec1624283852201f403d83b105d60bb411988f903420aca13ac291148109860c185f28493038446b4245839607741b942318612199a10cc27506790656029861482130f841f288f481d30b140518372815702ac3ed8245015601be2d9829d00de1744253880d0212136c118853301d20baa037c5b3032a203403741ab839207142ad41958bc6127c2e740e984ce12da037c29d0b6603a408484db0b2a0edc007840b01d204242a5829d0b66136c2ca83b70a6a026c454806f0fd6209c3bb8793072a20843ff81bd07da140c1a888ac81d3026c2d988a9053a0eac1dd8a1f094e178c2e885350aa20f4c1e583c700de16540d481a503560bac178812d01d2109c2cb8459116903a60748249104d03a60068007001e146c32e80e902a60654458821880df22a409d800f00de1fac205406f87fa01ba124c7770f260e5440c88210ffe06f4489822f8a060fbc2fa406f904e202c37c87770f260e5441087ff060a06f4257850307de110c2bc826b0d2a1a8434b869f03de189c3448681086a08ec272852102b20d540c1806e8213026c2d9829d002604c424982f10ba2069c11781090ab50916055882e8213072428b8108815713640fa851109f613e44ab829d001e09142d9859f0b2a288c43582610155091e46d8632848b07d426c851109f6081c115859e848705bc367807e8457116c31942078bca28820a7c9130a061a2c34c83ef0ae502ae26c829d0b16174423584a7002608c437485330aca0bac096833081370a740d688cd029e026c45187468137081c0d6814f045602ac121809b0f01090e14e88a284570a0c0d64207853a228c0d6814f0f2906b6121822b035a11b420e820703962612103c75f06b21f6a0d6c247001a08ac12181ad040e0914458836f038a1074124812d12cd0dbe0d6875e848b251c3af4207835a08ac12182e9025a10743af41ad841608ac121829d149e072c12289b1040e06b42c48a8a840f095c1034247801a001c377822b0486004c37984db0b6a0dbc123853304b212dc1b7822b001a001c37780130dd204b4048884c86df0a74115800d000e1bbc00984db071e072c0d686f30dd204b41b786d703fe1f6a1c7c36f0f02053c3ed436f801a001c3778013048608ac374812d083a1bcc26d836f0ebe02440a7874703961b5a1b7c00d000e1bbc009824304561ba4096841d0de6136c14e809b06de06b44e08207130a0d621b7c09b03960d6616b8792848314140dd83591459026e11582430506053c0488241048a072c04d87948483003c09d824105a227ec3be4283829e003400386ef0456090c52c829d11461e420a7c091119a29420a3c62f0c5a20fc35b88fa8157090c1158249033e2a1a04dc19f11dd024646684d90156003400386ef053a003c0ff809b028e024439987608123053c0a3822b001a026c05580070dde090c52c84d903fe23341b6838f102e1f64414897b02a2096c542881f05060eb422d809101320dbc1cd438f86da02ac00680070dde08ac121829d09b207fc0d6809b04822a1c0a7814704d22a340098a8513ba13fc1c7839307aa127440d87dd02a2208a0a7c22b001a001c377824314b20a7426c81ff035a072c46687910e8e23bc3ca41478456003414e84d903fe06b40e588cd000e1bbc1218a59029e051c3c888ef0e8d051e0a7822b001a026c14e84d903fe06b412080ab000e)) (q (ReplayFast.packedGroup 6 0x23fc0ff861b8a720aba231c07d02ae0a3c231860f924e206a2f3c6bf1339156e0388169022e007c02b45398192036435444a387a601f2231c40d08c5055e1e984591446118421d881302ae1f5c3ea87cf0e621f64257845787fe12041a983ef0681055e1e9828f02ae0abc06480d9022200540ff88fe82af1164230828f0876055c3fc8735095e0ffc42485f082af1184511845910260a3c21d81570eb2205c39c84af14be09dc1f7817f0a4219fc30c85790a821dcc15681dd0396235c064869a82af0a3c0ab82ae842f12bc47e885f11d9055e14784c10876032406c811111fe21a40ff8319138619dc2d18481095e09e4467408d8d1a139203ec43b02ae07ec0ac879510461f7404684570c662004257821f00fa1d040bf85210cf207bc436899d010e0a5c07482c101da0c6451e407d81ae20a441184af0fba1bf43f8880f0bce0fbc281807d0ab61694207853d04f614e411882170d620c84251455b906204ec20680f5110223c42e9858b0b5e1bb42ad408d82b2208c21d808d0e8212bc406408d82b2206c41181fb08c6014c289821d02b20ffc25786ff03f610ec2d4837108662174362856b133a20c4043829700f603a4397806d011a04442af815309f2135c30d45a989f613f426b8a8482b307ec51185110dc5055e21d881108c2288c22c81570b521e3c3c0878d0e5612bc1ff817f090212f433c81ef10da23b44ce80ed0efe0a5c16183190d8205622d4c15708b2118421d85a90fae1f543e78731095e0ffc06184810826198c33e89ae8b5316a416b875a8be7169449745a98876116416b85778eb21c9c19ac4af10110b9e0b1875882af055c0c1c78f0eb60b5c3eb415788b2288c230843b02ae1e043c3878d095e0ffc0ac816308fe286413c82970d820c6419a82c3097a03b453641598f1a1e1c3a3843b0f2e2a2440983ef0a121e441a98a0106821d9423884db0a6a155c2a7857913a21a5c2e786890b2e137c265860e82af116451184610876055c3a687d507fe05643ef85a508fe060a13cc3ff0d861b2441e86710cdd060e3e787d510260f1c3ec41598faa0ffc25787cf0dca1f2c21d83ef0a12182c40987d903720d4c1a0847108e6136c29a814f1226158c343868f0d1607bc340869911da14840ac827882af1164511846108760b5c3ac813102a21d8a098c75907fe12bc3a986d30e9e1d541f7844104d604c403585ad05120bcc18d899d0d961b0c364863b0c121a0417082e30a56148425d8157030625b2098c4af07de09ac3ac83ff0c161b4c3a78755052e16cc26088e300ca1d14098830504e60c64195807f01020b9c19e81750be6290c46786c90d8e1a0430c84bb0aee158432744418a02198454042e7895e1904323886d0d02233c2f085210b5216ac2b184a6825b04b414b84c1088201fc173820105811cbe08987d2894f05d444440658b660a5c04d844100ca031c397406580ca063404d85b3127e052c24984a7025e102c4e187b9001104c62d9829714260bb416082eb0262201450848138a161982408c7950fba0b5c3b0480d8f2a206c404c3ff0f49201e2f38882900b102c3dc47f7825e052a3f3c153005a129c1b347d3831a11b20afc1c703ae1aa2094c15f02511f2615881d70bed1ef60fd828f09b2071c30b478b91520abc3c582ac8f7316bc51f471989b21c62306c00f0c191ede06880e313851e9606185f08f17009c35447718aca094c3544757804217da3a8c0b10a8224d200ec6ff058a0b1c00e85648e6f149413f88d50d510d8602882c10d52164c370836108551cce25287b88e5f034c4e1471983fe13ea379c43d08861fe2378c043023d013e027807e8c27184c2de46ef84ee287200ec047003a046c25b802704290dde288851b06ed1b8e27d84fd0b220b0413386e28dd3031c35246d7912e1ada34ac7db060e0c14179873f0eee01ac0c685b3088119763a687d514e21f3c3ec8a010ed513e627f803b09f10bfe150865d05fe0c243d9465d8cba1f7a17ec2fd060e0bcc397465d85e61f22317c2f30f6d18b624984a713290bf63d982fd0e61186e24984a70fc50ee62c881fb09f603fc1dc461583ee01fa1dcc29b146d079600481e486c70d941b183b90022004c1a2460d83fe21aa2fac361085d159614c895a8a970bcc3a54243806e00e4163407b80f6090a04dc07b013506b603d81ac812301ec048451f80f629a2241c07b09050db603d836c89b701ec505400980f60022008c07b002103e603d80f887af01ec1eb401380f6004a25bc07b116112a603d88c0893f01ec483446d80f622ba235c07b10a1110603d8856883b01ec431407f80f601fa1f2c82f06121f6a1f0c8bf0fbe0c4c3b543bd862a1d0c18487308763109c0148428875f124425087e2874f20fc26f437389a2183430742838126026410e423f8a22142c3ae41c38ebe1fac3ff41958ebe1ae4413410b8a22143c3a941098a0a138207ac81b0e82129441840f1897a0ef425f40e9852e0b1203ec309060e0bcc41887411106021a03dc8110386204c03d88070bc60a0a03dc7d30386204c07483e100fa01ec1d883a707ca12bc4068109075e1acc28884f710121e9419881f5099616242c880f10e3206540c9859f0fee0d9c402843b07de0d4c1ff8341021611c424087bd0e6e284c2e882eb06e6156c02380d3047d03c640683af0f4a) (q (ReplayFast.packedGroup 6 0x158426b863910da18c432a853309fe0c9c154822103e202d405f82e5033a17a409386df07ca181a04fc7cf0fb21294399834d108a1dac0ab809e811f167c28787cf088625e43ec81b9095e14042ce808f0e6203dc2e581570ed60c440a041578aae153c4b98121880e266a07bc7310b660a5c0dc8121028203dc2e8414187de1dac4e785410af21a8434f86270d0208ec4d781410a41048639885b3052e0c442e8876b01ef124425089730d6a258c3dc82f1065a102447b4065810a1f6a01fc33b0082167c28080850f021d3437287cb0fa204143ea80650f661f6c4bc850f0fb21f3c1a9844907de128c329867b0d860e2c1938139095e00fc29084bb09020612032c0850f021f5419d80410b3e14042dc859d0dce1d3437287cb0fa21f6c4bc850f0fb21f3c32e844909460fbc33d8065095e1cc424084ba810b0cec04288410bca0cec042887b01ee1d1c25782bd0216110c0d9806b02ae16b418d828911fa1b2c364863b0d020b8c29089af024205c40bf847110221c9a0d9c041067612bc43d850102160fbc1358443047e1b4c3a78755052e16cc047872702fe0c1c29086790d0a19ec0f7886d0c921a24079831905820b0c27a80ed048a1652079c5e10bbe0cf42b0857b0afa16ac2b6827b086a137c27083510366222407986de857b1d7c07bc0410676021443d850106b20b5c4d28a89095e110c1f782bd01ee1b2436386810c3214842bc817f0a6a027c39542bd90f626941f7844312f21e4428085b3011e1cac0bf85210cfe186437785790abe14d42a087650b0e1244250897509ae1f4a047c297098216cc43d850f12f2035c252873311c610a44648587011e101c1e58a8306d60af44b2800887eb0cac03f409f81ae027a098c27714dd0216020833b127a0cec020859f010a1d1c3ac875f0a1e042c2248633026215da042c33b0082167c280835912f20b5c36c87830f121b6c3c689a515121e441a9844914020fbc3b284af07fe182c1a0826b090211cc395806500d603dc18d86c30d920fd434486570d02148c1c584bf010a129a19dc82306761f721f2c03f07150cee41682e7051e249c257828f10360f4c3a0817f090210f41ff84bd0cf207bc4368435133a03b404382c306760c64360883086770a3c37185b3055a003c26c833583421654178846f08150b9e3b082c785ae1e520aac55f0bc104ae2d284af0eb20b9c23f833a81ef26743bf40f181e211dc444408f852e046c08c872f011e01fa057c119011e11b204fc4a50e26174203ec80d0e8101be0e2821504fa09fc03f404180fa208430a885700fa01043ed84af051e0abc14784c108b210ec06480d501b2044443488b706321a6c4e186770b46228a020c61510ae01f40208111116e1f6c22c843b0f2620641ff84af0f4a1cfc0698063818e1a0a020c07d0fb6185422c807d08760b1c020811301fa03ec01b80ed0c2a1164230885700fa10ec3c988190ffe0ffc1f284af086a07bc42e86790d8a267404386cf00fe26bc037847100c61a0a020c07d0fb6185422c885700fa10ec04f829b05860c640208793103203dc39f404185360b0c18c82c503ee0274005845908c210ec15b8105110601fc0aa832d025601ac05785ad07fa1e4c3f6880b10321ffc14482f3042e12bc4ce80410d961b0c13c86110c761824327852b05c1027e30a845900fa10ec04f82c78f26066e4238818822f1a7434d83350ced03de2578862813f215c30a88b708b201f421d80f700d616b418d81170f261be43f6880b10321a0c14483ff042e12bc4ce80170f8a1b2c361847d08e618ec30482e305c214ac0cd809f1075045e2a5862f0006011c08b827d03a607dc10a40f791060a5c07b82c7065a130403f418991060622457c1c703ae1a92456c1c703ae1a6a08bc04701a6220c08b8189831201fa163c88311a20b1a441c04d031a045a440c30f02c5185603e882c858f090c30a82c690c712040bf87f30afa1e923e2c7c50d06011c2d6831b022e05c43f9485780fa1f6c42b8863130a235c06480d90222220400a486390ae01f44418863115a058c41748ad851e26e415782ad010e0444440885e90c710ec1e98863010e16b418d84af0e7e228e0bf8a66912703bc40d4883851e0abc15680c901b20374088869b1103067c47f487d87a61d02439c0b10be1218e14782af055a044447f819f0dc5215e03e87db00fa215c3c9485f852e03a44c482c287cb20bc1f2816290af01f4428c2d70ebd21363a084590e71211e25783ff0f4a1cfa408c0d70299201614b82eb058209744d347d3845a14ca3b9c255097a12ec0ae808b03091cbe19582c704ba0baa027c035009d1bb613384f88dc70a3c26085b311ae032406c89c28d7f12040618846860b07ec183830505fa1ca414b80e9128a130403d80fb0a4a19da21bc0d30d390fc625781fb119e176c18c855f0582164427c417d82fa0fc20b9c17302f617ba019c4af148900c60188033086d128e1a98689107a06e4251466f852e03a42d984c103fe270a330c8bf0f2e0c343b246478e8e0c243b1462f918e1dfc17a87648a9718bc34e44a389c6118c48784cd099e260a231c3530d1220f44ae890a82af152c3a3407d80fa0a3c0ab81fb02b223fc07d811102be0ac20abc07d051e10ec0ab88230fba128c3a0817f08c6224c2578481097a19e40f788ed01da) (ReplayFast.packedGroup 6 0x844035807d03ba1eac2d6899d042e1d9c28383530d961b1413c82f50c7627b423e84730251063610f818c822f25bc15782b50b1a0a4414987b30d4a0c8c0f181dd0fb2197428381168443234c2c240f58a1603d210fc597022d084e3d8815102c61df413a85848423204c3d6420380760f343b041c385a21eba0d9c1dd0ce506b606986e8833b05a4198419b86ae257a0c6c4fb09ee067c503418383c600520abc29110cd0506257847f04f21b0208bc35307fe12bc2e785cd08e214d413c8411119e03de332857b074d03d62688a0909f6001c0cf876c81e7019c3f3407d863a0c6c3cc404183c6073c354403f8bee00ac215403b808200fc01d808100fa230c35c89db104e0f4c41086f3095e1cfc40c84570ffd0206147803500c6025a03ec7dd00760a3c01f8041010201f401ac053008e00d406e82b1038e076410185f680fb00fc01d828f113601f4411408180760a3c01f804100c6025c04040f18162243204bc0dd02360ac424a8037038e18a41a2842a8103010401f803b1046018c03ec07d095e0a3c0af881b07a61d0415883ff10e501f621e881a80c7032407d811a807700fc020803b00c601be4ed87da80c7010401f803b13b620843c9803f007601d402086b900de011c026805300c621ec108821300fa03ec07e810f00fe17dc367858f0b26185c1a4407d916e02041624063808200ec01f806f00a60134023806300ea1bcc03e80ed01f603f408b807f00a21b3c18c80f100d501f602986f3008e22dc08b829b058a08442cf406f80c600fc01d804100de03dc35c8379012e1bca037c063007e00ec03a8041041601f442085e501ea03ec07e84af01e6070c39f868307de05fc18381f300a212fc03783190d0a0e5449040f38d7221ec280882701ea03ec07e84af01da082c06d811f02e21be43f6880b03861a541f7852104d619e4342867b03de21b43248689086a267407983fd00d60c6421482970b6623dc17640f5823622dc05fc0cb01b61a0a04bc8cb0a3624cc04b8029078501f60cd8063807600fc020807d008e013402980bf0de6018a05fc053009a011c03a86b910f6035c05f85f70422084c07d858f0b260d2403d861680c7010401f803b00ea018c07680fd01ea01fa031c8b700c60464236808185361a0a03ec041007e00ec03e808101ef1fac22187fe8103230c379407d808200fc01d807500fa210406b80bf02ce047c07685e5031a027c03f83fd0d9e01ac2578861133901f6020803f007601d403e80fd01da020407a807f031a047c0698683103201440a880ab065d03d6367806b063603c610b881880fb020408d88b701a61a0a01dc8230fba01f401f80410dfe1e5441885a5061220b40fd801d01fa05441f8881b0d86210c11882ef0c6a11c43a080d7085e232427c80f1007618cc1c8821d07f6047a078c21f07b102fe06b811b0232220c023846d0b26272c215407d8fba02fc020803f105a01d40fd8795003a1d0418280fb095e05fc03e80f108862004029851306c2225410e8319035e09a425b833d023e190432180b110da18ac2bf82a881e312bc0fd801d01f603b407886410cf212f423880f505821dc42c983b081eb12f423881fb003a03f418c833d04d203d4026810f00fe232437640f583f608742898521100103c625781ef10da10d42be83f0817f010401f882d00ea07ec2dc813b003a03b407d80fd017e206c07a80d7013e201c464859309f2180416040bf895e07ec1ff843d086a2174362899d010e0a5c03d806d009a06342af811f09f2034c1c6409f81ae24ea047c0db0d5101f640d843d00f901de139833c80eb00dc01c807500ee090c074832e810303ec063811a80cb00241b4403f807e1d6c19d80410b3e019414780ef102a20844bc850f103e1fec1ff843f01021dd445282ad11ae009c064801481030d4c0db89710d1e235c2fc89ea80cb060c01fc33b008216742f2833b008200fc2cf83d301de019439887d509021f343e787db08920fbc4bc87d906a612bc1ff834080cb0cec020803f07a6167c032806b0b5a0c6c040850f095e233c36586c90c921a0439f817f05ee0cf404282770eb1021621e886e81030cec020803f00ca01ac18d85ad07a602144bc86f3095e233c36186c9107a1a0404086f307a61ce439e873507fe235c1a989ea810b0c6c2d686f3095e233c36486810e7e02060bf886f097e0fbc3fc4065851e1b8c2d9800f130a069419a403f867600fc4c98085007e1e043a6833b00821f5403289790fb202044be87ce810306e43ef847f0b4a1b943e587d1020a141c224832508c60c5433d86c3095e1dca032c085007e1f7c3ea847f0b4a1e0437287d1020a12bc0b1843d138a0ef41f08315035a217c07688ed03de217433c86c50ee500fe04287810e9a0cec020859d0b3e140401f84af00ca25e428787d90f9e18cc0dc8443011e1ecc144809f0e620bf407880810b9602fa078c6cb0d9218c434082a9135e04fc290408181ee16b42578327027223f42ed83190ac20b0c160808101f607fc2c580f081ef164c14d829901e30ec435240818b3e143c3e784430dce1b943e587d105860b0407680fb01fa08040ff84f50d4a01fc2ca80db0102010c1fe811f086a05c40f7867901e102fe14485ad07de06e437287cb0fa211c424884a10b8e26bc44889730cf21a1433e855f0ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc281860b10ee157c2b084f70c96132c44b85fd126a137c33e8699018a1a3c29085790cae0224017838a82eb10f4019831d03a602140ba88a9113a0e5c13582110ced09ae44e88a9072e0d1c06a826b056a1184029851b03b20f0a135c89d1152035433682b50c7e06bc0e881d90cb2075433a4175806602140e9817513b61e4c165803282eb0c742308a23059605d43c98511093d05d61ff84af0f0e1e243c186d90f260fbc28888130f22182c1a98503068209ac23884730ba214d443b855f0ac213dc1d284cb02ea11e426f402d81a600b213ec50309bd074e3ee8085031220d401940f3808e074c07942459152227434d88ad07d908be454889d072e1a92116c085042f1e540c4c8a90a720ad4157829502bd00b60e9804700ce00b4001818901e502e605c89e2831306241b3827d1205080e1ee83db0bc100ce042803b0f360634019877d040629cc035807d042e09cc3b3883903a20fb44ea421785ee16b40bf82b906790846257824480670634042803b0f361e9c019876704221ae43d581bd03aa230c3d042118f4e118451187a104221eac0de81d58a8209cc1178970806700ec3d3879b00661cb4257843d101100ce01d8085031a07543d3879b0b72085c11686a7015601ac03e85ad051228ac21e83ff0d861b243048671099600cc3d683710a2207d60fa84fa845b011c069816782ce040c08d4217807602143cd8069018e01ac03e85ad145612bc21e82170d9203b4340811b0232014c0b885210f4107563d3879b0f461e7436e843b08c2288c3d084af07fe1e9439681d504221eac116806b0b5a0a244ce86c304f220f4304847d08e6243406280b90cb508b62308a23042216e41b680690d4e011c0698067057e00b43d6862d06ce155c26d41d58f360ffc21d84af0f4a1cb423087a10f461e7436e81af03aa074c0e287ab0d4e0274034806b0b5a0a24179899d0d961b0c13c86310c1211f423982a9018a196a101c29111520abc24a814b81921a9a08bc1c703ae1a9a042c0850fae1d6c01d8116813f14f428285bb0d1a056a042c14b0406027c0428307045a1e0406e87db12f221ec2878325807e0ad2183c593013e052c11689270f01080e3ee809f813e080c042893c843f234c03e41b38bca166204fc2030296021401d821f0e920c74528874701ba0c1c035899d0d96192404f872702fe0bdc19e82730e8a229415a88710365027e04f85931481087e101814b010a00ec1688a4f060e12bc035807d043e267439686cb02fe0bdc324827706790c1e06e88d2826f0bac09b82f0857319044368a2a853b136414e429f92f21eb214ec29d10cd070e3bd82f90ed105960e187608297052c01d879b02ca0c8c3d983190faa29443c0827505721cc20b2c14b0faa05943ef847f0b4a080c04284af087a0ffc36081410ad61b0c36487cf0cc621744218681082200cc2dd84bb069a0dc429e83e70fb214541cc41658406052c3ea874d010a0a7c116878100761e6c21e87db0b3e143c0b287ce853f080c2dc814b010a1cc4116878101aa0ad44b78a41052616742cf86a503ba078c3e6865c8297080c01d814b0e920a7c5288747095e1d6418e8a4b048b12040bf8244853f12bc14f43058f86290c2ee429f8406052c393803b0e920c74042822d0e8e035413a82b512de0abc03582930b5a19cc2ef81dd003e1b2c3a2811f0c920bd41398171067908b601d8a5082db02e44bb414b85a2052c101803b0f4e12bc116413782da04da116c03b010a08b444087b0845b29443be822d063201f4127c5b305220abc17582ad019203640d086a6845b12040bf87ad12f2167c3d5850f0f4211241f783530fe615f41a04229839619da0cec50f1229052e168824e80d316cc063829f025e284c178822d045206740a5814d00d2124c0084261853e04bc2458010849f080c01d872d095e021401d8a4f043f035415a82af05222754035807d03ba007c2d685df0ece047c13b86cb05ea285a0bec8d3010d04ae1e1802b073d0216095803b010a298208bc2d10f51021608b843b007602143cd874d0faa1cc43ee84610f9e09843c08165860a12bc24086e50f961f4413c821f11fa233c2f0865f0cd2198c3d981ef0c3a19f4148803311da12ec0be82ad02ca0fa41c08383035e093c521430586320c8c3d982b985220ae43ef8163062e0ab4157876b05cb077406482bd83961a9215cc2910b660abc15682eb019203640d086a484c329343a6421f87fe12bc240827911fa1ecc35f8413043e1e02042c117087600ec04287490eb21c9c18e848102fe1d842bb8747095e09161ff87f30b5a17c4035821f8162234a042c1170076021410f40f58f761ec2078c43b0e5a21343a18735063a0502042ca2308c210ec1688a4f0f4e1cb43d084af010a19e433d886d107a267403587ad052203d415780f10f5505d60ba8260843f00ec1e641df8522077a0c6c03b0f5d045e08b812b88b2080a08bc03b022e2982094c3c108ce196a08bc13b087600ec082820308c2294409487d10dca1e6c3ea87cf0f0212bc06a81170fbe169423f82b904f219e43b941178f9e1f543a685b9022d04a601d8a510406288c230843b02521d243ac875302561d1c18e876301aa1d7c40982af056a1d742c8858d08820632094ca4f05a2035425787a10f4e1e8c3ce813b055e0ad4142829113aa) (ReplayFast.packedGroup 6 0xa7c4f241d382960ccc46b801506320c6c2d281d700d6117c0e9420983d21474015839a8323090c254804d0322047a0ebc28f063214e4129882c829710340a541d5939a089a0a5c31b0e1a0c74385831911320a4443488d70582028c01382f301cd040618c80150202085c0ea831d00fa1d9c44c88d3114a07740a541d5851e075c44e898511ae117c1608a3905ed04062d28333063a0c6c18c8015020207540eb83cd00fa1d9c507874883af08244c241c784be07440e381d70cb1097e3a281dd039619ca104c779039614e446b41d5802a0c6418d831d06661694391810180d60a4415782ad004e040444e845f03a61a9c0e5876683a7227414882af01aa0ab401380b110d2167c160866b033e083c12e8677125e269c287863e8203009c385870710d2072c05186aa802b040420680f10f1e00b400a8825041206bc38e89851209005600a81d50202074c3ad80f10f1e00b42d2871d120a097c0bb86f683ab040441180f102021e3c0e9875b0eea0744016871d130a02ca0e9c101005a0b7438e401581e204043c7831b0f820a4418e87a90632261443488d70582009c051819f0029040601680f108ea074c0ea8101035e0b4c4c287ae83a707540e94213911e14820eac2ed020206bc0ea81f585a6261415f41d585da075403585ad04d600b40fa870504260114381871502fe120422489f885db04040d7802d05ba0b444c2870a83ab0754080426b82020c6c04381d585222402080c40d04120bb4016810101e2075413542f7804e27220eac72505020b741478763008a200c2f289591056075453b4283861a0c3c11082830b090bb620682f7081a0404078820904d60bb423f867b107a210c1778221016227c217bc10101e20824135802d0e4a08440b142f391ae26140cf89a884230c3c381830d0b0a0884108870684d709ac0168709063601ac18e877d052e0c6422582c301da0bcc33c81ef071d0bce3cb82ed895e254a135c79708fe169401687090302112c4fc4101841200b439181011061084604d89a884130824108826b120a0b7453c875a859701ac15cc28f0b66289c15c82ea852b0b743ad426b8422208a12fc28f1152275c15742118412112c135802d04be0b4c16e82bf11ae261401382950276039c05188690632084214ac2d305ba0afc143829500d60bd418d818104e6179a15fc0b30e910a564698291055a009c2d98075052a22a40ec8045138629ec06681d50e690a56469802705221c9c06683ab0ce50a1e14387450e921c9c452829511ad0a1e1438a728573235c052898500ea009c0d089c285070ae44548a0f05060ab215cc7270e8a026c14ac0cd01be19ca143c279115226145068283804e27f213cc8a9056a0abc0eb81d1052a196212fc209089609e412f874084f309ac10482d305ba25bc3d78761051e1e2a135c1070411097e05d836e841303c401687090e3a1c8c0fa80b104121c1411680450e061c540bf848108921fbc33d883d083224441a6871f03b2145c42c84f0841300b43cf802d01e21c24168870b0e4607d410b871d04120a3c15689a9019a0eaa0fac1f505a2235c385422f838e075c355422d8426276210bc319063a1c2c147886905820abc15680a3033e009c3554213915226a2104c2110e0507d64ec8704826b16cc00585cd0b9e287c11e854f026a00420e9c02d0e4503c601680f102e9063612f82ec82eb1c3c150810682a32884417414f915615ca078c2d901e1050614b89bd118a0b02078c0f1054200b441989811379044e23286b881eb14fc32d40f1805a0b6439140738a2213640fa40358b220ac2016c02d010a00d4039878e81330a5406482b080e722a41cb889d002900d601d802d0f520b2c3eb402d806a00b40428073012f064c3ed4073806a1f72037c1d9143501a63ca82cb0f5d00d60168085007601bc04c8459032601cc034879301ba00d42c986b9064900d606e8035012e102415881d90f910266116806f805a021401d806f0326022616587ac80d31164029851b12660e841ad806880df0b2c0c6402d805a021403782450f1901be01687d500760b2c3d3402d810a0224016822f0f0100b621e8085005a01bc044803b0f360a1c3ef847f0b4a04140b1831501321794465409987fe12bc37287d10f9e18cc13c89b50ee6157c33c884f09961f6c28884f6811310f4016808501ea02244408085005a01bc07a808908fe169401d809901e20c740a784af07fe058c0a086c10fe6161408986c302e2283c41e87871262014c43c414f8e5622a41cb889d0ced044e2c282750cc103d601682cb01e3021401d87b101e205443be40f191520e5c44e86a6813310ec04c80f505962204044409988c210ec0788213063a0264089815102c605042c28a0f0f0d044e18e84610876058c0a0830d0edd026616580898f2e22a41cb889d0d5901be042803b0fba00ce3d782cb042d00b6019802d00de0212039c3770b3d01be3ea824505961e32016c06f087600b2037c175010a01bc0e9406987be01cc04c8209050500b60ba808503a608bc3c08033050e1f2c3e8820b007604142308a230f9e12bc1ff87db07de1444409849f0fb20d4c1a084710ba214d404483230f66044c240876b0e6201a4466802d0d49044e0de814f12e2157c2eb86870fca13da016c0d301e6044c0164089895e0fbc1ff83530682)) (q (ReplayFast.packedGroup 6 0x117c2cf830f03fe136428084ff04ee157c53f40eb8b4a00543af882d0df2202c3f6882708be167c28082770a7a1efc2b0856301d627dc11081af0b7a24b435886bd0d6e21b4324868b12820cf427284b3096a022c4d940eb87fe1fb437c85a50162035439f830f0912039c35886bd0d6e21b43248663128203ac0cd8416813b162426c8495138501661bd801500b218cc04e892b0183117c35c409d851e027441681fb058a03ec0af88d711321ef429c409d84160a3c22f859f13b628e42808827105e16941418141095a045a02cc37b051e005402c809d018220b409f88d30562010407d88ff024a0b0a09fc4d1051e032429c804103fe040644c86168183117c51c8979105d027602c8015013a20b43b08829051e03d43bc81b704da0f4c3a0830b0a0e0d4c40786fd0fe20dec31983ff087e0404271853b09ca132c2c1857b0a9204fc46980870182197c334863910da192447585dd0bbe03ac128895e8183141c1a984e3121e104406080b708f6196a09fc43f016214e448681ff0cbe106c27f409d88be28e4415809d11ad04962ad8201065d0406348868f0c9217e419e8415027e104204ec43f08be28e44c281af0162243404e86650ef620fc4b840598202050c41687610dfa1fc42d2837b051e049411082b1008203ec47f82c30ab60804197827500b21d020a1c01508be25e43af801508be25e43f686f90b4a05044fb8221039e078c02c86830e7e03ec0c78118828302c406a810f0e7d04062d2810110520d4c1ff843f027621f2046ca750a8e06dc0464125816203540878740820300541bd845f0b3e14744c281af0a021694080822107a6045c092823e827712244f380e6824b169408b86f50fd21cf402cc5a50912039c35886bd0d6e21b432486631282177407585610ac6016208bc3530a7a151451641018162035408781010e79043e187892e820310fc1a9890d116628b207ac8a50c3503ae0bd821881cf0c3c429409d930a22744bf40258e4600540128709137a1c8403ec1fb0a22276c11586b30b5202b41dc886a804b00540128721007b14444ed822b083900961478023002a1034382807d0e42183413b8985004a039c16240258e0a1c9451c843b08b61c542f183ff10fe1c7c4c281af06a60a3c306859b0a0201d438b87110d9a10340f8820109ea024c38685ad01d621a41978169004a11c424d848d08221fd432f86690cca1654436861d107e102c2ef820d09ca138c04e84b3007a03d2075c40d01cf235c4d480270146039a049c1571132234c0548027069101f60118015081a084439089bb04ee1c5438b87110d9a18cc4ff88130e3d01661ff895f087e0d3a011c015063a0164011807d10661df43d88a510f5e024c349407d80460c6c02c808706320a5c07582c106320c6c043829700fa005422f82c114721e5c16b876303f620ba075c0150e121c944de87230bc615c2011c059063a005401188330efa29443d7845f0b3e024e28887ac80fb024c173402380b201f4011831b06320b9c050c043012707ec4164043910e021a011c31b010e0a5c18c8243002a117c01182c3058203ec0cf8043004e007c050811e80870ed41d483b3022e2682011c31904860c6c00a806b08be0a5c16182c101f603f401181910142047c0a1874701d604ec021867303fe07f4402807f0b6a16dc049856907c6222a021c2970586117c0c88243058203ec050811f01fa010a075c333063219ac393825d018617cc0278a48814311ac0c7825d0cd5008e18d806b052e0c6416180fd01f60b0422f824306661034080802301d6049414b82c3021a03f407d82c1048619cc12981a703fa2014174807f0b6a16dc0a480a08047043c08680b108be16e40698023005219ac12e807f02821ae40a28a1104fe092c4a583f70ab1050612e87470e4e269c2f9810b148e2922080c2970586043407e80fb0582117c121840d04160b5c0a0869d01d6094c0d381fd100a0ba403f85b50b6e05240804141852e0b0c08780b101fa0b0422f824301a600a40a04145876e16d44b041418b4a0b5c395892f0f0e0e6c1fc81408087010c03f82010ebd050e16b81430d3a07fc3c941438086050603f82010f250496028811783f61a0a050c0a1134104064ba80a187c60fdc263407d80b20c6c18c870902821c3202cc31d06320164050807d0e16093c3d840a180b2040411b831b0632005414789850142045c043828f055e20c429c85b303420baa08bc243051e21a422f82c1121228e407d859f033e083c35680d903c6007c08f84c508d6080410440a18e1a1c9446985b3144e009c17580a503421aaa02cc10106660cdc18e80150b4a052c0e9807d0dba1e8c3ce81250e9202840d781d9022e1eac04e80c91176151c35e86250c4e016411c81430e5a063c3fb41438b4a0c8418f848900ba017c02d89a30bd6133c11181991112100435140a1863a0ccc19c87af00fa0a4405082b0824b01f414885a506660ce418e8015079a09d439684890b7e1af435b86270d16028415881af063a01f41e682750e5a117c3d186dd06660cdc190831f0636167c280854310ea09bc11c87ad0ac2181c285861f03aa1eaa050c5a5063a01f413a872d091216fc35e85fb002a117c3ce87a30dba0c8418f80b101b203240a181450d4e017402f805b032e268c2f58403024a028444486a3099a) (q (ReplayFast.packedGroup 6 0x2443c940b9887e243205bc725042224a2049c5990ebd0236147860d11a6024c27a899880e301c4081406b867e0d0c26f405d92f2280c115881280b70a44141404984c216d4008401580922542000c015000200ce16e8761004b0b643ca82d30f5e0a3c41681fb055e0a3c16280a30f1500560128001020a0b7416c874705a60afc00a807d004a2994000402580020b7416982bf051e0abc00082dd05a60afc0828015004a178c019859b051e266410789848067000416e82d3057e0a3c157800105ba005416982bf004a28e422d87530bc610ec14788490b3604143af823f121a199441f86690c92197c436860d00ea266427a809300d616b418d89c70bba26140d7891312e20a1c2b681770679009600082dd05a60afc0828015004a011401e87ff00020054012803303b20b740fa404f8dc20152019c00105ba0b4c15f828f00660aba026c503022d00ce0008015004a0b7416982bf007a041416e82d3057e0a3c04a882f01620b742d282830066043c49c40338b4a14f41a985bd11ca227a012c2dd05a60afc147840d0ec61694141802513761d4c2268033102608ac4bc40338ea61d740998a8106a6045c2de81af0d6e27dc331868b016226fa012c2dd0ebd008e15880230429000600a802500660134000806903120592011c04713e5000600a80250066013422f89db0001006e35b86630d1626dc20b4001802a00cc0118025009a117c51c805f0182016c02785a51376167c05c8501011a0b4400081af022e0c3444e81c68003008c01280150066013404682d10e9e1b4c1a985a50a7a0304528891d0cce045c35b86630d16137c2c084cf01860e7402e8489082e006c05b80008187169429e86670d6221b42ee85630d6e198c3aa874f0da60d4c00a84b904e61bdc0df840f02ba0fcc1f585ed030e1f0c05b88de811b0d4c2d2853d01821b743d1879d0e9209dc04687bf0ece158c06181af03ba072c08b86a701920882061c27706a6169429e80c1123a0e74333811700ba1af435b81b10376122432486630d160cf426f81730b0217ac05b8416809b1034419804d0e4614440228a210b3e1c542f1843b04561c9440982110e3e0d4c29e85030cce27b435b4033804a030c39080330e42030c0128023018a02243c940c5802a117c06288c30ffd031600a845f0d72209c06280e9947220ba062c7ed10161be42d28141044227fc13982788187009402c40c194a2293c3a340b98f420b443a9405d8e5a0b44393405b8f560b443ae40598f5a0b443af404f8ec60b443d8404d8f0a1c2a014c04d023d009602d8059004a008c00a840d005207ec03a809100ba200422e851300a6007444a80fb01fa076c04e88e70ace013c03f83ad0dc20fe44a6409d80a607ec289821d09f227742c8834b05821b8412c804e80db07ec10e826900ea1694184853d04621ac435e886d0c92177419e855f02e213e44ee811f0dc20d2a02ec01501221e5403a81fb06f602e400e80fb0c660ffc21f891910520d4c281805d106201b404e857b0b5a021c14b86cf00f611ac0268737023e1d443bc40b986f60054048879500ea07ec21d863307fe246441483530a060174418806d03de02742d68087052e03a403d80ed01f6045447687370baa1de41398541112e15d2036c37b0c662464414850306a60ffc40786fd0fe207ec206865f0d0e243420880b90162030c15380c50e82244c2718971031e132c094877909f2157c079856500d9027643685dd0abe13e4265884f0546262c152405d8a7a0172048c45f13b500a602d8025002a1034048882d00ea0de43ff80c108be146c029893302560f0c0b5821b0052095c0274091905a009400a845f147220bc02c8015004a016c22f820b0f26065429e843f00bb1b5c118405b80b20094011801505ce017402d809113761d4a048c05b002a0b9c16b89bb0f0d016e00a82e708be017c51c805b01221d1c323875d0266199c35b843f112d02461bd801505ce117c02f8a3900b60b5c52f879106a602343b283530b4a0ffc21f80910276063c3954091887e0d4c2d283ff02761cac3c487830db22a241e389ff08e22864048809d018f24fc096814c813b031c21b405d80b221443c9405b8f2e0b5c3b14059804a008c00a805900b60a3c02e81fb00ea0b04162816f01f6027427c826700fe00f4400815f0a2628c202ec82d0ffe117c461405b8046009402c801500b6017403a805f100203ac02f828f009e0ac410082b3008103ae02f80c90082261202fc45f12f101764168a030ffd016e011802500b601641478015081a03ac02f81251052200441880f50ef209b40db88d7051e03d43bc845d101e1bf43f880d501b2032429c87410ee2065c08e81ff09b203f40868101034204fc043832f049a099c27f84210a8204f42d684ab00ba1b2c2ef413d8992131c24685c70b81017618586490c76189c19e823b02e604f402e85eb051a0b8a09fc5b302ae04dc23782f082030a3c080412588be26ec51c880281d720b441780e78bc6242202dc023004a0164075801500be016c46b404f88ba11ac08c811f01fa013a02fc7610216117c2cf405b81aa00542d28985035e04944dd87f10dfa203c41485390e82072c18780e70ef21ac435e854704da27a4436862700be016c4a085dd047212cc25a8528824b032406c80d510021ff431987350c7e) (ReplayFast.packedGroup 6 0x13c35481f30aca1bfc416829d0d9e05bc03d840708d60fe451a4029811200ec319892b0086022401d872300a200b42298633092e215437f8029105a07ec00e80fd00da001c02380db076200dc08f859309fe11ac133891e80db1aa43b884d9065e099c27f402980761c8c0448051005a114c37f829700da02b4196832b08d600a2036c29700762004414850300860224050872300a200b42298633092e215406d86a903e60f5c3bc854104e620b426c829d0cde13fc0b78407021a157c1f187bf098e15ec1f3814e809f036c2fa4043804200ec034803b0e4602fc0448053106216940108795061200b402884530dfe013c048835f0a320e8c1fc8043010e0a2406082310b7e14d423888dd106d010e021832d07e9013e01d8089017e00843ca88311052028402780b7014200ec391805300421e54016805108a61bfc195846b01f220b4289806c809f00ec4188089014200843ca804f016f021c14480b7018300ec3918089017e014c41885a500421e54184802d00a2114c37f86b10d7a21b431885dd0552157c058811b01f60274416404f8076013a050c03b06320c6c05040bf80760084034802f015f022401d83748087114c16f8042805f00ec0108069007600843ca8831016e00ec0108795011218cc41480af0416200441885a5101e1bf43f886b10d6e21b432a868b0bba157c41681fb09fa140401740b787b208c2057c03b0632022418d8087063a1ebc027c297009d02b62298190812300ec391831d0f5e0c6c0438319005a014422986ff008702b40488042815b07cc021409183ee11ac07c80910d51022601d802105cd00ae015834480a300ec025c001103500ee01d803f00961ae4025802100760144016805f10a101be2c585b50b6e01661b1842680a300b402f87928097014401d804b005a00fc02c819301d10166010803b00960164028802d05ae039c3b140518076012c0378193104e008401d804b00b201bc0c98089009600ec0c9802d0a7a08c435b868b0caa1ac443687ed10161be4105803f14b6167c3ff8501005e0c6418d8051010e0a5c05f81908123011c06d811e80df008401d804b00b201bc16b875c80df008401d804b00b200fc04881330ebe08c435886b710da195434580c10e9e1b4c3aa86d5005a26ec43d87530a0200bc18c831b0e960a5c16182c101fa03ec0ff820100de19ca017c5a5061225042ee89ff096a12cc2b1856f04f603642f783510bfe28b40e0802f071210c41c5409185ae0162037c46b00fe036c37840598f2200b402c87970bc6210202cc0c3018216e443d8a890a021e4c4d28059138a1984187872b031e035c24c80c680b314f42d287890f061b6453f85bd125a27fc2b085d90d620fac1f98319063607bc425877f080a0a5c16180ed08720dfc21a404b8076012c000802d00c6024402c40638002206202cc2d70eb1012e01080010f1900fe22f802c8077008401d8a5700c61c1201dca570e0a000438d883308aa18cc04a87210a2207ec35985a9015a03fc35540238a3e1742010c001007600fc010881b0dfe03740168453004620c424b84290f6a0592011c03f0002008440d803b0f5e00b4229831d01ba1bfc025876100de00b422980dd0dfe1d843da842908e208842d280af023e16fc0b8846b0d7a192419e82690ec2169437b882d0ef207e40e880228097008401d83cc804300fc0258059004200b422c80dd01ce1c043b187b50d7202da010c02d0b72116401080f30d721d7a010c02108b203740c986fb0f6a02de21480af023e130c48440af80a6011c2fb402181ba1164010875e80b300fc025820b00b2021422c80dd01ce20bc02f80219376210401082ae80b3082c01f8085007e012c2dc820b007602bc07980588043164c214842b0bee130c01040af81ba087c110827705a21e8c3ce86dd0f561eb44dd89ff0f410086010811e8097000401f803b009609143ac404b85a21e9a01fc03b00021c6c391803f0e0a018c01f87050876114422a871d0e2a12bc116870302fe012c386808184262672025c89911a60344117403f85a21c2a01dc001007e012c057881b0ec20204229803a815f0a3c000804b007e249c3ac80f51031018e4ed8720807f0a3c000804b0c1e012c105803f01ce021201fc001007e012c14789271039012e000871b0e420a3c06282af01c60344355404188a228e201fc03f0416021401f85b9051e000402580631036037422980410561018e14784c1121203cc1028818809700fc0008893051e012c493845f0b3e14042d28817103209dc53f853d1376157c49685bd0ff2261435e86b7035e18743458a2d02120e1c265820d03e229f201fc0010e361c8c39082110b4a16e401f893d0e3a179422a887f0e2a04c438f403f84ee084438886cd0b4a16e414789bb08a21c544bc85090e3e29fc20780b70ac2158c1f583f30d621adc0f7868b00c60ac401f81af07fa28b41c2837d12be10ca031c0e301a203143554041808203ec057806282070b7416c874682030c6418d82ca81eb05644ed40f390fe017c2f2403d807a081a014c02900fd01ee14b807a81d710f435f40d984060c12064c3430cb501ee260807a818b0a64306405593ea0afa01bc0370575013e48f882c80970a3c187830d0422235c1e9889d055a03641148728806b145c0ec8055009e00d402540c38e12)))) (q (q (ReplayFast.packedGroup 6 0x16614882af05ca0ab202ac0330cc61adc31a40518a0a184a027c5e301e1010e2d2853d1252051c4b586b68047178c016400580861e0401380050046071435280cb02e9008e0118005004e013c398805103921a9405480a50196029c38787dd0a2e0154123805b00c601643e7845511c228541e2852f0b96157202cc5170d72109422880590fad018e2c484d3046a0634119405b835e02c402187810046009c002805103921a9405480cb0e1e1f7428b8055014e02943b5804f0e621fac35c87cf084a108c22887d700b2162427382f10ba21ecc51787de80b3165427685350b8a0b243ef405590fe1f6a028c04f000a010c01381ed001e039404b87dc809f001401380cf0d4a1f6c3ee89db00e611543194023800a010c3c0802700461dac17d831306221ecc39880cf0d4a02ac3ee402380861e0401381c50d4a029405380cf077a0bf42d982f1047a174424884a10d690016002802300861f745128085020e1c3a002c023000a010c3c08027035e1f7c02886a509aa07340d081a30ed6150c058885b0a4e1ecc027813680a3010c3c080cb1379008e00280430f02009c01187df0fba014402a83bc80a3168c2c580430f02009c05881af00a21af43188943137a1ecc06584590b6a1a9403784830059014601385bf0b7a01642a1873100a21daa02cc471090a1f5c228859f09d6109a02ac3e100a3033c0e686a4804716242d785b106c625cc250855100a613b42e985970fb900163a680430f02009c0d787d903ce07ac00281a1034a068c011804f81ae26f2011c781016203943ee804f0b2a216c20f813700461ecc3ef853d0a4d013e28285a300961f7c1de853d1252051c35b82a90d16160c084404b81ce00b2021c0dd0086009c06886a50556067c3a6870f133227d2021c0d1115d01063f085cc807b00843b5403b8a8e23ea01cc1e3039e0d22014c0290fbe1dac18087b2806f0374229811e806b0f3c2ae4033817628ea017c2d300a21eba014c1c3061a2362012c44510c9008601280078042001c08280450052040c0034029804200a422a8007020a01444c2828f11ae167c4cc83d5051e266403c8263132e21a2012c033000d00860108007007a00940178021000e0b4c027828f0f5d00be0108036804b012c010c021000e041416c84748043008401d8007020a009401a8039016619340214025804a008401d8041005e001c02a808700b21fec4ce81810d9619240598a0d0ede0bd403b4059808202cc3198a0d00b2144420e4059904e1ddc28182f50a8209cc227882080ab04142d9829100aa02ca01dc03b0042001c082846513b6018a01dc021004a178c5108062804300bc012800700420b7400087590076178c228809280771d4c223875b030200ea029c58b0b5e16c402c403b8eb612bc3a986330ebe148428584d109ee19e4436815480430094003803b010e008416e87528043008402982dd00d1008602080208077040c2d9803b020a0a440288055930a235c03a8999033e1eda01dc03b00020b643c6403b820a014414885b30572261446b832d00ea26640138997033e270c42f81e9011a04d42cf85e308c900be00380250636021c18c805102020a5c081891f14c900960178007004a00ea027c8710f1500f616c8794807700bc01bc00705ba1d82017c02f009e00ec01780370ec500be017804f07a200f2021c5170b3e07644fb842501c603441a584f0807b013c01e802f000e0154021808700a601ea021c0510366016c0214053888e11143fd404380861114029879300da1cfa021c7fb0086111c0294055809e00f4017800708760154043807b85ba1d4c034c75b030212bc040405580a20b6402a405b85b61d7a02ac63300b6142c26884f70abe0a5c21d807b00d2015203dc2950b4a12bc4da888f0b85016e02d879300db0a5c4924069924a040a02dc43b00a6015616e872680a71eec14a404f807a114401786b9009d01461698054809f00f4017800708a20b744bc875e807b00f401780070052041408940438f1e1cec4b78985114e060a01ec02f0002017440c403b8bca0542017c02f05b2001a017c03b000e0a0401d8797005e001c082828f055e0ab443880e31392266201dc03b0f22001c4a780370eba00f4413403b800e00ec17c8087006e041402d8474807700ec01b800701660b4c3a4403b806e00ec3a989690ffd00ee01b802f000e00ec2238043009e111c29e85e50cce288435d875b0d020604145404f8f26092439f4043808625a43dd875a80871eec410403b820a00ec03e8747051e031415780e301a219ca01dc1050ebe1e4c04a828f055e038c0688682806f0b74003402f800e0414017800105ae1d6440c803700fa03c201bc2cf0f4d00be014800700021e343228001007a2062014c0070043000416e8758803b032c0474007800e00a40d7803b0e46008400e876100a620b441a8513112a1eba003c03b004201a40578006803b008401d82c6800f00a40d7803b0e4600843ca802d00a2114c41488e9037a1d843bc802f092e2154021858700d21bfc319882d03f6007407e806d000e011c2928037042a01fc12d84f88087155c2a781210fc500a6014803b004201a2014c043011200a401d872300a60144016849708a6215402780910dfe01ec416809d0c021dc2048c18b0f8d01ee01d872300a200b424b845310aa) (ReplayFast.packedGroup 6 0x1e0437287cb0b4a16e401283bd00e21f6429e89ad0d621af435b886d0c621a2c02d81b90a0a0b340848a2d139a032c2c18581069a1f3c154835106aa02c405a842f010217ac23884b308d218f44a08255024e0584194405b804201e43a640498b3a16e431b4033817601d2015c2710a862522008c0af016e0044041402580421cc2003c08b016200ac0038049004200cc02d801d13de1cc42408179004a27c202dc0210f350106082803380420132015c0850056038c04482b4805b132c0164007808200cc010804d000e1f7c2d280490f3616744f780b70e62027400e4049804202aa020c03300b601da003c6af000e16bc0488040806700cc04382910042012401487d4809302cc01087df0b4a00cc043804d012e234c03b80cf0a7a026439840338042022c0598017009a1f7c055879b13de1cc402489e10d6e198c0194049851e007404d80d101c60124049859503522662055c2b70141022e01082b50112022c44686a48143007c02640498b26012204dc0210faa1634024c021005100f6024803c806b08dc01a405580aa00f204bc1df0079025604a803c8123153c01e408f846e07a2045c1cb007902260ee803c810b229401e403b862e00ea03bc0210fb1012605f82ff00b2026c04b80c500921a92026c0170e1d00ae438804c80270954015801280e700843c0406588fe16ea000c0010141018e033807280a70a3c04440398056019425e402b897a022c25d401d80421f52008c0af0c65001e06380c300ed00060298007039e0004031801d0c66020a000c0630002014c2d885af0b12145401c84ed002200aa003c063000e1e04031804f00b500e603180010b1200e2040c0ab019101960558184802702ac30340098c660212000c5af0b62154400880090026007436880010d49014e2d885af00c6014c2a8801100260024048808c80a700740298063009e16c42d7858909e613bc2e9851507920192031c0210fb9014e2d8891b133e01b43ca401d8b6216bc2c6858906c6018c02984f3003a0ab44cf40538b5e16c41b1858b01020364250842d00a603540e780d1011d0356031801d0f29014e06c84a100a6035427485970ba503662d785b106c602040088013009903562d785b106c6162427685c50b36274a040c5b10b5e162c0138009094210b203bc02112e5018e2d785b106c6162403184ed09e223cc2a885c9035600441a38076803b16bc2d883630542035403380d90ec216bc2d883630b161c8c32883af00a610b408880810039036616d876081ab16c42d7858909da13c42a8855300260792067c0cd01be00f401088a50d49032e22a80a4812f123c04b40c7891a025a062c49d012d030e24d80968183126404b40bf831e025a05dc45f012d02de22880968167178c04b40af88b6025a056c04f0b3502ae01087d0814f020c5118070814b015c2cf40a180ba165204ec53d013312241dd8032800710240018884812f00843eb403986ba28ca001c003007100ae001802a812b000c0f040938006270a048c0030689023e00183a8811b017403384f080a312c40ae84bc803711fc28183530a7a01442be85810035010e0ce8042811329ac02140859232010a041c8130085020608e804280ff0314021407d8e32010a03dc10b008501e60c9804280ef0dcc021407593b6010a039c8bd008501c64bc804280df2824021406d930e010a034c1fb0085019e285804280c71434021406189f6010a02fc4f700850176268804280b721fc02140578a1e010a028c353089211fc1e380f7082100362888042801728840214003801a000c005804d80421a92025c5a706020e4a012c6630049010e01087da8077210c34481b7007500b629e827c80331f7c2d2820b0dca1f2c0da82710626150c2de8625137a1af435b802d0c4e1a2c11c804b0fb2141402180510a6e273402b804d140a00642b182df0106089c31086230bd6180c05a80608097012c3ed405985fe0f8404d81ad0136054c0a68067025e1a9202bc54904760efc27240558aaa15344b9404d809a1f5429e85050f66169c2dc82ff0372082c37287d100ae1f3c2de85270d6e1aec4de80b10d16015422c8537145a2734270834d0b0210bc23885e509321cc405a86df024e12cc3024057809a1f5410589bd0f9a21ea026c7b30b4e16e417f81b905b61c3c02687db033a1f3a02ac7b30b4e16e417f88410faa01343ed87cf0a1e1682025c97908a20172012c67d004900de18b805480530abc00282ac803f1e6c16a80b30e99006e45c85ba802f005c00d87d8802f005c3ea845912f21f6a00dc02d00961f7c00d8029002e1f544d686b70d16242443d85010fb6137422c80dd0326067400f834d145a06bc04c82b102ce164c3ab401f81ba24dc217842b0986102401b8119003e01c402b401b802e03bc3ea4017805a006c00b805900be1f6a02cc7d70052058a00bc017033a1f6a00bc02d002e006e07387de802f1f643e7801b005a117c1a986e50f9600a42d2859f0a02013429e89ad035e1ac435b82b113ee026431c886d0d160a1414882930f361a9426f89df0f660c8c00b87db099e04e417082e313b61d340db839d044a048c398401b805a035439880b10fb20d4c22f80e70fbe00a4244859f0a020bbc29e801a805300a444e80590f660c0c398839d03ba0af2014c76b0b720c5c01482750e61)) (q (ReplayFast.packedGroup 4 0x240008781059e0042004c79b002200243ec80170f9e0d4c0008781017a18cc05c8665001a01a441f80ad00c200b43ef40098012005e48b804480130024008c0130e1d0026004801e8003001c00b802501422614000807f004e023c35280a300a5000601280a1130a009c147804d000e073c03880230d4a0044054803700021f7a012c04d11ae007a011c02500461a92012c0df0049008e0668024803f00bc00f87dc803714243e740198f9e00ac3ef401581c20092009c02100260054027801700e5005601f859c8027005402180490a7a008c2d280650d761a0435b868b0cc61ac443681ef003611fc0208073081a00642cf850100ae01ec03586eb0de609044e684af02da01442f4801280330084082843b0062014425780eb04aa00e200ac0210fbe008c02180190a7a169405d804100e6008400a89ad0d6e1a2c019874d0372244c0528a48802b0ef405f803d00b2034c00a8471023e1f3c0238353013e1d3200cc04100e6008400c80330e99012601087de8087010c011840d014e01da011c04900421f7c00e802310810126010804908b21f52024c5b90042012400b87d50f0201e406080d7017e215402c842f11420d3402d807706c61ae43a6801900aa0254036405b8042005c3c0853d135a1adc345805b0a0a056a03cc021002e) (q (ReplayFast.packedGroup 3 0x2c00487df00061f6400b8001003a02dc22a800500e6001c00c8697108600ec025801502f90016000801d08b2294a001c00d0e9a006c001800f0d49000e000801d06ca000c002808c8037000400e84550c66019c22c870f00fa007a001c001003a1164387800906ca000c243400f80ce000400e84550c66017402f806104ca003c204806f053614c200bc001003a115405b80090036002e005874c8007001c22a863300ce0174001806300be10b42968034801b000400e8009016e002e31b800a801300443c080ad00221e04006800880230134000801d003e0a3c0144009802626f2000c01100121d3400084868013) (ReplayFast.packedGroup 0 0x843ee800100221e04001801314a9000e03a874c8003000400e80b70012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2080779 : (runProg 6 (evenMask 217) (s2080779,get4 s2080779 0) p2080779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h43 h51 h56 h58 h60 h63 h64 h92 h94 h96 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2080779 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4111 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z961,(R u57 Z2070 57),Z3372⟩,⟨Z334,(R (R Z1232 u96 96) u120 120),Z2342,Z3762⟩,⟨(R Z541 u107 107),Z1509,Z2647,Z3936⟩,⟨Z777,Z1824,(R u57 Z2926 57),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4148 u51 51),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1023,Z2152,Z3521⟩,⟨(R u1 Z404 1),Z1288,Z2372,Z3832⟩,⟨Z599,(R u63 Z1563 63),Z2700,(R Z3955 u51 51)⟩,⟨(R u65 Z843 65),Z1869,(R (R Z3104 u92 92) u122 122),Z4038⟩⟩,⟨⟨Z162,Z1115,(R u43 Z2227 43),Z3614⟩,⟨Z458,(R (R Z1389 u92 92) u123 123),(R Z2461 u64 64),Z3881⟩,⟨Z667,(R u37 (R u1 Z1672 1) 37),(R u56 Z2766 56),(R Z3977 u60 60)⟩,⟨Z884,(R u37 Z1913 37),(R Z3183 u58 58),Z4058⟩⟩,⟨⟨(R Z269 u5 5),(R u71 Z1171 71),Z2269,Z3708⟩,⟨Z485,Z1469,(R Z2563 u58 58),Z3907⟩,⟨(R u7 Z719 7),Z1753,(R u63 (R u56 Z2808 56) 63),(R Z3996 u60 60)⟩,⟨Z909,(R u101 (R u71 Z1997 71) 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4121,(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,(R u121 Z2100 121),Z3385⟩,⟨(R u7 Z342 7),(R u57 Z1242 57),Z2348,Z3776⟩,⟨(R u28 Z552 28),Z1513,(R u56 Z2666 56),Z3942⟩,⟨Z785,Z1841,(R u121 Z2939 121),Z4023⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4155 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1051,(R Z2166 u122 122),Z3563⟩,⟨(R u65 Z422 65),(R Z1313 u58 58),Z2376,Z3854⟩,⟨(R Z621 u5 5),Z1574,(R u37 Z2716 37),Z3961⟩,⟨(R u65 Z853 65),(R u101 Z1890 101),(R u63 (R u57 Z3116 57) 63),Z4043⟩⟩,⟨⟨Z182,(R Z1127 u94 94),Z2234,Z3619⟩,⟨Z469,(R Z1393 u123 123),Z2486,Z3885⟩,⟨Z685,(R u101 (R u65 Z1703 65) 101),Z2772,Z3982⟩,⟨Z894,(R u101 Z1936 101),Z3192,Z4063⟩⟩,⟨⟨Z293,Z1182,Z2299,Z3715⟩,⟨Z490,(R Z1494 u94 94),Z2580,Z3914⟩,⟨(R u71 Z739 71),Z1760,(R (R Z2857 u120 120) u127 127),Z4001⟩,⟨Z913,Z2022,Z3319,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4127 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1006,(R Z2138 u58 58),Z3430⟩,⟨(R u71 Z366 71),(R u121 Z1268 121),Z2361,Z3783⟩,⟨Z576,Z1517,Z2682,Z3946⟩,⟨Z802,Z1848,(R u121 Z2943 121),Z4028⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4165 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1067,(R u43 Z2175 43),Z3570⟩,⟨Z440,(R (R Z1338 u92 92) u122 122),(R u63 Z2392 63),Z3873⟩,⟨Z635,(R (R Z1604 u96 96) u127 127),(R u101 Z2740 101),(R Z3965 u96 96)⟩,⟨Z868,(R u101 Z1896 101),(R u121 Z3137 121),Z4048⟩⟩,⟨⟨Z186,(R u7 Z1145 7),Z2261,Z3651⟩,⟨Z476,(R u28 Z1399 28),(R u121 Z2516 121),Z3898⟩,⟨(R Z703 u94 94),Z1724,Z2796,Z3986⟩,⟨Z901,(R u101 Z1940 101),(R (R Z3209 u94 94) u122 122),(R Z4068 u96 96)⟩⟩,⟨⟨(R u71 Z320 71),(R u56 Z1195 56),Z2329,Z3722⟩,⟨(R u43 Z503 43),(R Z1498 u94 94),(R Z2591 u122 122),Z3922⟩,⟨Z758,Z1765,(R u56 Z2875 56),Z4007⟩,⟨Z917,Z2029,Z3327,(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4135 u51 51),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1019,(R Z2143 u58 58),Z3477⟩,⟨(R u71 Z370 71),(R u121 Z1276 121),Z2368,Z3828⟩,⟨(R Z595 u92 92),Z1553,Z2689,Z3950⟩,⟨(R u1 Z828 1),Z1865,(R (R Z3099 u122 122) u123 123),Z4034⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1098,(R (R u43 Z2196 43) u59 59),Z3589⟩,⟨Z450,(R u28 Z1347 28),Z2435,Z3877⟩,⟨(R Z651 u69 69),(R u28 Z1612 28),Z2758,Z3971⟩,⟨Z879,(R u101 (R Z1904 u69 69) 101),Z3158,Z4053⟩⟩,⟨⟨Z247,(R u71 Z1163 71),Z2265,Z3663⟩,⟨Z480,(R u28 Z1406 28),(R u121 Z2529 121),Z3903⟩,⟨(R u7 Z710 7),Z1732,(R Z2800 u120 120),Z3990⟩,⟨Z905,(R u37 (R u7 Z1971 7) 37),(R u63 Z3231 63),(R Z4073 u96 96)⟩⟩,⟨⟨(R u71 Z330 71),(R u56 Z1201 56),Z2335,Z3758⟩,⟨Z520,Z1504,(R Z2642 u123 123),(R Z3929 u51 51)⟩,⟨Z771,(R Z1817 u107 107),(R (R u56 Z2885 56) u64 64),(R Z4014 u60 60)⟩,⟨Z950,Z2055,Z3337,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4112,(R u65 Z19 65),(R u65 Z19 65)⟩,Z964,(R u57 Z2074 57),Z3378⟩,⟨(R u7 Z338 7),(R (R Z1233 u96 96) u120 120),Z2343,Z3763⟩,⟨(R Z545 u107 107),Z1510,(R u56 Z2659 56),Z3939⟩,⟨Z778,Z1825,(R u57 Z2927 57),Z4020⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4150 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1030,Z2156,Z3524⟩,⟨(R u65 Z415 65),(R u28 Z1290 28),Z2373,Z3833⟩,⟨Z605,(R u63 Z1566 63),(R u37 Z2703 37),(R Z3957 u60 60)⟩,⟨(R u65 Z845 65),Z1870,Z3105,Z4039⟩⟩,⟨⟨Z178,Z1121,(R u43 Z2228 43),Z3615⟩,⟨Z459,(R (R Z1390 u92 92) u123 123),Z2477,Z3882⟩,⟨Z675,(R u37 (R u1 Z1678 1) 37),(R u56 Z2768 56),Z3978⟩,⟨Z885,(R u101 Z1932 101),(R (R Z3184 u58 58) u64 64),Z4059⟩⟩,⟨⟨Z284,(R u71 Z1172 71),(R Z2270 u107 107),Z3710⟩,⟨Z486,Z1470,(R Z2565 u58 58),Z3908⟩,⟨(R u7 Z722 7),Z1755,(R u63 (R u56 Z2815 56) 63),Z3997⟩,⟨Z910,(R u101 (R u71 Z1999 71) 101),Z3302,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4122 u51 51),(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R Z2112 u107 107),Z3390⟩,⟨(R u7 Z343 7),(R u57 Z1248 57),Z2356,Z3778⟩,⟨(R u28 Z558 28),Z1514,Z2675,Z3943⟩,⟨Z791,Z1844,(R u121 Z2940 121),Z4024⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4156,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1054,(R Z2167 u122 122),Z3564⟩,⟨(R u65 Z424 65),Z1322,Z2382,Z3861⟩,⟨Z626,Z1590,(R u37 Z2719 37),Z3962⟩,⟨(R u65 Z856 65),(R u101 Z1891 101),(R u63 (R u57 Z3117 57) 63),Z4044⟩⟩,⟨⟨Z183,(R Z1128 u94 94),Z2236,Z3620⟩,⟨Z470,(R u28 Z1395 28),Z2488,Z3886⟩,⟨(R Z699 u94 94),(R u101 (R u65 Z1704 65) 101),Z2784,Z3983⟩,⟨Z895,(R u101 Z1937 101),Z3198,(R Z4065 u96 96)⟩⟩,⟨⟨(R u7 Z304 7),(R u56 Z1191 56),(R u101 Z2307 101),Z3716⟩,⟨Z491,(R Z1495 u94 94),Z2583,Z3915⟩,⟨(R u71 Z742 71),Z1761,(R u56 Z2862 56),(R Z4002 u96 96)⟩,⟨Z914,(R u56 Z2023 56),Z3321,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4129,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1012,(R Z2140 u58 58),Z3449⟩,⟨(R u71 Z367 71),(R u121 Z1270 121),Z2365,Z3823⟩,⟨Z579,Z1518,Z2683,Z3947⟩,⟨(R Z808 u96 96),Z1850,(R u121 Z2944 121),(R Z4029 u51 51)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1072 u69 69),(R (R u43 Z2191 43) u59 59),Z3572⟩,⟨Z444,(R (R Z1339 u94 94) u122 122),(R u63 (R u43 Z2394 43) 63),Z3874⟩,⟨Z637,(R u28 Z1607 28),Z2748,Z3967⟩,⟨Z873,(R u101 Z1898 101),(R u121 Z3138 121),(R Z4050 u96 96)⟩⟩,⟨⟨Z187,(R u7 Z1148 7),Z2262,Z3653⟩,⟨Z477,(R u28 Z1400 28),(R u121 Z2519 121),Z3899⟩,⟨(R Z704 u94 94),Z1726,Z2797,Z3987⟩,⟨Z902,(R u101 Z1941 101),(R (R Z3210 u94 94) u122 122),(R Z4069 u96 96)⟩⟩,⟨⟨(R u71 Z321 71),(R u56 Z1197 56),Z2330,Z3733⟩,⟨(R u43 Z506 43),Z1501,(R Z2592 u122 122),Z3926⟩,⟨Z761,(R Z1788 u51 51),(R (R u56 Z2880 56) u64 64),Z4008⟩,⟨Z945,(R u56 Z2030 56),Z3328,(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4137 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1020 u92 92),Z2145,Z3495⟩,⟨Z386,(R u121 Z1277 121),Z2369,Z3829⟩,⟨(R Z596 u92 92),(R u63 Z1557 63),Z2693,Z3951⟩,⟨(R u1 Z830 1),Z1866,(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4035 u96 96)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1102,Z2223,Z3596⟩,⟨Z453,(R Z1367 u59 59),(R Z2456 u64 64),Z3878⟩,⟨Z652,(R u28 Z1618 28),Z2760,Z3973⟩,⟨Z880,Z1905,(R (R Z3179 u58 58) u64 64),Z4054⟩⟩,⟨⟨Z261,(R u71 Z1165 71),Z2266,Z3665⟩,⟨Z481,(R u28 Z1408 28),(R u121 Z2532 121),Z3904⟩,⟨(R u7 Z713 7),Z1749,(R Z2802 u120 120),Z3992⟩,⟨Z906,(R u37 (R u7 Z1973 7) 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R (R Z4074 u51 51) u96 96)⟩⟩,⟨⟨(R u71 Z331 71),(R u56 Z1202 56),Z2336,Z3759⟩,⟨Z522,Z1505,(R Z2644 u123 123),(R Z3930 u51 51)⟩,⟨Z772,Z1818,(R u57 Z2923 57),Z4015⟩,⟨Z952,(R Z2061 u120 120),Z3339,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4115,(R u65 Z21 65),(R u65 Z21 65)⟩,Z966,(R u57 (R u43 Z2076 43) 57),Z3382⟩,⟨(R u7 Z339 7),Z1235,Z2345,Z3764⟩,⟨Z546,Z1511,(R u56 Z2660 56),Z3940⟩,⟨Z779,Z1829,(R u57 Z2928 57),Z4021⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4151,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1046 u5 5),Z2158,Z3531⟩,⟨(R u65 Z418 65),(R u28 Z1291 28),Z2374,Z3835⟩,⟨Z606,(R u63 Z1568 63),(R u37 Z2710 37),Z3958⟩,⟨(R u65 Z847 65),(R u37 (R Z1888 u5 5) 37),(R u63 (R u57 Z3106 57) 63),Z4040⟩⟩,⟨⟨Z179,(R Z1123 u94 94),(R u43 Z2230 43),Z3617⟩,⟨Z460,(R (R Z1391 u92 92) u123 123),Z2481,Z3883⟩,⟨Z678,(R u101 (R u65 Z1692 65) 101),Z2770,Z3980⟩,⟨Z891,(R u101 Z1933 101),Z3186,(R Z4060 u51 51)⟩⟩,⟨⟨Z287,(R u71 Z1174 71),(R Z2271 u107 107),Z3712⟩,⟨Z487,Z1472,(R Z2567 u58 58),(R Z3909 u96 96)⟩,⟨(R u7 Z723 7),Z1758,Z2845,Z3999⟩,⟨Z911,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4123 u51 51),(R u65 Z26 65),(R u65 Z26 65)⟩,Z993,Z2117,Z3425⟩,⟨(R u71 Z363 71),(R u57 Z1254 57),Z2358,Z3780⟩,⟨Z573,Z1515,Z2677,Z3944⟩,⟨Z795,Z1846,(R u121 Z2941 121),Z4025⟩⟩,⟨⟨⟨Z87,(R (R Z4159 u51 51) u60 60),Z87,Z87⟩,Z1058,(R Z2168 u122 122),Z3566⟩,⟨(R u65 Z428 65),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u43 Z2383 43),Z3866⟩,⟨Z628,Z1591,(R u101 Z2729 101),Z3963⟩,⟨Z859,(R u101 Z1892 101),(R u63 (R u57 Z3118 57) 63),(R Z4045 u51 51)⟩⟩,⟨⟨Z184,Z1129,Z2238,Z3645⟩,⟨Z472,(R u28 Z1396 28),(R u57 Z2493 57),Z3895⟩,⟨(R Z701 u94 94),Z1712,Z2786,(R Z3984 u96 96)⟩,⟨Z897,(R u101 Z1938 101),(R (R Z3206 u94 94) u122 122),(R Z4066 u96 96)⟩⟩,⟨⟨(R u7 Z314 7),Z1193,(R u101 Z2311 101),Z3718⟩,⟨Z493,(R Z1496 u94 94),(R Z2588 u122 122),Z3916⟩,⟨(R u71 Z745 71),Z1762,(R u56 Z2863 56),Z4004⟩,⟨Z915,(R u56 Z2025 56),Z3322,(R Z4093 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4133,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1017 u92 92),(R Z2141 u58 58),Z3458⟩,⟨(R u71 Z368 71),(R u121 Z1271 121),Z2366,Z3826⟩,⟨Z581,Z1519,Z2687,Z3948⟩,⟨(R Z809 u96 96),Z1853,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4031 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1074 u69 69),(R (R u43 Z2193 43) u59 59),Z3575⟩,⟨Z446,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u63 (R u43 Z2401 43) 63),Z3875⟩,⟨Z644,Z1609,Z2753,Z3968⟩,⟨Z875,(R u101 Z1899 101),(R u121 Z3149 121),Z4051⟩⟩,⟨⟨Z189,(R u7 Z1149 7),Z2263,Z3654⟩,⟨Z478,(R u28 Z1402 28),(R u121 Z2523 121),Z3900⟩,⟨Z705,Z1728,Z2798,Z3988⟩,⟨Z903,Z1957,(R u63 Z3225 63),(R Z4070 u96 96)⟩⟩,⟨⟨(R u71 Z327 71),Z1199,Z2332,Z3739⟩,⟨(R u43 Z512 43),Z1502,Z2624,Z3927⟩,⟨Z768,(R Z1813 u107 107),(R (R u56 Z2881 56) u64 64),Z4010⟩,⟨Z947,(R u56 Z2031 56),Z3331,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4138,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1021 u92 92),Z2148,Z3515⟩,⟨Z387,(R u121 Z1279 121),Z2370,Z3830⟩,⟨(R Z597 u92 92),(R u63 Z1560 63),(R Z2696 u120 120),Z3953⟩,⟨Z833,Z1867,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4036⟩⟩,⟨⟨Z157,Z1109,(R u43 Z2224 43),Z3609⟩,⟨Z456,Z1384,(R Z2458 u64 64),Z3879⟩,⟨Z654,(R Z1630 u64 64),(R u56 Z2764 56),Z3974⟩,⟨Z882,(R u37 Z1907 37),(R (R Z3180 u58 58) u64 64),Z4055⟩⟩,⟨⟨Z264,(R u71 Z1167 71),Z2267,Z3670⟩,⟨Z482,(R u28 Z1411 28),Z2541,Z3905⟩,⟨(R u7 Z714 7),Z1750,(R Z2803 u120 120),Z3993⟩,⟨Z907,(R u37 (R u7 Z1974 7) 37),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R (R Z4076 u60 60) u96 96)⟩⟩,⟨⟨(R u71 Z332 71),Z1209,Z2340,Z3760⟩,⟨Z525,Z1506,(R Z2645 u123 123),(R Z3933 u60 60)⟩,⟨Z773,Z1819,(R u57 Z2924 57),Z4017⟩,⟨Z954,Z2064,Z3352,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4119,(R u65 Z22 65),(R u65 Z22 65)⟩,Z968,(R u121 Z2096 121),Z3384⟩,⟨(R u7 Z341 7),(R u57 Z1239 57),Z2346,Z3775⟩,⟨(R u28 Z549 28),Z1512,Z2663,Z3941⟩,⟨Z780,Z1831,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4022⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4153 u51 51),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1049 u5 5),(R Z2164 u122 122),Z3534⟩,⟨(R u65 Z421 65),(R u28 Z1302 28),Z2375,Z3837⟩,⟨Z609,(R u63 Z1569 63),(R u37 Z2712 37),Z3960⟩,⟨(R u65 Z849 65),(R u101 Z1889 101),(R u57 Z3112 57),Z4041⟩⟩,⟨⟨Z181,(R Z1126 u94 94),(R u43 Z2232 43),Z3618⟩,⟨Z467,(R (R Z1392 u92 92) u123 123),Z2483,Z3884⟩,⟨Z682,(R u101 (R u65 Z1698 65) 101),Z2771,Z3981⟩,⟨Z892,(R u101 Z1934 101),Z3187,(R Z4062 u60 60)⟩⟩,⟨⟨Z290,(R u71 Z1175 71),(R u37 Z2278 37),Z3713⟩,⟨Z488,Z1489,Z2574,(R Z3910 u96 96)⟩,⟨(R u71 Z736 71),Z1759,(R (R Z2856 u120 120) u127 127),Z4000⟩,⟨Z912,Z2011,(R (R (R Z3315 u96 96) u120 120) u127 127),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4126 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1000,Z2126,Z3427⟩,⟨(R u71 Z365 71),(R u121 Z1265 121),Z2359,Z3782⟩,⟨Z574,Z1516,Z2681,(R Z3945 u96 96)⟩,⟨Z797,Z1847,(R u121 Z2942 121),Z4027⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4160 u51 51),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1060,(R Z2169 u122 122),Z3568⟩,⟨Z436,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u63 (R u43 Z2388 43) 63),Z3868⟩,⟨Z631,(R (R Z1603 u96 96) u127 127),(R u101 Z2736 101),Z3964⟩,⟨Z864,(R u101 Z1895 101),(R u121 Z3136 121),(R Z4047 u60 60)⟩⟩,⟨⟨Z185,(R u7 Z1139 7),Z2241,Z3647⟩,⟨Z473,(R u28 Z1397 28),(R u57 Z2497 57),Z3896⟩,⟨(R Z702 u94 94),Z1723,Z2788,Z3985⟩,⟨Z899,(R u101 Z1939 101),(R (R Z3207 u94 94) u122 122),(R Z4067 u96 96)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1194,(R u101 Z2320 101),Z3719⟩,⟨(R u43 Z500 43),(R Z1497 u94 94),(R Z2589 u122 122),Z3920⟩,⟨(R u71 Z748 71),Z1763,(R u56 Z2869 56),Z4005⟩,⟨Z916,(R u56 Z2028 56),Z3325,(R Z4094 u51 51)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4134,Z35,Z35⟩,(R Z1018 u92 92),(R Z2142 u58 58),Z3469⟩,⟨(R u71 Z369 71),(R u121 Z1274 121),Z2367,Z3827⟩,⟨(R Z593 u92 92),Z1520,Z2688,Z3949⟩,⟨Z811,Z1854,Z3095,Z4032⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1076,(R (R u43 Z2194 43) u59 59),Z3578⟩,⟨Z447,Z1341,(R (R Z2434 u107 107) u127 127),Z3876⟩,⟨(R Z647 u69 69),(R u28 Z1611 28),(R u56 Z2754 56),Z3970⟩,⟨Z877,(R u101 Z1901 101),(R u121 Z3150 121),Z4052⟩⟩,⟨⟨Z190,(R u71 Z1161 71),Z2264,Z3658⟩,⟨Z479,(R u28 Z1405 28),(R u121 Z2525 121),Z3902⟩,⟨(R u7 Z707 7),Z1729,Z2799,Z3989⟩,⟨Z904,(R u37 (R u7 Z1962 7) 37),(R u63 Z3226 63),(R Z4072 u96 96)⟩⟩,⟨⟨(R u71 Z328 71),(R u56 Z1200 56),Z2333,Z3756⟩,⟨Z514,Z1503,(R Z2641 u123 123),Z3928⟩,⟨Z770,Z1814,(R (R u56 Z2884 56) u64 64),(R Z4012 u51 51)⟩,⟨Z948,Z2052,Z3333,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4147,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1022 u92 92),Z2150,Z3519⟩,⟨(R u1 Z398 1),(R u121 Z1280 121),Z2371,Z3831⟩,⟨(R Z598 u92 92),(R u63 Z1562 63),(R Z2699 u120 120),Z3954⟩,⟨(R u65 Z840 65),Z1868,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4037⟩⟩,⟨⟨Z160,Z1112,(R u43 Z2225 43),Z3613⟩,⟨Z457,(R Z1388 u92 92),(R Z2460 u64 64),Z3880⟩,⟨Z665,(R u37 (R u1 Z1666 1) 37),(R u56 Z2765 56),(R Z3975 u51 51)⟩,⟨Z883,(R u37 Z1912 37),(R (R Z3181 u58 58) u64 64),Z4056⟩⟩,⟨⟨Z267,(R u71 Z1169 71),Z2268,Z3707⟩,⟨Z483,Z1447,(R Z2562 u58 58),Z3906⟩,⟨(R u7 Z716 7),Z1752,Z2806,(R Z3994 u51 51)⟩,⟨Z908,(R u101 (R u71 Z1988 71) 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z4077 u96 96)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1220,Z2341,Z3761⟩,⟨Z531,Z1507,(R Z2646 u123 123),(R Z3934 u60 60)⟩,⟨Z774,Z1823,(R u57 Z2925 57),Z4018⟩,⟨Z958,(R u57 (R u43 Z2067 43) 57),Z3353,(R Z4109 u51 51)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2080779 ok2080779)
