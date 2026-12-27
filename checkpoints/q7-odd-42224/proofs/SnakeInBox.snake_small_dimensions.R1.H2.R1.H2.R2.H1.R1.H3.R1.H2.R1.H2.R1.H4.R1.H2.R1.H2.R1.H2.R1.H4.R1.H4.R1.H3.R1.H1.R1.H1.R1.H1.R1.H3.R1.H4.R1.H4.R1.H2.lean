import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (lf 6912598055) (lf 99135754527523827993837576) (lf 57731273498665)) (node (node (lf 918820095555379332) (lf 3359091) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707709974640019669132) (lf 123709085524113) (lf 7449960495)) (node (node (lf 2214764553) (lf 125354795368476) (lf 2214764553) (lf 2214764553)) (lf 1531963) (lf 14832853147) (lf 141304224768221)) (node (node (lf 53330676293663) (lf 15435874371) (lf 53330676293663) (lf 53330676293663)) (lf 1581121) (lf 141302345490641) (lf 3375385))) (node (node (node (lf 4630618117) (lf 3457357) (lf 4630618117) (lf 4630618117)) (lf 10920940892388331929636) (lf 1679555) (lf 128108474212521)) (node (node (lf 5435957261) (lf 3359103) (lf 5435957261) (lf 5435957261)) (lf 12819226795) (lf 51133264076869) (lf 1007715)) (node (node (lf 102815008792731) (lf 16644374568) (lf 102815008792731) (lf 102815008792731)) (lf 35738222026781) (lf 68725718556749) (lf 7449862207)) (node (node (lf 1008911880453079184) (lf 15033172047) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 141300197630113) (lf 6913024035) (lf 3227943))) (node (node (node (lf 319495) (lf 3195229) (lf 319495) (lf 319495)) (lf 10994736874783114616866) (lf 7315628109) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 12886007872) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416572945) (lf 990910679573102740) (lf 16645021926)) (node (node (lf 121506840682651) (lf 13087752250) (lf 121506840682651) (lf 121506840682651)) (lf 106115557187757) (lf 139103322218701) (lf 3195139)) (node (node (lf 24741763391523) (lf 126458870415456) (lf 24741763391523) (lf 24741763391523)) (lf 55530236715013) (lf 13134568226422340206628) (lf 3391797))) (node (node (node (lf 79791760605864921497911300) (lf 3359079) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 90673421238059478307651620) (lf 647239) (lf 139104127590605)) (node (node (lf 237589) (lf 15436144742) (lf 237589) (lf 237589)) (lf 4093943829) (lf 6510288969) (lf 1007723)) (node (node (lf 6375612447) (lf 123158187999296) (lf 6375612447) (lf 6375612447)) (lf 35738356244511) (lf 778331) (lf 3211529)) (node (lf 125905692565667) (lf 7822338331541218279556) (lf 1892455) (lf 3178813)))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 1335429) (lf 1335429)) (lf 127005338443943) (lf 128107668906183) (lf 7047258185)) (node (node (lf 1187975) (lf 3539315) (lf 1187975) (lf 1187975)) (lf 7449485359) (lf 1728595) (lf 131407076245678)) (node (node (lf 153937533730824) (lf 94569274638376) (lf 153937533730824) (lf 153937533730824)) (lf 105015911211163) (lf 53332555817045) (lf 139105067049149)) (node (node (lf 53328528777233) (lf 16912449603) (lf 53328528777233) (lf 53328528777233)) (lf 11806208975238779502624) (lf 141302345375905) (lf 3490073))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (lf 11342766245) (lf 1925327) (lf 1925227)) (node (node (lf 5436219409) (lf 3473791) (lf 5436219409) (lf 5436219409)) (lf 16040583343) (lf 12544200348022960848916) (lf 2056439)) (node (node (lf 102815008776339) (lf 11543273516) (lf 102815008776339) (lf 102815008776339)) (lf 33539064438813) (lf 105181121531399715726983196) (lf 210014103650366)) (node (node (lf 2886000675) (lf 15435874383) (lf 2886000675) (lf 2886000675)) (lf 581699) (lf 15772475619) (lf 3424553))) (node (node (node (lf 1368199) (lf 3408225) (lf 1368199) (lf 1368199)) (lf 129204227498147) (lf 14832771277) (lf 68726792478765)) (node (node (lf 10134659219) (lf 13422878792) (lf 10134659219) (lf 10134659219)) (lf 91880723694654925561987088) (lf 188022797303878) (lf 16712130793)) (node (node (lf 121506572230797) (lf 116560715481146) (lf 121506572230797) (lf 121506572230797)) (lf 139100906021037) (lf 121510330736797) (lf 3293443)) (node (node (lf 6778298403) (lf 16644866148) (lf 6778298403) (lf 6778298403)) (lf 97926090784102505085681668) (lf 130307766132963) (lf 3522869))) (node (node (node (lf 900799099506311300) (lf 3506535) (lf 900799099506311300) (lf 900799099506311300)) (lf 97318390292621) (lf 1695943) (lf 1135037413930598604)) (node (node (lf 696341) (lf 16912539772) (lf 696341) (lf 696341)) (lf 20669825044) (lf 136904298930377) (lf 16980599003)) (node (node (lf 10805829787) (lf 138551351017536) (lf 10805829787) (lf 10805829787)) (lf 4362592303) (lf 122610177917086) (lf 3260685)) (node (lf 125905692565637) (lf 6912811079) (lf 13208364209916567371814) (lf 3326269)))) (node (node (node (node (lf 1335443) (lf 3539273) (lf 1335443) (lf 1335443)) (lf 1035923583082487942) (lf 7969930299079227113608) (lf 136904835916005)) (node (node (lf 1302663) (lf 3219847) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 745555) (lf 7449747505)) (node (node (lf 32437539397651) (lf 13087604776) (lf 32437539397651) (lf 32437539397651)) (lf 9224227824150620029098) (lf 51133398294557) (lf 139104127525053)) (node (node (lf 87046201075363972919820304) (lf 116561655005256) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12953575585) (lf 9445746397716005126304) (lf 3277083))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (lf 15637749925) (lf 1053962173398220994) (lf 7449960491)) (node (node (lf 11879456909) (lf 10470088732) (lf 11879456909) (lf 11879456909)) (lf 3288719401) (lf 121510330785989) (lf 2056419)) (node (node (lf 981886983952621714) (lf 116559775957036) (lf 981886983952621714) (lf 981886983952621714)) (lf 8389140541) (lf 139103322218715) (lf 141304224555201)) (node (node (lf 12013838499) (lf 16912449615) (lf 12013838499) (lf 12013838499)) (lf 1630403) (lf 59930162520133) (lf 3195179))) (node (node (node (lf 22541129293829) (lf 3514795) (lf 22541129293829) (lf 22541129293829)) (lf 129205167022243) (lf 15906480325) (lf 8389501005)) (node (node (lf 12013756563) (lf 1695879) (lf 12013756563) (lf 12013756563)) (lf 106114751766697) (lf 5973385289) (lf 17249018073)) (node (node (lf 6936696433977169445004) (lf 16644522042) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472861) (lf 8265136760400524181660) (lf 3449251)) (node (node (lf 2751766533) (lf 16913465468) (lf 2751766533) (lf 2751766533)) (lf 125907840344261) (lf 130307766132901) (lf 3473719))) (node (node (node (lf 42334217805837) (lf 3457387) (lf 42334217805837) (lf 42334217805837)) (lf 130304007577765) (lf 5436448841) (lf 1135037413527748780)) (node (node (lf 5704425477) (lf 105563585773596) (lf 5704425477) (lf 5704425477)) (lf 2539582) (lf 6376104027) (lf 2072701)) (node (node (lf 12819095707) (lf 1695811) (lf 12819095707) (lf 12819095707)) (lf 516155) (lf 53332689952801) (lf 3260687)) (node (lf 1026915284114751620) (lf 1646665) (lf 9076870068535266394278) (lf 3440961)))) (node (node (node (node (lf 1089541) (lf 3260747) (lf 1089541) (lf 1089541)) (lf 57727112241189) (lf 8560262142083443753096) (lf 136904835915945)) (node (node (lf 1695919) (lf 3441021) (lf 1695919) (lf 1695919)) (lf 11879702695) (lf 14698569875) (lf 13577299093589848621104)) (node (node (lf 10404224882845128286226) (lf 116559507521576) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9224227823600260169882) (lf 53332555767837) (lf 1139548160517701820)) (node (node (lf 123705863938193) (lf 16644636744) (lf 123705863938193) (lf 123705863938193)) (lf 17248559293) (lf 6913040483) (lf 3440927))) (node (node (node (lf 13221798021) (lf 3473751) (lf 13221798021) (lf 13221798021)) (lf 32438613270563) (lf 7315529805) (lf 16846266603)) (node (node (lf 14026940553) (lf 11543830572) (lf 14026940553) (lf 14026940553)) (lf 3288703017) (lf 990910679573217476) (lf 1859763)) (node (node (lf 85837127537679366701088780) (lf 16644407340) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 8389107757) (lf 139103053766813) (lf 141304157438144)) (node (node (lf 15235080355) (lf 126458065109076) (lf 15235080355) (lf 15235080355)) (lf 46734412161093) (lf 59930430971941) (lf 3457325))) (node (node (node (lf 40134925950981) (lf 3424613) (lf 40134925950981) (lf 40134925950981)) (lf 26941055131685) (lf 15906480269) (lf 59930162339885)) (node (node (lf 172051) (lf 15033491552) (lf 172051) (lf 172051)) (lf 864788446912512144) (lf 729161) (lf 1024123)) (node (node (lf 8117414155484147122316) (lf 109964048269376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1135012671898730652) (lf 6510338139) (lf 3514795)) (node (lf 6778363941) (lf 125908377247941) (lf 1062977070778040484) (lf 3391803))) (node (node (node (lf 95118293082253) (lf 3441009) (lf 95118293082253) (lf 95118293082253)) (lf 6936768500368374268044) (lf 5436416017) (lf 7449960495)) (node (node (lf 116558702747794) (lf 10469629980) (lf 116558702747794) (lf 116558702747794)) (lf 16711688361) (lf 104576584825608357357961242) (lf 1711436586065559612)) (node (node (lf 1318945) (lf 15033172035) (lf 1318945) (lf 1318945)) (lf 516127) (lf 12986944728738600517664) (lf 3490065)) (node (lf 3154452519) (lf 57729259986953) (lf 9076870067985174806694) (lf 3547567))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811084653856798556166) (lf 99135754527527676485877768) (lf 7047274569)) (node (node (lf 918828891648401540) (lf 3391859) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 1008921229322191048) (lf 131407411994799)) (node (node (lf 153933775536136) (lf 126454307012636) (lf 153933775536136) (lf 153933775536136)) (lf 11585104751533025091626) (lf 14967070875) (lf 141304224768189)) (node (node (lf 2214830097) (lf 15436636262) (lf 2214830097) (lf 2214830097)) (lf 35738356260897) (lf 141302345474257) (lf 3408153))) (node (node (node (lf 2483200005) (lf 3490125) (lf 2483200005) (lf 2483200005)) (lf 10920940888539839889416) (lf 1794253) (lf 136904835670185)) (node (node (lf 2214731785) (lf 3383707) (lf 2214731785) (lf 2214731785)) (lf 16040452267) (lf 12544200349672429731908) (lf 1007699)) (node (node (lf 102814874558611) (lf 138549740404776) (lf 102814874558611) (lf 102814874558611)) (lf 4094124077) (lf 68725718556701) (lf 210014909087838)) (node (node (lf 1335331) (lf 15034081376) (lf 1335331) (lf 1335331)) (lf 9445602264933595480224) (lf 15504023779) (lf 3309863))) (node (node (node (lf 581639) (lf 3277149) (lf 581639) (lf 581639)) (lf 10994736881380318601250) (lf 6241755149) (lf 7315742821)) (node (node (lf 1204243) (lf 1105987) (lf 1204243) (lf 1204243)) (lf 4362477609) (lf 1540282755513466950) (lf 141303956300009)) (node (node (lf 86322065875085) (lf 109963645616186) (lf 86322065875085) (lf 86322065875085)) (lf 106115557187741) (lf 123709890863261) (lf 3227907)) (node (node (lf 2751766563) (lf 16644833376) (lf 2751766563) (lf 2751766563)) (lf 55531042086981) (lf 13134550210374361710628) (lf 3424565))) (node (node (node (lf 110512261111941) (lf 3408231) (lf 110512261111941) (lf 110512261111941)) (lf 90673421238057828838834188) (lf 778319) (lf 139104127590573)) (node (node (lf 5704491029) (lf 2031623) (lf 5704491029) (lf 5704491029)) (lf 169328817504276) (lf 123709622493385) (lf 1007707)) (node (node (lf 6375596059) (lf 125357211287616) (lf 6375596059) (lf 6375596059)) (lf 4362592315) (lf 6376087583) (lf 3326217)) (node (lf 95119098552453) (lf 8412634141899923931268) (lf 61029808365639) (lf 3195197)))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1597573) (lf 1597573)) (lf 127005338427555) (lf 128107132035269) (lf 7047258153)) (node (node (lf 1302673) (lf 3252619) (lf 1302673) (lf 1302673)) (lf 3154468903) (lf 696403) (lf 7449976913)) (node (node (lf 1261056276323008520) (lf 102265856147496) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 138001528610971) (lf 68725987057755) (lf 141304224653533)) (node (node (lf 4362346513) (lf 16913031292) (lf 4362346513) (lf 4362346513)) (lf 1441187619047604256) (lf 9445746397716005191888) (lf 3522841))) (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (lf 11879653543) (lf 1794243) (lf 7449976939)) (node (node (lf 82209907429036952849055752) (lf 3506559) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8781505959783715651750) (lf 12544200349672429617172) (lf 2023651)) (node (node (lf 120409073901723) (lf 13087637548) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860077) (lf 105181121531399715726917660) (lf 1720442135247568958)) (node (node (lf 6644097059) (lf 15436734566) (lf 6644097059) (lf 6644097059)) (lf 680003) (lf 15504007331) (lf 3457321))) (node (node (node (lf 1630343) (lf 3440993) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 15906513101) (lf 8389501029)) (node (node (lf 10403094675) (lf 647175) (lf 10403094675) (lf 10403094675)) (lf 97318524526761) (lf 188022797254726) (lf 16712130777)) (node (node (lf 103914654638229) (lf 123157785346106) (lf 103914654638229) (lf 103914654638229)) (lf 139100906021021) (lf 139103053717661) (lf 3326211)) (node (node (lf 3020234789) (lf 138553766936676) (lf 3020234789) (lf 3020234789)) (lf 97926681079912863791333380) (lf 130307497681061) (lf 3359031))) (node (node (node (lf 900812293645844612) (lf 3539303) (lf 900812293645844612) (lf 900812293645844612)) (lf 130304007577771) (lf 1827023) (lf 1135037413930598572)) (node (node (lf 1946329093) (lf 92369446043676) (lf 1946329093) (lf 1946329093)) (lf 169328817504276) (lf 123159866671304) (lf 16980598971)) (node (node (lf 10805829783) (lf 13422362691) (lf 10805829783) (lf 10805829783)) (lf 4362592287) (lf 1843297) (lf 3162383)) (node (lf 774711505958748292) (lf 98531217785703672605851654) (lf 13208337187768711561254) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (lf 1035923583015338118) (lf 8560226109437932765320) (lf 128108608659657)) (node (node (lf 1433735) (lf 3375485) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 679955) (lf 7315529777)) (node (node (lf 50031738724379) (lf 109962437656616) (lf 50031738724379) (lf 50031738724379)) (lf 9224227824150620029082) (lf 68725718605853) (lf 1153060609606910172)) (node (node (lf 106113677910173) (lf 123158724870216) (lf 106113677910173) (lf 106113677910173)) (lf 17248559295) (lf 9445746397715736690848) (lf 3326235))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (lf 8560081976655523119240) (lf 1679437) (lf 109412288176133265261609002)) (node (node (lf 14026940557) (lf 11274616839) (lf 14026940557) (lf 14026940557)) (lf 4362477615) (lf 117112149942421) (lf 2056403)) (node (node (lf 1286173) (lf 123156845821996) (lf 1286173) (lf 1286173)) (lf 35738221912093) (lf 123709890977949) (lf 141303956119745)) (node (node (lf 15235063971) (lf 16913129596) (lf 15235063971) (lf 15235063971)) (lf 1728707) (lf 59930162520101) (lf 3244331))) (node (node (node (lf 40133315338245) (lf 3539297) (lf 40133315338245) (lf 40133315338245)) (lf 1053937981860438178) (lf 13758931085) (lf 8389500973)) (node (node (lf 7748434236364146507923) (lf 14227767303) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318390276241) (lf 729173) (lf 16712016089)) (node (node (lf 8117288054694580748428) (lf 138550948364346) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100905906333) (lf 9298167940976811278492) (lf 3457285)) (node (lf 6778331173) (lf 125908377215173) (lf 128108474179749) (lf 3506487))) (node (node (node (lf 9887652997286160605188) (lf 3285391) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 103915460010125) (lf 6510223437) (lf 1957999)) (node (node (lf 117108525670547) (lf 10469531676) (lf 117108525670547) (lf 117108525670547)) (lf 2539558) (lf 6241869907) (lf 68727731888189)) (node (node (lf 14966579355) (lf 1695939) (lf 14966579355) (lf 14966579355)) (lf 4228341807) (lf 53332555800657) (lf 3293455)) (node (lf 1026915284316102788) (lf 44535120453701) (lf 8781695141208057757862) (lf 3473729)))) (node (node (node (node (lf 872488965) (lf 3293515) (lf 872488965) (lf 872488965)) (lf 26940786663433) (lf 647245) (lf 128108608430249)) (node (node (lf 927837191354318982) (lf 3473789) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819243183) (lf 981901281160872082) (lf 1657385143260282928)) (node (node (lf 10404368998033204142098) (lf 123156577386536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1548349) (lf 68725987057741) (lf 1153060608667254972)) (node (node (lf 123708011454621) (lf 138551887888456) (lf 123708011454621) (lf 123708011454621)) (lf 12953460897) (lf 7181475939) (lf 3178785))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 58827831877675) (lf 6241755205) (lf 15906726059)) (node (node (lf 11879587985) (lf 12482723847) (lf 11879587985) (lf 11879587985)) (lf 35737416605713) (lf 990910679573217428) (lf 1728691)) (node (node (lf 85837127663781805736230924) (lf 138550008840236) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 8389107741) (lf 123709890928845) (lf 141303889002688)) (node (node (lf 15235113123) (lf 16644735060) (lf 15235113123) (lf 15235113123)) (lf 55530505183301) (lf 57731139018789) (lf 3178801))) (node (node (node (lf 2751602697) (lf 3457381) (lf 2751602697) (lf 2751602697)) (lf 33538393350187) (lf 8707854109071898083468) (lf 139104127639781)) (node (node (lf 5704425491) (lf 15301640199) (lf 5704425491) (lf 5704425491)) (lf 12550824099) (lf 53332287332425) (lf 8389615723)) (node (node (lf 8117414157133615890572) (lf 12885549120) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1135012671898615964) (lf 794719) (lf 3547567)) (node (lf 6778298373) (lf 117111747289221) (lf 1044961022799544484) (lf 3440955))) (node (node (node (lf 95118293049477) (lf 3457393) (lf 95118293049477) (lf 95118293049477)) (lf 8707709976289488486564) (lf 6510223377) (lf 909415)) (node (node (lf 116558232961156) (lf 13892812828) (lf 116558232961156) (lf 116558232961156)) (lf 1573032) (lf 14967087323) (lf 14020088513050138345532)) (node (node (lf 2214846493) (lf 15033983072) (lf 2214846493) (lf 2214846493)) (lf 106115691405487) (lf 12986944728738332016672) (lf 3358995)) (node (lf 56628003282983) (lf 99135754527527676485877828) (lf 1908841) (lf 3178821))))) (node (node (node (node (node (lf 1106053) (lf 3293511) (lf 1106053) (lf 1106053)) (lf 96218610196643) (lf 99135754527527676485861384) (lf 7047274537)) (node (node (lf 385055) (lf 3424627) (lf 385055) (lf 385055)) (lf 3288719399) (lf 941365585509941392) (lf 131407344877774)) (node (node (lf 153937533730836) (lf 16644276252) (lf 153937533730836) (lf 153937533730836)) (lf 11585104751533025091610) (lf 9224371956933029675162) (lf 139105067180253)) (node (node (lf 4362346525) (lf 2031683) (lf 4362346525) (lf 4362346525)) (lf 1441187619047702576) (lf 141302345441489) (lf 3424537))) (node (node (node (lf 4630683653) (lf 3342673) (lf 4630683653) (lf 4630683653)) (lf 10920940892388331929608) (lf 1925325) (lf 1049465172316979368)) (node (node (lf 3288473609) (lf 3408255) (lf 3288473609) (lf 3288473609)) (lf 12819226791) (lf 12544200349672429731860) (lf 811091)) (node (node (lf 120407060603027) (lf 102266124582956) (lf 120407060603027) (lf 120407060603027)) (lf 4094124061) (lf 68725718491165) (lf 210014909087806)) (node (node (lf 2617548835) (lf 15301640271) (lf 2617548835) (lf 2617548835)) (lf 1597507) (lf 15772459235) (lf 3375401))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (lf 102816082665643) (lf 100344827939109294114897932) (lf 8389501035)) (node (node (lf 1812111379) (lf 1597575) (lf 1812111379) (lf 1812111379)) (lf 3288670225) (lf 188022797303890) (lf 141303956299993)) (node (node (lf 103914386186389) (lf 12482895930) (lf 103914386186389) (lf 103914386186389)) (lf 139101174472891) (lf 139103322218653) (lf 3252619)) (node (node (lf 55528088969251) (lf 138553498501216) (lf 55528088969251) (lf 55528088969251)) (lf 55530505150469) (lf 13134568224772871192612) (lf 3473717))) (node (node (node (lf 110512261177481) (lf 3424615) (lf 110512261177481) (lf 110512261177481)) (lf 90673421238059478307602444) (lf 909391) (lf 130307497500845)) (node (node (lf 172037) (lf 2031751) (lf 172037) (lf 172037)) (lf 20670021668) (lf 136904298930389) (lf 1007675)) (node (node (lf 6375858207) (lf 126456722931776) (lf 6375858207) (lf 6375858207)) (lf 4362592303) (lf 778271) (lf 3178765)) (node (lf 125905692598437) (lf 8412670172895966150788) (lf 61029808136231) (lf 3244349)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (lf 783718705347707014) (lf 128107668971721) (lf 57731139051561)) (node (node (lf 1433745) (lf 3449251) (lf 1433745) (lf 1433745)) (lf 4228243499) (lf 6107603027) (lf 7449976881)) (node (node (lf 1269787) (lf 105564391079976) (lf 1269787) (lf 1269787)) (lf 138001260044443) (lf 53332555816989) (lf 141304224653501)) (node (node (lf 6509830161) (lf 13422420040) (lf 6509830161) (lf 6509830161)) (lf 1441187618913386528) (lf 8302034753247350751392) (lf 3195163))) (node (node (node (lf 13221568645) (lf 3473749) (lf 13221568645) (lf 13221568645)) (lf 11342766217) (lf 1925315) (lf 7315742763)) (node (node (lf 9731940489) (lf 3539327) (lf 9731940489) (lf 9731940489)) (lf 1450033) (lf 121510599237843) (lf 2023635)) (node (node (lf 120409073868947) (lf 109962706092076) (lf 120409073868947) (lf 120409073868947)) (lf 4362575917) (lf 105181121517887267174711324) (lf 141304224751841)) (node (node (lf 11208532131) (lf 2031695) (lf 11208532131) (lf 11208532131)) (lf 811075) (lf 15772442787) (lf 3506473))) (node (node (node (lf 1122313) (lf 3473761) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 14027432077) (lf 7315693645)) (node (node (lf 12013707411) (lf 1695751) (lf 12013707411) (lf 12013707411)) (lf 106114751783085) (lf 1777753) (lf 141303956185305)) (node (node (lf 103914386137229) (lf 125356808634426) (lf 103914386137229) (lf 103914386137229)) (lf 106115557073053) (lf 139103053652125) (lf 3350935)) (node (node (lf 24741763391493) (lf 16644882534) (lf 24741763391493) (lf 24741763391493)) (lf 97926681115943859833552900) (lf 125909316706469) (lf 3408183))) (node (node (node (lf 24740957921293) (lf 3359083) (lf 24740957921293) (lf 24740957921293)) (lf 130303739125925) (lf 1958095) (lf 1067481769849749676)) (node (node (lf 46731190509573) (lf 94568469331996) (lf 46731190509573) (lf 46731190509573)) (lf 169328817504276) (lf 136354476007624) (lf 16846250171)) (node (node (lf 12819112095) (lf 13423370312) (lf 12819112095) (lf 12819112095)) (lf 4228341807) (lf 53332690051161) (lf 3211535)) (node (lf 1026915284316102818) (lf 927851487757353094) (lf 13208364209916567142438) (lf 3375425)))) (node (node (node (node (lf 1597603) (lf 3195211) (lf 1597603) (lf 1597603)) (lf 1384489) (lf 8560262138234951729288) (lf 128108608659625)) (node (node (lf 1433759) (lf 3391869) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 14698586323) (lf 1657385143260479568)) (node (node (lf 50029859659795) (lf 11274936360) (lf 50029859659795) (lf 50029859659795)) (lf 9224227824150619963546) (lf 53332555767885) (lf 1153060609606910140)) (node (node (lf 123705863954589) (lf 125357748158536) (lf 123705863954589) (lf 123705863954589)) (lf 141300197744801) (lf 9445746396616225063072) (lf 3375389))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (lf 1400875) (lf 5436448837) (lf 16040960235)) (node (node (lf 10805715081) (lf 11275395112) (lf 10805715081) (lf 10805715081)) (lf 35737416605737) (lf 121510599237829) (lf 2056371)) (node (node (lf 51129505521691) (lf 125355869110316) (lf 51129505521691) (lf 51129505521691)) (lf 68723839311917) (lf 139103053766869) (lf 141304157634784)) (node (node (lf 11476983971) (lf 123159530176596) (lf 11476983971) (lf 11476983971)) (lf 1859779) (lf 55531981545509) (lf 3309867))) (node (node (node (lf 2751537157) (lf 3375461) (lf 2751537157) (lf 2751537157)) (lf 1053944579064422562) (lf 15906611405) (lf 7315497005)) (node (node (lf 1220629) (lf 14228185172) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 6510288969) (lf 1153058410315186392)) (node (node (lf 8117414157133615939732) (lf 12885450816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 864795044787617948) (lf 1826911) (lf 3482023)) (node (lf 55528088969221) (lf 117111478853765) (lf 130307497435301) (lf 3522871))) (node (node (node (lf 9887797112474236461060) (lf 3375473) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 130304812884133) (lf 6510223433) (lf 7449960551)) (node (node (lf 117108525670533) (lf 13087506460) (lf 117108525670533) (lf 117108525670533)) (lf 20804255782) (lf 6241869851) (lf 1711436586065690716)) (node (node (lf 14966841503) (lf 14227767363) (lf 14966841503) (lf 14966841503)) (lf 4228341791) (lf 53332555735073) (lf 3326223)) (node (lf 1368103) (lf 40136939708425) (lf 9076843046387410583718) (lf 3506497)))) (node (node (node (node (lf 2483101701) (lf 3342667) (lf 2483101701) (lf 2483101701)) (lf 57727112241161) (lf 12175328519692063703106) (lf 136904835899593)) (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 1744981) (lf 1657385142991847472)) (node (node (lf 10404369013426501156891) (lf 125355600674856) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4362575931) (lf 53332555702301) (lf 8255299647)) (node (node (lf 123708011454609) (lf 14227767375) (lf 123708011454609) (lf 123708011454609)) (lf 17248559281) (lf 6778806307) (lf 3211553))) (node (node (node (lf 1105927) (lf 3539287) (lf 1105927) (lf 1105927)) (lf 58827831894059) (lf 7315497029) (lf 16040943787)) (node (node (lf 14027071633) (lf 12483354682) (lf 14027071633) (lf 14027071633)) (lf 4362477613) (lf 972894631594852500) (lf 1126035161941164210)) (node (node (lf 88521223397525) (lf 105565599039546) (lf 88521223397525) (lf 88521223397525)) (lf 68723570745373) (lf 139103322218709) (lf 3162371)) (node (node (lf 8338730055520019054755) (lf 138552693194836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 55531042054213) (lf 59930162274341) (lf 3211569))) (node (node (node (lf 4899086345) (lf 3506533) (lf 4899086345) (lf 4899086345)) (lf 59926672416811) (lf 1695823) (lf 130307900350637)) (node (node (lf 1946329107) (lf 15301927012) (lf 1946329107) (lf 1946329107)) (lf 12550824083) (lf 6510288981) (lf 8389615707)) (node (node (lf 1302559) (lf 13893107776) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 6510338079) (lf 3383707)) (node (lf 95119098552483) (lf 125907840311429) (lf 1062975421309026468) (lf 3473723))) (node (node (node (lf 112711552966797) (lf 3482023) (lf 112711552966797) (lf 112711552966797)) (lf 8707655931444491223180) (lf 101553310987325458780586000) (lf 7449927727)) (node (node (lf 116558702747780) (lf 116558702215196) (lf 116558702747780) (lf 116558702747780)) (lf 2031784) (lf 14832853203) (lf 1711436585126035516)) (node (node (lf 4362346527) (lf 15301640259) (lf 4362346527) (lf 4362346527)) (lf 106115691405471) (lf 12986944727638820388896) (lf 3391763)) (node (lf 6912548903) (lf 99135164195684672269221896) (lf 7047274597) (lf 3195205))))) (node (node (node (node (node (lf 1204357) (lf 3375433) (lf 1204357) (lf 1204357)) (lf 127004935774371) (lf 128107132035271) (lf 57731273269289)) (node (node (lf 9961593105864873607174) (lf 3506547) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228259887) (lf 1008921229322190992) (lf 131407344681134)) (node (node (lf 153937533632520) (lf 138548935098396) (lf 153937533632520) (lf 153937533632520)) (lf 11585104751532957843482) (lf 1810525) (lf 139105067180221)) (node (node (lf 6509830173) (lf 2031811) (lf 6509830173) (lf 6509830173)) (lf 1441187619047702560) (lf 141302345441441) (lf 3473689))) (node (node (node (lf 78582687194285503361908741) (lf 3375445) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10920940892388331913224) (lf 1794255) (lf 1117020816129196200)) (node (node (lf 5435957257) (lf 3441023) (lf 5435957257) (lf 5435957257)) (lf 16040452263) (lf 12544182333624451366932) (lf 203417839222866)) (node (node (lf 120409073885339) (lf 105564659515436) (lf 120409073885339) (lf 120409073885339)) (lf 8389107771) (lf 105180088500219139439820828) (lf 210014908956734)) (node (node (lf 2885984291) (lf 15302516836) (lf 2885984291) (lf 2885984291)) (lf 565315) (lf 15369789603) (lf 3408169))) (node (node (node (lf 1237127) (lf 3375457) (lf 1237127) (lf 1237127)) (lf 102815948431523) (lf 14027432133) (lf 59930565189677)) (node (node (lf 1234031379621249043) (lf 13422362631) (lf 1234031379621249043) (lf 1234031379621249043)) (lf 4362477585) (lf 188022394601542) (lf 17249018103)) (node (node (lf 121506572230805) (lf 13893058618) (lf 121506572230805) (lf 121506572230805)) (lf 103916399599773) (lf 139103053717709) (lf 3285391)) (node (node (lf 3020202019) (lf 126459138850916) (lf 3020202019) (lf 3020202019)) (lf 55531042021381) (lf 13134568226422339960868) (lf 3506485))) (node (node (node (lf 756683911430455428) (lf 3457383) (lf 756683911430455428) (lf 756683911430455428)) (lf 97318390292645) (lf 1712335) (lf 139104127393965)) (node (node (lf 5704425477) (lf 16912449543) (lf 5704425477) (lf 5704425477)) (lf 20670021652) (lf 136903762026697) (lf 16980599019)) (node (node (lf 10551960982613844549658) (lf 16644571200) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 532543) (lf 123160269275294) (lf 3195149)) (node (lf 125905424130181) (lf 1630279) (lf 13208364209916567371846) (lf 3277117)))) (node (node (node (node (lf 1335431) (lf 3490121) (lf 1335431) (lf 1335431)) (lf 1035920284480454790) (lf 8560262142083443769540) (lf 7047028777)) (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (lf 7449468971) (lf 5704933395) (lf 7449944113)) (node (node (lf 32437673631771) (lf 11274838056) (lf 32437673631771) (lf 32437673631771)) (lf 7010609527555859234970) (lf 68725718605909) (lf 141304224522429)) (node (node (lf 6510092321) (lf 13893173320) (lf 6510092321) (lf 6510092321)) (lf 12953575601) (lf 9445746397716005191840) (lf 3244315))) (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (lf 11342749833) (lf 1925339) (lf 7449960547)) (node (node (lf 10805715085) (lf 10469212167) (lf 10805715085) (lf 10805715085)) (lf 3288719405) (lf 119311307530437) (lf 2023603)) (node (node (lf 981871590655615122) (lf 13892943916) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362575901) (lf 123709890978005) (lf 141304224751809)) (node (node (lf 11476967587) (lf 2031823) (lf 11476967587) (lf 11476967587)) (lf 1614019) (lf 1876069) (lf 3522857))) (node (node (node (lf 1140924421) (lf 3490145) (lf 1140924421) (lf 1140924421)) (lf 129205167055019) (lf 14832738501) (lf 7315693613)) (node (node (lf 14161191059) (lf 1105999) (lf 14161191059) (lf 14161191059)) (lf 106114751783081) (lf 6510288981) (lf 17249018089)) (node (node (lf 121506572181645) (lf 126456320278586) (lf 121506572181645) (lf 121506572181645)) (lf 139101174472877) (lf 9298167940976811344076) (lf 3416479)) (node (node (lf 55528357437477) (lf 138553901154406) (lf 55528357437477) (lf 55528357437477)) (lf 117111747322053) (lf 130307766132933) (lf 3424567))) (node (node (node (lf 24740957888517) (lf 3391851) (lf 24740957888517) (lf 24740957888517)) (lf 130303739125901) (lf 1712209) (lf 1135037413930401964)) (node (node (lf 5704491029) (lf 102265050841116) (lf 5704491029) (lf 5704491029)) (lf 20804255782) (lf 1794139) (lf 16846119099)) (node (node (lf 14966595743) (lf 647235) (lf 14966595743) (lf 14966595743)) (lf 4228341791) (lf 53332690051105) (lf 3244303)) (node (lf 1026913085091496068) (lf 1035941177349128326) (lf 9076870068535266394310) (lf 3408193)))) (node (node (node (node (lf 873787397950718084) (lf 3244363) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542605918217) (lf 8560262142083443769480) (lf 136904835915977)) (node (node (lf 1695903) (lf 3416479) (lf 1695903) (lf 1695903)) (lf 11879702699) (lf 14295916691) (lf 1657385143260479536)) (node (node (lf 50031738707987) (lf 13892911144) (lf 50031738707987) (lf 50031738707987)) (lf 9224218816401005428890) (lf 68725987057749) (lf 1153060609606779068)) (node (node (lf 106113677893777) (lf 126457259802696) (lf 106113677893777) (lf 106113677893777)) (lf 12953559201) (lf 1859683) (lf 3490077))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (lf 32438747504683) (lf 6241787981) (lf 15906726115)) (node (node (lf 11879456905) (lf 11543085063) (lf 11879456905) (lf 11879456905)) (lf 26941055115281) (lf 121510599237781) (lf 1859795)) (node (node (lf 51129505521677) (lf 126455380754476) (lf 51129505521677) (lf 51129505521677)) (lf 4094009373) (lf 121510733455517) (lf 141304157634752)) (node (node (lf 12013854883) (lf 125358553464916) (lf 12013854883) (lf 12013854883)) (lf 1613893) (lf 59930430971973) (lf 3440941))) (node (node (node (lf 4899020805) (lf 3391845) (lf 4899020805) (lf 4899020805)) (lf 1417261) (lf 14832738445) (lf 68726792429613)) (node (node (lf 1946329107) (lf 15033171975) (lf 1946329107) (lf 1946329107)) (lf 106114751733905) (lf 794713) (lf 2056315)) (node (node (lf 8117414157133615939724) (lf 13087801408) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1135012671898730668) (lf 6510338139) (lf 3490053)) (node (lf 3020201989) (lf 125907571875973) (lf 1062977070778040516) (lf 3359035))) (node (node (node (lf 95117487743109) (lf 3408241) (lf 95117487743109) (lf 95117487743109)) (lf 130303739076749) (lf 53331750363153) (lf 909419)) (node (node (lf 85771907383428) (lf 109961632350236) (lf 85771907383428) (lf 85771907383428)) (lf 20804255782) (lf 6376087579) (lf 1711436586065690684)) (node (node (lf 8191210140627843104918) (lf 14228676692) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 516143) (lf 12986944728738600517712) (lf 3440913)) (node (lf 2751782947) (lf 44535120453641) (lf 9076870068535266164902) (lf 3522881)))) (node (node (node (node (lf 4630585349) (lf 3440973) (lf 4630585349) (lf 4630585349)) (lf 57727112224777) (lf 1695949) (lf 136904835899561)) (node (node (lf 1140957193) (lf 3539325) (lf 1140957193) (lf 1140957193)) (lf 11745452199) (lf 51132995625029) (lf 1657384043480219696)) (node (node (lf 10404369013426501148690) (lf 126455112319016) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738222026797) (lf 68725987057693) (lf 8255168575)) (node (node (lf 864779649745649808) (lf 14228774996) (lf 864779649745649808) (lf 864779649745649808)) (lf 17248559265) (lf 7181492323) (lf 3162407))) (node (node (node (lf 73735) (lf 3539291) (lf 73735) (lf 73735)) (lf 10994520702001000833058) (lf 5167947789) (lf 9224444023324234498218)) (node (node (lf 14027202705) (lf 12885426183) (lf 14027202705) (lf 14027202705)) (lf 3288702993) (lf 990909030104334484) (lf 16712130791)) (node (node (lf 88521223397517) (lf 12482797626) (lf 88521223397517) (lf 88521223397517)) (lf 95509714830349899919622172) (lf 123709890928797) (lf 3187075)) (node (node (lf 1351717) (lf 125359358771296) (lf 1351717) (lf 1351717)) (lf 46734143692805) (lf 13134568226422340206660) (lf 3375413))) (node (node (node (lf 4899282953) (lf 3539301) (lf 4899282953) (lf 4899282953)) (lf 59926672416805) (lf 663631) (lf 139104127639725)) (node (node (lf 1946329093) (lf 15435874311) (lf 1946329093) (lf 1946329093)) (lf 102266595197074) (lf 5973385289) (lf 8389615675)) (node (node (lf 4228128799) (lf 116561118134336) (lf 4228128799) (lf 4228128799)) (lf 4362592315) (lf 6510338079) (lf 3178761)) (node (lf 125905424130211) (lf 125908377182341) (lf 1062977070777794724) (lf 3522875))) (node (node (node (lf 774704907479523460) (lf 3539313) (lf 774704907479523460) (lf 774704907479523460)) (lf 8707709976289488486540) (lf 123709085556937) (lf 909359)) (node (node (lf 10134634630) (lf 123155772080156) (lf 10134634630) (lf 10134634630)) (lf 16644571304) (lf 16846135515) (lf 141304224768237)) (node (node (lf 6509830175) (lf 15302418532) (lf 6509830175) (lf 6509830175)) (lf 105565935485086) (lf 141302345490649) (lf 3490067)) (node (lf 6912532515) (lf 99135754491495030974873608) (lf 57731273498697) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42c5cfca2905cd2e76320871897370c741734b998d5a12e25cbc53f09c6130223bc47708052ade1938ab6972b212c2be4b9388f6029434f45a18b3e16844f54b918a2e12924ffc9ff05e11d0e35184a481af021c3b7876b1116223c3a1879b0006035c0c84b8f83a60ba25aec32705cd2a761de8b5c8f572a743d54b8d8dee2e2e529869e9713187c2ed4b87832e2a8a5c2c2d5059a026a3ddc2c90f76021a557c1870af9216e557885a8f0b1e14446884b170713845b44b4b89c22d2a5c0c64b0ded1e2e44687848eb71d6c3c5476d8eda021a5bfca2902152df61f48b7b8b32179a5bcc6b30b2a111c25c49e182e604c23aec75d13c12dde3f887cf13b52dd630b86d496e701f414047558eaa1eaa5b8c44b08921c6a4fdc9fb044d1ea644687a896df114c2ee4b6d81c62d2a5b5c227071627ee4fd87a896d311d42be4b6786422d9a40bc81708392d9e0c2838696cb063c161805f044e2d8e0858a278f5621f43c34829944e20a25b0c5c716bf215c3d34b5d8b3216fa5adc56f02092d661de86090b8d2d5e0fa822096ab13740c7810484bb09741814b4b830e2d2a5a9c6a916a313a45a7c61d0da92d3626f8b4b80be042a5a4c34f0e5e1c6a5a3c6b10c4217625a2c6150bb12d0e06a815a968301f40ad4b3f81d2129a59ec6610bb12cee1ec85dc839b0734113481990861d1e20e874710312ce603e8282966f0a7c0da82548f1321443c449ed8d6216944f68712966b0f5c2ed4b3393f61e123a8c7c30f8a1d443aa889910b61bec35085c096630c8c50e4b2f8692092c1404b0b8b4618545854b2d8c1e11d42014b2b8bf616fc2e3859903b2074c49b86191211282e5058384965301041794b278b821a8437b4b258c022c8e0fe822094b30cb452c4b2183fa181c1114b178a6a2c5a58fc53d09ca1302419c0e905d907ce451883283db07b400481f2963b0ce41724b1b8a0204ba58cc3d909712c5e24a84be962b168c1e986130bb52c4e0f383df0bb52c461b38384961f283c57f4b0d892a12e2585c1df0bb1228645088a30f7d2c264fe8892960f16942eb4813879e12e239fc73f10261072582c67b0ab61ca2581c31d05c92c062cc85c095ff1b6437b4afd864e0bac57dca0f0ded2be6446889895ef18d434382a905460c4257ac48b0989100620080a707f52bce07482e695e31b941814aef8d42170c576c9f305c92bae44c882b911a20aa574c37105e12b9e1e985d6902b19ec34a4797902a10723acc7590f2d2b96123831695470dec5514acb8ab61c9a0b6c313062e05b45654ae38596026a570c34b0e2d2b7e1e984c095bb1adc25d4adb88fe165256cc54b06a21c5a56bca4911252b5628b857c95a728942534ad186ce0e2a567c32d066224ea566c2dd05b6005a565c2a101352b2633d85e8958f170c562c85b0eaa1f141764ac38b46175a560c6630bb1067e2c5859502de067a55fc451089e1c4a55ec38d0f831f043f74abb9536105420b83d1090d2ae636c86570ded2ade36f86f8956b1afc1f74aa995522a42559c6ab0bb12ac63548312955f21f444d4aad87a6176a555c1dd059608141194aa9882e10541e78486954f005c552c3af07621052551c37d01352a8614d816d01352a7e0ef85da953b1d543e24a9b88ce11a420b47b990fa1ee254cc2cf01352a5e34f85c7152b21dc42bc89710ad2a4e24a84ba9523105c20a844707c92a3e3a8884a951b122c2534a8b91221e32544c6630e292a1e4ef87ee950b22443d84a838d6e176a3a7c8570e9e21dc34f497792ee005a540c3d30bae29fe35b84b894fb23544cf809a90b3223442c4941928222f400b4a7b8d7e184436a4a798cc21774227871a94ef1ae42ed4a758ab61312539c2f314e327f43d24a6f86e21c9a536c1050f971f2c451878094d7021c20e876d11222052532ca650f9529a63fb838c94cf1adc25785da94cb1d74531c7ed070d298629f84ba94b7139452d4a5f8dd629762a5871694b714f425d4a5986ce2806500838494af1b4425e4a558fea213e428884e912b225444b884894a7282443b4a518d2e1c8c527ca4910e928be51788a090cb223443247d58eb61f52526c61f0bb1292e42a8a4991462282523c865148b22344534a438ab61d7441984c4948319ec34b4a3f8ab615e251ec18507191f063a787c105c528ee2a587189473229c3e7c88d0f9d28de4538a35911a20da519c4950d7928c60c7838a945f228c3f64a2d8eb61f22515c10714531f04513c8970f05289641787c6910322043534a23810e01843b5888f0ebd288628386f48eeb01e4141474d810e1d343ba4a1f80f2026a50ec1cb05c9286e19c8a1983b20b9250bc1b5042528561db84a69427074c1724a1185ce283e4f38898905f1d644174a0d870e282e3f78a09912e2252503c4990d7928162cc81cf03fa17042f48a0390aa2186451886094030bbc4ffc7ed13fb228c3e549fb911a1fc24fcc003010e1d04448876c93ef000c3a2c7450e8527d62e089f38f8a27c643e885a8fef1d6c3fb49ef912e20a24f6c5310a8210c24f5c003083a1d0c445881693d314f438949e78ea21f0a4f2c6df0ded278e093831693c31f2c17849df912e1f023ddc76b111e1eea4eec199032a026a216c42d002d276e0fe82ee93b3135c26349d7840219f42f4451d88e614742be49d587a612e24e9c2bd0709) (ReplayFast.packedGroup 6 0x30e60098015107d2e561b382f096db061c28c84dd172a2db261bc7170e361b9c3748667184930d64ed8a71044130ce1af89ff070d30c638b871b0dce1ba43338c2f802a004c4a04c2d802a004c4284c2b81c60412614c05f09c22cb2613c7170e361b9c3748667114700544514c25802a004c4374c238e5e1cb44b04c21846e27e260fc67b0c9e281260ec05f1831306e3e98823098d2e5623a878b172930660838781182f27f45744c1585721a7a609c69f0f5221e2190c32111da0c7c4774c118c22168c607c5db0bb211441f0432186420ccc4924c0d84722bc2605c7f10f160412604c1cf044d301e48a890f13f130161a3807904f12f8e35984ba97bb26fc0e489791342235c4fc4b6587be00e4334828295fb091c5f5801495770b745f1801295630b54552c4810181285e17882e71317277c3e649878dde14124c1c5a50d7925fe16e82db085525ee4bb8be904fe114c25f497788aa114425f48b18dde22c4189497386820b3416a892a92db1abc55849578c962472495caa30136048418748c5918a244616d831691eb1acc25e48d58d7612fa468c8eb03a62402462c6ef085622c416e83168be717cc35585f6916304b421548a3802621f244bc6bb05b622461d784be911f091412387eb01352236019808091172574125800b12ba091c1258889802621b2443cabb154914061a38500910b13845b248838dbe2bf200bc8d9002d21c6474887090df2394437486d918221b243ec8d512ed219e470886690a322c4428484591ba2112420c8b5108120fe45c883e9077232441d443191a210c21d8c04b07610e9646183a490f70aa45ee487388d2285a344c0490d110fb623483ec841f11a410747eb91a21faa1f5c46107520faa218c8c50861005600a84308017002c2184013802610c200bc97b002d21c64c5801690df261c00b486d92ae005a433c983002d214647a8016908b25fc00b48419222005a41fc92b002d20ee4b680168fd725cc00b442b8856005a1d8c3b1002d0e961d2801687670ecc00b44218842005a1d7c3af002d0ed61da80168e971fac3a547e98fd61fa23c9c7eb0f251d8e3f58762883b211420e4087908a021a001c8450005201642288048ed321cc3b447a191161e82401c88b10051e5e44887968e8322443a047fd912221023fcc8910ff91f8e44887e28ecf22443b34757911e1d5a3cfc88f0f3d1ebe3fc87ae8f3322343cc480b911a202a3bfc8970efd1dee44b877a8edf225c3b747d9912e1f623bbc8510eed1dce42887728ed721443b5474990a21d22411c8511075203e428880e8efb21f43be477990fa1de2013c87d004d208643e887a903f21f4433480d90fa2032319c8a30c65031e45180c68d4f221c353481b91121a9a3ccc8850d4d1dfe44186a68c6721b4319477d90e218ca3bdc86f0c6513e641f84f8888b207c2224779904211123bbc8230889107640d841c82cf1e640b340c78ef6031a3b9c77f018d1dbe3be80c681571ddc055476b8ef202aa043c773010d1d5e3b580868ea71dbc04340278ea6009a3a4c757004d000e3a480028e971d2c0014bdd8c6a1a1a554c4d517b92a965528aa88a0310ac2804b658c1e2d922d0c3ad0b412db626d8b6c95ef11b457b4a91954a2a42502c6011409288e01f8a2296f3134c57a4b2f8a762de24f6c3b513d92ad632f8b2e8407010410143cb874e0f2a1e6c3a707990f261d383c880c300fc03043eb80860faa23ec45f08f90c562338314942f0ec455a43e1875e0f82033c04500cd01a60228068890b119c242448788ce121a241c46709051a2614f8a1684230124108420d80920832109c0490425126e1d9849a87c70ebc1f1468588da1a12343c46d0d0d15a623686888acf11ac2b443ef88d6159a1f6c3b107dd083e1d883ec81ff01241074047808e03fa035c04500d52ff6235846717f9300e33d8c018b3217a235ac6b5010d2f5e2918bd68e831d040014bff81521eea5fec58d13452fee0fe822297f31a5434f8677058a29aa5fbc9f10b8d1f7e3fc87de97eb1efc3ebc8a30fad2a8605d8aa097e70b4c04d4bf188960302440c8a311012fbe0fa82f297db091c1884beb8dda0c423d8c24903791d1608d80030e8a1e3a3c6c30904f10006448878d0f62046c000824097d3115422b827e97cf283c1764af9928e2be25f2c34717c71bb41258310836f06dc35e4be186760c9c4774bdf8aca1584535479b8f36021a5eec57707e6130a5edc6730bf11e6e3b5888f0f352f660f285de97af0cec0778bba97ab11ac23385928ee31b6437c46b590e61dc218ac449090d0c3e18a86b5061d2f4e0e98934959b11542a745018a022f440a8807b15992f4627f850106252f3e2ad894a979b1b645dd47c98ff21f2417343e5875e0f925e5c2e90f5608825e4c48b09491f0e36c87c2978f113c224840e978b07640e5891c95330b5c54c4bc381aa0b9a5e0c48b098d2efe23a869e977b168c2f74bbb8f860b9a57cc8bd01351f0e3e18af90df129162aa87c3148a1c8a5dcc1e70bb12ede0ee824704f12ed612381bc97671b64393473d911e1cf40014bb1850a1a5a5d7c60307d20fec26181f3100d2a3e0c384c5106f15e45478836975b21844494bab85ce2ea651284a4974f1fdc1c3481d903a10725d2c4dd01d22e825d1c1d30c16089a5afc5990c022c945af85c09743)) (q (ReplayFast.packedGroup 6 0x34b62cd85be8cf30ac433c4d2b902e16744fb4d29915e23cc5354cdb8f2e340466d8a6a9a4f0dc43924d2591ae25e453542c18582062c1c64d2382fe042240cc6770e49149e40c85269a43148468fc6510de9347622f84650d2907162ce81c49a37329c6798a6a9a330af44844d1783e6131a0e6c1c113ee01540e641c1838207dc1104d158b4e0ed2689c5a70bb9090631882408cf319e434b4bf586de0bc2326cccb17ea19343cb4d118c9a190c2de881d0e96343e24780db094d34364d980150016004c4384d0b831e0e1a684c36305860c741c248a3933e228a683c6e70dd23172682c05b0306042a444c889124d340e15c82c3124d34061bc83770ed933fe18d834f1066072c49241c5838a170267ec1890af933be67784a50a5733d42954cfb87660ed435e429385621a7434f82930b7a088267cc45f08c615ea67bc4730a2a15da67ac4a50876129a295c747108614aa679c3ab074e129a1b0c17d06c20e1a678c6630e3133be24684f1094933b60748b9a8ed706343b54ceb8eae1db43fd8741091e1294253843b079505860af81610e4d1e6e3cd819099d31194231872299cf0eac1d688808ed7016c162847b0ed53316372855f19893376372837319b719fc3924bf59996171c1e187968437086c491892118922fd20b9c1730acd313e48b8cdc97eb242c48683711232339c0748bf511d60c9450b4bf5923203a448b83510e361c5c37386e917ea0c8c4848c3f0cce336a5fac2e717ea313a673c72f0e5a243448d818f19c5339633985f096ab156c5aa4ce381d232ae18e8caa99c313345464cdf8c9a205a66ec00b19b70054009884099b30d8c6464cd78dca220266ac00901f5334e3078bbe99a320843e24ccf8cf61c8a666c0cb01f5332e321859b0b8133262468509094915c634e85710e51331e33b86430d2d33161ba872699870f4430985d694a3156c302867b14a133062e082210b2e07d42f84cbf812a022c16c4cbd949e1a5a65dc6e70cb61c62451c00b114532e61b18b66996f170c42f8cb5945a0ba211cc1cb10661f143dc87c704ca0984038806f047116c632085b10e261b5c40d4cb38c2e16644a74cb199222702657c71b0c82290211cc0e9047208ec40b89f7091e04443b94c5d92ba3172656c5f9135532ae5cd89df0fde0d8c1c34c9189163242616c00b18592f4e0e58bd299531f1c4178b3e994f00fc0834ca58f56089a651c1cb18c132860e58abc993f0da41b5875296c72d8c5d14c9d8fda29241af4c9b8b3218042e04c99839e170264bc18f030a23fa64ac9ef19212d5624584dd16aa1314649c1f30f012a5654a86969923137407185190949323e2d186110bb1323637282e2991717bc2fa82a70d0d31f618e82c318f932263918a3709852a5e15c864f08ea2a5a641c5090a2a207263ecb0313be1fbc1b1838498f319043398696945f1b941b18385145e0b8a5a9c69f152a2d62171c67b0e49086e624821b137a254c4e88b5305c531c63df87c713fa07cc3c482f105e6131c083836f06da07f402f805b183b1d4c40183ea96b7122c26e87bf0f8e07cc3c4882f16f22d6c25242e381d20b8c1b886e5183a163c2aa8727115a1f5451689db05d2273c0e98a7b1395307626684e9183a266a5a9c9d112d21ccc171c9c51362239c57487cd05c6277c59842e381d20dc43728c5309ba1f343e989fd0f9e277c3ec89ef0f120b8c45382e918d61c9c39281c30abe156433b810518e215bc62f421b9892086c49e895112921cbc637892501d2072c17487bf0f8e1f144fe8789105e1ee44108c790e5e31bc4928c7d06360d444778c8316a6252a617c00b185d2d4e09b86410c9e1c4c4a68b53190f250c642c05f09be041a641c4dd1903061c0824c7d86ba1cbc38d87170746190435886a9055a0bcc0fe894f18fa31fe26684df0daa185c4a14c7d85e6041c0fa81fd043a017c4a78697128619cc63dc6170be131e63978c6f124a072c63bc0e905d231d63ae87be98df0d3c618421b9892086c1b8896718de26ec63a893901d20c8c50b4c258016309263ac34f186d31ce4c582e8986f26bc61f8c3698e3021c35a87b50f22090408d830698df259c3988c59138531b62ac855f14d531ae02d818d021531a645687d505e1318602f860f044d0b8e0c380e309ba1e04082421b98920dc4171413789a604dc17981070436099209bc4d30916129409b810498b7123c06342e398b60b8c17d42b7856e01b413242e398c2309c49881cb05c6319e3e682f085c7309c4988323133e277c3ec82e3189e038447e4c27933e0d3c61f8c2698c331846318c66985713740c38c2a98cf03a45798b3105d20c6c49781d30e361c5c49a86e70dd2198461cc00b18713186074834f1692197c333866318c2074c632c2e918c7305c3df4c618e2e1ba44d38c3f002a004c4224c5f891e129262ec0150026002c4364c5b984631663728c5598aa0bc262bc7af102131563e788a71595222638b86e90e36199c32f895d187e00544444c5383f219fc628c2ef14721c92627c3510e361c5c36b86e70dd20c14086815502ae00bc22c801301f531361c082fe9897277c3f78b109863251c6184c4987020bea623c56b0e710d7e1af8c458dca2b2a618cc3f1861310e2398a6a9883000c3da8240987f1c5c38d86e70dd2199c0054c3d847627aa61dc6bf16e9) (ReplayFast.packedGroup 6 0x52c29e8c6f124a0be448581cb0e2e0c6c1a88a1d11de1f140708755057231845e5894303fa3542190c14b0e5a14f4637892505f2242c0e586ad0d521afc52d8717129e035418d81fd05da067e4c582f282971cb449e819f02960c844a484e50a7a1b542e986ad0e2e2d5e52d831b01aa35fa364c60d0d7e0ef463f432182961cb4190894f0d7e1b542748943099a122c49e86c9129a0ef41b382f1167e2cae41787d28d931cb40a58321129e1afc36a88bd09d2083c0cf865b0b46322a190c32109d2250c0cf872d0c821b244a68da5063624f45958b568d9317fc3644b579b4a198c18d8925057a2c42190c19f127a1cb4190894d1b4a0c6c5ab43218bfa0c825abc663124a0af45888b2b9afa1fba190c14b0e5a1b5449e83670d52067c190871706362c8e0748a16864319044a385410a8a14c4617865f124a0c8415e867b1b062c42419c7ab18c11b2626883e9091616641de85bf1a2e21520a5c5fb033e24f4396814b1b4a198c308861f124a253c48582bd0636072c50e87c50eaa2c8a0a5c19f0c8224f44a6814b129220cc18d86c906a623bc0778b571216074c17689f316552d5e30c8d55129d2cae2fd8b590b8232cc4a146c990660c6c0a58949129a067c32086c912492b4642f8a2d143120ce419814b1292253436985fb033e190449e872d128e30c438b89250dd21b9c617844b0b2a0af40bc8ad10fde1fcc42b8821165632bc1de8d529067052c4a4894d033e190449e89470a8215142988c2f0cbe249419086c98d92250c1de883310be2caa419ca2d01d2076417646c98c46185c6e0890a8297253436486d30bf6067c320872d128e14f42e987170636052c31186191286253c2cc8833076e11441f185bf000e002401b885f05be2b745168a3305ca30bc0ec865f124920ce29e8b1f0972035424482e70f7e13641f48d1682971cb429e819f0da6174c0a587168ba7251c35986e90dce12e42288c2e8297242c4a681d30a7a1b4c2fd819f0c82251c18d85d30296199c32f8353185e23bc24a80e109720bb41db8bf70f89052e18d894d03a614f436985fb033e190449e872d124a0d5415a883302961654336863b0c6e36fc58f84b901aa03cc07a86bb05da25043e281bd0eaa2d5a6dfc5fb076e102c2e3894310be29a63d78c608297067c18d8641127a05e40a58b1f076e171c534885e906714f4396845108962c7c0a585948ba709d40f6419f8e5a251c2e98dad10662524272853d0e261acc35486e90dce2f8c25c86d5185e0f6c2298447165e052c0cf80f706aa023405d801104aa09f411881ee9067174c4a6893d1b7e20ca6e0cc1f129d36fe3968dad063635544a78619121635be0e982c31897312c1724c7f98fe32de0748cb69aab0c6c6aa890b0c46250c26f83bd15e635f43e388a50cf60d9c41787250d462cfa6aac5fb0b32074c18d80e905da1f144f389f10fe21704327892506a628f44774833929a1cb42458dad1066250c27486d50d521c4c283854511de134c07181851aaa1292419c4d1077a122c4198d6f11dd20ce18d8353124a07644194dad928e1c5438d86e90dce150461745d3927a1cb46d2831b0ba62524654c0e91afd174e396894713da139429e87130d661aa46d684b90ba61b52419cca910652dde161836716ee2c426dec21505f536ee30e85d69b07360c34b4db987d232226c8cdb50ba2196c6d68d910e2d36de6da8c310cbe36426dac7150e361b9c6c84db38eb62d2a6d8c4c5192604126d7c60503fa19ec1798d6d0bd136b64a386e90dce365c59d8c2e9b23251c29a8d909b57113c2ef4da9904621a26d3ca3905c536964a38da50dd21b9c6cb8c2f0a821c6a6d2c7170e2a14c46cb4da38a7a1cb438b4a27844e289c0844da1997a35326cfc80d109936761618c609b3711d45e78bae9b3307840f4842c9b2f251c32d8661185d36562d185f493f727ec1c64d938d7612ea6c8c547185d363e18c8311068604ba6c6ca2505cd0e261c4869f1b0720843f9429f853e360a6c5c1db05d135d600e801f1ae92fb616d8bec9b130b7409183129b0f0bc46a08b789b0b03bc6c04d83836a094a6c0c32f1aff0d9c50b4d7d93be2bca6bdc1fd05e535e63c081f31aef137c1f48bc0996f074c65b86a51aeb2b4c1744d738aaa05e42c74ac990c22b226b8c1d3179535be0c280e31aaa34f265bc1d3196d35b640f87d09ad712e425d8d69806e0f8a698c8f5089e2f8a323c6471a61359e248849313d5158e26384c9092627dc2b147f984a206f22b1c8170ac61d4a3b0c3c90ff21d826b2c3d30bb6358e35b84bc906f137441b8b789ac31b6433d8d5f8e46357652786949ab72bfc52986969ab31d6c0834d578f16212a6aac8310eb604126a9c9431aa3185c4a74b218f8a1d545904d4f93e2226c37b4d4d8ab61c8a6a5c6f714a61a526a4c64b03a6351e37b8d45941e0b926a1c32715e6283c55b47938d7e17d42f7862d854e083208dc303060a18b408d87931039350641187d29a7f1ccc5a84d3989a6145c37a889303e634e269ec4d3151934ce26e85171a661bd269dc80d105928f61618a3c9793134c5e44ad589ba11ec0c68ad49a73122c53a4c5986e2316269bc4dd172134d61b889db147232321b7c36f06da1d4a699c899105612aa692c9a11a491dd616a87749a63166c64c4ab180f22ac2697c48f0efd))) (q (q (ReplayFast.packedGroup 6 0xbca540c6051c5a07f42f08e1f127a04dc4a988bd07da0bcc3e687cf13de215c4538b01129a18746438a811292122c07484d3094e31fc6f1c3b7009a1052643c13712a61ccc6f14a8183fa0bcc3e68a091c5a04dc4a986d5190e1ab46d78a810b322f844a6853f13a938b60fe89431c57181c714c4d907d2389c26386a505e635b42f54e27907a1f541794e25965e2f22710c1fd1c420b8a62ac13712a61b6462a894a9c471d6c4564e2194720bd270fc215189132f665e872481cf036c07387409c3b143c5354e1b8c96385270cc2e30cf632f270bc33116ed31462fa85ef03ea19cc6284e1583a62d7a709ca4905c5384635684bc9c1f1b7437c4e0d8df21bdc220850b102d31e66478c790be1382e1b382ee9c13192c2e34a5394a62052703c81f1059381615c8b8a9c0703840c28b7f96fe0bb2700c0d50a0e12ea6ffc76d0e8237f606c82e69603192c0e98b0097172e2c37e4dfb8b7e37e635086f49bef03a450880e90df22bcc5d4c6a31751353e42c889915fd2bbe0e985c715de353a6fac60b03a608826f9c23f0c6537c606a82ec95031b6437c8aff0a0e19043258a81129936e624885610cf636e26f7c6450db61bda4a0c13712a615e46e8894309ce25026f1cbcf0db2333a4a0c5070a3e23bc6f184c109760f5424b89409bdb19fc33b8a6a9bd7122c0748b909bd329245d94b33966604226f3c4751bcb180c40a4de381e603d44a045f78c3217da69dc4ab1a7610125c6c64b0c122e325d6c64b16fa2eb457f4de18c060fa42014ddf8dea22542bb4b7b8bfa19ec5bd4c038bfa300a5bec67b16f937765d18225129a07f4308894e9bb7147c3b84a0d95fe0d9c5064dd9876e16fa6ebc67b1ab537566d484c89ba71c6435885d89ba311d42bd4a6d94da0bc26e7cbf71a1537361788dcb8faa214a6e4c2e30d42179a12fc69118861b843924137826e2f3c12f893d1296135c1b382f11b071f4c3e78823114e360a6e3c7a90f16042c17082269b8b072c1134a5594aa15ea6b8cc8f0ecb35c42eb40758eae1d9403a4dc18cc637026dbc6e11b6d370e24584c29b8307946474cdf86d20acc1c546438c86337a6dfc67b05c61ca43708c6c9b6f1b8c5354db58d4a179a6d6c8750d39369629a84ba9b371b8c3914c4388f6310a6cbc0e11695326e0e98c9a9b23135c68587ed03e629246c1c4c50d462b2a6bcc3e7099135c601c83e0973f2e7c0824d5381d22d6c5794cff86ce31a45824b5581d22d52637c6350d091ffe3a587fe986311d4307869c97ef2a1c1734b758c9e1a5a5b1c6e90a6a1c5a56dc6bf09ce2dd2528cc311249289e3f685b194922b2a12fc13712962b6c2d8894f0c2e250c23a86191216017c397825f14a22d8c4a68db7124a073c15c8db50c82135c2fd88bb127e25141138a270f4a1e9c3d48bf702fe06344fe885710f2036407282f1038a1a643a082950ed92d8e6da85c91b21294609b894b09ae2b6c4a4848b14a2242c30f86230c3225346a9894294a3252412f8adb0e5e04dc4a58a510c3a184467f8943129e23bc07181871af22d32528c94904be2b6c3978137129625345b189430c2e253c0e980e91ae22f242838c6f0e361c5c49286410dae0ae45284d7181d2355665a883096c725344a4894b09ae17ec426c3bd196d097e09b894b06a223bc0c380e1069e249418d84d715b617ec426894f04be11d44a186230c3a242c4a68bc50c9e166417689f31931213630886190c2e253448589430572017c5b1425f826e252c1a888ef030e03841a789250636135c56d85fb12962f3c33d857b10a621345168821102a1a7412f82ea9aa7253c1de8d9a9aa3179c43488651046229c2618d178d46353207ec85910f2205207cc0f9000e03f267fccff0e2e1c6c3748d9699ff251c29c854d1b2e30bc373871497ef2b6c2fd813712962fdc4a781fd19fe250c30e894d0b322e3c0e98d710f7e1f1443089f10bd21a342e04cff826e252c56d8bf7129e32ce0fe805f09c231fa5fbc6110c2e25344a18b8f00be13845154adb8e5e16c44a786bf05f2242c36a84cd128e22f456d894909ce250c107805f195e03545fb80e111de0d446da87170d661ba43738977185d32be63f810703ea1e0c2fa89df0b462e3c4a64adb826e252c0748b5b05d22e3c56d894c8b6316c409b8c8783fa252c5e784d705e61f4c41184c50d4a36ba63fc2f30f96041a5fbc54b01c223ba597c9ef10692b6e0df81cb191e198c49245d381d22d6c5c745b185f2242a190c1fd1795052e41187c6826f0c844a4814b0e5a0be448580e915b61f1c3c48c870e5a052c190894905f2242c56d87bf13fa13a409b894d14f635ec4a7413782960be448585d3069e24940e5835111de0c6c396832112922b6c3e287b90f8e20bc3c487bf13fa28b4074848b1a7a2f2409b85070b61174e396814b0642252417c890b15b61f1c41780e90ba61c5c2838bc895b703a467f8b8f1b4a25322e9c3211292052c39689470d521ba43738c2f0a8231bc49285d31b4a253417c890b183e253c364894309d22dd22e9c9470dd21b9c61783211292052c1a888ef01de1cb42a08c6f124a0be41cb890b19fe072c3e387c50f121d542e984cd09d2250c02f81068ba72b6c4a182b918c10c860a5872d128e139429e83210dd21b9c2e98c2f1b5a0e5c597432189ca1cb419086d50bf6) (ReplayFast.packedGroup 6 0x3a362638e8b90461a9a744c353124d3a1e24d86bc9d0b208c42e4389831e11d41c44dd587d237542f3489589c211d444a4e7f96260f7c73f85a50a9214dc0054e83897a12ec22783e2912b061c28f857d112a1bf26d4cda9098d3a060f289269cff2c4c07a86b7097d2c2658486f49cfb094c4f14e7b8ca62bfa6d0c5fd0cf6368273cc8a51a9939de225848691771b6432588ba9ceb133c28b855b0db2226442588a70dea39ce2bb868b1a992a3e2458a8e9ce30dc46224ab9866a2ae2737c45107c939b64af82bd126139ae4b282bd126d353e4b182bd12692cbe3258d4f1cbd2bd626e855b1bd62cbc57a4e6992be1cbc4de4e6786e23232732c8991571398e61189c49cc30a841294e5f8c96396272ecd010eda396e2af87269cb316642fe85c08d231b642ad8e591a9a1a443468dde9cb322944558a09109e1bd434985769caf198c2ef4e538c961b647294e558c9634e2729ce530de92a3e28c8a8e9ca719ec44988611ca1345e2ad867b1ca221a44328823114e345c26242f786e20bda728c5990bfa17a2727c4d309ae26d2319cc430d2218ca726c18f1c7110262f884090bf1392e2918bc8909b137c306884c9c93001c00881ee97e70a6c5f94e4786760cbc4b44e458b46079c0ef83b10be9390e07082e6997b277c1724c2d91f630b25c6c6d90c96182465e86770cfe1bdc5c6889308e211e45248bdf0e4d39061988e3f85860e1271ec865114e21a441184c31aa31a8c3914c8987d213542ad8d510d421a946444e3b935e196c3308c249c73017c270810a9c6f1bac3778d0c854b0a8415281bc96df11645b74e3586520c1216fc01505bd38ce24c80cb0a0938c6009800b01ed0b7e009800b08620b7c67d4e2f9c5e0bca707c7430de937766e582e9004a1cf26e5c1d301b20ba269fc4a70d4a16fa2dec5bd1a221234253450d8a1a15642bc4d2b88ea15da66dc59b1a5532be2898e0e9553155c5544a818976290e06a82e88e7b1cf43fd83c8944312ec25c80d5076e2b1a4a8c7a10ea525160e481db0e82250e06e82e6927f07244fb46db83a6171a053c197014d0fce0428950814f064c04d40a5814a029c34f4137814e028c2bd4085810a242c09b895305f224f4198836716460bc41f989fd0fda342a324c6db0c921bda45dc5fd1c311b263258afe8cf3145c26e8df68c57134c0748a2b15e5158e07280d90e810fce042890b026e254c49f894505f224f4198836705271b641788a170f9a1f3c0708a09114e2bfc37c8bb30e4a13c4220862b0a4d037e343808d00d1035e3d287ad13fa1e24657408594862a044a786c90c2e250c26c805f1c3e22ec49f894501be11e4042875b0faa34fc06b40859502253c36486171286037c23c8471026e254c308894d0c9613642fd88bb127e251441e885f10fe227c45681c5010a158c1e083f30526131c33c8d668ac7192c2df8d2d0d421a9437a84c509e2336a042c85f107a04dc4a98a81129e1b24308894d0c96185c4a184d90bf6021414985bf0d4a159426242939502253c3648611129a17ec09b89530c96217c0e2889f107a185c4a180df08f211c42378e1f127a290c4a5873309b222ec49f894507820fcc1de84c90ac625242aa86db09ca28842c540df948604dc4a98a81129e1b24308894d0c9617ec30b894309b2017c49f894505260b1406f8d3f102220f442f889f080a0ef41dd81d30b82332c35086a51a921bd4262833b09e2149a69fc75b0faa32be0848c5582be0bc2149c13712a62a044a786c90c22253432585fb0c2e250c02f869f10fe1ebc6ee40df9c3e290c09b89531502253c3648611129a192c2fd86171286136402f88bb127e251406f8755101a27c44108405038a0f04149876d0e822f3e06c8b2b94562e3a06fc7d10f0e035e1798107021207e40fb80d701be1e6a521c13712a62a044a786c90c22253432586171286136402f85fb117624fc4a2847513f21c840bf8a430fa2226c17981f90eda1b642ad8d5f0dea19dc285851b0f2d290e4a288bb0d9217ec540894f0c2e250c308894d026e254c325872102fe017c26c847513f224fc3aa880d13e2208420281c507820a4c3b687410926290c3c080d9020d1c8602f84d908ea04243c087870f1627f4410884b05e21a543908dd093f3063416281090d3e20843c3494183f207dc4fc46c99c3e24f4540894f0d7e1b244a488bd1296135c09b8953117624fc4a28bcf18aa0ddc1bc8b2b01ca03644a08caf05e607dc3a08d0108f606342bd8d57021132be36c84d70fa61f3c3c48823109e229c08484c51a9a063424886771bda310c28d85769283135c45d893f128a016c0808d010e82068c0fb89411b960bca595ce1f127a2a044a786bf0d92252445e8c5506f20ddc5e7894b09ae22ec4a28b2b00be016c3a9880307d6132441e8a2d0faa0ba410b82f29657387c49e8a81129e1afc3648949117a252c26b8caf020e0f9c3c081f3099122f639984e50da91b26540894f0d7e387c49e813712a622f426980e90d922534595894b1a7e250c107805f195d2cae07484d309162e445958b5b10620ba43ad8e2f842e041a364ca81129e1afc70f893d0ba6252c39986d50d9213a44a14e2d8a7e29840cd84b90b2a03d422383e29c030b9c70086f8990f0ce46fb4a81826e254c0fe8e2d1502133427484e712962524595cdeb1656)) (q (ReplayFast.packedGroup 6 0x3ce279ec99512b20cc41618f0c9e771acc369892a9e732bdc10785f89e6f091c007800915ca0d1c16d807d00f2005455185ad12221bb40b8837f054a0aa413b863e9e37091c007800915ca0d1c16d81dd176e301403e80150b5a24441528f349557091c007800915ca0d1c78d81dd176e301403e8069002a2aac4888f3582e2026a799c331175937a62ad83311bd13cc64b089591912259278dc00900d6091c007834705f60e44551807904fe3c6c0604f29801e002457283470dd6152c38c8f1f8cce197c00a4f1b8896120a78ac6ad0d9624aa789c66500292a0648d89131912247a495c247001e0024572834705b6287c495801515fa16b448886ed06ba05c435e856715023c647948f1b04fe06fc32f8bb71e5209fc3208f15076e1afc24e8f251e2615ac29f8a6101aa04f42c787331e3e2454487890d1e4f248c19882929e3f3c7c7988f2a9e273c9413f86411e4e141c25d80d51e263c7c36c8f311c42271a798c5c71e5f217c791ca2d171d3c4e7928f228b633c9478985b11e5b243448e8923123e0cc459745b19e3e1b6479585c70b622152795c9c71c2e258a794c149028612ea78cc29b1e313c9e13f86411e433c84792cf250c1618144e34f25923a17f448f4f219e423c8e48d891d123e171c5258b049e433c7c36c86f5112622644fe88590b8e276c4e34f1f9396273c2e38f1d9dc6276a78dc247068e0b6c00782a504f23c664b9837e9e2b12e40a384bc95030f4c78c4a1f848e003c0048ae5068e0b6c5408f1503c2169c1528f1907b2005432e8911050205c450f4f198b4e078425c85dd0a92197400a4f159502091c007800915ca0d1c7418f15097215240a3891100293c561238347001e00241f18451089e114c13f8aa1053625cc0ab8b6182e20dfa540c247001e0024572834717da2bf418786eb1a62152403e812101aa12e41db845107b22dcc13f81bf03ba0ab45c28b611e2a248c4cd8d9d0f4e277c5404f159e2a244c48e83310c122b147044f159e2a3c5e305860f13293c5678a87a71b3a2bbc4ca4f1593be0cc41764b6192b225a44b1890d0c1a192c5b08c60957b2af4442c923110a266a55ec331031e2af2789c9c5137e246c577896092570f3c2a484b8841706b40da820b180a24aa788c3d501ea12f2787c0e1030a2af2786c385150e284a785c71508aa1c5a2b1cef3020e158c3b64f0982aa056405780829e0f277c1734f0594520bb2781c3530cc61ba438c4ae5868e049c377897f15c93c0627389d48b7b03a46c585bd05d1317e07484a481b7036c62f4eff858a0ac4636468b8d1619fc2be8577031a31b2739c6e30ab239ca77ec37b061d2a5e1de8a969a87145c6a14d459a8a2bfa77dc251122139964f38e649df3049c0ab4ef78a2e12aa77acb0f05d90a5639382950e453bce0c6805b02113bc61bd824f0621383e4f78a091c1d244637689109ddf091413c4eed8dde049c1894beb8c762faa6f4cd0b1bd21fb2775c33105c93ba61988cbc9dcf07440e189f68f971f2c1784b3396660e2a5dac2db0b5607745da4c098c1a3022772cd311c6d02d605a82329dc71f5442f4ce583ea3392770c12702b13b7e28c80ef0916133c5d54edd824e261a76dc6b70bad33ce29a871284bf117c12f49f980b627e2554ccf3155135c635f8d70952f073c54b4b6587b62d9262dc0db18b522c600688b08ff316b43fc4cef8092012c2f9467188d211b42f9466b8cd6109433847218c1a1c82675ccf319d52fe668e8bf88c67117c3194239866e08e24fcc47b13f12aa62318cee892312445544d918ab6364254bc60f152d2d960198b6495df0cc45774e91874e3a426eac4d91ba92a3e26e8a8e9bdb11946f64c4388be310a4a0c041128135d60788d7497bf118c5ef4c6d88c631b2443ca9b110d2c063028b008e7b0e9c39e4e03865e380a6dcc6e31b71359e1d58d669a5323e4694421b842a086a495c3431255301e4598c0695fb0b6c57e4e458c2a39125bec5fd16f937ae26e8dea95630674558489785ba225a458c6ef11612a762ff8a9c8bef1afc2fb47f985b61fe2661c5a319851dd61a68774987324bc61c4c2f928e30ba612c9af184938de3768e36911b114c4464873809621ca1f6c04b07d92a9603c8aa49db31814161822098e703a463982f29daf0bc440dc7d510353b563d582e49da71ebc1104ed18d5618745564ecf84960c5a766c3d309793b2e32f87149d93135c6404ec788ea180c1fd4a6594ca0bba6eccdd9097138ae0fe8e2a9d8b283c37e4ec38782076c2e14ec189b22e7a75fc6031c513af664489948c671a4c3194ebb89ba145c1988df695df192c5774eb9888e121275bc37b062e06bc1294e618ab6361a458c12d05ba0044003842f1162398418b4eb58c060fa46dac1f310c236d42634eb38cc60a0a758c0f510dd35766ae87289d5f18842eb4ead87a63aae3108b069d5318546ca4ea78dce196c38a4ea588ea138436c864b1d3d3a8e36c864b0a36142c6f68d5e942b165c3528a150bb53a8661389308b7b07242de40fd8c9e03f474c4d718b4617bc64584250c6a35c2107c04b041d3a7e2ad8dde9d3b213c0bc855b1ba13a6e1a8854d0e353a660ec864f1cb13226301867b191129de01b8a7695af2b5c6464e978b56081c2f84e95892e12fa749c34702460562748c3bb078227aa747c6d90e45) (q (ReplayFast.packedGroup 6 0x273a442c1d30f4a1e9c4fe88570b82165c0de81f505dd0a761a3800f00122b94123858d16be0a0413f81bf03ba0ab44b9892b1396248c4b4829d139e0d9c442429d868e1634123828112562744007800915ca009413f81b3035a0b6c00886bf1496185c2f8829d09361af43768686949724ac1a3858d048e0a040ee8923001e00245728b5f139600944de884d1335287e14e868692570d1c123800f0b1a09fc4b986eb05b60c4414d8b61062d15c63f888790ae20e2a442cb2514e2276a43dc2210b8207d42cb81bc8e6f277c5048b8f0dea0354283815a87930cc43058e3f0fde215c5048b26804b009406b83c88b1b003c0048ae5068e01f479b8afc81af081c5da4025804a091c007800915ca0d1c06b8afd061e01f4090858d124216c60078bb705a62b8a2c6c025080f085417e40d79e6e3ca406b858d080e0d1c007800915ca091c5af80250b6209e40df87350a7e056c06a8921139227344e88f2f1cbd16c6203800f048e3ca401289730e6d163679b8347001e2edc1698aa105363cd47a044079e6e0d1c0078a5f01ae3d040b883c917e62eda1e4c02505f908ae4e4864b13a1035e1a3800f00122b941238f3716be00945508f1b04fe09e432081bf170e0d744e88f2d1e4a2734035c6d905c6386445282c310ae397c4b1402585b6091c007800915ca0d1c78a8f2900d6139c49586b70d660c4418b835d1e6e05c45af822b143e06fc0d68b8d04fe190406b8025028204f426083b707921b541c8840b0ace162c2d843c99e2a01ac00782db048e0d1c273892b0d660c4435b8f370456287c0d6831702e22e3413f80d7004a0e5417d40d78c2e21ec2f84025801e002457282db1e5201ac273892b0d66091c1a38311062e05c479b8b5f0d6e08ac50f81bf171a09fc20380d706ba159c2c6802512362474491891f1e7e292c72f402580d6139c007800915ca0b6c794892b0d66091c1a38311062e05c479b8b5f0d6e08ac50f81bf171a09fc20380d70ace1634792804d0c820d741f8849d1aba141c2a48015110a18a422f8f21074e10d45528b3b0db2009437a83c911261fec524873f0ac21c9a6aecf25037e056c06a8b3b954a1b6459d8f3f05c6270259dc8ad145a1ebc5fd8d608b1b14fc2c640d79e4a02e406b4aa5938a272c4e78b051496326a203c34700d6139c49582db048e1acc1888f37117a003c18b8171171a09fc3208a1f035a06fc78a86b7045600245728b5f1e522cec237844b002a18d420384150bf217ec06b8aa506ba22164428e79138a273c2ad867b1ab939e673c89bf13823ba62cc8dae9cf31b6456588ad114a22a45168a0910421bd4283815b01aa20546b0cb8f138d221648d8923123e156c6b040d788de19041ae849d154639dc2b5888501ae0b0c48a890f1e4d035e06b8cbd0d3e21fc3fb8e40997b247445d891e880f101c2f883ec971b139c550829b013602dc05f88bd16771064208861707d9287e1a3806b09ce24ac35b82db048e1acc1888f370456003c13c897305f522f625984b102b508ae12382db03ba2edc11581bc80d7091c1a382db001e01ac2728a1f0d6e1acc18883171e6e05c445e81dd176e0b4c152809a917b0d1c007800915ca091c16d806b09ca287c35983111e6e2d7c35b853f1e523c5459d88bc96bf0784789828096770b6c1238311062e05c4007856716762a8414d858d017e026a59dc24705b609fc13c81ad1e7122f61ae86251e4a22f44428b3b122624744918f33123d2cee1ae82c31676273c4cb89c711be26a44c08b8c96770b0c513899b1396074c5be8a6910d5289e72087ed14921b64171488592d2258c48689650db20b8c5258b00895b32f43f740d79246272c5af89ce80d70d1c007800915ca12b457e8bed0d6225ec78a8247061e1acc090892b1e76133437686d71e52035c035888492f707843328b3a910b22141b38a27146122161b38f3c80d73c5479484ad068e2fb435886ed048e0c3c359892b099a003c0048ae515fa048479d80d700fa1b5c156897b176e09fc13c80d5027a01ac22581bf035a030404d82ab0ce63ba473c88849dd30b0c48d4e799dd239e206bc20f117e25844ad895512b225a479884750ab6322c2fd86110c32258c06b890d0c963a94162872102fe3a8a79dcb8512f604f4555c6d10745035e10788bf12c2256c4aa8959121a017c79884750c1e156c645861112c6192c5d18ea513f2035c75144ad9e52091c1a3800f1e6e2aac1568aa1053625cc7a0817101360b4c79d8281037e0784256896112b225a44b1890d0c96182455ecc6108ea304a256c3471e6e091c79d8281036607840df8aab001e2a847a081710536026c169830b12e60ab47948f1505b6002457286bd06ba1ce479e8a31157a1fb43f980d5149220840ad8549095a005436a863f0bf619cc34e847513363cfe36c8aca9e7b235c4bc89a1132627144df8b8d86622e3279dc00f00122b94789864115563cdc5508f4102e20a6c04d82d3048e25cc156835d1e523cec79e8f3e9e773cec4b04f3d94621fcc4108f3d08ea3d0c34f4f3b9e7a3cec7a1cf170c1224727a0c247001e0024572834702ae24442a480149e2719747894f3b9e763cf279fc9c5137e246c4b083311e193cf64cd8f3d12253cee23a869f0eba21d2555cf371e2a0b6c123834715563c6c13f82790ba206b40d986251e76) (ReplayFast.packedGroup 6 0x19040d98e770906019405e862309ce22f420a41b387da01ac1c080090e6e0f8c45e84af0c46105c03281a0816b01ac1a586eb05b6108c785854d0e5a1c64320866108b2114422587370d7a06e40d981bb06220c5c09080b50da212e205ac35d070202d444289351a9e271c4df8995065a180c1c440b5801e0024008862301f6056c0d08aa1016922161c0874f8e9e17f433d8885057a39b44968a9d10b221e44998475102922162fe869710ee215c14e8931153a24b23a7c9371cd626e44e0899703b22d6430484750e9d1cde36786d10e6e13041f680d5081e21ec45d8885057a24cc500cc89125922ee49b89c106ce0cb46e748858bfa19ec34b8b8d10e921ee4e38ebd137d1cde008849a8b6301ac1a586eb05b600240088015024e14e418b8f09037628cc07d458d95a23a621e4c0b71366273c03583c9068625a449d82bd0cf60a744e585a703be187c2ec85db08a219bc3fc81f514b10a76327829c879326cc035893b016e273c1e485a71396082c2c643c9936601ac16d83c91396077c30f85d90bb61144337825117d62444152812105f20dfa1e4c3c90b1b0be44b443c9816e273c4d9806b041624ea14ece990bfa2a52108c1df1499082e74c885910f217f432782bd148102de2d580d70d7e081c30c86710be20be405b893b12d20af419682db189606fc0de87f9049a1a1a05bc6bf0b560b6c37586bd06961bac16d8af70b560b6c359871909fa153400a8251122218fc341831102420dfa035c0b700d610940128347001e0024123858d0022082c4b98be90d0a0844551819710f5084612383470b1a003c4b98279035a01ac5f480250012004415580a710f5082e0358271068e003c0048ae5048e16345af820b04220a7455083c903ba16c4140812111090f260078211068e16340048ae5048e2d7c138820b068e2fca14ecbb717e5084610582710de20d1c007800915ca091c2c68b5f061e04842d8890d06ce280463d8278841709c41a3800f00122b94123858d16be082c39b8b2705863cac1b388ba84170d1c007800915ca091c2c68b5f04e2082c13f86410422292c19889c703fa3b5476c4211842a3c944b189651cb216640fe8ac910a9082e1a3800f00122b94123858d16be09c4156820b12c6386c4b2420b84e20d1c007858d00122b941238b5f06ce08547928a270792192c4e3406b80d6091c1a3800f00122b9400a891102420a72035c3470b1a091c007800915ca005448881210b622bf41ae827116be0844035891d121a25cc1058279123e06fc65e406b868e1634123800f00122b9400a8911024216c41088d5d16be1cdc0354d5d868e003c0048ae5048e16345af8f250c16082c4b14737868e06fc13c897303a6258a035c2110c820d1c007800915ca2bf41ae8271048e16345af8737016e01ac4b24737801e002457283470b1a091c57e835d04e22d7c4b9820b0e6e2a8a65ece5f0db2384c42a47378e6e271c65ac9db0db2369a39bc1970db21cda108c00f00122b9400a83470b1a091c48881210b622bf45af8271042202dc1c08bf38de22fcc63dc1bf1e592fce1ae824704f228061568cbc8423003c0048ae5002a0d1c2c68247122204842d88afd0b5a0b6c05b8a0104212c9e0e989c687930e041e44a01868e1634123800f00122b9400a8911024216c45af80b71e4a09c41c0864115fa0d740df83c980d60f244e34211837a0a9410840b7841616ac1388347001e002457282470b1a2d7c16d8bf3016e06fc0e9896306620d9c50040b797e609c405b833105ca279c3f883671c812a965878a12817f1f144f389f111322c9a05bc347048e163405b82ad154a09e205bc347001e002457282470b1a2d7c105896317e6182c138864b004a257c06b85ab0de20b6c4b38aa504f20a040de8e6f03ea0a646fa8bcb05b21e9c06a80bb016e02fc42b815b16b211542a7895918cf13a430b8418954b082c5524bf38416035c1a3800f00122b94123858d16be09c448680d712ae2fca500c279037a0ab40fa8a0097e70cc457f8893171b27f45ca420b971a091c2c68347001e0024012827112e609e436c820b037e09fc320801101f6056c2838b3a971b091c2c68347001e00245728b5f004a09c406b89730db2082c06a815b17d22bf45da8b8d01d224625dac0e9136d2e361ae83470e6f09fc320873718cd2e1e35f8c7a95c72294392420b868e003c0048ae5048e25cc06b858d04f206fc5af802504fe19041058271034605e40cd80a706f60aac5f68afd0ce61b5c2198ae296c303a428b8b3b8dea32d444f4ae395c62d8459d8d39136d2d8669c8918967734e44ba88d30c161c846a688ad114a28b442b8ddd1c112b8e72789bf123626d40748b8f145328a40824aa583ba0bea525c33107920d745f686d71a910a76123858d068e09fc007800915ca3c6457e4271804a0d1c007800915ca091c2c68b5f05b60a743208f1f137a272c4e88271176e09e449181ad0366292c35486bf0622273c1ae8aa4949719045254aa59e3a326a525c0e9109a2e3c4cd87bf0f8a07cc4f88c9b139e185c2fa892b87ce134c5e0487b81f6056a138c009068e003c57282470b1a2d7c14e8f1f0c820b6c4b9827110f6248c2d88121061e0c5c5508e37110b11540ab487b92d20ab44e5860b048e0b6c0e98367110a088443d81f510b206f443c85ab1482))))) (q (q (q (ReplayFast.packedGroup 6 0x268c442895d0ce226cc20f83671646361418e831b11f61d3c4a3408f89ae22144ae841713560d9c047846908da17dc0fa8a0d131f156c6c14417910a2574047846908ce32244c78623031e289c26b899f09ce105c02683670212388c5824a27910a25742ad836716f228dc5824a0d9c1625724edc72f068a1c524e9c603134f0fa426c8db492e30fa4763496d9d8607246ff492f865a274a48bc6770ef9244623d8cfc919b0cdc17348bd8dc2310a338c671135d22ee1bc8bfe8ce319c44ae888585f2023a338c3310ce1023e04789168fc7139c6b2467186ce1b6404789170fc6221417189ab141a299432581f50ce2269a442cba7115919c630a86708fc705e436c818f134626bc3f187eb0df2141c3688bfc8fd71d7444947e388ce11ac2c98591099a13942838df7133d1cde0d282f2811f023c4d745718ca2149437e43c98ca61bda108ceb7062502660fe8c02811f0854047809913661cbc4ae8571042226aa04cc099079226aa04cc6d91c421b0c43a867b0db207f43028099134625c4466837706f20bcc6d787cf0b3e229c66785591886205434e86511dfd1b0e0fe856393fa0bca04cc08f0e5a1ccc4d9895d0db20cc42b88d49013111763518cce887b3b9c40b4429892e0eca213c2c3145d0f26047821504231b3c10841b58cf6181415c86531ab506ce1de864b0946025e57586f4811f221439b808f012e268c27484e5131e267c715884d013326ac0d989a6812f0de41bb8371119a117404b805b00be34044c787e309ce267c2ad80e9151e2d6c6a98af505d2072c19f4097899a08544b888cd08d21174236855b012e26ac35f81b30422185c4d38f17131e074c21381f503ee17e42b185970f021e0c0f98857098a332c2e08ec30b8610f46b34097899a0f240fe899f01d231fa047c21508d2023c23380970d7e26ac715898f1b5e16644d3861d081e2a6c1eb8066812f22141b883f3036a0d7439b895d042a22ec4d581b30422269c2fd861703a6263c26c805f109a267c04c84270d86025c0038e8301aa2caa213c2f314e2088a04cc469013211b435c82db041a17e204bc98f134e26ac2138099012e10a435e8d8f0b561fac1298341062604bc7168a5f01ea268c4d984bb0a0e3a920dac88506ba1cdc4ae821508d2109c04c809708da1adc35d86ad0d660dc41f988bb135617e410681b50022363a45dce2b1b5e263c2cc8b4f134d06d60da820c910b22144d1897108ba135c45d898f0c1e322402f89ab0366269c17887cd0fa21f4c4ef87550f122e3c6e581bb1a463bcc0728940917722144d1855b05e2361c3e7899f114e2b6c58289aa910b1cdc4ae84270852119c235841f05e21f343e989df0f1222144c784e90b2605e40cd8c2d01c22e3c08189a7009a187454d488589b2017c084810702f203a45ea84e5133d1d3e71b82a8836718440d94737858608542138429083e0d9c2b889ab042217ec3088617134e263c0e98f0d06360cc418e832f13660fcc61686eb14be0aa438a899f1346190423a8b528ae30d9c16184270852107c3028b771a6a19ec70b89db06360cbc1f989b31c6e1f3c61682a9114e15c44d146c583960bb2361c6a90d6211a423681f503fa32b22d8cee71c1915a629e858a895f072c24dc3391a8d0f262738e2b131d0a9615a832d07090846234809908da1afc2f786710b5608320ddc1d3044506e61988afe836711a423686bf177902de0e98aed193502d605b83c9016a06cc17c895c83670be44b2806b03661bac1a582a905b6002400883ed1e62188c0dc85b1085e16b412889110d7a0c44090849b06fe139c04682a5045e221a0dcc6230cf6249c2a687190cc211442258963081e104c74c829d099a139c026885f1cda03a46ac41b38dd60d2c15482db0d561ab40d9806b05f225844b2892703720d7458288a510ae3a644b181df03760a94330865b06fe084462e41b38dd60d2c154841f0852109c4ae89a30e5e156c52f87171146141c0748e2516f102d61e486eb06960aa405b8381016a025c04c89ab13460dfc1b38b0517da22b449787f7057a0cb458840b5816a1ab4355838105b606e40d981df03760a94330865b06fe0054108c1750a723b720dcc34b0dd60b6c4b68311024e094400a86c71e1506ce03580b510e61ab435583810dd60d2c15482db00120d740d987190e2e190436186c5095e12e425d845101aa19b4128891102420dfc15281bf0372084445d44af8c820e04257874f10f512be737840f152202e473b41b383660d7403580b50d560e04375834b05520b6c2a5854d0a72005412889110c7e0484320837f054a06fc0dc8211126e26e44e0832d1aa5084633d8e590bfa215442c8a4910f21ca434b82bd0ab624ca05ac6eb06960b6c05a87190a9a06ec10885b10b5a094431f81b3062108461c08097013226ac4d3837f04162fb449741bb8b4e084205ac3810dd60d2c15480b5012e026421384af0a960dfc37582db00220c440dd8e86895f1bac1a582a91346026404b808f083e0e04004837f06ce2fb44978083065a06845a18dce8907077c0ee866c85531cb42a2871683670aa42b440b585b61bac05a85b10b5a1af421780110366126a0dcc381126a353c1968c4a83670e0405a85b10cb609441a5891102420b6c37583110b5a1af4217806b0012152c52e81b3010602341bf41b387da) (ReplayFast.packedGroup 6 0x36c25589f70786205c3148e6f1e551ad64dd80e91aaa1a060748bc88a5b1a8c3708aa884bf3e1c29688430e8e1b8439387250abe1a0435a41818302097a7c3c6e30ab21c9a7c2c3ab074e2cfc4ba4671887611042e342718de20c741f982710dd60c6c338811f0a9a14e409c886e87071b8c2ac83830e4d345630e85df0bb20f5c68a4f839436195c7624f558d661bbc3768f549ee318642d58f709db307f476c4dc98cf621845248dc89f03077410382329cd716947354bb98b4a196c5dc4e659cca286a6d2c4951b493dfe30a85da9efb197c1a4824b156a09ec16980809ef70d9c4c749458eda25141724f798636257c1a58353010a39b45174f778b4a196c2ec4ad3834a080a12fc38b04be15f2078c0f1078e2b4c7b941818abe06027bac0f1078e3dcc51284aa84bf0a1412f4f7381e2362a79ac34b1e690a7633d829c9ee3081c2fa4f6f85963bba42dc64b0c161bd442d86da95a3156c26a8d2a9307260c16e886c804b00941a386bb0d66125424b83b306222b44125800a9edb262436c8ce6825f0c4409783169ed711443364f69915a1c927b3c61d15cd2a6e35c8a9a9ecb18442d186bf035a322c32d8c8e9da717b44938d031da621aa7a5c67b1e953b4e0e58ed2931f263c1784f639bda36dc3924f618e521c9c3718dec825f05c40974f598dca0bdc51c8726940f0b745034189841e304209cc2dd02463b3c009411f8dd60d2c67885390a9a01ec0f48ab50015028628c80ef1eb212943c78753091e062408f857d014204e2600c1fd18013d7e0fe82f69ebb0cbc07785c397ee0e1a0eac1d50b85390629a8e409eb70edc2cb85d69eb303bc17484a5091e3b9a7abc0ef05cd3d5670984be9ea700cc1f14c118d7e18446084f35824e3cd20d6c5f50bde06b43164f518cbe004c005883a946f20b43508a369823168c3c985f5001206b46084f4f8cc63b6a2e1c3c70b853d3649a83bd12593d2e4308a490bd21a84667445d88ba13127a4c3d30c4210525ffcbe317fd3d1e00583e093eb1a844fa4f45892a35aa63ec1d318f93d0641788aa997b14d465e42a5865a072c3e082a49e5f19cc394494392863cba79fce7905cd3cf623488fc9e7738dc0b64f39950e105a448c3b311212b8e3bf8ae29db71bac76d4383870615e279bc6631a253cd629c81549e67168c4b14f2f9dce0b92796c34919e1201640287a2983b118460e4f2b8e761c5a0c0c1810af135c6375871496d320ac4258b68950f2a1c5814ca18c2235c215ac2b519413ca649d834d120d3c9e1a78a889e43198400a465588de0fea038c65500e2099278fc32707e53c761ef8f1b83d2177278cce6f12093c560f381df10dd2b060f28ac09e27199432e8c2486cb0d9415983849e1b002c009801510893b6e1a487149a8f23ac6a389089dab18446ca4ec78a763092761c5dd0cca1974612852f16193af61b183f29d6f03540708a61120d3ac60798eb09d0f197c612495392a60c9c198893c92a7254c4b44e799cf20cbc18e88ee92a70c744a94e8192be0cc44de4e7f92be0c744a44e79927a0c944784e6f8a7215346124e6b8cb61772720c5471c3538c60938e1a88d71274234846a9c4b15746e8416b82aa05640b580af0341388e1a5831284730ae411c4e1b8026002c00a80169c33002c0f545b19bde16c270bc31b066e2a244984e1387be0f646fac4311bbb004c00a83ae9b9f004c00a800b10cd36d61ec86650bbd369e29b854918492b462a48ad0817f02fc1724d8f99e2249a6c1c3d50981242e18e890a9ad31bc419785690ce1283628b8a0c9ac3213449a4d5d939621344de4d59944a107a6a7c9b50a8a23f26a3c5391a1b197c6274c7b81aa0edc63d4cfd8b4607942ed441f89be107a65ec54718b932b629e8a4a98f7141c2604c4b89b2265a52ac18f14aa0e1a621cbc517a6242261fc6b7096217725ffc4c10b9e1c4a5fec6410ca63a046474bf385ba005a5eac6b70c821762047c3d31db63c02035c08f00d52a660478a98974f023c78f4b8d811e3c4a5afc08f16bd09c60478270804b023c0124b85811e38c216fc08f05bd2dde0478e7e814f023c053400b811e002a009c08f00252d4e0478c3e9577023c55d4b43811e2e124b9c08f12e5005604780149543023c55049ed811e27b20b6c08f02d92a8e0478aa28137023c04d49dd811e27724fac9f505c92bf64e7833112c92bae01a815a95cb2b3c4b48339124d0f7633283dc95a303d41ed84c087bb07a41ee85de9593391c483833111e12a6e0478bd10026002c2188cfa952b1c5c7858715055214c4616865f11d92a3e19283f294e317141db84c094cb03dc7414a5f8696297a52cc4b9006e12ea526c5350a8e3092525c4b909762afc6b44a3793e216fa513c03700660562506c0971a6d26ce1a4846c935f1864308891c9357186430b89128f871f0c17249a3864e35224cfc6e70dd230924aec1cb126d251e426899691f7182c2e04885986e15042988c250dce3b2a3a7c2e701aa12ea338c31b063a0cb41f989390dd633c22bdc4e715bd15a64dd89050a96274221bc579086e15ea236c6eb0e3111ae4de89070a9214dc68644698a9614d42a38c2c882f0d8c20b446786360cc4197831d13a2241452f83f2883f0ef459f4417863a0e1a047c9af0ce226cc233846b011e268c3968417133e13942b44417811e)) (q (ReplayFast.packedGroup 6 0x14264278cf887c300cc1f044eb8a9a142221ecbc11926041a1f2c52b0e85006e00d807485b31c5c3758a50847f0eb41d385c512f9086e380821a83031bac042411f95220f9403380b9081d000e0c0896112be000c08f823f06ba13744b485171bee06fc4a98ac906361b6439c8967087a243416c8e5512c50b664af88c112c2187c16c86410bb22acc35886d51b123454275443d8a2e22fc4aa895b05b21914328828d105639d2146c4dd01d20a3216cc6d91a7108fe4b481bf0a2e1b6426e80e912ce08fc32086450ca20b64325890d12c6187c5fe85df12ca0edc1718f4109550b664b381bf09ba03a445f895512b6074c4b18c8f12ca39bc146ccc901b610f211fc5170db21bd444c882b179106865358d551991047e074896109ba25a428b8383114a212436c8b61117e25544ad86450ca22b5473988c50f2e3402001c76900060604685851d12c20d744af84dd01d222fc4aa895b0602047c47881870a32068416c89630392076c0ec855113be137407489ef1992129425580db0b7a1a8c35283c313ee1ecc40b86770ef60a3411f42d9921a061c37581bf06ba137407485511e0e0c6c19b82d91b1d15463c1810485b33ddc30f86eb06360cdc49386a70cc62b045f6844f15662a6a0d0c8f10dd606fc4af88c112c2074c0e58b6d12c6249c4ac8663069233c430e8d150bbe0b741e88550823f1bac180896106ba1bc44af84dd01d222fc4aa895b02660d2c6c4811f121a1d2c05a89631f1621b40e481db03b211b4493865f0cce01ec62e84ef024e3be41bc8377062605e435d8edd02de068404e876d15161d04082811d091e1dbc3c1411f9182074c0e582d912c6249c73e806b023d1de63338c5c8ed306044af80e912c21d8e5ad82e88ebf1f1c4178bc88e970d2c30f86f10dd6362405a886d1772079c73e8a270e3114761b8893c8a13198438c40038302258463b895f1a16000c28485070a3223c416c851d127a2bcc5aa87be8a3b2434284851911e2141c0df86f101d21bac1a580b50e321904513896303b2249c421865f18ba1d2c6c6851c8e971da44568681945a2bca28ec1d9124e076c0e4851911e20d2c26e80e9117e25544ad86a30dc20b9c59f841f19061f142dd87630e962084061886d00f63be40bc8ba11726018216cc1cb1d120b62284c0e9047b36345e440039a1606044b08c77037e257c18d851d0a0e146447882d9121a1a0449e86e50646249c3af89630ed222944f786e50392076c3b488a510ae22b43ea88a90a12145426e88bf12aa256c68887790e96000c66d8c830f461dfc33b877d093e08f42df85fd04060bba3bccd2f0b6a343a3b4c4dd01d21c9c2b78a6c8ebf187c39fc6631ba51a064b0851d0a3223c428485150a0e0c6c0df86f1117e25544ad830108da02d451389630392076c0ec833f0fca1f9c4fb8747091e1b842cd867715c50b660df86f1042a074c0e58963124e33c43318cbb1e061bac62e821b16e62ce414b80bb05b1147628e893d0d02305c41346a78c3e395a28ec9611eba243426e80e9117e25544ad8681104e20c44158a490eb6212c35388f1030e1434085857d0a3a007423d8475118a0184370873f0ebd1a9e41786eb06020c6c4b081bf0de222fc4aa895b026602d47c5846d0c82289c4b181c903b60764493833f1086197c3f287e70fd231744fb87690ef213bc247881d0dc2166c35347799056212c41684dd08e60f0c2be8779031a01ca513c6eb0c3e196c678866118ba049c458886d188a1ae451385da988b196c3308c5d024e1bac6788317188a0a847114f8b8dd606fc2a685391cfa3ddc4b181d9124e2ad409c807b10d93dde30f8f769ebb06fc0e981cb12c6249c3318c8f12ca39bc3404e7d8a9a14e462e4e6f904e29245824d0b8302259a570c6eb15c131de0c08c7712bd31163758cbb0cc239f462e48c58e4a39bc39341818302231462289b51d0226f41b38d0a826f04dc0844d0b9a161fb43f78a4913be28240dc8eeb037e190436c82e30c9626e464789b69e57123c4404c4586ce231479580e9138a1b6419882e70f7e279c52487f111321c941c2868d03712da65b484aa96ab292462248c586ce23144da84379c9e263a12fc7f5109e1fb4524843704be15e2462c18116aa23147c5834906a6252c1b18f5c9f1724cc7c4808506960d9c7ae4f8999da0d8c4f387f1125d23161b388c516453d7647f8c971eb9231646287cd1729231672788c491b3197c125827a823f047c21648c583022d541968933065e0c740428c6901d2277c17489ef11fe1bac42188d911ae25e44d08a6d172a05e40c5817d0fa61e240838f890a0e1c6432f8e1b024e3be403d826f11893e2600e80e9094a12ac351848d0e4a19fc6f682710772288a77cc5391df115465e885509f0f0f0c2554f2b831e13740748a6c9d771454239857c9cdf157c6f64e0b9e0e2122256c4ad125d33ae2d285d89087153435ac6670e310e0e4ef82e8830326ec0c089c31d762742138c01d01d2074c02d805f038633aa0c0c9bb1386063c67183f30dd606042838519120a0d2c7954181938626ec07481811e0e1fbc1b38d0a830326ec4e1818f09ba238c4c2831b065e0cb4482893904e2272435a8843104e20c441589fd14921fdc425838306ce0604705484383b607244e1818f19c60fcc37584dd01d2238c4c289ad1992) (ReplayFast.packedGroup 6 0x6e455b816309ee036408d4f459dce247c30789969dcf180c302891298f30b0c2d186110d7e017c3078d9d044a06fc0fa8c789c7b0e040018c9f8ad60cc4296899d12ea38f2160c3310fee28b41608c9f1c3f3bac6fe8ee698d331a470f8f37933627142708f7a9c3f31a470f89231396390479681db03923cdc1f98bb906c63d0e619817d031631d47a0c36311ce26244d88dff13fe0d9279bcc691396390470f89231e5a076449d84e506ce298a739c0e1142d298e47483810b86241c29f8e7300d60d1c72b849710e203d403d82f102b627f40bc8a628b870614070832f0b853cb679683f306c631d45814f2d89ca0e041b38f2d120e39cc63a82e49ce714fc474831b15ca39bc0358a61092e21c407a81e300f639cc0ad4f2d86ce0cbc3e04e579cae12ea787c0f502b53c0e1ae83631cde0fca1b4c33106d60da46ff4ef9913e28b47754c6998d2142628489931bd30d9c6f445098db20cc426c85091d130d9c7818e8898d31b641b38f031df231a46744f0387560eb476b4ef98ad63a02284c6d919d22684455818f0a113b1e1988ebd830a03842e14e899bd20a4a740c331052539be0128e6e9ceb03cc07a80168f83061407087c1070d39ce0ac8aa10f1939be0358a618a7e298472bc4b914b203cc1d74d9186ce364272ac18511d539061c080030a5a15ac4ce8975137a3a0471ec3670525388e2978ec69c3b199c32f8f45184912b619684ac9c031bac7964df78cf6180c2f34df180720eba6f1c0011375374e3398b869b1f1afc30885a3191617bc0d68d858c6a323a6bfc53d0e5a2d443568f009a1b28b46f84ce38d661bb43778c939c2612e25edc53d13d2292c32086b70d2e083c5ed429594920a5255fc53d0e5a369458f8be3157e34344f44bf79b921fb25eac6d906621efc44982e51c0206e40df8bd495531b641988d488fcb114425c40d381a617162a485370271154632986fc8237110408d4043808601042f540018a5a1f942e283f311c626b46768ce30dca0c747c487bf030a05f43eb8a4915e20c1466e87250e4e13dc2a8867700011f9675e85c586ce361455483810b8a14b448280e90fca324c49c892f065a2fda649c54506962394375806b1a8e21bc03d8c9305a60b2c04d89dd0242055a6a3c8e505ba048c6c483170542092c4ee837f02ae1fa40ba807d1c663092649c34b11ca078c03d88d904f20a0c122866713ba324c6124c0582460c2407d8035180934e618d8349030a28f468c838c9a5f048c4334d118016005467d4cf9956a00bc67c44a9891612a2567c615159d343e06a8f349a170d2c1a488ec803700fc00d4cfd83c23cda149cb2305251a2e33b868a84e300fc13843e58db20f925d6c6031759314e1bb8c52918b3d3c4624cf9884a3df2672c3711eb1027e19c8f828037027c00d4cdb875a336a15ac32d056930061978f0e81fb17f407e47e9868e1fa2300c601180132a622a8d468edf0d1c3b7484386a6210a649c34b1df123661a488d89907168c7bf4c1d8086307209cc3470271023e30e808e98ef185467e4c4d8a723c0a4bdc5a712f5311635f8f7097730e044a94b938a7a39024edc6eb13b52dce1f88f4295df114c7a94acf8b462b0223ec6a5095110e634b869d087211f2554c52d16e62742505c6410d2d1b8e0c582c707151a3e449889f14921fdc392868f07090cd619a82bd14161d2a1f2c6e10dc61a8c1f247e58a5a31323bdc07b10dd14b65c98aef18921dec30f8b73139e32a45678cfd076e0d9c07485c50ad614b43f28aa896e703a41988d7e96db0e1c392817d031637b2577c5c516e62bba4f6c66313da2b02577cc4518921dec30f85c50bc20fb4074856b15de13a41b38b6d177214b41714aef95de266a622c36718892db61b38b6c988b137c0748c490ef6187c24e867b0c06122c1f48db91b921e043f6882710ea329c4978b3f1f0a33d41db8aef136224ec0f285df142a19042f3869710ca38f416382b3114e15947b14bb9915a1d6c26987e51bc6041a5d0c5d9181e199432e800a8ef71dec5c9c5c516e7060465442f593fa292417a872503ea19cc2fb4aef86ce2dca296c3670a5a361a3bdcaef1396236c4be89a5066203a417389e70fe222643bd4b7381d22db619886d905c63c1c4524aef95de0d9c5b68c69155303a42e2856b0e4a1c9c33b848b09a60bc46c287cd13de2aa25b6cd870b8a15ac296c0e909a60bc46c287cd13de14b2577c33115dd2c462aa8b788aa305f42a84aef8c962b8e3be8afe95670cc433d864b0db22bfc4498a4906ce1c92513c819144e23ac4848c43057a3c3a523c2e3148e2df2513c6eb06923b6c513865f0e2e14c46274a9b884e271a54ac6611871231618d86eb10322312548c42712052a2e4968ba71ea1294637386e91859289e2a086670e35060618e81810e5a0c6c197832d1529231638a87171e16196c2988c2d066630e240cc54515c106a60d482028fcb1f9445247e982461dbc0aa47e7874e25f43058aee8fcb27bc69e477d8d02227a3bdc6d91a420d9c5888365070e1be46f782c702fa38723b7c5330a8604e609c86ed00251da664683f28e970cd473d470187520eb42f346a78a1e1be22e2c381093a000a2a8c18b0ed914ae4fe8a4905ee339439244999c9e04120b5cc171125034e091816b1d26034c03e86b3093204e228ec6e11031))) (q (q (ReplayFast.packedGroup 6 0x36424980c7022e07cc5248789020e22042638b6d0a5216cc2da83f70889105e30486e506c62c0c3df87c5149227c4392872719961a342b0881d0776171a12fc36304bd0fbe2458d5919d9097e0ec8a87125d063e0b789c90a121bac00089bb0a7a063c38b871906ce170c178890513fa1fb449789391c3a01ac2c38eb10ef5063e284816f1332136418d8349069624e448281d9030a37a20c5c5c311fd05be312825f06ce14240b7818b031e0fcc71e831d12ba2afc17889fd0f9e1fb4453892f19b224cc6e089c0831f38f430f820f031e1afc2d18acf19163ddc4c781bf095a24ca0c7ce3d031e263c49988c503ca38047bb8468831f24bc3f687f51492213c1f7818f0ab62c146e8899687df264c4e083e90c0637220c5c25f02de18941b385090a7a13944fd872d0c3e1b543568a5b01aa368c18d8a1682df189412f83670a12105c0b783f3041e257418e818b05eb063c619418b863a1b944df8c33142e1e2c17a817d0316036407287bf0fda0b941b28bdc82df38f4107887b12ba311430c86bf02de063c2ad8dcd1ba105be375875d0b861fb447f892f0a960d2c73a89330e32210c32f8c8b1c361adc76e8f3502de0fba43dc87b1216257671e8b72921738f44c7878b93820bc46b68b7c882f189412f83670a121e2c20b83f290331afc30c86d4882f14f4272872d05e21b944fe87cf0fda229c3938d73082d1e2e272872d0dd620646d18cad0692122435686d50c323adc26c878b118a24023c5c4d90f16240c70189368f170fa46d48b7c8c4b189412f83670a120e04107852d00061cb43c5861f13da0bc449889fd0fda24ba462c18501c229b23c5c3810a5a000c0c0872d136e1e2c47e881907e61b944ba899d11a6182452389b90d7e18643ae8c5118661efc3f688550b2e05f40c58b0306ca25b23c5c0e11b010ad631d831684bf0d9c284825f056a0fcc3c5852d12320ad4462872d09ca14f453d89fb1216247c4f48a2f0cc63462462c91309b2246c540818f0d7e25723c5c78b11892b2e25a8b06918b23144c98c9d1a112316372831d1a12109c3f687f10fe629243d48821159631e44e0478b856a1cb446284e50a7a29ec4fd8da313d20c6c3208663084e1e2c4cb49fb8d661b9c3748c92918b14b41078381194239fc21389b8856b0ad448984d9118a27ea4aec91b0ab6244c1078a811ba218442d185ef1666211a462c52d1232244c375872d1032368c27288eb14f6247c1f48ee717ee34e215ac2b5118a38f44ae8b73931e264a599ca491e5d257646286eb12ba05e40c78c970a960d2c2758e01197624cc70d8d0f05492576161805f1c7a2cca462c6eb0e5a206427289e9118a3d3c53d8b7311ee25744964b738c821e2a4aec1cb0f811e2e30782c3070a1fc43f987a91042367434b867b12b90d7e32d88a284bf0d9c284825f07e60d7c4898c7d13290d7e12f878b1c7a0d7c48d890b157f11d42ad8a5486bf017c1618d090fda1fc452487a906be2e8c4df478b8a5a1b94396878b1232139429e8b6b02f2163c2aa8727115a1fdc516892f1736242406a8abe96d713946558f3901aa2afc621478b80be2dac26c853d09ca1cb437282c30f1605e42c785550e4e22b43fb8d0896d714b463e89b6963f38ac481478b8a7a1394396838b0fda1fc4524878b0e4e042c2aa80d50b1e162c58f8447017a1212518c52d136918962968990871303845bf425f9a8e189471e849d0de20e24489898d12d6231c4ca89931e2e0b0c0e9855b031e28c46008b6b00b6097a1c4c6eb17b60e244fdc98f12350e265b982c300be27ec2a587190c820e240be818b031e26fc46b897903a62e8c3d287a70f52292442b88790db6332c34b83bb0cfe2f7c7b0438980be0b0c1c58b6b0fe2074c6e38389137d27ee02f82c316e6325c1c58b6b0fe21e2c08582e113f52f6e18d834b0692325c4fd8c431bd223aa312c6eb0e5a13946d18cad06360d2435686d50bf620643128bdb1d6f265447b8e0312592f6e3758a2700be0b0c1c287f10fe61ea4410822503ea2f6a6a3c3810a5a24644c880030e5a351a726ca2d05d9172639684e50a7a27a436a86610cb617245ff8a3317090ad629683811232000c39688191e9e23f4498818501c20ad2701c2bd03b230026f4c0e114520bb24fdcb73058627ea656c72d195927ee02f8c97071a27ec3f881d311a21e2c4df80e11c99351e4db81d307022464001805f09b2206470188fc95730cd44e8436983ae071c1b4477b80d60d1c0ad87e90ef5142628489d1157237a44e14cb99972241255cc56b0a1227444d689851d0123e655c81d91df1179e4ef85e68edf1dbc6a345098a1223e479b4d8f98b20fca634ce2b133523e62848c6911f214b44de84e506ce266c10784d91b0a273c1f48d8f0eba0fcc3df8ae90fa6208c263848917723ada6c2c61f0d7e168c7548c8b0bde08a46c24eb79d6e0b9a6c7c52d137a13941b3875d0fda24bc531893a91f3142463489231336083c7158d8f139d142647c85089d030d9c740411b89ee1b643f68ce7023538f626c84d71325387e35f86110b4617bc0d687930bb2176c53382db0c6a1af45eac6ef1c25179e1988e1e8b3f167c2f348f998d238f462484e50c3e0d9c3ae8bd4852723cc47c829289ef06140708caa82370d8c19886d90fda1fbc3eb8a4913be28241828bb316ba) (ReplayFast.packedGroup 6 0x60435f811715b6063c08d83d3162a2b0c114870b1c8a125c780411b80e6045c0c7811b058e31242738367057a1bc40c582f10a9627f43f6892f126605f418e83f30dd60bd20bec2f113fa1fb437187cd13be0e1c50b82e506ca05f406c80e517b9063e624818100e6045c56d8145031e0aa41e98d85162a079c0ef822f0762319c24b85831e010aa60398c49022e139c0a2818f06ce0aa41058f2d05e207240ed81d90f9a27f449d89df0fda298c37183f317720d847a0420b86ce1b6419887eb170106060398c490c46046c1f6811709ce0604163820b07a63d242078065062a39dc047420b86ce0af4039811b022e060416389c106ce0bc43e788a700e6046c1638367137e1bc42738c4903163234171820b0a960fcc36b893305eb11b405a88430cbe39d46d28e1a830306040a2818e857b135c4c7418f857a27120c0c073022e139c1f68c490c4606041e98f49081e063c1e984e70c461b542c1822f15063c020c0c56b022e0bd41b3818085eb26a44e789811d0106062b581810553269417a89ca830301cc2738c4915662e5410587cf1276229c5318768822f0d9c7208117086e28c208bc0731892188c08d84e90e5a1b543548181172a0aa43e6811713be390a05cc4e70c3a02e2163c4e90a7a368c35986e70dd20ace52c84b9079e37d2120c1bf0f8104e649b806b0272219a0a2c4d71ef502e61e98415081e02e4033802b0052359208dc14502360c6c0398c49056609046c889bf06ce31d4163424189ce188c161824086333b441178f48858f0c6c17282e703b20384499835311fd0b0e386870f011d0af64bc89a11d010ace1c080028527376c0708be6828b046c03983810e72051430e8c490006139c120cadb07a61b541f68415031f08bc768414582360e0439c831b00e6000c56d81450db20b1c7444145938a33fc4e7411b80e613a408d872d187614b41c081450c3a35fc4dc8f7905f60d9c47e875d13da06143f68e6d0715051603984e902361cb40a2818f0c461b543568b56831f051403984e902361cb461d831b031e0fcc1208353052639545b5429385862a6c0e98c011521090615e89c704be24da0c7c31b06920d2c5138c430586300468589010416240a0a2c07309d2046c3968c3b0a5a0e044dc89b71ef2082c47e893109ee0d241f9411b80e60e041f781450236063c311835706b2079429f8aad0d6e3c020c7c18f070201cc1f78145023623a41b384e90482298c1ad424187a6188c29f8b77172e02d478080f30765063e36c807306360fbc08d83f711262924674889f145a051431184e90ad60d9c19a818f03ca2f0c6b2411b8236272c1f781451e5a076449d81c903b601cc1b384e90636298c7a183f282371b642b5831b07020b1c14983f306ae0d9c08d836104ae0e1437182b305ea2e0412088930f6a27f4594808685eb25f474042418db2192c5c088930d1e1f5c5248241017d0a4e18d82c706ce0cd414942c78db233a44d288a514122e02149c31b031e0d1c2e18292831f24a4740414580e60b1c30e83ef07020bd4491818f0a7e3c0404786b7155a051413a8356828b14fc78086ad0d760f4c5cb80d511d20d1c49d82a506ba05120c7c2c300e60f4c18d838106b6241c0c78a3d1802273c3f981bf0cf618144108a0b0bbd05161e9861d09d214fc5cb8f0119c603d40a280f30d6e0c6467d81af15590bd61f78073058e0f4c30e84e906361b641fb8893113e292467482f5084e0d8c20b83f2884f1b6419a82e31212063c48f441780e613a41f782c707a60c6c1fb889f0db2224c5248ce905ea28b420b8909068e390c47544178c3a0e0412b835b0a7e3c0477586b7037e2ab217ac7f7063601cc17a8e3f1a1228f41ae83f3082e0b0401e88b71cde22ba20bc8c311e639bc49443f783720dae3b886410a0e023a17ac31b0702095c3a581cb06b6227c6868b96858f0c6c16389cb1ade248a163c31b07021b6416383f306ae0d8c12b82f5122a22cc48e895702362e041b083850dc6224c34782b30eda1f5c52480bf150a090657887250392090217acaa91a12269408d42c786360bd448a88b3121e247416388eb068e23e448442c78db22e0444f8a2d0fee0614763838d19be0dac163894485eb0c6c3f38aa911b6269417a889f03721d2c3288935063e0d1c48043ef8a5a327c4de431f9bde28f465787ef0bce205a17ac7f7058238fa15ec4271a3228ba0c7c3d3162a09d456141178a5a23f2039c16f13321424039811707e60c7417a89c3063e00040c789bb057a24e429e89050cc622146268cbb19e2309470989fb00fa161422d431f82de045c1f985091332063c49c8353120a0af6070818506c613646058b66829b384c22d814d097d063e08b83f306c60c7c15e89ff0709045e0b7811702de14243758073031e00044dd8d690a7a380438b8719127238ec24a83671d7a24bc48287ef1dba277c2bf8bc31b49063e0b785090696241418d899901c20614760407382de01cc08bc9c30ab60e04001899909b20d9c4e1838108ea1cec2338a5480e705bc4e48999135a238c4c285090de215ac0c783f306c61b9418e825f00e61fb43f787d71492277c1818cdd0e4a2e6c581867701b203940e48c4080e7097c27b83ef063a1b941b184d90dc60d841c282b30eda1d343b387fd082e076c0e48dff0e8201cc3df87c713ce)) (q (ReplayFast.packedGroup 6 0xb1e35382c70362169c2e5895915ce190438786e30cb619843e08c5d12ce1b1c519470f81aa06fc4b4870f1de90b1e3f389270d4e172c4ac803501aa06fc0f5886d019e03cc478833705da28b44b38f010ece25a416387648fcf1a9c0f282fa8d4f00d43f3886d03e203cc35388f08fcf06fc4b182fb042a172c4ac80d5117e256c0d181dd124e259c17487bf0f8e1f144f389fd0f1227c444c8e9912ca2b6c17882f30522080c3d1876f09ae0414152818d010d1dbe611896915ca1b22353c2fb12c6172c4ac803501aa06fc3b781dd05da21b43e389e7019e1e2444c896709ce1a9c4b28adb1d92308c36489688d4f035417687c513e228b42cc85fd1cbe28844b4853d0ec91806300868d1649172e4b380d5037e1a9c2e589690e1e0bb43e287550ece24343c585cd11e11e2e01a81bf01e621b463081e11a05173606a81bf05da279c44c87c70f1232bc2e68b4b12c1173606a81bf05da279c44c8def0f8a1d543df8a49006a22fc4ad895509ca2bfc36c87710ca61104283892703c221b406780cd097217343a58c610d7a0b14158868d19c629ac392837512791d9e06a81bf05da279c44c81e51cf6249a2e5c6a7006a03540df878b0b9607940ef892710da03cc478833705da1f1c3c48ec90ef625822e5c6a7006a035448686e31b4625842e587670a961d946d988f08f831c5c38a8f0b0a6a196c62e478b8ba21b3c37187148d4f1a9c17d477f8e361c5c3748ba68d4f258c1f8803501aa06fc11882e90f8a27c43bf88f101ee1a9c008876f03e11dfe01a80f310da07744938e9912ca083c62246a781aa0ba43e387890c123b244b086a70ef7308c6d184e50d521b523b7c03503ba21b406580cd01e62b2473c86eb062e09b438c85350a8e222a3b4c0cb019a06e23b3ccbb19e21c6449381eb0cc20c8c19b81af0362317449e89e311e1172e0df80d5121a259c6d1803505da1efc516874b0eca32ec678871903d619842e581b1146631723b2c54b0b0a23c23a5c6bf0d862592387c03515922b9407981e110d91b8e35886e70dd2384c62e85470cc227ec2eb871b0d9a259a353c9690c9602fa347c423085e19b2324c6eb0e2d1896356853d09710c5615c83148bcf308c38a45c38e461ca41438db689e7135c2ad8853107a25641078ad108ea32246e8896502fe063426286bf115a217c40888bf12aa1a8c35284f30e4619cc6f6843b0882170c20285bf00be258c4d78bbc8b8717ec3048f330bdd16ce07a858781e621b22c2c961030e214c2bfc507041514a626084cd09ce156c6e889588323192470640d381e6034a0afc48b09a603a41608b230c562eac0af80a30a460642284c07312721cbc49344f98dd61ba409844f7892e125409844ad83a6089a233c15313c2163a069c34705ba034a222c5371dc100ee1a3807b00762d941258278886f197467544278c9626da20bc6671d0d0fde325889487df2adc5078b5c87c31154337438d8a9214dc70d411b85ce036408d438b83b624fa1c3cb8d0bb902be0ac80af02a90e166fc85c086d306fc174436787ea2f021b2c6f50d4223ea1b1c0e31c950d86496866715150d664df8993109a246a1abc1d916b10cd628a8f868667210c18ec43106390cc62ab84f8863f1234252431d8026344218ac60b039e0882154c46305510a960af810481cf039c152877e85eb261447189ad184a10cc53542c181d22bcc2698a2885771efc0f98b78856b3c4c49c42a988c2370a152c1ab05e5097e36e86a684831ba40094205840a06f2117c6ed056906e63768ece831f05640aa807d00f23cea0c5c45307c106063b285d882fb01ac433414583ae0bb208dc9f7038e2c72039c073022e0604378811b093a0d9c0be89c907a635a40a28a4d0ad209047354145822e060408d817d139201cc0c5893906ce38041f9814505e2270c4fe81b90fda0d4c65c418b823601cc08b817d13920f4c1b3849d03021bc40c58535149a14f42a585691c7616947358ead192e0ccc57381bf12420e1c30987f1139a1ea476c418b823601cc08b817d13920f4c1b38181028a270c271818f13aa130424a80d51c760a940c541b989c606e44ea8719092a38ea0bec11b022e0d9c0c0817d0a7a08ba0bec11706ce05f4117c2bd138505f6117811706ce060408d80730702138c0dc87190b86241412f89390cbe199c0be8c2507e6369418e80d5142d097e0ec84ac845f045c1b3822f0b862412117c181022e0d2c1a983f304be24e2105c4d7147d06e6271853d0d66204c4cf418b9d5e24820c2c3d311ca18845bb818503be3ac474a8890830b0f4c5338aad097e169c7584181822e06040a289c2830301cc08b811b0302063c1e989d10662138c4728185031624e476181e903c206fc43787c1092e2984482418b830a045c55c418580e6045c08d8181031e0f4c2718185031624e449081e51d85063e27186b70b4a388c4ea418b822e046c03984e311ca061449c8f03120a274419889ad11c62614160889f03721dc4220831e830b045c08d807303020f4c4e8833109c626b447189850316227c3fb8a2d058224843108185120a14fc5cb89d51d621adc54f4185822e26b44718985030a03841c682ed05760da20c5c1170e9627420c0c11713a2082c4e4417d8a7e138c472806b068e3ac45cb8be307aa1dbc1d7411b9bc6045e0398c490c46) (q (ReplayFast.packedGroup 6 0xdca531caf51371298618d87170c921c6c4a2894f0cce0c8c49b4a5b8db22f5a52ac339148f194c7024a3f944e26e403989650e5e28f657a89ce94630be448f4a27944e28be62c894e92bb0d44397895d0e2d289e5138937145e273c19c865301aa1f9a517c9cd11f228a637583450e5e1c5a513c8f902fa240c12b830101aa0d0450b89cf122e0b6250bc33b0dc505f607a80f302f9282e035834d11c217142a4853710ce373c03d851293ff01ac0aa890b1a5d27b619382e485270cec14949e98b8a05524f1c07900f601f455189e190ce26be4428d888323029c1b98245027e09fa0a2cd231de6041c17980e501b2250208dc191023603940a2438989c2017c1c4498f8d660c4236ec6dd0a161bd24b6c02b01810f263728a6e86570cac1e4495d8e3619844a24957983a07e4179495182f60412029c053004d251637486e71b9d20a62b58cb1105230aa49fc72f09ce273c7528996925f1464557421b8de2086a48bc72f13990e1e24a84b3070d1fa64e7831b06720cec1938afd126e240c4a7819b0a7e01ac485886701e61fa2485c07b1e1d23e60398964918b0d1c1b98156910b1bbc3768dce8fc732ec1ef8b1700151cde30e87e2852b1b643b88295112519565c68d12870f1adc24b83870765189617387370ca914a632586090b7d12be4b481ed8ca61b6425741018c9e182c0808c9912ce217c3d7831503ea072c15c8c6112b228b4598893d10b221e412b88c505d2189437580d503da03a438b895f0da2307c34b8add1ba62592080c56b0c9e182c15c81cb04ae259c46288850f4a1efc4238855044e0ba42e3800301aa07b408083b70a5123164b48ae5017d22160f986a509ae29d243dc18707111c963778c5c8c63168c5a245eb8dca08ec48b41a78a06278200ec0e9104e20c44fe81f3145a1d6c17882f317820ba40838105054a0a44717801d0146288c04383e90f46085a0c7c1fd0c0a17aa064c6e5060a2bc40878111184103160938159031e01ec4bf4023851e008c57883050e4a18c40d380c51881011e064804690870f541e78ddc906f31d450947c185722f2a3bdc779124d1c4621880150016004c1d783b30971196632c8265087e171a385c6b30dd21b9c25f897700160f8a10bc21715a5195601182e11bfd11760f98a4908b9189618d82e4885310a4312853d0e5a27ec38987c10cc2196c2e78711161a3172312c4290c3e187442144298e1610a4421870b12b210a4486860f0a7a1cb44fd8a7b13d22594331867b03fa0fa476944298e16256421489650cf63cc4301856b0e9614f4396877b01aa1b5418d83e909b23ad47608625100e05e41db86550b291c2e38586b70b4a32f4780470b87a62b9c556865b019e32f42604429918229ec2d1883708521c2c57348439e62083c7b24837841e168c35f8ea9191608a47bb481d8dca349a409c6650cba31723fec9271a061fde0e582208feb03d41ef84c08fe73d3c49347f180ba063408447ef867239923f6c0e11d911de632f87788fd7122c6158c950f05161e2c388f082eb05d4122837e8fcf2c3c17346e385ce279c371478b81960c4a3b7c35d05791d9e62c893c81cf145c36c855b09160af441b8b7906f20ddc0c6883d106a1db43ea89ef01ce34da3b2c6ed17a91d2e3968a5b0a7a1ab45ff86d48e1f0b141588a6a8dc722646ed44298b462c544ea8b1303be10a233ac55b099117363998a7b09ca06222e5c06b00fa01e403d8aa31122225c1baceed1575058e1ba830502c61c9a2e4c3451ae1167e33a859e8b0b076419182e48a27092c4b9827e86e70d1c05382451df9034e03580d301ea21b21b5c61f17b10b1e35886b30dce341c65e8661097e033c2ee42c3924e340c65142758e5a000a128c251062107b607480e112be152c47840cf92ce0b0c4b486d904ea07b44b180cf121a0b1c18d80d5037e22fc4ad895503e20bb44ac87bf0f8a279c5248755113231843c58aff0ee237bc16282b111e21944346851314d61c940b28722858709d40f68963019e2434163831b006a03540df81f105da25643df87c70f8a1d2c3c487550f1623c407b8b4b019a25842e484e50a7a27ea13ac1ed12c6033c48682c7063603540df82ed0f8e1f143c4875504ea25643c588f11696308c2e6896884eb0354163831b037e0bb44f3889903da258c161896906d62bfa0f8c4e7017221cc5a741ed819e0b1c01a81bf0b5e07b4724831b01aa03dc176835313ce25a40d1c8990d91033e4b380cf03ba077c163831b01aa06fc17687c513ce27c444c81a312c213940f841a3858e033c0ee80d5063606fc17687c513e21f1c3c487bf13fa249c0ef89630346085445f895b1d320bc426b8107020a0bcc14882a50146254410141f1924e258c74c876f10322592067c03510da03cc163831b01aa06fc17689e71132033c4b4835b03ca1b244b140cf92ce0b1c01a886d019e09d41a4893d01aa0b1c18d81bf05da28b407988f104620dcc06a82ed0f8e1e2407988f103e21c4c35486d509ca172a0f8cc591845033e4b380d5058e0c6c0df82ed145a00d443680f311e2033c0f8835506e63c0437580d5058e0c6c0df82ed0f8e1e2451680f311e2033c2c287131d92308a2c2c5d509721394279896086e714f42c2428f86e60c0c14787248d4f0ce477a45cb9d922582163c5cb12b21a9c163861d12cd) (ReplayFast.packedGroup 6 0xa562a3843084bf213446e417d80e621b208dc339023505a606581a6828732bc6f7857113be050a07cc0f91399057e36f832a8287250c40b4139867239ea07cc0f9145e247a07cc29502d2273c07c89c111c2057c18d87e906760c9c19c8afd1372240c4a789370336278c0a185430a66373c09c824b0a2625cc32e83a304f2271c551802b1562251a0a1c15b028623120afc2a7137205a44e7829502fa0b9c4f3889911f20e0407c89a913021b64690825f1bde1e5c3ce815e854f05a44e7829502fa0b9c4f38899054e08540f886c9138d0a9e14a817d132e017c17387c70f12312c083429581f2270439988f882fb03a44dc80d501f2270407089030a7e139425d8497092a1ab435d8add17c6130447086d502fa06fc0e58b270e6e24dc2e783d90fea384c433813904921ec431f82a713ba16542338079090905f647c80e91372035407c89c101c2240c29f84e509761ab436a84890982066c2ca858f0816155462582e5029613120b4c8f901f227040b489b909ca0be448f817d132e017c29e872d189628a44a78a6106e2306441b80d50e96271a0bec16901f227044dc853d0e5a0fb417c891f1452253c53080b906e220dc4e3416981f2270439682f9123e03a44d488df09a6122c00e8bc90a0e28a4530894f18e20b9a011c2e50dca008a07cc8f909ae05f407c850702d218944e78771112622740f9884f062a06340bf832f07e2156c33a829518390cbe07c850715a2265a18ac57f01f105a60be816901f2141c4e6872f179a273a0bec16911f2245c07c88f9063623844e7833b064e0ce4481894f126e01ac4f1831508aa28f44dc85370b8a373c31d865d12e6271c13c8df1139a05f40b480f90a0e238449f84bd0ede009218ac0f911f2273c193894f067224dc19d89031416298a0b4c9cd02d203e4283898111be0cbc48183150a96152429b89cf15fa373c193833905f2253c49b891f141604e4320865d0032271c79286d90dea224c44f8899113627f451688591042372c0e287411052251623d82c50d3d20a64d488df0f7334041784365913a21741b24315862a298c4e745b18c962e3c5d48b60862b26e4039896505f2247c07484dd065e240c0b4831b01f2141c4d489810a7215342d889451b9e24dc38a81cb0cb60ba41c189c70f8e1f343c187a71eea0c544178c6b05e2036c1528940865f05a407c85071352237c19d8337064a0cbc0708187139e24dc4a789651db63d3c17c864108aa197c4e3891f1b9e074c5c784ef0a6a1f1c3e289b9105e213c4f884dd01b63aec7ba8cdb11f505a63dc89cf0cf226e44e68169120603840c388f91e0e0be43c1891f13fe38e44e381f1132d05a63dc89cf139a19e44dc88f905f227fc4e381f1132e138407c87b9139e19e44dc89cd11f20be448f89ff138e07c47a28507132e11d452a8169126d1ee607c86250f722732312c0e101d218923dcc8f905f2247c07c85070f72240c2a585390a9a0d444dc89451b9e1c5426e8af31756190432d87c50d4a271c59389f111f51ee647c82f9123e03e428381870f72265c5c18d571b2d1ee63dc882913711ee60c388f905f2247c07c85071352237c2a3853503e225146e789c7164e3c943148a130f7e1f1c3e289fd14921d643aa87b90276221449b82b90382193c18a806d04c227d40fc8ae904862a1472e4885869e3b2a312c9b90a96240a2d8c0f90a9a14e46e7894506363b2a0b4c4750cf226e407c85071352260446f81691126227c44e89fd145a1d6c42782f105e60b943f8857702ca0a4431241698a0e2adc37e894f0c82282a07cc9cd00e625945188a27139e03e44a786df139a05a433c89b907da135c4d4898111be08544d189c70172265c02f85b10f9a1e0c0a245b18dbe277c5048dfd0b6227b207cc8f902d2135c07c8903088b03840c38b9e81f31dbc51389cf139a05a433c89b901f20d0c4d789370ca61114537888514ea114c4f0488585b629bc7768453110a09446e74445944e273c07c89cd02d219e44dc89af126e194c1a184d71302238446f815902b611140918197014e2a8c5378a75112e219c12683110dda2bfc4218a3f132d29d632983d507be265c4e381d90c1202fa537c9cd144e273c0b48679137203e426b898111be13042738997147e2bfa4d7c34311c201ac4f189af1d26064c05388671686091413c82f903d227fc4e34169944e273c4e680f911c20c6c57e833b064e0ce4481894f126e01ac4f188c502b605a40cb80a716862a8c122819105f203fc63782aa93c701ac47089e2947f1b644498a491a9a2274427855b15a2374428d850b031a05fc6f649ff8c9627fa517c07305f22592513c9cd00e625945148a2e93ff16bc48f8f25164e02fa199c3530666197c51d45eb8ea617ac53549af868e27fa4aec34f19e11e360938f0881f303e44e645eb8716332a147cded0b861a5a131c3450c9103e651389b901aa26a451f80f900e6137409989650f1a273c570895d06a229844a789c70e2e1c6c57986e5128a19043df87c70f8a10cc33387d714921e2441787b9126e0a3c0b18cc903b2098c00d8ba5031a346c2cd85ea84c7099413182bf0476346a3c6ca27137201cc4b280f9147e238433c832706720c6c4a789370286231403c807b00fa2a8c4d780fa828703e453780cb0242050c07d8b43006a1e341d14a6f827a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17960028df08b9b0014688457f800a395a012c005004915e60028d148abf00144484501800a2a62053c005014d10b60028d988857001467d4421800a25fa1dac00516850ece002888e875f001444b42f7800a0eba153c00507690a66002842a852b0014553425f800a10b2106c005076505b6002897282c30014210411f800a2a8208dc0050a010426002816c81370014551403b800a026a016c00501ea0f7c01c802d0cd62d0c01d40f985320832064c3290191024e1f686110bb5024619b86c48113081c2d4404b86961e32024c55f02c215e2022c4e7097900f60708c80801f038419d82e6801b1b6408d40058afe047c4728089009601140078005001a024c01e883b09ce01242f9888680930014007800d108207f404988e5007a20ec08f8017009602e426b8d17108900f6007800d000a047c00b804910e211d412f88410bca230c467803d0db232242ad86070c96377c6af82bd0a16146c33b867f13f20de453540498092003c00680050126239408f8017012201cc43682bd18b20d741f985c9068a28a452f8295163618ec1874049801e003400288e5009221c439782a68093024c12f8005001e003442085e507e2239408f80170212012c02484750db232242ad861501f2181c1f1864b1bbe141c6af86730b5217a43668a7e84bf003c002800d023e135400b4093801e003400280890126024453e811f002e137442088e5119e00f4245825f1076354c2e980e90636211400e8b5b0c3a2e4462f82e910e2141c0df81cb0e7e20fa08fc8e5001e0014006811f09ca13a412f883a823f15fc007800d000a23941538841023e20ec17b8e2b0b990bde007800d000a210408f883b00be04240498091011221141f1884d14fa136459580d501c2130429f8850823f23941538733000a003c00688410212012c46e884505ee17cc35f811e91bb239402280930122022402588cf007a02e430e8a7d082a134c24583b7003a2cfa17bc2f70132190443188571935181e46e80f98c0e03e22e6c5cd01f117862f08f308c6318c407c48f98bc22c7a40cc81901f123a670f80f88a5714ac07c48e19d2e03e246fcc3b01f1232656780f89183320c07c48b99f0203e245acc4501f106b60d680f88313062407c487d994203e2433cc1101f120de5fe80f8905331dc07c4805935603e23facb8701f11fa62f08f2481af035c07c4409881203e23cecea901f11e4e62880f88e97322c07c46c1958603e235fcadb01f117de2fb80f88d131e4c07c4685998603e2341cc8f01f1189e66080f88c4b2c2c07c461b962a03e230cca7b01f1082610480f8840f081c07c46178d0603e22d5c5ab01f1184630880f88c2b1afc07c46138c2a03e22fcc61901f117d630d80f88be7185c07c45f18c2603e22f7c5e10d11084e2f082128bd317e407c45a98be603e22d1c5f101f1159e2fa80f8889717bc07c44318bc21a12209c5a901f10fb62d180f8865717841f640ff8bc203fa0bec5e10c4d05162f086c082130514464810911ca05f4272825f801e0034002887d00e6230447282f9116a189412f417d801e0014006817d0122108c084832b0896115447287330ace162a0a2c1090656112c22888e500960114274841082130cac225845111ca012c022800f000a003400b81091192104420984cd0c46185c30e88b501f223740fe8d168213003c002800d002e0cac21282a70212199c0a285e91169051645c874b11ba138402f82b918121e943d689fd0f120512084c00f000a003400b847511ca02240498091086229f4195845508a213843208425009601243a588dd0cd6182464488e10d7e17a445a805f02121e1c41086950ce617cc2fc86b70da612e23a5c607191203e2303c8e50096012435f8ed488630cac0078005001a005c3a5860711d2199c45c88e500e6230446e8a970861181e46e83bd0c12190430386a301d234ca3a5c00f000a003400b84e10656198433288e91172145c643462587e2239402582151c5630444704607877a136c28b81b3146e128a2f4c8e50126012c0248687191217dc470443185f222d2195c32b0afe22d2195c00f000a0034195817c821310940078005001a04240838179030e03544288431069a2d02195c42511ca024c048808900960124002800d0d0e0cac2f488e10d7e17e430b86110d6e232446e862509b2181c399884d14fa38b453246258da62392303c00f0c0e239404980910112230c467803d000a003400b84750ab6316415e8af906f2276c474864b1d4a27e475145e991ca0bdc46e861d0bd10cae04984250d0e012c02485f301f20cac2f4ce2b11910cae04984250d0e012c02485f301f20cac46e82f783fa300c431885710d61f5447280930122022417b8af913b62c04474432b81261094343804b009217cc07c81fd0cf6181c022800f000a00341e885d7082610542cb847f099a17a400b886b10d221943ad87d51046229c1954607809601242fd86050be623822bfc00f000a00342bf817c8bcb17ec472804b0092181c30688e111ba1afc6ca457f85f2239214ac5350529119e23c869c889b113424244318a6e1524218440b80be2fea0a2c8c3119e017c0a2432f87d620141014137831a04da195c3f10ab60af433a84c506ee0de435182f31a9a179433988e1183a33bc779861b11690c560728d8a854f003c006800502f9) (ReplayFast.packedGroup 6 0x3840ae82e713ce22646f781c315fd058e3b4816282bb23fc07082390a0e2f32047c02b02ba023c4a5807312c2225c4e18611015e0e342e28163885a10da057c02b112e01ac73a83410b963d540ad80af03d2046a0aec9c302ba042448d860504721b6433d8163137e09ac2f6886b10c621a43d78a09101e208c6f786f90dee141c0e1426b805604241f380b907d2264a0b1c1d3165d057608481fd1235023e11c802b0212246c4d0897911ae1b7c6a489bf02ba1efc3e387c513ce1f5c524880f0eaa208444c8def0df21bdc28386410ca2270c04789930c1e09ac33d8cdd199e058c278870f08ce34920e1c02b0c82023c4c9826b0212246c11c86511342235c16981d1038613641f48d67098d0b4e084891b04d6183c205426b8212246c307864107da1a0c30a8611037e1b041db805f18c2088c34981f507fe0f9c2b3415d9386042448d823913da06fc01586df1a9226fc0ae861b07da225c30a8611086e083c3a5415d821234d448d41439412050a08dc3410326029c1da8eee80b7225c1a0807d06e900ae4e185131296225c4da800112c20d0411c86d90de22f5c47f806b00b61b3c1c9839f073a00ac08d8241002e3bb40918acd157601f4335411b8a26252c44b834102ba08e4378807b04f2092c122826b08aa2b343348eed14ee046a135c89700f60d040ad866b00520484093803b17e2386a0aec8970a26252c03582390de209b413b830f0246049c00b8acd15d500ae4da800112c2016c1ce839f0726270c36886cf04721b645eb88ff0a26252c44b834102120574135807b006a07a4015815b05a610641ac426b912e01ac0848241002e07bc5f28eed0246362470d86b100fa175c227815682bb225c1a08283167201ec120837480b726d4000896101d208e436c8bd711fe144c4a5889706e6240c283875f06e6225c4da800112c208e44e186d917ae23fc289894b02da099c1da815d04d60ab407481091236314c4d088d7107e26fc341860503fa0e6c02d82250d861e921cdc67b0c0a00043a6879b104a1b0c3c08875169a10e21b9c373136a00044b080e904721b645eb88ff0a26252c44b834107460d7404d89170a0e0e6c17481bf0eea0bc43208b0887370d7463a4373912e144c4a582390db226d40008bd711fe2584074834102f20e6c0538373048a04fc13c81bf05d21f1c3c484988a2726d411c8109123620b44c983270a2520b64da82390dbe042448d832713462bcc4df89c30f7e1f1c4f3861d105e22641b1864101d2122c69e8f5b19ad144e57987c70f1203a46424375912e01ac03d8079002e026c1ba42d3912e05442898e3085970b4c165803a8a5320b435089f10a51247e09189e8821301cc48f8960815f225c1a3806b0482005c09185c5015e04240aa49478c422cd220cc44f0892106249fcbef0acd24ce2d382a6912f24cc44b89e7113204e411c4897938608e419c8a1d112e246a49bc3d31aca299c25f491f85f2270a48bc8ff013601e403581970686056c3358e751809240e0b683b504d204843354363864e279204bc523012e0d8a472c6150b5628cc36642398472270a46ecb930565233e32d8eac918b0ddc33f8bb105dd230e1a58a3a8fef026c189452d85721fda25ac1bf1429090616d8bf28473271425a89b5047214b46114239896a26d429684b5138a258411c89bf11860d3c1208932918708e44df88c3048307644da823912c2090407489bf05f220fc48d87bf13fa07cc72782f118e62cac5e0837903fa016c4ab48c3936a08e44b080e9137e0be448d883f0f8e20bc4da88d71342393c2458c711792141c16c424192c20fc417c8358847325844da82390a0e09041f986eb13b60d147a78f0b0cb624cc70d853911fe0cdc448c0ef0ebe3d5a120c9b512c2214418d8323064a24cc47f866315123a6c62686e71c3508e64b082411452021438b87130cb6198470d84ef06a223fc4ae89330c82235c4bc89a105f208e448d485186e22c8a120c9611452021437486e71c3609043308e9b1266214447f488f87a236ea428c32312c20be448d81cb108703bc63182ea896b271403989611cc612d45c982411266214417c891b03e2264c44786b10dd2386c70986611d36175c47f88430c21223e02f81cb15b223fc07082b90c1e32940484851937e01cc4b0885100e6258425a8b931452021412089330646223c32780b6911f01cc4b084b5172609044998a29010a1afc447899284830d3c3bf8b5316921c5c00b86670481223e02f8887910e161225ac07312c21b9c4428ad9126623fc19b8891132612d4389865b137e225c48d80e100be223a44bc07305f22582448c07312c21b9c44289330d7e22444df8c1f10a1224632d85a51ecd12d64c9807312c21b9c442893315b223fc19b80e110860be448d805f111e26fc32d86190c2212d4360488f83b20bb4443c7c50eaa183415c84ac908701cc421485185f2246a421c0e112c20be448d81cb0122017c590483f92c20be45c7891a8f1b00d407b473f9706367c61446e387d22f047428a9c88ef017423b424d83fa31ca102c2db049a0812366c011048e01ac09746c58676038437141918ab615ac15e837706f213242628137183a12241f884ed097100160028190870f00141c3466b800a2312289c0050a25031600280c486e700141b945cb800a172a303c0051085)) (q (ReplayFast.packedGroup 6 0x1ac424184e509e614ac28983510dce1ba470986b308d212fc24184e509f213cc06a86eb037e174438d83f312423ac467e850906460ae4297c83305d9144e37386e91c26120c28984e489071b9c3748e130d62120c52886610bae144e279890489071b9c3748e130d621acc23484bf0a26175c2ed866109060be475845138dce1ba470986b308d212fc35884f30a2614ae71d85dc8a27077c75840178266005c2898920802f1b9c3748e130d661ac41208175097e2e1400b86610bba1c6c01a834f03d5144e37386e91c261bac35881870a2617740df8a8f071113ce27c84f30c2113e637584f9010a187c30e86111a6a244a27cc6e70dd2384c35984f9149a12fa27cc0d513321ac437386e91c2613e4099852b0bba06fc37586d70d6617c423b83f3064a19ec6a688a105d914ae37386e91c261acc33087050026002c07b84be89f31ba427c8e3b09f2266435886e70dd2384c2ee81bf0d6611a425f80d513f61bac36b85f108ee10344cf845b07e6241433d8e9b00fa353428488ad06463932289c6e91c7513e637386e91c261acc23484bf0e5e187447b80f501e60d4441d8f210e3513ce644824103de27ea276c6e90dce1bac35888a31292246433089bb0e5e187474d899111fa017c070832509d224c45a4844f05a6177427081bf10f513a615c81cb10660242272c6e90dce1ac42eb85db0cc2198c271c0151c3106760398926800b0dcc0ce8004899717c41f68ae6817b100c05e83fe89330b4c38d448781a612061208716851f3474147414d8a9205321b2c64b06c911fe3018a408097108c025418589ce061223bc16d11b911b6270847688cf13843f843578c9e0d5a069c16d01a511961208d4e88c715ac39a44618ad6154a22fc56b0a9d10e62b584ec883715ac39d44198ad6121a002c5930009102e2c880048807163c00243ff8b1600121fec595000906760ce8004832b065400243cd8a6600121cdc53100090e36297800486ff160c00243758b1200121b9c48100090d662c08004866714ec00243198a860012169c54100090b1e23f8004855314fc002419983320012135c5450009090629e800484731ccc00241ef89ca00120cdc19b0009063e396800482eb1cc4002416d89c600120aec4551b5504be32d8ae68213198434240d38d661b9c37488dc8007000c4d640c583ca18c2001c0c5122a000c4c6805f12de106c465846308c2117c26c84c9107a20e43ad87d5101a041c17983fd080603a406c80e503ee18343ff83cc8007000c06289150212185423184610d7e267407480d309a6370c002883d16a228b45c789a481a7137407480c5122a0aa45ad883d05d21d6c3ea8e2e8007118c232846101a6001400189b11d1e22ac41184d70991046e274800481a726b439980d2821326b406982f908c6118448a81fd1c4e0bcc26587d10d4a207c0c740d380e6256a062c07305f2256a001c72f000502ee35f820e815f112c3a586350d81000e0398002806301ac012857e800700144b3800300621ce405789631b7a243430f80bb0bc2139c19583190da902ee30a86bf041e13cc3ce87d517dd02be6de803112d2259c32586d90e7200140018955117e24343f780af0d7e20644ac84cd1d4a11d4304850b0a36156c15e84f31abe0de43ad87f11bd902be00288bf12b619ec2fe855b057a36846af83771175023e644895880b71ba43738e13058d00c600280310dd6363a018c0051b1e259c001805b0d760b6c018854b14be1b442bf405b8de2259c0028003011e00c42a58a5f06961b4402d84290afe249c4b180b502022432018c8f1000a00c426b8444811f0014244808f11e203840c3855b09ae36c2047c0050006156c26b8495092e1ab424486b70de2259c2a58a5f06960ccc23685090da22bdc21489630202243405a85b310da13041ea83b7011d00c63788967000a000c18d803106460cdc1f988f10dd6297c2a58a3b0da210a44b18101121a02d42d9857f15ba130435d84890d5a125c1db8af710da135c2ad83d5011f25641078475175e17e42254031863600c4001892700b60fcc62c8004811b13e401d80bb02ad016e2a586f101a611b406287788063249c18d800312ce23c473c83250dd600c43bc8535092a0b643688a591b4a108407b8e3301960c5c0ba831280631bac00189b30a8e14d465e888b00b6236413f803101020234045808f05ba0b6c436408f86fe0c4202dc9670006001476d86d10852258c4d985350a8e32f428388f1030e038402d82e90f8e213c105405b91161bac0df81d3156a2434058888d010233e400384bd0d7604ba016c2a51cb500ae1b8852a802f004400480f6800b01cc4b0802b0212225c11c86f1011e0c6c19d832711fe252c0358e75015e05744818917000a09040f7801700b6046c48f40059206242c0c980a7000a00b412288d5131e12fa0aec8970472023c193894b067623fc035802b0b8a005c0398961071a092c0b6831b00f609fc31b86350032141c084891b015e26fc305864b134225e446b86d90dea270c449889f113227f44308a2d0f5e216404c81c502ba17cc4c981c383a6372c6308741058a1ee20aec61517de168a057c02b112e02bc1c685c504961974216816d04f5023e084891b0472050c04789be8287192c552408f8472042448d89a112f2235c04788ff028620d43d388091386) (ReplayFast.packedGroup 6 0xb042aa811b02f2100a00bc001002e2434013895f046a1c5418d80590c32181411e80ef11e20d4c4938a1d03fa1f143aa87fc847b005c4868027046a016430c860500021c5411e88f106a6249c68181cb064108f6013823500b20004389850712be005c4868133047a1f1c41784a90c3a2564252c48b09a21292254c0010e26141c36a86ab0bae0edc2544059804e016211ec8f101221fcc79f4059899a000411a871506361c4c283895f0916014e0748baa804f000421486d10da6009a00bc0010c3e005c21486d1004f1c4c5658cbc802f00044af823501d21c4c38a8507063608f2000c6eb002e009c0298117010a00040f282f912be249c19188508003014c08b801700b224644af84ed002e00043788053022e39a44af86e70dd2228c74d88fd0a8a264435885d7089e309c07084e91261016617d802709c607842a786eb00a6021400086e90dce1cbc5a48059189e244c74d82d311d60c9410d454f80a6000401386e90dce1ac430e85450bae004c2f2405989c600040298b49002e1ac402c85d7089e060202cc053004e06fc30886eb010a03a402c82e889c71b9c374802709c615143758053010a045c2a9890d124e0c8c2a745538a8a014c00b82350dd602140008027037e3a6c2b580e90aa60ba22b5c90911d60c8c42145538f7e27f47af81888a9f014c08b8027037e340c12a89588a8b014c00086b1111d014e02981c380e6259a001c00303850036001800c8a87000c2f540e78006039a00ec0030039150600186428a7f000c387453d8006170a064c003019114ee00189ea87cb000c1f241a180060682146c0030519006e001801a84e3000c1384533800636da298c00319b5028600180a08a5f000c2de452b80061eea293c0031d21144e0018ea289f3000c72e44e5800636fa26dc003128112660018dfe80eb000c03a436f80060dba241c0030f3511de0018d00883b000c535440d8006149a1fdc0030c990e860018d1a872f000c20e430780061d1a17ac0030f2d0a5e001876c810f000c043427580061d5a139c00318e1097600188168463000c3a941eb8006168207bc0031445014e4cf8053002e000401381bf0dd603dc0f580e101d223f20f5cc6507e503de37580f6829b03a44dd40539242267c0a6834f06a20c6c21980170002009c0df86e90dce1bac36b86b103ce077c0b080c303d60fcc4dd8939120a266407782eb0f7e1f143eb83710006238c4c28305060630340878113046e08ec17a89eb00da0efc02941eb87a23aba0a6c9210dd60fcc01381e512720c8c00b8001021a354c4dd410d82ea126207bc0f71d3502361b881fd1869000601386e90dce1984009800b002a005c451800110da198c0f582f91c75009e37486e70d6205340138231021a19843318013002a002c0468c4f18720bdc0e582b90bb6187441d825581d214ba086c017004e08d408686e90dce1ac42ee85d90e3618742278f46846b1cbc13a4231821a009c03980170dd21b9c35886f1114639a453c410d829a01cc00b86b10e0e176408684ed12bd043601386b10e0e176430e85fb0d060534039810d12b2244c1a8834f11ee24b40b7c0ef03960ae4190410d8d621c1c2ee83b70e121c0c18d814d00e61ba4373810d189e2434223835111d6086c0b7817d872e0ff20b7c0ef1b1a3382086c0270e0e1a0c37583f300e6043418d816f11e235f41a987a7058505be18d8351069e23b46be81cb05721e9c630410d81de0c6c173805993163d7a013c6eb07e60dc44cf86b10dd238ec2ee83d1133217642fd844f076e2dbc0398967002e26ec0a686eb07e61b9c36b86a9004e0c6c19283230e36241449c817d02ea0a0c14084db08ea0e8450f8235166e055c2f4810d07ce0c1c1fd880d0fb9009e4cf86b10dd238ec2ee83d11332113c1db8433002e0534490807312ce26ec37583f30dae009c38d817501d2136c5468b55104d009e001807312ce238c4c28351069e241449c80ef03960bac3df87c50fae38d41818c0d0226044411d89eb00de0164013414d8dd60fcc00b86e90dae1ac40a682f9137638ec4cf898511c617742ec8b470c6210cc5b7844f0bf619ec0b78e9b0e36241418d834f01de24e41b88f69000628b43ef82eb1c6a0c0c60681d70226044461e421b89be03bc23a8e0b125d05be4cc86eb07e61b5c381817508ea19ec1b8881d115a22a43ef88210d3a379c156828312720c8c12e414d80e61ba437386b112ce317430f8b3c81ef0e7c10d408d8dd21b9c37586b1002600540058c2f05ee0c8c2ee86631871016e1cf815a80231b9c375831b1cf20a0c1408cbf052e0954008808c802f016c1188073002e259a02dc0f707e208c40b7801700b503de11886e70dd2384c272848301ee13e4039895881ef1b9c3748e130d62177429582310d66187423b8273002200542a389fb097e103407b814d0a2514ae37486e70d6600d40058547097d09ce37486b30dce11dc30e86b11c261774118899f0a8e27ec206845b03d609cc289c71b002e106a241c6e90dce19840098015001620ec30e8e3a84631b9c3748e130d661ac411885d70bb62c4c3308705002612fc0398483019d13ce09980f684631b9c3748e130d661ac411885dd0cc21c140098015001612fc039886d090703dc0998482802f120c37386e91c26139427c84f3002d120e37386e91c26))) (q (q (ReplayFast.packedGroup 6 0x183c02f805308ea13845968405076e0fa4112c6110d81034e307805f00a611d4270893910fe21e43d7880b095a31841128405126a06fc1db81fd0125022e0ce893905f2034c4768351011624d4378850900a624242e989310a96316416c40d3811624d402980e101a62424138cb8f0f8e1e243f640d385f224e2045c93905f224e43788509011623b402988b701c2034c0f883f909ba146400e8bc881a7242406980e11272014c496805f09c2365c3c3880d196618541f6860f08ea2cb420283e7076e06b42ed40d381c2014c49c861d0c2232cc496408b80020d4438a87170a7213da029c939033a08e402985e30bc2022c1b781ef10ce24e404581ef1262067411c80530bc624242f08d611259022e0698939033a08e4045893b00a6178449685e31212186449a8273109a24c412084810a6a1acc37387e50e21034e49c819d0472022c49d80530bc224b42f18909083e1acc00086e70dd224d461c82d3021a213449881ef0972111c0be40539272022c49d819d04720e0406984cd03de24c424582710aa6179c389831b0a0e014a2a9c939011624ec0ce827101a607bc498811b125a08e400086e70dd224d47a68c390b3217fc0868e9b063623b407082f918862b1a138c93901a6046c49683e903de24c4045893b0c8209c40008935153a280c5bd42718c8224e406981ef1262046c49684cd011624ec0ce82391aee1b8c41e8935145a13dc1cd8af306361c5a069c2710d52107c3208553126a17ac49884d30dc6034c49645eb811624ec49c819d047217ac2404553833a24e4045893b047209c4354841f09ee0e6c5148717124a0c6c1b88b2312620d9c334892c883f022c49d8939033a08e41c0856b13b6179c498892506362142138c19d127208e436a85fb05f224240fe841f126a187413844f78cb62a5220fc939033a0be448481fd01a609c6714892c81a724e40ce82f91212074c2d7808b127608e4126893101a612042f5856a82a7007420f408b9272067411c82f91212022c08d81ef125a24c43268d60811724e40ce82f9121208e4138808b125a18742a985f2811724e40ce82f9121208e4326890900be0fc449a884d1262136459580d501c223b40cd82a907fa12ec2608eb90166022c0ad8153068613da138c19d127208e413886690c2a1b52334c939033a0be4715890884e324e40ce82f9121208e445b892d0cd207f434981f112621b6426980e91c42314c6398c7f003a0de413846939272067411c82f9125a19a448485538aa624d2334c8df1271195e17c89088c9b08541f88e2b0c3207bc0c4462f83de1b522a9c1fd0c96182c36c80991ca62184432850710ea229c2a945358a6a1ba424a8a4a8a13142449d45eb84e624242f1c93905f20672139c9390e1a190418d8bd30bd618bc2f187c70f1206741a2892501c209cc2f9892d0c87017c31bc4d9020d09ce3e289f10c2a24d445b86d5099a182c2e086a504e518be4768351033917ae49a86410636326c42f8a2d0bc7284c49a45e18236237a036c06f00da03222e8c34f1d65172e1f4867b0e5622ac4548823103e130c3528df682bf2b5c0af45c38f8e1f1441789f11a7d16f610785e88227044c087841c8193303406445a18ab63d2a232c621126d0cfe24b820c84eb1bac2328716835708c413a89f70fc206ac2e0864b0c9e0cfa051c0a301ed04ae095830e83ab29240ea83eb1a9a200437082f483ab1c7444081d50b4116c66c480f31dc9168631783eb100609722cac0cd0f1511f60f38946878f07d46bc85a883ab29240f9855b0d4a130c35085e31a9901660828059020d02fe32b80be83a3074407282e882530b743fb8129007503b607683c708fa07522c9c751142516461d186bb14ad163e26e851701d22d846aa87428b17137428b80e903a616c22c4c3390cf102fe0ec80be8b0718441f685a28b031884556456b84821c4a028c2c500a2089a2a9c67b199e1a542a7c55508de0ffa2a2c199007513be1b7811b10cd13b61cd82d3114513a6169871289c720545278c8c82230444089853a89a3108c2178668895301cc4af41bb94e606ea249c06504650fe607083810952124c1fc44a9830e038426b84a9137a000470b8b9e89530cec5cf44939cd20cec78343f98f061fb21b7c11b041d06be0d785e486cf12541c689d485ff072c15c82fe86ab038427442ff98c2315c6144259800232ec2758012822f0bfc08b890c80c31d8403040c382362d3a013c1ef031e1b5200bc0170c82198432d866318ba009c4af8429197a1b2c0f784e70da21b4c4ac8c89018503461f48475101e208c6f084c70992015c249855d13ee08c2061c429099a139c4ac820f03de11d41b3890d00021c5c18d849509de249c4aa88bf116a0fb43ce844b162628cc0fa867310da034421082f30186141404283550f9a1f443e985550266277c3ec88210f12208c2648467098a1a8c17281d7038e27dc1b7830506061d1412c8d2307f21a621b3cd030c1e0b0c02f87ad0f52203c43c8de10d320fb4339844a804f12a400b8663124e0cdc07486610cb631741b38959093a08d45798b5b0736009a1b3c4d3066e22fc579801d0c561efc69e81f306cd12a6074849d046a005c32d88bf000223c473e8ae10e2e021418d823d85ce1efc4fe8bf516b60bc4160862b06da01660518482804f1efc0f98b7916b6) (ReplayFast.packedGroup 6 0x1bac46180b512420ae414e89c907a613ac71d820d092a05142848eb0816b1bac461899906a2179c47189850a9602b44e483d31c76061458640b18106001c2a5805301620d443978a2905f22b6420f871b010a1acc37386e90c820c8c05a80b70203139c15940b7922602dc4ca40b58e5e0d4435f823f01ea03cc41d820f0cad02c64ac801712c602c418d834b127a16142c687bf0d7e2924738818e8163005c4b181d912b2139c2a580b114be297435f893d0d6616642fe8323144102c62a5801712c6256427386f1031e04044868c59057a24f41ae80b50b6216cc6c1886c815b19ec14e8e990b3203f42c682bf055e096c42a8473149217ac29e85330aae18ca017c02f01f5020e4af800700a602c408c80ad06a2020c48c89b70c16014c15c864f03b226444dd85e10be6185446f84cd057a31642ad837906ee27e44a48c1d0dd6276c2648f0b0cda20f441a86350f5e215c313411992be0d4404189b7015a307c48c40b18162257a003c0071376001c02980ad1232257c1a888d312ea0fc409986f11cd2020c4db8c431e2e0ae402f8c610c9e1e9c3d687af13be215c3c48b311b960c5447d8ccb0d1a0714042852713ee1a843528a290f1e141c13584e11a46046419840b18e5e26ea056c9bb05f2257a041c001083e13ac38a853906bd016e304864f0d19001e029800700b60d441a5893d0636020c0f7818f0852258c2c6858510321f1448687550585020e1a8896680b70d441a5893d0636259c02d801712c5016e1f8860903b2193c2c68585020218543df87c5121a27f44f885f90b82165c107893e8097193c6098c60800f106c0d3854b07e2067411f800714761acc00084bf15de016a003c54b07e208fc3978131000e1f8c7848cbb041a384c092855f009617542e7825902b6020c05880ad0c820bf4119820708ea180c1f9837109c509661f8839f047d08362a587e319762c5c25f8259002a0832098c54b08a204c2003c3f1047e1a3c397854b0cda001c098c4390981029e0fe852c800f0fc411f86ff0e5e152c57783e302b605640038193014e04c477884391b2508fe2a5841f0e361c2c56c419d8836069c2a583f1033a28a43978085083e08fc1078c890caf152c3978ad90d661c6c37386e9002a114425c86a90d621b4c3a5423f80a60c8c07980f5108a318c50c419d81e603d4437841b034e014c0ce8c59047e28ec52e83f305b6272471d83931dd908fe3758001129906760ce83f318c616120cec1d90b5e035437588c30c8211d430486570f7e1f1c3e281f30f1227c4410823f0d1a1a7c34a83bb057e0abc47184e10339195e0ec82e88837069c029841b12ce16cc32b89630c121bc423a864f020203f448686150bf202d4470893d0ce6161466886948caf152c20f89670da210a220dc1a70a9619a433c84bb0836195a346c1d90b8d106e68384510e361b4420d4679876e152c1f880530d66125451d86790c82258c57784d50c1207642e3815b1d3a2172334c54b0cd119e62758cbb18b919a625f84c10d66195e52e86d112cd00ae372802a834f069c32b866914b911e623c869e8caf152c00086570cd3063c4b3465789ee07bc4b341a78a9604cc0ba819b04ba09d435986e70dd2069c00a80130e22002c0f7886e834f152c38d8b7112ee116420580f3034e055a128c6ed05b609422ffc37b062517ae1bc875c8bcf05d424345e38b7e27cc173457187da186c57381bf0c8235121b3c16d06cd154e3d082308a13169c16d86bc89ef120438d86b30dce3dac25c43b98d2e0ee434a44ad88ee0bc220fc0010e2d0ee6054852a84bb05d424041ab8ae206aa0d7c64b077106ae19d8caf128637bc12e419d8cee2f7c26483f5020d034e2d38580811712ec5f184c1092e06bc1884053811624ec029819d01a61b1447640d3811624ec02988b701a60a3449840d392720be406986c70d9e04cc20f89091272014c49484d7057a0de40d5844707ce083c33a861b107a06fc516875b0faa07441748ef305e60fe606c84da8357014c15e837918b2135c045893b0db224246298381125222dc49a8c430c96050c30589f907f2307433a883d106a28b43ea885703a2372c0d582f2888f0fb4225874b035a18d4341441f9212022c49d8053127209cc49a832b017228021dccdcb0c16215c1b785c7038a0c5439e428d89ba0a32069c08b1276014c45b84d701a624c4146c01d1bd5034e039892712720be448480d3125a022c49d81f10d7e24d4139c1fd16023b8c17940978c961b6404b40d380e6249c49c86570c1e017c029847509c2022c49d80d3058a0fe4139893101d2145c69d808b1276014c039892701a60b141fc8273126219e418d851701d20ab42708929116e0ee420f89ef0706383c322828c883f1f343c18b4d02f20e8c1ae82f087f3183c02f821500a611d4270808b127624a445b893518860dbc3c187a71012088c20283c11a462f3c26d436f8c96183c4ef88571412372c0e286db19961b7429342739272017c10a805309c2022c49d827306de1f343e88a09101a0d8c59683f307ce0fa4474861886df19a449c86150c220fb405d893e84e7034c10a89390c821a34139880706de185430883ed0d0602ec0d6436f80a6138475a40d38c1e014c23a808b127624e40698bbf0d3a1904325893504e620443d78c61037e19ec34142739272)) (q (ReplayFast.packedGroup 6 0xa8647c88f685370a8414d82788e13122c76b46cb8dce1b2a383cae907e51c161f384c88ccf199c2ec45579c56256227bc45108aa12e2029c55700a50f3e1e78052804b0094029425784ae13da347c2570d1d001e12b80068107095c04145d18ba2014a069c0d300a51ad635a80528e073c7402940318062014a008c01100a5058e0b180528dff239402946cd8d9a014a165c2cb00a5031606280528dc720a40294387870e014a370c8b900a5035e06b80528d97221402946c79216014a1f0c25707c119ae335805286d70dac02946c38ed2014a34cc81300a50b0e12b82c28abb157402946938efe014a346cf6f00a5105e20b80528b8b17140294437886e014a0dcc1b900a51a2e5d080528d0326cc02946799192014a337c25715c919b66da80528cd32b04029406b80d6014a1eec3dd00a5199e5c680528ccb2fb4029466392f6014a32fcb5f00a5197612b88b0853f095c14f442d885a014a32bc2571a05195644580528c8b2d4c029463b9576014a1dac3b500a50ece1d980528c6730dc029462f97d2014a30ccbb700a518365a4805280f301e4029407780ee014a137c26f00a5099e133805284d309a402942cd859a014a125c24b00a5092612480528bab095c337427784ee014a2e7c65f00a5173632e805284db09b402945b384ae19b203dc07b00a5091e123805286a70d4c02942d185a2014a03fc25700fd094e12b825285030a04029427d84fa014a13fc27f00a501f603e80528b63199402945a38cce014a13dc27b00a50a0e14180528b07198c02943498692014a0f1c1e300a507760ee805283d307a402942d585aa014a1a6c34d00a50d1e1a3805286b7095c1ad436d8916038c1928b9f1ce618ac0c1817b06da35d407b455d8b5a1ec2204c40900a5156634088308aaf00047934245848a014a2a7c16505e109e613c80528a8b014c15480308a7f195402945338c82198c2998696835728240d545338572014a293c2b916e914263278c1487f3257402943af864616321bec16d13a90a8e678805285131a7c144869483f7181433d847b08e607cc524855b1e961c8c0fd86a3075e14ca095c37d025508761cd8f0c84330a8c6de8381080e087410c81fd03ea0fe411c850905d2182c3df87c714921e242948615136e39a42c186d90ce63532284c4071b7a0fe411c82a303fa18542fd821501d215144ba844707ce14221fcc2a303fa101c30a85fb042a149c29f80e90a8a25d430c8447099a0f9c1fc453f880e07f429f8619099a087410c8a2b05d114fe151821d04320ba43e387890c1614fa293c2a3080e08640fe821509de151429382e88a8b182c5da453f936e14a626981068a4f1f1c3c4821d0a4e13340834527880e07f430a85fb0da913be277861889d708e431742a38546101c0fe86150bf607d4107856707da3c5a151c1fd080e1afc6de839307320a8c1f382390e5e13ac4c4850889d707f420386bf1b7a0e4c1cc82a307ce08e436c84eb0a13135c1fcc2bd0cea0de441e875b07f113ae1d583ad094f3a2c4ec42a3880e36f439781fd0c2a08642fd81f5042a16a422385670d621ae4209868705460c44042860b094e272a271c07312c5136e30589c88993122c17884d31835129e63189ec8263035409880911209126e329849a894712544ea41e183c2014a242cecd15be1aec24b849508aa17321fcc21d020e3bcc07283f888db183c47b4469941e0d8a21ec0150016004c1d842a78ca60ce47628b1c846303a4269843c839b16ac15340b78fda038478240ad9336248c05681f10d7e307c4e540ad84720af41bb837912460ae426b855b1336262447386c70d9e02dc4e5860b015a193c4fc8231183a132441e8a2d0f5e372c0e640b78ab602e41e983e70656089426483ed0c8220f441c8a350faa208445382f303ea168c339869b016e22f4391404b839e183415c84750095106e15e837706f2156c33d84cf16f2117451a8781108e229c67b81370a663532147c0e90ab6122c26e82bd16f200745ad83791b6220e451a82e9094e33d42978cc9031a208445385bb051d10260008a8883cb079402943cf892a204c61f416182c20a6422f43af8aba13120eac55b149207cc6a680b70e521a8c0ea84c286bf146c68f434f868a179a1a0cf1b00a50cc628b84e118521cfc404880b02fe282442588791a421bd469586450d16156429f8c30815f0fb4057425b8c6a112a12cc6150c22111a11fcd570209084628b86f4841b0de426d82f281a30fa4407846d1c5207fc10080d0840f192c5df41b396e212120d8c2ad05720e8c0d3c34100a5067636c889910f2229c37a86950e46141c2a7419589160ef4251852903650646320864f030b3b6c0294025804a3c4204cc8630131051618d834f0b1a014a08cc34f00a5034e38b888508d102de2ac8d9a816b06542a240b183be034a041c083000e014c0588967133202d41a885e70a9602dc00083d30c3613ac65d820d184a3ac40d88c5907e6049c10840b780a627240ec83510bce152c62c83f3016e1bac4618425079e1dbc08c831115ee0a7c0a280d502620ba20a2c3cf098225dc35b86ad081104c626b87bf0f8e07cc3c4884f0321046616d8eb111a902de1a885e70a96267c51d866d0c761dbc1888251016e1aec75883d5097d02de18882511d620eba05ac3511332179c6c7899906a2) (q (ReplayFast.packedGroup 6 0x3ca216fc0731cd102ce059844c830b1c4c0c282d305bd05f60f7817c82df18140b789ba868f07945c4427784960c3a057c0af156d096635b84b30bb9087e2a386b4804729243eb832700462d7209dc0e3030e04ea0adc347000502be1b184410819001e07080e9000e000a048c0e1012101ae0ad8002804b02bc012860b00d626da057c025015e087c363820f10f9087e39680af804a02bc03589ba8433069c18841d58ca61a9a098c46916b902be0578dbc825f005c4b440af8c0a034c26b821504b208641f3808385e6350433a406b843203a42698c73043e31fa012c605004900c66d38002804b00940ea803100d60d9c26d406b804a075430589c9099638ec15a81ed13a100c6012806b13a200c40ea85fb0c1627241e9861b099602bc0df864107ce020c3598639025e1bbc27f83f3097e0354441412f89ae156c32088e3130a0ad4612897701aa0ce420587330985020e01281d50c1627242fd8031099601ac4e8808303da0ad2041c4cb0c360fb44e88423085e12542ea86bd03d2108478f857080d700c401281d5093a01cc30589c907a60fb430d84cb0002160c71d8083092a2c5c35e80cd0f1900c6039802503aa17ec302821909b6186c26581bf0c8200c41b38e3b056a1cac4e8403189960f4c3558967093a00c44e8812f0b0638ec526808302622c5a018c4cb0c36156c32081bf0e560a4c15a827719ca000c1f98537024e19aa012c1d5042a0094439861501721fa2012c5fb03aa139c36a83f100e60854302860b095e13ac3978393004a01140f680ac804b272c36c849b09ce1b1462c800307e600c403580250b8a2112022c3d301720fb430d84cb03c207a42d885cd067e0ec421e8f01008a033427f8a32895f139c4b184290996311c1b384af0d311d16307895883ab3c5c363872d042a0752381c5cd0e051cb630789988e570ce45878b1c8d8f085477345398a72000a351c53700051a361998b1886830f5c1a0414b937a248c07481cb16f2052c174463f95d22532044c20f011113b612084ec82270c0c71a82370225102618d835108120b9a24dc1cb0935174e36c849a8aff3714491433192b20cc44b4455d8596078c13c454583c61a3229ace15124514b61e983670a7d12d60c785e0895f01cc257890c8543153c62a8dd0843b046436582a1043a1c5a248cc89133511b60fe832d0a5a1e9c4ef8a1c869b0dc45aa416582ca0ee205ac953016a2b22154c073011d0a6e1b88e20816b0aa403583470a8a15fc19f80f500f61b1c26080b500720a6a0c6c34d000502960c680a502150a8e00082a2865b0cb4236448794be000a236c3370106000a223c2a90005102e3518afb05cd05a60b4840a8813038400143c183ea1572198c2b90ca6334a17fc4d512e106ae19d89df035501c615c81cb00e1066e0cd800285430b4c35a40038006241214bc3b5074509b60ba856a825b1c0c19f404b93e20d5a001c74511d6000c150874511d6000c025890704e62404096872b11fa0cac05c412d8e8a23ac025890704e6240430e81fd00e623c4457823903e223f4269801d1b5e31cc07484b480971d1447581fd00e623c4397804b025a24040f8805311fa072c639412d8e5e1d14475824d028a121c47e404b80e623c4397867b0e8a23ac69a88ef13b628a4320804b1202093450286cb1e79012e3a288f3115e07c420d88fc800701cc478874511d6000c47e80e9009623dc09689070e5e17842e98b5b0c7e240417481cb081104b602588f70e5601cc47880d384721782025c07311e21d1447588f3115e2134480861104b20f9c02589070db20cc411c872c80971844397872d05fe014a001c07311e21d14475849d025a23dc236805f04da24044688003120e1cbc1e0804b02321b2c0698f3d0dd20a5a1e0c72f120223dc3a288eb03de090429a8a29010a221c14bc60d0b9e168c61640038e8a23ac02f88f3115e1b64325829703de10fc3e687a7044607dc1e08507088e1b6c42f8a2d03a2000a223c05f076e130406a84d916550f0632586d910b61bd41e0889f145a000a21fc9df10ae282417486db18f61bd214bc6d918a6192c02f847509c20dbc752878310ee142c28d8d2317f109b63a281d5841e0962096c61500e623c43a286bf0be60e4c3978399120e075448084470ae2186c2658be1067207840f485cd0b6209b41d88c2d025a0c3a0eac74511d61afc03988f10e5e241c36c8c5304720fc424e88f3115e182c0e9864b052e142c28d84d7057a27e41bc8ded1a52075442a8cca852f01cc478872f120e192c3a288eb03a6182c36c8c53047223cc457836510b61bd4449889f113217ac516885903a2372c0e284910e8210fc3b582968e8b0be403988f08e7f13843c2810a8e77108418947398c12244a248c8af03a6192c305885b06ca1bd4411884f113e226451688591b9623ec0e283150a62124439e41af83a606ba29fc1e10a7d0aee15d8af28e6b038402f8b2a8e6720f441a8a2d141200322acc0e90a460cec2ac84aa8e6331a4491472d8c2a13ac277423d81d208f2395c8af11e6039a1c4c1cb071118fe18d8d528713061c19b83888b5b22cc146892282a713642458152849b074c12642498b5a092431f47298e2e3c2c753839b18b91c764ac872f13351c3e3258dfa8e1b2e0c6ab8e388417061c1058d571d911c2e1f388071659) (ReplayFast.packedGroup 6 0x13425484e712b2017c30780171746089c4b181bf012502f600b804d095207bc273895908ea00444b48289040e1904112896281330264179829105e1026600b80830bf2185402684a903de139c4ac8475041e1f343e88a0910420a24304896307da023c2258673055e1a6a047c017009a12a4273820f116a17e41f68b1310da020c30a801112d2031434c8363088224f2041c01112d2192c41b8962804f19f4403880b10c221e42f682850d39005e02684a9010607ba008c04d0952005c01380110107139c0474011802e01342548429004e258c008809903b217f433d88bf18b2156c15e84d7059624f41bc837708ba136c43a86810c820ee2013c017009a12a40f78241031e10a44b185fd0b32009c35686a9173212ec2b58481076e0354320831b0bc5009e02684a9002e07bc2148963002224342cc85fd031e090433d830d12b22df46ea886b0aaa28b41ff80bd068206ca00bc04d0952185417d80270ece0d346de804d0952005c4b188bf0dd60dfc3c087bf108e215418a855b057a135c3f6813706f20ddc26d80870e3219243d186410da20ecc60e80f70106041c10180d50b3a069453843b38dd60134254834d06fe1e046de87ed09b61c6432082bd06ee0de4423855b09ae04dc43a87bf002e258c45f860908ea1a7c295832d14310dfe17d8375949207cc2ad84d706ea13143398d5086eb07cc4fe855b078e0bca1a6c01712c60d043e387890f7e0d3449e87ed06950d663aa89f10c4d0d260c3870c85f717e417d43418636390c1a0430d89ce188c36a4099809a0264196858c8133026402684a909ae156c62c845d127a1e0442a86eb0fda396426d8b9c81330c6c05b83528023074c008809913be038417440118bfa16641868c9b10be28b402684a909b6074c1a08011183e22243bd86d1148636921a0c3530696161449e401183a608542cc85fd009a12a438c871b0d66341c36884bb097228842298c1f00210c3602684a909b6074c10a86410c9e0d4c38c871b0d66341c36884bb00fa2884008c0cf00210b2e26b855b08ba08d63c087ec845b013425484e708520f4c30e81e3045a3d9c55680cf098212f427e845502a108b602684a909ce10a40f186ab188e2d3a0f1c61d009a12a41e984e703c60cac20741e3809a12a41b3861d07a6139c1638c5d0b4a2ab406784c11c220dfc5a741b98cde06d20a9c69900c20d04436412f824606e2026c2fb025e258c0268959117e054a0eec2f1037b0de402c41998c9e07642e182e8809b0134097896312aa22fc14740c1918a150a011c893113e28b4011404d8c4604bc4b180e906b20dd411a804d024603040ee81e310d9030609082cb024e048c0ad81bd045a108c436807b0a8a00ec0cc8373018108b6093815b0dda0c3462e807d04f106f60318065045a21b41d9842305b61ac40de4235860203a445f8235003a2f2404b850712d20d2416c4235893a08d452d896886eb076417487c513e23a6425a81d512d10d66074893d06b2165c2cc8615096a25a45ae802b0f7d0d6649e86e506e21c22026c11b01d2188c097896312aa22fc24584d3003a2cfc1db83590b320cac20a804d0a521e041f2888086b3122c45f811b003a134c62f8507167e0edc0ad80e90c46185425a85e101ae25a436c846107ce10542078063058e0dd41ac886d02aa261c3618c5c87cf134c1f3892b099220f41bb83790eb60162230c6b70d761acc189835d0e0a1e4a097c8bf0c3e14242938537025e0c6c259896908c2046c074848b09a600741958b3f179228541db86f3110210543c0804d0a51118609785370a4e142430f8959063612cc3378969117e11842cb84df01d2122c00e83e9094a1bcc74644b3831e12ca097c12f0efa142433d80e90a4e187c36c877115fe141c29186410ca6177c2ec84370b2e1ac435b85490af20f4462e812505ce29142824549876e03a4284895907d234f47038df68a6f005c57a896888c312742ed85d9181e1a2c1db818b0c8200dc230452783ca005c4b481bf01d20752284c01712d203a42848093076e03a445f801d1a7914260df81d503c911864ac84df12d2156407487e709be03a418d8953024e05640018507079a05e45b4415f86e2057a1adc37700b1020e26b8082826704cc1ad415182661182040c133010101fe099807e80070544001415782ae000a0acc159000505560aa800286a70d4c00141998332000a135c26b00050c6618c8002879b0f3400141938326000a03cc0790005053e0a7800280f701ec0014147828e000a07ac0f5000504f609e8002832f065c00144db8a96000a1a5c34b00050d0e1a1800286a30d4400140f381e6000a03ec07d0005130e2a48002887f15340014127824e000a0a0c141000505260a4800282430484001413f827e000a092c1250005048e09180028653074c21f41138652044a1b6c4d306d906be2c581ae81930ca40644059994e0162036c32900d908f6039823c8117364c0454257883e095a022c615008908760ba821c8967000439440b58cde02d2257c4d90e69126e16d86fe803b134c00e42c380e60b0a09dc519027501c619b8070840f182410344698c1614220f0c60b0a4d01860f08666803f007c0304275893a09d205fc339017d113675084a888831bbc503442385b61b321fcc5a50e050a2e00083f883530a2c0d4440b8232))))) (q (q (q (ReplayFast.packedGroup 6 0x125462e83330986115418685d712b217ec30f8475121a2954331812c804f032c0d2818f12c6005c02684a912aa22fc1db83d31c262564549822701a2180c283847507d20bfc26a88071016009c430884b0b3e244463685768107063c4b1804d0952020c48680f702660f4c2ab413381960bec0c78963002e00444b4804d0952130425e85070aa207fa07bc083112627f41244083831e258c2d280cb05f600444b4804d0952255445f861f01ee020c449889f113627f4516882105ce0b9407281bf0e6e10dc4ac81c70c0611fc46282bf09320de41784083809a12a40088969031e258c2d2861f01ee005c58980cb05f61bf41b18507127a12ec2bd833f12b2077c04187f881ef190432981e50bb103461c68a928197032c0c7896305f6035417387bf03c62564301867b134d032e06580d505f6255445f80f712b2180c27082e701a21f1a07bc18f12c6005c02684a9045a1a8c25140cb809a12a4067818f12c6088c2d280cb01e603d4436813301ee0f4c15440f780222e242ed853f121a187419881cb0cae03dc4ac4133809a12a406580f501e621b40c7896304461694067801112d204cc5c481b90a7d04ce06580d5076e063c4b181e312b2180c17d88bf05ce1efc3e383e909b238a43c4880f173e1d7420082a50402120a065c18f12c6088c2d2804d0952033c12c83df031e258c02684a9019e032c21b861f121a0c342ab40cb861a25640c789630b4a013425480cf002225a409984f306aa0334065890d0c3e1764117815f127909660c78963002225a42ee8b890d3206e60dc890c8447013425480cf01aa063c4b1801718ba384c111830d12b20b0c34c825906d61a3400889690a3e0d2448642c384460c344ac804d0952033c161430d831e08b44b142c3802225a432982fb031e258c00b804d09520d5444a890d0d1a1adc5c44223809a12a4067818f12c603cc07a84c310da169c331832b171202e4486895904461eac16142fb831e258c008804d0952391c4a9866f05f603cc07a886d0cc60c3217dc0110cde254c723831b031e258c00b804d09520d3411382c918ba384c26184c0834b063c4b1801700220134254843305f6069418d8e4712a619bc1a6822718ba0b261fc86ed08460cfc4c142278d462a4a0d2c2fb0866063c4b18017009a12a411381a50c3e0b240f2843718ba2a4c07086a2834b0c5400889690ca2243430281a50886294c37e42499af624320d2c315034a00444b48651068224343028227062a0bec00889690ca210cc0c78963002e013425485070a4a130425d8be31526364c1ef833f18ba1a640838249127a19cc36f8d4a844f0134254818f12c60bec18a801112d21944113889f113628b44108b1d037e1cdc6f28958869b1ab476684bb0552111a1a0c777113a089a18ac18f12c611c4239831485f70bec06a80110cde0b2218ac1e312b10bee2198011009a12a417d8e4712a603cc07a886d061b0b6c08386ed0e490bee06a82c9802225a45088226850b004402684a91c8e254c07987650842041c43641ff892e07fa0d2c011034a391c164889f05090b2607087c8850b00447238969044f194457f41a588760edc00889690ca2063c4b18017009a12a40d289e71132089c25c84bd0d4603cc07a86fd10da19bc29f422793ce226421d83b7002225a43288433031e258c02684a9092a317437e866f0a7e0fe419f41a5876e063c4b181a50447005c008804d0952130425c80d5019e03d435b8b89070e24340e5866f05d906960088969009a12a422384d70db206920ffc42d079d069600889690ca210d421d8e9e80cb105420780650831042e2448dd8803f192c37b86f506be1b741b185fd017e166434a847b0ae615d40d2878110aa397c2df82e1003e042a0d2c5fd0d2e16644fe8861118a394416481ff0f7a2a146f982f4831f17f40088969031e069405f82150c96166445f86d902ca0d8c111893c82cb19ec449889b10c2292441089d7199e05941714223802225a436c804d0952005c57f86f5016a391c2838c47061a1abc35686a9020e29640d9c58709750696008896904e624320c7c959002225a45d68017002201342548c890169041e0ad82470846049c18b40bd802e0134254886d067e03cc741409982420c3a047cc470169020e0fa8ebe802f005c02684a903de139c4ac8475002225a410784cd117e0264047808312c6192c05e890d017e041c3e887d310421e24427869f08ce14ac0bf8e24820f17e423a82f303ea17dc339869506ea21d207bca6910fd02f602684a909ce256402f801112d2020c4b1864b011e005c0f78475041e22fc0e9836f0f4e21dc111869503ea19cc36985a88107020c02684a909ce083c00b81ef11d21d9a041c04d0952139c10780170c2218541f6856703ea112c339808f03de256423a80830d2a158c43a408f802e185402684a909ce083c4ac86090e8a258c486879d03ea023c3e782f2811f005c02684a909ce1d1448689590c12258c041801112d22264047866f15fd026602684a909ce02f4405887901ee1d1404c890c81ef005c07b89630c22185402684a909ce083c1f6844b0ce607bc4ac8475002225a4144869d106e0ac448640f7809a12a40f784e712b211d400889690c12192c14440bd809a12a40f784e712b211d42668099121a183c02f82b1080a0edc05e887f0f5e) (ReplayFast.packedGroup 6 0x122c2648bc1046220f46ba8a2d0faa0f2c17482f30ff60a443cf821681ef102c03c807b0136199443882dd02461fda067c37101920f1408940cd93ce0b92065c32307e50256217809504a604aa05fc5ab036d02f621781270cba1fdc18b819704a633540aa40b586a214e438d408f86a210fc38d405b86a21c6a008ca29002101361cd8263038500ce03c8156804f055c134830e802f0134254801112d2009c019805b016a033c0498963002e050c4864017811e00cc00b804d095202f4283820f09721adc05a80d500b6009c30a85f90ace0b9c0fa819e817b00cc013804d095202d4067809312c600444b4864b01aa016c05f40b580b6023c4ac8033004e00444b48017009a12a44aa88bf11ea130425e85070d76125410780b5067e22d44868745017a11d426a811f148e130c29f810718ba258c49e86290c961b7c0658b8b1bbe0eec77f40bd811e009c02684a90066005c25e820f016a0cfc45a890d092a13046b1805b002225a41998c5d017a050c4b140bd8c2a02f205ac08f009a12a40198017097a083c24a8d630982009c30a80b5023e0ccc62e80f7002225a405a805b0199047e02684a90066005c25e84950982016c0478959004e00444b4815108aa08941fb896281ef258c05ec61104b6089205ac04d095200cc00b84bd092a1304283805b011e25640088969088e130c23a84d518ba02f41fc89630c96182405a40bd809a12a40198017098200444b48447011e141c02d89590ca61bf405e889c816b1a445c5405b811e25640198027002e00444b4804d09520c6c05a8e4712a619bc02d88f5098212f4113849b0a0e130c35d833f18ba195418b831107f201ec0b889630aba24340e98365017b213c568405b8022254c723831b0066009c00b804d0952016c07a80f3097221b426186a3028e3bec62e408f804e005c008804d09521afc04780bd0a0e013425480270be600cc30a801112d2005c07b88f5097a358c24b8495023e258c265809302a6190424286350dfa1fd444f8229145a2874486411f809a12a4019801701ee12f424480bd0a0e009c1f8801112d2192c0a186fd1126227c4fe81f3145a0bc400782e5088e0bcc0e489d905220cba07bc0bd0a0e01342548027006600444b480d5019e024c4b1864b017f284437e40bd809a12a40138033002225a400b84c109720354067809312c602f402dc6b30636391c4a9866f093600e607a833e8067009c00b8011009a12a401980390c0e0f5402d8a93017e0c6c72389530cde03cc377849b10d902fe02684a9006600e4303801700b62a4c06a801112d20f4c4b180bd85ce027e4f381a280b7004402684a90072009c35f80330c0e311c1c64039806600444b4804d095200e44b1864b00b6141c2278c5d0d46391c09686fc80b700cc00b804d0952016c01b83db1526317202dc03915de0edc1f1845100b6027c00b8011009a12a418d8e4712a619bc05e8247020e0a040678d30813f25644b18609004e00444b480cb127a027c48680bf01ae02f4066c12d0d91032e4ac89630c1200444b4864b004e185445f8083121a17e405f83631126226c09689fd104202f45fa88c511c219cc1dc408383a62bb436d405b8072258c00889690c96005c02684a91b26033406a886d05b624f44a986df15f62d7201cc033004e00444b48017009a12a41f683df07b2384c02d8a930072035432085d5050a1f9a02dc033009a12a470980270c2a0fb41ef801112d2141c27f86a31466108449e80e107dd00ce013861500220134254842f00660f7c1e9808300b60c6c4a9866f0591016e2838027002225a402d86350f8606fc341405b804e1844209861500b5020e01386110826185401c863500b7083c2254039804e184430a8017009a12a434180cf09760cfc1078625035900ce0138413084a0edc008896912c6192c0198507023e020c4ac83e315de182401c80cb0ce618f431a8d5b0d920ab444c827d10b2016a065c20f004e185422585f9121a027e008814312d1020e0198507023e258c00b801112d2013425483d50346279c3e78a1b05ca1d3c17981bf0d760f0419f4033802225a44b1864b076e009c2098033023e032c019811f12c60edc0418425002e00444b4804d0952027c4ac86c9113204b442c805b049603da096c011026625a207bc15b01ed027e019811f002225a44b1864b076e020c00b804d09520f5437e889f145a003c3a7809f0d76041c19f411f876e020c2128027002e004402684a90636391c4a9866f0936092c07b83d5067e06ca07bc3e31ad62bbc07a80390d7601ac13c811f062100ce4b183b70106009c2098615002e00444b4804d095212c435e80f7063602d44a9866f09360b7412585e510da0f54019895904f21824156820710ee215c504870e81ef01342548027082618541db808309621af4008896912c6192c00b80f705b60b7443683d512b21824096890d1032311c36484470267227c516800e825b074c2c940f7802225a44b1864b004e104c065c93d0dbe1bec449801112d21b7c01386150195020e01384130c2a00444b48017009a12a435986d70dda18e449e89530106258c5c08893113e28b43a785070197216c48685f90055020e0088969004e005c02684a90d0606fc06787c30a0e2f8a013c0830196063c4b18017002225a402684a9004e130425e8d630a0e)) (q (ReplayFast.packedGroup 6 0x89612c8269044a26f419680050b1a2864137c5f304b70dd43df422584b2066607484dd000a076432782e903321efc3e387c5074e27f45248789105e27c44108b2904b505fe26e8b8f17961efc3e387c503f227f43c4882f13e208940bf810484d326ec26e814d11c6261400281d90c9e06e43df87c70f8a27f45248789105e27c4410825b9992170405288c507f61a8427c425980e601fc002860b04ab094c12a825785f2246212ac0e9000a07643b14253800a2614471828f13750476183853b0f22047462d424993fa1c1a067c0cf0009080e179820308ce154a11dc7ef000908de09f830e846303d4437422d8c96182c0e9887510fe21dc4fe8a2d044e2ca428d81ae845300142fe86bf0031089e504885707090896635833519920e847178cca81db038c26e860b1062217c07680db066a14c447d42239336017c2708b2b000908766bd85990f9a1f4442b8755103e180447d421791ce016a103c539114507fe0c686cb1e161c5c29c824d1145078e55e899882a7064c0a9401b8c160ae43278323042a07642c280cd0f7e1f143db89fd0eaa27c413282610cb215fc11b8bf50035075e37885690e2d043e19b81d905ca27d406687bf0fb627f408782ee838f038446641b9829a0ba20dbc2dd025d06ce21c8d6a836301ec437410d8b4604320d4c21f0e2a2d8c08641a586a61c54654871683471adc2de416984d601ac0b48156831f00cc666806a830b238c02d89ba82c324841aa899882b713dc6b5410f86060c1411b81a9021e154a0a8c19b06860e8a0a4c19b031a0e8a09dc64b064e050c1b181338efa2462089ce4d107904461cd8c4e821b173c627410786c20612080c07d02ad03e6039807e816b0354035407f802e259a00cc0051e2e1ce2002c0050032272c362807f123a02d44e484e30032272c36c800512fa236c11c8bd7035626dc3e68d7b0d7d02d648e89950032272c002897d11b606ac3c180e10c85001600280b500ff01cc03f8962816b00644e581ed1239001603980048133056c001831308ae01ec210845e800b044404c8963073e0264002801908c6026408680f9020202d207cc10d12c6063416d8247020e1acc37786ed1e1a01f4261815702420ed413f86d109ed02d60868963031a067c08980f9016a055412881271e19044e4b1818d021a067c04c86a31e1a1bb41258423022618ec10c830f0d7604840a483b504f2179452b411392c60e4c04cc11112c602640cb819300760ed40bc810d031a001404d8245061e048c0a0813f027a09e4045811305fa151430c88448227133427386d3132a156c6448dd106ea211a04cc0990223253462c80048133044c4b1818d074604441da82470131044e3b78004822304344b1818d074603e435184c3076a3c34090827680ef01e40358003024e048c22f862f00ee091c0b0410d800a26dc00c89cb11b60a3207cc0f9020303cc07a8844816b063404d80b5061600ca013c121004d03e60ad815500d6048c0c740b580f200cc0358127024603d42118844800b2724002823909c500164e4800509c625340cd80b503de111c2018555079228e431f40b5936e00644e5832711b608f2002c9c900e6258c17c819b123a03e400281ef088e0ff4201846f0aaa02d435f83730c0a19ec0fe809b1e9606c46d640b592c603e400c89cb02b6066c002844703de0ff436c82f9123a02d4059835d00d6388407980f50936211207cc19b02b61bbc3768f0d00fa0c640ab830b02420a5a002c9b702b6258c0cd80f9000a0e8c33282d5076a0b340948121108a0c3c03d824b02ae0f3418c8f0c800b046c1ae809b000a15546c340f992c62ed44db82f9123a265405a835d0f96321205ac99502b6066c17c891d074619941da82cd01f204b409086b9061e092c1078e2b0d0e1abc2f4401989c6006439789c8813b0b6c0834091824e00cc0ab809b011b09bc1874019803201fe17c89c880b703a404e4019811a247402d89c900321a3c03f86410202354c05a89b701220d42080c91d0fd23c5c35f8d53136d02d648e82b9178a354c4db809109b61c5c35986e702020542048c09107121f144ca8755014e1afa046c91d00b6272415c8bc500fe02d4120814714520d444a68355132a17843f4808c816b24744db8bb504aa26542f087e90641016e08c805a80ff27241c088db00fe032c1968011093a141c5da809d803a2f2203fc31b00b7006436585a31e1a1ba45b1821d02661fac4db404f84d6016a00cc9c913b6253400c86e70e26141c38a86cb0646013c4db889106a1013e4e489db129a00643738c5904d9006605a8f0d011e00644db85470e361c4c08c86b3139204044ca835505f2247200cc0b51e1a023c2e4894d064a006476f810c803304642e4894d06e21b94047832501de10cc4be88db02760b4c7ab87bf0f8e1f5c5788e3500da303411d8111022600640eb809d009e01fc3a483b7077e116c163899482770c9409d40b5816a068c0d2831b02320d144a681b3136e04ee1b8897d11b63d5c3df87c70fae1d64036813a83671ba467941a58dd21c520d1c6e907361c4a0cfc4c300fa01aa0c7c07b108905c63fb81210075054e0cb803a82a32af44ca4147848207bc12b41338e2a1c5c78585cf0a723c32096c15b02420c4a095c9c90c122662068c1ef01a101de03b8455089225b4141411f81d2) (q (ReplayFast.packedGroup 6 0x45635986ef0565044e052801b020a248c490823903de027c059c447031a066c1fe84030166055c2818172820b04640ba824116c6043438d40a581f202940b6801b000a0be44c288e3020a192c04f84470336044c011c3f306c60dc4011411385a2069c05a80c1021d027e002833b013e003a082c10513a1043e03584c102aa01ec09182f6814b01cc00d80a500fe03dc082c11902ea0be407ec2410c6503de17c89d081bb05d4120864881b701ac0cf80cf9c6e03da052c07f00360b44052831b06760c9c223819b07e60be4066c0b5018205540358123036103060798230816b027430c86ef0dda01f461240a5803600143648893113e2184516824905f2069c4cc82e7001e0354223819b00d6067c0aa8079024e048404d803b16fa020c6124049848a0aaa016c005010e1b64024890f11662464325821109ba03a4449889f1136163c6998a0d14921d6c41081db039216ec1e1848d091e00b4052853b180e14741438cc6809301cc03f82f9009102ae2708475000a182432586d90036166433d8de702ca357c6a5887f10ee1bd43ad88570ade397c051c2e10209012604386d9000a26ec28b84dd0c960844449889d1492213c02489bb0c96084444e884f15aa137428b88991056036c44d882110b2224c4fe88e3130a053419a8cc9018213740518d331dee16e46aa40a38b7616dc2c7408780e601fc00d80871242248c48c872f0fd6023e36581a50dd204340478c4e810f01cc03f82f904a501d621f820680e303a445688a5145a27bc42b852f1a7d01be4718985051e001202ec1270e75012e01d8021848a0c3a00dc23b00e601fc037805d0472012c15c8005039e008403a81ef00e2021c1aa8c610336111c00d87a707fa0fcc4ef80b3068602d45c7407180ea127402e804b0042266c463896b00e2028a03ac04b00ea3574043c05d00960d54051407580ba012c010899b118e25ac4c8808701450176002804b0c160ae40e7864f157a017424e804b000a073c037802100e601fc4cd88c712d601c419684db019a28a44538e7107e501760258005039e017423a8a9708d226f4067887880bb012c002860b004206644c8404b847601bc010807300fe0374025807500ba0452036c073022601fa02ec07300fe01bc11c849d000a0764010864f028e0904051832d068a051420480cd13ea0fcc17c87bf0fb6339c1b8817d122622cc087806d08de060c15f805d015501d6037807300fe044c037807300fe012c24e802101ba0cb407e82f9116601d2025c06f00e601fc0b38113000a01cc03f802100de076407580a3066e0b9417c87c500962462051c06f00e601fc11c819b04d60d440278a290e2e1b9c05185b282cf01cc12a807e822b01cc03f806f02270be449140fd80de0084039807f01d70be448940dd85f20062041c2cf0412093c30b82aa80df08ec039807f00de274406e80b701060854010816081bb0014010812b0106073c32782b903c5033e19680cc810701bc4e8849d00422664095807300fe0014327808303b20cb405b80e105ca044c3e387c50f1227c42e385c10d4a136431b83f5098d02de0ba849d06a2066c02781d704ea267c051cb7102d1020e010899900de274424e812b11c60cb403ac00508ea03f40ec864f09c20b9406687bf0f8e1f14425887913fa1e244f88289054217042ce820280df26ec0108999000a07641ab885f145a06e2010c0050fde01d412c807500de1274041802107e201cc03f86bf0e5e239c4c4807080eb020c037807300fe001403a80a305f2248c1a783af07e5028e039807f00de0784041406f8476028c01080b712ea234c070806e816f008404180a3000a307c32782b90c1617cc30a8337039e03bc05b88790d2e19cc0e78a1d06b21f12051c083004201cc03f800501460be44918919096a076419b8e9901de2b12051c08300e601fc010800503b20cdc07082eb0f8e095c4178c90810708ec05188e3130a00841f880cf093a01c619b80050c160ae40e7864f143a01bc06680830f8a03ac06e87b70eaa01c40e0873c819f008405188e3130a26ec043c0ef00df001432781cf066e0ae405b87b704ca01bc13082b700e21f6c3058a1d179627d404187bf0f8a07e40fb89fd13e2191c06782430f661ed454289f7010e0e5c23b811502f6153c0b340b793ce0baa051c0a313a20084039807f066e02dc1a783f306e239ca05bc021066e00140ec80b681e3134c245800505e2361c2648ed70f9a15841f5859b13de200467a82f48147008419b89bb07e2001424582bb164618ac16084d301e215941bb80a2804308ec039807f00420894134827713a109a61a885e6844b01cc03f8021044a09a413bc07300fe0be4069800512460ae4327853484d3046c11c819b06a209ac02783fd0e2e0b1c37385b282d311640b44259983e0012112c073004226ec00281d9029a06e43df87c713fa1e2426982f1054a0d6a010c22507e201cc03f80050042096410a8c1f0d7e1cbc0564259844a01cc03f802103c3001403a80fd0cf616642fe829d1d3211ec23982af10aa218452480430e0213942ad83790a7901d635f82f90e5e248a010c00503b2089424e864f130a238c4e8832d04b20ae430589f5019a21e43db88a708d207844a28cc704ca11cc33f8c6d0e4e00141bc8083004201d212cc0051242163450c85f504b5) (ReplayFast.packedGroup 6 0x244c00c8ea508ea374428988530eb6119a02ac06f01aa03d4079807f0036063401a82bd06ba009c1d182f90d9e1b4442083750936015412387bf00b20da4082407f81aa1854002864b006a1b6400d818d0a0e130c35184b7029e1bd444f8a2d05d23a940df88050daa0e7417c82790496313a037c0050c9600d436c801b031a01fc28386f511263a94402837480470014325801b11c62484011801b05a200d4231818d01ae03040378193032e01441c8803b09a2020c1228c25061e01f4261812300e315142af406f8036063401a876f074500fe03c8005007e3ba401a8c590036274401a818d000a0fcc054807100de05e40c9819700a20ed404d803b0c82091413c830f0282022c39084e7133501c601a800501aa2e3c137822280df006c054818d006a036c0cf80030d4611ac71b81210246092c08983b504f217943b78591043101460c68193032e0ed404d803b048a08dc13f403f806a0014325860b045a25140e986d918a601bc285851b00e200fc0028dcb03a200d4037851b035e0142038c6d90f7e01c44fe8b2880ff006c085815500d6139c091807b15de157c02a84be80f3010401a800511a626f401686d90c96074c305822d18a62514037850b0a3601c40d781d11b960142038c035000a1efc3e28a4913e213e466582f480df001430581d30c96023c11380d901ca01463e6820d05e1013e3788041003626ec16f844d0d9601d2026c079013501060028035093a013404381d300de03bc1c187cd15d2013c24e807300fe01443978005006a1374026808700de061c0e9851901de0e0c424850d0f06329c1f981911e4603b201fc03f008206ea037c035093a013404380050c1601440e984dd01d2213465b83a70786013c03782e90f7e1f1c3e289fd14921e2441789f1165233746628c6b1992332c20e406f80e601fc397801b0d96063410a800507e60b6437589db013a10fc29c81ff06c2004c005843d0be60734344404f800a00d426e849d009a021c3058cb707860e9c07481d311ce05fc5c782b1058a013a028c06f0069013e3df87c70f8a27f43c489f105e2332c15281a0809b00d4002858b093a00b401ac01b00a201cc03f8035137608e402689bd089a1b2c276404d806a01444dd807300fe095c02880351376109c36c801b00e601fc11c897511a6001410a81d30c1604ec0a183f3067600cc2838273011e1bd411380d901ca22643e6887710b207143a080d31322043c256403580a201cc027807100fe08e400d804d05f2025c0198507006a00140e980e9011d00d6459805a8067066c0c680a5071e026c03c8033031e01ac184803504f102960cd80270291025e028807300fe01c417c804f07e604ec002408f8db200143258b3a804f063401383b480e3013c36c86f1009a0014039822b01d201c43058b8f0f7e1f1c3e289e713fa1e244f8882111321b6c37a84a1019d01c6028818509a60134028807301d2013c378822b0db2001403887810f7e209c42a88750372023c2dd8d3c811f03a469f80cf093e16d440d4071809e1b6400280710b32122c440407183e627f403883f101d2013c4c286d9000a122c07884c711020bcc1bb859d065d01c6028804d011e03a4180804f0de208ac47189850db200144cc812b077a137c03881950b86143c29081b91ee6025c41388551a7d025e00281c9012e166c6968f2b10b221e405240978bd60472047c04f0de208ac1f980e90261013e00d807300fe03a4026819b000a025c11c82f9011e21345c7824d0f7e07cc027899b042e046c2838b110805013e11c818d04d6013c25a87170dd20d82047c08f1245025e00d807300fe01340c689d102ea09ac319404d809a025c002404d800a006c039807f020601344268215049a0bf411c8615004a038c00886eb13b612d41cd85cf020d038e00280e3171e1efc4fe8b290f8a27c43e3878903a6262410b851107f6134c1788d0508ed0136039807f0036045402682f9124604341cd8010809b006c039807f13a2105c0ba804c822b01cc03f811505f2276c491411580e601fc4e881750b91040e1f9832510a103de07b8922819f23140ee40a980fa033a052c00503920e2c3a0853b0a8219dc28e8cc70d2a02a423b405180a203e202cc6ed022901563598495084501460a3819b00360634223805902da0fc408b8381028a0c9c1f9810b01aa0294002864b0c16074c36c86f1093a2e3c1948c530f7e1f1c3e289e70f9a1e0c3d388a51eda27c444c8b291996382447d81c50dea1a94338840d09ea13c45d983790ee61cf402880550906040a02cc117014a051419383f3028e0e0410a801b02b6035402c415b83360634223810b03de0bf202cc005014a09cc36c8c530c96111c0e98f170de212745c787bf0f8e1f144f389fd14923db43c489f11132332c70486f5076e19c420684f117661c8c1bc867305e601640fa84cd1732068c25c4147822e0cec0a2c005014a050c08bc01b01fa08e4052800503a6045c10e85e0822f006c07e81ef0472045c05940fd93a204640ba80fc822f03840528005171e1efc4fe8707014a001400d81a701ba12bc4cd41138dda108a087c2c508f1041600d84b902b62bbc14040a5814a041408b410b97c602740874105800a029400d81051246192c36c811302da248411c85e10452166433d809f033a111c42c810b0f31)))) (q (q (ReplayFast.packedGroup 6 0x1c4dd81a717ae01140624059800201b42744055866e3d5a01bc175000209ac1a88716804f05d4029402585aa026c01340119b1e00444cc8059000e01540e189bb029a00dc012892103961d8a01bc3370435009608d80251e32021c02e4025868a00040038719011e00ec012812702b61084078803703160562008c55b000e26ec267848b021a0fc44718185003a0dd47308515167e1e04423837706f204dc60e801080bb001c08a810f089e036a02cc00700aa070c0b580578a0e061202ac9d1000e26ec4c288e301cd01360c686ef024e02640268002802b047422f4009821204340008351028a1c5c29c843d002a0022025c06f01dd00d601a8042808b049c048802b832e064c04d804a804b02f409385fe8033136c1a98168801304542b3862d0895001e07c80090002001c30a80f5022a0be439786d5017606b4344856701ae02fa004c00701ea185408a80190012190402a86d906721bdc01288930c6a112c01580bb008a0fca015c61501ea04540154055802e0be432080f50c2a13ac49181cb057202b43078abc808b03d400b8115004a0e641c9825117d60b742e9825f037e0154041402581ea185400b82f9022a17541f08059012606fc0d681d5041e03540954009800e185407a811502920414004801b85f2005a00cc00701ea185400b8115003601bc04582f9008a006402b80e50dde024c21e81ac80330fcc372801705f2006c07a861509d60454012899b12460dc400c402587e61904012405780ae0be430a80f5022a069c24d86890762110421e405780aa067404940258c2a03d408a83630056224a00dc0f50c2a04540a48105018a002610781ac800f2614004800100be238c03981c3003602ac12e80b713320d1400383f306e213641788a6d18321f340c180570fb2032200dc009038601cc02f801b093a0cb406f8999000e009408d805d037e096c1764025800212744908161004a072c15c856906a22e740f1405d89c2000408a811b022e02340478375057a31643c0803d06ba0fcc1a5805c81bf017c24e832d005a0524086810b011e06fc58b837501aa1efc17640ab848205240a1816d02120226043871080bf06240a481810036070c07e8921133205ac02f850709b6061c070873e80371bc4004401780e6005a004c0f913a2002400d81bf0ba5006e0048089001e279c44c801a811300240858339022a194c0f68aff1242224c08d808d022e020c02c85d50c6a022417b8c1707e6048c16e8343045d01a61a1812702ad00ee1a1865c80132744004819905f90026085899900120cec00780e10f8e279c3c4889915fe1904062864312410026085803b05fa002408d82d101c601a201dc2fd0216045408d808d007621ba034c11b0112037c370403b81e6059408d80e301560b4408a808d031a1a8c09281550326065c034803b041208ca002c93300090046008811e83470fe400241a1868e0012061c0c3000901160228004833f14b4002419d83d200120ccc1e5000906564678004832310b4002418f8a6600120c4c5830009060633c800480a7014c002417f856a0012062c0c5000905f6336800482f7197c002406180c200120b9c37d000905ae145800482d30a8c00241679d9a00120b2c6e30009058e277800482bb107c002415b9e2a0012058c0b10009053e2e880048293132c00241478c9a00120a2cea700090006000800482870d9c00241418b02001209ec465000904ee0b18004826311f4002412b8af6001208ec15d0009042608480048237184c00241178c62001208ac3ed0009043e3608004821b17c4002410b8c360012083cadf0009041634180048207062400240f58c220012078c8c10009024e049800481df1a1400240ed83e20012072c7650009038e21b800481b7060400240b98172001206ccf490009035e5338004819f19a400240ab9c260012054c3dd0009028e7558004813f28540024097955a0012047ce3b0009023658980048117173400240878cb60012041c5db000901fe0ef800480f3079c002407187ae0012037c5b1000901b6330800480b30f64002405587be0012027c5d90009010e2ef80048083169c002403f8b4a001201ac3d1000900b61e9800480471884002401f8c3a001200dc653067a2bfa008c5af000b010400f8011003626ec01a802d000a074c14989bd05be113428380e10415007e00f80350596004200fc01f002200d400280e104e1007e01a8d8f003e008c03680f90036069c39786eb05f206a2011c0f90036069c00f89d10dd6087c01a89210022061c07084d70ab61fb410587811b62141c1ba84890bea06ca00fc09f002303e4020801b002225d44c2801f031a136c397860d16c61a4c32286cb0b46004c1d2401f806a0eb41d583a913121b6425340198f2600ac270805f0e15004601a80190036013c62c84db031a0e041f982d90dd60044340809d082e03040488127072a02340ac4019807e03dc01f8381003200142cc85fd003e2ca46b68042803f19ec00285fd0c96166401a86d90082006c05581650d921bd400f887510fe21dc524875b10ae333c72f856d0ade028a00cc079007e00143258023003202140b58362803300d400d818d00aa05e40c98197076a026c01d8245061e04f409f8141024609e404584cd09ce0164459855b057a0de400c405981ae01c200cc035000a) (ReplayFast.packedGroup 6 0x1efc449800f02720b440c68011137605340de84c88023261424e8447019a0fcc1938def015d002e020801080130d1406e4005800e000c64489988007001c00280030e5e014c005803701c200240e582b90c0a006a004c007000a000c39780530016002417c8013006e0cdc07088b300aa134c160848b00b618ac15d8b23003a1efc09a8cf50a2235d438f8881018e07aa009c00712321814236400b800e001400580030e5e014c33d8013002a072c15c8605002e038400dc321000d005e003800500061cbc30280530396002c00083510e2a063c43b80e90705005600388b3121e106a009c2f90009002e003800500060cac00a84d70ab6117462c8781010a00f44ed8a29010e01d2002c007000600140ba8071068a0fcc01b8027001226ec1f8816f06d90026001817500b200040a1816d048202241364005800e001447189851376053426e80090a32004c00589211a6a005c3c087950f7e209c4238951063e1d0c62980a0802f001c0c381fb047e15f2009c18709ba0cdc5cf400b800e008c00181890232006c1688199008600840a74009800e053400489210c0a34d40fe83f30092072c3e04009800e000c1a889bb0012002c047803b01960fcc57988a11ccd002e011814d1376000438c85071e3200fc051804f076e06fc2558a25037100260118003019e05ac00d86ab0a72004a002c007000a1274001892103fa181423685a1046a0062002c003032a001c16580168007001c00180050012007c11c82f901da038401488e7124626f4269801d03fa002a014c6d917ae001c4698975123200960d587cd1af5002600489d0804309ec01880808013000c00480e106762f32004c0090006148c4dd4009800e0cac002802100061b64012850701c20022012c00702da050c0168173020e125c279802908220b1c38881a3067a06d2010c007000a0cac00186d90042141c19d86f91242227c516816d01620364031833f1786059a010c16d02e6041c35b849709e604c4490400986762eea002c003000a00244de8519042d002600380090656005617c80b880132744002c6c50007001c004801f000608e417c80ed000a239c49189bd03fa134c00e80e9001736bc63981bf013d0016003823905f203b400283390ca606d40998afe800b08e417c80ed01861aa43578005000e1b640108e2107e60d740a8812d0769001611c88b31232016c283803300da0212001c0090006001400382f9124607f40e582b90c0a08842d087a4800b000c00383390db219ec32986f7112629246a64003800e00240018039137a2624473841a8007000c003800902a600e40c682f9008a00841f98051005609140458127027e05ec21880ff0069000e025800306ba32d40034003809600841f98215002a001c0048039031a007c1958003000a2f1c22f8bd10d72015c2104005801200e40c6801f000a04ec012800b01f618ec0918100804b00bc3778594800b01dc0aa806b0246049c03d800500c2019c14a4015800e1b640048039031a007c555800305360212001c18d076a00940908003061e011c133817709f60052025c00900720be4022c5ad1231000e0c68003009a01f422f4039803e00b427380390172006c03240398656001a010cd35000d00467338006801300244e88021080e0ce4490865300222b8c4dd4011888e004405880c0804300e40a68407000e2484010867b07e62074020c8a116b900e6016816d088e067c2608039097100260208009008a2742020c009009216244e8403b8076010403f8079053101060038127007610bc01183430082025414c850100c608cc109829f1df9010609386ef085e008c1a18041040a0b6c0b882d709260a7c18b402f824e0d0c034802f02a9012601082fc80570d0c01540218686008c1688199003602d40718c250dde049c024837b0041012600380230426124c119812900c621ba01ac1970326054c04d83b50091002600489ba806317bc249401b8332008c03780348013002417e40138d621ae401f831c801327440098008802302c40168010802702c40608017002600fc2838141037e0a9a00bc0b1018200c4009c02d027a12fc24b815a802304f425f8079067d002605880230332025c0be80e30d561ac435c831d0d46030409e40078022005c003801105f2040c008861501ea004c39786d5099a014c00382f902c6002419b84448027004400b8013000e006c00840138022034c009804b0a32085c00886c501a5012e00880d30026001c0708a171379004e0088007002e004c11c82f902c5004e0098011000e005c00dc2f90205004e00380130096006c2c4855b0295006e00d80108097004400b8007137a07b412b40138022005c07a81150096015c0c6801318b20212009c01101ea045400982dd05b60bdc1d880828027004430a811500e604bc220801280e7004407a811500e61bb43778061087a0bdc041c1a10d1101ce0088615013a10aa038c0010e2a05741cd808e80af01c40ce8082808b350c1f9400b8152002a021c071033a010a008c00700ae00440e18045004e00dc19b8175000e26ec131885107e5011617e804513a21b644e88007137601cc32983390efa1bda039c17f0189017e2aa8e32808b274436c81c3000e26ec471801100be2f5c1e6804507e601b6193823c80bf001c4dd89d100bb194c19c8ae2808b)) (q (ReplayFast.packedGroup 4 0xce432981391bae224c44f82ad149228b4171835d001e001c11c815102be0212005c007000a003417c802700061cc400580130021002e0038005001a0be401380030e62002c002800d0472051c008400b800a003411c818d05f2005448c80e9001602140198319079a313c0458113036e092c420819100f60a0200ac007000a003411c81ef002a0be401380110006004c3984015800602ca008c007000600340088015132201744cd8037038e1f143aa80171dce029c489401785f2001200ac007000a000c24e82f91dce244c0f6846d13350046001800d004e266c008899114b6001c001800d0022264400288c704720be44898d35010a00cc283805a8023001c0028003004e266c36c88c712d608e417c89131a6a3884042835d004a111c052400d801a3224003400d801a001c001896b118e106c4c8400d802a001c64480070022000c002838112d6231c2ad84d718b2117404287bf11260034248871d090d004600880158596001a008c0070006006424886d91912001c33d80050006353445687d51af603aa002c00500222744013803702ea01c41a283f306e20cdc739401180220bf2009c0070cf6003c4e987be8023000c4cc8005002205e40cd80e106763b02008c0070006266400286030cf60e041f48e2909b2080475a8db90f02) (q (ReplayFast.packedGroup 2 0x40088005001600340078003006e0d5400b891900aa1efc4fe800715d20212003c23900b20d145148145022100060038011000a00340078003006e08e402c800103de09041368009010e021438886e506e2034424a8a5909e6136402f85ca8007000c07b8c69000d003e003800b0022180c002800d0db2) (ReplayFast.packedGroup 0 0x1f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  intro h12 h26 h27 h43 h56 h58 h60 h63 h64 h92 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u76 := (R u12 Z546 12)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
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
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u27 Z935 27),Z1842,Z2651⟩,⟨⟨(R Z295 u69 69),Z3833,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1127,Z2055,(R u63 Z2821 63)⟩,⟨⟨(R u12 Z557 12),Z3974,(R u12 Z557 12),(R u12 Z557 12)⟩,Z1447,(R u101 Z2311 101),Z3187⟩,⟨⟨Z768,Z4093,Z768,Z768⟩,Z1606,Z2469,Z3432⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z992 u28 28),(R u101 Z1890 101),Z2689⟩,⟨⟨(R u7 Z338 7),Z3880,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1169 71),Z2128,(R u57 Z2923 57)⟩,⟨⟨Z628,(R Z3996 u60 60),Z628,Z628⟩,Z1503,Z2346,(R u63 Z3231 63)⟩,⟨⟨(R Z809 u76 76),Z4118,(R Z809 u76 76),(R Z809 u76 76)⟩,Z1652,(R u57 Z2503 57),Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3743,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1046 u5 5),(R u37 Z1913 37),Z2753⟩,⟨⟨Z386,Z3910,Z386,Z386⟩,Z1199,(R Z2169 u122 122),(R (R (R Z3050 u91 91) u107 107) u127 127)⟩,⟨⟨Z682,Z4052,Z682,Z682⟩,Z1528,Z2369,Z3319⟩,⟨⟨Z865,Z4148,Z865,Z865⟩,Z1728,(R Z2563 u58 58),Z3564⟩⟩,⟨⟨⟨Z164,Z3784,Z164,Z164⟩,Z1098,(R u37 (R u7 Z1971 7) 37),Z2796⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z3930,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,(R u26 Z1305 26),(R u12 Z2241 12),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u7 Z714 7),Z4072,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1556,(R u63 (R u43 Z2394 43) 63),Z3352⟩,⟨Z897,Z1760,Z2594,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,(R u65 Z22 65),(R u65 Z22 65)⟩,Z950,Z1852,(R u56 Z2659 56)⟩,⟨⟨(R u71 Z319 71),Z3841,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1139 7),Z2064,(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R (R u12 (R Z571 u11 11) 12) u28 28),Z3980,(R (R u12 (R Z571 u11 11) 12) u28 28),(R (R u12 (R Z571 u11 11) 12) u28 28)⟩,Z1487,Z2330,Z3194⟩,⟨⟨Z773,Z4099,Z773,Z773⟩,(R Z1630 u64 64),Z2481,Z3437⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 Z998 92),(R u101 Z1896 101),Z2700⟩,⟨⟨(R u7 Z344 7),Z3884,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1175 71),(R Z2142 u58 58),(R u121 Z2935 121)⟩,⟨⟨Z637,Z4003,Z637,Z637⟩,Z1508,Z2352,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u1 Z823 1),Z4122,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2525 121),Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3759,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1056,(R u101 Z1933 101),Z2762⟩,⟨⟨(R u65 Z415 65),Z3916,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1203,(R (R u43 (R Z2195 u11 11) 43) u59 59),(R u92 Z3087 92)⟩,⟨⟨Z687,Z4056,Z687,Z687⟩,Z1535,Z2373,Z3325⟩,⟨⟨(R u26 Z873 26),(R Z4155 u60 60),(R u26 Z873 26),(R u26 Z873 26)⟩,Z1734,Z2568,Z3570⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3791,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1105,(R u101 (R u71 Z1997 71) 101),(R Z2800 u120 120)⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z3936,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2266,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z733 71),Z4077,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u63 Z1562 63),(R (R Z2434 u107 107) u127 127),Z3376⟩,⟨Z909,(R u43 Z1773 43),(R Z2616 u59 59),Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3660,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z968 u91 91),Z1866,Z2675⟩,⟨⟨(R u71 Z327 71),Z3868,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1146 7),(R u57 (R u43 Z2076 43) 57),(R u56 Z2869 56)⟩,⟨⟨Z605,Z3986,Z605,Z605⟩,Z1495,Z2336,Z3204⟩,⟨⟨Z782,Z4105,Z782,Z782⟩,(R u92 Z1638 92),Z2485,Z3446⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1011 92),(R u101 (R Z1904 u69 69) 101),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z363 71),Z3898,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u56 Z1189 56),Z2148,(R u121 Z2939 121)⟩,⟨⟨(R Z651 u69 69),Z4008,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u26 Z1513 26),Z2358,Z3306⟩,⟨⟨(R u65 Z845 65),Z4128,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u101 (R u65 Z1698 65) 101),Z2547,Z3519⟩⟩,⟨⟨⟨Z153,Z3763,Z153,Z153⟩,Z1067,(R u101 Z1937 101),(R u56 Z2767 56)⟩,⟨⟨(R u65 Z430 65),Z3920,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1219,(R u43 Z2225 43),(R u92 Z3097 92)⟩,⟨⟨Z699,(R Z4062 u60 60),Z699,Z699⟩,Z1542,Z2377,Z3333⟩,⟨⟨(R u26 Z878 26),(R Z4165 u60 60),(R u26 Z878 26),(R u26 Z878 26)⟩,Z1750,Z2580,Z3577⟩⟩,⟨⟨⟨Z267,Z3806,Z267,Z267⟩,Z1115,(R u56 Z2023 56),(R Z2805 u120 120)⟩,⟨⟨(R u26 Z460 26),Z3965,(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R (R u27 (R (R Z1364 u11 11) u25 25) 27) u28 28) u59 59),(R u37 Z2278 37),Z3158⟩,⟨⟨(R u71 Z745 71),Z4082,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u63 (R u27 Z1566 27) 63),Z2444,Z3386⟩,⟨(R Z915 u90 90),Z1818,Z2642,Z3616⟩⟩⟩,⟨⟨⟨⟨Z35,Z3666,Z35,Z35⟩,Z974,Z1870,Z2682⟩,⟨⟨(R u71 Z332 71),Z3876,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1161 71),(R u121 Z2109 121),(R u56 Z2882 56)⟩,⟨⟨(R Z620 u5 5),Z3990,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1499,Z2342,(R Z3209 u122 122)⟩,⟨⟨Z799,(R Z4111 u60 60),Z799,Z799⟩,(R u92 Z1645 92),(R u57 Z2490 57),Z3463⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1028,(R u37 Z1908 37),(R u101 Z2734 101)⟩,⟨⟨(R u71 Z367 71),Z3902,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u56 Z1195 56),(R Z2164 u122 122),(R u121 Z2943 121)⟩,⟨⟨Z674,(R Z4014 u60 60),Z674,Z674⟩,(R u26 Z1518 26),Z2365,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R u65 Z853 65),Z4135,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1723,Z2554,Z3531⟩⟩,⟨⟨⟨Z157,Z3778,Z157,Z157⟩,Z1077,(R u101 Z1941 101),Z2772⟩,⟨⟨(R u26 (R u12 Z443 12) 26),Z3926,(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,(R Z1233 u120 120),(R u43 (R u12 Z2232 12) 43),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z703,Z4067,Z703,Z703⟩,(R Z1549 u90 90),(R u63 Z2385 63),Z3337⟩,⟨(R u26 Z882 26),Z1755,(R Z2589 u122 122),Z3591⟩⟩,⟨⟨⟨Z287,Z3828,Z287,Z287⟩,Z1123,(R u56 Z2030 56),(R u56 Z2810 56)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z3969,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u92 Z1438 92),Z2299,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z758,Z4089,Z758,Z758⟩,(R u63 (R u27 Z1572 27) 63),(R Z2458 u64 64),Z3397⟩,⟨(R u27 Z922 27),Z1828,Z2646,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3645,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z940,Z1843,(R u56 Z2653 56)⟩,⟨⟨(R Z296 u69 69),Z3835,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,(R Z2058 u120 120),Z2845⟩,⟨⟨(R (R u12 (R Z567 u11 11) 12) u28 28),Z3975,(R (R u12 (R Z567 u11 11) 12) u28 28),(R (R u12 (R Z567 u11 11) 12) u28 28)⟩,(R Z1469 u25 25),(R u101 Z2317 101),Z3188⟩,⟨⟨(R u12 Z769 12),Z4094,(R u12 Z769 12),(R u12 Z769 12)⟩,Z1609,Z2475,Z3433⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z994 u28 28),(R u101 Z1891 101),Z2693⟩,⟨⟨(R u7 Z339 7),Z3881,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1171 71),(R Z2138 u58 58),(R u57 Z2924 57)⟩,⟨⟨Z631,Z3997,Z631,Z631⟩,(R u26 Z1505 26),Z2348,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z811,Z4119,Z811,Z811⟩,Z1656,(R u121 Z2516 121),Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3746,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1049 u5 5),(R u37 Z1914 37),(R u56 Z2754 56)⟩,⟨⟨Z387,Z3913,Z387,Z387⟩,(R u56 Z1200 56),(R (R u43 Z2191 43) u59 59),Z3083⟩,⟨⟨Z683,Z4053,Z683,Z683⟩,Z1529,Z2370,Z3321⟩,⟨⟨(R u26 Z866 26),(R Z4150 u60 60),(R u26 Z866 26),(R u26 Z866 26)⟩,Z1729,(R Z2565 u58 58),Z3566⟩⟩,⟨⟨⟨Z183,Z3786,Z183,Z183⟩,Z1101,(R u37 (R u7 Z1973 7) 37),Z2797⟩,⟨⟨(R u12 Z453 12),(R Z3933 u60 60),(R u12 Z453 12),(R u12 Z453 12)⟩,(R (R u26 (R Z1309 u25 25) 26) u28 28),Z2260,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u7 Z720 7),Z4073,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u63 Z1557 63),(R u43 Z2395 43),Z3359⟩,⟨Z902,Z1761,Z2606,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R u65 Z23 65),(R u65 Z23 65)⟩,Z956,Z1856,(R u56 Z2660 56)⟩,⟨⟨(R u71 Z320 71),Z3854,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1141 7),(R u57 (R u43 Z2067 43) 57),(R u56 Z2862 56)⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z3983,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,Z1489,Z2332,Z3198⟩,⟨⟨(R u12 Z775 12),Z4100,(R u12 Z775 12),(R u12 Z775 12)⟩,(R (R Z1631 u28 28) u64 64),Z2482,Z3439⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 Z1001 92),(R u101 Z1898 101),(R u37 Z2703 37)⟩,⟨⟨Z360,Z3885,Z360,Z360⟩,Z1177,(R Z2143 u58 58),(R u121 Z2936 121)⟩,⟨⟨Z641,Z4004,Z641,Z641⟩,Z1509,Z2353,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u1 Z827 1),Z4123,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2529 121),Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3760,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1058,(R u101 Z1934 101),(R u56 Z2764 56)⟩,⟨⟨(R u65 Z418 65),Z3917,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1209,(R (R u43 (R Z2196 u11 11) 43) u59 59),(R u92 Z3088 92)⟩,⟨⟨Z690,Z4058,Z690,Z690⟩,Z1536,Z2374,Z3327⟩,⟨⟨(R u26 Z875 26),Z4156,(R u26 Z875 26),(R u26 Z875 26)⟩,Z1735,Z2574,Z3572⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3792,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1106,(R u101 (R u71 Z1999 71) 101),(R Z2801 u120 120)⟩,⟨⟨(R u26 Z457 26),Z3960,(R u26 Z457 26),(R u26 Z457 26)⟩,(R (R u26 (R Z1313 u25 25) 26) u58 58),(R (R Z2271 u76 76) u107 107),(R u121 Z3138 121)⟩,⟨⟨(R u71 Z736 71),Z4079,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u63 Z1563 63),Z2435,Z3382⟩,⟨(R Z911 u90 90),Z1788,(R Z2618 u59 59),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z969 u91 91),Z1867,Z2676⟩,⟨⟨(R u71 Z328 71),Z3873,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1148 7),(R u57 (R u43 Z2080 43) 57),(R u56 Z2875 56)⟩,⟨⟨Z609,Z3987,Z609,Z609⟩,Z1496,Z2339,(R Z3205 u122 122)⟩,⟨⟨Z787,Z4107,Z787,Z787⟩,(R u92 Z1639 92),Z2486,Z3449⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1019,Z1905,Z2722⟩,⟨⟨(R u71 Z364 71),Z3899,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u56 Z1191 56),Z2152,(R u121 Z2940 121)⟩,⟨⟨Z652,Z4010,Z652,Z652⟩,Z1514,Z2359,Z3309⟩,⟨⟨(R u65 Z847 65),Z4129,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u101 (R u65 Z1703 65) 101),Z2548,Z3521⟩⟩,⟨⟨⟨Z154,Z3764,Z154,Z154⟩,(R Z1072 u69 69),(R u101 Z1938 101),(R u56 Z2768 56)⟩,⟨⟨Z436,Z3921,Z436,Z436⟩,Z1220,(R u43 (R u12 Z2227 12) 43),(R u92 Z3098 92)⟩,⟨⟨Z700,Z4063,Z700,Z700⟩,Z1546,Z2379,Z3334⟩,⟨(R u26 Z879 26),Z1752,Z2583,Z3578⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3823,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1119,(R u56 Z2025 56),Z2806⟩,⟨⟨Z473,Z3966,Z473,Z473⟩,(R (R (R u27 (R (R Z1365 u11 11) u25 25) 27) u28 28) u59 59),(R u37 Z2281 37),Z3168⟩,⟨⟨(R u71 Z746 71),Z4084,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u63 Z1568 63),Z2446,Z3388⟩,⟨(R Z916 u90 90),Z1819,Z2643,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3668,(R u1 Z36 1),(R u1 Z36 1)⟩,Z976,(R u37 Z1873 37),Z2683⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3877,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1163 71),(R Z2112 u107 107),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z621 u5 5),Z3992,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1500,Z2343,(R Z3210 u122 122)⟩,⟨⟨Z800,Z4112,Z800,Z800⟩,(R u92 Z1649 92),(R u57 Z2493 57),Z3469⟩⟩,⟨⟨⟨Z87,Z3722,Z87,Z87⟩,Z1032,(R u37 Z1910 37),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z368 71),Z3907,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1196,(R Z2166 u122 122),(R u121 Z2944 121)⟩,⟨⟨Z678,Z4015,Z678,Z678⟩,(R u26 Z1519 26),Z2366,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z4137 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1724,Z2557,Z3545⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3780,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1078,Z1957,Z2784⟩,⟨⟨(R u12 Z444 12),Z3927,(R u12 Z444 12),(R u12 Z444 12)⟩,(R u121 Z1279 121),Z2234,(R u57 Z3110 57)⟩,⟨⟨Z704,Z4068,Z704,Z704⟩,(R Z1552 u90 90),(R u63 (R u43 Z2388 43) 63),Z3339⟩,⟨(R u26 Z884 26),Z1756,(R Z2591 u122 122),Z3593⟩⟩,⟨⟨⟨Z290,Z3829,Z290,Z290⟩,Z1124,(R u56 Z2031 56),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z3970,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u92 (R (R (R Z1441 u76 76) u90 90) u91 91) 92),(R u101 Z2304 101),(R Z3183 u58 58)⟩,⟨⟨(R u12 Z759 12),Z4090,(R u12 Z759 12),(R u12 Z759 12)⟩,Z1581,(R Z2460 u64 64),Z3401⟩,⟨Z924,Z1839,Z2647,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R u65 Z19 65),(R u65 Z19 65)⟩,Z944,Z1844,(R u56 Z2654 56)⟩,⟨⟨(R u7 Z314 7),Z3837,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1135 7),(R Z2060 u120 120),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨(R (R u12 (R Z569 u11 11) 12) u28 28),(R Z3977 u60 60),(R (R u12 (R Z569 u11 11) 12) u28 28),(R (R u12 (R Z569 u11 11) 12) u28 28)⟩,(R Z1470 u25 25),Z2325,Z3192⟩,⟨⟨(R u12 Z770 12),(R Z4097 u60 60),(R u12 Z770 12),(R u12 Z770 12)⟩,(R (R Z1628 u28 28) u64 64),Z2478,Z3434⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z995 u28 28),(R u101 Z1892 101),(R Z2696 u120 120)⟩,⟨⟨(R u7 Z340 7),Z3882,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1172 71),(R Z2140 u58 58),(R u57 Z2926 57)⟩,⟨⟨Z632,Z4001,Z632,Z632⟩,(R u26 Z1506 26),Z2349,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u1 Z814 1),Z4120,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1659,(R u121 Z2519 121),Z3508⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1051,Z1931,(R u56 Z2755 56)⟩,⟨⟨(R u1 Z392 1),Z3914,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u56 Z1201 56),(R (R u43 (R Z2193 u11 11) 43) u59 59),Z3084⟩,⟨⟨Z684,Z4054,Z684,Z684⟩,Z1530,Z2371,Z3322⟩,⟨⟨Z868,Z4151,Z868,Z868⟩,Z1731,(R Z2566 u58 58),Z3568⟩⟩,⟨⟨⟨Z186,Z3787,Z186,Z186⟩,Z1102,(R u37 (R u7 Z1974 7) 37),Z2798⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R Z3934 u60 60),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),Z2261,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u7 Z725 7),Z4074,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u27 Z1558 27),(R u63 (R u43 Z2401 43) 63),Z3372⟩,⟨Z903,Z1763,Z2613,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z964 u91 91),Z1861,Z2663⟩,⟨⟨(R u71 Z321 71),Z3861,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1143 7),(R u57 Z2070 57),(R u56 Z2863 56)⟩,⟨⟨Z599,Z3984,Z599,Z599⟩,Z1493,Z2333,Z3199⟩,⟨⟨(R u12 Z776 12),Z4103,(R u12 Z776 12),(R u12 Z776 12)⟩,(R (R Z1632 u28 28) u64 64),Z2483,Z3443⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 Z1004 92),(R u101 Z1899 101),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z361 71),Z3886,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1182,Z2144,(R u121 Z2937 121)⟩,⟨⟨Z644,Z4005,Z644,Z644⟩,(R u26 Z1511 26),Z2354,Z3302⟩,⟨⟨(R u65 Z840 65),(R Z4126 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2532 121),Z3514⟩⟩,⟨⟨⟨Z141,Z3761,Z141,Z141⟩,Z1060,(R u101 Z1935 101),(R u56 Z2765 56)⟩,⟨⟨(R u65 Z421 65),Z3918,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1210,Z2223,Z3095⟩,⟨⟨Z695,Z4059,Z695,Z695⟩,Z1540,Z2375,Z3328⟩,⟨⟨Z876,(R Z4159 u60 60),Z876,Z876⟩,Z1737,Z2577,Z3574⟩⟩,⟨⟨⟨Z261,Z3801,Z261,Z261⟩,Z1109,(R u101 (R u71 Z2000 71) 101),(R Z2802 u120 120)⟩,⟨⟨Z458,Z3961,Z458,Z458⟩,(R (R (R u26 Z1314 26) u28 28) u58 58),(R (R Z2274 u76 76) u107 107),(R u121 Z3149 121)⟩,⟨⟨(R u71 Z739 71),Z4080,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u27 Z1564 27),Z2436,Z3384⟩,⟨(R Z912 u90 90),(R Z1813 u107 107),(R Z2619 u59 59),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3663,(R u65 Z33 65),(R u65 Z33 65)⟩,Z970,Z1868,Z2677⟩,⟨⟨(R u71 Z330 71),Z3874,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1149 7),(R u121 Z2096 121),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z612,Z3988,Z612,Z612⟩,Z1497,Z2340,(R Z3206 u122 122)⟩,⟨⟨Z788,Z4108,Z788,Z788⟩,Z1642,Z2487,Z3451⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,(R u37 Z1906 37),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z365 71),Z3900,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1193,Z2154,(R u121 Z2941 121)⟩,⟨⟨Z656,Z4011,Z656,Z656⟩,Z1515,Z2361,(R (R Z3311 u120 120) u127 127)⟩,⟨⟨(R u65 Z849 65),Z4133,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 (R u65 Z1704 65) 101),Z2551,Z3524⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3775,(R u12 Z155 12),(R u12 Z155 12)⟩,(R Z1075 u69 69),(R u101 Z1939 101),(R u56 Z2769 56)⟩,⟨⟨Z440,Z3922,Z440,Z440⟩,Z1222,(R u43 Z2228 43),(R Z3099 u122 122)⟩,⟨⟨Z701,Z4065,Z701,Z701⟩,(R Z1547 u90 90),Z2382,Z3335⟩,⟨Z880,Z1753,Z2586,Z3579⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3826,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1120,(R u56 Z2028 56),(R u56 Z2807 56)⟩,⟨⟨Z484,Z3967,Z484,Z484⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R u37 Z2285 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z751 71),Z4085,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u63 Z1569 63),Z2450,Z3390⟩,⟨Z917,Z1822,Z2644,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3670,(R u1 Z38 1),(R u1 Z38 1)⟩,Z980,(R u37 (R Z1888 u5 5) 37),Z2687⟩,⟨⟨Z334,Z3878,Z334,Z334⟩,(R u71 Z1165 71),Z2117,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z623 u5 5),Z3993,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u26 Z1501 26),Z2344,(R u63 Z3226 63)⟩,⟨⟨Z804,Z4114,Z804,Z804⟩,(R u92 Z1650 92),(R u57 Z2497 57),Z3470⟩⟩,⟨⟨⟨Z88,Z3724,Z88,Z88⟩,Z1038,(R u37 Z1911 37),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z369 71),Z3908,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u56 Z1197 56),(R Z2167 u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z679,Z4050,Z679,Z679⟩,Z1520,Z2367,Z3317⟩,⟨⟨Z859,Z4138,Z859,Z859⟩,Z1726,Z2560,Z3546⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3782,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1080,Z1958,Z2786⟩,⟨⟨(R u26 Z446 26),Z3928,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u121 Z1280 121),(R u12 Z2236 12),(R u57 Z3111 57)⟩,⟨⟨Z705,Z4069,Z705,Z705⟩,Z1553,(R u43 Z2389 43),Z3341⟩,⟨Z891,Z1757,(R Z2592 u122 122),Z3594⟩⟩,⟨⟨⟨Z293,Z3830,Z293,Z293⟩,Z1125,Z2033,(R u56 Z2813 56)⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z3971,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u92 (R (R (R Z1444 u76 76) u90 90) u91 91) 92),(R u101 Z2307 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u12 Z764 12),Z4091,(R u12 Z764 12),(R u12 Z764 12)⟩,Z1582,(R Z2461 u64 64),Z3403⟩,⟨(R u27 Z926 27),Z1840,(R u56 Z2648 56),Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3652,(R u65 Z21 65),(R u65 Z21 65)⟩,Z947,Z1850,Z2657⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3840,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1137 7),(R Z2061 u120 120),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R (R u12 (R Z570 u11 11) 12) u28 28),Z3978,(R (R u12 (R Z570 u11 11) 12) u28 28),(R (R u12 (R Z570 u11 11) 12) u28 28)⟩,(R Z1473 u25 25),Z2329,Z3193⟩,⟨⟨(R u12 Z771 12),(R Z4098 u60 60),(R u12 Z771 12),(R u12 Z771 12)⟩,(R (R Z1629 u28 28) u64 64),Z2480,Z3436⟩⟩,⟨⟨⟨Z61,Z3707,Z61,Z61⟩,(R Z996 u28 28),(R u101 Z1895 101),(R Z2698 u120 120)⟩,⟨⟨(R u7 Z341 7),Z3883,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1174 71),(R Z2141 u58 58),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨Z635,Z4002,Z635,Z635⟩,(R u26 Z1507 26),Z2351,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u1 Z817 1),Z4121,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2523 121),Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3758,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1054,(R u101 Z1932 101),Z2760⟩,⟨⟨(R (R Z410 u11 11) u25 25),Z3915,(R (R Z410 u11 11) u25 25),(R (R Z410 u11 11) u25 25)⟩,(R u56 Z1202 56),(R (R u43 (R Z2194 u11 11) 43) u59 59),(R u92 Z3085 92)⟩,⟨⟨Z685,Z4055,Z685,Z685⟩,Z1534,Z2372,Z3324⟩,⟨⟨(R u26 Z869 26),Z4153,(R u26 Z869 26),(R u26 Z869 26)⟩,Z1732,(R Z2567 u58 58),Z3569⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3789,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1103,(R u101 (R u71 Z1988 71) 101),Z2799⟩,⟨⟨(R u12 Z455 12),Z3935,(R u12 Z455 12),(R u12 Z455 12)⟩,(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),Z2263,(R u121 Z3136 121)⟩,⟨⟨(R Z728 u11 11),(R Z4076 u60 60),(R Z728 u11 11),(R Z728 u11 11)⟩,(R u63 (R u27 Z1560 27) 63),(R (R Z2433 u107 107) u127 127),Z3373⟩,⟨Z906,Z1765,(R Z2615 u59 59),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3658,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z967 u91 91),Z1865,(R u56 Z2666 56)⟩,⟨⟨(R u71 Z322 71),Z3866,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1145 7),(R u57 Z2074 57),(R u56 Z2866 56)⟩,⟨⟨Z602,Z3985,Z602,Z602⟩,Z1494,Z2335,Z3200⟩,⟨⟨(R u12 Z777 12),Z4104,(R u12 Z777 12),(R u12 Z777 12)⟩,(R u92 Z1637 92),Z2484,Z3445⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u92 Z1010 92),(R u101 Z1901 101),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z362 71),Z3897,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u56 Z1186 56),Z2145,(R u121 Z2938 121)⟩,⟨⟨(R Z647 u69 69),Z4007,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u26 Z1512 26),Z2356,Z3303⟩,⟨⟨(R u65 Z843 65),(R Z4127 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u101 (R u65 Z1692 65) 101),Z2541,Z3515⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3762,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1064,(R u101 Z1936 101),(R u56 Z2766 56)⟩,⟨⟨(R u65 Z422 65),Z3919,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1213,(R u43 Z2224 43),(R u92 Z3096 92)⟩,⟨⟨Z696,Z4060,Z696,Z696⟩,Z1541,Z2376,Z3331⟩,⟨⟨Z877,Z4160,Z877,Z877⟩,Z1749,Z2579,Z3575⟩⟩,⟨⟨⟨Z264,Z3803,Z264,Z264⟩,Z1112,Z2011,(R Z2803 u120 120)⟩,⟨⟨(R u26 Z459 26),Z3964,(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z2276,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z740 71),Z4081,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u27 Z1565 27),Z2439,Z3385⟩,⟨(R Z914 u90 90),(R Z1817 u107 107),Z2641,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3665,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z973,Z1869,Z2681⟩,⟨⟨(R u71 Z331 71),Z3875,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1158 71),(R u121 Z2100 121),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z618,Z3989,Z618,Z618⟩,Z1498,Z2341,(R Z3207 u122 122)⟩,⟨⟨Z798,Z4109,Z798,Z798⟩,(R u92 Z1644 92),Z2488,Z3456⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1025,(R u37 Z1907 37),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z366 71),Z3901,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1194,Z2156,(R u121 Z2942 121)⟩,⟨⟨Z667,Z4012,Z667,Z667⟩,(R u26 Z1517 26),Z2362,(R (R Z3312 u120 120) u127 127)⟩,⟨⟨(R u65 Z851 65),Z4134,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1712,Z2553,Z3530⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3776,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1076,(R u101 Z1940 101),Z2771⟩,⟨⟨(R u12 Z441 12),Z3925,(R u12 Z441 12),(R u12 Z441 12)⟩,Z1225,(R u43 (R u12 Z2230 12) 43),Z3105⟩,⟨⟨Z702,Z4066,Z702,Z702⟩,(R Z1548 u90 90),(R u43 Z2383 43),Z3336⟩,⟨(R u26 Z881 26),Z1754,(R Z2588 u122 122),Z3589⟩⟩,⟨⟨⟨Z285,Z3827,Z285,Z285⟩,Z1121,Z2029,(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z3968,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R (R u27 (R (R Z1367 u11 11) u25 25) 27) u59 59),(R u37 Z2291 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z754,Z4086,Z754,Z754⟩,(R u63 (R u27 Z1571 27) 63),(R Z2456 u64 64),Z3394⟩,⟨(R u27 Z919 27),Z1825,Z2645,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3674,(R u1 Z39 1),(R u1 Z39 1)⟩,Z986,(R u101 Z1889 101),Z2688⟩,⟨⟨(R u7 Z335 7),Z3879,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1167 71),Z2122,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R Z625 u5 5),Z3994,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1502,Z2345,(R u63 Z3227 63)⟩,⟨⟨(R Z805 u76 76),Z4115,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u92 Z1651 92),(R u57 Z2499 57),Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3741,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1044 u5 5),(R u37 Z1912 37),Z2748⟩,⟨⟨(R u71 Z370 71),Z3909,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u56 Z1198 56),(R Z2168 u122 122),(R u121 Z3027 121)⟩,⟨⟨Z680,Z4051,Z680,Z680⟩,Z1524,Z2368,Z3318⟩,⟨⟨Z864,Z4147,Z864,Z864⟩,Z1727,(R Z2562 u58 58),Z3563⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3783,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1089,(R u37 (R u7 Z1962 7) 37),Z2788⟩,⟨⟨(R u12 Z451 12),Z3929,(R u12 Z451 12),(R u12 Z451 12)⟩,(R (R Z1282 u90 90) u91 91),(R u12 Z2238 12),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z713 7),Z4070,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u27 Z1554 27),(R u63 Z2392 63),Z3351⟩,⟨Z894,Z1758,(R Z2593 u122 122),Z3596⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3832,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1126,Z2048,(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z3973,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,(R u92 (R (R Z1445 u76 76) u91 91) 92),(R u101 Z2310 101),Z3186⟩,⟨⟨(R u12 Z765 12),Z4092,(R u12 Z765 12),(R u12 Z765 12)⟩,(R (R Z1604 u91 91) u127 127),Z2467,Z3408⟩,⟨(R u27 Z932 27),Z1841,Z2650,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
