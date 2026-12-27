import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2217039 : Store4 := (node (node (node (node (node (lf 141841429217284) (lf 141302345441489) (lf 141841429217284) (lf 141841429217284)) (node (lf 981871590655615122) (lf 132507192107185) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16040452267) (lf 1491100) (lf 16040452267) (lf 16040452267)) (node (lf 1053962173398220994) (lf 117661166649416) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 1122439) (lf 127558852591782) (lf 1122439) (lf 1122439)) (node (lf 1297089471455674384) (lf 17181958382) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12349530262) (lf 139649252048936) (lf 12349530262) (lf 12349530262)) (node (lf 132506252353737) (lf 14362001492) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 1695889) (lf 132506789159081) (lf 1695889) (lf 1695889)) (node (lf 1368103) (lf 3252619) (lf 1368103) (lf 1368103)) (node (lf 140750441808032) (lf 1523796) (lf 140750441808032) (lf 140750441808032)) (node (lf 119311441666201) (lf 17046683768) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 118209782161559) (lf 1957999) (lf 118209782161559) (lf 118209782161559)) (node (lf 6789194545579406164104) (lf 1572871) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8486466157489704943750) (lf 16107700336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1008927827197264028))) (node (node (node (lf 1204359) (lf 9445746397715736690848) (lf 1204359) (lf 1204359)) (node (lf 990878240020267148) (lf 132507057660081) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7583703081) (lf 15436316774) (lf 7583703081) (lf 7583703081)) (node (lf 15906480269) (lf 1695828) (lf 15906480269) (lf 15906480269))) (node (node (lf 22541666164741) (lf 8121032807) (lf 22541666164741) (lf 22541666164741)) (node (lf 123708011454623) (lf 17249067249) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288719529) (lf 13423263816) (lf 106115288719529) (lf 106115288719529)) (node (lf 8855446076609906966672) (lf 983124) (lf 8855446076609906966672) (lf 8855446076609906966672))) (node (node (lf 3288473609) (lf 60480388161578) (lf 3288473609) (lf 3288473609)) (node (lf 100617059377319) (lf 3178785) (lf 100617059377319) (lf 100617059377319)) (node (lf 1614019) (lf 16107651184) (lf 1614019) (lf 1614019)) (lf 119311374549144)) (node (node (lf 1677901832) (lf 140203907735787) (lf 1677901832) (lf 1677901832)) (node (lf 1400875) (lf 1105999) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 1597519) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140202833862875))) (node (node (node (lf 873787397950718084) (lf 852036) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4228112407) (lf 9445818464107209818288) (lf 4228112407) (lf 4228112407)) (node (lf 106114751733905) (lf 13087604776) (lf 106114751733905) (lf 106114751733905)) (node (lf 778319) (lf 15435874383) (lf 778319) (lf 778319))) (node (node (lf 110512261177481) (lf 7584161833) (lf 110512261177481) (lf 110512261177481)) (node (lf 123705863938193) (lf 141304358772929) (lf 123705863938193) (lf 123705863938193)) (node (lf 101717040758936) (lf 15033876576) (lf 101717040758936) (lf 101717040758936)) (node (lf 6308945990) (lf 126458870415456) (lf 6308945990) (lf 6308945990))) (node (node (lf 7674638256168252833928) (lf 1941613) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1384489) (lf 3350935) (lf 1384489) (lf 1384489)) (node (lf 5704818693) (lf 1597632) (lf 5704818693) (lf 5704818693)) (lf 53332555817045)) (node (node (lf 6789122479188201341064) (lf 140203773485287) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 128655344099490) (lf 15435874311) (lf 128655344099490) (lf 128655344099490)) (node (lf 1679555) (lf 15435874371) (lf 1679555) (lf 1679555)) (lf 140202699612319))) (node (node (node (lf 11074183301) (lf 57181517430822) (lf 11074183301) (lf 11074183301)) (node (lf 14966595743) (lf 8523726942) (lf 14966595743) (lf 14966595743)) (node (lf 1080961229026295952) (lf 123156577386536) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1827023) (lf 983119) (lf 1827023) (lf 1827023))) (node (node (lf 112160656171140) (lf 66528037642281) (lf 112160656171140) (lf 112160656171140)) (node (lf 123708011454609) (lf 141303419248833) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197695649) (lf 17047142526) (lf 141300197695649) (lf 141300197695649)) (node (lf 118761685827734) (lf 131956831289446) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 1237015) (lf 893005) (lf 1237015) (lf 1237015)) (node (lf 97318121824421) (lf 3187075) (lf 97318121824421) (lf 97318121824421)) (node (lf 56630687899719) (lf 1572948) (lf 56630687899719) (lf 56630687899719)) (lf 14832853149)) (node (node (lf 102815008792731) (lf 508967238281003088) (lf 102815008792731) (lf 102815008792731)) (node (lf 11879702699) (lf 17046757502) (lf 11879702699) (lf 11879702699)) (node (lf 1925327) (lf 17047249022) (lf 1925327) (lf 1925327)) (lf 53332622934096)))) (node (node (node (node (lf 1204357) (lf 9445746397716005191888) (lf 1204357) (lf 1204357)) (node (lf 121506840682651) (lf 132507191877809) (lf 121506840682651) (lf 121506840682651)) (node (lf 1071953480082866342) (lf 1573020) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14832771277) (lf 13422755912) (lf 14832771277) (lf 14832771277))) (node (node (lf 1237127) (lf 130857387475110) (lf 1237127) (lf 1237127)) (node (lf 106113677910173) (lf 17181958366) (lf 106113677910173) (lf 106113677910173)) (node (lf 101167352037526) (lf 1523894) (lf 101167352037526) (lf 101167352037526)) (node (lf 123709085524113) (lf 15033172052) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 1695903) (lf 131957033582792) (lf 1695903) (lf 1695903)) (node (lf 1324114368627269638) (lf 3162383) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1153027619828400288) (lf 14362820694) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 123709622395033)) (node (node (lf 6715326495144419672198) (lf 69826572574823) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8560081976655523119240) (lf 1572999) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 468418346611163204) (lf 1572984) (lf 468418346611163204) (lf 468418346611163204)) (lf 1826911))) (node (node (node (lf 1335443) (lf 9445746396616225063072) (lf 1335443) (lf 1335443)) (node (lf 990879889489035404) (lf 9445818464107210014928) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106114751783081) (lf 16107405424) (lf 106114751783081) (lf 106114751783081)) (node (lf 1695823) (lf 14362001487) (lf 1695823) (lf 1695823))) (node (node (lf 22541666230281) (lf 7047274569) (lf 22541666230281) (lf 22541666230281)) (node (lf 106113677893785) (lf 17249067233) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288719513) (lf 1491023) (lf 106115288719513) (lf 106115288719513)) (node (lf 753749) (lf 17046683732) (lf 753749) (lf 753749))) (node (node (lf 10805715085) (lf 15906726059) (lf 10805715085) (lf 10805715085)) (node (lf 127005875314855) (lf 3244321) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630403) (lf 1523832) (lf 1630403) (lf 1630403)) (lf 14967087323)) (node (node (lf 119307817394327) (lf 140203907735783) (lf 119307817394327) (lf 119307817394327)) (node (lf 129205167055019) (lf 1106004) (lf 129205167055019) (lf 129205167055019)) (node (lf 8560262138234951729288) (lf 1597524) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 123710025195679))) (node (node (node (lf 13221568645) (lf 1892455) (lf 13221568645) (lf 13221568645)) (node (lf 6375596055) (lf 9445818464106941382832) (lf 6375596055) (lf 6375596055)) (node (lf 132504104607913) (lf 109962437656616) (lf 132504104607913) (lf 132504104607913)) (node (lf 909391) (lf 15436734566) (lf 909391) (lf 909391))) (node (node (lf 110512261243017) (lf 8121032777) (lf 110512261243017) (lf 110512261243017)) (node (lf 123708011454621) (lf 17248952545) (lf 123708011454621) (lf 123708011454621)) (node (lf 1532074) (lf 15436529766) (lf 1532074) (lf 1532074)) (node (lf 6308945942) (lf 131956428636256) (lf 6308945942) (lf 6308945942))) (node (node (lf 86321931657363) (lf 7584194667) (lf 86321931657363) (lf 86321931657363)) (node (lf 57177826205734) (lf 3244363) (lf 57177826205734) (lf 57177826205734)) (node (lf 112713432342661) (lf 13423345736) (lf 112713432342661) (lf 112713432342661)) (lf 53332555767885)) (node (node (lf 7969822190145161576596) (lf 140203773452463) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7449485359) (lf 15436144742) (lf 7449485359) (lf 7449485359)) (node (lf 1794253) (lf 15436636262) (lf 1794253) (lf 1794253)) (lf 8265145767599913156766))) (node (node (node (lf 13221798021) (lf 131407143297191) (lf 13221798021) (lf 13221798021)) (node (lf 10671579287) (lf 8523726910) (lf 10671579287) (lf 10671579287)) (node (lf 101717107859607) (lf 126455112319016) (lf 101717107859607) (lf 101717107859607)) (node (lf 1958095) (lf 1695864) (lf 1958095) (lf 1958095))) (node (node (lf 9961593105864873607174) (lf 132506789404873) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11208532131) (lf 1157564758318907584) (lf 11208532131) (lf 11208532131)) (node (lf 106115221553312) (lf 1573050) (lf 106115221553312) (lf 106115221553312)) (node (lf 122060220711062) (lf 15436021862) (lf 122060220711062) (lf 122060220711062))) (node (node (lf 100615582834835) (lf 16175177963) (lf 100615582834835) (lf 100615582834835)) (node (lf 128104447402149) (lf 3219847) (lf 128104447402149) (lf 128104447402149)) (node (lf 127008023060679) (lf 14362869846) (lf 127008023060679) (lf 127008023060679)) (lf 15101305037)) (node (node (lf 120409073885339) (lf 508967238281003056) (lf 120409073885339) (lf 120409073885339)) (node (lf 11879702695) (lf 13892780056) (lf 11879702695) (lf 11879702695)) (node (lf 1794243) (lf 13422420040) (lf 1794243) (lf 1794243)) (lf 53332622835744)))) (node (node (node (node (lf 1335429) (lf 9445746397716005191840) (lf 1335429) (lf 1335429)) (node (lf 990879889489084564) (lf 132507057856721) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1450033) (lf 1278031) (lf 1450033) (lf 1450033)) (node (lf 14832738501) (lf 139651399532616) (lf 14832738501) (lf 14832738501))) (node (node (lf 1368199) (lf 1908841) (lf 1368199) (lf 1368199)) (node (lf 123705863954589) (lf 140754603065566) (lf 123705863954589) (lf 123705863954589)) (node (lf 101167352037526) (lf 1573046) (lf 101167352037526) (lf 101167352037526)) (node (lf 132505178546321) (lf 15435874388) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 1695919) (lf 128108541313192) (lf 1695919) (lf 1695919)) (node (lf 100616656707747) (lf 3211535) (lf 100616656707747) (lf 100616656707747)) (node (lf 1153027619828400288) (lf 15033909344) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 123159866687688)) (node (node (lf 7895918115861830975622) (lf 110621361574202983892762670) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8560118009301034123400) (lf 13422878792) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769540) (lf 17047224446) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 69825498701911))) (node (node (node (lf 1597587) (lf 7248609348) (lf 1597587) (lf 1597587)) (node (lf 4228128799) (lf 9445818464107210014896) (lf 4228128799) (lf 4228128799)) (node (lf 132503030849705) (lf 1278072) (lf 132503030849705) (lf 132503030849705)) (node (lf 663631) (lf 15033172047) (lf 663631) (lf 663631))) (node (node (lf 92918464454789) (lf 7047274537) (lf 92918464454789) (lf 92918464454789)) (node (lf 123705863938201) (lf 17249067201) (lf 123705863938201) (lf 123705863938201)) (node (lf 101717107875993) (lf 1695926) (lf 101717107875993) (lf 101717107875993)) (node (lf 696388) (lf 131955757547606) (lf 696388) (lf 696388))) (node (node (lf 10805715081) (lf 16040943787) (lf 10805715081) (lf 10805715081)) (node (lf 127005875364007) (lf 3326247) (lf 127005875364007) (lf 127005875364007)) (node (lf 5704851525) (lf 17047175294) (lf 5704851525) (lf 5704851525)) (lf 14967070875)) (node (node (lf 119309428007061) (lf 132507192058031) (lf 119309428007061) (lf 119309428007061)) (node (lf 102266259726498) (lf 14362402902) (lf 102266259726498) (lf 102266259726498)) (node (lf 8560262142083443769480) (lf 14362894422) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140202833862871))) (node (node (node (lf 10000375941) (lf 60480119693382) (lf 10000375941) (lf 10000375941)) (node (lf 10805829787) (lf 9445818463007429755056) (lf 10805829787) (lf 10805829787)) (node (lf 132503030800529) (lf 11274936360) (lf 132503030800529) (lf 132503030800529)) (node (lf 1712335) (lf 16107044943) (lf 1712335) (lf 1712335))) (node (node (lf 6198790635083801870468) (lf 8121032745) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 106113677861009) (lf 17248952513) (lf 106113677861009) (lf 106113677861009)) (node (lf 1532058) (lf 16107618416) (lf 1532058) (lf 1532058)) (node (lf 5839044630) (lf 15033368672) (lf 5839044630) (lf 5839044630))) (node (node (lf 86321931657349) (lf 893035) (lf 86321931657349) (lf 86321931657349)) (node (lf 57177356419080) (lf 3285391) (lf 57177356419080) (lf 57177356419080)) (node (lf 112163408068740) (lf 1572943) (lf 112163408068740) (lf 112163408068740)) (lf 15101305051)) (node (node (lf 7969822190145161576584) (lf 9372026984762366017742) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228243495) (lf 16107044871) (lf 4228243495) (lf 4228243495)) (node (lf 1925325) (lf 16107044931) (lf 1925325) (lf 1925325)) (lf 9371950412022486253726))) (node (node (node (lf 319495) (lf 130857454854342) (lf 319495) (lf 319495)) (node (lf 1318945) (lf 8523595838) (lf 1318945) (lf 1318945)) (node (lf 101167352037526) (lf 131952670539816) (lf 101167352037526) (lf 101167352037526)) (node (lf 132505178579145) (lf 17046683727) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 1302673) (lf 132506789404841) (lf 1302673) (lf 1302673)) (node (lf 11476983971) (lf 3195139) (lf 11476983971) (lf 11476983971)) (node (lf 140750441873584) (lf 1523791) (lf 140750441873584) (lf 140750441873584)) (node (lf 123709622509769) (lf 16107110512) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 118207768879251) (lf 16175177933) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716168335497) (lf 11275395112) (lf 101716168335497) (lf 101716168335497)) (node (lf 7896134315035445444742) (lf 15033958496) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15101304989)) (node (node (lf 120409073901723) (lf 508967238012370992) (lf 120409073901723) (lf 120409073901723)) (node (lf 16040468655) (lf 123155503644696) (lf 16040468655) (lf 16040468655)) (node (lf 1925315) (lf 13893173320) (lf 1925315) (lf 1925315)) (lf 123710025212121)))) (node (node (node (node (lf 1597573) (lf 9445746397716005126304) (lf 1597573) (lf 1597573)) (node (lf 990879889489084556) (lf 132507057856689) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 62125695688745) (lf 1278036) (lf 62125695688745) (lf 62125695688745)) (node (lf 15906480325) (lf 688207) (lf 15906480325) (lf 15906480325))) (node (node (lf 1630343) (lf 7584161895) (lf 1630343) (lf 1630343)) (node (lf 106113677910169) (lf 17114710238) (lf 106113677910169) (lf 106113677910169)) (node (lf 12282282134) (lf 1597622) (lf 12282282134) (lf 12282282134)) (node (lf 132506252353681) (lf 16107044948) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 927837191354318982) (lf 1925227) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 127004935774371) (lf 3260687) (lf 127004935774371) (lf 127004935774371)) (node (lf 565315) (lf 15436562534) (lf 565315) (lf 565315)) (lf 123159866687640)) (node (node (lf 2147688470) (lf 132507192090855) (lf 2147688470) (lf 2147688470)) (node (lf 8560118009301034107016) (lf 1695751) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7969930299079227113608) (lf 13423370312) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 123710025195735))) (node (node (node (lf 1597603) (lf 884840) (lf 1597603) (lf 1597603)) (node (lf 6375612447) (lf 8892402629997261095088) (lf 6375612447) (lf 6375612447)) (node (lf 132504104607919) (lf 12886278184) (lf 132504104607919) (lf 132504104607919)) (node (lf 647239) (lf 15034081376) (lf 647239) (lf 647239))) (node (node (lf 92919001391241) (lf 8121098345) (lf 92919001391241) (lf 92919001391241)) (node (lf 106113677893777) (lf 141304358904001) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115288604825) (lf 1491028) (lf 106115288604825) (lf 106115288604825)) (node (lf 6174711876) (lf 14362280022) (lf 6174711876) (lf 6174711876))) (node (node (lf 11879587985) (lf 130857723322538) (lf 11879587985) (lf 11879587985)) (node (lf 6715398561535624495238) (lf 3277119) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5704884293) (lf 1572931) (lf 5704884293) (lf 5704884293)) (lf 1810525)) (node (node (lf 119309428007049) (lf 140203907735727) (lf 119309428007049) (lf 119309428007049)) (node (lf 128654538793122) (lf 15033171975) (lf 128654538793122) (lf 128654538793122)) (node (lf 12175328519692063703106) (lf 15033172035) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 140202833862815))) (node (node (node (lf 11074117765) (lf 60480119693350) (lf 11074117765) (lf 11074117765)) (node (lf 10805829783) (lf 17181802716) (lf 10805829783) (lf 10805829783)) (node (lf 132504104607889) (lf 13892911144) (lf 132504104607889) (lf 132504104607889)) (node (lf 1695943) (lf 16107823216) (lf 1695943) (lf 1695943))) (node (node (lf 112159850864772) (lf 7047028777) (lf 112159850864772) (lf 112159850864772)) (node (lf 123708011454617) (lf 17248821441) (lf 123708011454617) (lf 123708011454617)) (node (lf 174826577051678) (lf 1491064) (lf 174826577051678) (lf 174826577051678)) (node (lf 122060287959238) (lf 139653010145376) (lf 122060287959238) (lf 122060287959238))) (node (node (lf 83572884127876) (lf 925805) (lf 83572884127876) (lf 83572884127876)) (node (lf 57177826205704) (lf 3342703) (lf 57177826205704) (lf 57177826205704)) (node (lf 1630279) (lf 1695936) (lf 1630279) (lf 1630279)) (lf 123709890977949)) (node (node (lf 7969822190145161560200) (lf 1974385) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 7449468967) (lf 1106040) (lf 7449468967) (lf 7449468967)) (node (lf 1794255) (lf 1597560) (lf 1794255) (lf 1794255)) (lf 1843297))) (node (node (node (lf 581639) (lf 130857454854310) (lf 581639) (lf 581639)) (node (lf 53328528793625) (lf 140754603065566) (lf 53328528793625) (lf 53328528793625)) (node (lf 12349530278) (lf 11275272232) (lf 12349530278) (lf 12349530278)) (node (lf 132506252353741) (lf 17047347326) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 1433745) (lf 128108608430249) (lf 1433745) (lf 1433745)) (node (lf 11074289796) (lf 3227907) (lf 11074289796) (lf 11074289796)) (node (lf 140750441873568) (lf 1695930) (lf 140750441873568) (lf 140750441873568)) (node (lf 123709622509721) (lf 139654083887216) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 100615985504407) (lf 131957302051020) (lf 100615985504407) (lf 100615985504407)) (node (lf 128104984289445) (lf 1491079) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486430125394151096454) (lf 15436611686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 14832738461)) (node (node (lf 120409073868947) (lf 132507192107217) (lf 120409073868947) (lf 120409073868947)) (node (lf 11745452199) (lf 11275567144) (lf 11745452199) (lf 11745452199)) (node (lf 1925339) (lf 13422461000) (lf 1925339) (lf 1925339)) (lf 123710025179297)))))
set_option maxRecDepth 524288 in
private def p2217039 : Prog := (q (q (ReplayFast.packedGroup 6 0xb0c187836106ba0b8c170834f06aa06ac0e981d1060606b419d8133026a0b04074807b021a05440a68159057e0d4c0b78241048e09541758249033a098414742c386ba0d64170834f06aa0d8c0d581d303a2100411a83e7057e09540b742bb8586073c13b836305760a5c128822f041d0b0e0d58358857b094420041af829e06ba153c25b05ed0a6e0a683c884fb01640904265844e0efa131c16f0497054415f423183be0fc20d9c1e50365088e0f281b0842f073c0d5419b819608f4110411d859e03d208cc11d0231066608b8294832f018413e418b816a029c023405583160c32029c05500a6004207ac12d023a03d208cc2ad023106561608046831707640ef8160813704a408e809a82f30034007800705c905de00782cc82b30d8412d83b6826f09740ce828a82330fbc150404180820daa04ac0410129026e020809a821b010408640078082001a006c0410019003e020800e81eb010413240ef80820f4a04fc0410579011e0208046809b08c41074045809a0082020c357065a0cbc0c5839f008204a4022839304c6027c0608216813f0104094811e808b0b4c020c041062d010e0ac81b080830cb419f8357065e034413b8177008a010c0208179032a06640cd824b073e04d4099811901de002c04082c3071e035c17d809f032e0a6c1c940d7825602ac09d409f865e0e6c11c810901a603d406b802b013e04da0cbc197033602f4111418b8332066c15340c5825a031209bc2e7031604da197c38906ae0cbc1cb82b505b70b6c0d5432f87f60e5c1cd822504a20df4128823b065d0df61be820d07110fee1cd8251065e065c0cd821c865f042c1c9432384a2042a161c2b701660774103424b855a0a92044c31d046a0ef2025c0850112012c01b4139864604d4161832f04960fec09c829687f70b0c16f832d01460f4c1fd424b80f6092c12e82ec880705340d64401846a083a161c32305be0cb415a82c287ff096c14b40eb81d604ca197c1cf065d092e1258132865f06ac19743f784b60bb213ec12b024101fe117827c8013002403f409b8252026a1e7c22b04190e7615783ce864f08ec1fb42ab873a0aaa0b0c39b064d009e013816082bf009c0af43f1873e001c1f841f5839607d21a8c22b06a10fc61cf800f001a0b7203fc00b000601fa1f1c1cf07c50576013815c87bb077c14b422784ae089a04dc121023e03241ee8111008e026c09a4187830e05521eec3f10275089e113820e842f089c10b40138026055204ac09507b90ff61cd825d04b60c9a1fdc2b50279049602f8124879b06ac0e783cc87f304b408f43cb85520f2a1f8c0af07e10fde13383d487eb099c10f43f3815e05021f8c0a3008d0fbe09f813d07de00d20dac15903690fbe04b812087db08c406943eb844e0b1a08ac0ff017a03ba086c115021903de12a820e81e703dc07980d287d3030408f43e782a208420fcc18d032207e217bc38905ed0f361d98296876f0bac12e836087670944107409f813e02460488066873b0ab415b83b685570aac1b241fb831a06440fd4379873a0ab41aa4377856e0ad41d9437386e60d94154836086e70ab415a83be811f0234047829c807700ec05042d1862e001c007800d05a10db6002805684a7094c107436983a206aa17bc00705ed0bae1ab82ea85db0cb40078007001a0bb214dc26305350d9e11b8351829a0842193c007064d0bae007800d000e0baa17bc00f05ed0c9e007800d00210c4611a831880030dbc1c682ef00010be603d813480fb01f409a407f80fe04d2016c02d00a101fe03f817a85ef0034162401185ee0042176c2df064d0bae1718350858b0bac16242e985da0db2172c2f306d10b7617c836685a30b7418842cd85ca0b420c0c2e90599052e013814a82c3065c0b0415d832e05720afc19702bd003e0078180800f001c0c0400d801a0602008c37700210c9e193801086a30d44008436d86da00421b4c37300210d9e1bc801086230c4400842d186ce0042166c369002105ee0bd80108297052c008417182e200420a4c149002109d616882cc84cb04b41e641a9845a083a085c229041d03f6094810a8187007406140cf8326099201ac19b01f90086010803480cb06540d4402380460192031c02300c5009601280ce849b066c13a41f5833207d20f9c19903e505860a5816082bb052c0ae415f8296057a080c10104990b1e1318216826f0b1c09b42d98046009409342c984de0a4208ec023004a0472161c14105820f4a01dc03b05860b6416442c7858e00ea0aac14902a9027604e8140879b048408f805f0799060e0c2818302c90dae088836a849b093407743e5806603921e2c129078908360a6820c85a7032c08f416f85a605ba1f1c14d035d0f8603083df825a048216ac11305290316062811e8247018409142cf816a04440978142858f0b1c16a82ce87bb013c02343db84b60a2a1ecc26704390436086804687af032c11043d582b608721e9c117021e011a07ec04f01fa011a1e8c15b03750f3e13782a081cf039405d80e6879b032402343cb84d60a821e4c22904210f1e0088149029605aa1e2c0c90239042e08580c901c90dae085804685b7073c14b42c586d60042155c2ab06b90b0603c8134857b02a405c80468003000401d82bd05b60b1215fc00105820afa0bec17d00210f0e11782290771) (q (ReplayFast.packedGroup 6 0x17e1a881b30709010e08280b7040500b6096807501b2032407a401b808602ec00d80a10589006e02180fd031601d4106801b0032005c038807300be01840208047004e00b416781ed038a06bc06d40bb80ea04b405d82cd01cd012609680488087010c12083a700a6083412b810a81b7089c1d3404386fe01d406d80df041a04b40918243074204741d580430299035e09682a3028607cc05b4049878a0122029c30d00ea0834070838301ae014c05d808f01f7089c1de40d7861a03841c1803300e2017c02080d680e304b41e2818b00e103860cb820d07be01640da83ae80eb03840648075025a017c02080f5831604ea03ac06b01c203240c5812d005e01d2039c18b025a025c07d807281c304b416980e080d701ac08880f480d701ac096813a8327077415141918346011a063c0c701a505be10081ff0342072200ac085002a021a0a6c14d016e050a086c0e90219045e1f18296821b043412d82db075502b60d080ad038607ea086c0e9021a045c0a883f0822f0be41a6410d83b208c2058c0b1008d02e60ea81d105ed010e0f28042815302a405c804681d7097415340e387fe0784075819481ab02cc0eb8200813b090404e40318062038a05ac1d503a20baa03fc07f02dd029e08280b480a3014408b407f814e01fa05ac1d1052d02760d0829480ff01fc05a837a80ff0d540c8819300fe0a641bc407f80fe0e5406a810d013a0c1407782c10679043611d81a1021a07f40fd80990172011c077818f84ce0a4a086c191031e06f4086418d838602dc0fd40d58476073c0fc81d10342075407c80d480ff0e6403f8315070e064c0c6823904f2023612882da80a304ac046403d807a0142047c241011d025e097809680bb070402e4203825204fa0fbc2af054903a615a80e8838b07dc0e241c783ee071a0f0c1f703c101960fb806483e707dc0f9400184120002100c207000107fe102800083fb080c00041fb8416000205cc0b9000102960528000815302a400041e783ce00020ebc1d7000107560ea8000816f02dc00041ef83fe00020dfc1bf000106f60de80008387070c00041a7834e00020f6c2010001068e0d180008343068400041eb83de00020f4c1eb000107760f4800083b707b4000419f833e00020e8c1db000102b60568000816302c4000418183ba00020b1c1fd0001053615c800082430acc000410785620002059c0b30001041615b800081f309141ed40e985520acc07440d5801e0034003818080ff0d541cc8193031a0354082811300fe0e5206ac0d5000203e41cc8193031a08bc12b827881f302741ca40d586aa0adc195802b0679034e0ad8220816b0e640c7818d046602d40b1409d83f60ad404e40b5829a0e1a053c3990452029a047c113011d029e0c7819304290286096805b0241025e05a81d0812b04a415d4093873a011a047c12f07c9023609e80a701dd01760ad805c80d3091c14f402b825200aa033c245049d018e11e82b50226096c122828c8093062c03a400180020d72014c22904d900060008029063100ee031809702810006198800102520d14015c133026a04fc09e80f9012900a600083b501a20c441e683a280030ed4124835d06ee000417e8239066204ac1f482d680030ed41ae82ab04920ddc19882ef06de0004060812700b2019c034802b00520afc165808f0141000601d823901a6012406a8107005200040468093053900ee034802b00ce08e4177838d01a6041c047803a85af0424069424986ba0ddc155831906620d74094811f04920aea169c12f059b0494020420d81960fe207dc05f008d013e09f80fb012e013c023406b841a01aa0cac20d03290866106821880a30834028418b841a062a020c20d008102561068094829308340a4417b841a05ea161c20d078d05f6106817c82e308340b84035841a00d2077c20d01dd011e1068046857b03ec0124139864a0c0409c8334835f09040d281ae854b09bc152409f87b2027a15dc2d3013d066e0cd809e851f0f4404f427587aa027a139c327013d09c61fa809e84db0f2c04f426b87ae027a066c0cd013d086e10d809e818f031c04f415b82b6027a133c26d013d098e139809e84ab09c404f424584ce027a065c0cb013d08f611e809e847f08fc04f42138426091211dc23b013d087e10f809e8443088404f421d843a027a126c2130499094e10983c2848f09ac04f40278426009a121c2130485057e109815e8093034c02480d4841b0b6416f41ad852e09441064117825604fa067c247019d027e1d28217022e0ec41af82b70776027c1998129052e0af418d4179846a0f3204fc09f06be045c15b83b0813f0d7c1dd809f07720f0c0a7c257041d027e08b83b105e6027a08bc117077500be01780f4822f0e9408b83b907860da40d6814f02f101ae0c5806b078905e61c8837105e2094c1318210822f0d7c15a8347022e03ac18482f902f209741ee411786be0c241798195022e0fca0dcc11302790476157811c813f04f409f810f013d038607080f480bb01740dc41d382120fb20d8c14d046608420d7c03102d102460e981ae811b0234048410d83620e2a028c10d00620142124c0c107d5086600d8148803f09741fb401d803e007410c424784ea0b5a106c2330419038601780e082ef0034003817683a300bc03b415184ba0a5a074c3590576) (ReplayFast.packedGroup 6 0x97400c829700f606140c181690042062c037813e800f005c11d8011004e00cc1388079000d00ce15a8033034a0674003802b005a03fc07640338476000415a80f9000e09740a9807b052a0a2c15e821b00a2071c0b24027802e0ad41398071000d004600b82b5047605f40a58149002205c4013807301a6099c0278025035e044c0198047007606ec04c8140809f099c11d82b500a2066c168823507660064010804702d201741418140804f005c11d8001056a0bb4028819b038e05940b581a50041005e03f8017004e019c128804e80cf019c041c2b50105005e0338017056a0ecc041c015052d01fe15a837f00fe0c4c00b83cc80ff0ad40dc81290651019e15a806704b601fc16d837e80ff025415a806704b6045a03dc23d05a9019e15a806700e205da033c2b500f60bdc075806680f701e40d8816080f30ad4038c25d00cf019c14b406d80020d8201fc03f00b50176051805c80d302bc02e406783be0172032c07b00b9018e041805c80bf01e402e402f854600ba02dc2a1005d015e12a802e809707c4017404384c600ba01fc26f005d00f6134802e8073091c0174037855200ba018c2ad005d00b607180008057096c03340298056022200bc235002d007e1b48211049601fa00dc08b00b900660d28198802f08dc1c1401583b20172000c05d003e04840ea8001016600540d0820103d203bc0a040158242007c0ea800101660a5c00a808d0512050200ac01f0242075400080b700e200540df815d00ba016c14b801704a204bc0368085039a0354142827f043a06a41e78312802f000400f81d502420a5c0a280ef051200b200ac121003e075400080b702e607ec0ff81a7039a01740438015006d0006192803f06b2006c090801f03aa00041b1802902e609dc00c81c900860684128820f044a01941148235061e032c02f81e9039a07bc023803d0062005c05f80390016015c025405f8036048400f81d506c60d6413b8019007e010c128820f005200040e481a100ca05bc02f805c80030d8c090801f03aa010c1288063034207f402e801f03d2006c090803f06c600a403181a10002017c1078065844a08a40c7406380820dfc027c233041d010e090801f03aa0a5a01fc05d007e06f41ac804188060d4a01fc01f03aa079c09081ff03fa06dc02f81a102be099c0668297050a087a014c121003e075414b8287050209441b1820f045208d410f830f01960c9200fc121003e096c14b818100b9007e00f812105d602d40a8401f824200a4112801f07fa00fc0898041052a0e0c0cf81610456018a01fc01f07fa00a418f822d046e0e0c021803e803f00a4114801f005208d4119831300860b4412e80a6803f013c031806504ba003c003800d0296066c00f4065809e018c0898029044a04840208295033e08cc0bb404f845200a2021c121008500a6014805d024206041ff4043834208ec07c40418226027201fc0a702c100a61d98121007e0a5a00dc01b04a2026c0ee83fd0052083a00dc04f012e006c01fc1cf035602e200dc12100d2019400d804300e207ac077804705220a5412382cf0425006e0908297009e048403480650152006c01f809703a20b440898040809f01a40d38121009d00fe0348121007e069c027c2a303d6024a01fc03f00d2025c09080650152006c02781d101720d9c0bb404f808607ec0ed81c8807f01a404b812103420194054801b007e029c17b403f8342048401f80a500d2085c021403f824201a40d08065007e013a032c10f0591013e02380a900c900fe0348121007e085c027406982420284034812103260ff2034c323024209dc03481dd02b102960b1829681430b6c1ac409b82420a8a04bc26902420a8200cc02f012e026c0bc8325061e0064096827d0365026e02e8361030202b40d68352812f03a40178361012e04ac19a409786c2041404b83ad032e0cd204bc1b304fa0cd2000c1fb03ea0002019c1c10065025602d805c805f0d9404a8321005e0ce204ac05d078204341df808f8212095c11a810b04f6074c07980f7019e030a02ec08f060d01060838140806708fc019804100ba0b0a047c08f061a0c04181809505fe025c18582b502f1025e1868301011e0c0c04a82ff0472053a047c303044e0c2c15a8075061902360fd820103ce0722040c02b063901de0ab815b04460d6a015c361069200ac19a4019864a00641874075811a042a039c23b04e901c60d0818c80d7003c003800d029501960f5800080c3040407680ff043d00be015812902320d32015c129023e0304068802b005e026c08c8095056a094c13282c70615009e013833680bf0294058405b86b2016c1d38341056a0b0409a82f901de03ac0a08083052d016e1d48059845e053a029c02f066d013e05481ff03f607ac0c84049809e04f2021c2af03ee02a41004041847e031a017c31f004e0d8c07d80e900560d2a016c1e90401009e18f809506c5006e0ee81d5040100661f0835b005e04b40168123005a04b4092804100ea01ac024805900b6010c062801b003205ec17481b300e20b7200dc06b00a6006c021804900b200b41068027011e047402f402780d6025c0968077015601cc03a804900b6031410c8043041a009c016812500820394121816700ca05cc0ba808100c201c615680d680c30934081813501e1017e02f829b0701))) (q (ReplayFast.packedGroup 4 0x16a008c22f0051003e02b805a801b011c0348140801304d402f8046800f0ad400180058072016a001c00304ee04e2001c0170006056c0ab800702fe0ad40008051000a04cc03e8009022a008c093400584460d0a001c00702e6005c15a823b04420874133800f0006004c0978025000a0554008828300190046008806f02d1004e00b823b043a099c001818b056a04fa001c00f002e08ec10e8221000e0ad400981130006037409e40038002005c11d82b5000e05cc10e801504fe00440e38221001e004c089826102d2061c001803b0376078c14c40158106001a009c26702e60ad411d8001004a04c4005800502aa004c00c82970042072c0b58169038e0a0c01d828e80270a0413f8145008a05a2007c017047608741338221000e05cc15a800100a2003c14b828104fe00440e38013028206ec04c8069008d004e08d804880230594009816c801f0054003400d827a05040c58130800f005c11d82b5001e001c0018011013e00340ce825d026e006414b807b04ce06140b4802100a200941104011801e005c11d82b50022086c09b806b04b600ac00c802d00c100460078007002e08ec13880790019003e00b82b504760044013827100e2003a013c23b017a086c0158137001d004600b823b043a005c11d8005056a0914133800f033a) (q (ReplayFast.packedGroup 3 0x2c04a82b500e9002e074807506b100261b183bd069604d4004805f01dd002615a8141026a018c03283fd052d0016004800d000a001c00880310016053c007c179074d002e0068005000e00440a78080801300140188017000a00c40068007002a016c007801300aa0a5c12f8189069604cc004810100d2002c00d4015800a04ac19b400d800a0034018807501290036002822700620ef400a805b005e00f402a829707fa0a04025800c802f016c017813f027a026401a4015806200fa005c00b06d9001600a800506c200440a7400586b200dc03a8004802b00540688052802b0c3c1b1808f06b20dcc0bc40138086) (ReplayFast.packedGroup 2 0x300b20002001c00104ae013402940018012000c002806d000204140074005846a03dc00282f506ea0e9c048801e800b002c002800680170d8407481790129001611a80f703520f2400e8259028e007c04a4003810200040058081000a000c002830f064a08f41ac826b00ee0102005c0090102))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2217039 : (runProg 5 (evenMask 217) (s2217039,get4 s2217039 0) p2217039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h22 h26 h28 h44 h50 h64 h94 h95 h122 h126 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u50 (R u26 (R u22 Z882 22) 26) 50)
  have u86 := (R u22 Z1076 22)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u25 := (R (R (R (R u26 (R (R Z1312 u10 10) u18 18) 26) u28 28) u58 58) u154 154)
  have u30 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u58 58) u154 154)
  have u29 := (R u30 (R u26 (R u22 Z1505 22) 26) 30)
  have u32 := (R u30 (R u26 (R u22 Z1511 22) 26) 30)
  have u14 := (R u30 (R u26 (R u22 Z1517 22) 26) 30)
  have u59 := (R u57 (R u25 Z2922 25) 57)
  have u61 := (R u57 (R u25 Z2925 25) 57)
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u41 := (R u57 (R u25 Z2928 25) 57)
  have u27 := (R u57 (R u26 (R u25 Z1239 25) 26) 57)
  have u17 := (R u57 (R u26 (R u25 Z1244 25) 26) 57)
  have u9 := (R u57 (R u26 (R u25 Z1245 25) 26) 57)
  have good : Claims4 f s2217039 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17),Z2478,(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17),(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17)⟩,⟨(R Z647 u69 69),Z2889,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u71 Z1171 71),(R (R Z3963 u14 14) u27 27),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z4106,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z2644 u113 113) u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z782 u14 14) u32 32),(R (R (R Z3259 u95 95) u123 123) u125 125),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R (R (R Z1390 u89 89) u95 95) u123 123),Z3998,(R (R (R Z1390 u89 89) u95 95) u123 123),(R (R (R Z1390 u89 89) u95 95) u123 123)⟩,⟨Z2054,(R Z4132 u106 106),Z2054,Z2054⟩⟩,⟨⟨(R u71 Z322 71),Z2692,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z917,Z3322,Z917,Z917⟩,⟨(R (R Z1656 u94 94) u95 95),(R (R Z4056 u29 29) u106 106),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2258,(R Z4166 u124 124),Z2258,Z2258⟩⟩,⟨⟨Z529,Z2806,Z529,Z529⟩,⟨Z1017,(R Z3909 u32 32),Z1017,Z1017⟩,⟨Z1817,(R Z4075 u32 32),Z1817,Z1817⟩,(R Z2377 u106 106)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2486,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z703 u94 94),Z2901,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u22 Z1195 22),(R Z3975 u14 14),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u101 Z1941 101),(R Z4115 u106 106),(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨Z155,(R u50 Z2649 50),Z155,Z155⟩,⟨Z794,(R u126 Z3292 126),Z794,Z794⟩,⟨Z1425,(R Z4038 u27 27),Z1425,Z1425⟩,⟨Z2061,(R (R Z4137 u106 106) u124 124),Z2061,Z2061⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z2722 u49 49) u61 61) u181 181),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z948,Z3469,Z948,Z948⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4061 u29 29),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R Z2273 u106 106) u124 124)⟩,⟨⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z2834,(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z1023,Z3919,Z1023,Z1023⟩,⟨Z1867,Z4083,Z1867,Z1867⟩,Z2411⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u50 (R (R Z2565 u18 18) u49 49) 50) u58 58) u178 178),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z722 7),Z2909,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1225,Z3986,Z1225,Z1225⟩,⟨(R u37 (R u7 Z1973 7) 37),Z4122,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩,⟨⟨Z186,(R u50 Z2660 50),Z186,Z186⟩,⟨Z799,Z3300,Z799,Z799⟩,⟨(R (R Z1444 u90 90) u124 124),(R Z4043 u27 27),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z4148,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171)⟩⟩,⟨⟨Z386,Z2753,Z386,Z386⟩,⟨Z970,Z3613,Z970,Z970⟩,⟨(R u50 Z1732 50),(R Z4066 u32 32),(R u50 Z1732 50),(R u50 Z1732 50)⟩,Z2330⟩,⟨⟨Z593,Z2843,Z593,Z593⟩,⟨(R (R Z1074 u69 69) u86 86),Z3929,(R (R Z1074 u69 69) u86 86),(R (R Z1074 u69 69) u86 86)⟩,⟨(R u101 Z1890 101),Z4093,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2424⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z2618 u49 49) u59 59) u179 179),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z740 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1231 u86 86),Z3992,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z4126 u124 124),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z2665,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨Z804,Z3310,Z804,Z804⟩,⟨Z1651,(R Z4049 u27 27),Z1651,Z1651⟩,⟨(R (R Z2220 u105 105) u123 123),Z4158,(R (R Z2220 u105 105) u123 123),(R (R Z2220 u105 105) u123 123)⟩⟩,⟨⟨Z493,(R u50 (R u22 Z2772 22) 50),Z493,Z493⟩,⟨Z997,Z3866,Z997,Z997⟩,⟨Z1773,(R (R Z4070 u32 32) u106 106),Z1773,Z1773⟩,(R u126 Z2365 126)⟩,⟨⟨Z628,(R (R Z2880 u64 64) u184 184),Z628,Z628⟩,⟨(R u71 Z1158 71),Z3938,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u101 Z1896 101),Z4102,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2482,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z682,Z2895,Z682,Z682⟩,⟨(R Z1177 u95 95),(R (R Z3965 u14 14) u32 32),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u101 Z1933 101),(R Z4111 u124 124),(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2646 u113 113) u123 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z787,(R (R (R Z3260 u95 95) u123 123) u125 125),Z787,Z787⟩,⟨(R (R Z1391 u89 89) u123 123),(R (R Z4034 u27 27) u29 29),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨Z2055,(R Z4133 u106 106),Z2055,Z2055⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z2694 u114 114) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z943 u17 17) u27 27),Z3382,(R (R Z943 u17 17) u27 27),(R (R Z943 u17 17) u27 27)⟩,⟨(R Z1657 u95 95),(R Z4057 u29 29),(R Z1657 u95 95),(R Z1657 u95 95)⟩,Z2267⟩,⟨⟨Z540,Z2811,Z540,Z540⟩,⟨Z1019,(R Z3910 u32 32),Z1019,Z1019⟩,⟨(R (R Z1839 u44 44) u164 164),(R (R Z4076 u32 32) u124 124),(R (R Z1839 u44 44) u164 164),(R (R Z1839 u44 44) u164 164)⟩,Z2382⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2487,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z704 u94 94),Z2906,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1213,(R Z3976 u14 14),Z1213,Z1213⟩,⟨Z1958,Z4116,Z1958,Z1958⟩⟩,⟨⟨Z158,(R u50 Z2650 50),Z158,Z158⟩,⟨Z796,(R u126 Z3293 126),Z796,Z796⟩,⟨Z1426,(R Z4039 u27 27),Z1426,Z1426⟩,⟨(R (R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58) u170 170),(R Z4139 u106 106),(R (R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58) u170 170),(R (R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58) u170 170)⟩⟩,⟨⟨(R u71 Z362 71),(R u101 Z2736 101),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z952,Z3471,Z952,Z952⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4062 u29 29) u124 124),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u101 Z2304 101)⟩,⟨⟨Z579,Z2837,Z579,Z579⟩,⟨Z1064,(R Z3922 u106 106),Z1064,Z1064⟩,⟨Z1868,(R Z4086 u106 106),Z1868,Z1868⟩,Z2412⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2594,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z723 7),Z2910,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1226,Z3987,Z1226,Z1226⟩,⟨(R u37 (R u7 Z1974 7) 37),Z4123,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩,⟨⟨Z187,(R u50 Z2661 50),Z187,Z187⟩,⟨Z800,(R u126 Z3304 126),Z800,Z800⟩,⟨(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R Z4045 u27 27),(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125)⟩,⟨(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z4149,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171)⟩⟩,⟨⟨Z467,(R u50 Z2754 50),Z467,Z467⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),Z3665,(R (R (R Z992 u18 18) u28 28) u148 148),(R (R (R Z992 u18 18) u28 28) u148 148)⟩,⟨Z1751,(R Z4067 u32 32),Z1751,Z1751⟩,Z2340⟩,⟨⟨Z595,Z2850,Z595,Z595⟩,⟨(R u7 Z1139 7),Z3930,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u101 Z1891 101),Z4094,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2430⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2639,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z742 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1375,Z3994,Z1375,Z1375⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z4127 u124 124),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2679,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u65 Z840 65),(R Z3315 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1653 u94 94) u95 95),(R (R Z4050 u29 29) u32 32),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R (R Z2222 u105 105) u123 123),(R Z4159 u124 124),(R (R Z2222 u105 105) u123 123),(R (R Z2222 u105 105) u123 123)⟩⟩,⟨⟨Z522,(R u126 Z2781 126),Z522,Z522⟩,⟨Z1000,Z3868,Z1000,Z1000⟩,⟨Z1799,(R Z4071 u32 32),Z1799,Z1799⟩,(R u126 Z2369 126)⟩,⟨⟨Z635,(R (R Z2881 u64 64) u184 184),Z635,Z635⟩,⟨(R u71 Z1161 71),Z3950,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u101 Z1898 101),Z4103,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2484,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z701 u94 94),Z2897,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1182,(R Z3969 u14 14),Z1182,Z1182⟩,⟨(R u101 Z1936 101),Z4113,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2647,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z788,(R (R Z3262 u95 95) u123 123),Z788,Z788⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z4035 u27 27) u32 32),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2056,(R Z4135 u106 106),Z2056,Z2056⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z2697 u114 114) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z945,Z3384,Z945,Z945⟩,⟨(R Z1658 u94 94),(R Z4058 u29 29),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R (R Z2270 u106 106) u124 124)⟩,⟨⟨Z541,Z2832,Z541,Z541⟩,⟨Z1021,Z3916,Z1021,Z1021⟩,⟨Z1865,(R Z4078 u32 32),Z1865,Z1865⟩,Z2388⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R u50 (R Z2562 u49 49) 50) u58 58) u178 178),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z713 7),Z2907,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1215,(R (R Z3977 u14 14) u124 124),Z1215,Z1215⟩,⟨(R u37 (R u7 Z1962 7) 37),Z4118,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩⟩,⟨⟨Z179,(R u50 Z2651 50),Z179,Z179⟩,⟨Z797,(R u126 Z3294 126),Z797,Z797⟩,⟨Z1428,(R Z4040 u27 27),Z1428,Z1428⟩,⟨(R (R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58) u170 170),Z4143,(R (R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58) u170 170),(R (R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58) u170 170)⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z2742 101),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z961,Z3506,Z961,Z961⟩,⟨(R u50 Z1726 50),(R Z4064 u29 29),(R u50 Z1726 50),(R u50 Z1726 50)⟩,(R u101 Z2317 101)⟩,⟨⟨Z588,Z2839,Z588,Z588⟩,⟨(R (R Z1070 u69 69) u86 86),Z3924,(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,⟨Z1869,Z4088,Z1869,Z1869⟩,Z2414⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z2615 u49 49) u59 59) u179 179),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z733 71),Z2911,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1227,Z3988,Z1227,Z1227⟩,⟨(R u101 (R u71 Z1988 71) 101),Z4124,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩,⟨⟨Z188,(R u50 Z2662 50),Z188,Z188⟩,⟨Z801,(R u126 Z3305 126),Z801,Z801⟩,⟨(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R Z4046 u27 27),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125)⟩,⟨(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R Z4150 u124 124),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171)⟩⟩,⟨⟨Z477,(R u50 (R u22 Z2760 22) 50),Z477,Z477⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),Z3823,(R (R (R Z994 u18 18) u28 28) u148 148),(R (R (R Z994 u18 18) u28 28) u148 148)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z4068 u32 32),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,(R u126 Z2358 126)⟩,⟨⟨Z597,Z2853,Z597,Z597⟩,⟨(R u7 Z1146 7),Z3931,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u101 Z1892 101),Z4095,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2434⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2641 u113 113) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z758,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z758,Z758⟩,⟨(R (R Z1388 u89 89) u95 95),Z3995,(R (R Z1388 u89 89) u95 95),(R (R Z1388 u89 89) u95 95)⟩,⟨Z2049,Z4130,Z2049,Z2049⟩⟩,⟨⟨(R u71 Z320 71),Z2680,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z849 65),Z3319,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z4054 u29 29),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2254,(R Z4162 u124 124),Z2254,Z2254⟩⟩,⟨⟨Z523,(R u126 Z2793 126),Z523,Z523⟩,⟨Z1004,Z3900,Z1004,Z1004⟩,⟨Z1813,(R Z4072 u32 32),Z1813,Z1813⟩,(R u126 Z2371 126)⟩,⟨⟨Z641,(R (R Z2884 u64 64) u184 184),Z641,Z641⟩,⟨(R u71 Z1165 71),Z3953,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u101 Z1899 101),Z4104,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2485,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z702 u94 94),Z2898,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1189,(R (R Z3971 u14 14) u106 106),Z1189,Z1189⟩,⟨(R u101 Z1937 101),(R Z4114 u106 106),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u50 Z2648 50),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z790,(R (R (R Z3263 u95 95) u123 123) u125 125),Z790,Z790⟩,⟨(R (R (R Z1393 u89 89) u95 95) u123 123),(R Z4037 u27 27),(R (R (R Z1393 u89 89) u95 95) u123 123),(R (R (R Z1393 u89 89) u95 95) u123 123)⟩,⟨Z2057,(R Z4136 u106 106),Z2057,Z2057⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2700,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z947,Z3386,Z947,Z947⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4060 u29 29),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R Z2272 u106 106) u124 124)⟩,⟨⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z2833,(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z1022,Z3918,Z1022,Z1022⟩,⟨Z1866,Z4080,Z1866,Z1866⟩,Z2409⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R u50 (R (R Z2563 u18 18) u49 49) 50) u58 58) u178 178),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z714 7),Z2908,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1217,(R Z3984 u32 32),Z1217,Z1217⟩,⟨(R u37 (R u7 Z1971 7) 37),Z4119,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩,⟨⟨Z184,(R u50 Z2658 50),Z184,Z184⟩,⟨Z798,Z3299,Z798,Z798⟩,⟨Z1437,(R (R Z4041 u27 27) u106 106),Z1437,Z1437⟩,⟨(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R Z4144 u124 124),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z2748 u113 113) u125 125),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z964,Z3610,Z964,Z964⟩,⟨(R u50 Z1729 50),(R Z4065 u32 32),(R u50 Z1729 50),(R u50 Z1729 50)⟩,Z2329⟩,⟨⟨Z592,Z2841,Z592,Z592⟩,⟨(R (R Z1072 u69 69) u86 86),Z3925,(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z4089,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,Z2418⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z2616 u49 49) u59 59) u179 179),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z736 71),(R u126 (R (R Z3208 u94 94) u125 125) 126),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1228,Z3989,Z1228,Z1228⟩,⟨(R u101 (R u71 Z1997 71) 101),Z4125,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R u50 Z2663 50),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨Z803,(R u126 Z3306 126),Z803,Z803⟩,⟨(R (R (R Z1574 u27 27) u29 29) u32 32),(R (R Z4047 u27 27) u124 124),(R (R (R Z1574 u27 27) u29 29) u32 32),(R (R (R Z1574 u27 27) u29 29) u32 32)⟩,⟨(R (R Z2217 u105 105) u123 123),Z4152,(R (R Z2217 u105 105) u123 123),(R (R Z2217 u105 105) u123 123)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R u50 (R u22 Z2766 22) 50),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),Z3825,(R (R (R Z996 u18 18) u28 28) u148 148),(R (R (R Z996 u18 18) u28 28) u148 148)⟩,⟨Z1765,(R Z4069 u32 32),Z1765,Z1765⟩,Z2359⟩,⟨⟨Z598,Z2859,Z598,Z598⟩,⟨(R u7 Z1148 7),(R Z3934 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u101 Z1895 101),(R Z4098 u124 124),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2435⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z2642 u113 113) u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z765,(R (R Z3258 u123 123) u125 125),Z765,Z765⟩,⟨(R (R (R Z1389 u89 89) u95 95) u123 123),(R Z3996 u124 124),(R (R (R Z1389 u89 89) u95 95) u123 123),(R (R (R Z1389 u89 89) u95 95) u123 123)⟩,⟨Z2051,Z4131,Z2051,Z2051⟩⟩,⟨⟨(R u71 Z321 71),Z2683,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z3321,(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z4055 u29 29),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2256,Z4164,Z2256,Z2256⟩⟩,⟨⟨Z525,(R (R Z2802 u86 86) u114 114),Z525,Z525⟩,⟨Z1009,(R Z3906 u27 27),Z1009,Z1009⟩,⟨Z1814,(R Z4074 u32 32),Z1814,Z1814⟩,(R u126 Z2375 126)⟩,⟨⟨Z644,Z2888,Z644,Z644⟩,⟨(R u71 Z1167 71),(R Z3960 u14 14),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u101 Z1901 101),(R Z4105 u106 106),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2468⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2217039 ok2217039)
