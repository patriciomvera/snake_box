import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2484983 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211559) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 126458870415456) (lf 15235113123) (lf 15235113123)) (lf 8560262142083443769480) (lf 495453140528414758)) (node (node (lf 112711552966797) (lf 10470088732) (lf 112711552966797) (lf 112711552966797)) (lf 1062946280693907596) (lf 8855446076609906966672) (lf 68727060930637)) (node (node (lf 86321931657363) (lf 126454307012636) (lf 86321931657363) (lf 86321931657363)) (lf 16577454263) (lf 123709622493385) (lf 141303419347177)) (node (node (lf 86322065875085) (lf 16912449600) (lf 86322065875085) (lf 86322065875085)) (lf 4362477601) (lf 1843297) (lf 69827243532351))) (node (node (node (lf 1409359877) (lf 3326271) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 139654620758136) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1925339) (lf 66528037642343)) (node (node (lf 1433759) (lf 14227767303) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 1744981) (lf 139104127590605)) (node (node (lf 30238650343447) (lf 125355869110316) (lf 30238650343447) (lf 30238650343447)) (lf 855786745484361882) (lf 6376104027) (lf 2023635)) (node (node (lf 10805829787) (lf 16107724912) (lf 10805829787) (lf 10805829787)) (lf 46734143692805) (lf 1153045214564909264) (lf 141304359002361))) (node (node (node (lf 73735) (lf 3342667) (lf 73735) (lf 73735)) (lf 1368229) (lf 663631) (lf 15638257865)) (node (node (lf 11879587985) (lf 85772107743256) (lf 11879587985) (lf 11879587985)) (lf 16174686381) (lf 117112082825364) (lf 69826572574767)) (node (node (lf 7896026205551489900678) (lf 126456051843126) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1024045) (lf 68725987057741) (lf 9372063017957162926262)) (node (node (lf 18143888220177) (lf 14228774996) (lf 18143888220177) (lf 18143888220177)) (lf 125908377182341) (lf 15504007331) (lf 3195139))) (node (node (node (lf 9731907717) (lf 3342687) (lf 9731907717) (lf 9731907717)) (lf 129205167055019) (lf 62128917192721) (lf 8255299691)) (node (node (lf 14161240211) (lf 136349643374616) (lf 14161240211) (lf 14161240211)) (lf 12550824099) (lf 122609976533143) (lf 8855513644349823500462)) (node (node (lf 102815008792731) (lf 131953878499386) (lf 102815008792731) (lf 102815008792731)) (lf 69823216672815) (lf 69825364418591) (lf 8255135803)) (node (node (lf 123705863938201) (lf 117661971955796) (lf 123705863938201) (lf 123705863938201)) (lf 44535120453701) (lf 125909316706469) (lf 3260687)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195179) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6778298403) (lf 139653010145376) (lf 6778298403) (lf 6778298403)) (lf 745551) (lf 131407277777123)) (node (node (lf 385041) (lf 12214919222) (lf 385041) (lf 385041)) (lf 3288719399) (lf 5704933395) (lf 132507057873125)) (node (node (lf 117108525703317) (lf 139648446742556) (lf 117108525703317) (lf 117108525703317)) (lf 2039961) (lf 119311307448473) (lf 8892402629997261095088)) (node (node (lf 86321998758028) (lf 1597519) (lf 86321998758028) (lf 86321998758028)) (lf 581699) (lf 53332555735073) (lf 69827176415294))) (node (node (node (lf 4630683653) (lf 3227973) (lf 4630683653) (lf 4630683653)) (lf 56628540203047) (lf 6241787981) (lf 62129454227529)) (node (node (lf 1187857) (lf 15033171975) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 51132995510293) (lf 9298240007368016167116)) (node (node (lf 47832446984211) (lf 138550008840236) (lf 47832446984211) (lf 47832446984211)) (lf 102816283967642) (lf 14967070931) (lf 1728691)) (node (node (lf 10671579287) (lf 17046683715) (lf 10671579287) (lf 10671579287)) (lf 97926090784102505085681668) (lf 9445746397715736690848) (lf 141304358969569))) (node (node (node (lf 1122439) (lf 3227987) (lf 1122439) (lf 1122439)) (lf 1908903) (lf 1712335) (lf 136904835899593)) (node (node (lf 1204243) (lf 10201071640) (lf 1204243) (lf 1204243)) (lf 450611) (lf 52232641470487) (lf 110620845065368920025317422)) (node (node (lf 13745371906056) (lf 139650191573046) (lf 13745371906056) (lf 13745371906056)) (lf 35738356244535) (lf 51132995575837) (lf 16712130793)) (node (node (lf 53330676293661) (lf 15034081376) (lf 53330676293661) (lf 53330676293661)) (lf 8412670170696942895236) (lf 57731139264549) (lf 3285391))) (node (node (node (lf 10268844169) (lf 3285391) (lf 10268844169) (lf 10268844169)) (lf 1053944579064422562) (lf 132505178579145) (lf 15906726059)) (node (node (lf 1677893651) (lf 100066027552796) (lf 1677893651) (lf 1677893651)) (lf 417813) (lf 9076770979996205891734) (lf 1974385)) (node (node (lf 120409073885339) (lf 548928) (lf 120409073885339) (lf 120409073885339)) (lf 96114251522628260181950494) (lf 140202833862875) (lf 8389615725)) (node (node (lf 1335331) (lf 131955623329876) (lf 1335331) (lf 1335331)) (lf 468414498119122952) (lf 1062977070778040484) (lf 3211543)))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 139653278580836) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1695949) (lf 8781695141208057757862)) (node (node (lf 647215) (lf 1105984) (lf 647215) (lf 647215)) (lf 4228243495) (lf 102157552558725185994768402) (lf 130307900350637)) (node (node (lf 954848893111279762) (lf 11543273516) (lf 954848893111279762) (lf 954848893111279762)) (lf 4228341787) (lf 136903761928345) (lf 1007715)) (node (node (lf 4228128799) (lf 14362001475) (lf 4228128799) (lf 4228128799)) (lf 1630403) (lf 53332488618016) (lf 141304358887647))) (node (node (node (lf 13221568645) (lf 3227975) (lf 13221568645) (lf 13221568645)) (lf 12282290339) (lf 7315628109) (lf 136904835916005)) (node (node (lf 3288604689) (lf 15436144742) (lf 3288604689) (lf 3288604689)) (lf 62125695672337) (lf 414377900465750036) (lf 9298226494919463764140)) (node (node (lf 87421443301523) (lf 13087719478) (lf 87421443301523) (lf 87421443301523)) (lf 483357) (lf 53332555817045) (lf 16712130775)) (node (node (lf 14966579351) (lf 116561655005256) (lf 14966579351) (lf 14966579351)) (lf 125907840344261) (lf 7181475939) (lf 141304224686305))) (node (node (node (lf 1122313) (lf 3195229) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 1712209) (lf 16712081641)) (node (node (lf 3025491222364862709779) (lf 10201194520) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3959873587) (lf 51682885648406) (lf 140203907735787)) (node (node (lf 10268893333) (lf 109963645616186) (lf 10268893333) (lf 10268893333)) (lf 69823350956087) (lf 105181121517887267174711324) (lf 1153058410315186392)) (node (node (lf 53330676293649) (lf 16107044943) (lf 53330676293649) (lf 53330676293649)) (lf 98530627489893313900199942) (lf 59930430971941) (lf 3178761))) (node (node (node (lf 9887797121271134789636) (lf 3187075) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315234853) (lf 132505178579089) (lf 1941613)) (node (node (lf 1946361877) (lf 13087506460) (lf 1946361877) (lf 1946361877)) (lf 34638307680295) (lf 119311441764553) (lf 62129722499121)) (node (node (lf 981871590655615122) (lf 1695808) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200551866543) (lf 140202699612375) (lf 17181941996)) (node (node (lf 6644097059) (lf 123159664394326) (lf 6644097059) (lf 6644097059)) (lf 119310502125765) (lf 1892455) (lf 3195163)))) (node (node (node (node (lf 1597587) (lf 3277117) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 136355548954736) (lf 11611185285) (lf 11611185285)) (lf 1794255) (lf 1908841)) (node (node (lf 1433745) (lf 13422878792) (lf 1433745) (lf 1433745)) (lf 16040468655) (lf 14698602707) (lf 132507057823917)) (node (node (lf 1237015) (lf 13892943916) (lf 1237015) (lf 1237015)) (lf 105015911276715) (lf 9150562459341049888920) (lf 811059)) (node (node (lf 4228112407) (lf 15301640259) (lf 4228112407) (lf 4228112407)) (lf 46734412161093) (lf 141302345490593) (lf 1153061708850118846))) (node (node (node (lf 13221666949) (lf 3195211) (lf 13221666949) (lf 13221666949)) (lf 15503646887) (lf 13758931085) (lf 132506789404873)) (node (node (lf 10805715085) (lf 16912449543) (lf 10805715085) (lf 10805715085)) (lf 11879702701) (lf 119311307415701) (lf 69826572574827)) (node (node (lf 118209782145171) (lf 116560447045686) (lf 118209782145171) (lf 118209782145171)) (lf 1024065) (lf 51133398294557) (lf 17114783927)) (node (node (lf 18144022470681) (lf 131954818023496) (lf 18144022470681) (lf 18144022470681)) (lf 125907571875973) (lf 15504023779) (lf 1157564759124345056))) (node (node (node (lf 9739988966106397196292) (lf 3211615) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 102816082665643) (lf 53331750395921) (lf 1925227)) (node (node (lf 14161191059) (lf 123155503644696) (lf 14161191059) (lf 14161191059)) (lf 3959840787) (lf 119311441748167) (lf 140203907735727)) (node (node (lf 7969714099905612644488) (lf 117660227125306) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638576148511) (lf 69825498701911) (lf 8523833451)) (node (node (lf 88521357631641) (lf 16912449615) (lf 88521357631641) (lf 88521357631641)) (lf 7896134315035445444742) (lf 468429893160960036) (lf 3326221))) (node (node (node (lf 112710479126669) (lf 3309947) (lf 112710479126669) (lf 112710479126669)) (lf 130303739125925) (lf 132506252353681) (lf 59930565189677)) (node (node (lf 5704458261) (lf 116558702215196) (lf 5704458261) (lf 5704458261)) (lf 34088551858198) (lf 136904298930391) (lf 508967238012370992)) (node (node (lf 6241394717) (lf 15301640256) (lf 6241394717) (lf 6241394717)) (lf 860289795624386718) (lf 9371954918371161194702) (lf 17181941996)) (node (node (lf 15235063971) (lf 136353804124246) (lf 15235063971) (lf 15235063971)) (lf 8560262142083443769540) (lf 61029808365639) (lf 3326241))))) (node (node (node (node (node (lf 286727) (lf 3227943) (lf 286727) (lf 286727)) (node (lf 8338730055520019054755) (lf 131956428636256) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8560262142083443753096) (lf 468430992672604198)) (node (node (lf 918820095555379332) (lf 11543085063) (lf 918820095555379332) (lf 918820095555379332)) (lf 1062944631225090188) (lf 1728595) (lf 68726792429645)) (node (node (lf 117108257235091) (lf 131951865233436) (lf 117108257235091) (lf 117108257235091)) (lf 9076653868811560468630) (lf 136904298930389) (lf 141303419314385)) (node (node (lf 720662262378037388) (lf 17046683712) (lf 720662262378037388) (lf 720662262378037388)) (lf 35738289045536) (lf 53332690051153) (lf 69826438225983))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 139654889193596) (lf 1368103) (lf 1368103)) (lf 1053962173398220994) (lf 62129454243913)) (node (node (lf 1695903) (lf 14228185172) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 51132995625029) (lf 139104127590573)) (node (node (lf 47830836387863) (lf 126455380754476) (lf 47830836387863) (lf 47830836387863)) (lf 104466155454634) (lf 8255152219) (lf 2023603)) (node (node (lf 10805829783) (lf 16644595832) (lf 10805829783) (lf 10805829783)) (lf 55530236715013) (lf 1013431976446263456) (lf 141304359002353))) (node (node (node (lf 188423) (lf 3178833) (lf 188423) (lf 188423)) (lf 11208532105) (lf 647239) (lf 136905372803301)) (node (node (lf 14027071633) (lf 94568200896536) (lf 14027071633) (lf 14027071633)) (lf 132503030833297) (lf 118761551593620) (lf 69826438324327)) (node (node (lf 7896026205551422750854) (lf 131953610063926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1024029) (lf 53332555702301) (lf 2039929)) (node (node (lf 35736342732825) (lf 14362001487) (lf 35736342732825) (lf 35736342732825)) (lf 8412670172896167502018) (lf 15772442787) (lf 3227907))) (node (node (node (lf 110510650499205) (lf 3309933) (lf 110510650499205) (lf 110510650499205)) (lf 129205167022243) (lf 101553310987325458780586000) (lf 4501501009324950700074)) (node (node (lf 7748434236364146507923) (lf 138548666662936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824083) (lf 9076798002144061571270) (lf 9372026984762365821102)) (node (node (lf 120407194837147) (lf 136351925076026) (lf 120407194837147) (lf 120407194837147)) (lf 69823216672799) (lf 105784551419033653416149022) (lf 114248139091603012690067514)) (node (node (lf 123705863938193) (lf 123159530176596) (lf 123705863938193) (lf 123705863938193)) (lf 40136939708425) (lf 130307766132933) (lf 3293455)))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (node (lf 3020201989) (lf 126459138850916) (lf 3020201989) (lf 3020201989)) (lf 876623) (lf 131407143526567)) (node (node (lf 647185) (lf 12482723847) (lf 647185) (lf 647185)) (lf 4228259887) (lf 6107619411) (lf 139104396091627)) (node (node (lf 117108257235077) (lf 100067101294636) (lf 117108257235077) (lf 117108257235077)) (lf 16644489368) (lf 136903762026649) (lf 9445818464107209818288)) (node (node (lf 87971467526284) (lf 1695939) (lf 87971467526284) (lf 87971467526284)) (lf 680003) (lf 53332622934096) (lf 69826371108926))) (node (node (node (lf 4630814725) (lf 3260741) (lf 4630814725) (lf 4630814725)) (lf 10846928735012479320070) (lf 7315529805) (lf 66527500738633)) (node (node (lf 2214731785) (lf 15033491552) (lf 2214731785) (lf 2214731785)) (lf 62125695688749) (lf 50583239802948) (lf 9298240007368016167084)) (node (node (lf 47832447049751) (lf 139649520484396) (lf 47832447049751) (lf 47832447049751)) (lf 855786745484361882) (lf 14967070875) (lf 135255098540210)) (node (node (lf 12819095707) (lf 17047249022) (lf 12819095707) (lf 12819095707)) (lf 97926681079912863791333380) (lf 1153045214162190496) (lf 141304358904033))) (node (node (node (lf 1237127) (lf 3277139) (lf 1237127) (lf 1237127)) (lf 1351817) (lf 1695943) (lf 16712016101)) (node (node (lf 1543675923) (lf 10201096216) (lf 1543675923) (lf 1543675923)) (lf 483379) (lf 47834326425623) (lf 110621361578709332567638062)) (node (node (lf 17593863946248) (lf 12482773050) (lf 17593863946248) (lf 17593863946248)) (lf 69823350956091) (lf 68725718556701) (lf 16712130777)) (node (node (lf 35736342700049) (lf 15301640271) (lf 35736342700049) (lf 35736342700049)) (lf 8412670172895966150788) (lf 59930162520133) (lf 3293443))) (node (node (node (lf 13490069641) (lf 3309935) (lf 13490069641) (lf 13490069641)) (lf 1417261) (lf 114912724066449) (lf 16040943787)) (node (node (lf 46730922074131) (lf 102265050841116) (lf 46730922074131) (lf 46730922074131)) (lf 303125) (lf 9076798002144061472918) (lf 62129856946257)) (node (node (lf 102815008776339) (lf 1597504) (lf 102815008776339) (lf 102815008776339)) (lf 105015911309487) (lf 123710025195679) (lf 8389615709)) (node (node (lf 2617548835) (lf 136353669906516) (lf 2617548835) (lf 2617548835)) (lf 468418346611163144) (lf 1044961022799544484) (lf 3227927)))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 131956831289446) (lf 11611185315) (lf 11611185315)) (lf 1679555) (lf 9076843046387410583718)) (node (node (lf 9961593105864873607174) (lf 1597447) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 14430150867) (lf 139104127639725)) (node (node (lf 954846693886673028) (lf 13087637548) (lf 954846693886673028) (lf 954846693886673028)) (lf 8254906427) (lf 9150593986187843240136) (lf 1007699)) (node (node (lf 6375612447) (lf 14362894422) (lf 6375612447) (lf 6375612447)) (lf 1728707) (lf 141302345490649) (lf 141304358887615))) (node (node (node (lf 10000375941) (lf 3260743) (lf 10000375941) (lf 10000375941)) (lf 15503515811) (lf 14027432133) (lf 128108608659657)) (node (node (lf 5436088337) (lf 16107044871) (lf 5436088337) (lf 5436088337)) (lf 62126769446929) (lf 50583239688212) (lf 9298240007367613317292)) (node (node (lf 118207768879251) (lf 109963377180726) (lf 118207768879251) (lf 118207768879251)) (lf 1024059) (lf 68725987057755) (lf 16712130743)) (node (node (lf 14966841503) (lf 117661166649416) (lf 14966841503) (lf 14966841503)) (lf 112713432342661) (lf 6778806307) (lf 141303956250849))) (node (node (node (lf 13745036271621) (lf 3244381) (lf 13745036271621) (lf 13745036271621)) (lf 10994520702001000833058) (lf 53331750395977) (lf 16175145161)) (node (node (lf 10134659219) (lf 13892780056) (lf 10134659219) (lf 10134659219)) (lf 3691405347) (lf 47834259308566) (lf 132507192090799)) (node (node (lf 10268876937) (lf 12482895930) (lf 10268876937) (lf 10268876937)) (lf 69823350956079) (lf 1826911) (lf 8523849851)) (node (node (lf 87045020344130017658339344) (lf 16107823216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 98531217785703672605851654) (lf 59930162274341) (lf 3211529))) (node (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (lf 97318390292621) (lf 132506252353737) (lf 62129722712165)) (node (node (lf 46731190542357) (lf 109961632350236) (lf 46731190542357) (lf 46731190542357)) (lf 34638307680279) (lf 136903762043093) (lf 508967238281003088)) (node (node (lf 1286173) (lf 14227767360) (lf 1286173) (lf 1286173)) (lf 140200551866527) (lf 122610245099679) (lf 17181941996)) (node (node (lf 3615787041520735256611) (lf 125358687682646) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 128107668906183) (lf 61029942616135) (lf 3244315)))) (node (node (node (node (lf 1597603) (lf 3309885) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 138554572243056) (lf 15369347237) (lf 15369347237)) (lf 1925327) (lf 62129454243941)) (node (node (lf 1695889) (lf 1695751) (lf 1695889) (lf 1695889)) (lf 11745452199) (lf 14430134419) (lf 139104396091597)) (node (node (lf 17044108140563) (lf 116559775957036) (lf 17044108140563) (lf 17044108140563)) (lf 105015911276699) (lf 9150593986187843141784) (lf 679987)) (node (node (lf 6375596055) (lf 15302418532) (lf 6375596055) (lf 6375596055)) (lf 55530505183301) (lf 141302345441489) (lf 1153061708849987774))) (node (node (node (lf 13221798021) (lf 3244363) (lf 13221798021) (lf 13221798021)) (lf 127005875298467) (lf 15906480269) (lf 16175145191)) (node (node (lf 11879456909) (lf 16912539772) (lf 11879456909) (lf 11879456909)) (lf 132503030849709) (lf 118761551708356) (lf 62129856929839)) (node (node (lf 118209782210711) (lf 117659958689846) (lf 118209782210711) (lf 118209782210711)) (lf 4362444829) (lf 53332555767885) (lf 16577781975)) (node (node (lf 35736342749209) (lf 138551887888456) (lf 35736342749209) (lf 35736342749209)) (lf 125908377247941) (lf 15772459235) (lf 1157564758855909600))) (node (node (node (lf 9740205138888510980100) (lf 3244383) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 102815948431523) (lf 62128917192777) (lf 7449976939)) (node (node (lf 10403111059) (lf 125354526933016) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 122610110881991) (lf 140203773485287)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (lf 69823216705591) (lf 53332690001951) (lf 8523833435)) (node (node (lf 123705863954589) (lf 16913129596) (lf 123705863954589) (lf 123705863954589)) (lf 8486430125394151096454) (lf 486444291670442020) (lf 3162383))) (node (node (node (lf 112711552868493) (lf 10200743943) (lf 112711552868493) (lf 112711552868493)) (lf 130303739125901) (lf 8855446076609906966728) (lf 68727060930661)) (node (node (lf 5704491029) (lf 117658213859356) (lf 5704491029) (lf 5704491029)) (lf 30239925518358) (lf 123709622509721) (lf 508966138500743216)) (node (node (lf 6241361941) (lf 15435874368) (lf 6241361941) (lf 6241361941)) (lf 1144019320927797406) (lf 8265145767599913156766) (lf 2089087)) (node (node (lf 11476983971) (lf 138552827412566) (lf 11476983971) (lf 11476983971)) (lf 7969930299079227113608) (lf 61029808365607) (lf 3227941))))) (node (node (node (node (node (lf 286739) (lf 3309863) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 136354475212896) (lf 1351717) (lf 1351717)) (lf 647245) (lf 495453140528185382)) (node (node (lf 918828891648401540) (lf 11543830572) (lf 918828891648401540) (lf 918828891648401540)) (lf 1062946280693858444) (lf 5839167571) (lf 59930162339885)) (node (node (lf 117108525670547) (lf 136349911810076) (lf 117108525670547) (lf 117108525670547)) (lf 1499289) (lf 123709622493337) (lf 9445818464107210014928)) (node (node (lf 87971467575444) (lf 13423370312) (lf 87971467575444) (lf 87971467575444)) (lf 1597507) (lf 53332690051105) (lf 69827176546398))) (node (node (node (lf 4630585349) (lf 3178821) (lf 4630585349) (lf 4630585349)) (lf 30239724199971) (lf 1679437) (lf 66527500755017)) (node (node (lf 1695919) (lf 14362001415) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 51132995624981) (lf 130307497500845)) (node (node (lf 47832447000599) (lf 131952938975276) (lf 47832447000599) (lf 47832447000599)) (lf 104466155454618) (lf 8255168603) (lf 1859795)) (node (node (lf 12819112095) (lf 16912449603) (lf 12819112095) (lf 12819112095)) (lf 55531042086981) (lf 1153045214564909216) (lf 141304359002337))) (node (node (node (lf 319495) (lf 3244369) (lf 319495) (lf 319495)) (lf 1450151) (lf 778319) (lf 132506789388489)) (node (node (lf 14027202705) (lf 100065759117336) (lf 14027202705) (lf 14027202705)) (lf 16174686353) (lf 1761367) (lf 69826438324271)) (node (node (lf 1253401) (lf 136351656640566) (lf 1253401) (lf 1253401)) (lf 11658900736126495326236) (lf 68725987057693) (lf 141303956299993)) (node (node (lf 53328528777241) (lf 14362992726) (lf 53328528777241) (lf 53328528777241)) (lf 7822338331541218279556) (lf 8634112179769926238370) (lf 3252619))) (node (node (node (lf 10268778629) (lf 3211631) (lf 10268778629) (lf 10268778629)) (lf 1053937981860438178) (lf 101553901283135817486237712) (lf 16040960235)) (node (node (lf 1220629) (lf 139648178307096) (lf 1220629) (lf 1220629)) (lf 837769598262853778) (lf 8191327264458147414166) (lf 9372026984762097385646)) (node (node (lf 102814874558611) (lf 138550948364346) (lf 102814874558611) (lf 102814874558611)) (lf 96111964126363120197550110) (lf 105785658223678075989245982) (lf 2072701)) (node (node (lf 123705863905425) (lf 125358553464916) (lf 123705863905425) (lf 123705863905425)) (lf 44535120437257) (lf 130307497435301) (lf 3326223)))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (node (lf 6778363941) (lf 131956697071716) (lf 6778363941) (lf 6778363941)) (lf 876635) (lf 9076870068535266394310)) (node (node (lf 385055) (lf 12483354682) (lf 385055) (lf 385055)) (lf 7449485359) (lf 5839151123) (lf 132507057873069)) (node (node (lf 117108525670533) (lf 102266124582956) (lf 117108525670533) (lf 117108525670533)) (lf 1531963) (lf 136904298930377) (lf 9445818464106941382832)) (node (node (lf 1302559) (lf 14227767363) (lf 1302559) (lf 1302559)) (lf 811075) (lf 53332622934048) (lf 141304358953183))) (node (node (node (lf 9463472261) (lf 3342661) (lf 9463472261) (lf 9463472261)) (lf 10847144907794593103878) (lf 6241755205) (lf 66528037642313)) (node (node (lf 3288473609) (lf 15301640199) (lf 3288473609) (lf 3288473609)) (lf 62126769446959) (lf 50583239802900) (lf 8855504637150434525356)) (node (node (lf 84023517438318590189256710) (lf 102266795671606) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 532539) (lf 14698569883) (lf 17114800375)) (node (node (lf 14966579355) (lf 13422420040) (lf 14966579355) (lf 14966579355)) (lf 97926681115943859833552900) (lf 1859683) (lf 141304224751857))) (node (node (node (lf 1368199) (lf 3342675) (lf 1368199) (lf 1368199)) (lf 1908913) (lf 1827023) (lf 15638241481)) (node (node (lf 1812127763) (lf 13087473688) (lf 1812127763) (lf 1812127763)) (lf 417827) (lf 52232641372183) (lf 110621361574202983892762670)) (node (node (lf 17593863929864) (lf 12482797626) (lf 17593863929864) (lf 17593863929864)) (lf 35738356211759) (lf 105180088500219139439820828) (lf 17249018089)) (node (node (lf 53328528744465) (lf 15302516836) (lf 53328528744465) (lf 53328528744465)) (lf 1630279) (lf 59930162520101) (lf 3326211))) (node (node (node (lf 13490135177) (lf 3342703) (lf 13490135177) (lf 13490135177)) (lf 3288703013) (lf 132506252353741) (lf 15772442795)) (node (node (lf 46731190509587) (lf 10469507100) (lf 46731190509587) (lf 46731190509587)) (lf 3355738132) (lf 9076798001593970114710) (lf 62129856946225)) (node (node (lf 120409073901723) (lf 13422362688) (lf 120409073901723) (lf 120409073901723)) (lf 105015911309471) (lf 140202833862871) (lf 8389501021)) (node (node (lf 6644080675) (lf 138552693194836) (lf 6644080675) (lf 6644080675)) (lf 468418346611146760) (lf 1062975421309026468) (lf 3277079)))) (node (node (node (node (lf 1335431) (lf 3326257) (lf 1335431) (lf 1335431)) (node (lf 15369281699) (lf 138553901154406) (lf 15369281699) (lf 15369281699)) (lf 1794253) (lf 9076870068535266164902)) (node (node (lf 1187975) (lf 1105987) (lf 1187975) (lf 1187975)) (lf 7449600047) (lf 14698586323) (lf 139104396091621)) (node (node (lf 954848892909928580) (lf 109962706092076) (lf 954848892909928580) (lf 954848892909928580)) (lf 8254873627) (lf 8265118743802991411352) (lf 1007667)) (node (node (lf 2080595991) (lf 15033172035) (lf 2080595991) (lf 2080595991)) (lf 1859779) (lf 141302345490641) (lf 141304358756543))) (node (node (node (lf 13221601413) (lf 3293511) (lf 13221601413) (lf 13221601413)) (lf 12282355879) (lf 15906513101) (lf 15638257893)) (node (node (lf 5436219409) (lf 16107233392) (lf 5436219409) (lf 5436219409)) (lf 11215908654132681342992) (lf 119311307530437) (lf 1957999)) (node (node (lf 118208171548823) (lf 12214460470) (lf 118208171548823) (lf 118208171548823)) (lf 532525) (lf 53332555816989) (lf 17114783975)) (node (node (lf 8191210140627843104918) (lf 125357748158536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 125908377215173) (lf 7181492323) (lf 1157564759124410608))) (node (node (node (lf 40133852209157) (lf 3277149) (lf 40133852209157) (lf 40133852209157)) (lf 10994736874783114616866) (lf 62127843418185) (lf 16712016073)) (node (node (lf 10403094675) (lf 116558433779736) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 51682885550102) (lf 140203907735783)) (node (node (lf 14563877013) (lf 13893058618) (lf 14563877013) (lf 14563877013)) (lf 69823350956063) (lf 53332690034775) (lf 8389615723)) (node (node (lf 87046200935750735069642768) (lf 16643981391) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 98531217821735768159698950) (lf 486445941139456068) (lf 3227913))) (node (node (node (lf 95117487743109) (lf 3244411) (lf 95117487743109) (lf 95117487743109)) (lf 130304007577771) (lf 123709085524113) (lf 68727060930667)) (node (node (lf 1677893637) (lf 10469629980) (lf 1677893637) (lf 1677893637)) (lf 34638307581975) (lf 119311441764505) (lf 508967238281003056)) (node (node (lf 6241361947) (lf 14362001472) (lf 6241361947) (lf 6241361947)) (lf 140200551833775) (lf 140202699612319) (lf 2097405)) (node (node (lf 11476967587) (lf 126458199326806) (lf 11476967587) (lf 11476967587)) (lf 119311039013061) (lf 61029942616103) (lf 3178785)))) (node (node (node (node (lf 873787397950718084) (lf 3326269) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369281669) (lf 139654083887216) (lf 15369281669) (lf 15369281669)) (lf 1794243) (lf 66527500755045)) (node (node (lf 1302663) (lf 1105999) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 14698569875) (lf 139104396091565)) (node (node (lf 30238247673875) (lf 117659287601196) (lf 30238247673875) (lf 30238247673875)) (lf 105015911211163) (lf 9150593986187708924056) (lf 67076786634802)) (node (node (lf 6375858207) (lf 15436636262) (lf 6375858207) (lf 6375858207)) (lf 42336097181701) (lf 141302345441441) (lf 1153061708313116862))) (node (node (node (lf 7231862348606289805445) (lf 3260747) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875364007) (lf 1062963875027648652) (lf 136904835915977)) (node (node (lf 10805715081) (lf 17046683655) (lf 10805715081) (lf 10805715081)) (lf 16174686383) (lf 118761551708308) (lf 69826572574823)) (node (node (lf 6715326495144419672198) (lf 123157516910646) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8389140509) (lf 68725987057749) (lf 16577781943)) (node (node (lf 53328528793625) (lf 139651399532616) (lf 53328528793625) (lf 53328528793625)) (lf 117111747289221) (lf 15369789603) (lf 1157563659344281824))) (node (node (node (lf 9740205143286557491204) (lf 3277151) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 129205167038635) (lf 53331750363153) (lf 8255283307)) (node (node (lf 12013723795) (lf 126454038577176) (lf 12013723795) (lf 12013723795)) (lf 12282388643) (lf 135804653084887) (lf 140203773485231)) (node (node (lf 10404368998033204142098) (lf 125356808634426) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216705583) (lf 69825498701855) (lf 8523833403)) (node (node (lf 123705863954585) (lf 17046683727) (lf 123705863954585) (lf 123705863954585)) (lf 8486466157489704943750) (lf 486445941139210276) (lf 3211535))) (node (node (node (lf 95118293049477) (lf 10201653272) (lf 95118293049477) (lf 95118293049477)) (lf 792728653582860428) (lf 8265082710607389065360) (lf 62129722662989)) (node (node (lf 5704425477) (lf 123155772080156) (lf 5704425477) (lf 5704425477)) (lf 34088551759894) (lf 136903762043081) (lf 141303419363565)) (node (node (lf 88521223397525) (lf 16107044928) (lf 88521223397525) (lf 88521223397525)) (lf 4362592305) (lf 9371954918371161129118) (lf 69827243663455)) (node (node (lf 12013854883) (lf 139652339056726) (lf 12013854883) (lf 12013854883)) (lf 8560226109437932765320) (lf 61029808136231) (lf 3309861))))) (node (node (node (node (node (lf 548899) (lf 3326247) (lf 548899) (lf 548899)) (node (lf 3020202019) (lf 138553498501216) (lf 3020202019) (lf 3020202019)) (lf 876621) (lf 495452590436827174)) (node (node (lf 253969) (lf 12214255623) (lf 253969) (lf 253969)) (lf 1433647) (lf 6107603027) (lf 110016382146554406048989228)) (node (node (lf 86321931657349) (lf 138548935098396) (lf 86321931657349) (lf 86321931657349)) (lf 2039991) (lf 136903762026697) (lf 9445818464107210014896)) (node (node (lf 87971467575436) (lf 1695811) (lf 87971467575436) (lf 87971467575436)) (lf 565315) (lf 53332689952801) (lf 69827176546366))) (node (node (node (lf 2483200005) (lf 3195205) (lf 2483200005) (lf 2483200005)) (lf 56628540137507) (lf 5436448837) (lf 66528037642341)) (node (node (lf 927837191354318982) (lf 14362402902) (lf 927837191354318982) (lf 927837191354318982)) (lf 8781505959783715651750) (lf 46734814781461) (lf 139104127393965)) (node (node (lf 30238650327059) (lf 136350985551916) (lf 30238650327059) (lf 30238650327059)) (lf 104466155389082) (lf 6376087579) (lf 1859763)) (node (node (lf 14966595743) (lf 16913031292) (lf 14966595743) (lf 14966595743)) (lf 55531042021381) (lf 1153045214564843680) (lf 141304358969585))) (node (node (node (lf 581639) (lf 3342673) (lf 581639) (lf 581639)) (lf 1368201) (lf 909391) (lf 16175145189)) (node (node (lf 7674638256168252833928) (lf 102264782405656) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 52232641470535) (lf 69826438291503)) (node (node (lf 17593863946260) (lf 138550679928886) (lf 17593863946260) (lf 17593863946260)) (lf 1564735) (lf 68725718556749) (lf 17249018103)) (node (node (lf 53328528777233) (lf 15033172047) (lf 53328528777233) (lf 53328528777233)) (lf 8412634141899923931268) (lf 1876069) (lf 3260675))) (node (node (node (lf 13490004101) (lf 3244399) (lf 13490004101) (lf 13490004101)) (lf 1053944579064430763) (lf 123709085556937) (lf 15906726115)) (node (node (lf 15944596496403) (lf 94568469331996) (lf 15944596496403) (lf 15944596496403)) (lf 417829) (lf 9076798002144061571222) (lf 9372022478413690945710)) (node (node (lf 120407060603027) (lf 139650460008506) (lf 120407060603027) (lf 120407060603027)) (lf 96114251527134608856825886) (lf 123710025195735) (lf 68727732019293)) (node (node (lf 1008894837821472912) (lf 126458065109076) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 468418346611163204) (lf 1062977070778040516) (lf 3178773)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 6778298373) (lf 138553766936676) (lf 6778298373) (lf 6778298373)) (lf 12175328519692063703106) (lf 9076870068535266394278)) (node (node (lf 647199) (lf 524295) (lf 647199) (lf 647199)) (lf 4228243499) (lf 6107586579) (lf 139104127639781)) (node (node (lf 702645114753925252) (lf 11543248940) (lf 702645114753925252) (lf 702645114753925252)) (lf 4228341803) (lf 123709622395033) (lf 9445818463007429755056)) (node (node (lf 2214846487) (lf 14228676692) (lf 2214846487) (lf 2214846487)) (lf 1614019) (lf 53332622835744) (lf 141304358953151))) (node (node (node (lf 10000343173) (lf 3211591) (lf 10000343173) (lf 10000343173)) (lf 11745419427) (lf 7315497029) (lf 132506789404901)) (node (node (lf 5435957257) (lf 15301927012) (lf 5435957257) (lf 5435957257)) (lf 62126769446957) (lf 46734747664404) (lf 9298240007368015970476)) (node (node (lf 84023517546408279781031942) (lf 12214337590) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 483373) (lf 122060489244826) (lf 16712130791)) (node (node (lf 12819095703) (lf 13893173320) (lf 12819095703) (lf 12819095703)) (lf 117111747322053) (lf 6913040483) (lf 141304224751841))) (node (node (node (lf 1630343) (lf 3178845) (lf 1630343) (lf 1630343)) (lf 1044931881714614408) (lf 1958095) (lf 136905372803273)) (node (node (lf 5570224147) (lf 109961363914776) (lf 5570224147) (lf 5570224147)) (lf 417811) (lf 51682885648454) (lf 132507192090855)) (node (node (lf 88520954929301) (lf 13087752250) (lf 88520954929301) (lf 88520954929301)) (lf 35738356211743) (lf 105181121531399715726917660) (lf 17249018073)) (node (node (lf 53330676293657) (lf 15436734566) (lf 53330676293657) (lf 53330676293657)) (lf 56630687899719) (lf 55531981545509) (lf 3350935))) (node (node (node (lf 7379382255801213173892) (lf 3252619) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315267629) (lf 123709085556881) (lf 1071986469458690218)) (node (node (lf 5704425491) (lf 10469531676) (lf 5704425491) (lf 5704425491)) (lf 1499191) (lf 123709622509781) (lf 62129856716849)) (node (node (lf 120409073868947) (lf 647232) (lf 120409073868947) (lf 120409073868947)) (lf 140200551866551) (lf 123710025162911) (lf 68727664902236)) (node (node (lf 2886000675) (lf 139652204838996) (lf 2886000675) (lf 2886000675)) (lf 114912455614661) (lf 1062977070777794724) (lf 3326231)))) (node (node (node (node (lf 1335443) (lf 3244349) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 139653412798566) (lf 125905692565667) (lf 125905692565667)) (lf 1925325) (lf 9076870067985174806694)) (node (node (lf 1302673) (lf 1597575) (lf 1302673) (lf 1302673)) (lf 12819243183) (lf 14295916691) (lf 132507057823949)) (node (node (lf 954848893111279748) (lf 11543371820) (lf 954848893111279748) (lf 954848893111279748)) (lf 4501284809600976371738) (lf 9150593986187843240088) (lf 811091)) (node (node (lf 6375596059) (lf 15033983072) (lf 6375596059) (lf 6375596059)) (lf 1613893) (lf 123710025113761) (lf 1153061708850118878))) (node (node (node (lf 11074183301) (lf 3342663) (lf 11074183301) (lf 11074183301)) (lf 15503581351) (lf 15906480325) (lf 136905372803303)) (node (node (lf 2951695242168969035784) (lf 16644104312) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11216124826914795126800) (lf 117112149942421) (lf 62129856929895)) (node (node (lf 118209782161559) (lf 13893025846) (lf 118209782161559) (lf 118209782161559)) (lf 532509) (lf 68725718605909) (lf 17114783959)) (node (node (lf 1318945) (lf 126457259802696) (lf 1318945) (lf 1318945)) (lf 117111478853765) (lf 6913024035) (lf 1157564759124410592))) (node (node (node (lf 40133852274697) (lf 3342685) (lf 40133852274697) (lf 40133852274697)) (lf 10994736881380318609451) (lf 62128917192781) (lf 9150666052579048063176)) (node (node (lf 12013707411) (lf 117657945423896) (lf 12013707411) (lf 12013707411)) (lf 3959840803) (lf 122610110882003) (lf 132507192058031)) (node (node (lf 14563942553) (lf 116560715481146) (lf 14563942553) (lf 14563942553)) (lf 34638576148527) (lf 69825498701915) (lf 8389615707)) (node (node (lf 87046201075363972919820304) (lf 16644694136) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 127008023060679) (lf 486445941139456036) (lf 3326217))) (node (node (node (lf 95118293082253) (lf 3277179) (lf 95118293082253) (lf 95118293082253)) (lf 95119232770189) (lf 132505178546321) (lf 68726792478821)) (node (node (lf 46730922074117) (lf 13892812828) (lf 46730922074117) (lf 46730922074117)) (lf 34088551858214) (lf 123709622509769) (lf 508967238280806448)) (node (node (lf 2214830101) (lf 15033172032) (lf 2214830101) (lf 2214830101)) (lf 140200551833759) (lf 140202699579551) (lf 2072812)) (node (node (lf 12013838499) (lf 131955757547606) (lf 12013838499) (lf 12013838499)) (lf 128107668906181) (lf 57731273252903) (lf 3211553)))) (node (node (node (node (lf 1089541) (lf 3277119) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 138555109113976) (lf 125905692565637) (lf 125905692565637)) (lf 1925315) (lf 57731273498697)) (node (node (lf 1433735) (lf 1695879) (lf 1433735) (lf 1433735)) (lf 16040452267) (lf 8043744303020015894674) (lf 132507057627309)) (node (node (lf 47830433718291) (lf 123156845821996) (lf 47830433718291) (lf 47830433718291)) (lf 102816351084699) (lf 1794139) (lf 2023651)) (node (node (lf 3468267126628559306774) (lf 16107044931) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 55531042054213) (lf 141302345375905) (lf 1148553160883421374))) (node (node (node (lf 1105927) (lf 3293515) (lf 1105927) (lf 1105927)) (lf 8486322024707295297670) (lf 1695823) (lf 16712016103)) (node (node (lf 14026940553) (lf 17046757502) (lf 14026940553) (lf 14026940553)) (lf 11879686289) (lf 972894631594852500) (lf 62129856897071)) (node (node (lf 7895918115861830975622) (lf 125356540198966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 368669) (lf 53332555767837) (lf 16577650871)) (node (node (lf 53330676293663) (lf 14227767375) (lf 53330676293663) (lf 53330676293663)) (lf 125907840311429) (lf 15772475619) (lf 3162371))) (node (node (node (lf 84122371432581) (lf 3318163) (lf 84122371432581) (lf 84122371432581)) (lf 102816082649251) (lf 62127843385361) (lf 7449960547)) (node (node (lf 12013756563) (lf 131951596797976) (lf 12013756563) (lf 12013756563)) (lf 12282388627) (lf 122610110881943) (lf 140203773452463)) (node (node (lf 10404369013426501156891) (lf 126456320278586) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 69823216705567) (lf 69825364451415) (lf 8255266875)) (node (node (lf 88521223381137) (lf 17047347326) (lf 88521223381137) (lf 88521223381137)) (lf 1646665) (lf 130307497681093) (lf 3244303))) (node (node (node (lf 112710479093893) (lf 10469212167) (lf 112710479093893) (lf 112710479093893)) (lf 1062946280693907620) (lf 8855378520966094717072) (lf 62129722662957)) (node (node (lf 83418980732527781374738436) (lf 125354795368476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819292339) (lf 119311441666201) (lf 141303419363537)) (node (node (lf 88521223397517) (lf 16643981376) (lf 88521223397517) (lf 88521223397517)) (lf 4362592289) (lf 9371954918370892693662) (lf 69827243663423)) (node (node (lf 15235080355) (lf 125359358771296) (lf 15235080355) (lf 15235080355)) (lf 8560262138234951729288) (lf 495453140528414790) (lf 3326245))))))
set_option maxRecDepth 524288 in
private def p2484983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13aa1b3c367103f207c04947e190d21f82601c2850ce21dba600cae905012ffe4ad89670ab225625fec07703052fee34f870a87970e3c1e54bf9809601244408b0910f92fde31c86d50e192fd6028840097e70f5c2714bf1890a12aa5ddc07d04320a0a3b4cac30651172e16485cb155212cc25685d30e261dba2e5c2eb094e2eec25587690b961c72253c717094e176255bc21b156d2fbe320860c94cb1ad4532437786ea0ddc05345a988ea16a2034c069018d2fb6323868917d716ec2f44be985b60c925f3c71309552f9624284d297c7116c37d4be1846e1b7c3074bdf8b722ee25eec88d014d2f6e2428b5e97b308742f44bd7873e18b45474bd580ee2f4c00e80610432031c13e846f04ba108a5e9c21317a3096c13e4bcf84b6080a5e6c20504260864554801d01ca2f2e0b281849793122c2aa84ce978f1d4c3c44bc580ee077c0c547bf90e21efc004482990de20a25e1c2890de92f0618488c8977f04940a447d590de1f525dec5110caa01b42014bbb8a7a2e643b782eb16a92ee639a86d50c192ede31183cf07cd2ed61cf8a109767130426184930a352106420840e976319c43bb4baf85920bea5d6c33512552eae39084ba9753091c1814ba7892613c425e4ba58a02130a5d1c45d07d52e865c38a22973f03e40a64b9d873e12ba5cdc06d07fd2e6629e84ac972f1c4c2564b95824204745234b93873e2dd25c8c45b07d92e3e176871b09592e3609282f89717192c2f54b89879e180a5c3c3391305203e15a880f01252e1631f87508fbb1f740494b83879e2e062d785fe96ff18f43a848438126210c43887da96fb1a9c5ad4b7b890a12b25bcc62f0bd12dde22d8590907720ec2074b758b5e17525b9c585028d2dc61cf86290bb92dbe0e7814696d303ec5b44a8f951e17625b6c6550ea12dae1cf8a9696d314fc5b3c39f09652d9610d85e896c70e5c2594b618c921d425afc0f9095d2d763538778907b21543e4c40f0f9220f25adc08105092d6614d81fb04d12d5e1dc85ea96ab1c442eb4b3984ba0a0a52ac5b90c6a2ce20eec1dd14a92d4e2dc873b07ae18cc3094b518e5e18f458d4b4f8086011417d4b4d81260da440fc7e110d2207a5a5c1a70fcf030405340ff801203fc3df88710fcd2d2610f821700392d1e1dd84ba968b12542604b438b720ed431985ea968308741e085ea967f1b3c2df860c967b159c24c84e29677125425d4b39842a17a215ec2bd014d2cde34485bb0bcd2cd608584be96671704119861296631b5411c860e965f00cc01a815909c20fea596c6bd0ab21e2a595c5af0bad2ca617c82f7025208a41138a46964f21cc3e04b2585662c8e23086fa96430f7432083d8963f0c94295879e963b199437182a5053e0c8a58dc3d715621c943094b19815a02ac1c14b178cb6197c2ea4b15835a14ac2be4b13890a1342588c3e9015e0f9a587c7150f112c360f0897696170d6c17c4b098a1e2b82583c7b115392c1657c80a7160705841b6832495f3096457c4ae984b22ba2580c3b50bcd2bfe35e86f295fb0f5c2764afb9072103a57cc36b06452bde13d818695eb1e843ba4af38c8225ea578c37106e6029a577c9790d2a25f2576c7a515d715b439b879a95d305840534ae784b60ca2572c10915c7124c25e4ae183c2056256fc16908451f3e3e7884095bb15643c44adb83422afe1928329034a2afa56cc2b9014d2b5e327875095ab1c9425e4ad383c211cc28785aa95a30cd4196890c959f14f42c84acd8e5a1e843a84acb8672238a564c339120d2b1e19a833912512b161a3832495870b8c170801c95830ce450f4abf853a029a55ec335124d2aee2dc85e695731a8c2f44ab78b7217aa55ac4370ef12ace36a8798906721a44194ab187ae1cec2744aaf8e5e1cc41ee433b8676249a556c71f0bd12aae1da85ea95530b241764aa78b5e18742ec4aa5803a2a8e1c7839107fd2a8614b81a5014d2a7e224844b08012a7634e87729537125425e4a9988020ffc21983ca95031c942de8a81097d2a5e24284ae952b1cdc2734a938436093a548c33112951fc643987f0951f1c5c2574a8d921e0b044be4a8b8d461dca544c21b0c9a093a543c53f096520264398808931f263c00e4a85861225fa541c8a31382029a540c103003929fe24b80e2929f253c446801c94fb1e944bb4a7b8e5e18c43a84a79835a05c253bc35b0f1129d635f86b714e7024c20787dd10e620e2538c725096a17aa537c6430ea129b624984e894d716e431a860e94d306a406d813c94cf15642c64a658aa61e12531c49309cd298624a872a94bf06ac2974a5d8ce21dca52dc49309c5296608184970979295e19c89ba94ab0794053454b890a152c2564a538126016c3ed88710fa1294603b82848fcb024c3e787e4949f07ec11f4a4b8c86292a526c397095d292e34c85e8949312743954a478012024c3e088730fb91f1600487c38f8a1f0a522c11905f1290e34a87729483002420787c310de20ea51fc479058a1c323e6c0090f9e1f3251ec169065128ee16087069473024c15b880f8fb621c44074a3783c6076c053441f883e007251ac12509a528ce11486bf0c0128c6095855b069e28be268871b05f128b622b85430b2128ae29a85550b1928a64a086211285289e1da84ba9427284c50586211419284e313861d1425289649f86271285) (ReplayFast.packedGroup 6 0x21dc3b1483f90ea1d8a248c84909211f8e42684908fbf212c248440f907e103a049c7e301251f6e3ed80928f971f7c04940098f9600223e3c7c700112e563c986650dfa1b8a597c043172900b60168b2e963b03e45eb4839888e20e256dc44f16392a8e0518ada95030e545404a9995462a62529c04114a52c6e39d8b1a985b12542974b5189fa2d4259cc69316712cae30e8b2a96430e445904af985b62be2585c2d1161508ae022822a845b0114116449187161242365c4470d951196220846487570e1c1d546c9888e1b22366c4470d99159622285648ac711142b143ad870e0eb21d4c3870751016e020805a80bb010402e4059808201621eac04707a90f4e02383d287a3011c1e844638882118a097c043025d04b6021812c984f0dbc5824b4b889a2d2a557c391155d0f161c783c480df0124037447d889211f2240c449090111ee224847a827f012c09f41438096050a09ec04b027905060258140949f0a6c52746e1889e1b8211fc04d047d15f6226857c893f0e4c24f43c3871e0f0a1e3c38f078d0f261c783c88dc7113c37146e5889e1b922e2c3950b8915ee226857a8aff11342bf4579889a15e21eec39107b90f661c883d88dcf113c37343db87220f6a58ac44d162929a60258a6898371af4601c5af0c012f5639d83d70c192f36242812509a12e6e1eb8b9a96931fb43f0c7e101252c9e0048b270fd12c1639c879e903f207c1b24ae98b7217a256cc237054d1f063e0800895871d4c1904aa181ca2aa223fc5530f3d0c8629e876e84e7309c139832108fe22444b88c1901821f0e16d8b048e0703045504273984e30644b5870312e222441908273030e058415f8ad88e073064190829708fe22444b8836d0ed10c8660c834311da0c8423f889112e20b6c381853d12ee078c582470388fe1c0c464834311da1f0c61282db064222444b8896b183a08145618bd504fa096c192816902ca05f4211801d086e00f405e8b048f87306419081a50e0623241a188ed08fe22444b8836f06d6260c0538a370ea602e44bb853d183a081460143218e0611fc448897112d612841a188ed1692306416d8c2515d21f0c0408277084605a41904ae995862f545744b498e0611fc4488971094230641b5836d014e01dc61687c38316061c01b816502251c0e60c870308fe309c16d889112e2077c5824703984e22444b8896b0e061f0c4be847f112225c44b5836b06da029c03b8bcd178a30b433880e5020208145a48c0b92f22f863138b0d8bae2b7e38c82ec8e071c0c5ea8b0c8f8711fc448897112d6309c3e1836b06da029c03b8bcd030e1a7c3468ade88ff309c3a1847f06152f462b6847309ee1682574cae90316061c13e816902ca19a40898423005e10d40634ac384fe0a1412d807d003a2b0c2e5c165064911fe497847f183225ac4b888910b9609cc5f080c103b22b62139c27300fa2f425f0c89112d62c36605818a85770b0c15d80a68f871f0c38145cb8b96306257bc22305f5172e448897112d62bdc58681df03b214f40538259064e05fc0b2828104fa19c45a4876f12f21d4c2e583231306186430e87270e462f844bd4c0b8202041c00e8ac31803096c19147038e062f34600807d04ee2f42600cc01030d2f3603b8bc5050204040838c1a95ef22444b8896b15ee2f343818ae917ab01f413d8bd195860c8a574c18715d209f257bc077178a03940808107155200741028bd08f871a7c346842302d22bdc1934703850a01dc142827f16b601f412c825b04ba2b0c053801d084605840808131093a038a23fc47f18320a5c448897112d61c0c3b4c2bf014d1c0e0d281ab030e09cc03e87688bf7057400487c30fe511fe60c892f08fe22444b887430eca17ec0f081df15e21eda2fdc92f08fe22444b88bd50e060d1c49787650e861ed44c1875305920bdc17c8bc70f0e04642fd4bd5912225c43a187650f6e1c0e5ea8af08bf7154c38185fa9073103c364883910e62192381c50f08e6168a2fdc6b5044622444b8896b0bf613ec27285a307b61c0c39d84e70e4a183a2fdc6b5044622444b8896b12ea0f64242871d0b5a17ec4bd863b0c212f5603b8bc5185a0394275c205155111fe275858108fd13ae5ea8347112225c44bb8333129613ac0db81df034a164457880a708a2260c15287530f0e1dbc33886eb0e1625f2275c347059225dc17b822317aa0ccc4a5889112e225ac2508bcd185a020403b807d09d625f457889830ea62f1c3c385590ede1af44ba86710cf625ec4bc863516a6302a275c347059225dc17b8223112225c4275824f02a601b40c2847d02c21c3415280a6985b061c18e827c97ab14f423fc33312962c344bb8347112225c44b58bcd08fe154c0d98bc713060dc42b480a717aa04045e2447f8b4a169c2878155178a06140c58169063a020413f84230d1a11fa615c55309c530a6025804d117e1ce41814c27868623b25eec95517b9309616d8c2384ba0c8a610c7530edd307e33d876e983b03e45c74c1b84b6007260cc3331295305e34c85ee982b199433487990e460c8a609c5610abe29ca608c4a709551f3e20787cf0ff11fd63fa8092981f162c1f084ce981b1cdc3cf4c0b96b60f142f741d38126074c3fac7db10e21fd2604c73b14d5301e34c821b0bdd13ae30c86470b9625e2272c4e50e4213aa602c73b07ae)) (q (ReplayFast.packedGroup 6 0x23bc5394d3d907620c4539856107a134ee39e85c10476183a69cc35b0f0d218e1ad83168d0f1a1c20788629a6f121c25546c58d8a1e1a41ec6b90f0d153641e854c9a6b151c699c6810edd34c622084450b1534be1c58387095534b65a788869a57110422386f296c719c43b68b630bd934a62dc86330bd1349e6558ce314e5349648b8883122229ca456c9cb133222b45394d2389321caa690c1cd00ae053257ec73b15f9347e35b85fe9a3b16f41ca4d1b8b7a17b268cc07d0079345e040843c86b30d6417c4cc99976332468ac67d1099344e43286cc9a2319f433985d310821f3424480eb095d210e37a86fb0526210c2314d0f93b6006c0088019122534362a98788933b27044ce4d0b98ee1a6c4be49d38d3a1a9c4e9801b0022006400e4cf58d3a33d2684c9250d2a2482683c36306c21f72682c199028d323637d8c8d08c21f72681ccd7095a34066768cea99ff14c42c64cfd808601040a54a7d94fa260a67dccfb143a1ec45044cfb8f4a1e8c5014cf98882111c37c4cf78852109c2594cf58d462832679c393072a1caa40dc009103533c622084450b1d33be22b853b0b1533b6256842d095d33ae3e488550a9d213e66b87db0fc2213c42e8563090a2a5c256842d0a9d33a63e0880099cf05e42564ce599ae158a671c38b070e12ba670c9830f4625f266fc92b14223376351877699b721642b14cd98eba334c65a8146837706ec0cd814699af121c29084ac99ab15640974b27890a1224293cb27025d033629380cc996b1d740cd8cb499a706440c9878883af1fd40eb40cd819a17ea668c447088a1e12667c38b071a1c72666c75d0aba32d2646c6fb0dea115c6464ccb8eba0d743608786999332ec2ee83a51099331e1cb803c998b1ad43074cc38cfa20ea660c34b192d32fe35e8784997b163c377878a997719cc2d885d69973121c29884ac996f1ae433986f4996b0d7c3c44cb3876218cc2f34cb18d1e1dda4cec011133932be1a38c9698ef25c463b4c5f8022317a656c72d0e662522655c04300820522654c3cd0d6a1832653c55d025d32961a983550f95328e33e86fa994319943704c9f81a604fa0e1c1cf038623f264ec9370036004400c88a299371d7456e4c998b7218c42f44c978eba321a64ac60d0c260a8c3714c938f9a3246298853b1081323e3cc86710d6a1bd2646c6b91099322e2dc86fb0df219c435a85e70c1a0e5c644c3cd07cd321e35e8786990b1f2c641c83107a52d8627e8b6098c300446304c5b8022316a640c5570aba29ca63fc489023a034263ec919124a1a6c633c01118cd31ee24484ac98f31e844c14c7780360064008889298eb19fc5b84c6f89ca13a43c88c6e98e713f43a84c71812621ac3644c6f8e4a1832636c45714e531ae27284e7009e126424d801b07250956004880d04a931a63978b7e98cf006400d886e98cb0f5c3068c638e4a138a5a8cb8d05ee0be45a8895898c3006c00c894e98bf006c00c8874933b006c4ce4c5d8a4e17ea62dc01b003223c262cc6310b72315e2f585e9086e0f1262ac72f0f5a314e31b875096a304641118b5098a31cd436d860c989f06a406d8142989b01dc13e415382a6093a625c22305f60464123815898931f944304c478db616fc3374c45870a214452346a9878200ec354828498870b8c61180188b970b8c2e54c4182de159c2974c3f89ca139c39d83da987b16ec3954c3b85c60b8420e4c39859a0b3c3e24c378872130261ac437098130ce4d1832498630b6c1b78322985f01840634bd78b621c725cac72306492c862ab855910821f243ef87cd02d716cc38e413185c6125c098816b01c52bee0b08326955f0b841944aa38e521302527c2c905f126ae16482f6934f0b8c19446118c221c7c30a49a382de10724d0c9c104b60974008899d803222024cdc72905c2265e1c784c09327096412d885f014d263e4b8825d002225c412d825d0032224a016c4ff005925ae04e8aa2803b22d400e4931915625aa489c8bb1261233643e88cc91e322dc48948a3911223c2449c89111252206451898e90f3229c43c4877916221da43ac88110e921ce457887290e322fc438486f910a21ba434c89910d1262e2258b208847227c2114851913a2142411c03f10450e460278390870b22541c24989854a2e524c2c44b155d225e0268a4e87bb112c1ee43d988960f621edc44b07b5217e44f885e87ab110c1ea43d388860f4a1e8c44307a10f561c483d487a70e241e943d187120f42211c8970845006e00d84228023004421140198032108a00ec9a1003925ae4cb801c9263269c00e48cd919a0072489c9a3003923c6498801c912725ac00e48799326007243bc99d003921d6478801c90e7266c00e487193560072437c913003921a64c2801c90bf262c00e485193120072411c8930039107620e801c87230e4400e4385870a00721c9c3930039104e209801c871f0e3c00e4395872a0072410c82310412076411881c902b208c40a48079046201a3ffc8230ffd1fe641187f88fdf208c3f747d990461f623ebc8230fad103e42f840e8127217c049400990be002241ac85f10691f1e43487c6905721a4415449190de1242401c86f10051fee43787fa8fd721bc3f5483190de20c2426c87315f51f0643987c0909721cc428482790e6209a3edc8710fb51d8e43c87629093) (ReplayFast.packedGroup 6 0x1e12037c06f013228fc23c86e70cca1c3a743c07303053a1624b80d3098128f61328a3c9d0706a41924e8180ce0ee41fe4e7f86660cbc49441a981b606a2532c3d717aa29942714e7d8d7a357273dcacb119139e621a84809cef02bc5294e75886e0f2a739c6b50c2139c64f687ad13d139be4ba82af123939b649487a1125539ae4b982af123539a64bc82af1241399e1a0890e9ccb0b7416f88929cc725f43d689809cc3260c3d3897c9cbf1ecc4be4e5d87ae0ffa72dc35b192d396614e82649caf19ec7284e559a0e1f74729c55d0f1139462d7861b0bad393e2d7861b0c0139361c583870961392e63686ef0cc506a60d4813e87e7183c1f986169c93042428484c29c8f15a43cd4e4585ba0e426c0c3431b01390e56488ec9c8316e410e82150722184a62fc8f718bd38fe38987849c7b0f3c2ac85ff0e221e1271dc3510f111f9e0d087e68c2b1cec32083d70c292d8e29e8b631c6938e624187131a1a14ba150c29d0542080a691c7371a450b9600d82e49c6f127406a852e85cb0064008842305ca33ca71acb970edd38ce2578e318e2e1752717c5d31a22121c2574e2d8e32175a715c347149d1f7e41d87df1c531d6438e4d418b623502713c33712952b7e25d84bd072e039456f85d89c4b1efc41283a89c471e8c559c7351565388610487c4957718bc55d4e1f8d361dda70ec6cf0b7e2f526fac6cf0b7e183a694c88d12c637d44b2894b1a52257431389610eee1a745684e1b85822d6a121c24307f934a64a58df512ca22344b18e1912c218b4310895112be2b44351821b1a51386634a877696cb16e434c8b649c2f02b405786fa97bf18bc5ef4e158ada1eac3cb4e138daa1cd43cb81b30f31384605780ab0b1d383e0b1852e911b22346fa89649b5b124c27984bc9afb13e43d48d7d1c1e18fc6d64e0f8e5a1ea43a84e0d879e135209ec1b10279382e09283cf09a61c6c17d4c6f87ae31ba704c5ad0ba9381e29e858c9c0b1c6c2694e03892613cc3988e019bb212f26ffc125079e2f926fec7b31ab137ee07580f70f8137e639687a70ea137de08484c29beb0ce44a54c538e5e314a6f9c55b0aaa29ca6f8c0e509792b5e2838ad69bdf36fc2ea4ded873e25426f5cc390e3937a612986629bcf157c65f4de58d821ae45394de3890a03e45cc4aff88b6188c57f4de1843201f4142827d0cd209a26efc63f0c29363e6c7890c9bbb188c1e783ea9bb7186c35e8b809837186c60d4b838d7a2e0a6dfc7110edd368e3278da29b370e5c2ea4d8f842e087c4a74d7b8eea1c043bb4bff8d421dda58ec62d073e2c741048b5f0e2e121c6bd4b518b7a17ac2f486a1078922366cd8307125a1dd43d0896712960d446ce87ad12c22d445ff895b08b61d3c0e78ad11b1e255c4468a4f023213942a9858e911b1dd45a883df0f5a25846ce895b111a0f341ed8dbf12ba0e7c3148dd69bb313a427181b101a604f26ebc45b07cd363e4a58d9d0eea1e841838ad1028a2d443d6896117fe0f7c3a3874f111a124c6c783db097612f401c8dbf078e3756353877697ff256c22d8bff0612231c0e7858e9ba7073c1c14b5196a225426e8c5870df12d463ba87a112ce1eb44b0894b1b3a256c1848307118e24b41a881cf070636f41598b509b1f124c2748d8f036204f406984bc9b9f1af464387110bfd36263778c6d0eb21e1a5a8c2c9129a254c4d58a4f16a2257c1138d89165d32361c1878b15ba06fc0e886c10d721d6c5398c8d18da10c42c54dcd85920d445c64b7f99322dfc2f34dcb88b6163a6dfc6a31b7d37260e78dc785660e0a6dac7591b69371641b88310fca3294360878a9b8712142674dc1961e0bda6dfc21b193136f61a98dbb855a0e0a661c673198536e624984ba9b6f1af4643878b0eb232026dac75b14e536ce08c84e49b631c5c2ff4daf8b7e1caa6d6c65507b536ae3ad8784966b0edc59a4c6d88c231b26d4c125171a1c6c2684da78c9e31ca6d2c3cd09a92dfe01d83c4822f1cbc2838b7e82230444006811698e71cc4639481b90360d126d1c50d0ea136865198b2e9b3f07140a34d9d8f5e1dd25c2c72f1709366e18488c69b3316e43094d978232154c61f4d958e5212f22f2c4c10bca1dda6c9c509097d36466678b4f05f60bdc3e381990fda04b26c7c73109e6296a6c6c2a105461e626c2c46908790a6e14d8d849b1303d46c4814c9b17083c1764d8980460bb26c3c5cb122630061708c009b0b07ec13242bd858a0af26c1c7b30ea218dc32783da9b030cdc4c04d7f85920d4417c4d7d8e6213e42b684e309ca126c5758307035e04f26bdcd110ba935e609281469aef0f446bac831107535ce33e8673148135c60d1813c9adf12ec6b6c4bd028700e41e340dd81ba050a5f7c7230e4e2fba6b5c7150f0d35a6245848d1481359e13182029acb0b7416f838e948f048c08f8a469ac70b4c16a87c097f70b0c2388bfa9ac30ed42f58725097d357e36e87989abb15643c24ca9899e32a43c24d5b896632e41cc8a729ab31cc427c87509aaf175438b84aa9aab03e42564d538272126c5584d5188c20734567465f8cbe1c7253ac6fb0dea118422b8a749a9f0d6c64d4d4d891212ba16bc18f033616320b5c2d702d50b6616c8d4b89121c726a4c5cf0e39351e2d885d49a8b0b4409083589a871c5c3014d41907616cc3e24d3f90fe))) (q (q (ReplayFast.packedGroup 6 0x3c00b8113093e062c0c4896b03ce2c5453480bd09ca100c1ed4f2d8ed20b840078017003605a41948efd040229847964bad9e4a3cac3b48bac9e5b0c240894f2b8282113c22689df0f421e5a794c33512452eb67928af517593c9e19a890a9e4b26044ed8769066a24a2791c6e90b822f3c39782330c7e183c7918929066a2602791caf505c23c7a790c1691df93c7e56d87769e3b143427c83d88c7b18f45ea4f1b85761a7c1404f19890a28d278bc71905ed30ae6ed8cbf079a30aa78acd2f01de1f02789c7bf0fa13c3619c892e979f08cc5e747698ed23002573c28104fa19c410285d6896f12dc0c54769802a2b9c14b8f0d03561da2788c75315b93c3e19c8a069e133c241c14f0d84b62aba782c6911e093c2e1648b8c9e13073c5654ae784b600540078ae705c2084c5e98c4d0102006c2e18aaf054206ac0534f078d4e1a4c00d4f058d4a006a781c3af09753c061db810d097d3bfe4c187a912ed3bf60c281890172021277dc35b05ed2b9e0b48c3b15cd3be62838a269c5f03e46c58e2f05d93bde0758c7a9deb1bac36085910b1607346404ef38eb6155c3c286eb0b153bc66c185fe87eb190c2f78aad0e1e1d4421983f508f93bbe38684350e0d3bb62608bb30c8a3a52775c347178d3ba63158ee7873e38ca772c169030d3b8e03e82849dc31e2414a87849dbf024c4354edd84b209f276dc16906493b6633483229daf1a2c3b94ed58672251a769ca1106a224fa3fac7f503a93b463c386b91a053b3e23f8dca9d9b0d1c3cd4bcf85c217041098bce9d8f19447634e0189263802765c0bd049d3b1e3988750998b088c6624ec38d3e1a346874ebf82d20622757c25d0d1a1b3c3374ea18ca21d4274dc1690a5d3a5639285e69d0305043a84b21999e2c826c4c4411b11210e02288429a07338c6814d3d871234f25bfc72f16fd1aa61de86a89c83015c5d14d8387123902593c38b164d26164c28d8298ff03ac63f416f802605ba68fc5c31a3d3936026804f0c211ace225844f0c211aae35584170d652c862228b20991b156464646f188821bc26adce4d1ab5210e67c8842909f11144274a658e76299253accf914e9340e2228d029a7b111469e46a9806a1aa26f2c4471bc931b62208c6c9be711146f94a478086291a609c445182531164118c44990311146404e41888a3a82712c7251d352d963178b649c3b0e1c7124b51801e2d42637c73518dd37860078de09bcf1d6c6f34d69871635a2593c043164d34fe47a8d3e9c3718d47204b838c362e0a70ac69f1c35360e0278d8298ff0b5463f499b85c6266a5c9c61f172537e63268e809bbf1cdc70a4b798b722de26d1c7b31b45359e3978dde8c6f18dc6fc4d1f85c2359a659c5b91965310624d8c4098fb274c63e496b812e25aa684c73f1d2933d631c8e1c95771a5455d49d38d26274a66fccf51a112d863988b6098a316fc6284c679232319a630c95518c1316e4eb8c5a8263040c098498b809e262a4c2c04f13090f7602783dc87b7013c1ed4963911a258a656c18b030a01f40b2887097b7277c0088eae937b0ce419a8cdf14451d1624384890f9a20dc42083d11a3d05066568745137a1cb40a089ef176b0b245c5c0f905d926f63a2872d028227bc39889fd17162f6c32a864b176a26f25c5c7450e5a05044f782050e6227f438f8bdb072e17ac508839f0e5a26f43a2814113de03e4656873113fa049445f8985171601440a44b8b8e960ffa3a4c7ad15391d16396830911c905063a581410e421d1401c84ba8e8b32b4396873113fa050418488e50e8a1cbc50b8721097e0e5c1db8031137a382c11187490e8e093c396872f142e2e2c508861f0b5e17642ea820d0ce224ac1608a1d0cf61dcc51147458e5a1c840a0803b006e12fc3a282191d852e2e0a0821d02820f0438f8b8a9d6f1c7c3248aaa9d6b097419441419d6e1cb43908ec71d963ad475f84bd0e8a0504761cec31255050639887330e5a1c84391821310e205942e580e3035e0502761c72d06823b2275fceb5040a2a846564eb59d961cb475b8ec31d8e23943978a170e6227f465687230e3e3afc08288711c16088c101825b12560d0419a8eb49d971cb44b3832d13053b263ba8a229d8f1c842858ec5821212f2761ccad1d8603941648ec5040a0bb2762c72d1d6e3b0c082887113060cb44468bad0e661cb4391871f04b60ca4101832302c208bc1bd4ec38e5a1c844de850709793b061a08a229d7f1d2c75ec72109793ade3968eb712113aee0928d9e9d73116c31183e69d6f1cb419b83431d6b288c759cc790ee93ac61d1820f0bb13abe4ef801b003221c2725c9b51c7a27ca378c6f11c953ab62d7861f0bad3aae34987789cb301d401d8279087930ce27084df07f514a60d985290af905be0b782e3002e00342108c331cb20ca2754c623079e36c66d884d29d4f08e439e8d989d4b04344784b9d81f22e72751c6711b353a862ac85571aed3a7e320860e9d3b19342f34d998c6a366260fc753183d29362d68717149a17aa717c2091c5d2dfe2dc860d192a105c3328b7e87b3013c1ec4e9b897612f401c80d307293a66106867f1ca138f631186bd1c793a5e2e082330c1d3a5624d813909d93a4e22e81d10b213a4622e858e9d1f05940c44b898c3e16bc5c44e8d8ab22b7438984ce9d170ce44644e898ea6) (ReplayFast.packedGroup 6 0x26c19b88f7065a255466e89cd0c4e1ddc33887750e861ba444d8449089a113c61389df0f76028c1ef85010b4606dc1c18dbd0566098c4e78c870d7a376c2d787590eb61e2c37985d5084e34f2131c6410e99028e79189c5089e113461389df03f2276c2088cdd139a1ddc33887750832112c4d78b83139e08e439e8bcf0c2e16b439285d51ade0e5c2ce84c104c600cc13d8aae813727044b88419130e227c44d844b087e028c04d8449089a3d144aa885f138a0ba41a38b0913be0d4449b873f1a120b6c182832311a603e419a837f12322e7c0a389931e92014408c801f139a13b41818b1d090609244d784af072e0ff2584c44d089e3032174c971066a24640fc89db1e8e217c4e08419130e226c21f862705d22c24257871b0e2e121c24482ed1b1617541048d729613270442f82e90832189c4e28f4512aa25c44c3843f089a113c1cf83a5074e26bc58482e70b9e08242e98d910e3a3b444e78da1126e309c4ef87590eb635dc6ed4da18832261c225843f089a0be408c84e509fe13dc46989c9164a3682768c44f0c2a088c11c89ab126d36464d789c50832261c44d843f089a113c2418745139e185457e82230472046417e8936961327041d383a50832189c4c3889b087e11342278aa905da32ec49b87151872309c41d89df19ae1e22174c9c50896112407c80fd01de0bac17488d316120e5c1cf89af09fe01b41fd4b098832189c4e2844b089e2a9c2ec89cf0b5a1c442d9873b0c2e088c11c8d91126d217e0fc89c112e210644ed8987113610fc242885f1da203f40778b0909560cd448c8cdd139a189c1758cbb0bb2177438885b30ce210c43e687c50ef220ec648852113921e243d289de9e972dd44e74b099da20e5c07d88f701f2234c07e80e51e8a25544b8841908961124226844f066a0ba448c8b09126e309c4ef8f49139a0e7c4d7806d07fa0fec320850f139e2cb44e44f4983f233744ed4b0992e207e44ed8b091e8f33744e64b0985f204ac08c83970832261c44d844b087e11241cf89af00da0ff458486411392273c59481d11b8d3b4624281f91e8a25544b889db0832261c44d844b087e1124226844f095a33b42578397066a0cdc48c8cdd139a189c1cf83a7135e3b444ef8c27126e0b2455482f9171a173c10485d3025604a4469871d0f8e01b4291885507fa153c3208b251652273a768c48519da12b420c81f91e8e1e2456e8ed09e8f07e420c8987087e1d643ad884d0f9220bc42a854f165a0f4c746485f9382121426281f91e8a25544b889db068e3d1c2578f49066a24646008cdd139a3d2c42f85cb066e23da7a5c485095e0e7c4d784190c4e27241cb844b087e1124226844f003e019c1fe83fb0c82143c4e788d306fe0df45cf81470332049449b8c2713be0d4c35e8a53015e1be27a4c3470e86160419b88f708f607e42e583971382276c22584491802337442f89cd00fa08641cf89af00ce0fec01e81070a2d3d1e1a3848503f23d144aa897113b610644c3889b087e039407c80fb01fa03bc46988f70b960cd417589191802217c032807d043200f41cb84ab031633740f089cd1392189c65d85d9192216cc3e64f45865a25c27a1c48501f612b27a0c45b0df13cfe3e688369e7b03a407a87cc8e8f112c224864d0e8d3cee33d83208d670d1c5ca42438c6a1acc2258449076a090c5a14f3981560fb279bc3cf099d3cd611c863f0d65339e03e818882ef05dc6734b05889a113c5824f3380fa041c0c54f318e2632fa797c49707253cb62d981f29e53046426a441983f210644ed4f2584920c0a20cc4190eed3c8e225844d09de392a771c2191dc53bee10c803305093b2e1688efa8997132c3014e7589ea296a737c39f0bb939ae24184c0955f04140c08aaf10bd392e39f8a5a977b032c17d4a9f80da2a7a5d6c2c906a20bda3a3c3b507f1106e3bd837a8833106420d874718fa0cd44b849b785aa047417d474d84721aca3a3c1f913b50a864d5835112e1098e0c3818b02ca043442f41ff8232112c224844d0b4613940f089c5024a234a0fcc33912e102967918f25014a25c4759830712f61da448781f903fe1d1c79641ff92f61dec17086e90b86098c557832302c207fc1bd866f054219c434782051ca225e23a3c7770d421b9674c8978814b3c947918bad03f2029225bc1b31d3507e63a38774814b1ddc6ce81f9014a028c3bd830706f6300423dc335123107fe15286e483f30b8437481f91e5a098c1918aaf02c2170c39584210ed21dec00780170ce21a3c0ff849f1cea11ec183837b013239e472589b70caa2ef427e8f2e88f71dec007847a83ff07e4796868f04c62abc0b082e10646170c39584210ed21dec007877503fe11ee0428099086b0c1c1bd41ff89260f7433886e903fe39e423d806b0186195428384b707fd07fe24983dd0ed2003c3a683c7096e12d432a8401061201ac0f341f98ed20b8420a87750f5e1ddc33886a1087610dc21a874d0e5607fc0fc820106460ca40b08e6b0e9e12ea735ce6b002a003c00b8655177a044c0c581e70e063b2a735c9b71c970cd449049b7936e1af472582af1cd62e4c48a4e4b8c361bd24dbc92313ce26dc505c20d16e11d363bd830706121d343a78f2f09260f741fc8a0b1e52392c1578e6f123e38f448a4e4b8c361af437a4a0b9416392c4ff4f2f85c2)) (q (ReplayFast.packedGroup 6 0x14c44264fbb8ab2370a642c44319093ee61c48e8d13213ede021804717ca22927dac55915ba3a345f8858b0eb21d6c1e984271ae93ec67d887749f6701f44404fb18eee1a743dd4faf82123e9a03fc07f031530461cf8c1116cd3eb60df858c96ff18c45bf4fab8202041c4894fa98202041c43c4fa78202041c4404f7f892a3a6a7b9c73d047a0dac18141dd8b823dfa09bc56d026e13ec272804f0f4a3dcc57582a503ba0dda7d2c16501c53e8e19c89749f430cb44ac4f9f865a231a7cec6a705093e2e008801b1f153e6e3538f2a80bf041c02f81df02b1273621189cc87df1e8c1f74ab58d2a2ad2545c7a515153e6623b8bf69f2f15c43cf4f958782087c2f64a3b8c7628ea7c9c5710f2d2ad62dc862f15762f543828707156a031423e4f918766316a7c7c065020e346255cc21b1571226e31a84ff07ae01b45a98c6f07fe08cc099889a9f1b13d45724f8b803223327c4c1df014d311e12e8c469f0f247c3498f229f0b041c08088f09f071b7c4c541dd83ba16a2763c70517bf031438343ef97be1a5455d83d907de3b1a7c0c6a30bd91f3e3e781d49eff08ec3094f7d843a01cc01e479d868e1ad42a9879c9ef70c144704f798c7e19541ed4e7384460f347394f778202224a7bac49318d53dce3d287969317185c4c5860e9ee318b41f34f6f8c761b543084c6389ee19041eb8c630c253a960828ea49edb1b6c2df86169ed71a4c62d4f559eaa3da619b832d11d53d9e35382649ecb0c9443b87c302d2086415f8b7d002130667b18c1913013d8e19c832d12c93d86009800b002a22ec7afc33911253d764b98f5b867227b24a7c32d129d3d664b98f57865a255a7aac94b066223b27a9c2db184a1da43e185cb064a0afc47881690432316c3538a509ea305141854f4f8d4e316a7a6c4bd07e213027a5c1c511d93d1631a85b916823d1439549b98f461dd24dac9b5141a18ac4dc4f49885a0f9a7a3c36f05b60c0a4dac62d0c4e26d27a2c2391c8a366279ac0a70aee139a0d1c1850312068c05c81e69e07124c2788f029c8b0b7c7224f2b8022006400d88789e470064008801b12613c6e232858a9e1b0f041dd84231e0f006400d838e9e0b006400d801110ed377e36a8dde9da31e943ba4ec78daa18e43824eb999ba243a757c3b709853a5616d872a9a1725f43458d0a9ccf1e8c5214e5d8096013c2744247848e1002721c1990295368636a860e9b23154c6e54d7790c2159209ec13d09c535ce2c88d098a42159266fc3b51d2a3be2635c777138a12ec35383c69233124c48c409b81363c6a621c09b1e0d303604d8f048ed3026c3b447e781361f9a172c09b05c90af604d82bc8023026c00840198136006258ec09b18852c2604d8c6a8037026c00d470381361c0a1bbc09b06ed2bc604d8af08577026c15d41dd8136077255fc09b157d1f0e04d87c2814f026c0534a37813628da582c5b90d322c02557c0670766397254fc69317b5277e5638e6713010efe35283be93b704341de84c2877f087c1df85ee93af360472149cf867223b24e6c09b184a310c0088cf293930e5c261403181f22dba017c219049e00c401784c2938b12ec01c84bc828712ec25e8ab50285270619c89fa935f0cb44b14993807200d40c44987867225ea4b8cf0d128d255619b88e8926f035c17088a2923313c451348f78ace234e24c8e9a913f190c6fe489b87720e3a42fc33519ba249a3a6c33711f51d1e50f8a0709f227ea23dc7b31d8d113e19b8900889b337c49486991435112e2df8eae8893246c21fccdd13c910662c684290b1d0ba634e87768543337c3bb41f986721dd450f40a38c7e18ec3dd409b8896113c04d89d703f2273c79a8d67044624dc15080a283f3026c4eb80a30832112c22686bd060e0c2449b88d312e20b246bf8351171a04644e284e509fa13e44d789c903f2276c20c862308b6098e5d886f2848719f464041ff8c460f3c0928db0814707e479589da8137026c051824303f2276c0ff8776848710643108627139e090c4e641ff8ce2098c4e480a307be07fc0fc89db013612844b88419164a0ba437a86fb052a115c21f89cd0d4611ea21fc67112e20d1c20c874303f2276c374889b087e113422787750f762c143cf89370e6a0d3c4e787dd165616bc413820f07521752174c37d12e1098e05181ff013625c420c81f913b6226c21f8449089a14043a385a1139a1e9431389df06a20d4c49b8263139e2cac35e82091c9e1bd411582b310063292051c1f913b62ec44b882e911ee028c23d42e9866e25c2051c419135e18b40ff8347013625c40fc89db089a113c174874d0146277c3d2879c8e9b026c0fc89db135e07fc1a384190e861ba4226844f13921dd43dd8b090f3e271428d87210e6a042426089cf072e10461e78eb885d310644d7862d03fe026c4b882e91392116c1be86fa85d307e44ed8449089a16843d289df01470d441a58937014625520ffc1f913b6026c250897108321d0c19a8919066e23dc3ba877719ba19c44e6862705d224dc16482f9023210444e281250256234c42f89af0e9a272428281fe90bf14247248a9f072e19047a5474d8832189c59281f9113610fc22d86fb07020ab45bb8dcb0fba1554266884b07ce0e6c2a8441188321ba4225844d09ca124c27784ed0e6e1eea174c41903f2276c4b883351232) (q (ReplayFast.packedGroup 6 0x341c4a5822d08ba2c443b4903d17260fb42fe88930ce202b403e86f9151a0a126a6c0ef1a9935d63e687c70f821fb4096808d010e0b5c72a87591921324e4bf888f12d225bc17680fd01de33744bc862b073e304464985d8906701b43b4903d11e2086403e8b39206a05a40838f9100791ff63fe851307be41bc1a882c9169e028c1828fb920e633747c78aa920ea35d43a68fa110661da47d44f8f86a241cc7dc83df05922d3c07280fd106635d641c8fb514620744594483380da1d347d08769207a21e410c807d007a2ce41d98f2b02ae40823fec7fd01460c1419b832d120a258c3b4903d11e2041c5d147fd89fe131483780a3060a0cdc66e883320ea1ff4479832d12a235d43b4903d020e21a23fec205175a35fc135814520f21ff406480ef091212bc1cb839f20063fd43b48f8f10e541e61758ce2a0eb007c10790031fea1da481e88728ffb07ac1a8907320620adc004862b0ffa0842419c35120e62eb46bf833709fe1314164832d05da039407e80ef106635d2839c447088a1e2a6bac8f312a21da481e88691747055c80c4833844609ac0a288330c3218ac4da8d2920060b043b4903d10e601944ccc219049d20ce15b8387071a17644cc42b786a240c4419808d010e15740df82d71c76372c1c18759056e20546484833825a1fa43f687eb0f8220cc112822707aa1f2c58c8ba28147028c4b98685866a246a051d06f05920514051833512de25a4447897f0d0a144c4ba83df0ab23d0c7dd8b13025604a48398979041a0bb407e8af306c23ddc29d85310952350455385db07a619e46ba4af38ab226ac3c58e730bfa2bca839c559162604ac7a18fbb111e25bc3268e7306c236247bb4e738ab226ac3c58e730bfa25ea342c97f111e25a44b784ff12da3f244bc820d0c560e7c5548e6f0bb2304407e80ef0d0a14c46a0501592fe25a44b78fc912f208341cf902a814741bc4878351175a405427f8915121e0d445d6901504460cdc473832d121a3f24490907320ea248c20a842109323a6c3bb877509b61ab405186fd0c214056289891d07be15647dd90151f6941d6111907312461cec83a90778f761dd283ace1f0c7637d4633507397622e4a815c62b205541c610c821311452ab610d8aaca0df0c144978889066e41ac474890b065a24b43b4903d11460864083807d03162f140ec80a720db0ae476e506b866a24ba834c10913ad402e081900aa0cf0b8c3955065987a0b8c44950638b8641326cbcd970f114186476833f20bf3ec4487505d8ed2224a7dfc7750eee3efc3dd505b8ed21ca424a849707260c8c4ed825d0021333e4d28753199d41663948495092e05c412e87770d4e317a0b8c32302e20ca282bcc6719622482829cdf70eee10dc762849520a61a4c2115055886e1ab2829cec50eee1da481e849507261a9c3498010a0a3040c0858874a09f1704826c2e10e5520e62ac83511c761c5438987590eb60bdc51884cf0f16163c14985fd08b331b4364883910da11643f2504b867e23b2824cde51b6a1e1a677c78b0f121b046778db4a08f36d438e5045890a12240964c7b81de31ea821c2c90e3a2eb41148db482e306ac0b84a4985c62922820ca0d0e92248281fcef119ba2492739c9ab1f7639cc3c5503d82020b8c0b285cb065209648138184a0773f4c492503985c6059475a8018a0132ce40084fd38f5a1dd2778c7ad148536ce1e68db29b1314f47e9421f93021d4c19086711832277c10f87692011204e05a80931b12204c15b477d8eb21df4778503785260bda294cc0515622c543948528a06b041c6735033820240a2818c043008a0bf2817c161030940b601a83c6992716cc2d88c92a0572a9c80e4fd39f9226027bbc58d1fa6162a141c1071eed087e3b488912052224c10f807d05060a140c5818904b21f9a814c2e302663e9279fcf3f07a5409e0d2837aa04b0e945f8902388621772810c16903091fd605987f4a03f1a4c00c801110d13fee0588ffaa03b0e7c2ee8c110bb210c429887110b6216cc78b883b0f0e0a4c401822ca0371ad411186109f6b13147dc8fbb15ba110c1e987590eb63ed4417853b109931c671d8b0f0f161d64696844718e1406603e818aa02f24841cf89148eff1c743bf8600a02b17f43c5501386a20d2c4965011873e2a9a7d2c49b1f49403e19b89029e633cc4268500d8672244a805c10b112540260838892a00f01b4802c3b50c9a0ffa801c33711fd400619b89049fff12546b7452d8332134224fc52d093d14a629483249f9705847e54a2b883228ac5394ffd876a19141fc4ffb816a163a7fcc58f016a0e0a7fbc83707a13fd6196895c9fe70ae47f8c2bf014d346610c8d189fdf0eac2554fed866a24927f5c33710e93f8e0838fe29fd30cd448f4fe78f8220041154fe5865a256a7f1c10112613f8619f890e9fbf0cdc47c4fdd879e0fa24cbc393132d3e260ec8f889a1b120c3898d0d09d93f6e11186029fb31a6415d82849faf1d244814fd59dc216342c58cd31fa702cc0e94fd186fe16327e7c389071626442ac84ce9f9b35742fc871c9f9707640c14fc98eee1dd434a87ba9f8f0f3c4794fc58086011c26a4fc3866e0cd44734bfd802605945fe80a683f70c0c0fd83229e8714fc7a14e91838e3a427e0c775030a1eec3bb81691f7f1ba46854835906a20127dec58d0832) (ReplayFast.packedGroup 6 0x21c410c807d167207245ed8e150d4e1eec3bc4a2b905e0f4a02fc05f14563c3c4bb4a2b861228aa571c2130466093a515c05f12ee12d619a8fb1123d028e2dd868f17b1017e18280a3125e017c5158a8513021d4c448888f12de051483484b515ca15641a188ed1e223f541a3835b0a8214cc4a584c315c60edc4ef87690b960e3a571c9811e220d6c4a58363068e1d4c2ac8ee11aba0d0c476896d180a25ec4ef8bcf15c52b9625a897513020d0c57288ec896b41a44c087531122223c4b7814509ea14241a1897512da23b42ac8fd51e223a2477085410a660d1c1ad8363180a252c4ef8769096a1304571c88f12d225bc1cb8ae312f218ac641845914e63ce42c74ae38782172c44944b5892e12d41c980651a3128ae18480a300be2b8c5158a9b1f7d2b8e084906094572e04571805f0a120f64051896d12fe0c1449789750ab22244447896912de28ac0db8dcb0832163c4be845108ba13041cb8c7106b60d8c1b08c0512961f946da897b10da357431d86c90d6a320c32c861112f22bbc7868233046e0f0438489a3169614ba641c62b162d31c62ac89ab149e2b743c5812b052636d2515c0a3060a2b8c5158974980b18941e784d5099e0bd46a14a2b925e28ac1ad894b1f824182515c559111e25a44b789ab149e326c56e878b0256252c38987590eb60a4c7e084cf11da0f3c7488a2b08b205e42c54b8180be028c24a8fbe95c70c24051805f09ea2b948304ac989ea2b8a3f1c7cd0fc50ade349825d167209fc15f808281470c2405183050f6e0adc02f830501461edc564897109260ce44eb89df183222ec08487692052244c032821900fa00f41db8d7f023230fc58a8188959313d415bc971067207e415b89fa81470c2405148398d263caa40ec9410ffb250c49d8e3d1265087e6b68db881471ff4051805f060a0cdc19a881d15ca087a40ecfb111cd1ff602f80a309ea0c1410fc335043e0adc289cfb1124d0ade2ac835105922d3c7dc8bad20e620e45188e8d0f1607441c085fd052631c4642862d1919087e7d8891c81470c1419a8fb11215017e02f897301463d6a02fc30901460c1402f89810686087a02fc51312e2017c1a88fb91746270202fc971158e0d444eb8339183235fc45d82b70232041c02f45139b02144a294c3431301144e289821f930214f43a988ed111e25bc0a28c190642277c1a086710ed23f542ac89752066224c10f807d043225e4142867b1519144e4b88ac9158e144c60c82b7020e055c29445138a260f7c3fe89c08a532b245638c1920320ade81987692019028e18480a2839305a481a40a3a0de028c15b8973103a0d444df898d11420c145278839065a04640e4895711f20cd448d903d0a5120764f08351065a255c6bf8337023223e481986850a531da44408fa70016017e032821900fa017c0ac81b703b20e0c05382a91db90ade15b897f20de0b24447896912de028c0a2852906c60d8440e8559090a3d0c5898fbb02523ddc7d8853b0a623624487897916d208346a08aa90e3a12a43ac8aa70bb220ec3158c82903b0adc83780a320be0cfc294897f0592223c4b4896f028a3f244bc8b69041a2aa440e80ef095214ec2988d411762176a40ec20d12ea0d841b182c9111e25bc7bb85530f061e04602881d05f625b408c8b80992716ec34785e8980b31ec4ba82c9111e25a45b4820d103a25b460287cd0f8220dc40083d115e608b2602c22703e225ec38e873b07ae120c2714b8189ca30141e6897b15e718745c0481d8c563042294c88f12d225bc0a289ab149e14a42ac8f431f762b74095878b15e639cc2fe8759052625b430c897b1eee18d46488979100e40740f5822c8a53293c08c89ab111e25a44b7814512ea14a44878c93103a14fc07d8c7b15522a1c0158d74903b243c164888f12d225bc3b28cdd12f22da46ba80ef091231ec6a68aa90b9e1c743ae8759068a20746484c9384460b240f58227192625ec677896c8a5325d4527811913560b24447896912de051480a8fc912da25e41068b69155203bc1978d751296089c294897a9b830e0c7c7859097470d442ac8ba31b8120ce35e878a856f0adc19b8905060a0cd449389af19ba20cc3b4903d11e2019410c810700fa00f46ea83c29f2315747d648138706164414688129f1f0a244094cef8c822c6a5a4cd75025a08945a442b7a0de0d4405183051afe2eb408c82b71f720cd45d18fa1123a1d343b4903d1f5221e4032821900fa056459c8189036e05a41c1801105522df25d1c35120e640c42ac88390ffa28c47dd878b03a20f3c1498cef18e10ade7d882b68efb07441c180b50b210ade262906f1afe04641a89073175a40c416480a3028a0adc1ef8fc9066a2484488832d121a14a4491861d0b5e089c5b48d7501de12240938ced20861c740e8877d1ff12da607e8d8a856f0d448398bad1afe3f2419a8921202e244448a862b1a9a40ac10782b68ffb0d442ac8fb51f761e2c58785fd05ed028e18280a30ffa25cc1968957066e23e43b4903d1f4e2e8c44047fd814641bc18287fd16d2144c4ba806d1e863eec4768af306b6252c3b4903d11260864083807d206a00f459c8169076631da5b4c97f111e25a44b7826b05920c140a284c509fe25b4649820519ba25e4315839f16d2082410788ed1a9a00243e08d75100a293c58582fb06c2))))) (q (q (q (ReplayFast.packedGroup 6 0xf341eb8ddb13cd2e8e0b49021031201dc0f3424382fa017c46a844d134e24e44f18ba305660ab44df898d114233744f28243149e2aa4104820f165d090e15982ad05d603d4074862904861e243c38e550aae1ae437687c1109a16cc1cd85d4848718a422d871104861bb42eb42438eb21e2c12186f29747374c4f1444d82fa1a120aec487091205720bec17d025e11341a38351069624f44468337066a23f44cf891e96df1f14429854e932b1da44558f2320722ce403e841e90af1a4c12e827e889b04bc0be8335123e0cdc196888d00be23644d3893d089a293a412c02301f212b42598713090e1e1c3608de50732294a226c0f9155223f46ea88a9132a1d9408c8125023a27c4226877719ba1a4c4ff8f230412147c0b48e3919da153c10787cd10ad11363b484ad089a1c4c03e87891262154c17190391c6e3e92226cb8f095a0814241871316721e244128f2282fb11341a88347025e0cb44468337066a05f43be8fd711cd1df63be89cd9fa6250a3bec2db133e0c9449281690f5a387c76b8c6682fb113419a833706a204bc0be86c5860e23a20bec44d06a20d1c097832d111a05f4443899f110505f6097817d065a223422683470b96017c602835101f21df404580a90d8a1da46ea899f1146007c03e89cd040a2ce464e8169064a061c39481e71633069c74d49cd99722e3c176853b058e1c5438c8c390eee0c8c41d867104a21ae4331477d865a22341a385cb01f232e41a9835506a21b143b4877d133e228c00f8cdd1da6082449a835306aa32943ee88091a22094c3e28b6f0a763bda4cfcdd50ed21ccc16d8c25064a05a44e6477d99722e3c176853b058e1c5438c87771bca0c8c668867104a2198c53946c5860e242a226c12f02fa0cdc19a86c5039e239c3a4890311de21fc18388e91b8e1132362c12f02fa1df436288b381f21fee0e78b1902991b16196888d066a1fec81f90410e9227444cf88b301f22e8c65c8209041e0c1c4a18a4f023a2cbc3e287cd0d8a20ec6488cbd874a12ca5d1c2ed0e2a2c3c3bb8add0aa6274c46989f68efb05f40e789a71b8e32f45d1877c997b010c5278886974703e4671477d866a2e8a226ca4f024203e465c9073039e36f4226877c974703e465c9073039e36f43be853b209215745d1477da0e61df24d3c307025d20962a98e9a88af14ec22b85908ff70cd481d8335060e242c1648b8d123a1cc407c81cf149e04641648b8d123a048448b8883122232e43fd853b1b8e36ec82447fb922e220c25687131a1a321c3c389230d821ae41eb89151b92356a25ac55d1bc905f6097805f066e0cd419688c1118622343b48dd502fa0d1c1a885cb118a233416d8c2507c73b6c008417d825e017c19b88c1066a230c196888d1baa1d2446f83e305d61ddc0f684b50d2605f47c5851f0ff614ec4d3882496df36d45398de50b62198a4d3c2ad056606dc43d88cb11a241242ae8cbc904b06dc1c147fb9c7212b23c0c1b7096b1da43bb86a70d263e2c0b4818700fa09ec4d388cc87c704bc02f832d111a0c1c46283e31551113629d904887c70cd44618337118203940f6c7770d4e1a4c7c581692042062403b827b03ce0694193412f896a3d7425a805f1cf60ce44eb89df183203e450389a5117227640e78b6f029a0f8c1738023025e0d4417b8f0916322092097c1cf01f2053419c89a5117227641f1802305ce32e45b788bb066a251c226835506a6335429d8781025e02a43e1412f86a60d546528db50fd61fec108800503da04bc242871c99ab008c07c84b30b220f9473b444d8672251c10280f91972073c0a689d91172269419a8f0916320aa43be853b0f02283c16d88bb13b222e44d28b030f8601dc5288fd9089a2b6c6de8db7142a329e39e823914d51df607c8cb9039e35547c887130ef90f8e07c81cf029a2dbc5548c1d05da14ec1f146c58eb20d443624ba3839e32f41c1411b80b6046c7894b818e360b341678b9d10271f043e9805a8a270cd4289477d90261e1a25ac77d09690f8e66a83e2904b07ac1448b2e8efb0cd402f8c0517021df44128d18969725ac0f34825866a20941a88bad1afe41cc5a581cf173e03e41c18b1915520a2401181eb165d20967e485310a760cd45d187811f6224821f1c71b059a0b3c5af80250f821efc3f4882507560f941f1858f1f76329a3c0c1cf19e203e40188b9f19aa2da417682091a860d545938b5f1a3a173c70887810e39350e07c82ed04122da40e78cf100622e7c58c8d1d0e26394c5934d1d973a2d7c02d85cf0fa61c743ac884c99ab1c6c16682cf173a2d7c1d387c10fa61fa402d8087191b33547084ba3866a2d2e02f8b499f62230a3bec33500be30145c08f91169632341778351175a35fc3be8d1d039e235463d8ba31f922d2268ecf911a6237025a4c2c91a62236c5b48b48991b0cd46468d199f62246a646cf91066a017c7e48fb1191933be5fe818b00fa23325ddc69304ba2eea646c8c31242073c5cf8031183a35540118209164d31c63ad85570f1130161c58387131a2d7c4654bd9885a408a5c0c043114200c443d4b4b8eb6155c7e8878895cb19242f785e90772347202fc05f15ca2e82540c10b15012cce31f8b3295cb0c245724a2b94562f92572c05f13060c1419b8ae512112bbe03683b300792b964c18335065a24ac4b38769207a) (ReplayFast.packedGroup 6 0xe342ff44b5890a3cda232cecb198a1e1a217c16503463a3c0718081093a40e21e2c77b094204ba1afc02b09650d7601a83c484871a64387415d9a022e5a097c05f025e23244bb889112e605744c089d713be30641a0835d040a0d7c1a3824312fa2a3470a8ac30ce209fc142898f00fa05a461d8324848704bc02f88c912ee25cc0ae835d06be260407c824287cb25b41d5c65518e5090e102853d0ea6223c4b4896f064219c433a86810cf63bd44bc8ef309663544121883b072e00ac53988290bde0a2c1d586191e810d7e4c0834101f20d7c1f242d99c2a194444886990bd209fc52882d90e4a09644c784b7014d0f9629e875312d225bc1908787197212cc32d85d3085e1a1a1afc53d10490d7602f89771192260429e8c1c85b3194410d85e91c2a1c9c2dd8edb18ed0a3e3f28c81108e3c6a121c55d0322381a0aec12f051e0d14121815d00be04bc4bb8973119203e4447896912de0f944a5875d06b60d741af832f121e33744bc8209041e0b643e087e90fba07340a68c8d028d0f96097897712e6017c147897d048608140ae834711920f9429f88ed0b9636244bc820d121e2a3434e8c0119260a121f2c97701f212cc77b802b07ca12d47a5443f85221802147c24302ba017c097867908ca25dc4648973111e25a44b7830d087e23b429f870912f20824107820d05ce03e465c84ad09663bdc71787130e2e0e943e2880b10761ae4331828f04a51c2619f8eb8887f0d1c3b288c912e603e44b4896f0b9610fc052897911260824107820d0eee243c34986a7133e01f463b892f02d23b941b08325036e1ca474d81a703ce02a459781468cf31ba483b45fb8d4e31da25ac30d1031090e0ae83470eca04bc4b984b5048625f402f8977119203e4448888f12d225bc60e853f0a7614c447682ed15520b1c38a87190e360b2c4978b5f1296269c6c48323064a2c0c4bc825102d20af41d3839f1a1630e44b6883b0ca6196433c8c770cc611a435a8708896b04bc4b9805f096a17ec5d188c88bf725dc374805f119203e44bf87bb0ef219c46c48c0a896b04bc02f8973183a2322232c94b06b628f221fc7650b960294449821d13261dda0aec765025e12d4121815c868b1d94121ce630ee90576097897712e6017c12184b502ba14fc46480f9197225f4102888f12d20b9c1a2894b0eba0cbc6668789121e2a342c2869d19ba09fc0a6897904a2008c10482d90bf60c5a1a2c9770a7e23b410287651122223c4b4805f11920c346c489790412083c106890f068a1a7421f8817125e1f1408e8a4e82bb017c464897701f225f4102888f12d212b42598ef705ce1c4c01587890aba0f940e288ed1036252c197890f151a1a7466e827f12f2094410483170f8a1fcc0ae43e5896616440a680af19ee0f94232805b0fae211a40dc30d005620663b2888f12d205cc7e4881a896b12d4097897700be090c4b988c9116620644a5875d065e243c66e89790412083c51c42d985b2173c6a64a39911e25a44b78787060e1ae44978c91149e04743e6481992ee22cc29f88ed0a6214ec17382050eca223c4b4896f061a1ddc052899312f20824107820d068a205c40c87c50f9212243ac8bd69327192c3478cdd0d4231dc0b4816f112628e439389930bd528e634786a118ee05a466e832914720a741924c9380fa224a5f9c64b192522ce02f88c912ee03e4459481b92f20824106881a95fb205c1a244b5825e25dc4b9805f1192090c412853b01f232e437487bb0eca1de43388afd1296326c64b897512f612d41118239135624ba57ec2e712ee14fc29d805f119203e44bf8cb912d225bc1868d8912f2083431383451c6620642e784a31c521f22412c0f91972223c4b4896f095a2dec241871312ea1e243c38c870aa6157436086b912f611642c881cd1ab620944b6814902322bf2121c12f00be23244bb824312e512d644789690eba325c3c48787096a25ec2c286b50c2a053402b896c916732e4447896912de12b45bd871312ea1e243c387310aba1b0435c88b318da25b42c881cd1ab52e8e07c8b7f955228f6183892e947332c43508a3d18ed269e1658765111e25a4487834519ba205c4bc83a7187112d63c384b50f1122ce2568b7b09061c4c4ba8789190e13f42a98bf312f5090e07c888f12d230741768aa90e2a1c6c16682cf161e2b745af855d0b0a2e7c0a380250a4d04be121812f1eb9136e708814a89b330e4248871c825f090c0978f0e887f1f0c1618a50825f04bc1218339087e11361a8844c887f090c097843f09b20cd419c89d91172017c183897109b63c244598a39051226aa3fdc22300a2093a26dc121149d136602f8e7a887f090c60c812f048610fc1a88339089b0c1c4a3443f84863c3c4eb805f025e090c73d86e90f72277c183897106720b245c689fb01f2073c5278121023a276445c89a51552081421f8a0f1b1608243e081cf1b7a1fec3ee443f8e62276445c89a50dd22d843258751087e285464c8b7f18b21a4435284db09b23a6c008443f990e0e0c38987590eb60ab41598ced14e5090e097876502fa090c7388774848705f47ef817d025e1134121834706a20d2c49c899f1119090e0be8f5902fa017c46a89a71272090c78589e08487017c097817d089a269c6ea8731048626c427e843f0eee1a4c4ce8169093214bc2b98ba31bb2)) (q (ReplayFast.packedGroup 6 0x247438886b50d7a1bb4491873b0c2a29ac80b85d51cd1158e4888a4f059241cc81880930fca36ec4028861199a158c810884b845a03943fcc1eb155110ae3748a5719de0f142c0833719ee41cc3b283831926372404486c103aa1e1c37a86f90fee1fe43ac875b0856212c420854f1a5d37263748cef078a160419b8a5719ee40c46e34d3d83c23cca3fad031055e0e0c5d887f50d821bd23e7c77b078a091c3748a5702ba0cdc4e0833511ce1f3c31086271202318c47f47cf99ee0f143748a5719de0cdc19a8bad149e0b242c087cf05660ab4662822311de21fc47a8dbb033604ac3c4878b11f61c4435a86bd0dda24042ea8615073e23ca3e7ccf7078a1ba452b8cef066e0cd447388ef11ea16041c18c930f9e240463188ff196e34f42c0887f1b8f2ec43fa4781866e33dc3bd83c5048e1ba452b8cef02ba27042c083351186337446d86270592293c5d682230f020acc1568dc1033604ac3c4878b11ae1c4435a86bd0dda23742ea8615073e233a6e0c6271196234443d8dbb81261f943f0880510c21fb42b19045045a00140f581f1025a409482347818dd2295c67783370f0134f604486c103aa1e1c37a87f71a2b1d6c68a47f599261fd437d4cf78ef60f140ae833711d223140f08335121640f43b48cf69383238448281e113822af2680d03d0ed2337479988729927063c669871505f1270681e8769032f3e144e04195832e065458782f88e130e9433e87088ac71af42b18c8698c718d46804bf992c61864310862712be34044ae415d860a05723e7d0730d7a321c37c86f507121e2c3ac875b085602cc0c987ce82bb3e7c12388e10dd2295c3bd815d0c42189c649415d8dd2295c19b88c1078a091c47088cb11a21d942c08cef0f020acc15682af11862be466e88db1a7a237411c8dbb0e221d643ad815d01ca0bac63185d9146e0e7c5fc889882bb232c468876502b936ee46085810f0e1e2435a86ed1b7603941758c6316e228dc5fc88ce9b7721ec77388cf0c2a235c2b0884e9a7b1af42d78c871b9e1e2c3ac875b02ba0bac2eb90110cfa34f23a2c4850e890b6616082d898c71da46314db781fa3c526d9c62b1cdd2abe3208aae851f34c41474b81a0e64122020c04117012ca68188b2897471d4c5d142d984360b6222cc44708b135066788fbc9a7b011c69e47f588821fd215bc417056d07ee16e81fa871b0e346a04cdf8e7a3d12656c769195904de39c8136973701847be4aaf89fe2e6a25bc641155d07960f284b6990b011c6424b0385b62c0a59ac509166919263248cde9b131ce474a4ab78c6a2ada582c62f160935d60258e2496671cbc5994d5b85b63dca6acc7371f2d350e39b8f929a3b1ce47a34d198e6a3db20eec73d03b924de16d89369a231a7476149859e3a2612686c43920591e06460833511861e041c14d018b722ae2677c3c5068e0d2c1a8833719de231449688e903c23c9c2e58c0119ef3ccc4514cef869633bc18288c699df0cdc6778a5699270b6c78f8c9299df0d1c19a830505b6230446185cb1db6300461288cd1f16002c10c86a70f86335615f8b5a999b415c5ff8920998b23fc66e88e6994f012c09d80a694af0f142c08339117226944ec8a1b193603e46538c8d066e06ee5d187890376295a653c32d12ca22ec1e2834706a2251c16d8337120e2b1c1bf8c25173e2064028808115f21f0c51b82bf08de031a652c0f906fe051a64dc339078a238c56389d7183232660f087691f562f2c80c8912981713ec60545638f16373c38a875b05f213342b14ae98c6a2ba2649c8dd194e236a646c1cb1b8d31963b488b70646172c12c88f1146e4062631d02f19dd2e8e3ac875b02b9295e3c387890d82213a0aec71302b9211e3b488469383062c44fc07d11e116a62a386830edd091e1e28d9d0b52091c32583c517460ce450a8307128e2b1c4eb8c1904362adc64c84370d22343c47b8dcd13f516a612383c514ae16a41e2824714ae227c4e04b9d85920d4419c8c9294af0f146ce8c631382091c32583c514ae0ce456389d71832086c47b88bb173a1a943488d0e93832e8c4e083071b9a3b52631cba3060e11340a285f107be0f6c123864b078a128476a835118c61cc427c8d59167a2b1c4eb821b0e8e1c9427484e31bb229a42cc818498c7188c4e083cf1b9d2e762f78ae5076240e23a3c5e918ae1a943488010848f0f146ce824688f7199c2e24247878a091c184833911c611ec1838dcd128d03ae1cf86291c66175407580f71a81091e123844d8672286a123c2470672283a123c3c517460ce42268747142a1cbc31f8307128e0b246468713173a26ec2868c69048e1e2c1e2877b0aa63c2c4fd83d718ca318c3058241048a3254332866b04fe2b1a123c6b5171a27ec1eb8c650c2a16541234c8d8c7e1cbc1e28c8d1376143416487870f121ad42a98c6519272e344fd4c8d859203e44ec89a511720e7c3148e2f1c651d1e22687430d7a0c1c4a3878b0592186c1e285810aa63c2c3a389fb1817373c6d982f897470c245654b978d42319a51cc9151886407a4d3c6a7193911ee3a185810e8e11ec4fd4993893a3a6a459ce8f010240e2258c5cf0961211e0c2818b02ca01f400e4825870e0e342ea481b946e061a40ccedb1a1d205e50c87f38f621dd2384ce31096116a63d88a42896f143c2d443898712) (q (ReplayFast.packedGroup 6 0xd2c2dc8c6316822b443bed04f18a90d2e6f68d97034e13cc2498db90eee271421b83c6834f365c1a58ded03da36f44d78fd307b21df41838933034e27dc7858942926726cc49941a7966618fc39789f5034e073c71441a78ef60cdc47e83351a2e247c3bb8dd50d26325479187251d3640840d3857e93eb1dec183863f0e5e24ec3bb89f50cca2b6c3938c9493eb359c1118bac8efb0c1c3be89f51e1627da4d9cf0b136527d678589f5066a1af419b891d11f637543bb86930f163cac2a98f7e9b7b36746f64d979c4a37b240ec66906511df640e893c8d8b0b445c645c3848e278a1a5cded03da05141a5835112c6170c325877d0e62381c24986c51c060f6c2dc904f1682315639582e307211df6123877d060e367449e8fd307b2192c40e85b91682365a362c49309e61cc416d872b0b7236f22e1c351028a1b143988e0709e60c1c70083db18aa170c4aa4e07848e1df618389388d8b0d44362830712651b161a88347028a0dfc19a83371b3a1b14703877d127624f4714c45b0ab2163a712c77b1b3a04ba2e1c4931cba3dd467787770b8636e270fc7af0285170e82685c320a9381e399899f05b60c943bb832303523b6414d83029c0b13b4534852e913f1da40c58bcb113d371e6e987690102276c6e34ded9ad62b026e9c2db184a3b6c62d4dc984b2020440d4dc791e204147474dc18d2e179a6dec7330926397416d83db1b5a29b40698db9138a1cac2de838e8b6b16d42ff4d978e5e2ccc6cb88a29b77086c5254d97892e419a680c1251a0135ae0f68c6506723d8c183894706a20cdc78589fb09e6124c48388bb19ee277a69ec10d031534be34f870e9a2f041408689309a2b1d746cb8b0a9a0338145c64cf78ed233be25e84bb138a04141c74cc1891613421aac50306a9325e290848b099d31961238f5c988711b434f8d1697f30494215901b05f92a061da864d15562a046b049c18d4e1a4c7ff8c5a83db26bc62189c117f207b4470877b00be141419a8337124e414c4824c4383da3dea085c10b1d5d302e35e86230bfd2fe60f68ac0938307b44f5815d14321dec470805f0672287c46bc7b1066a2a74493487b80b20824789484f8f5e290a3d9c495193907b618481ec86ab1ecc62941ed8672238c43d824711aa07b419c88e311b60d5446e872f0c7e31543a888df0f5e0cb419a8337118e230c46080a5109d0d5612388d5060e23146ce88d906aa235c4e08fd311bd29be19b88c093830d445964355860e1cc470183cd1ef21d443d68ddb11bd07b619c88e31fa6237c7cf824711aa140c46c84f30a0e0cdc46083d906aa237459986ed03da0cd4461487b866a3374461484f8dda07b240bc7b314dd1fde16d8c251db63e2a376c105021a23322b1cc430eed0d56279850711ae38f44674047808e011430141bb902e0576046815d01f20cdc0dd415d8ac605743b2808d0ef612841a3835506a60d2c809894d1116254c07c817d066e32942c08ad106fa0dfc6948119173e2e8c376895f18c61fd44ae82c716d221ea2b1c08d066e158c07c81ba8ac7158c04683c5066e05740a286e909420d1c1a8835506a603e46028cab066a0df41bf8147173e04643fb890b126a23a460085cb1146337400f893f144a213c163887b9c5e1bec7738e76909f172c60088a300fa41c459c888906460c9476d825902c2327451b80a70d4e062c15f8efa8fef16043b286e905b61fd43fb8c0119ba30945098cf917461bb448088b10b963d923fbc91712462e8c31086ec8feb1cf411c83028ddb1af465f86f9015e213a2b1c33702ba02340a2877b09420f141238905157a22dc3b485630f0223c403e86ed057e0ae40538a370f9f05840c34781916e0b8c0b285cb06520a7412e8a3706f6061c5e581b3010238dc62d46ed916e086403e885704fa0a1412c86a7146e3b9462d4563916e1f0c2b181e300ee0afc0c3818b02ca0c7408980371899158e16d8edb0b9622dc3e1876918ca309415f88f11e9e3bea0ddc08d1956338c0468c8d20e60f142c0815d0eca06ea24fc66d04021712215cd6b17190386070849e83ab004400d8cf282bb1ba452b408d88561ba452b8563011a0cb45fc890c811b1ba452b8cef078a160419b842b20e62b4466e815d011202341568ccb1b7a1b040ea894d12ba1e1c37a87f7196e34520aec3c50dd233bc21587cf02ba295c2c082c9149e1fd45688cdd175a088c8399031065a25344af895d0f020acc6dd819b02561e243c589590e221ad437686151bda17523c0c3c50dd233bc0ae8a570b020cdc81887808feb1af464b8dcf0f1613342a98c0b12b105760ae842b065a24b23e7c6e914ae10ac123856311c2230c3e786210c4e237463188da8f9f10ac463815d118a0b4412388e10dd2295c67783c50b020cdc2b188c310f63b2c5858ccb198232d446e8c6311b6370415987819b8e0e0a2b1c26b15a110ae3c0877b078a091c3748a5702ba0cdc4e087cf03c210ac30c86210c4e18b419a8d011246248448a8ccd17fe01b48108ee502de041c43782150466021405d824e88571ba452b87cf078a1e040f08cf70ef633bc0ae83370b0240c483987f508560acc15682c9149e2eb41118563207a1da466e8d3d070a21cc6dd819b02561e243c588790e221ad435e86ed0baa21dc1cf861510d1158e1118a4f0ac6066c09587890f16) (ReplayFast.packedGroup 6 0xa445e58a031c9e280237bc347077e2bb407c893d1b2e0cdc19a88fd123e2aa41028dd5101a26521dfc33901f20efc1bf8c1905b6251c6bc83bf058e03e437b82ec8f53372c02b8c488def30644ef89d706720d1c6c3807d043241b42508aeb054205041df82db128e27ec6328a1b0e861ea41a7834d003e0dfc1be87290e4e03e44fd814113b222ec0a3814d02321bdc4dd8a5309fa02a479a46f793f626944ec83df08b6015c5978209141e192c3a385e91ab219c435a86f698cb275c4ef88bb0f4e3b342b885771a220aec7714c55864a05841918259014e3b6c68882bb08e23152575c3bf1ea20b6c7b143bf93ae0ce457580f905420bbc4ec88bb11720d1c1bf8c19065a277c6c38c250f8620640548bad028e2d3408c829505222f2c68e8a150432092470a83bf18ca286a575c9d70672251c6528125069225941a7834d13b222ec45c80f9068e0a845758a07039e277c19183251b0e097412c8aa902c2007c40c80a7040a02a43f28e1510c234bc50d4aeb8672251c1a4896511760d1c0a289df06460c942e58c011b0e097412c816114d22bac03e8819014e11be23782bf185d36a6079853f16f5365e4ad8349127935ae230859088ff1be42c786b508fd0da61bf8b4d06d2118459288210b2219cc6484d3788a21bea697c14d1972294c2b28dca9a0b2ec45924c499892159267bc5c50e55335e6ea8c98993719ac14f86e09933108c64c4a29890e12b2512ca2918c6289264cc01903a931967278a0e8f5327ec50387a9143d20362b888d28de3024c40687e110ba1f2c3ea814d19721bc42b282531b96000402d46f18fc2217465c814d19c615942c78dcb14a6009425787130e2e1bc25adc9c70587073c678409b88e20b0c697407980f211c445587690586026c34f85cb16b639644984c559cb229425d2c445174931062628fb697970b6c3fa452d833a14b25d6c1911a092b4e6b18ad30e3922964e188a4974b110c5cecdc3138529e62958a78971f1ad46134aeb946e002c02788790ada2bac2ce84e496df1ce46138b1f14f122964c888a514e52cb6335829a95a707c417d47a98f522baa12bc2571e5927d6668875313b127c61c685d8845f08bc10149cd8eda12ca4c9c189030a01dc55f42a1866e0f140ae82a11ec6153e568832d160e2582150c2a1078a16040ae84a1028a264c3b280f9066a301465587f3141a2744481892517461ddc4e981690a9e0d1c1a8832505b6250a4e0c76902c2059400e89b380163fcc771499385420f142c084a1028a295c56380f90672275c6028cab13b2283c5d189931a2205a42a7834706a23b6c16d89708a9f147c0a284a1180a03e43c48e3916be35546768d03074e153c2d88deb10a5264e2c081450942301407c89d917461da445d82c11dc6244c171816513261e241a38edb064e372458e49938ed20b047718913019203e42a98cd71366081413f8e1504ba264c68749b3828a128460280f9171e0bb438d82cd16be33b41d38b6e92ab0b6c76d42a1878a12841508a571ec62b1c4a0821b01f20ce44eb87690c8a305c1cb83b907622a5c4899039188227ea150c5c702ba0cd41504941958e191c34c821b05820a1460b835d88720d7246bc7691215144e3b488768497092c28988d5066e23e40f083351eb2246c3b48faf0f03062c5e58fb28a27144c0ae824b0ef607b464d83370fe60cd4481892503c20cb44b0903d0ed21e0244fc26b158d217e29b8d36908f0bac7194513860a211c125815d0a25211e1828aca9073004c00588cc8f671ec45694781908e041c00e45c39dae1de434e8c7d1db6239a0f6c15d03da092c289c7f311bd07b60f6824b8ef6017c1e288d483db3d8c5638e7b067232644eb41a785ee0be41148227165d05f60f68ded0ef6144c0f6824b02fa069c3bd8337120a0cd449385c3135d092e6f681ed0ef6144c0be81ed066e24140d38501066a249c12589ae82fb07b44f5815d143237b43bd88d702f919263388e9c8b8722dc3b48ea5174a0edc3c0838e849722dc6e3876906d63a9451b889e848f00ac54b41ed834e091c6cb8919034e091c0f6814509fa365c1838d6b1c060f5c1e6873104961d942498e5d065a0cdc19a89630f6619242e188fe8f67403c67b89248c931d9439884931cba376c48085c3814a33ba123c1a70c921cbc12385c304961d9428381ed0f660d44785883913ed1ece0d386490e5e091c2e1824b0eca141c18388891286255419a890b065a258c05287771baa33bc34987b28c93069c32a83dd048e141c2e18d9d10be0ed4778900507f201ac73c864890bf170c7e9885f06a207b478589f70b861d940d382470a0e20e63a68335123a20e44a080a5135d20e624a8dd510721dda4a0cf0119de004c43c485f8b860c1c4e689b3060e24ec49f8941165a0c1c4a08e99121622240d382470a0e0d1c8098c01066e217c47449b38b86367418381ed13e2373449e45c3860e3b545ce81ec848f0c1c12381ed127227841a88c651b3a170c2ac8da883470f5c5588dd914d2068a499c4971225217e82d8cee86972c0c09f424b8f5a2b5a0ddceb7049640120d3c1a71bda217c0d381bb0ef6144c6f641bb935e069c6f681bb13d61ddc3ba8335124e270434986a70b26316c6168169200106ee0d381bb1bd9069e6f681ed028a365c0d3873109260c1c70183db1ef2)))) (q (q (ReplayFast.packedGroup 6 0x14c0a2846f140e3c2401882a902323d4439c82db06de2be461287f51db6361c0088ee318aa32843de879888df0ce445d89df11ee0b6c1b78af9184a1f0c76d8d87146e004403b846e91ef135c3a18f5091a715a474d48b9857e313240cc1890172061237bc9d318fa1a2c49244d789ae2bd437b84d68f531da42e58323064a104c12c81611fe23b8a37bc32d12c60cd44938337120a014c6ea866d101a27e4785894506de374a336c769116e316c81c8bbb083d135e26b8339143e2b1c7b18337120e1da450d8053028a19b45038307128e293c08c812513f61bdc32a83ab09fa31bc3d4821900fa019c836823f049e0aa478447a98ed2361c489879509362a5237bc0530cda281c0a286f7003e3c2407c8053149e26944ec82ad05662cbc55481eb13551bde02982a1028219b45038a4f02322b1c7b18337120e1da445c88bb134a27640a28d8712262bc4171849b015201dc15f872b0dee283c784874d81f2014c527811d02420b2415687cb15522da471046f78936086c2dc828507b61a942768571207119b645d81451afa0c1c4fd8f0b128d170e3258a928a5b1da40b2849b1d6a33da26bcf63158e0cdc19c8a1f1176241c26b82db06de30946c38c551031135e4a387a70542050419b8907158e3d8c02984a1058219447408a4f023204944fd83ab1282135c36a844b1a863bbc68744d785821da445d83db09ae1ca417184ed122615c46888ee289af1da426b8af10136170c210852c8b870b043b48d1120723b8c679457380c2086401e44d78f360c8c26b825d19ed152e079854a8a5b1714691451d8a7632f21dfc2c9059624b21dcc4990ae238120d2c1a506f10da63d58bd08113384c1bc4053866e014c150808906fe0ce45118347121203e419a832d0eee051c49589670d261a9c0928bdb12aa2522044c08900a60a844fe83391446277445e8347028a0da407c83b90f5e0cdc19a832d137a2424495896718021a4c35385cb133e21c45ed8949003e01f428f88d31dca0d341a7857303ce02a43e587dd0fe2057c1df820915510efe15089a9117a31fc3e243b980a60a8419c8a2306d227f41968967066e0cd4484892b1f621a4c35388f717b50da602982a106721ddc511433b8d4e2f6a044c2a100a60ce4764405380a62bd41df405386fe014a03cc6210c01014e07c8053090a14b462082a1077e0d1c250814506fa0cdc19a832d00f22e7c0a38c05152e014408c8125072e009419d873906d22b44694895319ba09244ae896107721e94044895a8773323c3bc43698e721314250814505b62f2c68e8f2507ba088c1b48245120624046628b6b1c9e23cc35a83fd07fe1e7c3cc85950a2d0da6374834b8f46170a19dc0f9152e00940a284a1180a0cb419a837d090a14b462082a1077e24d44858cdd127e09244a18a250eea1e9449e808986d2022414a80411c5e1bd2124c7a3153901e62628145120a258c2e58f51069601e20fdc443088a370a03ccd1d046a2f2c16d873905420c9403c8245120a0cec61286e10f3e1e6458f81ad03f509166188d1d046a0b6c39c8b031db62804596879f0f3207ee3d2857a80f30b6c1928c310e721e8c3cd87990a5606b45968b070af5014e1bf83bf01f20d1c0298335065a1d3448e89590ed2172c43c8147023201e449d82db184a1ea476d8f9a80f30d1c2e5876910f233744f9807d003e002c4c889c3069a2aa437b820504121ca459c8b2f20da37540548f2b014e2c64772405385420efc07c83470942051439b807906fa0cdc19a832d19fa14745d68b9f028e301465c8cf10232271c0298ad1125a34a44b0847f08c2116c5a68951052a0a4437a867103f61c9c16382dd05be0bb4717894f040a25741dc85ec83f70c0c12082490472091413f895f16b2393c3368ab912b9014e1a389c7028e04645d68737132a014c474890311ce2f2c68e82db1852309457c86e112020904122879f1ab2188453a857718be19c4053807b0509014e1a389c70e6e172c4068053058e0b6c17082ed1146242c102807d1baa4022029c347028e04644e085cb06460c940b08053050e0a5414880a304ba07ec500c32304ba0c940b085cb1a3a30a41208245014e294435381d483f7327444486a7014e41c466a40a392162f2c68e81fb1246092414d886f1c9e028c4904053868e0c946788bad169a014c50049c19286249416d89d313820c924cac347116e251448289271ea6258a3d4cd1d048a3b8a28ec07919fa0cb419a833706fa0d1c15083bf15da1cdc07c84a1028a0d341a78b5b132a329408c8aa9173e32e401189c715d631944068c490e5234bc3d48a531c2234142a9862709ce13b46668cdd0a3a0f5c5094d2f924a274c3bb4c659a52258423f87a908c2294a624c34f069a0d1c5008ac495d7240c3d48a5308c211fc3138cc494030c8c76d816114021ea452980a908c2384423f85530c4e1e7c666829f19ba22bc0534a01924a274c4e049c78e6e1ba43d1879b0f3215c43688c7d0ef126561968337120a258c4068335124e0cb44b18337120a0d1c2e5876911e222ae03e8dd51153004410c8b388def0b241a68347158a0c8c0b08259014e02a4597820905d901e61a382a1077e2bb407c88a9138e22ac37b82ef066e0cd419688fd123e256c58187c3184a0b6c0548edb175a051c66e8f23169a04644ff8079052a) (ReplayFast.packedGroup 6 0xf7c01b87ad125e380c4ba8e0b0ca2026c11187510e42387c03783e58582277a037c06f049d0d164be834512e6140c0fa884f102e1c7c52589de868b1284184811105b31eb44be877513be0b6460c403792fa0f944bb8345006600dc44889df1832275c4e98e1520da1a34008816910350f963d683e50c8527063d686438eea26021f2c76507ca25cc08689d687cb0f943b289de87cb1d9401c803701ca25f432189c1119225e429e87ad1bc62d9c1f28974825f04bc4c149c1820e275a321c643182d1eb67308e5f12fa1e9c09789c11cbe25f43d3805f0f5a30644eb8769085e0884449807d1d7e276c00883bd0d3e10f4551818b08e22d2a4edce5f12fa1e9c02f89c10f5a30644eb8769085e224c34689d28de31da421782210de2224a4e9c26b151a3b8a4e3c559179927064be87ad13bd26f66a7892e935f1d5433b876e908b20a4422447788ee1c324d4c769118526962dc8b43144e2d0410a8f2e933f156426a499182fa1d0c3bd899083db07b446a4991866a2d2473d494987fa114437c45b58d6e16d213cc7351d3d08863b4842f021a224a0fbc17d13de00c447241f584f2267c4c88949006e243c110801703ea07dc08789df065e252c3bb832902d2342a4cfc0370206042444988ed04263f824cac63b12ab1cd46d04949929208544ca890f006e25524cac21b129300dc4a4820512f20394109890f0cfe26545bf897e932b03945f04991806e086c10a890f12ab224c082904a929309e411049479c7a25d213cc0370426224c06a80d7020a275c7aa832904f21dda4a2c0d501ae3ad24a0c41508421ab249ec4ef1b711ac620a84210d6124ce24288f70abe20ec520883102520f4c26948f7890a2c4c26781291e7d22f626884cf0256321245cc1251479222e0868877820a224a217c105085d090e32382428f871ce431d8b308f53372c6848b768e9b246c0b981cf0eca245c488832d121a1ddc37b851f092a05a474d85530b1a10642a888550f921d6471d878912160d1c5f44749873e18ac54780ef01fa135c60846ef846e3e0a365c8770c3a21ca2e1c37f03a50fd60cd8a4e877f0f3c3128602873b0644721434980aa0e741f6423f885a17520fcc4471dbe1b2a075c2d106922e32006c1f915ea306400689d6817f0b04328821b1b761a645b285bd0e1e0fd405f8099047e170a006c3bf03f203ac0a28769001a140c377842f201a002c10c807d20da3afc3a4801104ba09f415f8af115f6029a3a4c21900fa41b400583bd0ae62a8c0c5896b014d1bc610c807d1dc6385475f868d002110be171842e801b03ac3b481f9077e1dec0a086ef067222ec3b48749001a08644ed84bd0e52125482d86f103a91d2649984bc8de32bc412e88b88d5301f401e86a904ba09f2377c10d020a4032336c69117d5153e2a28b76877f00c47ad41f983f22b04075854f13f21e8c0a2866d128a26bc1b7873905b62be4612832503521ddc5e583bf0dc22c7a336c03113d63c2c1a3834912c6300445b8777077e0cdc4828edb1d4a05a4673899a8a9f26bc8008dd5101a19b2237c099057e37821dfc6a71ed50dd6329821b076a305a19dcf0d1b810a8611c8f6e81131b5439a8ab30c222bc46c6808882371c8426040eb958e2bd455e409b8ef605043d38ea080a709941944041841a3ab2018c2a101360cb44b3833512560cdc4848ba1117e0dd43e1833b039e0a8404d8ba1066e0cd4495832d12ce242445f83750f860cec0758a2100620afc05480f91352277445e805307062e7c0208a510ce21a8c34e8a11143a189c7198ee9055a2c344a083a70235010607c89a9040a086c1768a110e3601040128b5e86770afc48480770ed228240f181871dca059443882191dc62ce419d437581d63d42122c20f1c4103ae04d82a101d60c1c4a440eb81360a845d08d9d1412073c029838301360a845d08335125633745088749143a26a44ee88bd05661d3204dc09b08de03ac0e78fe515a21e945ae854f1d561de4338832d070206dc6948c610ad234dc2d340eb813611bc1228ed1065a03aa1a5c5751c1d08d639c823506ea0c0a075cad112b6014c6948383055a115c07c8cb9173e32340a38953129a222c13582a10eee3374338895d01d62c344a080230237082408d4245865a11bc04d8ad1049225820e1c92d12b20efc5c640a38d261dda04dc46f11ee1ce416d836f064a026c05181c306963f0a051c09b039e23dc16d82a106de30a423781451db609145768335123e309479186a70f51026e150846f11ee0b6c1b7832518521ce402980a31f862be4612809b06960cdc47e838300620aa408c8d1d0fea09043708c2716de06b40538b1f163a01ec7ce434b8f4a2d74723879b163a29e204dcaf905b60dbc19287390f461e6c29581ad14f2029c58e80db1e4a026a051c8f706de0b6c39c82a108de3b6c0518af91402046407c81468147014c47b834b028a0a842378245098a0cd41b78aed0b9630c439c82ef061a247c441891701f20e0c6468031055a04643788d1d0336088c2c786ef0145091616d836f064a06a4122434b91ee0b6c1b78edb08de0bbc49e834b049227021a5c17306963fb249ec26b1279250665c8cfd0fb61f7437887d119922dac011805a927b26e47f6493b866a1bda237c46f13ad135e29d8531095227c2237cf63067222ec4ef84d70e86)) (q (ReplayFast.packedGroup 6 0x224c5f8839707f622641cf8b77115e22d43238c07130d27c600a80130016273444089310a7e14ec29e853110ea22ec449805f079612a44f88cdd130d27c600a80130016220407e80ef009e012444e803f115e0bac4f887490c322a6444c43cb80a60054009800b139a220404a804f00922aa419a820510de337412488af116a285c44c8a99049a2df41e5848107f5285e44a889d007e0e7c7748d4d048a330a4e6c0150016004c50b89cd10e9285e00a800b002604244498f61066a3b1454d886f0e521c8451b49cd866e2242444c32d1125014e00a80130016224c029830d129d1c0624a842280a7222404f809d012a2f744e68f610e02012c0268d1d117e0054009800b05b6224c0be8743013e027404a804f060a20e40188a8314da124c27784ed162a15f42108fb100a51c0600a80130016224c7f58a1711760054009800b05b6012c026830311260c1441c87750eee26243388d1d117e05f44538743068e29dc49887bb1f623f2456e81cf0e022214457871107063934227861d04da175a53bca171176025404f809d002a004c00582db11260c1441c803115061ddc3ba833510de28dc24a81691d360ca42cc827b1dc9285e3b28f60939b222418089cc942b005400580131102274e018824a939b222404e8095013e2f7416d80150026002c4498feb1ec2266604f80150eee0c8c76d8ed91ece108a4c3c335110920ce39d8737089e20cc45f41c38386231a4bdc0611331257e191832705c629e2491c0f9073e273477449018b9e128c38e444f930e285c480844f116228544bd832d066a257c491861f0eee37544e94a4b841a2c3251bc0a319ad287e5d885d693cf1f2c53b8a7291bb086c7c048d38a12401a289c81b1e41113e50f844f13ce28dc52588dd0a26234a53bc24519752946122883a8a2704040838512949700c44bd444f91a6113c51bc923066a25ea50fc901142f0cdc4bd444f92f6113c08681050a25284e0b0832494231f5c43647718f461dc2500c645160127e63ab85330edd27ce3ae8a7693b711cc2808ffc832704840a38bad032628ba0dcc1210372051a4e9c6931e0927063388985872e1772469c95f065a25ea43bc07d1a79213e3d78af500bd206e65883c1168a004240bc72716c51eb66068d1a8f3b1344267811f1e7d1bc64ef8c1905821bc221ac625079e10d23bec3af1c91194639a8dae826b04d40ac42839832277c3b482830ca11d2e6df85d68e5b03e460e876d161919463b4818b030a01f40b288928c5318ac314803712fd193e24c84e3167a15c402f415182aa05442744133893604cc27446378dee1dca30fc1690312264c03e8c3a829f0bec17b81990259034e0a780d31ae117ee1db83af1e0d14b6280852d1da2260c19a892b0eee1a9c34985148aef0d54487452d8a02160424a8a270eea29f467d87af0f4a28845088627117e12ec1cb832d15be259c106892b0eee19c42ea85af142e0cdc5e78cef12111456211801b002200641c78393097509063258515159a0c1c1208d9d0689145628a87251df114561da8aab03ea130a120c307125e2b3444889a50b721cbc01b89830dd222445a0824107b2124c3be82d9129509062dc872f1b3232541208bf2868b25b402f898312ee00dc4bd83db1c7a380c4ba42d986b63452088c75d1a7102fe352869118ed00de3d6803681131ebc3d0812e806f25f43a18a850ca2232401b874b011225b41a28da30a0e25d44bb89730eea378c4c040898eea02244bc82d913ad02263ba80bf12ea1d0c542897d0ca200dc4648c190112140c0888972811326041ef85150112275a288c057039a052a044c341011225f205fc7750e862a144be8651006e13e4183851112f202fc4ef45118e862a144be8651006e13e44bb84f312e6260429e88c901f22d9a1e4c0f11d750d5634985fa868b25f432784fd061200da037c1ad064900de3d6803700de1d44390872d097a04ba088c0f916d501be037896d11921eb401b897d1bfa314c3a8897512f61c84399892f097a37fc4b9406f8f5a00dc4be806f1d7a2b5a037c97d00de25cc46480f908e626146fe83f912ea0e5c54b406f8f5a25f40378ad71b4e3a043998975125e190c4bb897d0686353c1a088ed129602264878a8d0de101be09787ad0a2100de5e0852d068a05141e4806f12da00dc3d6897d112211cc04483550226044406b80d50b56078c55f40898f5a0222296c97d00de25b43d6864f079214463bd8e80879301bc4b685070a22143427e88c912ea25cc4bb8de31381026e197894a8113252c199864280df0c1c037808912f21eb44be80bf01350226183892f0b8e0f7c01b808912f60f6c1e4857712ea0c2470181130222035c39687ad0eea3064296809a8aef187c3d683cf178210d60928d011b621e7426a43c980de0d12044c06f01120d161aa812e81b321dc476408992fa1eb432883df11221b5404483d91a8603642bb82bd0e0e3bbc63b868d013503664be86d50e5e1eb43cb408992fa1b543d6806f06121cbc32883df11222cfc31b8089058a3bbc63b8d4306aa1452037c30907be00dc1a2806f07921eb44be81130222036406b80d50eea306404d8c432072234c76d8e9b065206cc12c843480df0c1c0374355806e1eb43ba8c1913ae026c082905c81371eb43ba89de80df0d144be835512f6140c4c281f51192) (q (ReplayFast.packedGroup 6 0x113a2fbc6cf089d17062e0844e847308e422745c58c62113a2dfc735089d16e639d844e8a6f1cbc22745178c76113a272c635089d136e31f844e898f190422744698e7a113a211c633089d0ff631c844e87bb17c444b43db8be21b821e5c617089d0e76308844e8623183c22742f18c26113a08dc60d089d044e36a844e815f182422740a38c16113a04fc5f10b8902762df844e80a716e4227404f8be20f72026c5f10dcd012e2f88656809317c41ed40218c5e113a00ac5f10e81004e0be800d10e1002e010800b117e05f4448400b804222dc00a800b0026224c006830910f90086010804b112202bc05180150016004c7b0833510de2c1c66e88af1da222d402982c905de027c04e804f009a225444e8015117e0dec3718351142a01244cc88390e4e1c8c4e68c8d0c2e069c22740a39122005400580131ec20cd4051886e815f224400a800b00263faa024c5050212012204ac5371451012e44880150016004c4a740498092012c5704021802a004c0058021066e224a010cf610042044c0aa80150016004c43a81130042055c00a800b0026224c4c3809f013a02540c58081015e2f7481080a3084502be00a801300162222010c0151072002c00988330042229c08984f11132124c0578053002a002c00989311ec21ddc338811b116a1a74345869b0d2a221421188af078e08345508b448237013c0258dcb0aa613b439d8737089e2bfc45f41158e6e0ee2057c00b0026005449883cb1071008602980151072002c0098931024a008407283cb028d008600a800b0026014c4988839024a00841e5814a80430054029883900423c2a01fc3d3106a08b2010c0150016004c4988053107204943a18113098a146c28b802109a215542a98a35022a21c425083df068e00fc45883d30e6a20bc418879f104e1ad436a88b507be013c0268895113a19046cc8613115e16b43138cc309b617543798427075100fe00a800b002624c40298839024a1d0c08984c50a36145c01084d10ab6154c51a811510e200fc18888af09b62ebc2d7834707be014c44e829105e217f4529871d039a02b405785910df222d4329811b072e175433887670ee222ea08dc04f00920ff408d879b0dfe1e7a188c0151072014c09287430226131428d85170016004c4988021146a00fc268855b07be013c024889d076a0c4414885fd09b6193452983fd015a252445a8eed09821a24234870086232ebc029403f80a617dc5d7402180a6005400580131262045443883df024a120c38d8b8d05f60e742ad84c709ca07340a3814b004202b405785910622113c113803f0d960ed4260403f8e2e120c44e803f1b6213041cb83b5115e2c5c2ea84311ad10c46089804f009a1cd41888d990d6a1b5445788b50d67189c37c44e58522227401f87db0fa20f2c0a3814b0042016a1e5c1cf11210e76029871b171a049417d82910916123438b8483002a002c0098931022a21c41ef84d50796089c1fb839d188a136c07a814889b7014c010802315510e7644a803f175a0e74010881287ef073426d402b965600ac2ea43cb85220f7c089804f009a225444e88b107a61cd441b8831100e0c4436a88b5045a36640f588af0c4e330c2eb43119c9a0fdc260411580a604942ac899f09a21c6c38982fb1aba17f435a88b10c823932089c4e501ca0f2c0298015022a20e400580131262227401f811305922aa4359877b0da2229c09281931e160bec0a48147052207ac0558023039e0d9c6228311091a0342368c737146d1ace1e58015022a20e40058013126222fc36886b3114d13961e58015022a20e400580131262013c02589f1114e13942a9858d036e071443a8a370e6e285a51bc04f002a002c025801314da13a444084831aa9285e58a818493e30f2c0298015022a20e400580131262049444881cf14ce052c2c880af00a604940e781470296008400a800b002621c4518889d1e160d3419c8a5311762ddc4dc88b4939b03d46c546d180a63c2c09282c905f60a4444a803f0ab2267c1b18a670b1613440e687130916357435a85fd116211646428e4d0d720f8464188b50c5e22ba21cc0f916f50f2e00a81151072002c0098931139a229c1e580e50da210e439084bd10651b464538f0b00a510e600a800b002624c408a8839139a229c1e580e508722a6c4194439802a002c0098931022a20e44e688a70796039404a89f108721b440c587770876108c34980848da30054005801301e221d221cc0150016004c4988053022a20e44e688a70796039404e857b13e20d1c3a1809f012a22ec2a2853d10ea2a0c44984c306a221c43cd879f0f7a1b440c58439084527c608a809d012a079a4e6c0150016004c3598833910200c444846b3809e012c272855300a6027c04e809514da36e439d8737072e113c45f8b1513e62f743598bc710662c3c3c4878b117622d417b87110eee17d433886950baa22ba1e5c053002a002c0098125032605240a380ab0b0a1344517871b091a0bec1488aa9004607ac6224151824206f40a34115802a002c00989310092012c4e6888113e2056407281151972054429e88bb11260f2c02f4151801627340098049009627c40ac80e5002a22040278b7b095a229c24181510e6e0f1445f49f1802a004c00589cd110224c40278049009606dc4f8858d0b22154c22884e5114e) (ReplayFast.packedGroup 6 0xc44f6842f0ed21454086807d1d7e33c467e806300220974086807d10ee06240b081e701822aba031c03113da043403e83c50e860ef443b84c115462ecc4b581e70906124c1ef80a908d6018c4fd893d007a1564338869f0d4a081426784d11436283c59583d30246371233cc7430cf20cd47d8892a8cf31d0c19a8fb1078a1bc401887430cf21d32378c05f13222392030c33900c11326264871c80c3017c55b8765025e0d044878c190de21da42178221112601f410c906d10ee06240b087e703ce0184354468794a21a1a55bc76513ad2ad600b800f021d299e1e08aa2932b0afc15c80a692ef16e41eb8dd8878b0f144bb429f84361a64323827f053e1c1a422c819132e06121e2c3390789118e2e082331329109e21383a9108a118a469c64d16ad1cf6263873c897f0ed40368a6711a6085410e804f142a124c08184be9567348c78643958b7a0e52558c02100a62552538c3b51ac229c42604aaf84323132550c0530e55287e29b85c114c205c2099c3d702650fbe3d183ee8dbf1a5436f4a09855a0d341c14a078a2e0e72502c4f10c21144e20a8512940716cc70e49ff841a189c33f85dc878b0f144bb49e386c21b045e189aa838305340a481c1165d24c62e0893092b73b2c585822d023a33a2498c46905ba1caa48fc2ed11fb1c6450f43c5940e0f141748fe8878b0f145508a07123e0cdc47e8fe51fd2281c3bb87411baa1a4c68b861f1e4509d67a683971c120bc2051c5bf0e562c7c19283230146182c0b6827512f6029a48fc7771fd219c45028a030c4209ac35186a713fe3e1c2d785d5072e2d14196895b066e23f43b48d16912330c424f8d8886f3044c28b87990f2e1c1c76381b3134a0a5c1bb837887df044c44883ee878b0f143ba8a068797088c1e54255859603f407d80ef04aa317418b48d984e209b437a43c5878a25da454c20d01ca2c321e2c9e31152281c1e28a090062236419b833511fa247c6ea8aaf1fca247c3b482e3126207240088f8711112abe1e28335123e0cdc47e8a09006223647f287691fc62f144c989a502c20c8c12c80a69153281c4f183c519f62abc4ff8e99123e3f94503803111b20cdc47e8dd50ed23f8c454893102ca0b8c4c948a980fa07244544aaf99ba3fa2550caa10e8605f44bb4aa5824a2c2a550ca0715ea282254ac74300192a4e6a680fd0719097e3a1830912fa237c0be800d143908be170825f045d05c600b825b0ed205c2355c26b0d552a0e554812501ca39ac2684a8188d20c0a227c4930b721caa005c00b089d187e005861e8bf7002c2fd4a7b80163e2216cc00b05b129de0058c549327002c4c941d580160752535c00b19dd299e0058a8094cb002c82d4a5580162b9244bc00b112d1f9e00587e69477002c6b242bd80160af251bc00b19e5268e00589a2942f002c61d499b8016266a1c7c00b071d0e560058394883b002c20e4a1580162a9220fc00b083d0e4e00583928827002c20949f1801630fa381c00b0e050dde0058376934b002c57842bb80160aea4cbc00b157d029e00580a68b8b014c2e285ea929f08cc1ce493d877a10f246bc92d11ae23a2293c0430a4d24de2ae8cd30b191ea627884e28def03c46cf45f18016128443a8faf132d11560058013119a104c20e841f0ef6017c22a8013119a1dec02f888102ba1fcc00e40138016104c20e841f0672244c009834918b5004e3a180128a2b0d2480644558a0a14521a4c893129e224c19b800b112600c44408393072a21444118385071e21d46778775132e115449887b1127a3b44280801d10f221c4434862d1b9a228c49b872b069211a222ac00b112600c444088750eee0e4c67784550e860e544118385083a16040e78147066a21bc37b8fb119ba1dec6c48873114604945548121023a21e412284f110b61ea44344455801603944cb43538a2e11a411c82f086930f3c6e786bd1bce302c2da83531d5218142db811f0456200442687c108aa0d2209ec13d09d1127e2f8849e933f17c464d444f934a113a377c6ef089d0d162f8834493332ba422746518ca2113a13cc279089d1f0e3e1844e932b2654227495592aa113a4c5c5f119410a86150844e930f302422741a38346113a45fcb85089d1196232844e91772fe422747f58fea113a45bce97089d22d6634844e88f717c423d48b19d4e113a457cc63089d229e571844e913b2ccc227489b9ab6113a44ccdaf089d225e44d844e912b29ac2274891956a113a444cc47089d22167cc844e90fb28ec22748399a32113a41accdf089d0fbe1f7844e9067377c2274827956e113a0eec1dd089d204e557844e8ee3262c22744b7896e113a31ec63d089d1d9e582844e8897112c2274741979e113a39eca65089d185630a844e87e70fcc227473b9b32113a39ace1b089d1cbe62c844e8e032d9422746ff97aa113a373ccf5089d1b866fa844e8dbf2de42274117822e113a36dce23089d1b5e55d844e8dab359c22746d19c26113a367cca9089d1b2e5f7844e8d13354c22746579966113a320cd3b089d18fe628844e8c77322c227463995b2113a31acbf7089d18ce5dc844e8c632954227462f9686113a30bcb1b089d184e5a9844e8c232ac4227460f94f6113a11ec23d089d08de11b844e846708cc227423b8476113a1ebc3d7089d183636b844e8c171b7c22746098db6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10560228fe68677105419d400b89ca002a2d0c67f141504ce27f81328b3f191c603410b8a12042a2c0c5810f7116762c087b683cf16040f3451b8b02146a2cdc5810f7516662c087bc88fb160423e44818b0212022bec5810af915ee2c0857a8af316042bc43c58b460f122cbc5a7078916562d283c48b2716841e2457f8b560f120edc1db0789159e2b383c489df13bc1e2456f8b3a0f1227dc4fb078913de27b83c48a1f143c1e2447988f20f122b6c597078915ae2cd83c48ad3167c1e2447588ea0f12239c473078914b62b783c48a2b16641e245058b2a0f12281c56b078914062b483c489f315b41e2446d88da0f12233c467078913863d583c483c307841e241e383c60f121f7c59307890ece28283c486d31ec41e242e58f4a0f12161c4f907890af628183c484c71ebc1e241dd8a020f1208bc7a30f62045a0eac6a10cad01864b7805f00c222bc307413780360064008885080c325bc1f782af135a08444ea813700be01844e584470882077413181d513a1098e36d87a3110a26920eec44708820aa435989d10db60dcc15e41d58c4e098a09bc05f055e26b42638445088604dc4b7851519a224d4389875d08d208e4267895313860b6c1eb84f703ca1a2459e81dd013a214425b81d483cb16e41eb82f0826f0abc4d6852d137e11142218b9d055e26b429689bf12de00c4468806d0a1e27743d2805f0b7e131c1eb88130ada2bb409b864f0c7e2a641d981e5134a0b92157c96f04222754161862d00be34ac67c8671055e245c1d5836913950fbe19689528757086c4cc42c385860f141ef805f13a2145c1d589dd02261eac51f883307b20e7411b86d1014d0eae4e882c3078a1fcc4fa42c38b020b0c3bd8116858708444ea844308820b0c1cb83ab1ee227421d5c9dd042227542c0805f075618ac4e583ef13b21c0425f43ab85860e5c221844107cd0da633d877713b10a8602f8113088a110c38d82cb0592133c4a98935138608e41508c2709c23472161c4450afe26fc221896f058623441b489c3099e120c1d5457f8422275422184410afe272c2f3c62b073e0f9a2bfc21113aa017c272850d13b2014c22384410dae179c4e886710c5a1bca286c53d1a610eae22284410b1633c40bc84c1021223d21b4c4f51b710d1628683c484230c2446887430421017e02f89d50612234402f821192de05f400689dc80bf101422284430882017c38c87170b5e16dc4e5836913ba0eac1e28345135a189479b89c307ce0fac012821113b2399c4e88641075a20a44298409080a1114220858b19e205e42a84211804a0e5c20284450882162c29e89bf075a124c41684c10ffe0394176834104210d161d583c5088a11042bf89bf068a276429e858a868b15fc4df864113a20da44ee87a3068919061d583c500be16bc4e584470882188469886f90a7a276466e8917055e25ba2bfc05f0b5e272c2d6844708820ed42bf89d10c42192437946079b12254a2bfca010d2a1a644ec84bf8682245a23dc509097d0eae1b489dd08f627443d583ab122e2c1c4ec833912dd11ee1b489dd00be16bc4e58447088218844b786f9055e245c19c8a8b13b10eae1a0877513b10da602f871119a10d1602f85af1486272a02fc05f139618741a2405f80be2744310834480bf111c22183450c0e189411189ad06d21dec1d5857f00bd0eae468896f08f6045a1b4c9dd0c820eac4df8369174919061e2864111a219e6161896e8c8325bc32082c10c1d19060368a890c1f0cd448b457f92de0ce419b89d90f6623d228ac35120e511ee01883ab137d10be6dc804e8757276c48c804e868b110c22385fe83ef1a4c444412f8eee375454f411780c2017c08b81f702fa28840978339066a0cb419b8ba11cda258c48487771baa1da4217869317b621c4086861e83771da45328a6a8347114c2a08590825f1dd4030811702fa2e8208bc06100be25fc464812f006e1ba40d187b9075625e4183864b125e0b2408b834516c2141c02781bb0ea1045e183892f0a6e183c08b84f312ea0f640928af70e750eae0d1898100c225fc01b89830ea61ba43dc83c500be04bc4b4888f11920c1c49783ab022e22fc4b684f3183e25d429985410ab23c2c092878506c614446f243ab878a260c01b8345075639f44ba4465928e25b2110c35b08c9068e3b2806112fe00dc37483c5025e068c197833f12c623b43ba87770e9e02944458a6b15aa36b426187290e42125c4ba839715b6224c1db896d07b2116c5db84db0235068e1e2898300c225fc01b812f00be243c23d822112c61d7428a8cdd092a1dd43bb89790e9e19c425d8a6b18d60e5c1aa857f0e560b7449789bd06b625d464381a28aff16b42e0861b0ba90d56399873106a914562bb877686ab26f44ba422184421ddc30f835488f7243c097806112fe017c7aa87770d461a9c1aa84950eea1d3c4e28a9b0976285c0878ab5078e38dc06a8329064a09640d9837b0afe1ccc344847b0e55018e170889280c31454031874300c226040978fb10eee1dd448787bb065e0cfc374869b129623b46858b451e4200d475f451580c61d0c0308981025e3f244bc80e51f621ddc3ba890f0ce21eec106833f165635ec37e8aa911da24bc320888a88d72eb4729406380c61d0c4eb8fb11f85018e19a80610cf2017c3788a23078a073c19689651252) (ReplayFast.packedGroup 6 0x3f346e184311909215602984e51682253c20e47f98a12289a3bfc77b0e86071a2fcc431090a12ac60788bc8aa3061401981868a871c74094838c899f0874469443188621632265c22305ea36941ce445980a617a220cc6b91bca31b420c858b0a86074a222c6190d92196c2eb84e50a2e2832179c71b05e61342216c42d05f50e862ac87170742133a216c4cb0efd0e8638885f91ab9071e4298774810f3c2c2ac84c520623f3c5178add0f162c3c09587130eb61d6435a82f7099e088c14983cd0bfa0e7422c86190b16021c2228093117a1b5c3e88805085a0fb402c80010459021e2ac8add0eb640c42628fcf0f161d64517812b161e0bdc1498713099e17f422c858b0b1e088c35a83cd073a18640948f11010e38440e383ed085a15fc22188550aa212a41d087f90f8910c6059858a810f021c2ac84c51f9e2b743c588970e261d6c3ac84cf08b20f4c2c5882f1062143443384310df61b2244bc5591ff5075e0a381d7029122262bf885c910b0e94378487180a60c4242cc1170ee9214e08b859a90a31be413786f28dd7193455544b58c4e19ec71941f9879e16bc1cf84b517ca2e242ff8b9316220f9c0cd8293162e1bac0fc44038ca611cc20140ed8c560e7c2ea8ee70bba351c38b85b3004e03b425587cd0a72152425f484d8a2e08e43704845820e04044384841880210cc1ff483b8c4a0f3c2ff483383c6029a342c3d902350aee15d870a889305a476d868506333d5c3b488331eba20ec18c832913260964224818700fa01dc0408881014e26840d98e368893039449c88d506320ca412c82c904d60d1c4c681b7132e409c05484490492293c4f4838315520ab46c5820908150c663b482e306323754440807d04322ce413e899d0e063b9241dc7691f5e264c1719035110120ce7ab836d05b60dbc1b58eb5014e1d0c7ae807713de1dd46ea81170542166c0f18ee4905b0b943ba481f8ca61c1a407c4730801192632986488fff1cdc27c879a8fe701ac127406f80de1e7a3d0c74312e605f44f78f5d0f421dd47ae42af88d20aba3f3c2591342029c06180bd1cb200f421b82848f031da43c047e58ea6321a3f0c16910891f7e295857c8fbb125451347db9dfa30dc0c447cb99622ffc00c46578b72124c32b47c9939217723e1c3a90f7b20a422147bb8d26269a3dcc2bd04c61d423dbc7a512e609043d9c74f0ee91ec61e7845b1bba134c26a8055091a156c3d7c7c508811eae35a811a8f531d0c54247a589421a1e044877483af02ac0eb400b80161a1a0e0c00b03811d360058a928e93002c4f34745801624ca387c00b1985169e00585a68dfb002c67544d78016135a378c00b1481069e00581a68db7002c5d146d7801636d21c6c00b07191b46005881e83a7002c0e946bf80161d1234dc00b1c5d1a56005880e8cf3002c3ef46418016324231fc00b1ca918d60058d6886cf002c1b346338016291a0ebc00b03ad183e0058d068c0f002c539454d801615322f3c00b199116ae0058d26881f002c207457f80161f22286c00b109912fe005884088db002c3f2446380161f82223c00b0fb9024e0058092888b002c3ed4443801620ea220c00b0f95102e0058b2e8813002c5a6440580162ca21f8c00b14a50f96236857e855f08e444a42a198ee006400d801108a908460b9810e83f70d1c64341378a1e11d41fd4091918600c4487408b8d7e0aac37c40618016216c42c8831109a017e1e885b48017017c10889d50116272c150808b139608444ea800b137e110c22080610bce26b2030c061088a11ca030c061012226b434d82af00c2276425f86348123022c4e5821113aa002c30789be811f13dc271408b8c82108c2058409080a0244047808b03f622942dc83d70c2608cc22284f707ca277431f84f909c6126424d8393096e04da0fdc00b03f626fa157c40b011602442028409011e08444ea844507e2274436888ad055e26b400589bf00c225bc3da803111a207ec452805f112d111603089d9001614344df43f180c2138434d400b8b56190433c83b707e2270c005872700c22764222844300be170404e88510bf60d0c47a810502ce3ca453f43f189e2002c392805f0b8235d4308400b8c0e272c00582a18da22742005c69500be0abc4d683fd076e002c03089d9088a111c2208e8919e2162c4ee81b70a8a044c319895508c61f0c15088f50dfe0fc41118851126a0bec4e18105024a312c46846958c8219e633c88d10dae1a5233cc67900151b5e005806113b2151436b460780c2276422284470c0e3a244ee46d79c9223d2303c2af135a017c3178205076a014c03089d90016111422186950a8a246447a89c31c92234454184cf066624d424186068d2b34c4005c00b07ca277427086948ca3124c328805315651b4603089d9088e110433d86270de50f9603089f480170184157805f001626b44e8847307ca18d434dc9f513b90f9603083e4897f0b0425f421f8926087a34ac9d10017102c20484050122023c0458211055e017c4ea89ad03ba1a546958627001622b234ac2af135a017c03089d9081610242028091011e022c338867b115a1a2621180531601195e1eb87a88b27165406185928c9311cc3874641855e26b2307c4430882179a2e1c5c1046607922d5c21113a9169e0c885c28b4b0abc3a445a38322324a289ccdd0a25)) (q (ReplayFast.packedGroup 6 0x24840a1877711a61b045a24143879624844688143124a18b41ef86d707b22474050890b072e0eec82b87770ed6021c22d892b07ce0f3c2df86ea8ed70ecc3608a9a8dd719c42f185df0f561bca31bc5bf02350f2e1e5892b11a2050c492862d0dae24740a280a11216244444187750eee0b94338845b121e28c45928be30de60ab4220844701261f5443586370dd60e5c1d184c11ac601642418ddd0d9a19845eb46eb8baa351c2d786cc879723440a189250c5a0f7c36b83d9123a0284485877f07662e0c4878351079618de0848fc2879702844858ad509862a6c25e8777072e10dc39086710baa319c78b86650795050e36b891d07be234437489df0dd624d4495877f07660da40a186368dd7028448588d11486399c1b4808712551b5e56486c18212245a21ac0a11216234427783b3123a10d446145e18ed61c7216ac2d5177908ae37a822b0de5137e4808e32889b0b546a544278ba62aa21f0c49309e2237a115c0b50d29028605089de827f088c601823881430c1446180a112422344487813f122a18ac048891b12760b6c3a18fc30eee1dd43388117124a08ac495859b15b6109c2d786bd1bb617541f086f2884f11a411c86ed0d5a10dc19587710e4a170461a8105021a21ba195c4ef1b7108ae41681cf1b96116c2a98b8f0de504fe1828091123624ec16d890f045624a47e1877716060cac495836f0b9611346188ed918ce0a6c781813f1a390cae1158929060a024448d893b121e230c050892111a23f0c3ba8117124a1ddc31383df0ce20cac64682db0e861dec2cd8adb03ba137c2d786bd0baa00ac21386f289bf11a411c84c70dae249a195c67116060b6c1a3837d1db63b642e583230dea319c14d8f03027e1fd468e86bd125508d646882350eee1dd43388117124a189c37a86c1052a24ac1c181cf105908d61568859124908ae19c890e81b717fc301829304550286050885913bd028618280911236028424a89df11a61dda050c0a11962277a050c925121e02843bd85c71276036c1a3836b0dc60abc35e87e512521e2c2a98fc31d36333206dc93b05b60c942e3890f13be3f0c5ff816920ad028618280911236230c49d82db121e24ac39c836f127a253c050821d0026125c6c48c3d0bc20c8c14d8e851a39028649d892b06de1ce416d86eb187a0284191829b1a3a036c19240a1927a24ec49583050122246c41a873905b630f44a7836f10de0f044a98c270142099419581ad14f2029c0868b9a8143028411a813f09be27124a9c99f06451bae49d83050122246c495893d129e0b6c3928483092e124c375886f123a24541ec83c1116217b41e78f370aa6134c6138119046a262a4a7c0170b7a08541188d1f1b121bac1178d1d09260f6409f88b103620f6c613493d9c32277a49dcad1121d24d64dc89248b87131c2e149338b7a1baa493c93114d6245e47388f5866e243a46fc3d70c22296c0d8857c91a71a3c5cb4143892a050a367c4850ab21b3a468c9270612243c461817d001a24aa45ac345116912460678125092122fe09c84ef14d922b62b3852e915702743374897860a23844bf817d001a2882407c653101d21c6102898490cf08ac40384be901f01b4287880e90970db405343998732181a3ffc6210d7a321c38886008e271cac3cf84950af51bb604e8665089e1dc236bc7250621196e5a28775078e15bc43b45fd8c9a29c22fac4970725114e19a8348889b0dbc76d44458062128412541a58e6e13ec3ff87970b2616541bb89a5054a06921a4c44d065a2584492833712061da41a489e90062237c1258a1d083200740e488aa86931da43bb893b0c3e042408285f3021a0d2220cc1010b9626941b8837303be2ff21fbc219020e01f40e48aef00210e8611186190d6a17d42dc8870811b023446081251afe23b214fc3b314b102364eb808d10b2240a046c087011a23e41d98a5911da0cd44738f5519ba1ddc82c88ff0ce2271425d86270be20e5c5ba8740811b051404688ec810f021c1a8836306c20b243bf8ccf05de34b4179814507ee15641a183a10a8214cc22281b70b1e106474486b506b60d1c3bd87430b3a252c476897d13be29ec160829f04b225e444b8638888b1dfc17983f70686021c1a8828311d910b6246812909a110662ac846108321b5c6ae43f7810e0d443bf8980874310c40e9858c85e70bbc1648d2d0efe333c043836106c615641d08e8906861ad4216865b11aa04941fb82f3175e134426a809308a6088c38b848b079a17f4402886b0a820e741168de503d6111232dc3a10efe156432d88a510cd10b6216808706a22322216c42d0ab20e847448087098a1d0c09282f309a20f7c241851b097910b61d083430ab23a2417782c91a5a1dfc667808706b6039455483410be6049421681eb175d17ce46388c113521bb2216c55909a212341fb82f30292183c02a87c087430bbc1648d2d0efe021c1b083630ab213143a188e3024a2f341fb8baf09a213544f6809309061c4c4028d5d05e617f41ef851b109612f2179c559024a0fdc26a855905e60d841b18c85074217cc2fe842c914b370c5f883e10b15196e5e6853d11c5114e043836106c60d442ac8c210b1a10c42c5865b03a6114c0928cc10c0d225e2ac808705e60e8430e842d05ea17f426a48678ea6021c1b083630ab2121429e82f31f76) (ReplayFast.packedGroup 6 0x242c48888830dea0b245b4817f032a111c2368073106e21b41d086cc832b0d3481b417f837e0d3c1c1407385260b242868cb90a6208d46db846d032900b6468812112421ba43bb8941002a0ee4050890b065a19c40ae892b1222220c63386590cca199c0168073123a0f2c111817f122a064e26386fe82ff189c5928db31dd22f8c01382d5055a07ba039c627164a28c40398be3073e0ab45f8846d0c8101ce313807317e217540c98e3280e712143138b25074a0e9c0398a09069a0ab437a86fb0526161c17b82d311ed01ce6f988bc805b19641dc87770ce204844688627164a0054050890b1222220c5c98257165616bc102802b0baa0e5c1d2802d123a28c46f98441085a0912016c9150142242c090825707721ddc3388b251222220c262802d0c060f4441788371ac611b41a782f6805b0054090815d12561cdc3bb86650cd20ee4196890d0dd202441118d1f00da0cdc473903310de041c01e8073134a1204193879f02fe00b21e5c8d11242189c41c83cd07ae245480b8dd687730054090815d105a24aa1d0c5af175e180c72783d10d6e04a40f7435f8142242c6a68129072e204c48e42fd81520acc0e88461134a11fa179cc7b0f8236dc1af8aa884af28cc114834d1e2d08d616b81fd869e0be20f7c2c9175e26ac0cc8447088220243e0824504ad067e0e88d6a832b21b411386cc832714ec298874c8243005449284a10062092c4dc892a802b1dd400a81171249008609081950aba067a00ac91b00420cdc2e3832d121a028448588e7199a32c400a8169092a144c48a87f9021a24644618a17123a2b1478540218dd2246c3ba80a11216234449086270eee19c40c986ad004210dc48a82c9066e239c7818e49123a230c5c68125046a27341a8834f12560dfc172814b164a0fc20d1c3a9005200940a641938eee19943ba88d10dd20cb44868743066e239c0c987230e520b841718a6b10de043455183b7006a24540c58189036e15bc18d8ecf0b35064e48880a112162344490832d121a1ddc19b88e70592199c33886271db220741a381ab149e26ac11181930e561bb424985af005624742ea8b8d02560e5c46184051bee2c941d94193868e1dd4196890d014223443a187210f1e0dec429819315be29ac102822e8327028448583b309de230c785891c819741142c485870bf212b4065812c82f740840838a1682f306b43ef415b8de60a3434a4143935e1dbc34184be82230e3433c40eb9006110202ac17b02f2051a010c143002a24840fe890d0eea1ddc08b89250d5a10dc02a82e5065624ac010891c80ab10dc0a188c30142242c16488d1139a19c431583df1222220c22d86f30df61ad41468055092630d40728aa902a2082406f8d210d29037e0e78b2500df102c0a340559186028448588d10e86247428d82f31e162eac25d892b068e1c94394806f0e250086050890b11860494468891111060bcc1b4890f124a1ab41a88c8d084a28bc21582fd0abe15841498b80802b24ec48b80211256005402a84930e6e1304086810510de16f48264055804224ac00a88d10286230c1ef874300aa12ec28d882d13bd015624187210142242c48e812507be0f645d784d304460f3c39d4021802a050c461802106560284485891d024a35fc48740218142242c468801511ea239c043891d092636e426080e5021a041443780210b7a0b8468d85eb0ce201546338697124a2bfc272405589263dfc26e872a80430284275890a802b0284485814311860f7c78680df125601540758111124a00542dc8021123a0f6445d8351121d005605088d112521c8c3a180151cfe24340508143118624ac1ef815b032607144738f7f0aa63bac76d41938142242c49587530a3e068c1a188e71efe154c5e38ee10f0a163c1b186c308ba34920adc49502b50446050890b11a2050c4618f0d01be24ac07589290ea6015424a83c107760f7c3a186e90d5e064c00a86bd197e04442a9890d0a5e3a6c53488e713e213bc0e2854e8327028448585b9123a0494585890d0c62064a075c0550e46037c495814307be0284468874301d6243470c877702de24943388adb03de16e41ec885483df12541ef801515fe056e2778567185a29a44f840eb8286230c050890b05a20d6c3ae80eb123a16e46438e191249015606f892b092a0f041cb8143118601540ad89290e56177c3bb415b8286230c1cb83c1092a037c495805502b6243439585bd032705bc437415b8142242c0a188c30ea60f7c168835b161627cc07581190aa62474276804900a613941104055858e285c48680a112160d6c075891d0eba244417c8ecb0f0e1e2408c83a10526154c29784ed02b60f344318b1107d207bc02a840a81d702845c6890a81bf12541e083970286230c06f80e5097203ac0c9872b142e24ea0fec32d121d064e24a80a11216050c46183df00a616f4024886f1bb238dc48e8553024a3832075c0a11216234448888830b7e1cdc312891d024a0f3c70582270452064c26981491622123402a87ae81bf0f0454d80df01d616fc21a890f05ca2b1a075c14311862a6c277891d092a140429781fd134603aa0fec143118616f4395899b01d72434050890b01d6243a06fc49507820e5c05088d102860f7c3a1851b0ae21cdc29783b9079a012432880df10de07f455889250c5a375a0a1c9df0796))) (q (q (ReplayFast.packedGroup 6 0x18fa328cc2f014d18fe0f68f7f14dd10d639f84348c6f1ddc6ea86710d260a842ea8397167518c61a88c86892f124c24b85f507b21cd449945f98d3200522f2c357044a26aa146c6fb051a1bca0d2c4f903490dde39c83770605178e3238aac8bbf04946fd8a2a8af7078414140e381ca038a2a7ccdd0029085e10b80148a6b006c00880190721134e01888da87ab1d0c398814102fa25d21e2c3410437086c00a43ad8c5a2f8a1b2c4bf10420d92056c5331de627e2055c5411a65009622d850d0c0e20bc1ea8b1107d602b401280ab09a62b3c1d64095812a222467240d38b8e13bc2498c2b197e1cfc5d5855300e6087c4f8843301a60f12289cee10862111a275c73105861d4226ec3cf1c82382c092822704521ec2269c67b17c512e664f830289570dc4191428f88623b84147448d925e25d401b8983010e25fa23fc5af073e0e9435f445f898e1fca11dc493047511761988e26875b0e1c3de83ac8167015c1f580b3029510fe245871d0a4a3cda21dc3cf1e6e135424581230c0d10d62778a5a87c30f842c8440d8aae36aa1f9ce9308ba0f86290858e879706fc0e8844686f711b46bb43798a6212aa16cc4ab0912121c37842d5852a10fa155c5bf06f108ee27782d8822b076c41940ff9c2e0162048cbdf08f90106020896d0eea0f840488973002a03fc1b4877712fa04544bc86ad0c4e19c40ee820d0f92083433880e511162aa44978b2b05ba11a411d86ec822b009c1bd40ff87c202443a18973002a045c42980ff076a0454155888a81ff25f44b983e10eee19c40488969111e05cc00a89790d5a189c10686670cca19a41e58e99155216fc07284c704f22e9c08d822312ea10342eb83cd05aa00a438b85b3146a03fa1e5c9790eee19c44978c310e720f2c2068e99072e130c835823907e510ae1588b22881b189c1d043cb81ca0cbc1e5895c87d3085449943e791b22aa21f0c09112e6010400a877d11921dd44478425022e25f43bb8bff0ce225e431383cb041a0e8407480f51406175a1e5c627149502464bf8973008200543ba8af513061edc4bc896d0a0e00dc3b2884f04c62324183892f1d3202444ba8d4f1e16252c1a380a50b96222c7578892808301044b943a38c5a116c106867f161a32ec1d085d716aa278c37d839b074616cc158863f19021f043c48dcb01d2169a08ac81b19622d1426087cb00360e4a020c041002a0454072888b055625e4314820d123d0aae3ba837b0b7a0aac3a7824085571254429832f12963a6c3c6904c822b010400a82ab072e0f2c25e87770eea19c421b81170e9e25f44bf885308b618b41f383ed0df61bcc1e6805105521ad41d08e6919623c3440d85e50bc6177c3ed824f0c6e059c1e7889312ea08c427a811487970e5c00a84950eee0dec33889790c520e8610685dc855725a444783df02e62d1426084c30e4a1c8424987770eea25d43388d0b0e9e116c4bf851b0c5a051437d86f305620aac35a837b12f208345958b0d0bba175c65d877107360e8c2d982391be603fc216892e86f72ffc6588c7684431d741104041802a1ddc416877504c60da44bf897d0c5a0e8465889790ce2083419780410bae17744a58719072e0bb407284c115461c8476c881d0dda06ac11c823706f50e863ba836912fa098c4bf862d0eee19c400a83cb17fe0e84454897887971dd441683690eee00543568c77092a0f2c54d8a6b03ea16f4197894b05c2413474d822f1db6140c180837a87970fbc7bf809a8773117c37d43a1886e10ec261856f03150e0634d836381f23ba214dce410d29044642d81c5059228b414d8dcb0a6a04442b2435f85d603a43a585d70a820e32169c55511ed0ace5d8822a804306f41b18020853707145bb4091892625dc54d809082ff14ac090c1ad0af502863748a8d103d02462dc83e0802b243c00a8ac680e7124c27784bc804f07743ee401582fe1ddc01388d30a3e1a3c00a88d107720284485832d121a19c4090815d125602444888883066e239c40681690eea24740398a31048e014c2df880d0ee21bbc3c98a7b02f63b6a123c62114e905fe3bb80270d1e234c00a83b90142242c196890d02420574495809112220acc164833711ce20340b48775123a28c4039837d02fe1e4c3c789a5112a206420280e5048e2aa20bfc169101a3b6c5ca872702f6285c53d801f080a1bba039c223053626ac1a38326805b198432f4027802a23441dc87770ce204840ae80311242189c592802d1b663ba45c98be3073e116c01382ad1a8e0fb437986cd14220162016c02d084a0ee43bb8671024223444908627164a028448580151222220c039840d0b620b4c37a817f0cc21aec226874885a7248400a88d10242189c3bb867100e6351c1d38cbb122a0ee459280a1121602444888883055a0b2410482d30f820df417c8129024e0d7c2368ff70b690b4e09082ad00e624543bb802d086e0ee433888d11242189c5928015012202844858883105e111c518891d07a216d44094073922a1ddc0168437084a0ee4338812111a224843138b25002a0284485832d012224444418073055a0b245b4838105a6111c518834f046a247417b82f90c82204c09382270f990b4e164850d1a82121c65c85310a4a03bc6db871d03e207ba039c02d084a0ee43bb8671024223444908627164a00540ae832d0142) (ReplayFast.packedGroup 6 0x274c48481f712060ae447d8513120a16fc477887f16d603bc1f6882c8573012c25089d3121216fc018805f1182144c48288ef10fe0ae4479839f1a9a0fb417281a487db0e7c313803105fa116c2d2887b07d90ae6263806d09fe0f5c327884118bd07e61cb8812835b1d7c5eb41218e221d8444285d880bf3da4476404b9eaa23b44e789070a26241419a82e912060574484804b015204841b788e90eee19c435188ff1726017a090c9cf120e1ddc47689cf120e0cd4174890302ba242402580990eea048415c873911d206b447d80a90a262414310887f0ce233140fc805e8243144c48289cf120e23b419a82e912060574484804b035a23ec24285531e6e02a4172878d02421ddc66282db0ce2017c47441ad90320afc04c8737057215c40d6887505c61f7c24d841700f61a9c39582850436027a0d6c2bf043201d441e86c90509012e02581ad11da273c483833505d2240c0ae8909134a029c15c8723172a0c8c0b6840485731e7c4c58776809706b447680311182273c483830d066a0ba4481815d1212269440c8513120a1884477887f05721f2412c88e906461c8c171879b10ea0b9400f80650eee33142a782fd009619c402fc05f165506b647689cf120e0cd4174890302ba24244d281ad014e09644af41ad91da273c483833505d2240c0ae89090aea06b4193840584ba04ae42a8c5e80bf16bc28989050c3a23b451982c916d223bc43f82eb041224641d285d308fe1c7425685230c02210c52784050256049c3e086f1105e017a202c8ef10fe110469f84051062017a421c37d069e091c4214601946618044d586b7069e181a48cc5af0c3a38cc257867d0d7d012e2d7861d14660f7c8088b93073e012c10286731a9a093c11181ee8aab155467f464985821922435c71705a91bb652e8b2a8d931a9c62f45138e860c2446088ed001a05f4484440d866a23b2005c937001631c42ab840d052a144c21880930f821b4443581ef044e1b22005c443187224dc28685130016307459046519152194210bc2170dd9066e0cd856481cf047c0738146821f096413f40338066043a426c46910991e9e37480370f4e1d0c0be8859174124463ed8edb003107f609581fc8f4f0c243d386e9006e244456547a78dd200dc3d38917866a237a48ac8e3006227b2488c6e9152a00da467c8cf006226c200dc9fb0ea627f200cc01b0031243e1db81dd09750d6616882d706b12316497893900622312269c4d313c924361d3847e9217073430748cd9976177454785d90cfa135c2d982d88033006400880138026233214bc29d052e09f2269c4d312f1240640c889291671f8445948f5948a2c2231bc4370975005631b80148bc7178c00a426b84d62502020c26b00811eee3dd801485770aec00a47e78fce005220cc41900291e063c0801491cf3e5400a43f787ee005232dc65b00290c6618c8014916722cc00a42e985d2005246fca9d002907de0fb80148147028c00a48dd943e00520b8c171002904be097801491b7265400a43ab87560052413c827002923664bd801491a7308c00a48a7914e00523a0c7410029112e22580148ecf1d9c00a487d90fa005243bc877002923465be80149187237400a46b184d61ac245ec9450029187e30f8014817f02fc00a45638ac60052121c243002922be53b80148d531aa400a45738ae60052454d06d002911be23780148cdb19b400a459f8b3e0052124c2490029222e512801486eb0dd400a488993260052441ceb5002921be771801490c709ac59647478e8e00520cbc1970029215e457801490ab375400a483d90ae005215bc2b7002907260e480149073416400a483384d6277a380c7010029208663580148ed31da400a402f805e005240fcae70029206e65680149033300400a47f99cb200520b7c26b02dd1fde4d080148fdf263c00a47df963a0052139c27300291f765e980148fb7309400a47d5978a00523e5cb3900291f2657c801480ef01dc00a407580ea005213dc27b002909de13b801485730ae400a425d84ba0052349c69300291a46348801480fb01f400a425b84b60052042c26b01090996135826484cf09ac133428185020052040c081002901ee03d80148d4b1a9400a46a78d4e005213fc27f00290a1614280148d1b1a3400a469f8d3e005234ec69d00291a8e35180148433086400a42138426005215fc2bf00290b0616080148f6327a467d89d312f9097e12f845314311ebe1d386f0854b0a941ed47ad80a22e7a229c45312f91eae1848a208f1f13d43c7425984b200523c7c4931b7229644e2838e8eff0a4c14a89aa87eb06741fa447b8c9a11ea13ec27d00291df6182892e8ed71d6441e41bb837600523a2c8c1024a23ea389c487208a1fbc25f46ed8f5a005236bcd730b1d1b067e388fa82430c94191899f163e04843cf46bb8cbe2322357c8c9065a231c19a80150cbe23941b78c01066e230458185cb0fee233435389b28d5b0b4438e41ed8eea0b9447281ed11911a66164862716d232ec8128b2b0bae16cc3a243b98ace1652158c2b107711a5e5fd80148b530e945f385a88cbf3a2c47181ed0c7f1dfc0be45c78ef6071a0f6cacb0eee07b446d86a3066a00520f6c3351f3e07b400a87770d2637541508775061a171c46781dd15360cdc2f945c783da12542e383df0c7e35b459d463f87de)) (q (ReplayFast.packedGroup 6 0xa646af87270cde0c2428946318d56168e03e854d843222a2289c59910661a32246c3411301006e53d82610e4e0a6433781e1028a006c23b867104962604561897288ef1a3c349868b049625e474c897c803710840ec81e10ef615f41848a7b04c21c9c14c866f05b61ca43918b35009239d400d87750d16166a00dc4970ef6006c374868d113e123200dc77b0ffa021c4ba801b0c6227da14cca7b03c21b4c33282990dba0294184859b0eea11dc2894523925e24e40ae89428a27097c2898981068221ba289c15d1eb5125e0be897e88ef1ca4170815714d5085e1da8027042d0b561fa85a31b9506be0f0803281bb313c1948327035e03720cec2d5033a08aa0ddcc190376275a1e4c7a704bd0a5e3a1817d12da38f41ea412f898604460848032814b044451080a5170e1ecc51140a593060f244f78b871446044451087a7143a0cd4196833712ce00cc09780a5092a29aa0ddc769037629ac2fa810d00fa21dc261811500760a5a214c10d0d510f86349801887930f2447281110f550f26018898286f706e40aa81c1038f385c1f8411187c223940888ba10062071c1e441119742071c4f781110eea29f419b832d06f600cc4b3812f092a3a6c1f78a6a879329f43ba411185a63b0202dc2c905da07140a680230dee04741e481510412103412287c10f8e216c08887d30dae118402d440d82a20b2417689cd07021a6c104815507e6102c1f8814887e7073470b8b9e87db073470b814c85a70cd416943e1838e260c196837b12ce0cdc19a803303c2211440d437b865a259c19b833506571da4019413389fe16e409942d984120b2412287cd0f82110441b8801069e08d451889ab0c820f442da822c83a30b245b486271a9a233410487cd108e19cc33e864105b10166313839f0b4a2e446a68209048a1f043e9805903a20fcc3878b2485a70cfc0208032838f1d0c5c381c714450ade2e9815483ef0cdc01941cb9162139411c805308d220d45a08496834f196c54d40258d7200920aac77f0dea0a2414589aa81c705fc19240af8ca611da051c39719121baa025c62d08b62142019c40d11da0ce448380a300661dd441680e280670554474804b11f2241c05780330a263d5441c87751122214a0aac90702aa0ba44814155809623e4483815511da1ba419688eb10721dd4071882d056e23040d383df0066144c48280af11fe1874476825711de21fc0fb874505a6072c5d7814708c22c941f082271e7a19f433984be856f055402588f90066144c48280af11fe23b419688eb10721ba43ba80e3105a069c6c98509166a0e5c1d78a9b154e317c10282b685a723b416488fb03fa02bc47f88c10e8a073c4e683f1029507de0d3804b174e23e20d3c77b10fe00cc2898905015e23fc30e88ed11de0cb447582570592012c47c85af11e63ac40fb88fb0e6e0bf40d38ac91181069e22d81cf034e372c1f0834f06f50ae6236886083ef23cc019804b11f210441cb84c082ab144c48288ed015e23fc01985af0c3a012c47c88ef01ca0cb447589cf120e0ba441c87751206038c416889111d22aa4104820f0eee19c42ea83970976037c0aa88c081c7240c02588f90a26241405788ff006616bc30e89090b3600546ed84ef03ba1b02057c40d11da0ce42a78906811b325c2a684291e9100ce476833505a623fc289890511da00cc19688eb009623e44e7890705d220e4481862711fa0bb4072877713821302019c0330a2624144768339120e153c17488ff0c4e240a019c9d70066023447482db1ea9023642b88ff041e08240198729058e1c9c15c88ed009623e42898905065a23ac17182eb10ea02bc484808d11f61dd442984ef138902be43f88ef05d2240c19688eb10ae23fc071804b11f207dc416877710aa27143388c5f164a147c06f88c10f1e142447d88f303fa11fc22d82230de61ad43b8403381c60ae4476804b11f223bc01988e913ae3da417580a310ae20e448188ff11321cac104820f0b5a1ddc3ba88550ce2317c2ea8397168a12ec05782e501be414446040df839e282406f40af8a2623b402588f91212214c6bf83b306561d12019c0331206028e17489d6806708e410280e30572144c476804b11f21ba416988ff13ae3da418288390f92226439585ad0eee1dd442a867118be17541cb8b450976028c371885309de07741f7856f0ad60f646168e37073a268c0b68033049a1942051c36f163e02bc05140e388d2038a169c85713ad0ae67aa840d0e81038e07188e88557124c5024133898e01b42e18133142904ae3aa86750641012e4eb88ed009623a401883051181038e28989050b7e16e4484808d11f5017e16986f08097012c476805f11fe0cd442b405f91da012c250833513a6242402f81170d3a0aaa02fc8ed00be0cd402584a113a624240fb812b0a26241402f88ed1206189c25089d31212012c2df877505ca0bf401888c1061a0cd41648b6907da23cc03684c703ee0ae447d81fd0e8223bc43f851f08fe088c29183cd1b862f942a9811901c61e7c305864f064a1ca4297464f82da268c46d88d9014d038e02585bf00be1d044d28793057e1dc412788d90e4a1c9c10288751346038c17645238b7e0bc41ce8793014511fe4d58baf069a04a43a4840703dd028e3a087250e4e0c943bb80a3134510161568dd114110fb602f804b0942) (q (ReplayFast.packedGroup 6 0x14ec0cf41ef859a001400080070006074465d84d7094e0e940cf871d0a4a181a03dc88b00f6176465d84a7074a1c74292857f109101e619b8033066a092412f82cd03d20cb403c892d118a01ec00d8419006a08242d988a3007a07cc03e809704a2078203cc3350ef60b340028007001a0cb42a98337006600c41fa89ab175e0dfc1be834d08ae07bc2df86210b6e01e430186b7099a1c4c096871d0fd6149441f41ef93560d1c0f4879f0d6a01e430581ef0307153c4ae84d30036060a0f7c0050002001c001862704121acc65d846103dd060e4ae84d3083200f443981070fa901e62db807880f7153c49f406f80f610f4438828480cb025c46d807504320a1201ec0a7134a284a006c00d1eb60b4c2a7400d866a003201ac259095500364f2800d11aa01bc0c180350b5e1874196833712ae00cc3b488811f5e019410c807d1f9600f475182608307003446a8035001a23540c1832d12ae0cdc3a0803311023ebc03e806504323f2c01e8261086e0f0a01ac035014a0cb419b823d12ad060e01a80a5065a0cdc4ab80330e823ebc20c888100fa08642a68fcb15de29ec0f0818302d21fda037c7a113d5003601a80a5001a279401a80a5067227b412489ed00de00d40a5c82d014901be4f6825f1eae073c01a80a500de0cdc1c1803305521da40a5888100fa086413e88d10fee203422489e105b63c2c49c414b8b96059418c406f8c4e34140e783471032052c03782ad14120a5419b89390dea00cc58186710b960984440414b806a02941a38819061a05140c6834f175a24e407280f105b630c43e4803312221f8405382990b96020420980c10fcd01be1a3830d006a26344508409066e0b2401989cd0b96220403e814b04120bac037414b914210243138cbb155203a400f898d1142102422081ef15521f1417a80e50b66052c2ec821900a2331a01ac339066a07dc16c895713da0e1413b80350102234445488db022a1f3a01ac2d912ae27b401a83510ed21fdc150869306350d4616c8957089205f201ac38513da0b644ab83690ed20b6c17188550eee24e401a869306a201f44ce8383036e3b921c2c63f13d90da64f682d912ae05f413b82a9067623444ce8169063211241938a1704b204542a842778426086422a82e3066e00cc0b2832904b209dc08a818686771a4c3bb431b86460ca40d5833711b600cc437816508a90bf612e88aa85e3126474a42d9861a3d62163c4e10149009e01381dd076a11cc3228ffd166e14d419d8725168d0ade278849307fa195c1eb86110aa604642c7814b08a22fd214cc78112ad09e627c80a484c3236c437409181221c1212bc495076612f2126cedb006508f620c803283fb062c01941b18d22239a0cac7531ab9064e11e831082ff24544c0417b8a06297a0bcc17913a60d8c4b6417992f2274c4f240dd86d21dd203fce2d17160b4a00ec8cf12d9006e17082e3003600740528f5f006b104c20f841d0542244a00ec01d00360b8c1708035105a244a01ac01d0eca0ce42bd401d85c60b8400d801d061223c200ec2e305c2006c0b9801d0be2220200ec2e305c2006c209841f083a007405288930542403200ec03505c60b8400d82db11461ca439182c70e4e00747af8912803b208c1c2838f07220c3412488c3003a21cc449862703a20e941cf83a710d20bf4036807f01ba03bc3bb82ed197219c42e781790c02210c17c8119025221e427f84e882f3189c4118385071e0e4440984c710f20bc40fe822308fd03761c2882303a20e7c43483a70c4e0e4402082ed197612a411a8c4503de089c11184c705e101fe0ca8257055a131c4a44041874e0e7c15b82d8806b0b8400d82e3066a224a00dc035061205fc00d817b020e01fc00880dd0e461dd43bb818510a6199418d879e806b0b6c0c9824d02f205fc02084a1003605ec083807f00220514416877519621ddc0c580a506d21ec44bc867108ee00d42918969111e083463a896d0d32204c4ba4193861205e44bf417f849a05e424640dd81ba05e619a824c81bb09344198065061225fc16d824d0036041c0bd807f008200440bc877519621ddc0c583ef0a0a25e43388669006a05641068db301ba30cc4b64179803605ec083807f00220c24126817f12da064c2be817910a606cc19386690ee5064e020877b04c209e467085a1196225e20bfc01b02f6041c03f801100ca093439384cf12f205fc27f8159036215f4130819304f330543b941938ef61e446708e99032505fe020807f0022154c0bf857912ea1dec13083270cd219ac3b98ce11d32370c1e686ca84c3269418d8e86849b01f4083801b03060c7c7e581e191b6086413e401b94f6168c419801b14f607840db87290e4e09343ba87770ce209840208117109e25f42cd827917fe133c008896d1b223a6a13cc9790dca08345b8860b046e09e44b6426180360cd4126c1c910aa004200dca7b0532006c12687230e4e08dc28b8310849b093400d8a7b04c21c9c14c866f0e4608dc44a8630849b29ec1308727053219bc34586930d1e006c0ef81e105b61c8c0b9814504be08dc3b883111f1a185426d824d014a092c291849712d2223c4bc83a312d909364d2824d0c71006e53d82610e4e0a6433781df0e46006c05289a51abe144c3d1868f0d26097c19a86e48a2729ec13081df003602944d281e10e46) (ReplayFast.packedGroup 6 0x20e0b980828067061c0194189831200ca0c2c1850065076e0ed803283c7078c01941d983b200ca03bc077006501f603e8032820f041c019410d821a00ca0efc1df006504060808032820b04140194081810200ca0b4c169006506060c0803282c7058c019416182c200ca0b3c167006505960b2803284c31dec2cd42578ef61602125c77b0b3909263bd87b484871dec2be404d8ef6013211ec77b0dc502963cf80a4846b1e5c05242258f3602920fbc799014907c630480a483df15d405241eb86e202920ebc373014907462b880a4839f182c05241c98f2a02920e1c6d90149044e08980a4837f1e4c05241bb8f2202920d8c36f0149069e3d180a4834b16fc05241a18e6e02920cfc7390149065e2788a6283173f1421d409599c602520c1cfc50f3905c638b86be82bf32ac0eb402b8b5e00aa09bc833037504c62a385a8825b0b8446e41158506275a084c62d172103f614b814081bf0e1c3e140cb87161c4a060c48706f102f63a98786815f0d540a04097858a02ba049c2e102e101ee160824280f301d42b940598b7606c2022c5f90bc5010e4e9800c808300344b9402d9302037412f4023822a00ca00dc5010149005639f813b0a5a139a009c335066e00cc016801b004602940be8743007a004c3bb804310aa0f82009c335004602940be802d00361d0c01e8337006621641a4854f065a2574313833b0eea214c42a8019092a0104082810d0026016441080150b5a1c442d789310e7a011202cc4ef03ba25644a88b831262011680981c280832a6c0ee81a68047006c016833700660cb419a87770d261a9c00c8af5007a010c4b1802d066a0cdc019801b065a1ddc35186930d4e006457a803d008625744a68041092a0d2c416869d0ce20d24694802309820e5c2ee85d504120bac10785ad0b5e037c2df892d0e5628ec43b846f03cd008e19b8033005a0cd400d832d0eee1a4c353801915ea00f44168041008634a434e83490d4625744a681cf092a0d2c33880e5020a04340a3814d161a004c08c8023040a082446d80df125a0b74118873906ee1cac03b820104f9010e3b4861f020a043420e40418066231c2f9861e807b003401881ed0002238200dc02d066e00cc19683350036025c03b8041007a097434988db050100f619b80330036077c19a8077005a0cb40208ee5008600b419a832d066e00cc00d8041008a042401e4045801a0cd41968337006600b400d80410832077c03b8ee50ed200f457a819702be0394083800108260e3c1c882e5034a1de47d48485095e0e7c51c806d026d01060a289630faa0424000824b0295006e0a2802d066e00cc19683350036223419d8041014a092c3ba810910a6095c3bb86a718c10106016832d066e00cc00d833512c60cec124854f12c22574313882d00023e34084877710aa19c46308495168a0d2c1cb80a70baa16b42d785bf0ddd00d617280a4803700b419a833b066e00cc00d802d066a01040b48161014e00d4021c0a510aa0a82020c3370066006c19a8769028a0c941948997134a096405280a7049604c443b85f0805b0cdc0198339066a30643b4802d1f56006c02088890ed205940b08913014e01f412c81e080831da47d587d4805b0cd419b803318321da419c89150082010c489807d10ee06240d08045017a030c06081e10ed20104021891300fa3afc12e831f063a343c01687f9085101163b489150082010c489807d031221dc0d0854d014d010e17188b2808304340828912805b22bc46983e280030cd40004003808601145d788868003032c03d800d000e000c000833701fa00b4020832d00f101062c681bf059234b401882eb06fe12b44d58a4f208a07ac17987e8805b0004003807b019603f400683370066000c01885310a76092412f832d00f2057c1648209041e189c696805903a2174c2e784a3164a0554020842d025a26ac527812708da024c3038837100a00b41e885ff045904b61be834f0dea00b430340fda0f20032065c07b001a001c0018001066e00cc018832d066a01e41648aa91a5a0394065894d119600f600d803c8197003407780fd059200c40c1858d0862162c11a837f1356293c06582f30fd20f2c0968229114a23da065c225044e11043f580ca830700340018337006612a4124815f03a2097a03dc07b000f0cd419c8f63001a00c44718337000e00ca000c33900020cb44b2800d0062238c19b8033066a001e4e987691f56006c0528419006a244c53d807d031500060068031000e000203dc00d0062001e18286ae800300340018339065a0cdc01980310002001c12f833500f20b24696807b1196338c4a6801b01ca00f601a87d5007901ee00680030ef60cdc019807b02bf153c4ae84d30ed2006c01a818280f70b241fa83370c4e07445b4807b02be067c59284a9084d057e1648441088e118c3e287f105e6217424480ef0a6215940af812901a101ee3bf840480f300cc49688c511ae006c20c88a3006a072401e87bb00c9001e08b8916800711140524001859a001c00181e9001a0cb419b80330ef60cd4124825f00f207ac0f882ed00f60fd41138225047a1c740fb8659080e198432e88570002189c69489b509a610641fb88728003000400181ef164a1bcc220858308b620a47f7423d890e12142528565033e0ae20fbc0070006149442484630afe))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0c19142bd820a04344494037815e02240208d81183220cc01b82b9820a04341958892806f02bc4198c19006e25e407e808900823af454d82571e1a130a12bc059012617d48324197882225d206cc1b103ed01ae0d88953032d00de06c82b90caa022407e8e811dfe00dc057898107be19ec2d7861b13f2095c3aa806b1cae175410780de80d700dc05789810cf6186c2d784251b36036415c86550112010407e8e811dfe1e9c21783ff07f201ac240425781b200dc05789810572195433d8333129603f47408eff13f20c1c4978309068223242d7896901561dbc2a282bd0d6e095a15ec2c901fa0224020896908861c742418491138a12f45278105068e240212bc67b015627e4199861b06821bcc230861b0dea16bc0aa8e4f056a089c40888091bd2143206cc0af13020ae41a08333129602bc044804101fa1e9c09b8d8104ae0b143918721055a271406c84bc857301244b680370c3602240208307125e0c244648e0312ea03f40578089008200dc4b4888f09ba04da156c25b012605a4194426381fa02240208243912617d408284bc81fb022402084f30a1625d446488b901fa00dc0448041057a141c4b680af130213cc1ec8263048625e433d8307125e116c5d782230daa1ad4379426381120104283896d0c5225e4121c0af091a03f4044804109e6141c1ec889d09b6014c5a088930a6e02bc4c083ab017e0ccc524894a84831a0443341978362029207ec3070112010415e84f312ea00dc283896d0c46142c4648969111e137449740af8112010401b8eb305b2098c057850709e61192057c0fd015e0b6404480411d66098c18387a9006e3de432a896d1c02251a07ec0af05b202240208eb3060e24bc3d4803701fa25d472d894b032e01247004197815e03f44ba82d9011201041208eb304c60c1c3d482b9055a1c9c24f8323065206ac53481970a56090a15cc0890082124c057824112f20b6413182b9041a1ddc6d689c50aee041450b816911262984100832881fb0b647598263060e24bc3d482c3119102be16c8089008209041318979060e24bc3d488c90572083401b871f0e460f5407e80af1e1619544a58347055a2e54191885502d21fba16cc089008214dc26d87b909b60c1c497808900821ea44648eb306320b9416c89748633136c183892f011201043d488c91d661edc3bb87750e9e0bcc4ba82e5824a156417284d10d6a38fa179c4930c6e087a172c1250ab23c2c2658bae85b3141c24989771b590b162838b6c85731dd4183892f18f2022402087a9119200dc16282b912e90b1616484931be20bb2156c0890082141c3d488c9055a1d441628c790a510b1604480410a0e1ea446482ad058a25d41618a3c858b0224020850709262e9c4e2872b01ae0842161c037057315640928f30855b0224020872107aa1ccc25e892f01ca3aea152c165112505ee12d889281c30384395414182d20612070c0e1064904f62058a4f175a057a044c037027a25e425080890cf60502044c13d12f21d0c54288c901f202244b686291dcd0506343898081130c2401b813d12f21e944c0867b011214f446480f91c69031e297817b0836006a044c3450caa04f44bc8309060e232449780f905920a9415680890282019e0b088db02d205940338093112601f42a680a703c611d4063406780ce024c449408981121d441ea854b0c85022625080890a510ab610682ec854b0d144a582c909420a940448c18854b1d4474083d506b62e320a0c345060e24bc18488c901f219540a08975090a2d7c1cb82a5009e0ffc0288bbe854b05044ba8485061223241a28307125e2d7c1cb8655116a1d04152829507fe0fe403384670ad2141444981850a5e22f463b42a585921ca41928347171905061a28307125e0b241848655027a25e425080370e6231cc0448eff130205043a082a50e52126c24c8393110612dc63b42a587ae25dc16c84e282831d4c2d78c2b09061c7209ec64b05720c24464814104c626046c08c19106604f41628307125e0a944ba82ad0e4a126405f85e8855b19b415683b1115a31da156c5ef115a02fa152c2c901f212145bd8a4d0bc104f60a0830905720ab43258307009225b4131883318323604464892f054a1c7c3928dff12ea0b0c2758dd9027a138c0b282d98a2a0612131c2630ee905063db89810572192c1a08d81183219b40a0816102d2236c05f8c7705770204142414186121edc4c08c19057625d41a0803705b225b422d82ad009223240a0853d0572192c2c58307054a154c49787250e4e13b419281191c550a9625085eb18ae1d1c1ae803905490b663db898106120ae4156864b0f4e0d046c08c19057625d4639830704ae0b1416c872705c60b84267889285b30ca4192829d07ba075c05388db0fe50b160b28169017e295215dcde3119105060a083d50e66271c49742b984361edc41942ad8f6e0ae402982ad099e14dc32587a708b2171421b82bb07ae13f430985c30c7a08dc4498665093631dc11e81d109c50aee1cb8309119203e454b8974857320cc10d42ad8f6e26041e2864b0f6e128422c85c50e5e0d7401c82a5091a02fa152c9810686306414cc16903110a5e11a82a504490a561e683d71e3225d2141c1070202224a0dac36d02c206d2140c5950b26076e0ed80a684ef078c2cb41878d1a0aea0b9c0f106f5) (ReplayFast.packedGroup 6 0x25a4172862711920b245b480c112da088c6258baf05ee13fc0c78357062625d40e984850252118405881ad02d61bec33e805e807f223c4b482e50c4e23241648b69018225b422b803f0186081410c8aa9197604cc07784d712ea0d642c8855500be1794636403f9192223c4b482e505922da4060896d00da0aa446d818d03b2017417c8baf06ae0c4c0388975090a2f940b5803e80e313fc09a405d85ca232422b888f12d20b245b480c112da04640ac84ff12ea12142aa8129035a017c25f85e50fb21f5c2368c6d00e2017405b40c388ae131c03682c916d21ba444781e1049e088c5d782f702320c4c0618975090a15542a140c389fe0f5c20080c302b10306313839f0b4a35340608109041209143df870f0fa203fa069c32b0506045c1718777112615dc03e829880f31a4c17e406f802603f415d8981055a034c12f8079028a26041a18c1900de18a44b6803702ca0c2a037c343151a097c037896d0696059616e82db0636058463b85fb00ee1a7c6c2406f868605943b6834b05ba0b6c18d816118ee1a7c238806e83870d7c586416586860cac0e18671069606c416e82db06360c940b08c77027f0594032841281a703f401b86e90b320b9415d8627130201e4156834318320d144b6834b03620b7406982db0f92076c35a816107b604fc15f845e869705141a4c0370615056e0ad86fa868b03f417282bb028a19ec313803708b61bcc35a80d306150ab61728273008101e64c0834300f2232419d80410323306412f8111022e0ab40314079867601044c080370dd216641a182e50cf62324199894b0222189c447807912da0eb422d83450de602c435a819101a624ba0c8c2c902aa074c0c8818f05f101e619581110a1212f439485f502c20edc03c434588b6372c37985530d6a045c39182348677260413982e48187030c24041f7834a07da18dc1b104990bf60f882fc822f0c6c08b41a393f21d2c2ee85d70a8216c43de81a282af055c0fe43378412243218dc1df02c10b1e16382ba844b0684112423f8c6e35ba07ec01301f905860b0823f014d01a60d78161047e236c053807708ea01a2170c20d17690b1e313825e81b306bc06c40fd84ee0d0407e82778296260207ec34301fa078e19b81e284af1d9460c41e3806e0ccc4a581e3061507d60ee813683c70cac3e481b105b6058419280a702ca01dc0f1827b1125076e19581f50432266c12b889283870ccc4a5832b12d2223c3a58def0ede26bc1028209041e0e5c1cd87570de20324449810d00fa2a8c03c88a905c103f61a180410576070c16380fd04bd070e15d831b151a25f402082e5066e2324491896d0ca611cc324870d0d1a1a7c0e18c77003609dc0ed8596866f1d9418fc1af02290c6e02082bb01fb03f44b682e50c4e19ec020833312960cac0338317119203e43968e351c66173c251831985ce178218bc1af05060612184c1870d2e0062183c69f00310c060d8881883db07b447142f39c5a2e2a172c03712fd0b860b080a6822f058411f811703f90b760d887da81b30ecc08880d88577004c4bc42698cce199437f41e18d4e0aea007c00f04d2078216cc7530a66155c14742c5810207f2135c15f19a6051a0ebc12505f505860eb8160847f07ac135416182c20c9208bc077014d024600987a7092e024411f897513020374043884d125d024637380130bee105c11f898101ba1a2c08b8517012108fe19983410896252a073c0e70de1050e2b0855f182611b4341823f02850a3e49b828e858707142c6422584f20892008c855021a01f43bb81890d2605a400842ad80fa043410c82c104fa0c7c0c441f7822607da14ec01312e909ee08681fc820f01f408381fc84d7096419142658936133c1c942638026260212ec2e304af0594192412f8e323ac206cc0d9025d094627782f2825b215409642438766044454d85628403130425e8d0d0ade07f2096c6930541036668681fc806305940c2400d8cbe00c400640d3833e036200cc01918ed033625082d2802f00dc100897d12da04b4464823103ea0b740f4800f002e03944b4888f04220ab44a5875d0596332c66c833313021dd42a7826112f2057c6c581190486080c12880cd068e1fd45c180d312e903363ae8317019a1e22121c2dd0e3e1704657830284030b740078017025a084410082ad12950806199813190b22602096c2ef0ef903f64bc839f006e25fc33d862b111e12d4098885f0e9a175206bc4a10eea1ddc0e48c2d05a615da057c077006502261db806306520c9414e83b512f20e5c40e85fb092a14bc0d9808904d61ac413287750402069c395830108350226031832907be02bc12d8089119214248058a9a811302246c040639336035c03140af86520ab413d8893020a0622044c03712fe25a43bb87750ce2045c4be8627074217742ea8577041e08242d687170b5e285c616844f0aa6060c4ba403982222b2201bc03901fa022402084c3015e00e401b80fd0112010425d8d81183220cc096803b821a17d201cc03b01fa0224020824300720ef454d8c768487090c0578d81183220cc1568262848702bc07e80890082365406b889305c2306201dc0370a6e02bc0448041084200ec60c883304ad00ee20b803701fa02bc04480411b023064419812d04ba00ec1db824280770f1c6b78d0d021a00ec39481fd04fa)) (q (ReplayFast.packedGroup 6 0x2602004c0790012004c15d820d01261ba406082c7001e19fc3be82f30d75002615d820d0126030455480e513fe0e5c00482d3137627b40ee84c280130aec04986e901820b1c106867f001e175c2d98aa913fe00a40aa882505922d3c74c80f901de1a6400487c7100a1fb4116814e80f3004c4b682bb0182024c33f820d1656004c4c084c700f224bc234823905a6024c00780c10dd20b1c15d867f16aa175c2d686cf03ca25d203cc2bb0182024c33f800f041a2cac009808700f225d4409839713fd030e37f826903ca0a8c11e40c1801e02de0be82e4814b1d74356409f819e051a04ec9b7023a08b428880ea812f1b0c33140938682097c03fc013026101e600780130576260435d82e105a501be1b083f080d706f40e6858902b5017e33d89f90c4e2c3407a81c280b7069404e81f1062100fe1658c3915f9003e035805f00b6232401f800f05760834037897d058e19fc03f406f834e1dd202fc03f001e033415d800f00b608344b4888f00d603f4020806f12fa0b1c33f8c7512da3a644ff8cbb0bae0e5c1d283a70b66204c4ba877d155203bc02f406f80820aec007805b00d600fc07e81a7041a223c2d2896d00de069408981f7012e08d40d980a703d6026a037c1a7041a1bb2035c2e500b70cd4007403f9066003a008cc6d0b21003e009806f001e338446f825e801f01bc07e86e900f205140078011007e24bc0cf845d06020b7403588550032027c178403f80220aec17280fd00b601e2008c2bb05ca03f403c800f0b5e0514037803f0082189c4b4888f0eea1ddc33885771ca2175428f8495040a0e5c5a280e5020a043444983ed002224bc0cf8e6504621cac24f80930a5e07240f781d10971024e0b1818111b609f2008ca3302a21a54123400f81fa01e415d800f002224bc22e86f705b606c408c87f48023016c172400f857603f41728079001e25d40d2814500de00fc0208627006e21543bb86710aee125404984c7002224bc11c8931057a09d426040118eea0b94313801112960b446a286c503ae0d1c1ab80a50aa606ec26540938a3635ba008c7770aee05a406b83250022018a007c2e501fa01e401f80410576189c037800f038a024c49780f1028e046422e82db03621fd2049c2e50c4e003c02dc969111e189c078805a801f124c0d28145111e1ddc33885770d260744616865702d2059c0b1896d1296024c4978931112601f413d800f0132079a049c45b028a0bbc53484ed079a351437d828d053501e601f806f01fa0aec46480b7012601e4060877c80d7067c16d81b101c601aa060c04115220b9431384c5009e1ba44b4888f0eca0c3442a80c112da14240368bb10b5e0b9459585d5040a0e5c1fd8b3b0902031441e8c7681830b242d78627087e104441d83bf1d620e6c35b8227081e18d43b1871c80f323240208a9105ca189c3a0807910aa402c63b8777168a2a6c33883970a12351c4b6845b02120a3437d86f31c2e1b3415a881510d9024e46480b712ea1df4548803f008213d4249806f138a215416484f509260684564900b0126206483181d1068e23d205bc06f007e010408887770aee2d1454d85091a1a055a01fc2bb01fa01bc05b803e814b223c0d280a50d6a0aca05bc2e512d2223c07c80b7018214fc7a186f7150e307477b82d7074e082429340c1911e25a417280b7125e03e428e8cb9028a189c06185af016203044a582cb17160e0410481711aaa06b438e86410a1a1bc418a8807105e034406d811f07a1030619582db03620c6c16e80c08187223c4b482e5016e24bc07c851d1972051431380c312960b2c5c589cd0d360e04102820907e625b40698975090a2dec0c181ad0b06156c14685aa81a7131c11c819f0c2a079435a81cf0e4e1bd41548775049e1fcc0df8ca71751030e19582db03620c6c03c80c182c20c942bb813f003102de07c8627081900fe07e82bb00de232401f877c81630e9c1078aa680e3077c0ec80a6807f0b943138969111e00fc038853f01f612b42598337155101c61728627119200fc2d78a33111e25a41648b69018201c40728283155232e428e81e9065605c44a581ad0e3a12bc2bf86f10a1a0c542e9885d01a2049c123812903363fec2234071807e2324447896905ca0b245b480c112da01b4038894b0b5e0b9431382c916d225a444780c3016212140d6871d0ec20c4c17c81290de20484175851c81630b9431385af146625b44648969111e25d427f80b7036e056408c82f90626169c38e84610162328c0b840c38b5e0b24104822703e60c3c17b40b788ae16bc5198171035a1c743b0831300c21bc417c812718da1b5a038c32b00ba224c03e821915de1f2c14c8c7680bb0b8c08b403f911e25a417288c905922da4060896d007e14fc7a180fb096607e44ba403f911e25a417288c905922da4060896d098e0694036803f01ca0a0c0f485c3116e229c4ba86b5055223dc5bd85830d6500fe46480d31296223c4b482e50c4e0b245b480c112da131c036803f036e017405b824f0552236c0c6807112ea12140d680c30efe179437c858711ed030e31381d308c21acc37d86b50d9a19f41ce8865079a2f2428640b7911e25a4172862711920b245b480c112da081410c8aa91976129c09980ef09ae25d41ac902500be05ac2f2876103a631b42f380b11a261aca02ec1b7111e) (q (ReplayFast.packedGroup 6 0xe944238bd881070cac03ac283016500c615d86730cfa003c004875d16160d6c66589f3196a032c0b580a504aa1734554401f801e0aec313801500860b245b4888f12d203e434d8e3300620e94514801e80ab003c15d8627002a010c1648b69111e25a400b81b7035e008c35d828701f22e2c34d8b9f0412385c09e4031802e003c15d80f905e60b2436d84de803f0aec77b862700aa307200bc017001e0054021888f12d2010415d80fb068600b4313801f05922aa46c580310e1201d463d805480eb003c15d875b090e12c438e4031801e005402182bb0082005c1a1802d0c4e03ec00f83310592362c554888f12d2002429c854902ea00c402a848901a20464093812912ea13ec2dc807501da05544b6822b098e18441eb86b50e4a046a03ac2bb0ba6353202ac2bb0412003c12287c10de21c3c35c876b196e1bcc05a860e80630b2415d8627001e0054021888f12d201042d786bd183628cc0188489089a03443ac812705ea04a42868cdb0f1500c615d85af0412002400782450de2202c387875904a6025a00fc00f002a010c3be4017801e0054021888f12d2010415d80090d7603cc1a1802d0dd2189c198894b003e0d8c0bc8b0d1c66083c10485cf074a05cc49787c9002e08e402a8539094600c4173817709ee1c744ba875901cd0156447896918f62dec51486f112ea196411e86148063003c00a8043057601044b4888f0d760d0c0168627003e0d8c0798b0d041e08240b9892f002e08e40bc84c71c660e942e7853909460b9c02a871d02321d643788617023e25d200bc2bb002a0104007804312d2223c35d8343005a189c00f836301e62c34107820902e638cc0bc86bd1836005c48686f30dea13dc6aa80b5051225d43198054803f19f4339869b0e360b341678d5516be14e43d740178576003c31380f30d7a306c6ed80b1079a005c5c5869b041238cc379890d072e11440bb87ad07f5005e38a82cd059e321c1488414802b005c00a801f0eca07d200fc0090026260414f810b1126090c5488009001e1ddc031825b10320c1435383290356236c20d87dd0132020a00ac00f016e00543b281f5002d005600b800f002626044478969002a0aec31386bb03ba002400f894b08ba0b2c66589cd0eee19c42bb849515362cec56f82bd072e08242ea85af12b624c4497401f83ba1ddc2bb849515362cec487808900ce03541084017802e00c41d9801313021ddc0048577092a08fa00bc01305ca02a44c0800f03da002400f845d005e1dd400b8777040212542bb40178012003c00b82bc803f25b44478969001e0aec00a862700121dd43bb8671025a094424a8975047e2e0c2b5856f07de1d042978169134605b4078801f11b62c3410480b9125e1f240538075185d02e607881550372070402b80c481530b9400a87430eca00241a1888f183202443a082bd0166008c18587651832002404984ef015102ce0fe818500fa0a92054c25911360dac0d4832681271d9409b40918576003c313867b0ea600242d786bd0fca067465f401584be0f24004800f05760b0424b80150766024c329806d101e100c1e68397075e0edc05488a7071e040c0488a9b0a6902a62d7861d154e08147ed824e8127005407580318686036200ac25f01ba07d41e48015061500be49780c11295005600783c9092e03ac004825f058200540548239005e0f641a98a070e4e1ad405e834704ae3a0c540402f8472002428b82c109de004c049825706861d040178893020a00c2054c2ef001e1aec3a982bb094216bc30e80470152095c186829d002625a44b6834310763ac41e786c70d86023461086830172157c0a18443016630e426440b9879e2f1c79b84d50916048c1b240a98152003c35d80490ea60024277873f14da392c08c85530ace2f1c770834704ae004c1a1826b0fb60394162801881530aec30e800f0b5e011c02487530ade1454725825701fa0d1c1b6836b053a02f43c480a700461b1c36180a9067a25a40a14015801e0f2424b80eb04be00544268469047202e407783d906a6281c39386b5017a0d1c18181a9064a095a077c4ef07ca0ee400c40b984be03ac1e4800f092e005411c80090582024e00482570686008c306836b01e9005600786bb00120b043a982bb094216bc30e8049008e02e400a829d002625a44b68343079e2e2441d82930d6a1b0c0468c210ce21a0c385845107d6015c0a1818a802b003c00484ef09261cfc1f2801509c6154c2b3878500321ad404981868173003c15d861d009216bc00482c10ea603bc12b80fd068e0db41b580bd0f12029c35a855308f202e418484950a5e0c7440f40fd8576095c2d78009053a004c4b68343171220ec01182230d6a03d612c82a681df002400784ef09261cfc00a84e30aa615b42b387850d6a1c2c0c3830681d7004c01640df801e0aec16489cd0b5e187407585330a821db4595835f0baa082406f8e1d0d8604745b98e8881d70b240078753057616bc38e8c21135e1a0c16c828f0886360c2488af30f060be2071c0d3019e003c06dc043001209ca06bc10f00e1034e12f800f008600241748980819f003c02182e480130d0400440c5888e11043e08803045a26da060caa5047625d203ccd01079a22ea004c0790011024e6dc8433043d01e615d8093041a31d403c4009801201e6009802985a6) (ReplayFast.packedGroup 6 0x2602004c009012d02a60048257012f069402980e7012e043c0818741023e29241c7400981520c1400440a980e6044c18540a385be28ec16d8043066602a200bc01704bd01ce009803680c7004c4bf402f8bea2a6c20e851b02ce0744297400984c600240178039876604da017c97100120d0c05b808700723e8a004c013125e260400483410d76004c4c0810f002624bc06a802f06860ae4009807312ea0cac78580b3068e008c12c832301da018a004c0b7002626040438341053a001412f810b020616e4004896d08b618b4051411f8106033c060411d8ce2042a001c3950005046e132800280b301640014027804e000a051c0a30005045e5f680028227072c0014111842e000a087c21b0005043642b8002808b0114001410b8756000a084c8e7000504162a780028207209c00140ff87d2000a07ecaa1000503ee157800281eb17f400140f1899e000a077c47b000503b6533800281d7075400140e98dbe000a073c4e50005038e4c3800281bf225400140db9162000a029c0530005036639d800281ab18bc00140d38c26000a068c817000502fe05f800280f701ec00140cf8cda000a065c59f000503261ba8002818b315c00140c19e1a000a05cca4d000502d66fc800281631cd400140af96a2000a054cd8f000502965218002814332c4001409f8c76000a04ecc3d0005025e5a0800281231a4400140898d1e000a041c5eb000501be10a800280cb0874001405f8d4a000a02bc6a1000501561dd800280a30f0400140478bd2000a021c5ed000500fe2f78002805716f400140258b76000a010c5f90005005e3238002802b0ec4001400f876a000a005c64d0005002600180530d12108c3b380c2800b1c04001c00f016e004c3a1800313020054004800f05d2019a001c343001e02dc001801312d1000e00a800f0e86171c1318339000a098c00182ef00161df400786bb00423082005c00305de1df400180150472223c002800f04c61d4c15d80170082002435d8c21183214cc2a082db0e820af405981b7001600ac01281c306be08142358147029a046402880570fea0d1c38180bd049e379428b897c80570aec007801518421504299888f002e01040d1896d0412083c175803f028e046408f82ab12e9002e15d8015001e1aec60c82db001208e423482630ea6005c02086190c560b1c370896d00560adc34f897500322b740b48ac4800b004c15d80030ce2098c33d8453005618742d78009002a0b043418677001e1d4c3a1824b05de0ccc60c80050eda3ac402a8009111e19c400a800f0576002c06482cf01d20bb4102828504fe01f40bd402b801200543a1800f049621f435a860d002a098c0078009032a25d460c82db0e8202f41a387f5194e04e4032889280071d0c00a800f0b8e003c00a80170082000c35d8111002625c40438ac912e9001615d86830cee19c40078015001225b405086b515e6360c744400384c6004c0018005125d008615d800f002a16bc30e804706661d4c29985410eda2cac015835f04120c6423580210f0a2f1c77086c306c9009609789cc8043005400780170ab2161404f87e2800b003c00a87530576005c04380210592273400285af0c3a024406f871d004a14cc2a0876d16560d7c10487e3023a26dc0a385110452161430386c30f090096164800f0ea60aec00a85af0e3a005c06f89cd004230844d7806f0d0604744db848f0a2208a43034005802a0094002805f0a6615043b682bb0c56003c00a82c9139a00840438753002e020c10482eb0b921c7402187e281070aec0078015059227340438017155203a41c684d90bb619e441583a880bf0aec00782c9139a308403785d101d22aa2002c0250576003c00a82c9139a0084043801700be001403785330a821db40e1838d04120914041406f8576003c00a83330ea6002461089af0d06002a002c015001e001408e809d06c2293a02fc2c9001e0aec00a89cd0042017c29985410eda0d7c03781c280bf0aec0078015059227341998753001230844d7868300160b64074811d0a1a051c4858a4e804b0aec00780150592273401080870ea6189c33d80ad0156009402f82eb00df082403740838f8e19e2037c015001e00fc021c11d028e293c0a481cd00dd00fe00b82bb071a38742ea4025801e1d4c00a82bb0cf6116c056815501560b5401286f2802f128400b80d3001e00fc00a86e90e86005c25080431302019e130877480ab1df435d403f8942033a00bc00f0ea6128400a82bb1e76038a00ac00f002a010c1728015002e0102018c6db04d5005e0078017002a036a00fc7430615005e00780150086007c4978017060a07b200bc00f002a010c00f892f0012005c016888f12d200c402a894b05b61f2401f817900ce02bc4258324807f0aec004869b0e362d7c1d3803e80ab003c00a804301f20aec313801712d21b6c44782cb199633645b48b8b0d3609ac1048e33164e3522018c00f002a010c07c801f125e00b415d86270012005c4478969036e008c5cf82870f92252c1658cd916d21a6c1c081c6803f003c00a8043005a005c44789690012015400f81ed0106252c5858031001e0054021802d06b61dac65a89f319961d7415d8627111e25a400b80090112355c1d280cb02d609546814089801e0054021802d06b61dac4f982bb0c4e25a400b85210dfa)))) (q (q (ReplayFast.packedGroup 6 0x14004834104ed0026002800300120104082833a8013128400482d31065002608281e31301000e000803712fe000c31088c912d200140048041002a07140798da9145a14fc5bb8cb9028e01840cd82c2802b002402088c90006001400a803712fe223c4b4834113020cbc4a58017125e067c16d831b0151005e000862101f232e40368aa902a209b453a401580120104464800501f20414007c10f130214f471a80d1183219c40b08077057e0a12004c009067e0d0c006c1051301002600a8003001225b422d803712fe04144c086e90b32043c464888f000a0d240cf800f001a154c2c5876d007d003e0cf80910002016401280a3008602741cb8493032d00360008005052d000e002800312fa0d041318ce10149000e001852910b225f2001c03712fe000c020897d10b209cc0bf400392fa008401b8005002e043c06580c9019e00ec023805101820af43928003005e059c00d852e800b003419f8004801b00340828262801b0d0c002c001016e001412f86bd001e1d0c35d834104c60064020800d12d203e4197894b00661dd4462877704c20b6c04486db03f6093200cc00f002b0d040668262801303fc15e8008801f003c082817f0002043c00780410d7603e405b800504be188435e800d0e861d943a980bd066609243c28d35068e2eb44a58553003e009c46282db0fb6093405f8019002a0204454828500460a0446d8519027606d2013c0f9111e00b43b686750872025200fc001016e03e435e80bd175a0ccc310888f1aa2007c5cc886b0da1003e00086bb020a098c05b800508a6009c00780490096004c00086bd016e18841c487530f0a154c64384a1006a0bbc21a829d1bce0f3c41d85b50c0a02342db8dbf0522090201ac001125e014c0ff829c804f1aec05b800508a6004c00080b7020a098c35e8195053a124c3a986210f0a15742a9888f003e24bc39f80270092012c276845b02321be4288803c804f03fc15e8ba6803f00044478753016e02ac35e862107121e142ae80ad190e0d84016867518da181c0e68034800b007c020800d00fe001405b401f80fe015400f80b7068200043748017004e012c31280490042032c022810f058200ec1cb8051008e0e3c2d688bf053a3f743fd83be80ab02dc3b28743009b092c1a080010dd2005c010807b0196043c16080c900aa045c383847d01320132029c4ef0125007e00f80b68097004c4b6403f8002116c3108dcb00d6162a01ec69500020a2414587fe807700ac1098046806b1db42c84033800218841f3403185a60412016c1550455003e00781dd0222130c01d84ba802b043c005805f00290076260872109822a8c39284950bea042402c805f1931002607f800f01ea130403285f4800301cc000889700020c140048075007a00cc00080750d5e0024018801d10b2097c086802d047203ec07380db00b61ad41ec804b006a089403c82ff007e14d2018c075000211a402984c701d604140168031010608e406d80f100b6018c29a826701fa12741c980b10405020e26384690012014c16d81b101c20c8c37f886301a500b6004804101f225a403a8765000211a40298083005a0cbc4a582db01fa02a4241851f0932355467680e10dfa0d1c3b540838b8e01d6000830500e9018e0788e44806311a402981cf032500161a082728003018c00080050062052a03cc0570ef100c6000800500620432034c141011100c600480dd0a46010412f815d01ce01a44b68079067e026c316815d12d21d943bb867101120ac40aa816900620c5c0f6407980de02ba018c2c901f22e2c018820b040e102a034c00901ba010412f815d067e026c02980f101d6039c05087750eee0a840b78169142e1074192806f045e26240638721116d00161318343000201a400280751066025c01180e7021e00240298107018901d64198009008205fc0098272800b20cc0048041000a295c139898080db09c45544069800201d460c80e700a601e4419806d0a1e0cac03482e301e2285203cc83300120cac03c88c502fe039c73d810f008203e414e80b915522dec242831880f30694029827907ae046c047407580023064009898100f206bc1a0874100e901e6004804107be039c029800d0d7623140bf8969111e1d4c1a0807912ea03c4061810a80f312140928bcd00f22f942b0836107a6057c41780f715a6177a000c00100c500fe2dc849901f9001e1cb80828003001c01f800100670cfc086400180120004447892f034a014c08680e7006621644b6825f0c5a116c04f826f10a2021c35a86848067025c0048001034a014c07880eb021a24bc06a88c900e204340508c77014e026c0738053149205a450b8a370066061403782330176054a06ac00900820a5419780d91296088c11989ab11260d1c12e403f80120004020805313020d04073810f0106011c1cb86710a7a2f9c1904015802a00fa04bc1a5039e025a043c2c902aa10ac37986b501c6088c17b82fb03320cbc1b340078012001c000892f010e25d42dc805301ce08844a580d500de0194449849b05c603f206ac0e900cd029e04280a702c600ca003c0090082001c4c087530682047419040c38042002402980e7021e030c06240a98eee028402b8c988113015c04482a0801302a425082d3001102a60868008812f08dc06f4009906602a40048965065a) (ReplayFast.packedGroup 3 0x252c0088343001e040402e400f800a000c4c0833312960d0c007832b01ca224c059807d0a9a01c2008c0050002000c0068981025614f444789690d7a02b43a9877d017a045449b8361036e0042006c00d10b2097a006c0130006260412f83411b02306408a8021021e0b0406b40098006360418f40058082128401880030072004c00484a100e60014014400980e60034002c765000a41a400140058682001400987651b0200243b28001183200544ba841106560e5c00e40159592000a004c003000203bc4b64005802600141a087651b02000c3b28190800b097c3b2804c8007004c0048003000a0d0c13b40098006)) (q (ReplayFast.packedGroup 2 0x147c0b48017009e25d4002896d0032001c0378282800b00140008485111e25a43108014800f000c002877700ae002c00c80e505062a5c01580068033000c0c2818903be120405a8084802f074424c852e802b0f3c79b845b082216d42ad808b07310046374874300cd003e08280099066002400189810666) (q (ReplayFast.packedGroup 1 0x3419f814b000606bc3be80010d7a396c4a580330eee03940344005801e0024006833f00220cbc4a58001000618843748777014219c402b842b18ee) (ReplayFast.packedGroup 0 0x1305ca004c002800f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484983 : (runProg 6 (evenMask 217) (s2484983,get4 s2484983 0) p2484983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h30 h44 h58 h59 h64 h84 h92 h96 h110 h122 h125 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2484983 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3500,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z4148,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1869,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z293,Z3898,Z293,Z293⟩,(R Z1126 u94 94),Z2061,Z2767⟩,⟨⟨Z467,Z3975,Z467,Z467⟩,(R u92 Z1374 92),Z2260,Z2896⟩,⟨⟨Z683,(R Z4077 u96 96),Z683,Z683⟩,(R u30 Z1620 30),Z2435,Z3227⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3612,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z915 u90 90),Z4166,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u101 Z1901 101),Z2652⟩,⟨⟨(R u71 Z330 71),Z3921,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1172 71),Z2117,Z2796⟩,⟨⟨Z499,Z4011,Z499,Z499⟩,(R Z1494 u94 94),(R u37 Z2278 37),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z733 71),Z4096,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1727,(R Z2482 u110 110),Z3291⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u92 (R u84 Z998 84) 92),(R u37 (R u7 Z1962 7) 37),(R u84 Z2683 84)⟩,⟨⟨(R u71 Z368 71),Z3939,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1221 84),(R (R Z2168 u110 110) u122 122),Z2815⟩,⟨⟨Z544,Z4045,Z544,Z544⟩,(R u30 (R u26 Z1518 26) 30),Z2343,Z3050⟩,⟨⟨Z769,Z4115,Z769,Z769⟩,Z1758,(R u121 Z2529 121),Z3319⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3757,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1064,Z2031,(R u37 Z2714 37)⟩,⟨⟨(R u65 Z431 65),Z3957,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1279 121),Z2214,Z2855⟩,⟨⟨Z628,Z4061,Z628,Z628⟩,Z1571,Z2401,(R u57 Z3124 57)⟩,⟨⟨Z797,Z4132,Z797,Z797⟩,Z1819,Z2577,Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3519,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u26 Z873 26),Z4152,(R u26 Z873 26),(R u26 Z873 26)⟩,(R u37 Z1879 37),Z2621⟩,⟨⟨(R u7 Z305 7),Z3906,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1135 7),(R u57 Z2074 57),Z2780⟩,⟨⟨Z479,Z3979,Z479,Z479⟩,(R u92 (R u84 Z1440 84) 92),Z2264,Z2908⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4083,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u37 (R u1 Z1672 1) 37),Z2450,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R u1 Z44 1),(R u1 Z44 1)⟩,Z935,(R u37 Z1907 37),Z2659⟩,⟨⟨Z334,Z3925,Z334,Z334⟩,Z1182,Z2135,Z2800⟩,⟨⟨Z509,Z4015,Z509,Z509⟩,(R (R Z1498 u94 94) u125 125),(R u101 Z2313 101),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z742 71),Z4101,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1734,Z2486,Z3296⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3701,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u92 (R u84 Z1005 84) 92),(R u101 (R u71 Z1988 71) 101),Z2687⟩,⟨⟨Z387,(R Z3945 u96 96),Z387,Z387⟩,(R u57 (R u26 Z1239 26) 57),Z2183,Z2829⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4049,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1554,Z2347,(R u92 Z3087 92)⟩,⟨⟨Z774,Z4119,Z774,Z774⟩,Z1762,Z2545,Z3324⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3823,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1075 u69 69),Z2049,(R u101 Z2736 101)⟩,⟨⟨(R u26 Z443 26),Z3963,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u30 (R u26 Z1294 26) 30),Z2220,Z2859⟩,⟨⟨Z635,(R Z4065 u96 96),Z635,Z635⟩,Z1579,Z2411,(R u30 Z3167 30)⟩,⟨⟨Z811,Z4136,Z811,Z811⟩,(R (R Z1842 u44 44) u164 164),(R Z2589 u122 122),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),Z4157,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u101 Z1889 101),Z2643⟩,⟨⟨(R u7 Z316 7),(R Z3910 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1146 7),Z2086,Z2786⟩,⟨⟨(R Z489 u90 90),Z4003,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u30 Z1450 30),Z2269,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z713 7),Z4087,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3245⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z945 84),(R u37 Z1913 37),Z2675⟩,⟨⟨(R u7 Z342 7),Z3930,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1198,(R (R Z2142 u58 58) u170 170),Z2804⟩,⟨⟨Z520,Z4037,Z520,Z520⟩,(R u30 (R u26 Z1506 26) 30),Z2330,(R u121 Z3028 121)⟩,⟨⟨(R u71 Z749 71),Z4105,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1750,(R u57 Z2493 57),Z3304⟩⟩,⟨⟨⟨Z141,Z3743,Z141,Z141⟩,Z1023,Z2011,(R u84 Z2691 84)⟩,⟨⟨(R Z410 u137 137),Z3949,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u57 Z1248 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2834⟩,⟨⟨(R u92 Z575 92),Z4053,(R u92 Z575 92),(R u92 Z575 92)⟩,Z1560,Z2354,(R Z3099 u122 122)⟩,⟨⟨Z778,Z4124,Z778,Z778⟩,Z1787,Z2554,Z3351⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3866,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u30 Z1094 30),Z2053,Z2753⟩,⟨⟨(R u26 Z452 26),Z3967,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1352,Z2251,Z2875⟩,⟨⟨(R Z647 u69 69),(R Z4069 u96 96),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1594,Z2420,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u1 Z827 1),Z4140,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1846,Z2594,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3602,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),Z4162,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u101 Z1895 101),Z2647⟩,⟨⟨(R u71 Z321 71),Z3916,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1165 71),(R u121 Z2102 121),Z2792⟩,⟨⟨Z493,Z4007,Z493,Z493⟩,Z1484,Z2273,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z722 7),Z4091,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1723,Z2471,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z952 84),(R u101 Z1938 101),Z2679⟩,⟨⟨(R u71 Z362 71),Z3935,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1209 84),Z2158,Z2808⟩,⟨⟨Z535,Z4041,Z535,Z535⟩,(R u30 (R u26 Z1513 26) 30),Z2336,(R u121 Z3038 121)⟩,⟨⟨Z759,Z4110,Z759,Z759⟩,Z1754,(R u121 Z2516 121),(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3752,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1051,Z2026,Z2700⟩,⟨⟨(R u65 Z422 65),Z3953,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z1254 57),Z2198,Z2841⟩,⟨⟨Z594,Z4057,Z594,Z594⟩,Z1565,Z2388,(R u57 Z3116 57)⟩,⟨⟨Z785,Z4128,Z785,Z785⟩,Z1813,(R (R Z2565 u58 58) u178 178),Z3380⟩⟩,⟨⟨⟨Z288,Z3871,Z288,Z288⟩,Z1109,Z2057,Z2760⟩,⟨⟨(R u26 Z456 26),Z3971,(R u26 Z456 26),(R u26 Z456 26)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2255,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u30 Z668 30),(R Z4073 u96 96),(R u30 Z668 30),(R u30 Z668 30)⟩,(R Z1600 u96 96),Z2429,(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨⟨(R u65 Z847 65),Z4144,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1865,Z2606,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3501,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z859,Z4149,Z859,Z859⟩,Z1870,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z295 u69 69),Z3901,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1127 u94 94),Z2064,Z2770⟩,⟨⟨Z470,Z3976,Z470,Z470⟩,Z1393,Z2261,Z2902⟩,⟨⟨(R Z699 u94 94),(R Z4078 u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2437,Z3231⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,Z4167,Z917,Z917⟩,(R u101 (R Z1904 u69 69) 101),Z2653⟩,⟨⟨(R u71 Z331 71),Z3922,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1174 71),Z2122,Z2797⟩,⟨⟨Z500,Z4012,Z500,Z500⟩,(R (R Z1495 u94 94) u125 125),(R u37 Z2284 37),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z736 71),Z4098,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1728,(R Z2483 u110 110),Z3292⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3689,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z999 84),(R u37 (R u7 Z1971 7) 37),Z2684⟩,⟨⟨(R u71 Z369 71),Z3941,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1224,(R (R Z2169 u110 110) u122 122),Z2817⟩,⟨⟨Z545,Z4046,Z545,Z545⟩,(R u30 (R u26 Z1519 26) 30),Z2344,Z3052⟩,⟨⟨Z770,Z4116,Z770,Z770⟩,Z1759,(R u121 Z2532 121),Z3321⟩⟩,⟨⟨⟨Z180,Z3816,Z180,Z180⟩,Z1067,Z2033,(R Z2722 u181 181)⟩,⟨⟨Z436,Z3958,Z436,Z436⟩,(R u121 Z1280 121),Z2217,Z2856⟩,⟨⟨Z629,Z4062,Z629,Z629⟩,Z1572,Z2404,Z3129⟩,⟨⟨Z799,Z4133,Z799,Z799⟩,Z1822,Z2579,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z881 26),Z4153,(R u26 Z881 26),(R u26 Z881 26)⟩,(R u37 Z1880 37),Z2633⟩,⟨⟨(R u7 Z306 7),Z3907,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1137 7),(R u57 Z2076 57),Z2781⟩,⟨⟨Z481,Z4000,Z481,Z481⟩,(R (R u92 (R Z1443 u90 90) 92) u96 96),Z2265,Z2909⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4084,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z938 u20 20),(R u37 Z1908 37),Z2661⟩,⟨⟨(R u7 Z339 7),Z3926,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1186,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2801⟩,⟨⟨Z512,Z4016,Z512,Z512⟩,(R Z1499 u125 125),(R u101 Z2317 101),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z745 71),Z4102,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1735,(R Z2487 u110 110),Z3298⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3703,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u92 (R u84 Z1010 84) 92),(R u101 (R u71 Z1997 71) 101),(R u84 Z2688 84)⟩,⟨⟨(R u1 Z389 1),Z3946,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 (R u26 Z1242 26) 57),Z2185,Z2830⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4050 u96 96),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1557,Z2348,(R u92 Z3088 92)⟩,⟨⟨Z775,Z4120,Z775,Z775⟩,Z1763,Z2547,Z3325⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3824,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1076,Z2050,(R u101 Z2742 101)⟩,⟨⟨Z444,Z3964,Z444,Z444⟩,(R u30 (R u26 Z1305 26) 30),Z2221,Z2862⟩,⟨⟨Z637,(R Z4066 u96 96),Z637,Z637⟩,Z1590,Z2412,(R u30 Z3168 30)⟩,⟨⟨(R u1 Z814 1),Z4137,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1843 u44 44) u164 164),(R Z2591 u122 122),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z891 84),Z4158,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u101 Z1890 101),Z2644⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3912,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1148 7),(R u121 Z2093 121),Z2788⟩,⟨⟨(R Z490 u90 90),Z4004,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u30 Z1451 30),Z2270,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z714 7),Z4088,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u101 (R u65 Z1703 65) 101),Z2467,Z3246⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z947 84),(R u101 Z1932 101),Z2676⟩,⟨⟨(R u7 Z343 7),Z3931,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1202,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2805⟩,⟨⟨Z523,Z4038,Z523,Z523⟩,(R u30 (R u26 Z1507 26) 30),Z2332,(R u121 Z3029 121)⟩,⟨⟨(R u71 Z751 71),Z4106,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1751,(R u57 Z2497 57),Z3307⟩⟩,⟨⟨⟨Z152,Z3745,Z152,Z152⟩,(R Z1044 u5 5),Z2022,(R u84 Z2692 84)⟩,⟨⟨(R u65 Z415 65),Z3950,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1250 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2836⟩,⟨⟨(R u92 Z586 92),Z4054,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1562,Z2382,(R u57 Z3106 57)⟩,⟨⟨Z779,Z4125,Z779,Z779⟩,Z1788,Z2560,Z3352⟩⟩,⟨⟨⟨Z284,Z3868,Z284,Z284⟩,Z1105,Z2054,Z2754⟩,⟨⟨Z453,Z3968,Z453,Z453⟩,Z1353,Z2252,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z652,(R Z4070 u96 96),Z652,Z652⟩,Z1595,Z2421,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R Z833 u145 145),Z4141,(R Z833 u145 145),(R Z833 u145 145)⟩,Z1852,Z2600,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3603,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),Z4163,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u101 Z1896 101),Z2648⟩,⟨⟨(R u71 Z322 71),Z3918,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1167 71),(R u121 Z2106 121),Z2793⟩,⟨⟨Z494,Z4008,Z494,Z494⟩,Z1485,Z2274,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z723 7),Z4092,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1724,Z2478,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R u65 Z71 65),(R u65 Z71 65)⟩,Z958,(R u101 Z1941 101),(R u84 Z2680 84)⟩,⟨⟨(R u71 Z363 71),Z3936,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1212,(R (R Z2164 u110 110) u122 122),Z2810⟩,⟨⟨Z538,Z4042,Z538,Z538⟩,(R u30 Z1514 30),Z2340,(R u121 Z3039 121)⟩,⟨⟨Z764,Z4112,Z764,Z764⟩,Z1755,(R u121 Z2519 121),(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3753,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1054,Z2028,(R u37 Z2703 37)⟩,⟨⟨(R u65 Z424 65),Z3954,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1274 121),Z2201,Z2843⟩,⟨⟨Z599,Z4058,Z599,Z599⟩,Z1566,Z2389,(R u57 Z3117 57)⟩,⟨⟨Z788,Z4129,Z788,Z788⟩,Z1814,(R (R Z2566 u58 58) u178 178),Z3382⟩⟩,⟨⟨⟨Z289,Z3895,Z289,Z289⟩,Z1112,Z2058,Z2764⟩,⟨⟨(R u26 Z459 26),Z3972,(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2256,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u30 Z671 30),(R Z4074 u96 96),(R u30 Z671 30),(R u30 Z671 30)⟩,(R Z1604 u96 96),Z2430,Z3211⟩,⟨⟨(R u65 Z849 65),Z4145,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1866,Z2607,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,Z4150,Z864,Z864⟩,(R u37 Z1873 37),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z296 u69 69),Z3902,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1128 u94 94),(R u57 Z2067 57),Z2772⟩,⟨⟨Z473,Z3977,Z473,Z473⟩,(R u92 (R u84 Z1428 84) 92),Z2262,Z2906⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4080,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1659,Z2439,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R u1 Z39 1),(R u1 Z39 1)⟩,Z928,Z1905,Z2655⟩,⟨⟨(R u71 Z332 71),Z3923,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1175 71),Z2124,Z2798⟩,⟨⟨Z503,Z4013,Z503,Z503⟩,(R (R Z1496 u94 94) u125 125),(R u37 Z2290 37),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z739 71),Z4099,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1729,(R Z2484 u110 110),Z3293⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3691,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u92 (R u84 Z1001 84) 92),(R u37 (R u7 Z1973 7) 37),Z2685⟩,⟨⟨(R u71 Z370 71),Z3943,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1227 84),Z2170,Z2821⟩,⟨⟨Z546,Z4047,Z546,Z546⟩,(R u30 Z1524 30),Z2345,Z3084⟩,⟨⟨Z771,Z4117,Z771,Z771⟩,Z1760,Z2537,Z3322⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3820,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1072 u69 69),Z2034,(R u101 Z2729 101)⟩,⟨⟨Z440,Z3959,Z440,Z440⟩,(R Z1282 u90 90),Z2218,Z2857⟩,⟨⟨Z631,Z4063,Z631,Z631⟩,Z1574,Z2408,Z3158⟩,⟨⟨Z802,Z4134,Z802,Z802⟩,Z1831,Z2586,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z882 26),Z4154,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u37 Z1885 37),Z2641⟩,⟨⟨(R u7 Z314 7),Z3908,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1139 7),(R u57 Z2080 57),Z2783⟩,⟨⟨Z484,Z4001,Z484,Z484⟩,Z1447,Z2266,Z2910⟩,⟨⟨Z705,Z4085,Z705,Z705⟩,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3243⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z940 u20 20),(R u37 Z1910 37),Z2664⟩,⟨⟨(R u7 Z340 7),Z3927,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1191,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2802⟩,⟨⟨Z515,Z4034,Z515,Z515⟩,(R u30 (R u26 Z1501 26) 30),(R u101 Z2320 101),(R u121 Z3026 121)⟩,⟨⟨(R u71 Z746 71),Z4103,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1737,Z2488,Z3301⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3706,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u92 (R u84 Z1014 84) 92),(R u101 (R u71 Z1999 71) 101),(R u84 Z2689 84)⟩,⟨⟨(R u1 Z398 1),Z3947,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 (R u26 Z1244 26) 57),Z2188,Z2832⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4051,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1558,Z2351,(R u92 Z3096 92)⟩,⟨⟨Z776,Z4121,Z776,Z776⟩,Z1765,Z2548,Z3327⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3825,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u30 Z1087 30),Z2051,(R u101 Z2745 101)⟩,⟨⟨Z447,(R Z3965 u96 96),Z447,Z447⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2222,Z2863⟩,⟨⟨Z641,(R Z4067 u96 96),Z641,Z641⟩,Z1591,Z2414,(R u30 Z3178 30)⟩,⟨⟨(R u1 Z821 1),Z4138,(R u1 Z821 1),(R u1 Z821 1)⟩,(R (R Z1844 u44 44) u164 164),(R Z2592 u122 122),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3551,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z894 84),Z4160,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u101 Z1891 101),Z2645⟩,⟨⟨(R u71 Z319 71),Z3913,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1149 7),(R u121 Z2096 121),Z2790⟩,⟨⟨(R Z491 u90 90),Z4005,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u30 Z1457 30),Z2271,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z716 7),Z4089,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u101 (R u65 Z1704 65) 101),Z2469,Z3247⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z948 84),(R u101 Z1934 101),(R u84 Z2677 84)⟩,⟨⟨(R u7 Z344 7),Z3932,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1203 u20 20),Z2145,Z2806⟩,⟨⟨Z526,Z4039,Z526,Z526⟩,(R u30 (R u26 Z1511 26) 30),Z2333,(R u121 Z3036 121)⟩,⟨⟨Z754,Z4108,Z754,Z754⟩,Z1752,(R u57 Z2499 57),(R Z3312 u96 96)⟩⟩,⟨⟨⟨Z156,Z3746,Z156,Z156⟩,(R Z1046 u5 5),Z2023,(R u84 Z2693 84)⟩,⟨⟨(R u65 Z418 65),Z3951,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1251 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2837⟩,⟨⟨(R u92 Z588 92),Z4055,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1563,Z2383,(R u57 Z3110 57)⟩,⟨⟨Z780,Z4126,Z780,Z780⟩,Z1791,(R (R Z2562 u58 58) u178 178),Z3353⟩⟩,⟨⟨⟨Z285,Z3869,Z285,Z285⟩,Z1106,Z2055,Z2755⟩,⟨⟨(R u26 Z454 26),Z3969,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1358,Z2253,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u30 Z662 30),(R Z4071 u96 96),(R u30 Z662 30),(R u30 Z662 30)⟩,Z1597,Z2424,(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z843 65),Z4142,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1855,Z2601,Z3469⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3604,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z906 84),Z4164,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u101 Z1898 101),Z2649⟩,⟨⟨(R u71 Z327 71),Z3919,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1169 71),(R u121 Z2109 121),Z2794⟩,⟨⟨Z496,Z4009,Z496,Z496⟩,Z1487,Z2275,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u7 Z725 7),Z4094,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1725,Z2480,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z87,Z3666,Z87,Z87⟩,Z961,(R Z1957 u110 110),Z2681⟩,⟨⟨(R u71 Z365 71),Z3937,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1215 84),(R (R Z2166 u110 110) u122 122),Z2811⟩,⟨⟨Z540,Z4043,Z540,Z540⟩,(R u30 Z1516 30),Z2341,(R u121 Z3040 121)⟩,⟨⟨Z765,Z4113,Z765,Z765⟩,Z1756,(R u121 Z2523 121),(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3754,(R Z165 u20 20),(R Z165 u20 20)⟩,Z1058,Z2029,(R u37 Z2708 37)⟩,⟨⟨(R u65 Z427 65),Z3955,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1276 121),Z2202,Z2847⟩,⟨⟨(R Z621 u5 5),Z4059,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1568,Z2392,(R u57 Z3118 57)⟩,⟨⟨Z791,Z4130,Z791,Z791⟩,Z1817,(R (R Z2567 u58 58) u178 178),Z3384⟩⟩,⟨⟨⟨Z290,Z3896,Z290,Z290⟩,(R Z1123 u94 94),Z2059,Z2765⟩,⟨⟨(R u26 Z460 26),Z3973,(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2257,Z2887⟩,⟨⟨Z679,(R Z4075 u96 96),Z679,Z679⟩,(R u30 Z1608 30),Z2432,Z3225⟩,⟨⟨(R u65 Z851 65),Z4146,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1867,Z2613,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3506,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z869 26),Z4151,(R u26 Z869 26),(R u26 Z869 26)⟩,(R u37 Z1876 37),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z304 7),Z3905,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1129,(R u57 Z2070 57),Z2776⟩,⟨⟨Z477,Z3978,Z477,Z477⟩,(R u92 (R u84 Z1429 84) 92),Z2263,Z2907⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4082,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u37 (R u1 Z1666 1) 37),Z2444,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R u1 Z43 1),(R u1 Z43 1)⟩,Z932,(R u37 Z1906 37),Z2658⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3924,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1177,Z2126,Z2799⟩,⟨⟨Z505,Z4014,Z505,Z505⟩,(R (R Z1497 u94 94) u125 125),(R u37 Z2291 37),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z740 71),Z4100,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1732,(R Z2485 u110 110),Z3295⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3696,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u92 (R u84 Z1004 84) 92),(R u37 (R u7 Z1974 7) 37),(R u84 Z2686 84)⟩,⟨⟨Z386,Z3944,Z386,Z386⟩,Z1235,Z2181,Z2824⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4048,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1553,Z2346,(R u92 Z3085 92)⟩,⟨⟨Z773,Z4118,Z773,Z773⟩,Z1761,Z2541,Z3323⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3821,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1073 u69 69),Z2048,(R u101 Z2732 101)⟩,⟨⟨Z441,Z3961,Z441,Z441⟩,(R u30 (R u26 Z1293 26) 30),Z2219,Z2858⟩,⟨⟨Z632,Z4064,Z632,Z632⟩,Z1577,Z2409,Z3166⟩,⟨⟨(R Z809 u96 96),Z4135,(R Z809 u96 96),(R Z809 u96 96)⟩,(R (R Z1839 u44 44) u164 164),(R Z2588 u122 122),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z884 26),Z4156,(R u26 Z884 26),(R u26 Z884 26)⟩,(R u37 (R Z1888 u5 5) 37),Z2642⟩,⟨⟨(R u7 Z315 7),(R Z3909 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1143 7),(R u57 Z2083 57),Z2784⟩,⟨⟨(R Z487 u90 90),(R Z4002 u96 96),(R Z487 u90 90),(R Z487 u90 90)⟩,(R u30 Z1449 30),Z2267,Z2911⟩,⟨⟨(R u7 Z710 7),Z4086,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3244⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z944 84),(R u37 Z1911 37),Z2674⟩,⟨⟨(R u7 Z341 7),Z3928,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1197,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2803⟩,⟨⟨Z519,(R Z4035 u96 96),Z519,Z519⟩,(R u30 (R u26 Z1505 26) 30),(R (R Z2325 u110 110) u125 125),(R u121 Z3027 121)⟩,⟨⟨(R u71 Z748 71),Z4104,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1749,(R u57 Z2490 57),Z3302⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3742,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1019 84),(R u101 (R u71 Z2000 71) 101),Z2690⟩,⟨⟨(R u1 Z402 1),Z3948,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 (R u26 Z1245 26) 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2833⟩,⟨⟨Z573,Z4052,Z573,Z573⟩,Z1559,Z2353,(R u92 Z3097 92)⟩,⟨⟨Z777,Z4123,Z777,Z777⟩,Z1773,Z2551,Z3328⟩⟩,⟨⟨⟨Z189,Z3854,Z189,Z189⟩,(R u30 Z1091 30),Z2052,(R Z2748 u125 125)⟩,⟨⟨(R u26 Z450 26),Z3966,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1341,Z2250,Z2869⟩,⟨⟨Z644,(R Z4068 u96 96),Z644,Z644⟩,Z1592,Z2415,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u1 Z823 1),Z4139,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1845,(R Z2593 u122 122),Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3601,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z4161,Z897,Z897⟩,(R u101 Z1892 101),Z2646⟩,⟨⟨(R u71 Z320 71),Z3914,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1163 71),(R u121 Z2100 121),Z2791⟩,⟨⟨(R Z492 u90 90),Z4006,(R Z492 u90 90),(R Z492 u90 90)⟩,(R Z1473 u157 157),Z2272,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z720 7),Z4090,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1712,Z2470,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z950 84),(R u101 Z1937 101),Z2678⟩,⟨⟨(R Z360 u136 136),Z3934,(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z1205 u20 20),Z2152,Z2807⟩,⟨⟨Z529,Z4040,Z529,Z529⟩,(R u30 (R u26 Z1512 26) 30),Z2335,(R u121 Z3037 121)⟩,⟨⟨Z758,Z4109,Z758,Z758⟩,Z1753,(R u57 Z2503 57),(R Z3313 u96 96)⟩⟩,⟨⟨⟨Z159,Z3749,Z159,Z159⟩,(R Z1047 u5 5),Z2025,Z2694⟩,⟨⟨(R u65 Z421 65),Z3952,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 Z1253 57),Z2197,Z2839⟩,⟨⟨(R u92 Z591 92),Z4056,(R u92 Z591 92),(R u92 Z591 92)⟩,Z1564,Z2385,(R u57 Z3111 57)⟩,⟨⟨Z782,Z4127,Z782,Z782⟩,Z1799,(R (R Z2563 u58 58) u178 178),Z3359⟩⟩,⟨⟨⟨Z287,Z3870,Z287,Z287⟩,Z1108,Z2056,Z2758⟩,⟨⟨Z455,Z3970,Z455,Z455⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2254,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u30 Z664 30),(R Z4072 u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,Z1598,Z2427,(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z845 65),Z4143,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1858,Z2604,Z3470⟩⟩⟩,⟨⟨⟨⟨Z35,Z3610,Z35,Z35⟩,⟨Z909,Z4165,Z909,Z909⟩,(R u101 Z1899 101),Z2650⟩,⟨⟨(R u71 Z328 71),Z3920,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1171 71),Z2112,Z2795⟩,⟨⟨Z497,Z4010,Z497,Z497⟩,Z1490,Z2276,(R u121 Z2936 121)⟩,⟨⟨(R Z728 u143 143),Z4095,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1726,Z2481,(R Z3263 u125 125)⟩⟩,⟨⟨⟨Z88,Z3668,Z88,Z88⟩,Z969,Z1958,(R u84 Z2682 84)⟩,⟨⟨(R u71 Z367 71),Z3938,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1220 84),(R Z2167 u122 122),Z2813⟩,⟨⟨Z541,Z4044,Z541,Z541⟩,(R u30 (R u26 Z1517 26) 30),Z2342,(R u121 Z3041 121)⟩,⟨⟨Z768,Z4114,Z768,Z768⟩,Z1757,(R u121 Z2525 121),Z3317⟩⟩,⟨⟨⟨Z178,Z3756,Z178,Z178⟩,Z1060,Z2030,(R u37 Z2712 37)⟩,⟨⟨(R u65 Z430 65),Z3956,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1277 121),Z2203,Z2850⟩,⟨⟨(R Z623 u5 5),Z4060,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1569,Z2394,(R u57 Z3123 57)⟩,⟨⟨Z795,Z4131,Z795,Z795⟩,Z1818,Z2573,Z3385⟩⟩,⟨⟨⟨Z291,Z3897,Z291,Z291⟩,(R Z1124 u94 94),Z2060,Z2766⟩,⟨⟨Z462,Z3974,Z462,Z462⟩,(R u92 Z1368 92),Z2258,Z2893⟩,⟨⟨Z680,(R Z4076 u96 96),Z680,Z680⟩,(R u30 Z1609 30),Z2433,Z3226⟩,⟨⟨(R u65 Z853 65),Z4147,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1868,(R (R Z2615 u59 59) u179 179),Z3496⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484983 ok2484983)
