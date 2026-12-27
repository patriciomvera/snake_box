import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2472265 : Store4 := (node (node (node (node (node (node (lf 141841429446662) (lf 138554572243056) (lf 141841429446662) (lf 141841429446662)) (lf 106114751733905) (lf 122610245099679) (lf 3195139)) (node (lf 1252047977422446598) (lf 35738356244527) (lf 68726792478765) (lf 3293515)) (node (lf 1008911880453079184) (lf 1876165) (lf 1007667) (lf 16107044871)) (node (lf 32438613270563) (lf 1522266157846519874) (lf 17114816731) (lf 13087801408))) (node (node (lf 73735) (lf 837769598262853778) (lf 1153045214564941984) (lf 3260687)) (node (lf 101165808402568) (lf 140200686117051) (lf 139104127639725) (lf 3309933)) (node (lf 6778298403) (lf 13289160840) (lf 1859763) (lf 123156577386536)) (node (lf 130304812884139) (lf 52232641470487) (lf 9445872513900345131196) (lf 15301640259))) (node (node (lf 1187977) (lf 9076626847213796245654) (lf 1099008066820260036) (lf 3391789)) (node (lf 1302559) (lf 35738356162593) (lf 69826572574827) (lf 3375485)) (node (lf 30239724216359) (lf 14027432133) (lf 13798732086115580952630) (lf 131952938975276)) (node (lf 11745452199) (lf 14832853147) (lf 140204578824383) (lf 15435874383))) (node (node (lf 927837191354318982) (lf 11585104751532957843482) (lf 7584145509) (lf 3522871)) (node (lf 12819095703) (lf 7121298999747529801888) (lf 9372026984762365821102) (lf 12214919222)) (node (lf 1384489) (lf 1958095) (lf 140754200461496) (lf 138550679928886)) (node (lf 62126769446953) (lf 16980386013) (lf 141304358772929) (lf 125359358771296)))) (node (node (node (node (lf 1597573) (lf 139654889193596) (lf 1597573) (lf 1597573)) (lf 7084346957107568115856) (lf 9371954918371161129118) (lf 3285391)) (node (lf 12282224791) (lf 35738356211743) (lf 68727060930637) (lf 3359063)) (node (lf 2886000675) (lf 13758931077) (lf 2056437) (lf 16912539772)) (node (lf 102816082665643) (lf 14698602707) (lf 2072701) (lf 123158187999296))) (node (node (lf 1122439) (lf 11437260579116744491030) (lf 6913040483) (lf 3211543)) (node (lf 1270064576834289691) (lf 140200686117039) (lf 139104396091597) (lf 3342703)) (node (lf 6778363941) (lf 1695949) (lf 16712114405) (lf 16644374568)) (node (lf 8707709974640019669132) (lf 122609976533143) (lf 9445872510601273245884) (lf 16107044931))) (node (node (lf 5167521805) (lf 136902151184567) (lf 9003074083391570215076) (lf 3178801)) (node (lf 6375612447) (lf 1441187619047604256) (lf 69826438291503) (lf 3473789)) (node (lf 96218610196643) (lf 15906480325) (lf 16712130743) (lf 102266795671606)) (node (lf 16040452263) (lf 1810525) (lf 9445881521099197104318) (lf 2031695))) (node (node (lf 5436219409) (lf 9224227824150619963546) (lf 1925227) (lf 3350935)) (node (lf 4362346527) (lf 9445602263833815416992) (lf 13577312605488510795824) (lf 12886007872)) (node (lf 10920688686960707141640) (lf 62128917192721) (lf 8389615707) (lf 13087752250)) (node (lf 97318524526761) (lf 1826911) (lf 141304224686305) (lf 138553498501216)))) (node (node (node (lf 1597587) (lf 417827) (lf 12986944728738600452128) (lf 3449251)) (node (lf 118209782210711) (lf 34638576148527) (lf 59930162339885) (lf 3211615)) (node (lf 15235063971) (lf 15503909063) (lf 2056439) (lf 100066832859176)) (node (lf 1053937981860438178) (lf 134155184259268) (lf 1711436586065690716) (lf 16644571200))) (node (node (lf 1122313) (lf 11437512784544503480342) (lf 15772475619) (lf 3391773)) (node (lf 102265185853586) (lf 140200551866551) (lf 139104127590573) (lf 3539313)) (node (lf 95119098552453) (lf 1794255) (lf 2007269) (lf 102266124582956)) (node (lf 3154468903) (lf 1108003719927611542) (lf 14093884496544902529086) (lf 16913031292))) (node (node (lf 1187975) (lf 12953526441) (lf 61029808136231) (lf 3424565)) (node (lf 6375858207) (lf 106115691421873) (lf 132507192090799) (lf 3383707)) (node (lf 127005338443943) (lf 1695823) (lf 16577781975) (lf 12214460470)) (node (lf 35737416622121) (lf 68725987057741) (lf 141304359002353) (lf 17047347326))) (node (node (lf 14026940553) (lf 139101174472891) (lf 16040960235) (lf 3473729)) (node (lf 53330676293649) (lf 1614019) (lf 1085498367919390896) (lf 14362001415)) (node (lf 6789194545579406164104) (lf 132505178579089) (lf 8523833403) (lf 123157785346106)) (node (lf 132503030849705) (lf 69825498701855) (lf 141303956250817) (lf 16644866148)))) (node (node (node (lf 13221568645) (lf 12282388643) (lf 141302345474257) (lf 3211529)) (node (lf 101165808402568) (lf 69823216672799) (lf 139104396091627) (lf 3539297)) (node (lf 8338730055520019054755) (lf 14027366537) (lf 2056419) (lf 13087604776)) (node (lf 11068262641749675245580) (lf 134155184259268) (lf 141304224653533) (lf 14362001475))) (node (node (lf 11342520453) (lf 105015642742935) (lf 59930162520101) (lf 3309863)) (node (lf 2214813709) (lf 140200551833759) (lf 8855504637150434525356) (lf 3342711)) (node (lf 774711505958748292) (lf 1053962173398220994) (lf 8523800631) (lf 117659287601196)) (node (lf 11879702699) (lf 6376104027) (lf 115457101795695841518534718) (lf 15033172047))) (node (node (lf 1302663) (lf 1531963) (lf 1071983720075411622) (lf 3359031)) (node (lf 14966595743) (lf 141300197744801) (lf 140203773485287) (lf 11274616839)) (node (lf 127005875364007) (lf 909391) (lf 1153058410315284664) (lf 125356540198966)) (node (lf 62125695672361) (lf 15101305051) (lf 141304358969569) (lf 131955757547606))) (node (node (lf 10403111059) (lf 138551150198956) (lf 1941613) (lf 3211591)) (node (lf 12953329809) (lf 1613893) (lf 1007735) (lf 15301640199)) (node (lf 828759099802173576) (lf 132506252353681) (lf 16980599019) (lf 16644522042)) (node (lf 132503030833321) (lf 140202833862875) (lf 9482770506747171569856) (lf 16644882534))))) (node (node (node (node (node (lf 1106053) (lf 139654083887216) (lf 1106053) (lf 1106053)) (lf 132504104607913) (lf 140202699612319) (lf 3219847)) (node (lf 10671546515) (lf 35738356244511) (lf 68727060930661) (lf 3342667)) (node (lf 1335331) (lf 1613957) (lf 811059) (lf 16107233392)) (node (lf 58827831877675) (lf 1761491) (lf 17114816699) (lf 12885549120))) (node (node (lf 188423) (lf 20669939748) (lf 1153045214564843680) (lf 3293455)) (node (lf 12349341832) (lf 106115691372719) (lf 139104396091621) (lf 3211631)) (node (lf 3020234789) (lf 13960265864) (lf 1728691) (lf 125355600674856)) (node (lf 130304812884133) (lf 103367511432038939215151174) (lf 9445872513900345000124) (lf 15302418532))) (node (node (lf 11342585993) (lf 9076653869361651826838) (lf 1099008066820260004) (lf 3440941)) (node (lf 2214846491) (lf 1441187619047604256) (lf 69826572574823) (lf 3391869)) (node (lf 56628540153895) (lf 14832771277) (lf 17114800375) (lf 16644407340)) (node (lf 12819226795) (lf 14967070875) (lf 9445881521099734106334) (lf 15436734566))) (node (node (lf 3288473613) (lf 7010609527555859234970) (lf 6913040425) (lf 3359035)) (node (lf 14966579351) (lf 9445602264933595545776) (lf 9372022478413690945710) (lf 12482723847)) (node (lf 26940786663461) (lf 1712209) (lf 2056315) (lf 139650191573046)) (node (lf 62126769446929) (lf 139103322218701) (lf 141304224751857) (lf 126458870415456)))) (node (node (node (lf 1204359) (lf 1466419) (lf 9371950412022486253726) (lf 3293443)) (node (lf 14429708439) (lf 69823350956087) (lf 68727060930605) (lf 3490135)) (node (lf 11208532131) (lf 15369543813) (lf 2007267) (lf 17046683655)) (node (lf 102815948431523) (lf 14430134419) (lf 1711436586065690716) (lf 125357211287616))) (node (node (lf 1237127) (lf 11437512784544503578662) (lf 15504023779) (lf 3244315)) (node (lf 102815008776339) (lf 140200686117023) (lf 139104396091565) (lf 3408241)) (node (lf 95119098552483) (lf 1679555) (lf 2040053) (lf 138549740404776)) (node (lf 3288719399) (lf 1108007568553951430) (lf 2089087) (lf 16107724912))) (node (node (lf 95117487743109) (lf 12416639145) (lf 1099008066820014244) (lf 3211569)) (node (lf 6375596059) (lf 1441187619047604256) (lf 110620845065368920025317422) (lf 3506557)) (node (lf 100616656707747) (lf 13758931085) (lf 17114783975) (lf 105565330604086)) (node (lf 16040583343) (lf 68725987057755) (lf 9445881518900173848766) (lf 2031823))) (node (node (lf 82209907429036952849055752) (lf 9224218816401005428890) (lf 7449976939) (lf 3375425)) (node (lf 53330676293663) (lf 581699) (lf 132507192107217) (lf 1597575)) (node (lf 101716168335525) (lf 16174948557) (lf 8389615675) (lf 12482895930)) (node (lf 106114751783085) (lf 53332690034775) (lf 141304224686273) (lf 139653010145376)))) (node (node (node (lf 1597603) (lf 3959873587) (lf 12986944728738332016672) (lf 3482023)) (node (lf 7896026205551422750854) (lf 69823216705591) (lf 68726792233005) (lf 3318163)) (node (lf 11476983971) (lf 8486466157489704943750) (lf 2023651) (lf 102265856147496)) (node (lf 1053944579064430763) (lf 14765670596) (lf 208915598770268) (lf 138551351017536))) (node (node (lf 145138219294726) (lf 93696104730988573316399126) (lf 15504007331) (lf 3490077)) (node (lf 119857371898002) (lf 140200551866543) (lf 130307497500845) (lf 3359091)) (node (lf 125905692598437) (lf 1925327) (lf 2023543) (lf 105564659515436)) (node (lf 7449468971) (lf 1108007568553853078) (lf 14093884496544902398014) (lf 17046683715))) (node (node (lf 1302673) (lf 136902151184553) (lf 108203214782563297027211302) (lf 3473717)) (node (lf 10805829787) (lf 106115691389105) (lf 140203907735783) (lf 3408255)) (node (lf 127005875314855) (lf 663631) (lf 16577781943) (lf 13893025846)) (node (lf 62126769446959) (lf 6510321741) (lf 141304359002337) (lf 123159664394326))) (node (node (lf 11879587985) (lf 139100906021037) (lf 15906726059) (lf 3506497)) (node (lf 12953329823) (lf 1630403) (lf 9445818464107209818288) (lf 14362402902)) (node (lf 828759099802173604) (lf 16175079633) (lf 8255266875) (lf 125356808634426)) (node (lf 132504104607919) (lf 69825364451415) (lf 141303956119745) (lf 138553766936676)))) (node (node (node (lf 13221601413) (lf 12282388627) (lf 141302345375905) (lf 3162383)) (node (lf 10738647176) (lf 106115691405495) (lf 132507057873069) (lf 3424613)) (node (lf 1351717) (lf 13960265924) (lf 2056403) (lf 11274936360)) (node (lf 11068532859376786292772) (lf 16376365252) (lf 139104664395965) (lf 14362894422))) (node (node (lf 1122437) (lf 7010591510958326464662) (lf 7315693605) (lf 3457321)) (node (lf 221197) (lf 7084410014100092207262) (lf 9298240007368015970476) (lf 3449251)) (node (lf 1026915284114751620) (lf 7315529805) (lf 7986798679) (lf 123156845821996)) (node (lf 11879702695) (lf 14967087323) (lf 141304358887647) (lf 15034081376))) (node (node (lf 1433735) (lf 11584834533905444192282) (lf 1108012517094375590) (lf 3408183)) (node (lf 10671579287) (lf 141300197728441) (lf 140203773485231) (lf 11275395112)) (node (lf 6715398561535624495238) (lf 1712335) (lf 1153058410315284664) (lf 126456051843126)) (node (lf 35737416605713) (lf 139103322218715) (lf 141304358969537) (lf 16644751446))) (node (node (lf 945853788618670227) (lf 138551351550124) (lf 62129722712165) (lf 3195211)) (node (lf 15100813457) (lf 1679557) (lf 974947) (lf 15301927012)) (node (lf 828759099802157192) (lf 8855446076609906966672) (lf 16980599003) (lf 138550948364346)) (node (lf 106114751766673) (lf 140202833862871) (lf 9482770506746634698944) (lf 138553901154406))))) (node (node (node (node (node (lf 1204357) (lf 16913465468) (lf 1204357) (lf 1204357)) (lf 132503030800529) (lf 140202699579551) (lf 3227907)) (node (lf 12282159251) (lf 69823350956091) (lf 62129722662989) (lf 3195219)) (node (lf 2617548835) (lf 15369543813) (lf 13651140118577370775602) (lf 2031623)) (node (lf 10994736874783114616866) (lf 1794259) (lf 16846250171) (lf 13893107776))) (node (node (lf 319495) (lf 1499191) (lf 1153045214430625952) (lf 3326223)) (node (lf 3959676955) (lf 106115691372703) (lf 132507057823949) (lf 3285391)) (node (lf 55528357437477) (lf 13960249480) (lf 9224480056518695862450) (lf 126455112319016)) (node (lf 6936768500368374268044) (lf 103367511432038939215151126) (lf 9445872513899808129212) (lf 15435874371))) (node (node (lf 1384585) (lf 106115288719529) (lf 1062975421309026468) (lf 3457325)) (node (lf 2214846487) (lf 175926223028272) (lf 69826572574767) (lf 3416479)) (node (lf 56628540203047) (lf 15906513101) (lf 16712130791) (lf 138550008840236)) (node (lf 16040452267) (lf 14698569883) (lf 9445881521099734106302) (lf 16107044943))) (node (node (lf 2214731785) (lf 9224227824150620029098) (lf 7584145449) (lf 3391803)) (node (lf 14966841503) (lf 9445602264933595545760) (lf 1974385) (lf 12483354682)) (node (lf 2751782949) (lf 62128917192781) (lf 8523849851) (lf 105565599039546)) (node (lf 91882494649641645491191848) (lf 16980353229) (lf 141304224751841) (lf 131956428636256)))) (node (node (node (lf 1335431) (lf 450611) (lf 1843297) (lf 3326211)) (node (lf 14429905047) (lf 69823350956079) (lf 68726792429645) (lf 3211609)) (node (lf 11476967587) (lf 1630279) (lf 2007251) (lf 17046757502)) (node (lf 129205167038635) (lf 14698569875) (lf 208915598884972) (lf 126456722931776))) (node (node (lf 1368199) (lf 11437512784544503578646) (lf 15772459235) (lf 3277083)) (node (lf 120409073901723) (lf 105015911309487) (lf 132507057627309) (lf 3457393)) (node (lf 125905424130211) (lf 1794253) (lf 16980549861) (lf 139649252048936)) (node (lf 4228259887) (lf 999917328870719638) (lf 69826438225983) (lf 2031683))) (node (node (lf 112159850864772) (lf 136901614297257) (lf 1892455) (lf 3375413)) (node (lf 4228112407) (lf 175926222913568) (lf 132507192090855) (lf 3539325)) (node (lf 127004935774371) (lf 15906611405) (lf 17114783959) (lf 12214362166)) (node (lf 1450033) (lf 6510321755) (lf 9408965512754617893054) (lf 16913129596))) (node (node (lf 10805715081) (lf 9224227823600260169882) (lf 7315742763) (lf 3408193)) (node (lf 4362346513) (lf 680003) (lf 1153054011731837136) (lf 1695751)) (node (lf 97318121824393) (lf 132506252353741) (lf 8523833451) (lf 13893058618)) (node (lf 132503030849709) (lf 69825498701915) (lf 141304224555201) (lf 126459138850916)))) (node (node (node (lf 873787397950718084) (lf 3959840803) (lf 12986944727638820388896) (lf 3514795)) (node (lf 10805764233) (lf 69823216705583) (lf 110016382146554406048989228) (lf 3490145)) (node (lf 12013854883) (lf 14027382981) (lf 2023635) (lf 105564391079976)) (node (lf 1417261) (lf 16376365266) (lf 139105067180253) (lf 139650862661696))) (node (node (lf 9731907717) (lf 105015777091735) (lf 15772442787) (lf 3211559)) (node (lf 119859250970779) (lf 140200551866527) (lf 139104127393965) (lf 3391859)) (node (lf 125905424130181) (lf 1794243) (lf 8523800679) (lf 13087637548)) (node (lf 7449468967) (lf 23086178390) (lf 14093884496544365527102) (lf 17047249022))) (node (node (lf 1433745) (lf 16711688377) (lf 1108016365720846534) (lf 3506485)) (node (lf 10805829783) (lf 141300197744825) (lf 132507192058031) (lf 3441023)) (node (lf 127005338427555) (lf 647239) (lf 16577650871) (lf 117659958689846)) (node (lf 35737416605737) (lf 8389402717) (lf 141304359002305) (lf 125358687682646))) (node (node (lf 14027071633) (lf 139101174472877) (lf 16040943787) (lf 3522881)) (node (lf 15100813471) (lf 1728707) (lf 1153054011731607728) (lf 15033171975)) (node (lf 792726454291169416) (lf 15101206673) (lf 8255135803) (lf 126456320278586)) (node (lf 106114751766697) (lf 105785658228184424664121374) (lf 141303419248833) (lf 139653278580836)))) (node (node (node (lf 13221798021) (lf 12550824099) (lf 1153045214564942032) (lf 3211535)) (node (lf 12349341846) (lf 106115691405487) (lf 139104127639781) (lf 3457381)) (node (lf 2751766563) (lf 114362498449544) (lf 2056371) (lf 13892911144)) (node (lf 11068532859376786243596) (lf 1761367) (lf 139104127525053) (lf 15033172035))) (node (node (lf 11342520453) (lf 9076653869361651925158) (lf 13134568224772871192612) (lf 3244331)) (node (lf 761889) (lf 9371810785588751483038) (lf 9298226494919463764140) (lf 3187075)) (node (lf 1368103) (lf 7315628109) (lf 7986798647) (lf 125355869110316)) (node (lf 12819243183) (lf 14832853203) (lf 141304358887615) (lf 15301640271))) (node (node (lf 1433759) (lf 11585104751532957909034) (lf 1108016365720617126) (lf 3424567)) (node (lf 12819095707) (lf 141300197728417) (lf 140203773452463) (lf 11543830572)) (node (lf 8486285992611741450374) (lf 1695943) (lf 136905708437688) (lf 131953610063926)) (node (lf 62126769446957) (lf 16980353243) (lf 141304358904033) (lf 138552827412566))) (node (node (lf 1237015) (lf 1564735) (lf 68727060930667) (lf 3244363)) (node (lf 15101075617) (lf 15369609413) (lf 974899) (lf 15435874311)) (node (lf 1400875) (lf 1728595) (lf 16980598971) (lf 139650460008506)) (node (lf 132504104607917) (lf 140202833862815) (lf 9482770504547611443392) (lf 139653412798566))))) (node (node (node (node (node (lf 1335429) (lf 17047683198) (lf 1335429) (lf 1335429)) (lf 132504104607889) (lf 8265145767599913156766) (lf 3252619)) (node (lf 14429642899) (lf 35738356211759) (lf 62129722662957) (lf 3277139)) (node (lf 2885984291) (lf 15369609413) (lf 2023669) (lf 2031751)) (node (lf 10994736881380318601250) (lf 1728659) (lf 16846119099) (lf 117660629778496))) (node (node (lf 581639) (lf 34638307581975) (lf 1859683) (lf 3490065)) (node (lf 6107389979) (lf 140200686117047) (lf 132507057823917) (lf 3309935)) (node (lf 6778331173) (lf 12175328519692063703106) (lf 16980582645) (lf 131952670539816)) (node (lf 8707709976289488486564) (lf 103367511432038389123694614) (lf 9335178535360133824700) (lf 15436636262))) (node (node (lf 3020038157) (lf 12953526455) (lf 1099004218327990436) (lf 3522861)) (node (lf 4228128799) (lf 175926223028256) (lf 69826438324327) (lf 3441021)) (node (lf 88859811084653856798556166) (lf 14832738501) (lf 16712130775) (lf 139649520484396)) (node (lf 12819226791) (lf 9224371956933029675162) (lf 9445881521099733975230) (lf 16107823216))) (node (node (lf 3288604689) (lf 9224227824150620029082) (lf 7584129065) (lf 3522875)) (node (lf 1318945) (lf 9445602264933327044768) (lf 7584211025) (lf 12885426183)) (node (lf 3288670247) (lf 53331750395921) (lf 8389615723) (lf 12482797626)) (node (lf 91882494582086001678942224) (lf 1135030266232520908) (lf 141304224751809) (lf 16644833376)))) (node (node (node (lf 1335443) (lf 483379) (lf 12986944728738600517664) (lf 3350935)) (node (lf 118209782145171) (lf 69823350956063) (lf 68726792429613) (lf 3342681)) (node (lf 12013838499) (lf 12027736546106338197510) (lf 2007219) (lf 94569274638376)) (node (lf 837765199746654370) (lf 14832787653) (lf 208915598884956) (lf 131954281152576))) (node (node (lf 1630343) (lf 11437512780695877238806) (lf 15369789603) (lf 3326235)) (node (lf 120409073868947) (lf 105015911309471) (lf 139104127590605) (lf 3482023)) (node (lf 125905692565667) (lf 1925325) (lf 2072821) (lf 100067101294636)) (node (lf 7449485359) (lf 1108007568553951382) (lf 14093884496544902529118) (lf 2031811))) (node (node (lf 9961593105864873607174) (lf 16711622839) (lf 61029808365607) (lf 3391797)) (node (lf 6375596055) (lf 106115691421881) (lf 140203907735787) (lf 3359103)) (node (lf 100617059377319) (lf 15906480269) (lf 17114783927) (lf 13087719478)) (node (lf 35737416622125) (lf 8389369947) (lf 141304359002361) (lf 17046683727))) (node (node (lf 11879456905) (lf 106115557187757) (lf 7449960491) (lf 3440961)) (node (lf 6510092321) (lf 811075) (lf 1153054011731837104) (lf 1695879)) (node (lf 101716168335497) (lf 123709085556881) (lf 8523833435) (lf 117660227125306)) (node (lf 106114751783081) (lf 69825498701911) (lf 141303956250849) (lf 131956697071716)))) (node (node (node (lf 11074084997) (lf 12550856883) (lf 123710025212113) (lf 3547567)) (node (lf 12416458889) (lf 69823216672815) (lf 132507057873125) (lf 3514795)) (node (lf 15235080355) (lf 13356277897) (lf 2023603) (lf 11274838056)) (node (lf 59926672416805) (lf 16376283332) (lf 139105067049149) (lf 1695811))) (node (node (lf 92918464454789) (lf 100617327796375) (lf 1876069) (lf 3227943)) (node (lf 270363) (lf 140200551833775) (lf 9298240007368016167116) (lf 3252619)) (node (lf 125905692565637) (lf 1925339) (lf 8523800663) (lf 13892943916)) (node (lf 7449600047) (lf 1794139) (lf 14093884494345342271550) (lf 14362001487))) (node (node (lf 1695889) (lf 16711622825) (lf 1108016365720846502) (lf 3522869)) (node (lf 12819112095) (lf 141300197744817) (lf 140203907735727) (lf 3539327)) (node (lf 127005875298467) (lf 778319) (lf 140754200477940) (lf 123157516910646)) (node (lf 26941055115281) (lf 8389369933) (lf 141304358969585) (lf 126458199326806))) (node (node (lf 14027202705) (lf 105565801365676) (lf 9224444023324234498218) (lf 3547567)) (node (lf 123708011454623) (lf 1859779) (lf 1153054011597390000) (lf 15033491552)) (node (lf 828755251310133384) (lf 16174948497) (lf 17114833147) (lf 131953878499386)) (node (lf 97318390276241) (lf 123710025195735) (lf 9482770506747171700960) (lf 131956831289446)))) (node (node (node (lf 882795696314450053) (lf 12550824083) (lf 1013431976714698912) (lf 3244303)) (node (lf 12349259912) (lf 106115691405471) (lf 130307900350637) (lf 3359079)) (node (lf 3020202019) (lf 114362498449544) (lf 1859795) (lf 117659019165736)) (node (lf 103915728511147) (lf 52232775720983) (lf 9445872513900345131228) (lf 15033983072))) (node (node (lf 11342585993) (lf 9076653869361651925142) (lf 130307497435301) (lf 3309867)) (node (lf 1279072873855795212) (lf 1581121) (lf 1957999) (lf 3219847)) (node (lf 30239321546787) (lf 7315496973) (lf 7986667575) (lf 126455380754476)) (node (lf 16040468655) (lf 16846135515) (lf 141304358756543) (lf 15302516836))) (node (node (lf 1695919) (lf 11585104751532957909018) (lf 9076870067985174806694) (lf 3506487)) (node (lf 14966579355) (lf 141300197630113) (lf 8855513644349823500462) (lf 12214255623)) (node (lf 8486322024707295297670) (lf 1827023) (lf 140754200477880) (lf 16644489270)) (node (lf 35737416572945) (lf 15101305037) (lf 141304358904001) (lf 139652339056726))) (node (node (lf 47832447049751) (lf 35738356244535) (lf 68726792478821) (lf 3260747)) (node (lf 123708011454609) (lf 13758931077) (lf 1007699) (lf 15436144742)) (node (lf 32438747504683) (lf 6107619411) (lf 17114816747) (lf 12885450816)) (node (lf 132503030833297) (lf 140202699612375) (lf 9482761497348356702400) (lf 16644964464))))))
set_option maxRecDepth 524288 in
private def p2472265 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ee19384cb0cf61afc351499d807e028a048c555012208fa4cdc51d0b8d266602280a2932f085c2c2818d04c9265626785c49327049c3f748fb826611121d9c4d90b890eb61d6851507651a962b2858e8c431a94310426989a623ec48e426384d214741314991824e1cf24c7c20d125526163b8877d07de1dba4bcc9791309263626984f493170944174403180620c8a4c4c087075d261e04683ae919b08fc11e8089119916de2b285b6930b13d427b834d08e20ce24c1c27d097e16c24c0c34706860c6a4bfc2a5054601824bec12902461c8a4bdc20d108925e617882f306352236100888c8b970adc15c80608b93172c28885c888970d841ad84f4888b112c285844492ef05444bac4dd08ad194621584548b6f19442db858e92e701f41f483ae92e311d40c8496f831604624b6c23902f125ae283850b12d3134c22b49678aca16ca4b2c04502f1258e0228324923b152c2698454877b146c17a850d0b4616841de891c92c312a42cf4895848a22524afc3b107660e24204495d8ffa14f43b1495b8fbe14fc3b149598abe17ec4abc5270ab925562a2855c92a7178c2af49518ad6253e1ea858e8d071a0c193494d87060e5a4a5c659058d25262948556928f0834117494587060e521e3c3dd078d225e120823f038e225a1cdc523072d0e4e1c9850d0735250e0228320928307ec0f58060927f120c2c6461d8c3a013a49ec255105924ee12b882c9273146c28483988c7719bc32e892a8c27184c31d493782a608f249ac5e50fd5023e04782408cfb19f41934933811a0ec2498c1dd059924be127855a925b0234125823e91af02540b848238aee1ed43e888d70af2146c28488228cff052c11e4609864e182433f481f8a5a1464216881f0b3d06a6139818d0351212e07a884a90ff10ac2a8887e925714f40a1822a92530774245856b04fe1634493c831058924960118025045d21b628084fd10d9248e13282630b0e036c059492187ba241248fc3e107351a263688688923b0d34239833892370f04059491981f2080448bc25105cd245606c807300c1244e1838390914f10ac45349118a62243e09a830b088d243624c84ec92170224030490985160b12427c84f0cc5241e41a86ba920b0e141c8490383e20182480c49711ff10b422048fd80760c0c19048fb8a321712411c82311f522de2bb88b691f70bec1c848f9840e07cc03048f7811a0c441d848f589860fbc2da46bb8aca16322dbc6bb0d8d16d62db84f90b6923ce2b8825c91e313f428085b291df049c3f8410181aa04022d4c539052608b22d2c5a50a1216a2476c5010b1d18ce0c4863291d7071c0bc48e986021102473c67b064d18ce15682648c2b185431948e585660ad403048e38f16128c3c748e187f615342e348df825605c214fc29d053d23761f785b291b70ac411f446d84ae157a0ccc199033a11b40c348d98a3e0e5246bc5790af60ce246ac3730849234e15482ab00c123460bc810b02f5233e14d823e919b053c03048cb8a4e150c2e78556919315242ae456183f204cc0bd455f8abe141c2b048c7825a05da462c87d059922ce01788b2918710ac22048c18962110a318c6c50c6122fe2518442917b07e425584f691770d241a3859e9173054c0bb48b789a6171245ac5290ab922ce293841b0ab922c613f82c2915f0c442a883b0915b1594247858c915715ac2c7441b8a8a151c189410188360402454c23f0a22099a447c19d111e1632453c301088d052609581e9029205d2452c14b04320902451c32306420bec1bd48798a4e21e2450c2a70a9e171244fc01505e20bcc190434f834a069c1a7804c853f0a7c030489d8a4e21da44ac14f112a0a8c44dc517048522660de889781ae018244ac2a30475224e0a7817891230d6c1ae8322911f1b24322c6af0c8922360f78060911705ec0bc810b0275222625585a0910f0e141ca488581fa026a441c5311103147c1cb487f8622116a320c6c50c8121f6327866c90f70dcc19148798bca158243bc5e70ac121d612b82510f2121ce1c3807a8d371aec34d47698ed21b9400a487181fa0282437c20309dd21b636782c490d715142ab486981be02ca433c04f064e187435f867a90cb0cdc1f348638a861562430c3e10729217e41882cc8d2b1a5c34a485587060ec2367c5b10cc3215436746178c2e198242ec6d10d9d216e215845690b31b5432ec6bb0cb9215e1c2852490ab1b4433546578c2e195a429c3830755214623c858c8d6714142c786b3109f1b44360484d870e0e52425c0fb00c1212629485588c4b1acc282460f809e183c31248478236088a422c1230445210e09482229083044c0af483f8a5220f625384429077081401f8178907308341154837824e088a41ac6110d8d20ce16388318cda1b0e36286c2905f093c416c52b0ab520ae1c685248d3f1b4434f48298a7a07540a182c30456196633586078da21962302c0010c0e181234ec6af0d39209e1078222904b083411146758c2e19d2411c3dd07ca0ce2410c2a7056209da40fc3db07c60ce240ec0ef058d206e1f0859e9033094407c8817807e026240ac66f041a088c308c6110ca1204e19386830c1b0004307860c902315ac2c6464f8d8a193a407c04f03ce186c35e86488c07013c30e86018c06180400043eb879a0fac207480d86020e42405c1dd0589) (ReplayFast.packedGroup 6 0x28ce519846d0e2528e6077841094671adc3b28a370e920784518877114661dcc41b88c581de231241bc20d106d28ce35b8765146e1d240f08a310ee2083407782cd0cda193c1118a3308ca1dd251bc549105d28d610082e89467149c08d8123137612c43984a318bca149c2ab851510c128be3d1859e945b095c3898127028608341158735044528ae0ff864c8c770784145863b121128a62f28a02944f173c2ad4a258856116a511c399087e169a510c0b304d9287e14480eb058d28762a388528393071c0e485c4934308744d048578a56215a481c2051205286e2f7855694330834145822c919f085c4674a1786e60c9250ac11502b5242e123897f047a08fc0ac890a86ff0dfc4094a138aaa023442a4a118432086c1784a0f8a620c0422388818a16220242fc85f0b25283629b83ef0b5d282e24181271413163441a8222940f20d44554a058392056a501c5470aad28062a185d91291218e2ed88628a1b143422040c385060b1c061825e93ff133c2bf85c293fb074414682c493f7154c219815708ad27e630e89f7823a18024fac46b10cd1a86109892a892b0a4c2d84327892a0c9c35049f38e161ecc43349f1871214924f7c42f0891061623781848d5f1f34009800900221aba4f6c28513d7078416249e78a5a128c2cf49af93ce26ba4f4c4ab096a27924f3c4a3095e27963e380130012004400a49af8fde1efc2548013001226ba4f0c4ab13c10a663a084a30e7907660ec81e10e650a5e14c82970c39278e14288a893c312c43f749df85ea0bdc29249dd86a60d5c20949b58aa226d2140c1d105020b124edc4b10a5a169a063c0c7019216ca4ecc35906ae16ba177c2ed05de07fa4ebc571052a13142d849d38e3a274a4eac4850cf9274e0048013002219a24dcc2851371274626185350b5d273e3e585a50b461264254857b10e1273617e8440939714dc3ed49c990fa088a4e3c549049215624d6c785135926460918990938b19ac42e85b493870a34147860a938315c414288dc937f1d4c009800900221a5a4dec57111b926ee2158442937315c44d949b788aa116c0e484e0936b0c44215887f08aa0724270815b08e2042c22148dd8a6e23724d9c535098616c23b4c0090ed126c629687f090e3002443841d783ae011c0ce441b8e6e1d042548009083526be0088684935b004c00880090d2526ae29c8141098a08ac4bcc8590b61247e336864f10891a9e1d683b10b76247a027c04f0d4e0c3a48fc51f08a9239e1b2886691b311bc31fc0010c7e061220dc0110026106a454c1d505891da600980110ed121c600980110d5921062f385e50f1105fe0bf86028f6b15142a387d68f63151429385e30aad1ebe29c822a8f57152c26c84548f4f1c6c38b86028127036c03c80928f47142428d8394845f074c23e886682df04f4117807d013605bc04e479f89b210c423b479b8a1623623a7c07d013507ae14d826f048e1e0417081eb128202243a7478183ea0944170474f842e08ec11f85110aa609940c5815c8e6b193c32d47198a6210b42924709843e087419a47038a62203237bc2110c091bce1a6834907311bbe2c182648dd71c8c24187268dc3087c1c38083015601ea36ec5930b1a0f3c1eb85670cf91b6e284851b072d1b16287852307311afe106822c88b31164289845c815f02bc19a46bd85e20e62026c01b00991ae61ae88a88d6f149c43840158e06005235ac6f70d6d1abe38486b48d5b1c1c35746978dc21ab2349c6e90d2d1a2e37986928d0f1bfc34546858df61a1a340c70d0d0919a636d868088371b7433443c78af60f1a19cc6ef06710bce01782f286ab0d7420d4313805a2102175c35d0625009e1aa82eb004d0ce637583388027004c19c400980120ce2008c011067100563d580148d6f1e7c00a46b58f620052357c7af00291ab63a780148d2f1e0400a46938f360052345c7a700291a1e3d180148d0b1ed400a46818e320052334c73500290cd619a801485e70bcc00a42f585ea0052195c32b00290bc6178801485ef0bdc00a462f8cd218ba193c693064d013e349804e80031a4c00046378d6e18da30fc6bf0c3d19de35f88e68c371af430d46478cee191a282c6c50a091996362866480d71a5c03546278d2e1a2a311c6af0d59150635c85408a0b1ad428243818d0e0e0230fc68507010c9e340832680d7189c035404f8c46013a30dc61b009d182e30f804e8003182c00048cd84962332459c44b12f119ee1ac867a903f0bdc40f48a985e622ca43bc217115121c612a8876878f0e141e346338a4e247a0d4c4a1035116a610b8632820301d408044cb842616a21fac25510e1051e012814687030bb41c0430f86b2132a019c35707e900860108032804f009c187408180460202430c52f10c1268e15889a2935317bc2af48a78a62229a48ac35f12292486297892088370bcc20d49a78a5221aa1bdc35b06f5024e015809290830704420415d805a057226fc36109bd056e016815a82bf00b40af440986be1022270c36109c1102e1af840a880f0d7c203431385e60c4a271c36109c525c60e28970934b154418884548c43188402749a38a9e160c2e64899806e05c2333c6770ccd1b4612f864d0cc71b44331462580e6226208cc42f023107fe368862483db07fc0f680609343062c132499f8b0a0992351c4a709dd)) (q (ReplayFast.packedGroup 6 0x178c3c94a9395161e542eb878e952317bc2f9878e951f1e1c2f887d8908321043f44a278a4e289a14bc539052e18741f885b2951b23440af4a8b8bb617c44014a898f1217c43f24a8786c20d7c2e14a858d8622b2541c04502f52a06021817a94ff08641794a7d8816107a53dc17300de05da047c21b011d29e62158135025a0bcc22d489b8c9e1b0c11185010b2108ee44d823a90c30e0c43046d1841e15ac368822294ef1f2c24e84af10e129d63e584a9093221c222ec551062211724f8c5810a9a27c2539c72f02461c42538c56708fe1632121c52f07290806128820103de25fc0308089048529be042809e94cb022404e4a138a96284a52cc67d14ab0f3c5324a338446140410888ed0c0a16341e783d714a928b6094848f044614042c6490b8aa6242a509c4dd055217123bcc16f0ef122e612588b894070114125808d013d27e612589f58112028220ac0a301aa027a0d6c24b02a605e4051809f01aa240a068c1ad082a103c03480d10c15206e297881a916f17442a588b692f30484300495984462476090860491d312ac13b487f88561df629684408ef7133421889a48ee7133421884568edf10ac43f8a0513491dae1888a128ecf14c4474471389a6152c2e180e50b89192626084e88c3707e4277422f8a5625120f3c2870512183c30d8649045e0f2c1e88a4b0d06079c372c56709021632117c61b0c92163c2c985670ad208bc433849303cd1a462a185d90aad08be244822e80671a44019413f828204fc30146e394b2163a353c2f9072109a62a182688c770c443534445877622ca134c4d304d2247422e8433038e056a1d6c5ef140505be0b7852b0dc505be1d6877b0dca1d94222877d14a21d240b787130ece1dac193c143051614e42b2820d107218ec0b1865b0d9a1b5c327858d0b1e16c44b38837108a0cf426383b9064d1b8e372876514a21d24222877d05160eb43bd85390aca05bc38987670eea15142ab81630d9a1b5c2c6858f0b62259c19e846b07721b8c2158773090620dc33d86110cde27f2371ca510e9211143be85390dca1d9414583ad0ef615940b787130a8a058c36b85b1097e1b8c188876f11ba1dc422b85ef027a1ddc41c81e10c0e19ac4844163841a19d432b861702c60b12371c53908b6115409e84bf12f220e2222c54302de1c4c52887490dca1d941d6877b0eda1b8c3b3876b12b211e44fa87730a52252450085d70ee21ddc1ea81e1091211f410689f90c22088c08d811d0886111421682fd0ed20edc40949f98cde1b1c5328a6293eb25642a1816f0e26294437283ad0ef6120c3bb85d70aae142c2848a2d08c61dd24acc54312b21ddc4cdc5d714ad25660b7871312b2119c3b9495994a21d2410686e50eca0eb43bd816f0e26078437187670ed628043b883d50b26217c36680f101d619d432b82c504460a1c4fc46e584aa211c12a855f0be228ca0b7c25702de1df416fc543108d05be4ac899b075a1dec2b2858b0d821b3442e867502de011412b80a308da17c43bb83ad0ef615944fa8771008a095c3b686e501f20b7c079806102f205443ba84c3141a1dbc536c52b130b151c2ae4959933611b412b83ad0ef625643be85650b1e095c23689590efa1b04366885d0cea26140b7c16f0ec925661d6877b0a86175c45a89589337266c4fac46d14a21d241d6877b0dc61d9c3b585d90be61df43b28565051605bc106866b0cda181c42e864f0d86088c2c789f50b1915662a185d70ab126163be8a510e9214e41d6877b0aca29b42d789850abd25664ac8776930b0eb43bd85f10be61ddc4c284830a8e22d43b94a6d875a1dec2af85f10eee130c241877514c21dca4fac33d0a72159441c89670b6204141dc846b102505be12b8a510e920eb43bd86e30ece1dac14582c5058e039c03381cd041a14e42b28a6d0b1e1aec19e8a6f0c9a088c08d817302de197436a89670b62031c1dc81af13e929be19e85390aca181c42e883912ce16c406381b5077227d2536c20d0d821b3430386571072088c09e811b02e529ae2b2894e94d314541cb4a67879629962b4858e82c708ac0b1822294c70b141668a1f050e03c44334a618a8a22d252fc1df01e20b3252ec515072921b6145863b098607844364a5b8a86176c4164a5987920e5252bc52b0aad197e06a80d90cbd295623f867c94a701d418e4a518a5628ea527c30107252936146828f10cd292623e8a489497074c11788671493159c2c64a478b7a29160e582bc94871bdc4e14a3b849e23224cdc771075a0f543bd495f875e09040e380e5057925662418772908f14ac2ae4731823a183232fc99b047d189e2a284570a16155a1d6c9591476211c2f1877708ca1dd42338773085625642e7877d0d6e1d9429383ad096223a21d2c65f0cba189c36a83a4875b1cc40ee824f0e92095c389820d108a21f44844091875a0ec44af852301ca02424acca310d6e211c2f185cf146625624eac47b13a929062188524947f0f741ca4a3d86060e5a473c36911cd28ce3bb86e50a8a0d543ba84650e261ddc230877309c70c044a141bf88820d0427b84ed037e138a1d2c3a509fe2372516c4d30b8a170c22b80e503920aea423ca330eee1adc3b2852708da157c2ab87130f62093c28985330a861dd43a4877d041a0a2c4958a2d0cb61dcc32784a3108e110a51dc2570e25) (q (ReplayFast.packedGroup 6 0x95c2ae43a587de0e92126c24d1191015e44880568e3b149c2f382710b411bb62aa82171259194607881e30599015e02b871c8c070484301455981de0b32225c1050c05015e02b87ca86c319f41afcad506bb1bdc111435b89120f5c2c9435189161632199c11302b50cc64c7885911e9015e198846500ad0cc602b87c30ca2119c3df405786b60d843e3805709da1f2c1988257049e0d743e187530e3a0ccc3c287c70f2e0d442f185d70f9a0c9c3e84333866209543e543318f8e1f2c1b0835b00ae0cc43c285f109d90cc619887bf0f96015c3e3835b06c20ccc27884ed039a07e42f185d70e6e1f343e8848f162a2c6c3a943338f8e1f2c19987cd06c20d6c02b85e309d90cce38e87cb0f8e1e5c1a883330ea60d7c2eb87d106ba0c9c3e1435d86ba1f2a1afc7c706c20d6c02b84ec86671f2c2a488470f950cc619980570f8e0d6c1b087cb09da17c4198871d0bc61f342eb87d10f0a19443e1879706a20c9c12787528667015c3e3835b06c21f2c27685f106621c742f187cd0bae1f443c286510f861e5c1a883270ea6152445a43318f960cc412b88b486631f1c3e5836106b6015c27685f10f0a13c42eb87d1039a1524558875302362bd2194c08504810b4e078860e851f050c11442098d8629aa02fc21315d5015e3e58b0b02c211e43e3833106660ca43df89af094e2b4c2948737051e1d4c02b8b130fa1015e02f805706b60d7c1b085d70b92156427a82d304110a3e32887c30e6e14a40b0805f00ae1da458e87850412112c2f785d70f761f440ea87970dda0d4409186bb0d821b3442e86750cae132416282cd04460a3c07882110c050ca658587c7150e10dc1998329097a178c293816100be015c1ad836109ea08244e38b0f06bb0d7402f83610a8a1154511843302b52a1e585816108f21f1c1ae833106c21eac5668a870b56118c3e1854508aa109c5864b1d8be2271a543ca87161f118c3e14a878fa2175c3868a870a320d741b0845493471524587476986620ccc1af832906c215ac2b2876913461f42328c35d06c2151432847af841a0a2c3d74b1b8a92211a0edc677039e076c30e4b1986020c6a58bc1d50246066a58ac90910621aea589c6bb16231b3432b897a961f09344234b0d8fa215941ae835b0e3a049c2c686c70d3610f417c831a96171c74448c045112108c60708aab00c108a611884fd04511b3e2b286cf13d52c262a28456960f181c42e8a19160b25cc2d9496f829a25ba4c9c9930e4d2c0e3f887ff0906201211ac3270eb901be06e8625037a0184037809b014608d40494b018e4207843f24aff8aca237257dc49f15f52bf625a84a100252bee259801295f31ef43d087590fda0c9c3c54af795ee2be43f684650fdd2be623184670fed2bde391872708c21c9257ac20d13922422579c2c510fa20da578c5a1069a168a577c7950bb21e22576c8070fce17743ff4aeb85261eba432c32f10c92ba61ee83e5137d290e16682c70446077c52146ef85421bba573c4f5068a13ba368c1290da12b962d981b70b5d2b8e17482e5040e234a4cac57f13292b8624b844295bf087c34b4add831206924cfc473133d262624c85a087170e2c4c44adb8fea0a2c3ac4ad9891a2b5e1e8859295ab047430248a18a96116422a851908662284509815a95a7129424b86ae95a30fec2104acf91e224aa4b7c21d086604ac4b74a198a722862566c4ad09361aba565c18d0936133423b49a984ae26a2564c58508e609b2286c51f0a192b1e3868556958b14c4440844095871d9c560c30111012af64118ab98a5e0f742cf41bf894a06fa47bc55511ed197e2a7865e94970d5450d4a2386ba0d8422c49dd83c6292a068c9dd01a106fe29481be874714dc1d148e786a6239a09fc025027d228e2968a228c772244451437f8a9618ea176c2ed06fd27ce3e789f28f4f1b643d348979546225a32fc2b90cbd09a62eb8268913307dc44c48ff8a6223fa499c555126522fe29688be939b10ac4e64a89894a273220dc7ab0835023e2aa808e94b72a4454449e98a5621aa43fc4a310fd278612a8a5a90e314a44dd47ab894227a214cc9e105311e7e2bf879e8edb10c43d547698eda1da21a5c7cb10e101361a5804c86ab00bc1aa42eb805e0baa55ac7d100122ad2444c5e311112a4e0c4826488170eec2054a8b9526157a386c5430e1a0d5455e8ab904ae157c5458101808a028c1918101013d2ae62728abd0a862ae438683550fa2095c02280a3114601d41914a8b9516157a55fc2550abd2af62a1872d0a8a1ff428a8507072e0c0423187f493ef27dc111494b929620e255dc8350b252ae62a18ab90fea2aec12b85430a8a1ff44d4846110052aee2a187f50e5a150c2a284630ff92ae628a8507156f0c041cb4ab58fa2004c008868095670e0c3ed40db84da036c510431d87520c72558c5130a0e110a557c21b0d592ab614d821704792266098889891ff0c0447f4aab842e053c156823c955310cc0a68456950b2a1436943a387de237427f83a281c30904070823c954f15942d74aa58b060ac42e24aa3805600b41204aa182e6005c0bc403783ee00dc54fc13102f519fe10c867e953b122c35d45ad8b5a1042264c535051a13242d8403d807a04d40bd4a9b852626f254cc8010b9e200a54bc7450b9e1d1a54aca950be2179c4004a958f1e) (ReplayFast.packedGroup 6 0xbf400948219042232c4e3899113d22cb42eb8afb0f2e2b8a410c7110a7e1c7a118c3ad0a662d4c1188821011a1e7c410853304960234383814f113200fc04f4899811a092c4da80610a462d02410c5330e0e14ec0a9879f01121cc4125804502f201cc051479f84962d62398c153049626d4030852112e91c4e44c81f711be1ab227dc67f047a1ab41b8c523147908c65a983ad0a6613ec1ce808d0462256c1b888050e52208447783898a62264a1b8c7290ff22cac23187f084632d4c27d808d0e521e4438383ad0a6608c41b888050e261f9c1fd83af0a360e2447085c3056e172c26c884b06960dbc21147138e2623bc4104713873a0234299842b156614c41d78541072e0ffc2bf830686e3023438385330aee0dc43f383fb11c22d2c1d782b709b20e24425834b07c62b421b8c5770e0e13e427e85330e2623bc53982230ffe193426988b7164a198c2e1827d05620ffc3bc8a7504ba05f43cf834b06e213b2389c5770a6610ac2968541873a2acc389839684630eb427d839d16a602343c887290a6608c42a0873112b71f9c1fd8ab3075d1cc640284f909fa10342ff83d50b1e1b3432b8223108a046c5aa4541844a16ac22685410e0a1eb42e985d10fce1ffc3988b5a8e272acc1858b3c89f72d4c3c88729075a2d3454387f111de1c4c40287970ffe20843f384fd0446184436386530d3a13ea410c4fd12b51c4e3948a8711de1fc42bb871316661f9a389c5770e522a1c29d8533081a29cc3ff84d3116e1c4c2e18407066e15dc2d58abd15e212ac4104a87950e2a625a7c4b108912d365a9872916a60eb43c88231150e2d4c54ccb2f10092a1e594853a920b14c422484b3093e0d2c1ec8904846316ac27e87f111de2a1c4028797044608c45764a8791de174c2e887e716b61ffa539c8ef16b526d655185cb1199231e0a588c693270e0c55b495d9532264c4adc231044523de2508a86806b00d405148599546172c11e823f02b2022403047cb808201823ddc7970fc90eb647b83ad100e14e43af43ad875a256c12b8a6c875b14ac539872d12ba1f2c3dd895b10b20eb440488030f2e26d43fa4a738a5614e4388895d0f961eec4ad8859075a1d843ae8797136a1d624aec95d0a6a14e43ad47cb8f2a14e43a547bb8f961cb43f587630f76149c29488090fea20dc118c83504611eee3e587630fd61cb427e8ac70f76178c40482310d9a195c41b8825108a1fd408d8b4f0e8d1eee3e58ac70fd61cb42fd880303c21eec5a687f48f771cb440181e10f76046c091887109621d1a3e5c5390e221d5c53985270a521d843ac83d5024e1f2a5adc1e10f7529ce29c87570e2214cc2ab8b5b0bc61d841ea87cb0236049c5398b4f0eb12d6e29c87110eba256c4da84670eb1256e4ad85390a6e1d525acc24116ae2aba5a2c0390496054c11d8241168a189404c4b578072027a47bcb53100e14d429b87f90fb62acc47b4b558e86129c29889ba96a7093c5a8c533108d2d3e2538870969b049c3dd4b1396261b323ddc0ef0f752d2e2bb85d30b852d2626c843108bd2d1e250834a8a771f6c29d87f8968b14840a9845b154229fa5a1c57f0e311ad61f286b4968310141d74b3f860e111a4c0c3830a660c441d5876d07fe0d2c17d898107252cf6557852494ff086c53f4b3b80120044009868a8d6b004400480130d692ce625a8a87950e00440048684966f002409c430786160c1c19c8afd8022004c17846878022004c00486869143177c18884d311412bc629785a315e20f741a548db842e236a27dc3730e5213ec27c84630ff22cd423c859115fa10f259ac4d309d92cce27d84fd0a5e0f8440d822308f2194c34e843d08ce0be43ff890514e92cc61818392955f08645574b2f8a620c0459687f90a762acc1cb4b2d89f213f421588a70ece046c23c8a0896570e0c2978ab6965310ac3b38a77070a0f743814b0d961a1c92593c5d70abd2c962e585c70b8a101426b8060964713e449f4b21805600b411d4b1d8942274a577cb1d15dd2c7e3fa85d90fc12bf617c8afc963b17cc2ed87ea926b2c7449a8808963b173c2ec87e89627195c4224b0f8ff614f43b04b0d8a7a1c42585c7ed0a7a1d62575c3e5135926464c88aea95fb0f241c94afb8eb214fc3ea49918a7a2642575c75b0a7e1f5a571c75d0a7e1f62569c75d0a7a1fda4c8c53b0ea925f64be89910e1d2b3628f838f08912b2e28f84790885253e180850d0e0508c627c894e80af015c118488d80ae2232543c05715f928a602b8afa80df015c0374a2380ae2b8a100c0570401024602b8090835b015c0d6490b80ae242a481c0571205002602b80088023015c008494180ae2502009c057002507ae02b81ea92ff015c4bf462580ae18922e5c0570b95239602b88e491a7015c46948cd80ae23320f6c05703d9225e02b8896877b015c1de48f980ae23e240fc057103d212e02b884a853f015c14f406180ae01824e4c42b094e1d9a4e3c7610a7e1f72184c309072524b6139874291eb085c2be8525086223261ca889187ba0f941a548598a4e28a23e8c07100ee05e23e6c77b0622214c4c083bb06951f2e27e85b78b6e088a3e3c4310b0a2b2a3e1c52907591efe10b87788f7713f44e482cc8f2f13e427e8a0a8f0b20143a187ff0a5e15f425585a68ed30a141634753842e090239bc5450abb)))) (q (q (ReplayFast.packedGroup 6 0x1e84146453b886214ea3b4c2c70cd619b442e864f11e2088a351c377064502460468090848309043f34641870a0e5a2fec221072a0f7457542418f221a8c3fc85530e521c143d687c901de0a3440282410ef215c414287690cd621744e085b30fb62acc1f48986851b29ac12cc8df0d9909062a9852f04822acc47a424187de03bc120866d0c9e19ac42e857d0b12096438287ad0f920d7c0cc874304e60a3413e899715e222442fe84e50f090a361f788f104462ca447741998c7a193c32081d5024614f4422828d13860844023819891c71fec47186cd14d5238e32b86750dfa1e943e0845c8d471a8c3f348df8cea195c22ec35f13fa103c163845d0599234e3c588e3158521562aa808d01221b4c42a809e9193155404683830f2e257c11f41178afa14bc10b8555011a0e0c3a98aa313be045c4444855807629fa369c555011a027c04e806d112d1a8e3c887290e0a1eb43e48855011a1a8a104c2090da5215639487050f5a1f2442a86a38fb60fbc46485f9100a15940778a6b0d821b3442e86750cae2a9c4e884f9059a290c25f87ff0e86073435188ee91931ca423187f10a5e0c04490839714ee1432120c58909f224b412048558e521c143d687c910aa14bc298880511de03bc53586cd0cea195c52148a1824e209a42ac55510aa0e0c1d78395062f0e5c1dd83170812036404d48898afa14bc292487d94d61d123e5c1df0c151e5e2918a7f12650b3e1678768846f0224022824b120605e40bd8239046e07241bb88cc8e63053c0b8407380e605ea35ec2f50d79198613e82850dda1de22d7ca2b104d1686293888886ff15f41bf453d83aa0b14335866d10ba193c47888448a77063423b453580521f2a27ec4b113dd13e60ea82cc88bf0fbc0a9855311ba16bc13e84bf047a148422b445d83be270a207c0e901da182a1d9c27313b50ea60ea8558871303ac207431d95ca19ec2d742ff93da0b3e43e882684d3207433089c084831d0c40282c7059a09f40f0899711221e12118c123104e21f44f142218af229020e4c017003a0c7a0aec9cb100d055612f80b7058d04562988990812b092c0a98b45144a29fc12040878a6608c4464870708ba021c29d87f90a6a14f4403875f054e091c046823f0476147410c85c703920574202891900c1021e22e88c90e0e08c42998115100a13e4403826901f203f407988e111a61f9c26e8a130442172428c851b0b0616041a584070ef20fa41ea80e70a662544365869508220d8c18888af08be021c04a8155063a0bfc3564269859e09a446484f9100e1174383823107121ffc2698a230752234c168837713190ea61d482e68713232408a8805071209a43cb438987120b3a1d4c8f9080a1722167c2690462232427c88070fb614fc4e3875e84d3232411882470ebe14fc3ed82bf10ea13e44038115114213f2110c57f0765045622e88c9046214cc398895d0ebe14fc16787db0aee1c1c559852f04d2136421885c50b86149415085a1010e0ea41108115169116862bb8a1312b50b3e46482310e6211742bb88df057e21d4394895d0ebe14fc3ed87f10a6614bc134833709b2171423382cf0ffe29d42d0495d919208c4383873108ba15dc50988e1048e271a46fc8c91651216601a80608e63232440384f98462232429c875f048e14dc3ed808d013a1c1c07c897f12b91176464823108ba1fe429a88070bbe1ffc27c854188c21fc227cc8c9046211743fc8535100e14cc29e875f048e14ec153808d047e147428785210a8108060a9820102f111764ba88c90462237c2ea88050bbe1ffc2f087e70e0e13e442c87f116061cc44cd875f0f2e03e4079806107aa13742c586cd0cae20dc394815108b91e5e46487f10f2e2664394473191921fc43ff8707046214cc3ed853f0ebe27c407c80f30e62119c39449f191921f6c29f875f0462271e29982a712ba02144c0803b014521661c4885893370a9c046895c932714c455b4859919221643ed4981955e1ab40ab823c90b3237c11888c90a7e1d7c4ba8533130214c407c88590a462abc4c8c30b072d2606464853f0ebe14c4299830101460e5c020852310b125d611888df0bbe175427ec8c904620afc43a8729100a1ffc27c84fd165e282c3f848df919208c440385390ebe091c29b87db011a237c4aec2470e0e08ec0ac895b813a238607c80f300c12326464823091bf0b6404e48c984aa2d42460c743095a126c1a543ad894a125c1a5426987062322118c269075a08c43af853f0fb614f44c087f8916f04d409686ac913314b409988c0904312cc24f834a8edf119c3f842698ede09a23ddc28703a60b123b7c5330edb095c42346518a522b1a301c5d70bb21f922ddc0090022004c342437f84e61682134c3ad046220842998269161a0dfc58585bb161e1e5c4cd8ad28b77232c1d6437f8a52264a134c3ad0462208427c84fd0a660c4446582690b761db41bf87150f161e4c505878e8b770c4422d845913d2147c2dd83aa86ff0eb41188821062209a446585ab0eda27a41bf8b1f0bb21fa43dd872086ff1db44f4837f00fa0c4413488cb0b5613f43b7895d027a13f4233871b0e2e1b64388872b16461b0436686070cea195c1148651143e088c14386028edf27a41bf80870622287447e85bb0d0a10cc4d2476d86221db4294842b0ede045408589f1088e) (ReplayFast.packedGroup 6 0xa36016874b0f2608342b2828d0f16049c1ea85b70f250a361c383850a8a14ac37489a70bf60a341c7830706161af424b8773021621c20d4c1030e2a1e3408e8199061e00b43a5820d0f1a118c3c585150f2615940d48301051b0e4c28683c9094e130a0d4c5fb12910476147811d0332040c016874b051a0a4c3b283310a5615141ca85fd07ba0f940d489ac8663040c38a878d03320a3c187c29908c61e2a14cc52b156d0a363a58715061e1ec43c785450532119c3c541a9851a087c0d48692861f1e1c3c6833108c6234a147c10303321c54165878b08c60a3a165c5150a3e252418083690ecd0a662c4852b0e2a0a64232878d134e0c041b48ac285332a542ab428f8f1a1ec4233878e848304f425f8b08823b0664081802d0e96047414987650a8e0e0c11783dd07ca26b414681a90d261b84204838a835314ac51e411d82061c5401681990a8e0e0c295874b072e04743b285710352193441b83010f1506a6303885d160a1afa08ec22f07ba0f944d6802d0a8e0e0c295874b04821934146820d108a04740d48732851b10d435441a98af214ac1cb85a10f1e11943c685fd043e06a4349424187060e5c016874b0c0e0a3c35f878d00fa17f411883af043e102434980d90032026a0ccc1030f21047613984fa820700b4081811c830b1b042c74103820600b4146828b005a040c146820d0d6a2074335866d0c0e193c3618837131e2114111878510fa046c4718871134e129c2fd4103805a040c08ec7110d6a0a6438f83ef0e220a2c36c87170e3603bc40e894b0cd619b4339860710ba193c34a8a1911ba16d403f856d0ade06d441281050c0a1e9c33e83d306ce1042081c1030d6a06140cc816f0ae20a2c0b186d7138216c4077811d12961f640a187b10fad06662be820d051614ac0cc80ef103a252c0b1866b0cda00940a081430d321b5c303864f1432088c41b811b04820e541e483dd07ca0c3c16584b111ed0c3e1f883ef01021e644fb8628859716cc2da84110ada15bc25f8359059601fc18787a5114e1e82165cb3b0a761f5a120c2730afa148c1c2838701ba06341de82410b4e276c59c4241870a0f942cc8acd0b75037613280dd04d50666106828b08be207439c80ef0cd60fbc12087690e7e046c453897c830b040c35a852b005a1d541f78185011e03bc165866d0ce219cc311869507621d6c3d881990eb90da62cc83928333078432780ef011e15f414287510e9a1b7c1af89c303320da4397841104e60f241e683d30b4e19f423c864887631d541f7808f01de0b2c336864f0afa0a143a8874d0dbe0d7c0cc872f04e61684232875c859715f427c82cd0e5e078413985a10eb906163aa83ef0a7a1cbc165875b0eaa0fbc077818485970b2c134816e859715f41f782730b421d7407782ca851f181c1208973051d0c5e1458b06820700b435a810305330a2c2a383830a5603bc163866b0c0e286403e83b1075e0c5c11741a9803600740d4423188661aa2081c0ef0a8e0e0c2958103011e08c43ac812708c61d6c3d8875d03c20b34336864f045e088c574820b044108c62a38383022a08c4574822e846315f421687190d522b7a081c0ef02061d6c0c283e9062228720c2c53d0ed21cbc08d81270eb212c443841038e9a1b7c163866d0c9e0d7c31e866b0cc61d4446f86d70a8e0e0c295829907d20e2c51e86970206183c354816f0ae2083c118825d0b6213240c246a9843a2222307c43515d20e5214cc53d0ed216cc165872f024e15c43ae829902de178c1bf4451836a1144187c8e7061e19ec35483670c1d17e607783d50bf10a3636f874d0ea20a343b046b58e5200b43af828b01de252c163866d0c9e059441244c38f261ccc589858e874b0e9435f40dd81ba02ca165c1e10986271416542ff843e20aa177c28b02c61b5c4b3411d8ae20a2c106845f13da0bfc4d584c10cd60474303866305de08a431f825c89fb13f4378466187ba1ad2169c0eb05a517e641986a48453008c012822889fb008c1d2892489f72114399445f923e22a215ec45b08aa042c502413f827e08aa120c60710ba2b3a047c28b050a1d22016ca51005a201a02dc52d09f900b6120824b163600b202cc10108d900b63f38791005a17e4120824b100a159402c808f0fb6082422f4059900a016417587db07de03bc53583d50d961a54208804506c60c8a02cc7f90aca092c2aa808d0cc201140778a6b01421b04366885d0cea259c4d985b105920fa43ff84bf039a0ebc27a852300b500b63c8852f048201641258553005a054c3cf8085008a13ec0bc8625014502460a9855314f222e2047c1530aa6092c0468091011e22945ab82f280b3090412580590aaa0bac15e87070ff221540428089112e011448188fd0ea50af602c855505d6090427187f0846f240c0bc40598482092c15e804500b20bac01687f90fb603bc42a80850112227c3bc828513821b5c33a82c9039a118411b87fe913f00b455580610d46225e23087fe90ab0114125809e846f08dc3a9c8d1113d016602c8240857b0904125802d00b20bac3f880450496231c1918321060a227c50880850142016e03a889680b3092c42a403d8496011404680a1047e08ec2918797029e0ebc48a803c805b00ac016805900b62c843a982bc8b5f083c2d7424194a20902478c24f108d1e163f987bd0df2)) (q (ReplayFast.packedGroup 6 0xb1c41280c508bd02f604385ab057e00b402789a9086a02f43fb89a3075d02f604385ab057e00b44d4846113461d741458185017a1f62027c0870b560afc016852b009e1c8c2b687ed098204743f744c18f7a1e8437c85ab03c213043ac8adb05de06144848b150a761f54336846b09120fcc1b0c64f06c113062a287bd0f421be404385ab057e00b412785370faa15bc29d89eb098219ac336885d0c9e1b0c4b386bb07e612241b0456f8df609f41428779042e08fc11e8089010a055c0ac856f0d0915b6391852b057e113451d8af8809f021c2d582bf005a14ac2b685990bde21ac51b87250eb61bf43e0804e8b33166438d86d90e2e1c9c37587250d761b342d083d3053116862a288f08b3314ac23387c50e021fdc027875d049e25522b7c84b10b115b604385ab057e00b42a385ef146e118c2b3c7110516061438f80bd825619ac36082c7017a1a922aac6df0e9a021c08182598aca09622a3c44d15ed04762f7886a809f15941458087106e04740b1864d0d9a1b5c3038a71009e117a18bc087005908be2b2864d0d82209437186bb02362b2a0c2c5470aca0e0c11783170792061224ec49d11fd154e23c894e84b30f2412c858e8a9309a41f085e914ea14f63d1881a87a716ac1458adb0e22118421a875a845315241e941a98012004c4ef41098c0e198c42e82290352103c31b89b9042615c4084805e85df14e417742018aa6080229dc0870d9d02562a9809480af085c02b44c38a9e130a29bc24f14d9016e097805a862f021c18b413f8a7e04fa0dec24b0379143604385ae807b155401e4201848a080227ec5510f9913ee043894a82c7021c0b1412b8a6e04aa264c5531301015e55180568987092c4da445f810e1afa22ec087107111461f08660889f153c46d444b8a86289a21ac52b0e6d104e2be871c87e30d5442343ed8be62afa199c1c106650fae215889887a7154c3fc41e383c60f3607682cc81531f2438287ad0aca1b04366885d053226cc2d887f10ff212fc05443bd83ba249c54e43b184ae21e21d7c56509061aec360885d13b21b3437e87a50eb60e9614582998cea195c16282c703c6074c14c43578afa09cc1bf83570942168c1ed89d28747179429387ef0fda0e8c436875886af0f8c25a85a4809f20dc32686070f5e05041458af30b6616c40ef80cf009d0cbe294811b024620f43a241bf865e06fa081c35702050c9e2f787b70eaa1e6419387b50aad0e8e2a4892e82130974084814682070bbc3a840c5818a040a1d0c903150201821c4c017014502d61e080b4867f0bac43d430f8bd20c3a19dc04502ee05ec0dd89031096022c05041bd808a054c0bc855308ae148411e81bd1096027405180890a690c3e251881f117d032e0e08922817f154c49b40a98aa6054c42d40498ade0fb42d9402d805a01243b18795100e1c343b6872d0fd61f3c3d9870b01521b3433a8163143e0a1c077808081530c3c0248807101200b43f583d50f2a1d8c3e787b30e1622ac2c785930ace15a41b4872d07120cec19f80ef074219b433986310c9e1a5405f835f0822032c31580a8874303bc50f881d059a0a1c0ef86210c1618b41af86550c2a0e2e05480be87131f3c3d9870b0cfa0e24336864f15aa20921c4ca1f0f9e1ecc385838883b7287c0ed43898662298a1b4c70d0ed90cc60ef833083b7076c531435d9086123c55d433183a227ca187c049061e0b2e386876d0e5a149c19887f505962ada198c4630ffa1ec42338802861f01244034103858a0b1c41c80670356112a040c6750cae0b341af87ca8093012404087e90aca1e24016875702061f9c12b852b0e6e29b43f187d302561b0437181ff8a2a211a095c5650516181c42e812b0d7e0e844b3412b841a0a2c303885d03fe1ebc22785b0810314bc0168103010204aa14cc0e9051d04ae02487e680b304ac0a681748093040c024879110ea29b4295873705d60162146c843106a22b2134c52f070a28fa080c42d08850126081804908da012429581030e6e095c53682eb02010126024802d0ebe0a2c2fc8804809314bc081802d0092020612b873712a61ae412b8077808a250c19182fb00ed012614c828b01021f243d687050fb60fbc0778269103a252c335866d0c0e21743188a1911ba16d403f856d0ade06d43b481050c02181430e862b0cfa02a41e98049017d0206040829905161eb438280ef103a252c336864f073a209408286010d1a0ed2040c299041a0a2c04084fd0f921eb43ed83ef074a01fc077881d129619ac339868910ba1a5446e83a30b6a0fac209856d08a10206145852f073a0e0c3d6870501de252c145881d0cd6181c50c86730d2a19b43278825020a18041ca862907920a340404299805a1d7a147c61d0c1625e41ae407786f6015403b8a8d0fa10a361f8838883530d641ab85b4833307a456e411d83c2120c58a410382061e24390802d0eae0a2c37a879d0f7204743f48565064e0bbc0b186cd0dae1aec35285b108d60cf41dc867d06be184433789eb13fa19ea08ec11d02061e24390802d0eae06643f187570e421e243d88b0103521cec145828d15e61f82146c4b108561d9a0d4c20d0516117a0ccc28b0dea1e743dc898f0cb6181c327866b08b904763f38103805a040c3a58715033214ac08e879303520834146839507920a643c581270b6d) (q (ReplayFast.packedGroup 6 0x1d0c3af80a90ef203143fc80590292073442589090cd6181c3a784ca818b013c2d5807f007a021c15f802d07c22cc4297884d0d5a016c394811b141e1fc402b81290e861d7c14580a90ef21f2438287ad018902a604382bf005a0f84598852f109a03b4356405b91de048c180805b0e8501fe272803d0236013c3e487050f5a20140548729008a283c3f88b0308c21aec3fc807f11721d7a054c03d0236013c04385ab057e00b4477812306021d0c4418904811f14c4054884d0d5901fe1d286cc807b013c04385ab057e00b401e807f009e033c0b081170ebe0a2c0438109009e045c3af828b02aa1fc40478743010e16ac15f802d007a0f84297884d16621ab406780ed92de03b20aac0cf009e045c3af820d0516021c2d582bf005a00f41f0852f109a02a4356812d061e1ffc0c2874307d606b43fc8779137215c436b86750cce05520d6c57d0765061602780cf007a021c2d582bf005a0f84297884d01521ab4096830f0ffe045c3af81dd15e904263bc8827059e193442e89d70211045e02780870b560afc016803d07c214bc4268707019e092c59880450d5a045c0c287ff00ae231c3f841859206234202bc04f008a021c2d582bf005a0f84297884d1662092c08b870700ae11843fc81bd148a132208bc0f513f1015e02780870b560afc01683e10a5e213459886ad02962abc1258707022e11843fc822904622aac0708057070a212c1ba8a7c819f021c2d582bf005a00f41f08a4f009e021c2d582bf005a00f403f804f01931dbc39440a986160e4a03fc5490ffd00f602780870f921c143d688050aca00f43af828b019d00f60278805010e16ac15f802d0192011403f8301142e1ffc01e80a9077a1aec3a1847911f500f602784e304961c1c13e8285007a1de41758217017d01fe027824b008a021c2d582bf005a1c1c3f881df030a0dcc43d8103064a007403f88c9035a0baa03fc04f010e16ac15f802d0e0e075c03f4185809e2014043818480ff013c12580870b560afc03f802c83bf013c12580870b560afc016827d050a1de403fc21700fe02fc3ff80ed88c21fe2064c04f0e5220142b287c90e0a1eb446f86cd0dae1aec2c78a55067a0f240648a4f0fe103260438a711466184433789fd01da2934433896701920b1a076c1df0799033e10688250b6e193430883cf07ae181c42e866f0d8e117450c89670b620b1c35d81b5019e11ac07641d784960abc15689031096018401f896d014103b60768866830b1ffc58180a90d7504ae00e82f08207011443d824b11720cec175407f8496011437680bf067d01960328168809f013c03f80bd84ae0fc4271407f809e14ac15f85ab010e00b40818a5100fe1c44392828b134e10ac2f2872b0aca08bc303885d08ba09042d8407f857e021c2d5802d0a5602f427285ef0f8621ac3eb87a50eb604ac3fd83e100fd04ae14580870aca0bbc117816307e6181c42e86cd08ba16c435d858f028211ac1eb867a817b0afc04385ab005a04ac0c288010eba02f414581630d9a154c35d4185857e021c2d5802d0a560c040c287fb0a8a269c21588a711860e4c1ec83df08321abc192849f08e2005c09c810b08ad06160f08a4f0792155448488310d4904fe1b0866c8207013c04385ab057e00b4095810280ff179403f412b87c217944a485150e05040e02780870b560afc016852b02061cac5288761051608344c7886d0cb620043278a1b0a260cbc1114103820629442b34103809e021c2d582bf005a14ac528846502061f0c193813f0aaa04ac117413f810e16ac15f802d0a5611940818a5d1435040e04381030f5208d205ec7010f521f1412c407f943614444f3404f857e16ac043802d009e01fc3f980bd07621c8a05ec07f010e16ac15f802d009e1fcc2f280bd13d21fb205ec07f010e16ac15f802d009e1fcc2f28a370eb2083456d83e1089a21b44c783a30cb6199405e87790ae2097c09f84ab0a7904fe106873d016e20a205ec57d1036126413489ae80ff013c04385ab057e00b403f8257086a21e43fd80870b560afc01689a9017901fe02780870b560afc016818514a201fc39587110e4a0a2c3d88727027e0f842f2852b04d218cc3d188bb163a206a09fc70f12fa023e40a880a80ff119c09380870b560afc016852b00fe1de404788270c9a1844303866f027e17bc43587fb0eb60f8422e816711aa039c458413f90021fdc2f289e880ff049c04385ab057e00b4295813f0bde21ac3fd87c10f4a1d6c2be88610516083441b881b0fae193432984790956181c322807f0e7d04fe093852b10021f143d4875d0bca0f842be828b041a20dc40d85a304861934329847904e60e0c30386450e821f6403fc45f03ae01fc09f4185809e021c2d582bf005a14ac2148a5108c20614393872b0e2217bc1f0835706fa206c47485a286fb0f843d1435787c20d5c2be897d1036209423c84a90932194c4e9869d070a1a9c21e4185857e021c2d5802d0a560ebc26085ef024e10a41e98761030a0f843bc83950ae20df428641858ec20f842be818489831d741e9c8370e6a263a1d7c52b0516023c3ae87610afa17bc1f0818590360e542548499070a26fa062c9b905321b5a05ec4611001013e04385ab057e00b42b2804f02c210d44d480bd0df21e843de87ed0fde268c3ac83d313661b5c33a86570c2e) (ReplayFast.packedGroup 6 0x13240374201840201ba04ac09500dd10d621a806e8b4b2c2403745a1939201ba2ccc7c700dd163e4d2806e8adf26dc037456d8ef601ba2b3c77300dd15564f4806e8aa721fc037455194c201ba2a5c62700dd1526485806e8a8b2734037453d937601ba29dc87100dd14364fd806e89bb263403744d992d601ba26ac8a700dd134e457806e899b269c037415982b201ba0a8c15100dd05360a6806e82af055c0374311862201ba25ec4d500dd124e26e806e89131364037447d899a01ba219c43300dd054e0a9806e88df152c037446b8aa201ba22dc54500dd0c4e226831282bf11340af445988b201ba22bc45700dd115622d806e88631154037442d89a601ba215c43100dd0fc6215806e85d71134175436180a200bc014863a815300a4015888480df01bc3f180a90f1a0fb43fc416382c627ac366866d06a32954524835b06c102a63fc803d015208520ffc3850e05041e331885d0cae041c41341058ad60d42054c06f0fc617cc2ec846a80df124c1f887f900de1d6c114824f0a1a22d43f6406f89261fdc1f8872500de1e340f081ff07921f043d286fd01521fec077885f08fa1224265866d0c9e1b0c1af8a5881531fe4043840d00de124c3fb83f10e4a1e3421684bd099619b432788370aa501be10681050ff207fc20680870dfe095429e84bd0a4e104c138846f02fe0d341ce853b0a2e0f74343899f00de02a229ec7f903fe0f243fd853d0c221b1c35289e10ff914f624983f10a1a1fb426f8222820b1fe41f8872503fe0f2424987f7010e1e9437e8775041e14f43fd88ab0ad61b0436686070cc6217433a8657108a088c2a481050ffa15544f0878c8aab09fc4f545498ff21d6c11488f08a7b1dd43fc8087081a12f429e8087081a1fe425e83f10e4a124c3fb842d03c215243ad827f15e6154e4a487ec8a93021c20687f9097a28da29ecabf0f190fc6249840d0ff2095c03bc3f100ed14ee043840d097a20b2224c137089107fe3fc84930fee07fc12b872508ce293c3f641ff8ff214ac0ff83948a6f021c46586b70059143621b8af689fb04cc5a744df8236283a265c1e10ab11306022825102f507ee17482e503f60a7a25ec5e70b9e00b2252c57d04e2179c2d1449389261e3425285f10ff11296252855f0ff11296249878d04aa1fe224fc25102fd09060a58240892b094c2af44938ff200f43fe84818bae0ef223ac5690796162a237c7b50ab50a9617482e5054a2232235c7fd007a1e3222fc25f109e1632216c7f9007a1c3203fc58f00fe163220dc133141d0fce022817687d700c43c8437f87aa0dfa11ac52f139e08d42bc889082ff0ba417180f9053d02962b8825f11e602940bf43d781f20ba21e7ca8515fd093612a82bf157e2a5452d824d14da2a3a126c2bf04aa2a2c1048afe80ef10d4295824d00ed041e14a88f30b6211bc083863e820b0a54149805f11e616c408288d8879b292452a835b10ce27741e643bd8a86295a1dcc9290ef10ece18182fb15f90e962318728867b283c2718911025a0bca19cc3390026002400886bc837f232c518831682d315c424a407b8966127c4d64057838611da018c3a50f1e157c1d9833d00ae1e2c29489a71496155c28981bf00620dcc19184f7012e125c2118425077626b2018c3b30f1e0dcc0e683a500ae1e2c29485570a2a145c28989a70f1a0ecc3c78a4b0abe095c38a824f0e961ba40188733107e07b4097813701ea1a4c211808301be01ea018c143041a048c11186530c2600c40b4419f84ce067c1364057874a157c12b87150766015c3c7433d87660e942af82570e2a093c3a5878f0a8609ac19e869087670e942af82570e2a093c3a5878f062e16ac2a1826b158e0cf63c5850b0a1220dc3268607067a171413e898f08ba1e3409e833a867b134c19e43af827a171413e845c874b1e3c54885d7062d0e8e41a884286ff122c2c9437d86ee13d2076c64d0d8203b411141818a9e060214ec5090a1e0a74549435794aa0b1416380e913b90cfe107884280af015c19ec4630f190a5614a825d036616c219dc54b12d10cbe259849f00210c9e2be85a2863f161406e430f865a0cdc25e42ef807a1d0c2f38732859f09fc35042ad81f6238401641cf850e073c162428584e60dfc2d183dd0f5509ae2d585d70ca1040624f810084b312d45a3405b860e016a120c12d02e508d6297898915e108c61a684ba845f04a441242158a562b1a0efc2c70cb2117a0ebc7ab083612643a041bd837a149c4d841bd900a14a43f941af86ee13da036c62500da05e20d6c54f00c2172c26e85c481af035c15d418580860c7a0c0c2b1047905563b8827f0ead052623a81c509bd047619c80110351045e410874282130f0c4344103842a060447940a98b0a02a2076c43b0d75033e27e87f8818f23b411640c58aca24fa054c47304d501fe1e5806789261204341405b894a110202bc52b023900f62d582bf009e021c01680570ffe152401e811b141e013c402856500ae1ffc01e811b010e16ac15f802d0e0e1f2438287ad0fe223bc09487290e8601140fc8175020604f43af828b0f5e13ec32d86070cba1b0c33586d50d76163c538890912ce16c4063848d00ce0ee40d7886680b310b45704057807a046c02780870b560afc016870700fe14bc1f0884d16621ab402d8729008a283c3f8812900ae))))) (q (q (q (ReplayFast.packedGroup 6 0x206069866d050203a404086cd07990316062875714a21f9a069c6c306a10316000872102c61ee43ce86f5027d02ce0fb81e900c101362e5814f11ae2252000c7e7000212dc4f087888003000427284b70f12154c3f340018fd6058c0268771000212dc3c481f5032a1e7437a87e5018a1b3405986570526209c3ab811b141e1f8423081530c0503160b180c50002106c3f040b3841e021c2b586c1020e1b32026c4b70f12000413780ed009a0a6c10b82450166034c03081bb0a2216a2069c0d501a621da059c4b701f21e22026c0ed0eae1f9c0b184b70f12000413781f5093e03cc2e580f905b2114457781890aca098c02686110d8e24fc35d87e108f204cc0d3404d8002062425b878904de0a7410681f50446046c0cc834f009a0014059891b078a0e62076c4b70f12000413781f5093e0b8425b8789000209bc3c084b70f12058c2c4827d05aa0a8414d80a90fd617dc3ab820d02c6021c25b8789000200fc40c856100fa1f84116860701d90b8625b8789000209bc0fa825305c2040c0544603808a05d2227c085089d16c601f84c28afb07e4541432984360ca21a3c3f10ecd0d0e1148aac851703e426f400180021f9a100c045040100060008a510ead062e1a3834306490556180853109c6253417540018002062c3f3857d05161c84272845104fa08940438789005a05542c184a508c609ac3f0457d89ca154e2288abe85171394228846c83171f9c0b1873b0fca122c3dc879d0dea062c390897b0c221b1c35d828b027e14a43f584c10f110a2e3f284670fc1062e000818b05160da20c5c25702c61cec3f2848b041a16243c485530fc2062c35d86cd0cae088c08d8529108e145455883950de6219425d45538fca131623084348973080c0cbc25112c9047e1f8833a8003065c22e813d041a1cec3f380010c2219bc08f803d10161fac38687e508a224ec390892b085a152a08fc78902c61cec0cb811f0fc2123c106845d0002184436386bb0fce27843f5411f841a1174000864d10ba1f9c294811f0e4212e43f584c184aa218a25cc20d1256117409e845b07e2115c25f808702c615942d8411f8fce083422e80010c221b1c326885d0316058c2b280870b621aec25f847909161f94228886e80031f9c09e8163010e1e7437a8843044621143f0811b023e1c840008639096e1e24129818b02e6159410187e509161aec360885d0b6226cc2628146896f1f9c15fc03d06d1065e303866b0e76058c15f8789041a196c32782230d860b140cb84b70b250afe106873b0cb6193c42287210446046c42187e10d860afc3f28203098112de1e4873b041a210c52787e0894b11bc21685c4857f058c24586bb0fce062e15f870d15de062a228ca5b0c0600f43f542a385460fce0798108877b10b42e1439b8a5e11441ca43618602154a193c579085611f423b410381f22672052c10301490c7e2f589608507153c552416382c61f9a074c28301d20b1a184c0a904cd0a8e16e82e30546172a174c36105cd0b7612382e505d2081c1b042d784a20b5c2a4824d811208ea05fc24b017d07ee125815307e5070e044806082c7058c01e8841034b00f455f878882c7058c3f4418b84a621220b1c8cb0fd504fe0b18289050e02043668a4914aa0d6c09f83cc8103195c040835f081d055e0ab850d130608f2065c2dd0196172a0bfc1fb02fe03cc1de4015801e062c06e40078eee1e3c00380150a5e182c25287fe83230e0c2358524802b00544cf827d0039005610e821f0029006e291850f1479001e003801b0606001419b831f015b143c1cd401b800e1e3c00d8308803b09343ff401b8a5e182c193801b05aa02a416c8034803715f4132852304c6182c29783990de60c2c00e801b13ca12e405683bd0349001e25b84730c1615f400380050c1e0cb41a484b5032201740e180b30c09183e239860b0a5e27941c283030731182e1f283dd13c918163628266896f11cc184c2a513ca12dc1c28114854b0d34184400380060a920fdc00303f5127e001849e855b000c15643b380060eca095c003025505fe001817e80db000c03641ad800606b20d4c00303510e8600183a0846f000c11b45fd80061af22e5c00311c108060018200812b000c04a45498006223226fc0030a9111360018902815f000c05743f580061c221dec00312810bc600182f085ef000c17b433580060cd217ac00305e90cae001832a83d7000c0f54361800625fa16dc0030c490a7e00185ca83db000c47241bb800623320c2c00303d9042600188f881b7000c48a40a980060a7a030c00300c101460dd815a805f137c412402b8212036c2e382db089d00a6294800d87e2111a005c3770309000e006800b000602a401e869300561c1c028802f00520d842f8863a86c3000c006800b015200f43498abf0e0d02a6006800300161a0401587070152175c1b040a98016000c0068707077a1a02015c707001a000c005802b01521a4c01e86810e1a176449d402b8e0e00a401583f50006003400587070d2600f434085d90aaa000c006800b0e0e1a4c01e86810bb21c34334894908c61a120a4c44d029101be4bb806e86770cec03741ad835a01ba2fccaa900dd179e435806e817f02fc0374091812201ba15ec2bd00dd16ee3b5806e8443088403745b590b601ba2d9c8c300dd16be59a806e8993) (ReplayFast.packedGroup 6 0xe40018791009a092c2b0813102e200dc01e8807061614c400f804b09860184290865f09fa107a037c0030f2200f440380fb03f207dc3ff846100dd03ee125811881eb05b439440378166000c3c8803d100e092c01b821b010a205c26140b380061e4401e8807049608642d880b2806f1ab401b824b007204c40b889f500c100de12580368167003c10c814b0e26130a026c24b009a03ec07a80610166224a037c1530452092c261829f0a4208ec03781c2837303ec4ce41358a4614540dd40338bb200ca096c04509ed007e1858135003d002e00583a106ee11340f440e184b6140413040918122092c3698091011a092c5ab8796812306e42a7824b012207bc0078219029604b407082010faa08dc23087d8840307bc10c814b0372092c0c0854f01c219fc001843308ae291c23687da83df07bc100830305e108060dc824b0436130c01f8a6e83df06e410081ef09850806125820102a61f444b14201808a0bac19041ef8a1e148c10d8219147a1a2a0f4c43f092d06e60018787007a1f7a096c039007e04b4345419381f602620b8c1e90e6104b610c84c2823300e454f4059849608640a5812d023209040dc844d03f20224070823b0a0e0abc02c81928007268c001816d116e1fc410084e3029e12e444b416d808a092c537404d8496028a001c24b009a05c404c8003009a0b5c125803f02da0ba20b8c003029e0b5c0f7400385ae0134001824b02e21524168824c83df022411c891900c101360f7804c85af0b5c0a784e38b96092c08181c301390b5e12582d702e505c61258171009a00fc174442381f603d40304091808a280c27182eb01210bd61c382f483db065413b41cb8a5e108a06bc5070b86171c14f81ed0396035a307c375082d02c620d80f50161182e1b984168c130e6c426460586e613b2184c1f304a205440b941ef83de172a10fc3b101fa0b9a055c21f061202ac030460384aa156a28ec087128d0d06071809a847b14bc1cd859e835b0c8c1a08320812b11bc0d680610a3a056411e4091812a021404843798b8a0de414f45ff899e27fc1fc818480cf019c56b45ed814e17b22fdc42d0c3506160c284f2860f0c1c4f344f786e60c8a24bc4f70b7a13c2095c3d50b6d04361f8847d00b2240424b858508ee16642a9810d025517de1f88531060217cc26a85a11512240429b42d986e603de1d880ff01ee0b622fac53100b22cfa2f9c38507b21c0a1fbc3df07b22ad21d5c38308d60c441fb83aa896f14a43868524877b11bc1de408188d60e0c25b402d805a0202052c02d014901fe016807e8bdf00b44ea43cd805a0f321abc02d06ad019e01680668bdb00b44094299805a0a62147c02d051d17a6016880e83b700b40ed42d3805a0b4a207c02d081d0a5e01682968bcb00b453141e7805a079a176c02d05d9178601688668bbb00b430445d9805a19da2e9c02d0d0516a6016861c8b4700b433e4595805a1b722b6c36d082d154e002800f0271152e12a874a8a5b00f44d643078af215ec183851b0a3214b43be8595073114de0098b3685bb0fbc4e84245848a0b72045c04501fa0284173808b0a910fde1b983f7062215b41d9831a89d703f404e44b786220eaa257c41b00ea106222fc54d07c627fa228c39b083213ac12185150b8510961b984f6805b00b43e444238736168a06cc419082e036407f82d980c2042425e84f4855b03f420b40cb85b2032a151c56b08bd0a562b8829480b70cb402d404d84a20132122c2470545040e128810282d314e40b44003848a000a02ac055055909ae2f5826a881b10342fd4421881a17da1f3c40d07cd107e20685fe86f710341bd4409881a1022203c40d080d00062118000883b107c000441b8842000220cc41d0001105e212800081f703ec00040ff81fe000207ac0f5000103de07b800087ef0fdc00043db87b600021ecc3d9000103f607e800087fb1064000436f86de00021bcc37900010dd61ba800086e70dcc00043fb882e00021fcc3fd00010fb61fc800087c70fec000436d86da00021efc3df00010f861f18000878b177400043b18bea00021d7c5ef00010e6e1f0800086b317a400043538ba600021a8c5f300010d3e2f08000862f179400042e18bb2000216ac5ed00010a7623e890c84d717442f48316845b14b42578544834f146c2bc839a833311ac1888454805b066401681a588b6211a0ccc1990e3600b41ac8353049e09543a88783041a00f43e781a50f7a14a413586910f8a00040f081a70446046c29d847909d21ac433a84ca834f066438d86110cde132a0d2c03d0f9e066438d802d106e193430381a508ce1f120d2c45b0bae179c2168509075e152a0ccc435005b1f24016871b04ae06643de81a50f0605fc03b41a58f9200f438688b480ef095c1f680768333066423087c483331f24016871b04ae26a40bf8b27062d05fe2f88abe805b1f24016800107da1e0c01e87cf1402118c3de402d8f92021c206817f005a09542af85f108ca1f120bfc7c908c611943de826b0f89058e1d88536827f149c5634107886215bc23885b281bb148c06e40ed862a0e5a062c26f02fd000600080c50fce11442aa40e986d616ba000c001018a11443f3400180021f9c0d2865080031f8400084630e41034e2838a68818b1f9c06980c50f12035622d8255108d034e00084650e41)) (q (ReplayFast.packedGroup 6 0xb42708ab507ee1de40e284b30e06213449c827b01b907f622d852b0aae0c5c01e87930277083409d41fb900600f401841998fea060e01e878a82cf059400f811f028600442aa81bf0819059600f814301a9047e00f816702ca139408f8031007a2094308866f042a15641d7411f82fe007e0088165100e00f43c8811f0fe2119c3ff801f006e07f40c18199100a04ac1b980fd025e1114000419984ea006a0c1c11f0fe2119c3ff8011100e00f43c88165076217ac095880482830a4c1e7412f86e60ab2067c47d0695029e2b2848f0b21007e08f87f108ce1ffc0a1813d003e1f6c0cc806d819e1e6a00fc1430022201c08f87f108ce1ffc0978805041a00f43c885390f5a059c0b28141004a006c036827110861de43268653052615c4331885d0c8a09742dc825f003e060c053819d092219ea0d4c3db07c20d2a097c7f1041a0a3208fc11f0be60044403812f02ca04aa0b7c01f033904ae106812a825f047c4028437037a0cdc1c288911019047e0a18531025e047c4028a7702a504be1f883ad0ecd047e00888070aca14c40b281430ffe054c04cc821006e083403fc48b141100460a1813d08de01fc1f884570912047c00885310be6054c04c834a823f050c03f84cd00220b82063c12f006d00460fd80108183264c5278523070e0e141a681a8802301fc06380110a521302008c0110a52050c237813d07e2115c2498489097e047c0b38165028200940b789ad05fa151423c83450efe00c429488250ca6184431186c70bce0c94170853509d211d452480c111cd05be19685810b1214a41f885ab060200a42d98479097604bc09b8693071a12dc1fa816f104e20d44084011802208060df87928023050c10040098026002400882f2818f01fc07a80c680e7122c039421b940e209a063c14308de04f403f83f108ae12241a5853102a602661a68a4e80ff086c0a1807f027a119c3ff842d08b20c443ed853f067610cc290851f0a3213642378567072a28f444083c911220bdc1d9880507b20eec1e083bd013221cc2ef827d00fa1e4440e866b0cda181c36180c6826b0dcc1f684f506960b6c1a68134843714ac0a1807f08ce086c01885e703f60b8210dc46f0bb6180a03fc7f1028601fc3c582018bb6155203fc7f100fe07ee0b38165118a209203fc2e102861552033c6e500fe15a403385e483ef0e7417585f106a207be4a1804505f60c8c081837a826704cc01b415f91a2057a0f4c4230001078e2248036820f0fc408341d794e217820e4c1fd006d064e26783790325070e1f2831e837709bc01b419787aa28e20c9c49b0bfd06061ea80ef10bd05de4b8818f0382115a078c275006d03ae07580f10b5104c6297851b0af215ec098417180161d7a0a8c151032d05b61e180df080d054e18085b2829f17ac1cd814b85b2182a023c46b008d04ee1f884d50ece046c23c8907044504d620b85bf083904c61d9839082230bac09640fb878a117a07ac385132502fe32b86750532078c3dd8289051d02d613481d6816710bc10e8524814b170c2e280e5080d026621685cc808f0e0c02340918d860d6c048402b842e153c15386ef005609b2048ca5506be29242d140598b060162037c3c509b901b61f483ef07360d641b9841880b30f1425240478622134c0238852809b0fc4218856f057a11c429d404781c6102201bc0470e8614ac55f8037158d011e3a1804d0e1e011c3a0805900da1c34423824f08ce1cbc39e806f07e213543b38a4f023611e41e4807395762092037c04d08ca1c3a036c0470e821d0c026803d0e661c3c23280d480b31d0c3a282ef152d011e0238742809b1d0c026805900da1ccc55f85f108c21d02036c2bf0e85016639e8155009b10d43a140478bae17c43a38037807a1cca00fc0470426029200dc26b0469003e215847680171ca400787ff0016054c01b400b803e1ca40018791001e1ffc01e880701220e7412582eb0016011401b814f0036014c15c84c3026a143c025ca3d155d006e22683a100c2006c445403992420c3a01bc0030f2200f4403824b1076130c14f8aaf04762a84044844c801700e40a780030f2200f4403824b0096130c01b80530015012e290850f121e2aba01cc05900061e4401e88070a9e092c19488b70d5a00e40bb403780061e4401e88070a9e092c261823f007e081404288b702f5006e1bb81c8801f1ca40018791007a201c125804b001e085c2278181116e15040a9400f801e006c557400f803e1d0c39480030f22012c01e88070a9e092c2618053007e00dc042823f04fa003c3f882770326077401e880701de0b2433686c306fe20141c388730aee02d4451400f801e001421b813a806f1ca40018791007a201c261803f003e012c125804d0d5a028c0018791007a201c261803f01220e74125803702a601b405f403785d600da026c8b70fe211840018791007a201c2a7824b0cfe09f43a188b70fe2121c3bc820f0236077402688050ad60a8c05d888e809b04440018791007a201c2a7814b08ae092c33f85bd0b82122413b8af080971ca40258aaf009a000c3c8803d100e092c53d84c2809b000c3c8803d100e2abc261803f0496052c356808500e60262025c72900061e4401e88070096006c261404b81220e740fd82eb0072092c01bc30314a600d200fc729016603d4356806f0fe2) (q (ReplayFast.packedGroup 6 0xb61bb802c815b07cc0e084f1062a116201ac03d004d006612380350146137c00c80ac812f14c41ef8912812b0c140f140598f2200743ff8589086e2c0c10687050f5a00dc36682890b2a18444ac40378e0a1eb405f401d838a00bc062802701ae007407d83e306960db4000841908460d3426b84f305b607a200ec0d7005e031401381c5006e0d2c1b680590ebe02e4216811101d20d341a4801d0ada0c940b282db012e0252074c1c501d104461fc82b90b9102e601780590ebe118c0054059805e0164175812d0749016606b802f006e0d2c1b680c5004e0714216805901721934303845d027a0cec28c83bd094a04d42d740b9805e20dc117872904820a7a02cc02f018a009c3c8827d04fe01643bc4037805e031401381c5006e1d7c05c8729033a27fc1fc844d003a071401780c5006e1d7c05c81110e51067601781c5018a00dc3af80b90e52009c088846e8173009c05c846308dd02e641b864d0c0e265413e845d07a604f4215833a806f00bc06280270afe133c0cc88050f2207142a7800b050600dc4ca81270ef2123c0ea827d067e1b4432986110c8a19bc0ce80b90585035e01781c5018a009c1ec83ed0b02035c44341c5805e13941d880c515d9069e25e84ee833309a40cc8027039e07141ac81a70479073e1ac802f14ea073c0178729029e0d6401784630fe20e6c183405789a2015a0ecc0fd1315073e1018424836f0e6c2978338833315dc0db819881af106c25780d6836f15dc1ac802f14ea0fb4228413b83aa07643c740c5807a1e4205ec72900df00bc0ca404d8212087a00ec37300dd001e026852b005e001c00e82550d6e1fcc18088b515821d9c28a83550abe1bcc18d8321039e0d4200ec027007a0802003c0bd009a009c01e801d018a119c00340c5834a093c2a5401d817a10dc01781610a8d001e01e802f0f1e007440082930ef2104c1388006817b0134013803d017a1e4c0b18714817b095444e804d0e56125421a8255009a07dc53687dc809b009c02680c5036e009c01e80bd0f16119c01e84c50e2902f6013803d027602f438a413b804e00f42328551049e04ec3a541b7809a06da112c417081600020dbc351157d031601e802f0f1e296c55f404d804e00f4017804d146e06dc0ca878f003a1d7412a83d505261de4062820d024616da0dbc027007a11b40db845b099a24f43c584670e2906de2368027007a157c12a80cd88ca1c52026c04d019a00bc01381b70eba00bc0ca8127025506de0178589081a035612a8b1a819b01342c4802f081a118406a404d8b1200bc206825514da1624017840d009a095401380cd036e1fbc2a882eb060214ac01788b515821d9c28a86f306360c840e7c07106f506de12a802714d6009c360885d039e0692066c03d151e1c7c3ea825508ca1542026c52b04aa261421a802f036d009e4038369054e2024403802f10061c34135820d044a021c3968467002211943fa804d0a520c443ef815309aa155423c811b0446193432986110c0e1a24309866f0d8e117428e8a490b1a033427f8569050e2bbc1ad8026854f0b2c403428b881e0b32144c66f0d8e1eec1ad83cd05120d5a143c8070e1a00bc4a488b504aa103213ac53106020cf41c3839684d709d44034227841e15ac03f40918c9e02420f5c8a10ef1073e2b282dc83330d4c11e4191832214f20bfc54305c2156a033c1eb042e0a2a019c289050e08342f483a303cd00be272803302fe00c401e870d116a1204272817f006200f40198529158e178c40483af049e095c3b1872d005e1ecc38586110cde1b1c033830100cb0644562403389ca00cc01e817f006100ce1b482a7090213940bf8031033200f4386872d00ca00cc404406584d604fa019c8370c2219bc36381cf14ad009e3d9870b0bb20cc40198679058a0b340138287074e16a41138064839f120401e87b30e160ebc5388a1f15b2299c19885e480cf075427c81cf05a6019a153c17f09021394018803d04eb1c34478876282f3048c11186110cde0ea20afc15f02f106560fd8726814b149408e838308e202920c9c275088500de0c980368233046401b4177832a05da01cc19500710a8e2be8036830b061401b429f8bf600da062c0c5006d005600a8036833f067c01b4299832a14da148c1950aa50a3e2cc8036851b168401b42858c3600da118c195046109ee0ca830e80f701ec01b4279865e00da12cc259006d09de14280368203040401b4275945200da139c9a1006d07660ca81d883d707ac01b426f917a00da130c195111506360c680368343068401b425b894200da0fac1f5006d04e60ca8138831f06540c7424d896a00da125c19504f109062568036847f12ac01b423b896200da0d1c1a3006d08e61398036826f04dc01b41f983f200da11bc25101fa26620fdc7ff00ef01dc12b82df03f507be03b81fb04ae112c40041b785d607ba0c4c189006d06d60da81b708b908761b7841683fb15cc2f641e9878a0f8c2e441c5893212a42964191894e00da070c2910c0e198c22e81b101c1059e28885170a26116c0c887da82cb0ddc020832482870dcc0f440f786e603dc08fc12f0776000206ec6a300c100b610384f0804b14ac1a885568023050c00f845b002204f4012811f0a5605940b38557062e07ec23381990b6a07f43d98795126a054c18085f308e2) (ReplayFast.packedGroup 6 0xbc00d40cb805e08d2040c205035d001e0408006815f00bc46040a7805e0eb2052c52f0c11028624c83268133112c0034097805e29d2042c02f03dd01de01780768103095c0bf404f958209d2008c0850102013c386852906022b04507844100221b6c1c9810f10ae037a042c04f0e1a009c17089488103013c013870d0b9e2522039c705005e1c0200cca71143e0062036c3ed004d01963d6802f0f51017e1a9802680332b64533801880bb04a44128835014d016e12382510ebe25ec394402b838a0dcc07e811e800314c4180864100b614c43ff846502a6045c53b800107e211bc26a802b0216115c2448231149d00ae02d85310ffe11940a9811709aa046c000846f02c204e400b805d0a3600ac298815308de0c040608325149e12241fe83fb0b8500ae0b0800100b61ffc232846f0a62054c26a811b022e04e402e851b0a460a4453b880507e2089c3bc82a507aa0304052807308e6107c015875e80bb29dc402811706021ffc2988399079208c40398b43044e1efc3af405b8a620c044808ac100aa03d41a540558a622a22029c925045606ac075405189960244336404b81c60282007c18d001d011e29885f306020dcc58c89010012016c28f809680731fc401ac9e1000d00b610183b103b1007e1c283d9072900662f281d10bc100461cb8393070a0bd41f3803b0315000600380110002118c23287f10ffe0c040328019075a2b0a00cc3850a6205845608051141d00561d8814a800300540088035000e1e440b080fd00321d7c00f802d06e617dc09780f70fe20eac11283df0696000402e8a150acd00b600380190ebe005401387ff08ce1fc429881530be629dc08b8805041a01fa00fc00700321d7c00a80350f22009c0e282d50ffe201423385650fe214c426a81530be6046c04c4019802a00d4003879101fa16ec00c8aaf09be014c1ba8041044a0c940e283010ede1ffa00ac011006a001c3c88027002a20142b2801f0072011c3ed804b005a143c29887f1115a0f3c36086cd04fa217432b8a0d106e12fc3af824709be017c1258377040e015427a402d800e0054402804b004e00d43c88039008e1f6c00f8565002202043f8806d115a1b04366885d0cae283441b84bf0ebe091c02f824b042e021401684de81572abc26f4085848e233c0888085166217f2040c3ad02a5017e0258027000e00d43c88015100a00e402387db003e004445683cf0d9a09f432b88370ebe091402a833f0ef1015610b88cf0686021406580190991012e0038015100a007c14687f10072230401a87910392009c02387db0aca29ac36086cd10ba195c5068837097e1d7c01684f109be0dac287852307ce0e5201cc007003e00e400a8805004e00d43c8801102ba012c0b0805f11de02ac04080550082028c12380fa8103009c01a8791010203ea055c385147a0c0c287816509be03ea040ca7f09bd01b624785650b1a1b04366885d0cae283441b84bf0a1a1d7a02fc3850a620fc426a828d00a307fc08a8139077e043c292404b82c223f402587f107e213541468455021604e2025c80500721f6c2b284370096201402f804100721f6c1c284e502c210c422c850b0a32148421984df00a202bc1cb827b063213c202fc8fd00721f6c1c284e502c20c84191830106ee1fc402f843108b2142c28c852108660bdc26f884d0ebe0ccc0ad80af0782071c0a0826d0ef1017e2b2804b897e0824506403986220204036858f080212f429a80dc803f009c00387ff08ce1fc429880110602041c18887db07de054c23c84d5002a20142b280350f22058407a811707aa0a4435d86c10d9a1b2c42e86570d2a28344bd84bf09ce1d7c2868411048e1ab40738388802b001c29780150ffe119c3f88301026a054a00ac52f002200d400387910bd608d407882710ef200e40e183610fe2017c09e801f0ace1d7c19f834b002a0e14025405f800e0d843f8852f006a1e442f5823504e21de401380ab00be148c025875e815700d400387910bd608d413887790022009c3f8805f0ebe07ac00ac5eb002a00e611a8597026100562f5823504e203c429781c3002a147c1c28a75023a11f4193850d02ed0056329869d0fe2048c29782210a4a0d2c44884270b3e11e421e82f90071004601a80070f22009c28b812d08d608a43af801101ae1fc423387ff0002005440285eb046a09c43bc805f906e1cd402f40158fe208a43af8565002a123c09240158ffe053c283816704521d7c29985110a2a145c0578565147a29ac360885d15362bfc506877904fa12fc14781bb002a0994016834b0656062405540af8fe215941f7875f0f5a0edc057847f091a082418e414f8b1208a43af850702ce144428a851708f2053c13d80af8aca0f542c586c110ba2a6c57f877904fa06ec1398267147a02ba0a7c8c104521d7c23c8565024b0f54588858a8223162406fc34d07cd000638287ad004e0ec416c8373029e182c1128001100a0f241ec83df01be03942b288b3069607340e4847d091e0494276859115921b0436687790cc6191c149816e81af141c114802709aa054c08d8479022217cc53b80d71009044628381530602009c0888805026b248453b411182221352096c5150a0e001c2318ab70fe101fe2b2812300fd044608d822901f704ac3af40e9866611da06bc75f120e209205cc8510a79)))) (q (q (ReplayFast.packedGroup 6 0x88c32686550c22181c30a866f0d8e287c53385d30bb217943178037058e09fc0f3806307aa0e2a019c3d5008a01dc0b0817100e601940fd81f90b261b0436686cb0c0e19d432b8695104a046c0908175027a03bc0c0881d0a3a00cc48e860d00d203443478197073e0ed201bc2c100a5009e01c846100520064003848302c20f542c986cd086a00dc0b84019804e1ca400c85270285009e01480270032001c077803903aa208c233852f004a015c3ff80cb03da01d42cf8891025e01443af822f0c2219bc23182c304fa01c203ac269012d01c608880ec80af009409f4027805200642978823000e00e4233802501be07ac3268607016a04e42cf83e5004e00bc1a5812f00ae03dc05381c10356054c0c28061080e01c403a808d0135015e097802f0ef21d7c1678111085601b40e080e500ae0aea013c0251046037c3bc87ff012a1d741678554804b045c08f87fe801f05fc0074019803200a4003872b0db21c5c01c8729005e1c3403786eb07aa164c36680bf11e21c4200cc019007220140178467100100660148007007200640038039024e119c0328073004a1de4107856b1142086c326861107a20f2c331866f0d8e030c52f828103ad009601c846701ee001c07a8125042e00943ff809308c616ec147812d004e05b4133819f04da06840c484f106d60d2c1bb817700c1024e10b812501ea03dc0038039091e118c2dd812d004e05b4136817d162e190c32286110d9228b2012c0f711e10066233806500e6006400ec75f005e1d7200cc8370c2219bc3638a5f0031001e003801d004a063407e839b0836064c05280b10159022e0a080d2800f03240128161003a02bc003800b031a094407e82e703ea080c04580fd031a0b940ce824b01ea06bc28b8111029209b404984ea800f1c340c680d9035e142400340d984a602b407f899c815f064c012801d031a02bc064c01d004a02b407f80b184a22672057c0fd014b152448b406d8222041c0bf81aa80bf0f7c2b64025804a00e4394801d031a032423187ff025a0282012c01d0e1a009202cc1070695007600e805902ce02940cc81fb00da208c02f81cb073600e4230811103da2cc40b586ad0bf2059406c406d9046017c11e80af04b609340db806d01620f1a02cc01d02c200e40b7800b00b105be295800682d7044402f8823035e06ac0c980d882cf149c0034059900a01643af40b187360294058415b825a0a1200ec01d0e52062c10a415788ce00e20a8c52f0a562012057c0f50472072a00ec03908ce02bc00e82150ffd03660a0817f084601840d4860e815f062c2338aec814f05bc057405181ea029a01cc039030601443f8408981ea059c0e3405186d201443f8400982460df4573800880a300d43d081510fe60224391878b0df201440ab40898fe2022401a818281131fc406c818b0e1a24ea026c247048a01341258089119d03660ad87f081430dcc30280a101b1056e01a816b02b61fc20b5c78b0e4605443f987a10df21d640ab809183c20a2404886110cda0d7c3dd828a82b703dc0c5882e82af1fbc01787f082a3162401c878b007a1fc40de8143822e2b1a09dca3d008a098209cc57b1571044e08483d6821703fc51a4009822204b4056800901c503b609681aa81c704b409181aa81af05442e540a9843e092c0dc80a8815f03dc0ab81aa814f03dc07140a1805e0f6405387f1003a011c1ec802f0fe20dcc1d8834d005e0d2c23883c90332201405784f5021207cc0a180e5032601743af82470141034e08881aa815b05740ad8060814303f4532804c8013044428c810f020e002421840138bd6004c0568097014102b61c28013048502862978a2e802703342f5859d002607cc0d34013819a03c4138802f0026063c0508890802702b41ee83e50866004c23e80a10226034c22b40ad87ba03342cd859d01e209c42f583b3071e11f4050829d015a03b40c7811308b103362f580ca80f700bc394804382ca00bc0b38061024a0ddc06b808104de04b423c84a30fe204a4214804306ee1d7c11786530d3a10f4018c2f9064900a63c88017839e0f2406681a50386116c0df87930a5600c4017877f0dce1b6c1cb8881070e0e140e6878b068e00a403d8479018211c408d859308d2169410d889b0d9a05ac08586ab0cae191c38a8139108a04ec00b82110dee066c192863d06c6061c0d984e8839f0e4c0e1c03106021e2c06681c2839b033401881c388ce10d438a40cd837e14ac0e180cd0061038e09281aa804f03d40928026813305b40134095849e026203dc07b01c6025434941c3800e00bc2ae846d03861c320e3c131035507162d58420838716ac20640278b9a009a0e0c5c3004d06be2e3802683571714013419d8b92009a0c9c3f9004d06361a7802683170b84013417f8912009a0bbc403004d05be26d802682cf0acc0134165856a009a0aec2ab004d056e154802682af0adc01341538572009a0a7c3ff004d052e20280268283124c01341358542009a098c4d7004d04be2678026825b10b401341258562009a091c5df004d047e2e88026823b175401341178b9e009a088c46f004d043e2c08026820f15fc01340fb8a9a009a07bc54f004d03d62c1802681d708640ab40c18a620302045c2510115038e063819281bf14bc13b40dd8b0e0bfa007c585001d035e102837c8037) (q (ReplayFast.packedGroup 6 0x14400186cd0cae25ec02d87290406003c016801d003605cc0bd8309029a00fc2e582f100c2020c04e40418b0e0102001c0b90005015602a80028003000400140118022000a028c1910005013e0278002809b04dc001404b8266000a024c23b0005011e0638002808b030400140439326000a020c0b3000500360068002807b0d1c001403b8bea000a01cc10d000500de24e8002806705540014031845a000a016c3f1000500ae26a8002804f09e400140258202000a011c08f0005008608a8002803b2444001401b888e000a00cc441000500561808002801f14c40014009800614c4180834712020302003c0470007001c0018013006a1eb2003c009002a00e423180030026002400382490349001e004800702a200740014007801200e400a846700121ffc00380030026019c3bc802b14d61b0442e8571048e08a4043800f14de028c07586ad0b960c0c440802c802b000c00980d50015002600180130062000c009803500720054231800300260054003801901e2006c0044019900a00e4015800314d6004c01186c110ba198c365820d07aa021c2b2801508521acc3948705007a001c00c877905260a544de81691366097c02484c70c3e0e0430c864b052e177405b80bb004207941b3806a803301140018013000e07d401581bb093e071425c81190032234418986ad04c601e404f40158006004c0188003002600d400a80070006004c013880501e2055c00440158006009c009801508b6008c4ab8024802b000c00980150e51009e01c8003002600ac53586cd0cae20dc01180330e52000c01380128067000c0098023034900c601a875e805b08a40ac84bd08ad00ae0018013006a00b40ab87ff0072118c015402d800600b4018803d0e2900c6019802d846e000c0b780c4802700f40144007800e000c01e80350051001e0038012803b00f40148247001e028c07c84df06e202aa003c03908ce001a009c7290026000c01e8029002b008c01340138036001a007c0350076003a003c003007a001c01a83ea800f000c01e83eb0ffe001c009802d0086162401c8031003a01741e4801480630ec41148245009a0a6c125402b876203f402f802b019e0282016c0430ffe00e42478129000600f41f58a6b0d9a1b1c32b869b12f60074016820b0a06137c21e804106ee00c2016c00300720e8c5354013802602f4001803d07d609440134013800e000c0b880bd0ffe00f41f582030b12094400980a90059004e12880390852000c1068203091e04a40438a6b07aa1b0436386cb0c0e1a7c34d8695008a12e421e8261027a0be447e80a3013e0c9418680e700fa0d8c22985ad0465001e001803d07d600d40038039000600f41f587ff0026118c01b404388c600e201bc00702a2000c01e83eb0ffe02f4101801304a204ec022838304c20bac47e400f808202aa004c0cd0ffd001608780588007001401c8467001e00d43ff8003001e00e42318008800b003c0118003000a00cc007803908c2009a002c02300de065405e800b0246072400280370b9604c427781a3054500de09181c9000a0b9c056803f003205ec0d1815a805f02b41724025806a2012004c12d03920022003c805005e2002001c037004a010c402800707aa00e424780030222003c23387ff025a0024084815d01c6158c07a8591106a07aa021c0250072000c007801308ce1ffa012c025006e1ca2012c0250006003c013c045133210542a480d6804b009401c800f000e094c402802702e100de01a800e804b003c0118025006700d439440258006003c411811d0222011408180ad011606bc2e5804b00c1008e12882550e51001600282e307e60b9200dc461007100160ae81130159000e01c800308c2118c05e40038072058400184610329000e007804504a2000c10184b9003600640af831301e6003c0918131040613bc12882e3008a09840028023049609ec07a80890a2e2882011c59d1661006e101812300320b9a007c00f00510066475815e801f003c00c80070072006c01181dd090e11840c084351009008e0b0807700ca01cc402802302e1006e09480ef02c2058c0b888250c2219bc4988161104607ec012801b03da00cc03d8070806707ec012812902c2058c0b888250ca61a742148163008a00cc02182eb064206b417c843d08f204e41a5812f09de06740f8844d01b60d02019c0fb1046010c04481af023e053c0a5809701020182013c20d07aa0d72011c22f041a18441ae866f0d8e0f441e58a7103b5003e00c8027001e07ec11f811f03f2162404288230a5e167c448812f09dd003e0138019001e05840b18170801f00a40038027003200e400782390ef2084c13f80ef02c2021c40e81df09f619ac3368671004614bc0b186070cc6193c31187ad104a048448e86010c6a014444889450fb600cc01b81d3036a03840d884e904ba0d940fe405181de09fc0ef8023103a19b4327882509f604f40b08051028a014e088842b02fe115a028c1210c0218d401bc461028d003e01c84610052001c07780271046006408880370a5e01442d38891085605fc007877904fe13ec09e845680a3044401b826904b100de12b8956806711ec24284390bde0bb42ba8504801f096c0074027804e20141b48018804f00a400c80070072009c03b816100ca01cc0b8820d010e00cc23f848d0876) (ReplayFast.packedGroup 3 0x5e43c881350031005e088802d009e006c00b401981ea0444016803d00560af41888043008a148c00c400180021ca2009c0030025006e007838501ba01040108334802700ac00983850085005e007802d00aa005a001c00300170004005401981ea05fc04c8ac8801b0a64006401780720a6401d40118022005a009c04d008e012c088802d001e0af4179802700320ecc083817f01d2014a001c013100a000c3af801d0ffe083400d807f003f013c394401b841a006c08d80470b6e0f24011401d803a1d7a00dc02d001e007c00d401d803a00aa00dc00f003600941d940038ebe001c2b28003003b046c0954003801e))) (q (ReplayFast.packedGroup 2 0x92c085802e801300140098003002e013c00480290e0a1eb4402875f0ffe02443944009809e00b4088801b01ea003c0c680fd026a01b40d7808b0766064c006806107be0872002c013000620143af80190ef200143ff81050d9a195c4bd801e800b04440168055000a002200cc0130ebe0834001804f0e52) (q (ReplayFast.packedGroup 1 0xc00a802b006200dc4908298800b000c024803c8007002c00980050012001c001880500521d7c1dc87fe8007000c00280090026000407e818d04a2) (ReplayFast.packedGroup 0 0xc00280330001000e0018005806a0042001c04f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472265 : (runProg 6 (evenMask 217) (s2472265,get4 s2472265 0) p2472265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h26 h28 h30 h52 h58 h60 h64 h76 h100 h106
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u106 (R u100 (R u76 Z2264 76) 100) 106)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472265 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z4163,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,Z1225,Z2421,Z3319⟩,⟨(R (R Z515 u9 9) u12 12),Z1555,Z2762,Z3668⟩,⟨(R Z808 u78 78),(R u106 (R u100 Z1752 100) 106),(R u57 Z2925 57),Z3931⟩,⟨Z1028,(R (R Z2086 u9 9) u42 42),(R u121 Z3143 121),Z4066⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1282 u90 90),(R Z2484 u108 108),Z3386⟩,⟨(R (R u76 Z597 76) u108 108),Z1583,Z2788,Z3816⟩,⟨(R u26 Z873 26),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z2943 121),Z3992⟩,⟨Z1111,Z2183,Z3206,Z4091⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1391,(R Z2588 u116 116),Z3528⟩,⟨Z705,Z1614,Z2808,Z3873⟩,⟨Z922,(R u101 Z1932 101),(R Z3024 u60 60),Z4013⟩,⟨(R u71 Z1167 71),(R u101 Z2311 101),Z3252,Z4122⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1471 u30 30),(R u52 Z2648 52),Z3579⟩,⟨(R u71 Z748 71),Z1653,Z2856,Z3906⟩,⟨Z970,(R u101 (R u71 Z2000 71) 101),(R (R Z3104 u108 108) u116 116),Z4048⟩,⟨Z1200,(R u106 Z2367 106),Z3300,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4167,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1229,Z2432,Z3324⟩,⟨(R u76 Z525 76),Z1559,Z2767,Z3716⟩,⟨(R u1 Z823 1),(R u106 Z1756 106),(R u121 Z2931 121),Z3936⟩,⟨Z1051,(R u121 Z2102 121),Z3158,Z4072⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1362 u28 28),(R u57 Z2490 57),Z3424⟩,⟨(R (R Z625 u5 5) u9 9),Z1588,Z2793,Z3825⟩,⟨(R u26 Z882 26),(R u101 Z1889 101),(R u121 Z2974 121),(R Z3996 u60 60)⟩,⟨Z1127,Z2214,Z3210,Z4095⟩⟩,⟨⟨(R u14 Z262 14),Z1427,Z2592,Z3545⟩,⟨(R u7 Z714 7),(R (R Z1630 u30 30) u64 64),Z2824,Z3877⟩,⟨Z944,(R u101 Z1937 101),(R u121 Z3029 121),Z4034⟩,⟨(R u71 Z1174 71),Z2329,Z3261,(R Z4126 u60 60)⟩⟩,⟨⟨(R u7 Z344 7),Z1497,Z2700,Z3613⟩,⟨(R u14 Z761 14),Z1658,(R Z2883 u64 64),Z3910⟩,⟨(R Z991 u28 28),Z2031,(R u57 Z3111 57),Z4052⟩,⟨Z1209,Z2382,Z3304,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 (R u26 Z1244 26) 57),(R Z2459 u64 64),Z3333⟩,⟨Z538,Z1564,Z2772,Z3752⟩,⟨(R u65 Z847 65),(R u100 Z1799 100),(R u121 Z2935 121),Z3982⟩,⟨(R Z1072 u69 69),(R (R u106 Z2164 106) u108 108),(R (R Z3183 u30 30) u58 58),(R Z4076 u60 60)⟩⟩,⟨⟨Z141,(R Z1366 u28 28),(R u121 Z2525 121),Z3452⟩,⟨(R (R Z646 u69 69) u78 78),Z1592,Z2797,Z3832⟩,⟨Z902,(R u101 Z1895 101),(R u121 (R u106 Z2980 106) 121),Z4001⟩,⟨(R u7 Z1141 7),(R Z2220 u108 108),(R Z3233 u64 64),Z4100⟩⟩,⟨⟨(R u71 Z319 71),(R u76 Z1437 76),Z2613,Z3566⟩,⟨(R u7 Z725 7),Z1634,Z2836,Z3881⟩,⟨Z950,Z1958,(R u121 Z3039 121),Z4039⟩,⟨Z1187,Z2343,Z3292,Z4131⟩⟩,⟨⟨(R u71 Z367 71),Z1530,(R u101 Z2729 101),Z3617⟩,⟨Z778,(R u101 (R u65 Z1692 65) 101),(R Z2908 u116 116),Z3923⟩,⟨Z1017,Z2053,(R u57 Z3118 57),Z4058⟩,⟨Z1215,Z2392,Z3308,(R Z4155 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1276 121),Z2475,Z3352⟩,⟨(R u76 (R Z593 u74 74) 76),Z1572,Z2781,Z3764⟩,⟨Z859,(R u100 Z1857 100),(R u121 Z2939 121),Z3986⟩,⟨(R Z1097 u30 30),(R u106 (R Z2168 u74 74) 106),Z3198,Z4087⟩⟩,⟨⟨(R u76 Z181 76),Z1384,Z2548,Z3505⟩,⟨(R u14 Z654 14),Z1598,Z2802,Z3857⟩,⟨(R Z911 u90 90),(R u101 (R Z1904 u69 69) 101),(R u57 Z3012 57),Z4009⟩,⟨(R u71 Z1158 71),(R u37 Z2278 37),Z3237,Z4118⟩⟩,⟨⟨(R u71 Z327 71),Z1447,(R Z2643 u116 116),Z3572⟩,⟨(R u71 Z740 71),Z1642,Z2843,Z3899⟩,⟨Z961,(R u37 (R u7 Z1974 7) 37),(R Z3100 u116 116),Z4044⟩,⟨Z1195,(R u106 Z2356 106),Z3296,Z4143⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z1551 u78 78) u90 90),Z2753,Z3644⟩,⟨(R u76 Z801 76),Z1712,(R u57 Z2919 57),Z3927⟩,⟨(R Z1021 u116 116),Z2057,(R u121 Z3136 121),(R Z4062 u60 60)⟩,⟨Z1221,Z2411,Z3313,(R Z4159 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4164,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1226,Z2424,Z3320⟩,⟨(R u76 Z520 76),Z1556,Z2764,Z3670⟩,⟨Z811,(R u106 (R u100 Z1753 100) 106),(R u57 Z2927 57),Z3932⟩,⟨Z1032,(R u121 (R u106 Z2093 106) 121),(R u121 Z3144 121),Z4068⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z2486 u108 108),Z3388⟩,⟨(R (R u76 (R Z598 u74 74) 76) u108 108),Z1584,Z2790,Z3820⟩,⟨(R u26 Z875 26),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z2944 121),Z3993⟩,⟨Z1120,Z2191,Z3207,Z4092⟩⟩,⟨⟨(R u100 Z186 100),Z1392,(R Z2589 u116 116),Z3530⟩,⟨(R u7 Z707 7),(R (R Z1627 u28 28) u30 30),Z2811,Z3874⟩,⟨Z926,(R u101 Z1933 101),(R u121 Z3026 121),(R Z4014 u60 60)⟩,⟨(R u71 Z1169 71),(R u101 Z2317 101),Z3258,Z4123⟩⟩,⟨⟨(R u7 Z337 7),Z1494,(R u52 Z2651 52),Z3589⟩,⟨(R u71 Z749 71),Z1654,Z2858,Z3907⟩,⟨Z971,Z2011,Z3105,Z4049⟩,⟨Z1202,Z2369,Z3301,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1235,Z2434,Z3325⟩,⟨(R u76 Z526 76),Z1560,Z2768,Z3722⟩,⟨(R u65 Z840 65),(R u106 Z1758 106),(R u121 Z2932 121),Z3937⟩,⟨Z1054,(R u121 Z2106 121),(R (R Z3179 u58 58) u64 64),Z4073⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1363 u28 28),(R u121 Z2516 121),Z3445⟩,⟨Z637,Z1589,Z2794,Z3827⟩,⟨Z891,(R u101 Z1890 101),(R u121 (R u106 Z2975 106) 121),Z3997⟩,⟨(R u7 Z1135 7),(R Z2217 u108 108),Z3211,Z4096⟩⟩,⟨⟨Z285,(R u76 Z1428 76),(R Z2593 u116 116),Z3546⟩,⟨(R u7 Z720 7),(R (R Z1631 u28 28) u64 64),Z2829,Z3878⟩,⟨Z945,(R u101 Z1938 101),(R u121 Z3036 121),Z4035⟩,⟨(R u71 Z1175 71),Z2332,Z3262,(R Z4127 u60 60)⟩⟩,⟨⟨Z360,Z1498,(R u37 Z2703 37),Z3614⟩,⟨Z768,(R u37 (R u1 Z1672 1) 37),Z2888,Z3914⟩,⟨Z998,(R u100 Z2049 100),(R u57 Z3112 57),Z4054⟩,⟨Z1210,Z2383,Z3305,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z1248 57),(R Z2460 u64 64),Z3335⟩,⟨Z545,Z1566,Z2773,Z3756⟩,⟨(R u65 Z849 65),Z1817,(R u121 Z2936 121),Z3983⟩,⟨(R Z1073 u69 69),(R (R u106 (R Z2165 u74 74) 106) u108 108),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4077⟩⟩,⟨⟨(R (R (R Z165 u2 2) u12 12) u36 36),Z1367,(R u121 Z2529 121),Z3456⟩,⟨(R (R Z647 u69 69) u78 78),Z1594,Z2798,Z3833⟩,⟨Z903,(R u101 Z1896 101),Z2999,Z4002⟩,⟨(R u7 Z1145 7),(R Z2221 u108 108),(R Z3234 u64 64),Z4101⟩⟩,⟨⟨(R u71 Z320 71),Z1438,Z2620,Z3568⟩,⟨(R u71 Z733 71),Z1637,Z2837,Z3882⟩,⟨Z952,(R u37 (R u7 Z1962 7) 37),(R u121 Z3040 121),Z4040⟩,⟨Z1191,(R u14 Z2344 14),Z3293,Z4140⟩⟩,⟨⟨(R u71 Z368 71),Z1535,(R u101 Z2736 101),Z3618⟩,⟨(R u76 Z790 76),(R u101 (R u65 Z1698 65) 101),Z2909,Z3924⟩,⟨(R Z1018 u116 116),(R u100 Z2054 100),(R u57 Z3123 57),Z4059⟩,⟨Z1217,Z2394,Z3309,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z1277 121),Z2481,Z3382⟩,⟨(R (R u76 (R Z594 u74 74) 76) u108 108),Z1580,Z2783,Z3778⟩,⟨Z864,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u121 Z2940 121),Z3988⟩,⟨(R Z1098 u30 30),(R (R u106 (R Z2169 u74 74) 106) u108 108),Z3203,Z4088⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1388,(R u52 Z2554 52),Z3512⟩,⟨(R u14 (R u10 Z657 10) 14),Z1600,Z2803,Z3861⟩,⟨(R Z915 u90 90),(R u37 Z1908 37),(R u57 Z3013 57),Z4010⟩,⟨(R u71 Z1161 71),(R u101 Z2304 101),Z3245,Z4119⟩⟩,⟨⟨(R u71 Z328 71),(R Z1468 u30 30),(R Z2644 u116 116),Z3574⟩,⟨(R u71 Z742 71),Z1645,Z2847,Z3900⟩,⟨Z964,(R u101 (R u71 Z1988 71) 101),(R Z3101 u108 108),Z4045⟩,⟨Z1196,Z2358,Z3297,(R Z4144 u60 60)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z1552 u78 78) u90 90),Z2754,Z3663⟩,⟨(R u76 Z802 76),(R u106 (R u100 Z1749 100) 106),(R u57 Z2920 57),Z3928⟩,⟨(R Z1022 u116 116),Z2061,(R u121 Z3137 121),Z4063⟩,⟨Z1222,Z2414,Z3314,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4165 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1227,Z2427,Z3321⟩,⟨(R u76 Z522 76),Z1557,Z2765,Z3699⟩,⟨(R u1 Z814 1),(R u100 Z1754 100),(R (R u57 Z2929 57) u58 58),(R Z3933 u60 60)⟩,⟨(R Z1046 u5 5),(R u121 (R u106 Z2096 106) 121),(R u121 Z3149 121),Z4069⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1341,(R Z2487 u108 108),Z3390⟩,⟨(R u14 Z602 14),Z1585,Z2791,Z3823⟩,⟨Z877,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u121 Z2945 121),Z3994⟩,⟨Z1123,Z2193,Z3208,Z4093⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1425,(R Z2590 u116 116),Z3531⟩,⟨(R u7 Z710 7),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2815,Z3875⟩,⟨Z935,(R u101 Z1934 101),(R u121 Z3027 121),Z4015⟩,⟨(R u71 Z1171 71),(R u101 Z2320 101),Z3259,Z4124⟩⟩,⟨⟨(R u7 Z339 7),Z1495,(R u52 Z2654 52),Z3591⟩,⟨(R u71 Z751 71),Z1655,Z2859,Z3908⟩,⟨(R u52 Z974 52),Z2025,(R u57 Z3106 57),Z4050⟩,⟨Z1204,(R u106 Z2372 106),Z3302,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 (R u26 Z1239 26) 57),Z2435,Z3327⟩,⟨(R u76 Z529 76),Z1562,Z2770,Z3726⟩,⟨(R u65 Z843 65),Z1765,(R u121 Z2933 121),Z3938⟩,⟨Z1058,(R u121 Z2109 121),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4074⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1364 u28 28),(R u121 Z2519 121),Z3446⟩,⟨Z641,Z1590,Z2795,Z3829⟩,⟨Z894,(R u101 Z1891 101),(R u121 Z2977 121),Z3998⟩,⟨(R u7 Z1137 7),(R Z2218 u108 108),Z3231,(R Z4097 u60 60)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1429,Z2594,Z3563⟩,⟨(R u7 Z722 7),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2833,Z3879⟩,⟨Z947,(R u101 Z1939 101),(R u121 Z3037 121),Z4036⟩,⟨Z1182,(R u14 Z2333 14),Z3263,Z4129⟩⟩,⟨⟨(R u71 Z365 71),Z1499,(R u37 Z2710 37),Z3615⟩,⟨(R u14 Z772 14),(R u37 (R u1 Z1677 1) 37),(R Z2906 u116 116),Z3918⟩,⟨Z1002,Z2051,(R u57 Z3116 57),Z4055⟩,⟨Z1212,Z2385,Z3306,Z4153⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1253 57),(R Z2461 u64 64),Z3337⟩,⟨(R u76 Z577 76),Z1568,Z2776,Z3762⟩,⟨(R u65 Z851 65),(R u100 Z1845 100),(R u121 Z2937 121),Z3984⟩,⟨Z1076,(R (R u106 (R Z2166 u74 74) 106) u108 108),Z3192,Z4078⟩⟩,⟨⟨(R u76 Z178 76),Z1373,(R u121 Z2532 121),Z3500⟩,⟨(R (R Z649 u69 69) u78 78),Z1595,Z2799,Z3835⟩,⟨Z906,(R u101 Z1898 101),(R u57 Z3010 57),Z4004⟩,⟨(R u7 Z1148 7),(R (R (R (R Z2247 u12 12) u36 36) u42 42) u60 60),(R Z3235 u64 64),Z4102⟩⟩,⟨⟨(R u71 Z321 71),(R u76 Z1439 76),(R Z2641 u116 116),Z3569⟩,⟨(R u71 Z736 71),Z1639,Z2839,Z3883⟩,⟨Z956,(R u37 (R u7 Z1971 7) 37),(R u121 Z3041 121),Z4042⟩,⟨Z1193,(R u14 Z2345 14),Z3294,Z4141⟩⟩,⟨⟨(R u71 Z369 71),Z1541,(R u101 Z2742 101),Z3619⟩,⟨(R u76 Z791 76),(R u101 (R u65 Z1703 65) 101),(R Z2910 u116 116),Z3925⟩,⟨(R Z1019 u116 116),(R u100 Z2055 100),(R u57 Z3124 57),Z4060⟩,⟨Z1219,Z2406,Z3310,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 Z1279 121),(R Z2482 u108 108),Z3384⟩,⟨(R (R u76 (R Z595 u74 74) 76) u108 108),Z1581,Z2784,Z3780⟩,⟨(R u26 Z866 26),(R (R u100 Z1866 100) u108 108),(R u121 Z2941 121),Z3989⟩,⟨(R Z1102 u30 30),Z2170,Z3204,Z4089⟩⟩,⟨⟨(R u100 Z183 100),Z1389,(R Z2566 u58 58),Z3521⟩,⟨(R u14 (R u10 Z665 10) 14),Z1603,Z2804,Z3866⟩,⟨Z917,(R u37 Z1913 37),(R u57 Z3014 57),Z4011⟩,⟨(R u71 Z1163 71),(R u101 Z2307 101),Z3246,Z4120⟩⟩,⟨⟨(R u71 Z330 71),(R Z1469 u30 30),(R Z2645 u116 116),Z3575⟩,⟨(R u71 Z745 71),Z1648,Z2850,Z3902⟩,⟨Z966,(R u101 (R u71 Z1997 71) 101),(R (R Z3102 u108 108) u116 116),Z4046⟩,⟨Z1197,(R u106 Z2361 106),Z3298,Z4145⟩⟩,⟨⟨Z493,Z1553,Z2755,Z3665⟩,⟨(R u76 Z803 76),(R u100 Z1750 100),(R u57 Z2922 57),Z3929⟩,⟨Z1023,Z2064,(R u121 Z3138 121),Z4064⟩,⟨Z1223,Z2418,Z3315,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4166 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1228,Z2430,Z3322⟩,⟨(R u76 Z523 76),Z1558,Z2766,Z3703⟩,⟨(R u1 Z817 1),(R u106 Z1755 106),(R u121 Z2930 121),(R Z3934 u60 60)⟩,⟨(R Z1049 u5 5),(R u121 (R u106 Z2100 106) 121),(R u121 Z3150 121),Z4071⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1358,Z2488,Z3397⟩,⟨(R u14 Z609 14),Z1586,Z2792,Z3824⟩,⟨(R u26 Z879 26),(R u37 (R Z1888 u5 5) 37),(R u121 Z2973 121),Z3995⟩,⟨Z1124,Z2196,Z3209,Z4094⟩⟩,⟨⟨(R u14 Z261 14),(R u76 Z1426 76),(R Z2591 u116 116),Z3534⟩,⟨(R u7 Z713 7),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2817,Z3876⟩,⟨Z940,(R u101 Z1936 101),(R u121 Z3028 121),Z4016⟩,⟨(R u71 Z1172 71),Z2325,Z3260,Z4125⟩⟩,⟨⟨(R u7 Z342 7),Z1496,(R u52 Z2660 52),Z3596⟩,⟨Z758,Z1657,(R u52 Z2865 52),Z3909⟩,⟨(R u52 Z977 52),Z2026,(R u57 Z3110 57),Z4051⟩,⟨Z1205,(R Z2379 u78 78),Z3303,(R Z4150 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 (R u26 Z1242 26) 57),(R Z2458 u64 64),Z3328⟩,⟨Z535,Z1563,Z2771,Z3732⟩,⟨(R u65 Z845 65),(R Z1788 u36 36),(R u121 Z2934 121),Z3980⟩,⟨(R Z1070 u69 69),(R u106 Z2148 106),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4075⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1365 u28 28),(R u121 Z2523 121),Z3449⟩,⟨Z644,Z1591,Z2796,Z3830⟩,⟨Z897,(R u101 Z1892 101),(R u121 (R u106 Z2978 106) 121),Z4000⟩,⟨(R u7 Z1139 7),(R Z2219 u108 108),(R Z3232 u64 64),(R Z4098 u60 60)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u76 Z1430 76),Z2607,Z3564⟩,⟨(R u7 Z723 7),Z1633,Z2834,Z3880⟩,⟨Z948,(R u101 Z1941 101),(R u121 Z3038 121),Z4037⟩,⟨Z1184,(R u14 Z2339 14),Z3291,Z4130⟩⟩,⟨⟨(R u71 Z366 71),Z1528,(R u37 Z2716 37),Z3616⟩,⟨(R u14 Z774 14),(R u37 (R u1 Z1678 1) 37),(R Z2907 u116 116),Z3920⟩,⟨Z1004,Z2052,(R u57 Z3117 57),Z4057⟩,⟨Z1213,Z2388,Z3307,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1274 121),Z2463,Z3339⟩,⟨(R u76 Z589 76),Z1571,Z2780,Z3763⟩,⟨(R u65 Z853 65),(R u100 Z1848 100),(R u121 Z2938 121),Z3985⟩,⟨Z1089,(R (R u106 (R Z2167 u74 74) 106) u108 108),Z3194,Z4082⟩⟩,⟨⟨Z179,Z1381,Z2541,Z3501⟩,⟨(R u14 (R u10 Z653 10) 14),Z1597,Z2800,Z3854⟩,⟨Z909,(R u101 Z1901 101),(R u57 Z3011 57),Z4007⟩,⟨(R u7 Z1149 7),Z2276,(R Z3236 u64 64),Z4116⟩⟩,⟨⟨(R u71 Z322 71),(R u76 Z1440 76),(R Z2642 u116 116),Z3570⟩,⟨(R u71 Z739 71),Z1641,Z2841,Z3886⟩,⟨Z958,(R u37 (R u7 Z1973 7) 37),(R (R Z3099 u108 108) u116 116),Z4043⟩,⟨Z1194,(R u14 Z2349 14),Z3295,Z4142⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1547 u78 78) u90 90),Z2748,Z3620⟩,⟨Z794,(R u101 (R u65 Z1704 65) 101),(R Z2911 u116 116),Z3926⟩,⟨(R Z1020 u116 116),(R u100 Z2056 100),(R u121 Z3132 121),Z4061⟩,⟨Z1220,Z2409,Z3311,Z4158⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R u121 Z1280 121),(R Z2483 u108 108),Z3385⟩,⟨(R (R u76 (R Z596 u74 74) 76) u108 108),Z1582,Z2786,Z3784⟩,⟨(R u26 Z869 26),(R (R u100 Z1867 100) u116 116),(R u121 Z2942 121),Z3991⟩,⟨Z1104,Z2177,Z3205,Z4090⟩⟩,⟨⟨(R u76 Z184 76),Z1390,Z2586,Z3524⟩,⟨(R (R u14 Z676 14) u30 30),Z1606,Z2806,Z3868⟩,⟨Z919,(R u37 Z1915 37),(R u57 Z3015 57),Z4012⟩,⟨(R u71 Z1165 71),(R u101 Z2310 101),Z3247,Z4121⟩⟩,⟨⟨(R u71 Z332 71),(R Z1470 u30 30),Z2646,Z3578⟩,⟨(R u71 Z746 71),Z1652,Z2855,Z3905⟩,⟨Z969,(R u101 (R u71 Z1999 71) 101),(R (R Z3103 u108 108) u116 116),(R Z4047 u60 60)⟩,⟨Z1199,(R u106 Z2366 106),Z3299,Z4146⟩⟩,⟨⟨Z512,Z1554,Z2758,Z3666⟩,⟨Z804,(R u100 Z1751 100),(R u57 Z2924 57),Z3930⟩,⟨Z1025,(R u57 Z2076 57),(R u121 Z3142 121),Z4065⟩,⟨Z1224,Z2420,Z3316,(R Z4162 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472265 ok2472265)
