import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2486810 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424615) (lf 286739) (lf 286739)) (lf 15369281699) (lf 1925325) (lf 139104127393965)) (node (node (lf 14026940557) (lf 2064508) (lf 14026940557) (lf 14026940557)) (lf 130304812884139) (lf 14899929238) (lf 13651140118577370775602)) (node (lf 118207768879251) (lf 11363446580124630417428) (lf 12913153249393756520478) (lf 3195139)) (node (lf 6375612447) (lf 12550856863) (lf 128108608413863) (lf 3473717))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (lf 1324114368627269666) (lf 13758931085) (lf 13503584176538450182190)) (node (lf 10134659219) (lf 7449468967) (lf 8255168603) (lf 8389615723)) (node (lf 84626873552489231146975240) (lf 11437512780695877238806) (lf 53332690051105) (lf 3211529)) (node (lf 53330676293663) (lf 12953559217) (lf 132506789404873) (lf 3440961))) (node (node (node (lf 13490069641) (lf 3359103) (lf 13490069641) (lf 13490069641)) (lf 96768164659336) (lf 132505178579089) (lf 62129856913457)) (node (lf 46732801155093) (lf 62126769446929) (lf 68725987057741) (lf 17249050813)) (node (lf 102815008792731) (lf 12550758555) (lf 1153045214564843680) (lf 3408153)) (node (lf 106113677893785) (lf 117111747322053) (lf 16040960235) (lf 3342667))) (node (node (node (lf 918828891648401540) (lf 1474612) (lf 918828891648401540) (lf 918828891648401540)) (lf 129204361732267) (lf 51132995624981) (lf 9445818464107210014928)) (node (lf 117108257235077) (lf 12953460881) (lf 123709890928797) (lf 140754603065566)) (node (lf 15944730714125) (lf 139101174472861) (lf 13134568224772871192612) (lf 3211559)) (node (lf 6644097059) (lf 15436792007) (lf 68726792429613) (lf 3359063)))) (node (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (lf 11611185285) (lf 5436448837) (lf 9298226494919463764140)) (node (lf 11879587985) (lf 6936768500368374268044) (lf 5839167561) (lf 1876181)) (node (lf 100615985488019) (lf 1387137825643986964) (lf 123710025195679) (lf 3285391)) (node (lf 10805829783) (lf 17114259631) (lf 1071984270166769830) (lf 3408183))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12282355879) (lf 1712209) (lf 140203907735783)) (node (lf 1220629) (lf 11745452199) (lf 104576584825608357357961242) (lf 8523833435)) (node (lf 720660063086346376) (lf 31339772813337) (lf 6510321697) (lf 3162383)) (node (lf 53330676293661) (lf 17248559265) (lf 16175145189) (lf 3178821))) (node (node (node (lf 24740957921293) (lf 3473791) (lf 24740957921293) (lf 24740957921293)) (lf 127555161342088) (lf 132506252353681) (lf 13577312605488510992432)) (node (lf 46732801122309) (lf 11879702701) (lf 51132995575837) (lf 1153060608667254972)) (node (lf 120409073885339) (lf 106115557187741) (lf 6778806307) (lf 3277083)) (node (lf 123708011454621) (lf 125907571875973) (lf 1941613) (lf 3244369))) (node (node (node (lf 1302673) (lf 1572928) (lf 1302673) (lf 1302673)) (lf 102816082649251) (lf 12544200348022960848916) (lf 9445818464106941382832)) (node (lf 7822230218758660702340) (lf 8855301943827497320592) (lf 139103053717709) (lf 141304358904033)) (node (lf 10478164982626875768844) (lf 9298023808194401632412) (lf 15369543845) (lf 3326247)) (node (lf 1351717) (lf 114912455614661) (lf 132507057873125) (lf 3318163)))) (node (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (lf 15369281669) (lf 7315496973) (lf 69826572574827)) (node (lf 1204243) (lf 8707709974640019669132) (lf 5839069209) (lf 8523800679)) (node (lf 963857191877664914) (lf 103366241058964) (lf 140202699612375) (lf 3416479)) (node (lf 1302683) (lf 1144019870683611294) (lf 1908841) (lf 3309881))) (node (node (node (lf 1188989885655097348) (lf 3219847) (lf 1188989885655097348) (lf 1188989885655097348)) (lf 127005875298467) (lf 53331750395921) (lf 140203773452463)) (node (lf 29139004465171) (lf 1958063) (lf 122060556427418) (lf 68727732019293)) (node (lf 87971199090824) (lf 1531963) (lf 123710025212065) (lf 3293455)) (node (lf 87046200935750735069642768) (lf 55530505183301) (lf 1925227) (lf 3260743))) (node (node (node (lf 9887797121270329483268) (lf 125354795368476) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 32438613270563) (lf 5839167571) (lf 141303419363565)) (node (lf 117108257235091) (lf 16174686383) (lf 123709890978005) (lf 1720444884832141406)) (node (lf 120409073868947) (lf 103916399599773) (lf 1876069) (lf 3440925)) (node (lf 123708011454609) (lf 1026932878649892996) (lf 59930565189677) (lf 3277139))) (node (node (node (lf 1187857) (lf 117661971955796) (lf 1187857) (lf 1187857)) (lf 1053944579064430763) (lf 6376054855) (lf 974931)) (node (lf 30238650343447) (lf 3557187603) (lf 8265136760400524181660) (lf 141304224686273)) (node (lf 6936696433977169445004) (lf 12953542815) (lf 61029808365607) (lf 3457325)) (node (lf 29140078338053) (lf 8560226109437932765320) (lf 139104127639725) (lf 3342691)))) (node (node (node (node (lf 11074084997) (lf 3441009) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 15906513101) (lf 69826438324327)) (node (lf 1812127763) (lf 3288719399) (lf 6510157849) (lf 7986798647)) (node (lf 18143619768341) (lf 11437512781245968695334) (lf 1144037465621479582) (lf 3514795)) (node (lf 1318945) (lf 175926222979120) (lf 1621357445551800392) (lf 3522875))) (node (node (node (lf 110511187370117) (lf 3441021) (lf 110511187370117) (lf 110511187370117)) (lf 15637733541) (lf 12396644407632368042000) (lf 1974385)) (node (lf 29139004497941) (lf 62126769446959) (lf 51133398294557) (lf 1711436586065690716)) (node (lf 50031738724379) (lf 1414197357163397146) (lf 1153045214564942032) (lf 3178773)) (node (lf 106113677910169) (lf 46734412128261) (lf 7449960547) (lf 3195211))) (node (node (node (lf 112711552868493) (lf 131952938975276) (lf 112711552868493) (lf 112711552868493)) (lf 58827831861283) (lf 5839151123) (lf 132507057856721)) (node (lf 86321931657349) (lf 16174686381) (lf 121510733455517) (lf 141304358887647)) (node (lf 1286173) (lf 106115557138589) (lf 59930162274341) (lf 3244321)) (node (lf 2885984291) (lf 179226167279687) (lf 62129722662957) (lf 3424597))) (node (node (node (lf 82209907429036952849055752) (lf 1867876) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 59926672416811) (lf 103367511432038389123694614) (lf 1007667)) (node (lf 47832447049751) (lf 3959840803) (lf 69825498701911) (lf 1157564759124345024)) (node (lf 8117414155484147122316) (lf 17114341559) (lf 108202919607636519910162470) (lf 3244337)) (node (lf 10773132750418740527108) (lf 876621) (lf 139104396091597) (lf 3457381))))) (node (node (node (node (node (lf 141839281831940) (lf 3457383) (lf 141839281831940) (lf 141839281831940)) (lf 99517413499043) (lf 1925339) (lf 9298240007368016167116)) (node (node (lf 10805715081) (lf 2080894) (lf 10805715081) (lf 10805715081)) (lf 130304812884133) (lf 14430027926) (lf 2072805)) (node (lf 100615985504407) (lf 1387139475112869924) (lf 12913288357932669026334) (lf 3227907)) (node (lf 2080595991) (lf 17114292407) (lf 131407143297191) (lf 3506485))) (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (lf 11745419427) (lf 15906611405) (lf 132507192090855)) (node (lf 10403094675) (lf 11879702695) (lf 6376087579) (lf 8389615707)) (node (lf 88520954929289) (lf 12282290327) (lf 6510338129) (lf 3227913)) (node (lf 35736342732825) (lf 12953559201) (lf 16175145191) (lf 3473729))) (node (node (node (lf 13490135177) (lf 3383707) (lf 13490135177) (lf 13490135177)) (lf 127555161342116) (lf 132506252353737) (lf 62129856716849)) (node (lf 29139004465157) (lf 11215908654132681342992) (lf 53332555702301) (lf 16980484317)) (node (lf 120407194837147) (lf 103366643761306) (lf 1153045214430625952) (lf 3490073)) (node (lf 123705863938201) (lf 112713432342661) (lf 15906726059) (lf 3457357))) (node (node (node (lf 918828892453707908) (lf 1490998) (lf 918828892453707908) (lf 918828892453707908)) (lf 102815948431523) (lf 46734814781461) (lf 9445818464107210014896)) (node (lf 117110136316053) (lf 16174817457) (lf 139103322218701) (lf 141304359002353)) (node (lf 51129505521685) (lf 103915996946589) (lf 13134568226422339960868) (lf 3227943)) (node (lf 11208532131) (lf 1646665) (lf 59930162339885) (lf 3359067)))) (node (node (node (node (lf 10872832132) (lf 3309933) (lf 10872832132) (lf 10872832132)) (lf 15369347237) (lf 7315497029) (lf 9298240007367613317292)) (node (lf 14027071633) (lf 8707709976289488486564) (lf 5839167513) (lf 1876149)) (node (lf 118209782145171) (lf 1387139475112755220) (lf 140202833862871) (lf 3293443)) (node (lf 1319071) (lf 17114259615) (lf 127558852591782) (lf 3424567))) (node (node (node (lf 1122313) (lf 3342711) (lf 1122313) (lf 1122313)) (lf 15503581351) (lf 53331750395977) (lf 132507192058031)) (node (lf 15944596496403) (lf 1433771) (lf 14967087323) (lf 8523833403)) (node (lf 87971199107220) (lf 35737953558553) (lf 6510223393) (lf 3211535)) (node (lf 35736342700049) (lf 141300197630113) (lf 15638241481) (lf 3227973))) (node (node (node (lf 24740957888517) (lf 3539327) (lf 24740957888517) (lf 24740957888517)) (lf 127555161325704) (lf 1080987069898653896) (lf 13577312605488510795824)) (node (lf 83418980732527781374738436) (lf 106114751783085) (lf 68725718556701) (lf 2089087)) (node (lf 102815008776339) (lf 139101174472891) (lf 7181492323) (lf 3293467)) (node (lf 106113677861009) (lf 117111747289221) (lf 62129722712165) (lf 3342673))) (node (node (node (lf 1433745) (lf 116561655005256) (lf 1433745) (lf 1433745)) (lf 129205167022243) (lf 121510330671253) (lf 9445818463007429755056)) (node (lf 7822230220957683957892) (lf 3691421747) (lf 121510330736797) (lf 141304358904001)) (node (lf 121506840682637) (lf 9298010295745849426076) (lf 1062977070777794724) (lf 3195179)) (node (lf 29140078338083) (lf 110514274869385) (lf 139104396091627) (lf 3342687)))) (node (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (lf 99517413499013) (lf 100344827939109294114897932) (lf 69826572574823)) (node (lf 1543675923) (lf 8707709976289488437388) (lf 6510256201) (lf 8523800663)) (node (lf 963870386419859607) (lf 1499191) (lf 122610245099679) (lf 3449251)) (node (lf 1302679) (lf 1144016572148727966) (lf 62129454243941) (lf 3359035))) (node (node (node (lf 84122371432581) (lf 3375485) (lf 84122371432581) (lf 84122371432581)) (lf 1035927981531652258) (lf 62128917192777) (lf 1080995317913796782)) (node (lf 46731190509587) (lf 1450033) (lf 1810525) (lf 1711436586065690716)) (node (lf 1269787) (lf 1414162721943142426) (lf 141302345474257) (lf 3326223)) (node (lf 88521357631641) (lf 55531042054213) (lf 7449976939) (lf 3342663))) (node (node (node (lf 86321394720901) (lf 1277980) (lf 86321394720901) (lf 86321394720901)) (lf 58827831877675) (lf 6107603027) (lf 132507192107217)) (node (lf 99516339626131) (lf 132504104607919) (lf 139103322218715) (lf 1720444884832075870)) (node (lf 981871590655615122) (lf 139100906021037) (lf 59930162520101) (lf 3490077)) (node (lf 7084274890716363292816) (lf 1026937276964839556) (lf 68726792478765) (lf 3342675))) (node (node (node (lf 2214731789) (lf 1736788) (lf 2214731789) (lf 2214731789)) (lf 1053944579064422562) (lf 6376054807) (lf 974899)) (node (lf 47832447000599) (lf 3959873587) (lf 9298154428528259072156) (lf 141304224555201)) (node (lf 8117288054694580748428) (lf 17114341563) (lf 61029808136231) (lf 3522861)) (node (lf 55528894341157) (lf 1044945627757707400) (lf 139104396091621) (lf 3375461)))) (node (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (lf 56628540137507) (lf 14027432077) (lf 69826438291503)) (node (lf 5570224147) (lf 7449485359) (lf 6376104027) (lf 7986667575)) (node (lf 2214797333) (lf 11437512781245968695318) (lf 1144036915530088606) (lf 3522821)) (node (lf 18144022470681) (lf 175926222979104) (lf 132506789404901) (lf 3350935))) (node (node (node (lf 13490004101) (lf 3473789) (lf 13490004101) (lf 13490004101)) (lf 11879637129) (lf 132505178579145) (lf 62129856946257)) (node (lf 46731190542357) (lf 35737416605713) (lf 68725718605853) (lf 208915598770268)) (node (lf 32437673615379) (lf 11585104749883086422042) (lf 1013431976714698912) (lf 3211543)) (node (lf 123705863954585) (lf 55531042021381) (lf 7449960491) (lf 3244363))) (node (node (node (lf 95118293049477) (lf 1409068) (lf 95118293049477) (lf 95118293049477)) (lf 10994520702001000833058) (lf 12470404365078758055954) (lf 132507057856689)) (node (lf 99516339658901) (lf 106114751766673) (lf 139103053766813) (lf 17249067247)) (node (lf 18143888236565) (lf 139101174472885) (lf 13134568226422340206660) (lf 3178789)) (node (lf 3422855203) (lf 127008023060679) (lf 68727060930637) (lf 3473749))) (node (node (node (lf 9731940489) (lf 138553766936676) (lf 9731940489) (lf 9731940489)) (lf 11068532859376786292772) (lf 122609976533143) (lf 811091)) (node (lf 10256777031044749778962) (lf 3959840787) (lf 69825498701855) (lf 1157563658807279808)) (node (lf 8117414157133615890572) (lf 17114341551) (lf 108203214755541699262988326) (lf 3375413)) (node (lf 10773348923200854310916) (lf 876635) (lf 139104396091565) (lf 3539301))))) (node (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (lf 125905692565667) (lf 15705260236) (lf 9298240007368016167084)) (node (lf 11879456905) (lf 130303739076749) (lf 122060220711062) (lf 2072789)) (node (lf 118208171548823) (lf 1387139475112869908) (lf 123710025195735) (lf 3252619)) (node (lf 6375596059) (lf 17114292399) (lf 130857454854342) (lf 3522869))) (node (node (node (lf 13221666949) (lf 3424627) (lf 13221666949) (lf 13221666949)) (lf 12282290339) (lf 14832738445) (lf 140203907735787)) (node (lf 10403111059) (lf 1450159) (lf 6107586587) (lf 8389615675)) (node (lf 88520954912905) (lf 12282282134) (lf 6510338081) (lf 3178765)) (node (lf 53328528777241) (lf 17248559293) (lf 15638257865) (lf 3522881))) (node (node (node (lf 900803498022609028) (lf 3408255) (lf 900803498022609028) (lf 900803498022609028)) (lf 1044931881714614408) (lf 123709085524113) (lf 62129722499121)) (node (lf 46731190509573) (lf 11216124835161333678124) (lf 68725987057693) (lf 16980484285)) (node (lf 102814874558611) (lf 106115557187765) (lf 6913040483) (lf 3195163)) (node (lf 106113677893777) (lf 125908377215173) (lf 16040943787) (lf 3490125))) (node (node (node (lf 385055) (lf 1523770) (lf 385055) (lf 385055)) (lf 129204227498147) (lf 6241820741) (lf 8892402629997261095088)) (node (lf 99516339626117) (lf 16174686353) (lf 123709890863261) (lf 141304359002337)) (node (lf 10478164982626875818004) (lf 139100905906333) (lf 15906676933) (lf 3260711)) (node (lf 11476983971) (lf 7047028805) (lf 68726792233005) (lf 3277149)))) (node (node (node (node (lf 1089541) (lf 3211631) (lf 1089541) (lf 1089541)) (lf 12148056197) (lf 5167947789) (lf 1957999)) (node (lf 14027202705) (lf 8707655931444491223180) (lf 6510272585) (lf 1745077)) (node (lf 118209782210711) (lf 103915996881045) (lf 123710025162911) (lf 3326211)) (node (lf 14966595743) (lf 864793395251757214) (lf 1071984270166769830) (lf 3473719))) (node (node (node (lf 40133852209157) (lf 3449251) (lf 40133852209157) (lf 40133852209157)) (lf 15503646887) (lf 62127843418185) (lf 140203907735727)) (node (lf 29138736029715) (lf 1433767) (lf 14832853147) (lf 8255135803)) (node (lf 84122707067016) (lf 35737953542169) (lf 12986944728738600452128) (lf 3244303)) (node (lf 53330676293657) (lf 1153027620096835744) (lf 16175145161) (lf 3211591))) (node (node (node (lf 42334217805837) (lf 105563317338136) (lf 42334217805837) (lf 42334217805837)) (lf 1400875) (lf 1008921229187940496) (lf 13577312604388730732592)) (node (lf 86321931657363) (lf 132503030849709) (lf 68725718491165) (lf 14093884496544902529118)) (node (lf 120407194820755) (lf 103916399665325) (lf 6913024035) (lf 3326235)) (node (lf 123705863905425) (lf 125908377182341) (lf 68727060930667) (lf 3195219))) (node (node (node (lf 1433759) (lf 117661166649416) (lf 1433759) (lf 1433759)) (lf 837765199746654370) (lf 120960574849172) (lf 1007735)) (node (lf 1237015) (lf 3959857203) (lf 139103053652125) (lf 141304358772929)) (node (lf 121506572181645) (lf 12953542839) (lf 1892455) (lf 3309867)) (node (lf 55528357404707) (lf 1044949476249747652) (lf 132507057873069) (lf 3490145)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3375473) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125905692565637) (lf 14027432133) (lf 62129856897071)) (node (lf 1812111379) (lf 1433647) (lf 6510256153) (lf 8523800631)) (node (lf 963870386419851410) (lf 65424633159703) (lf 140202699579551) (lf 3482023)) (node (lf 14966579351) (lf 1581121) (lf 57731273498697) (lf 3391803))) (node (node (node (lf 9731907717) (lf 3391869) (lf 9731907717) (lf 9731907717)) (lf 11879637157) (lf 62127843385361) (lf 1144046262788374702)) (node (lf 46732801122323) (lf 35737416622125) (lf 68725987057755) (lf 208915598884972)) (node (lf 32437673631771) (lf 1414197357163462698) (lf 123709890896033) (lf 3490065)) (node (lf 106113677910173) (lf 55530236715013) (lf 7315742819) (lf 3424585))) (node (node (node (lf 95117487743109) (lf 105564659515436) (lf 95117487743109) (lf 95117487743109)) (lf 32438747488291) (lf 5704933395) (lf 132507192107185)) (node (lf 117108525670547) (lf 12953460909) (lf 123709890977949) (lf 1720444884563640414)) (node (lf 981886983952629915) (lf 139100906021021) (lf 59930430971973) (lf 3522845)) (node (lf 1335331) (lf 1630279) (lf 68727060930661) (lf 3375445))) (node (node (node (lf 3288473613) (lf 1753174) (lf 3288473613) (lf 3288473613)) (lf 1417261) (lf 52232641470487) (lf 1007715)) (node (lf 30238650327059) (lf 3691405347) (lf 1826911) (lf 141303419248833)) (node (lf 8117414157133615939732) (lf 12953510063) (lf 108203214782563847118798918) (lf 3178801)) (node (lf 55528357404677) (lf 1044949476249747592) (lf 132507057823949) (lf 3391845)))) (node (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (lf 56628540203047) (lf 14832738501) (lf 13503521126143666995246)) (node (lf 5570256915) (lf 3154468903) (lf 6241869907) (lf 13798732086115580952630)) (node (lf 2214797321) (lf 93696104703966975552176150) (lf 1843297) (lf 3547567)) (node (lf 35736342749213) (lf 175926222913568) (lf 128108608659657) (lf 3375425))) (node (node (node (lf 10268844169) (lf 3506557) (lf 10268844169) (lf 10268844169)) (lf 15637815463) (lf 132506252353741) (lf 62129856946225)) (node (lf 29138736029701) (lf 62126769446957) (lf 68725987057749) (lf 17249050861)) (node (lf 10404368998033204142098) (lf 11585104749883086422042) (lf 1153045214564941984) (lf 3227927)) (node (lf 123708011454623) (lf 11953868503918762827780) (lf 7181459499) (lf 3260747))) (node (node (node (lf 112711552966797) (lf 100067638165556) (lf 112711552966797) (lf 112711552966797)) (lf 10994736874783114616866) (lf 1744981) (lf 141303419347121)) (node (lf 117108525703317) (lf 132504104607917) (lf 123709890928845) (lf 17249067231)) (node (lf 18143888236557) (lf 106115557073053) (lf 13134568226422340206628) (lf 3227941)) (node (lf 6644080675) (lf 14362935495) (lf 68727060930605) (lf 3490133))) (node (node (node (lf 10805715085) (lf 1884262) (lf 10805715085) (lf 10805715085)) (lf 11068532857727317475340) (lf 14899929286) (lf 811059)) (node (lf 87421443301523) (lf 1482805) (lf 69825364451415) (lf 3162371)) (node (lf 2214846491) (lf 17114341535) (lf 108203214782563297027211302) (lf 3391797)) (node (lf 11611185315) (lf 181426532859980) (lf 132507057627309) (lf 3359079))))) (node (node (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (lf 12148121765) (lf 1679437) (lf 9298240007368015970476)) (node (lf 14026940553) (lf 130304812884109) (lf 6510272597) (lf 2072757)) (node (lf 118209782161559) (lf 11363446580124630417428) (lf 140202833862875) (lf 3260675)) (node (lf 6375596055) (lf 17114292383) (lf 130857454854310) (lf 3359031))) (node (node (node (lf 13221798021) (lf 3539315) (lf 13221798021) (lf 13221798021)) (lf 15503515811) (lf 15906480269) (lf 132507192090799)) (node (lf 84672462880915) (lf 16040468655) (lf 8255135771) (lf 8523833451)) (node (lf 720660063086346376) (lf 35737953558581) (lf 6510321745) (lf 3244301)) (node (lf 35736342732817) (lf 17248559281) (lf 132506789388489) (lf 3547567))) (node (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (lf 127554490237064) (lf 132505178546321) (lf 13577312605488510992464)) (node (lf 46732801187861) (lf 11216124826914795126800) (lf 68725718556749) (lf 16980353213)) (node (lf 120407060603027) (lf 106115557187757) (lf 7181475939) (lf 3244315)) (node (lf 123705863938193) (lf 117111478853765) (lf 130857723322538) (lf 3178833))) (node (node (node (lf 148437157003280) (lf 131954281152576) (lf 148437157003280) (lf 148437157003280)) (lf 129205167038635) (lf 6241820693) (lf 9445818464107209818288)) (node (lf 117108525670533) (lf 132504104607889) (lf 139103322218653) (lf 141304359002305)) (node (lf 10478164980977407000588) (lf 9298023808194401697964) (lf 15906676901) (lf 3309863)) (node (lf 93469629776035) (lf 99135754491495030974873608) (lf 110016382146554406048989228) (lf 3277151)))) (node (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (lf 15369412773) (lf 7315628109) (lf 62129856929895)) (node (lf 7674638256168252833928) (lf 8707709976289488486540) (lf 6510272537) (lf 138553767657652)) (node (lf 819742003801809042) (lf 12148056213) (lf 140202833862815) (lf 3350935)) (node (lf 10671579287) (lf 1144019870952046750) (lf 130857387475110) (lf 3522871))) (node (node (node (lf 1188963496839159812) (lf 3187075) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 127005338427555) (lf 62128917192781) (lf 140203773485287)) (node (lf 46730922074131) (lf 16040452263) (lf 14967070875) (lf 2072701)) (node (lf 87971199107208) (lf 1405154423445291032) (lf 123710025212113) (lf 3260687)) (node (lf 53330676293649) (lf 1613893) (lf 1080992019110461640) (lf 3227975))) (node (node (node (lf 9887797112474236461060) (lf 1245208) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 32438747504683) (lf 1080978823225868432) (lf 132507192107241)) (node (lf 99516071190675) (lf 12953460911) (lf 105180088500219139439820828) (lf 1720444884832141422)) (node (lf 120409073901723) (lf 103916399665309) (lf 13060772241828668530722) (lf 3375389)) (node (lf 123708011454617) (lf 954875284611965060) (lf 68726792478821) (lf 3227987))) (node (node (node (lf 11678236816) (lf 1638472) (lf 11678236816) (lf 11678236816)) (lf 1053937981860438178) (lf 1761367) (lf 974947)) (node (lf 30238247673875) (lf 3557187619) (lf 9298167940976811344076) (lf 141304224686305)) (node (lf 121508719730837) (lf 12953542831) (lf 61029942616103) (lf 3326251)) (node (lf 55528894275619) (lf 936859236700815496) (lf 130307900350637) (lf 3514795)))) (node (node (node (node (lf 10000343173) (lf 3408241) (lf 10000343173) (lf 10000343173)) (lf 8412526040113556504708) (lf 14832771277) (lf 69826572574767)) (node (lf 5570207763) (lf 3288719403) (lf 5704851481) (lf 7986798679)) (node (lf 1253401) (lf 11437233557518980268054) (lf 1008928926708973726) (lf 3490053)) (node (lf 1826975) (lf 1441187618644951072) (lf 62129454227529) (lf 3440955))) (node (node (node (lf 10268778629) (lf 3416479) (lf 10268778629) (lf 10268778629)) (lf 11208532105) (lf 62128917192721) (lf 1144045712696983726)) (node (lf 15944596496389) (lf 62125695688749) (lf 68725718605909) (lf 208915598884956)) (node (lf 32437539397651) (lf 1414197357163462682) (lf 141302345474209) (lf 3358995)) (node (lf 123705863954589) (lf 55531042086981) (lf 7315742763) (lf 3162443))) (node (node (node (lf 95118293082253) (lf 125355869110316) (lf 95118293082253) (lf 95118293082253)) (lf 58827831894059) (lf 6107619411) (lf 141303419347177)) (node (lf 117110136283283) (lf 11879686289) (lf 139103053766869) (lf 14093884496544902529118)) (node (lf 981886983952621714) (lf 106115557138605) (lf 59930430971941) (lf 3178785)) (node (lf 2617548835) (lf 56630687899719) (lf 62129722662989) (lf 3391829))) (node (node (node (lf 3288604689) (lf 1835104) (lf 3288604689) (lf 3288604689)) (lf 26941055131685) (lf 52232641372183) (lf 1007699)) (node (lf 47832446984211) (lf 3691405331) (lf 69825498701915) (lf 1157564759124345056)) (node (lf 8117414157133615939724) (lf 12953510047) (lf 108203214782563847118798886) (lf 3211569)) (node (lf 55528894275589) (lf 1044949476249731208) (lf 132507057823917) (lf 3424613)))) (node (node (node (node (lf 11074117765) (lf 3539313) (lf 11074117765) (lf 11074117765)) (lf 1324087980348203042) (lf 15906480325) (lf 13503584177088541573166)) (node (lf 82814444134824463330082835) (lf 7449468971) (lf 6241869851) (lf 8523849851)) (node (lf 3825475609) (lf 11437512781245968597014) (lf 6510338141) (lf 3383707)) (node (lf 35736342749209) (lf 1441187618644951072) (lf 15638257893) (lf 3408193))) (node (node (node (lf 110511187435657) (lf 3539325) (lf 110511187435657) (lf 110511187435657)) (lf 11879620745) (lf 123709085556881) (lf 62129856913489)) (node (lf 46730922074117) (lf 62125695672337) (lf 53332555767837) (lf 17249050845)) (node (lf 10404369013426501148690) (lf 103916399583387) (lf 9445746397716005126304) (lf 3277079)) (node (lf 88521223381137) (lf 11953940561512800755716) (lf 109412288176133265261609002) (lf 3293515))) (node (node (node (lf 918820095555379332) (lf 116560312827956) (lf 918820095555379332) (lf 918820095555379332)) (lf 102816082665643) (lf 5704933445) (lf 132507057660081)) (node (lf 99516071190661) (lf 132503030833297) (lf 139103322218709) (lf 17114718431)) (node (lf 51129505521691) (lf 139101174472877) (lf 13134550210374361710628) (lf 3309861)) (node (lf 2886000675) (lf 15436677319) (lf 68726792429645) (lf 3539285))) (node (node (node (lf 11879456909) (lf 1966192) (lf 11879456909) (lf 11879456909)) (lf 11068532859376786243596) (lf 122060220711062) (lf 679987)) (node (lf 100615582834835) (lf 31339638464533) (lf 69825364418591) (lf 3187075)) (node (lf 2214846487) (lf 12550856879) (lf 131407277777095) (lf 3424565)) (node (lf 12148056227) (lf 1794253) (lf 130307497500845) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p2486810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x288e255847c9443010c0974a1f883a105c1f64a1d8152286e0218130921f0eb40c9890e93af0ddc1ba806e8e27275c389830294330b844874a1787120e2c0374a15820e04ba509c22d1351284601e808e9407280c2b04a0f807a04c2506c4330c99282e11586310b0d28265028304940f03b42404a058efe25b435b4a03875e0fda500c043049527fe07689fd89ea12024fdc1fd04c60a224fcc1fd044e27de13181e693eb05140ba49f3845618ac2c349f185ca27be020824893db0bb418449eb8d3e1b424f4c057037e05ea4f3c82f0dfa000a3d5c8290f55279602182488e4720a439149e38c5216124f0c083002e049402249df898a1ada3e0c7c107f91d06182874102412776175831c93b7135c25849d989c211b2489c325055a244a4ebc6790cfa1ae44eac7f90ab9274e02183f28a9b152c2a6889a93a30f6c2c249cf85d60c0a4e6c0f101de229a4e5c2eb060d2726196830a936f0ecc4db49c78d6a2716472864c938703cc34d831a8eeb0f5c2bd4111844a0442165c2db059601ba161c2c30eea019a48ec55b0ff324743fc47878baa1ad2395c72b00cd1c7e3c3871f0f3a0e6a4e0c5450ae926fe45183088f8f019c3e3882f0e5126f608080a69377042c19247bb8f760ff24dcc1a3073526de2a2855a936b041c24149b38766165c2b149b1835a0e6a4d7c03d025d1f96171866a8247048c12047bd8fca1c261fe87090f7926b602e82928e870aa40f282728e2b1fbc3a147138efe1e04389871510721fe435c86750ab926ae1a98267052123460dd88d09353041c192459d87b616742c549a7857a17744d049a58d4a1a5449fc93f0d69268e2cf824293431a9435a899f91660e624cec55d0cea1ad2470c6790ce623823f0c0c106151ce642187e08197000c06586fd105e1ce24cdc105090126662f58660932f141423e4995820601ba4c9c199073526463068586931f07a4181498d844e161a4c5c96b12e6235646a879290832104421877a93131414240498785a201ba4c2c039078e0fca4c1c5ad0cd5260617382d300dd25fe1ed847c8f6f0224153806e8dff1bfc3db83fc92fb0bb4181497b86360c6407b821d12f3086c4534977858210dc326497587c216941ee49738d3e1ad24b8c2ed061225be45e86b492db20b441c46d5843208b443e85450d2215da369c6d50cda1b4a4b5c6ab066925a602b895892cf19d433c855f12cb228c18149638c5a0b44334467f897a19fa4b0c2af054e0922490c6a50d6e1f76459839c8cff1c6418486790cfe1adc23488390fb320b43ec47198efe1e0c389871910721f74490495f85aa251a4aec6950635256e33c86b692b30dfc1c0806e92af0ab4124495588a612dc23449538c26191a4a8c3db0909088e11181e6929f051405347b98f720ff24a6c2f3066d1d4e38c875292970e141c3806e929307f40f3494783fa09024a2c26306850dc61b78370928713e43684935831624d24a0c2c900dd24fe368893d91be20ca49dc37b06fa01ba49cc24903c6092a49bc263051524d6155806e92670804123493191fe0c2a497c5c90cc924b616c85fb0cd524ae29c8543031a074a494c207124f0b64125477d845a091a388c30b0e221df23d8c80f0f61239e1ed84828e231c4447349258d3e178435a48af915e15ea491c6a50d6d248623486770d6d247e34388808ea31f644168750922309fc48886b4923b207441d491b844a0c9248cc8a30abd0dc61b8806e922f1fe440e87da922b0a94489c18b00dd1d56167822904911c7638e8754922320ec3b8c81d0ee1243e167806e902f205c3fac8370fe92436125824903c6085a485c3f507e610541e94909898a05a2483c50b0901241626586b892070f6c2c548678e762166418874481af035c053485590aa0b5416c886690ab2154171885892030b54103824086030e5c18088ff91221e7a47ec0d1025923ee105824091f320c43b548f78a1212c247ac44307e923ce221854291e30f142d583f28fef20b43fb48ef85c6198a2b7c56f0d9d23b617186688ae315c43674765901e1d92470c8e1073123ae03383fd0e5620c43dc4111864a064c08848e991660e7a3f6c7ef0fd9239e3cf839e91cb20d440b48e391be2052470c6cf11af235c4204801905a20023c7c71d0f1d237e421884091bb167c2c348db908e1e2e416878a91b308b42c548d790861e723c2c71d0f091d063be88370e81208634086b710422356421883291a7132c35b48d1839a01ba467c8210d01233602b82928e671ecc387c0670e1e1cca465c057011d23260f98302918f079411948c585c6090a461c3350d6a09e41cc48c185ca00f412448bf85da1ae418288bd913220e245dc7190fb922e61768304916b06b445a48b791660e6a45ac39b0d6e22ce3cf8835906e20d2458c4490a7d22be3f987fd90861ff2456c79d1157210c3c348a982d205940258137026a229e00180670e0220c4395472782d2059402881370e4e1c1600187038e0a1c0a452c55d11471e04450c81d0ff1227e17583048f4b1c743d247d7906e1f5a44ec06900d60e3244dc00307fa1c0c41487ba91331c4c3bf48978d4a1ad244ac44905ca19a2449c0030e1e1c32448c8370ef9223e16c8662911b019c16387758e5220bc3ba41b7838e06dc037488b8b4608b41244889843a18542bb4887857a0e62442c32710c1) (ReplayFast.packedGroup 6 0x13a592c1310142045258fc6a7163d2c8e1da87f09643184c54a86d30d4e2a2258fc6a911d52c7635486cc94f310dc53c4b1b8cf61582153c66b0cc20a9c31b4b198352031c1cf8b1791fe0c1258ac5d90c912c4e4eb81c516230b841d64b0f8182206a586c1f306152c2e467877a842b08340ff800a840b081410a800a96131efc41c4b07915a1d6a582c1a107352c0e0cc813096031f143d14aff857a17741ce88b30d690c1e0fb830695fb1a5419380c71035261e172898695f713d42a047338e660f6257cc44307ed1e363e1878c949314f42a1850f14912bde26885070a792bd622b8459113509ae13581e6947f0bd417b870088830b7c2208a3e95e7142c23e48e991d21aea578c97311cb23943244aef914220ec35a4aed8d6a23943234aeb917a0c0a574c2dd06ae0eb2573c33701322b9619a83370b6e1d3609e874d0f812b8e08588e6833704d40cd8164916b12f445a4ae189ea27aa56dcadb07352036406861c95bf0bec22a873695bb1a944694adb82fa0cda56cc2f301e20c6a56bc6250dc12b563dd85490e09202e2d988ea8bcf179c1fe880a90b3216409e4ad383560e7a3dec6110d9d133e3de84ce95a3060c19b4acf898e176c359460f8c1e15d2466c8cd13ad2b360d58716959716ec12e4ab9955e2ae42eb87a69593192432682a10f8e10e23e9c4f50da11ea63f887ba8dff06a41cd43bf8f821bfc44987a905f21f4c1df4ac78e021d82562c19f07352b0e06088b8958306043684abf8d562af627d86d095771aac30b86ce95732abc2b183b70f4d2ade10983108ecb1aac34a82f307361e74455879311be257418c896b066e2a6c36886cf01de03c415081df094604f411087650e912ad60608aa495670d7c5534ab18c261a443664aaf8b96151c2ae4aad8d2621d2555c13309ea12c2471c8e30c912aa647f8302954f0eb41bb82ca954b22e4551c8ff07352a863fd855e953f205c3244a9d8d56250a54dc6ab15292a661d9855e952f1aac1cc88d71529250e3498942952b1a4430986ce952703b418b4a918d0621e2547c191032e12c2546c35f0bf61b22545c0670e5e1db43a4825d027a0cf2544c4f709f623aa04fc45501de027a543c4a302792a1646d86ce9507007c00540d381ca034c0054a8181820c1253fc5d9136529f62dd80671022187253dc0ed12b929e621788ea94ef16ec4f3c0030eda09724dec09910cf04f443380fa92e3237c36748f789461c0a421c24f114d20de15e864c90631a5418c482f8c5e1612052c18f014a0452416c35100ae0a22415c2b90b9a23aa414c3511199209e31785c6904b098c0fe822503cd208e06880ff0296049c1bf881d807a01ba40dc2eb0f9e0c14407c8910f1120261a38341074e0a3a403c03f088e023a401c0d113791fc617782f10e091fbe01a808e8fd3053c26888f685b70b6c1b847e389ee13e43e087090e62224c3e9c549119d052e07e814b014d1f4635d86b50976133435087ba8f9f0bac18d475b85d60c620fdc9e70e0a1d6c3dd85df03f51f3635289708f370ac453b47698f361da23a6c79b0e990ff63f483fc80cf1fa403340038fd2000a3a5c7e90e951c1e407870688b720a422d47b99052201a3b1c8290ec51d76414875c8e7b20a439e47af90521eba396c8310e591e9e41887b88e0320c4380471b905e1c6a00ac7a700291dce3d387728f7f20b43df47b5905a1ed239bc8370e6d1e5641b87948e531fbc39440798fde01e2385c7ef0e15104e40e84128f8b207440d47c3903a200a2dfc8430b7d12a642184a8813f210c04f469d90561a72340c8270d011efe41286808e6f208c34045bf901216fa2a7c7f10a9d12a63f184a888b71f3c22d47358fa6116a398c7d108b51cb63e6845a88271f0c20947298f8a104a1fec7bf07f9027e39b809e80f31cd403c40678e62019a38dc72900cd1c5e3968066802b1c6c00a470b8e2e0052001c70b00051c1e383800294ef1b6c2e086510c6925ee34b897a94eb0c9c1cb48898d3222224f8c5ad13e128be2cf8a2e935717c44d5495d85e625724f9c5a313e5231e15488c694931114037476f84ba1404524876e94e7184c2a2857694e31bb4537c50b0a79274e1ed89d294db1cfc397c72f00cd28262658a088e031c040014a6b908222e2534c0350481299e3ca88371089299601e895e94c70cdc3ccc7a70f31298619b877b0f27210c3c949158112245252fc2d712811bf600181fb0dfa20bc3ad4a5d8a16110c29c48cf9086233a166c2df059a01ba386c0030a9e1c343cd87f094b703f4053426584ca079a52cc0c90e0704f400187030e8d1dae1a082888e8b00dc0974425807a28440988425003a018a000c8310e8a1dac09e800104b9295e35b88bd06152956316866694a708241204a51845a0c924b6c10708fd1dfe4b6877e949f17dc2b54a4d807a049a525c4ff09fa23aa3abc75700cd29263cd87ea8eaf1ca44178756948f17dc5174a09818e2822522c1050a1a11fa521c69f0d6d1cbe407872e91970b740e288ca92db25b449148cb888e232a520c05702e128fe2fe8666947b0f4c1fb4a3b8b4218a433444f382b213ca51cc041011d28de3128a358bda199a519c0fd025528c60808480945f082c2b54a2d883a108c2b54a058d3e2812515c6690cd6108c2e084049453008c0754a278c1a1b3a512c19300dd)) (q (ReplayFast.packedGroup 6 0x28aa3b2c32b0ec91b3634886cc961f0ca4587460b85b22dc2057c32d1585027e057809e8c0b1814200860a96830b045a04b17865a2c5a599c5951665304e193881a956b0cb455a433d85f20cf24d6c5fd1359027e17b809e94a70b5c52949b78b2a26da5e8c5ab17a12f1e2d58bc6975f1a545d74b778b422dda546c6f11519052e068814a867b1a94128833c8b6b16d4386460f88a6115444987b30f820f643074c1193861e3c3404c0f919e1fca606c2670685302e0c9811298131c7c3ad4c07917a1aea602c069007a04540974a7989a21374202455f876a07dc2af45038fd6140a322c64514f128ae22485410a7202245154bbd8a8a16542ae4b8d8932123442789b510e905460a8800908062ef41a148cd86ba2332534c2d510b500d65f68861065a21a401a873386da219201ac03517f10b3e1168bf4806b00d4355886117da1ccc43c832d10d218e43658117059e21f45348ab1044a212c3c28799171a2fac601c5ab13ae30061708baa971b0bb40f482110016042c19b8133171a029a01ac86117da1ccc43c832d10d218e4365811709ea13e443a82cf14d2089401a82111796002a01acbed10c20cb443489d717da218419688690e6621e427c8875022e1b2c31c82cf14d2089427a82e1006a092c2d58beb893221ba01ac041006a0f7c5f5800a94d321f41768a690402079c54d824d17f7212c3cc896a94d326ec005821113ae0b8453442cf845a240c2cf8bfb13760b3c2c3800b086a18d459c85c10ad52ffe073800a8e6712643994a53841229a2399c32d10d221bc3998bff10fa184c2c98c010fe62fc442d8bf914a61b5440088470da5300646f86d297ff240c5fcc48f10e91cce43784f909f621d45ff8a5310b61ccc481887c8e67184c2c98bf117ee1fcc3fb84370ffa20644e08bf90e652ffe27c887509ea0c8c2404bcb82161202529c2d513762f2c005803b14a52f2e5e5895e97fb2f6412181fd0015240e11685a512052fee1008ba113ad2fe62ec82b70c912fd62cf858a90f7177443d47559002211c54d42cf8eaa08a41678bf50032090a5fbc5d917e2205c4a94bf580d601143aa4bf386c213b43644bf183e617645dc4bef85c200d41254bed90c20ca4431493d927a2a6a088c00902212fae0858484953316542a28a988eeb16542a2877497d32e645a64be787620ed444d4be583260c925f1c6990f1a0c824dfc5d903e626fc5dc4be183e60c225efc66d0d692cce25e8b33136d2f7635281e917b717545778bba97b3090c00c824897af0b5c01a8bd58412092a5e9c2d710512f4601d83c907e12f3e0f58704979b17744b94bcb8082275a5e4c1df043d186e348861b0d9d2f1e01d8bc58422092a578c5930baa2bc25e1c8390fee15825e0c41f07a516ce2ea85b317752efe41c8924977b0aac1374bbb8baa2ee255ec695157a1caa231c6b310721fdc2b0846310412ee62a285930ab92ede2ea869f176d29ce3488a72976f1acc5d8c69117612ed61b183109767170431b4bb18c2620cc3fe8576975f0bcc19045778a8a164c2bb4bad95ca25ca5d5c041049529e653c86430b7d095e3dd82570e2d1b3641d87c51066237c2c9861312a6148c3664ba984620c922c0c58107bd2e9e34f86910c2625c64b9897110652e9600d83d29747146c29d4ba1848602141234b9f8d3e277a471c32d073510d61088201001510b634f86930baa165c47186110c2e1ad44e38833085a10d446f8a4b0da1298617686a514c20c0a5cec5f90bd610122c6c5a507b616325cdc2ab0445028e05184b097331a842e786b4972f19ec2ad4ad58a8e2b525cac55f01522e4e1d7846c97230b844eb4b8f81fe23f25c6c0a906112e2e4ea892496a712ec5a94b898cf21ad25c3c3db15e52e16081812e970718a42c34189826206240964b81826204b40c4898696ff0a6c14c857693c7168c4f14b7d83de07dc3f8870101620c125bdc3030cfa157a5bcc1ef0e090b1e0f982c6836b07140da4b778c4627425bac6230b0d26b616c89ac836b06d40374b73888619a25b8c5f7041628bc14980210d1210841e74b6f8a161ba43704b6d8c52065c3704b6b8b5a19a25b4c04107e12d9e159824896cb08641234b63918e0a225b0c785168d2d7e35085d30d692d760d6839e96b717544b945b38ff225ca24dc2eb0d2a1a7c07989c310361e243c580b9106a211c4b986b713d61b3c24d840f0b66133a46bc9eb11ae26c2415c2c10bb620aa3c6c78d0af52d6636788db063d238e47186ce817f02bc05f870096af12dc4754a858d2a162c2c282190c1a2a143ad4b55896a2d4e35186b696a313045a7c5db0d752d3635b86b5081e12d43dd45218d3e1e243c58835108e1adc29089ea903f193440f87a507312d2e4e48303017a1fc25a4c4e10a792d1e39587170e021fc40568304968b07144eb49c5938a1aea5a1c08b07dd2cfe05481308b9b173459f4b41857220ac4758b3f8d421ad259ec6170c2223aa59dc0170046091a59cc01b004e091a4e3c5d50b2e271a59bc10709020c941568197071d27062c986910c262702539c59314e52cd644889c896671fe435d4b31916e25ca597c3ef075e156a596c4bd0d751f5634088cf0f0a1f54419830908d2156435c4b2b890611f40ca80a1021d289e46f8a26962f2c5c4d84b29883a0f4a593ca950cea15d2027c71b0e4a) (ReplayFast.packedGroup 6 0x21945e9895899d319b43398adb17be20ac1cc4ce3912a285a1f4cce307d22fe443988630d3621d44c58883170f125c5c3886e99cf2f7c2e485dd145e216a672c6e50dc1338e4c583e911062fe443488630d3621d4285868508fa22041ed886f19c6183431485830afe21fc3448879188a165c650883f10761e143e28c570c9207a4159824299c70fa4431869b10ea2fe44c588830a1611f41ed886f0d0a2204434866f19c623745b7887910fe165c650883f10721e943c287f718ae157c1cc88e303de0b0415c819f168d338e1f488630d36262c4418bf910ea142c24080ed0d0a220410c868910f2338c6508b6f10fd338e339883311560c5a662c58f12ea161a658c5a30c5216221f4ccc519620fa44398c9f993e1a76245887487d32204189856d17f2262c1f4886f19c611bc34e868910f23394660887e99cb19bc3398597194220fc41c87850fee0c14181855f015a07bc4494ce391020fa4670c86f19bb124443a43e997f2262c33983e9060a226441c8cdd1942310e344887887d3169411680a90172214c46c89d91416161c1e083e9036e18bc2028507188533762d2851d10fe30ec314844316da22544b1806e996332c466e4cdf992621ca66ec8750d0a336e245887297ff03545ff4cd98c5e163a66bc5f108092fe65fc8cd5991a21da669c3611625334626d84ed0809331e46485e112dd2fe65fc8cc7198a333e43e8cc98d323322666c8750d2e21f2665c8750d3633261bc8862998f21a443b8c8b035a19b4339868910f2332405e80ad198e226418181ef0e0a22dc5f44cc7835a331a664c1ad0ce62a8e5518304998f1e841cd4bf9998a21dc5fc8cc70b4618a424c89d110dd331e662887719162fe443f8beb18b719cc34483db0b4a11f443c882f0a223284202883f0782287c3c28c5a955307cc15e8aa8998b262c4414cc386c2214a660c62916dd32fe4ce8302997b10f42024cb390fa0f7c34b8af395e621d2655c4e309a61012652c5f908761982650c66d0f0d2d160db8a48954f2d1455349df8cda277a452c8a506052e4e0b8817b095a055a4c5c2fd0cde19cc34886950d2621f443a8863045a26ec5f28cab194221a41b689d7143221946598881196e21e43478cbd1316216c5f08ca50bc207cc05480b91072214c3fb84e1172615824c5c69110fa1a54431822d0d2621d44dd8cb7110219cc5fe89490b460934622898a997b1a54431869110fa08b43498875137619b4339877b11321e4c41c8335194a093465dc94910b53296344892510f12526529894900153286655869510c61a4c43a869110fa08b44dd890310de19cc1968cb3194a2a041828873015202e4344885310f21384464846d10b60ebc650887f0b460b645fe4ca58d2221f434a88630d2621d411689bb17ca0bf444c87a107320acc6528cb70d1d32964408899107225cc1ca869110fa1b2c3448ca5188a27cc1c74cb994a6002a65bc435134532d60f781fa899f177c2674ca58d1221e4440869510c61a4443e822d0d2621d43bd889911be20e44b98a43124a3114259885b0b460b644fc85870c1a32d4005810b194932d610482450036005c2364cb38d2a218c348887d0d2621d4658c903195f21bc3428cad892e21ca655c69510c61a4443e869310ea240c654c86f194f126443b4ca5890213d43694ca38b463112650c879110219bc31c8c450b2e24744b94c9f9206324a64ec49510ed326e043808d049128165028302993320e44b94c97804a0fba64ac3c90015324e24b886e9923322c4394aa98ce62aa41cf4c8f90fa21d4437859d10f1323624a887299171a144404c89818e22e2643c1af190b0b041cf4c83815a02f44494c8181e62c3a3afc0030ebe07e263fc6b7066e0e6463ec49f105531ee25a882a98f3075c4534c7781ca31d602d817898e7176c26686ba98e3177435a4c3998720c2a637c0ff064931b627383550d9131ae1048c2898d3082400e829298cf081c188483185e620c2457c54507ae22bc4db4c6581260c72631c32705d620c2630c5a9041e231262fc7a7056a0aec3954c5d873222cc4b94c5b860a02a42364c59857a2a7a4b2c2eb064e2fc40f98964953f17645f88593153d315e1758327060531565f2837f00dd314e1cc88b3124930de61b8bb898a323fc44f4c4f81b60c4218fc31f0ce60c5a4cec7811132228441c899c989b211436749fb907219f43fb855c850b0d44131828513f605041a14c4b8cfa19bc18c4c499156237c60b89ff0da1311e060884e93f7297c4fd4c4590f221fc2ea88809887138429d4c418d3e250a4a2c2eb13850a16131894506a2017402b840506e2252c1a1819112b20e445cd82b1050a171a61fc2a505b60e4261ec5d50ac52e265c483048e2302e40d187109877220c43b86e910fd256e448883512b60c1261cc0c30fe125161a88149128930de3098a9e986b105423644198cd210643314a6183e62982619c1f10fe12efe44c8bbe986305240bb4c2f85da2f82616c2ad048130ae2f586c89853016c1494c27875a0b9c49d4c258d4a27b445e86b8810b0eb415280851449308e2858541010e24ea610c50b1461307e2ef84c10d75307634f8b9912e61adc2ef84b511d5306e0d688e298332f940f382ab071d1d5e3ab81b0982f1a543e749918432264260ac5fd0bda10125b8c2670bda188c2e34a2b8dd2))) (q (q (ReplayFast.packedGroup 6 0x2c4efc10102591b060d488b713bd159606e8565089a13ac61a456580d2339a26fc69b10ea19b433985c90bfa17b435a8405106614444558a93090108f60298879081a218c434891d0dc621fc11e804f10b508f63428873123a1af4360840d10c61a6c43a869910fa21a4193823f109e2a8c4298565090611f426f81010db2163c113823d047230a40054565881a218c34d88750d32159443e4aa9998e216a027c3270cde19cc0f985d915520af418181a1035e06a43c088990ee222843d0827f0ac2245c0274aa38ce606a40638aa2941718042f884050a2211f42b2c3db1785014e20688630d3621d411f884f123a333443b8c21086a08fc427840d10c61a6443e891d0b3e282c34d8875199a21dc2858481020a01bc01e8c210d9630ec3368683110219cc43483270d1221cc504885319d60c1405480530aca339c42d85dd0d6a20fc3d2888699cf0b5c414838c80a71a6443e859f19ce014c41f800b0f4a089c1228cef85660e62675c0710d1221cc34c887d0cda19cc3bd88990f261e8441c891719ce1ad435b8acf0b9a15942ee84b710b623ac16b8adb10522192666c68910e608fc427840d10c61a6443e869b10ea2fe62ce8bc3892621ba2cec59f07b6010c2ce88e707e6089c0808c948bff17fc2f78404949304ac098881d820a207248bc2b90731137e26f85848af319b433983030af222643d08839160a1ad463d86b68ea3099c41345798ce60c0c44c87a107311566001881089bf1b6423e440d923a095611f884f09be041c192823f109e137c5098107142e00f409781cd04aa21da093c1bf024e096606c80cd0015095612a886f07be2e3212ac23f109e137c0838043025e066409680a9044a284c43e838310ca01c404481bf10a609540f4824b0b2216ac2d6887910fe07dc0f981ef0ab2002c0688873097e09642eb840c8ab307bc0f981f7015208fc427867101c221cc25f82590bae1564393875108d1096625f8259076e1036393874f0f2619b43398337066a04dc09c81350e0a095a12cc6710cde156c48b846884ab08fc4278107008604bc0df88530112022c0388199025a02a411282190ce219bc336867306121dec3c187810f261ff43a988bb114215e4005809101a221cc19b8335097e04e409a846902d2103400782570e0a095412c88ea8af302a402180e1004600945e3887304960fbc43c84bf0b2216b41ea816510fe15e409c81350c2a2ae439544df847e213c3368673199a08b46778bc310ee137c4408ceb020603fc50b803d039a251c676885b10fe177435a883f0f0a2cfc18444df978621dc11f884f199a33ac0818a17007a33b443f822d01fe251c42d81cd00d633bc17e8673026202a418487811142137c43783dd17ea21e43428a7f10e5137e37285a514922cec27384df01d52f0e11f884f199a33bc1168ceb199e040c07f8881142e00f44a3885b19da21fc5fc822d007a251c42d866f0cda16944f8877d193621fc21a83f70bba21e41d78bc30d6933be116832503d208b407f8a17007a251c5d0885b0b3e07cc43c4ced930e222a675ca51199933a63428ce3892621ca667c8750d0a332e2438872809f1034007804e97f3333443783dd08662fd443c85970bb22fe2659c6311989251e52982d7128e002a5fccccd0cde15743fb88190c8e2f4e3068cc4926712f4438c68910e508c6118858a90db089449940538422014c01443e987d23282435c86b090e124c436486b90e212344354033806604c24c5c03f13152e1e01f806e931706fc09848e591ca1ad248ec91d11061a54431491d847e220c42786910d2621f4509887487d30ecc48e423f85fa262c11f832d17da220c1bc8868847f08fc4c58883199e08fc5fc898b11060fa44398b87199528ae37686e087d308fc5fc898b11061bb408b867319961a14285847d07b621bc34483791456214c05c830507d2168c314889512750fa643c888110fe31142cb83e8945707242708a7087d3142c240866f0cda1e0444c88a11072156c35c83af096611b453880a1037a043a11fcbf913160fa44418ccd0a1614743368673047e21e45e98881145621cc54088991072125c650886f10fe30ec2d684430a7212cc35c85c90bc219ac5b9c2d910b528ae5b98bd3047e0fa443e869910c62fe44c58883199a142c659848119d20434374862d0b5a110c0378a2b09a214e25b9cbd3110208fc43c83e910fa1a644318bf91316220c28e867316e621cc54088991072125c650886f10fe30ec2d68ce296e72f4c11f83e910fa1a644318bf91316220c666850b196612040868ce90dd2261c2d68b7299d3220443c8bf90cde19cc43f8c450b26328441f88390f0a1fdc182855b015202e41d789d910a52f4e11f887907d221f434c886310d22fe44c58883199a142c338866d0ce61b94342887307060e2450b80c115022194038877b0f0622643c9875311761e8419b8335092e21bc22285410a7206640db84b309c6134c1cb885308d2101414b819b02720edc2d888ea847f0fa45fc898b11063334285851d0ce61a0c440868910e603045408783113222ec41c8bd310fe30ec64985a90ce219b42218539096611a435c83af0b9215ac57c823f0cd52f4e33983e910d21a0c440868910e62a0444c88390f421dec3c9887d0d32218c3368a0917be1adc42985c90bba12dc42d8ce90416) (ReplayFast.packedGroup 6 0x21bc558852d008621fc21485ad07e9148e440848710e61a7c4fe80ff02061234437804311e2148c6268c4510fe1b344b949fd890e3254439440d820e10344298b9f1066237c4fe89ea992b0374095804f122523f647e8800881721a42058a13199d316e2cf84350ef9102e342868310c2316c4298c2310e6031c25f81a910fa21e42a28107184226d4240832507aa0f7c0cb8519043208a4021806f07fe04bc038808b0112102c12583f700460f4a62dc6851846103661080cd0819148e021852298b3184c62c45238b5a261c4c28522989b21e42d583f310da3252613c5ad184d2006070800a8a4724e4005440b8b2216b42bd887f100a1ffc3fe88010c261e943eb8815108e1b3c369839d0cee1a9c29182b908d22a2420589529873010c2d5886d07ea0fcc1e4800b01fe04bc0458912986b2e34437440d820e308448d840c914b19e433a88a49853256c4224c27888e0fd25d4c10718422ea43364c23999621d2538c14114e13086083812d0256020c4894c15878e00a25f7c7bf0f2d2db6334887e95ef07f452f824095cf08a41204a8387360e6403b82b50ead087e3808761043d013e01e804e900f010c2d68987100e24e4541824a95a319dc3e98484955b152c30c8737189927a64f4806e94e306cc0b84a41828a29040374a6589b605d2515c2b1198924763c98336904f024c065481d833a069c38b467398720c0a336c0cf0aff037c005440d81b2002a12acad115cd08fe11681ff1831006600c802707e1048e5568882809f06fc09440038006209c11f884f00062db4441804f06f61d42027c25516da220c091823f109e000c027887f184e0dec49d83a1007a29242d1812f049624e40808c14862f111c51d404f84aa2db44418123047e213c00182fd1276013c43b850b184229c46118541026228ac21f862f080a265c57b84d50b0615fc59d80ea809f0c5c440800316da220c49d837b103a21e42ea823f109e0954336867314ca1ad4439883f092629243c2886f01520c242d2804e84ab2db412a8882862f0bf4001823f109e048c48e837b0ea21034431869b17f2117443a831710ee0df449d8c290202286452483ad06c203ac0118bef0b4a2f0a614c23f135e213a5fcc68510e52076614891d00060dec11f884f081a218c34d8875103a2fe2614c40d10c61a6c43a823f109e2fe40808105000604c42cf8a191272092c60ac02300152fe611f884f123a000c097803d12752db6001823f109e1a54431869310ea041c554c88f1527072c4eb41238006048c413c87d0d2233244414123847e213c00188270dda21dc091845d1526124c43780430b4a2a8c431869b10ea0f6c47389d3121604140138a1904952a8e1168b9104912a4e41380030dda048c5498877047e2fe44274a9390ee0eae24388748247000c41386e711021bac43f86ed10ee08fc427866f0cda21cc4388879188a09545328199039607040dc83ab10a601bc26286310d6620e441e87f70fda08ac2c6886f0866165c296855d09ea07a4091848094cb000c11f884f10f219b433986b5107e1e1454980a901c203445f0800b10b6089c532893a95270dec524425590ea1a6c12a886293ab275435a4a0b806e04c2499c41d09dd223e097882f807a275a413c003047e213c441869510c61a4c43a810713ae0ea44d74751839606e4037404f83d23002001c003081a218c34d88750d3221f44348327047e213c48e866d0ce6013c43b850b062e220437084810c5e18c408288d100de1504537843f080a135457b8853141221ca18bc50b19ca18bc31888d1195629ba027c40d10c61a6c43a869910fa21a4193891d0cda19cc0278881062e21fc4138879155221e43a8891d081a218c34c887d0c52000c3b348278c52166c34489d1178621ca3b3c5a3111d1d4648e840d10c61a6c43a80030d3221f4314856510d20c9c33686730b921ad441f878511921b0660a885a8af317d42f484048acb1444370431790d2013c440840d10c61a6419386730af20c5c43c8ca103ee07bc419883f11561e943c28c87122e2c14182872b0e2e1c043b180930d810c5e434804f1102103443183270af21a6c11f866d0ce624cc34486b710e620cc41f88ab0f4a1e146438917160a0c143958717002202d439e870101f6075c18b404f80061034431869b10ea1a6443e891d009e21fc3148b6d0dc214445ce85650b0e198433182ad011a01ba2b2c40d10c61a64029c5a310f9013e34288730d0621e4001840d10c61a6c43a869910fa21a4193891d009e216c55180531416214c1b28cd10d9108f6668885280a718bc2f888270ea21b8413081970719000e0298879081a218c34d88750d3221a4193891d0d960bf43378673047a21dc61d850b0dca1ba44408c45194220cc41f883911561e943c287f7122e315c18281f703de02a42b2886f0b2e156c34783af090211b407684e110a602c400187670d83088418b4565881a218c34c887d0b4a247411e88770dca22043658c3b00a61034431869b10ea1a6443e8869064e08fc42783db0086316c4e98997105e242c26fc3c3080908f60298879081a218c34d88750d3221f44348327047e213c48e82fd0cda19cc28e823d11021bec34786290b4627cc4e885871552218c34c887d044e08642d186290a3a1a6c43a886905b2137c33286c110a603742b28209046e)) (q (ReplayFast.packedGroup 6 0x214642888571a1f081c5b14d0d896e1ada64bc20900152e164688043170a04c4097806f0142111464b800a95e3184c5784d0b90fa21bc42d8879124a17843fc8bbc9a13282c0054d07970a01ba682c48910dd005e00b802515f1340e1a6885a9a0319b418842798d3e1e5441a896b04f21ad2650cca110ed33fe0d5872a932322ac46f883113221b3a545c5bb09462a2a67ec2f310c9008601083ce99f7034c4294cf790b633dc4294ca18d960e546504b5985320a6c5ac4cf98bee19aa497c69f0f3a1e7c46f88350d9e1acc306892e99ef0a140694cf5844a3062679c24d04f5328624a8ca099ab2f944c3824099430c344274c798d3e1e743cf88df106a256c3678973096e131c30c85e703ee1ea2414c4cb12850b7e4ac82df1051317e22a88ce8f5322444ad8305096e1ea2628c32d015e22643d0888698672a0461987e0989f17c4133828a9863136c6184c1d85322232603c67906112efe11688dc976b0c3466a884e96fb1aa427b86d0861b0c344414b27960a2c9a5b1c0db17692c9e62f8398963f23242f08c06950700443e7809315052ab648c8c5695070c9c1cc839b0eb601dc14c8c788ae317845984475864e1a7c45588df0ae21f3c23a89ea861b0c3443b43b987720314234497b947e25ea46dc8ab11be318c367821917a51536193869f05d6282455685710ef61e744198c57113e236c4b98a43002202d425b84c703f615340eb86810f1e318a2b8c2eb1156237c467857118c5119e3bd8833113e119c521456f9156237c2b78c6291b70e6c541817f1582236c60b4a97864e219e1cc839b122e01dc0ce83aa8d9b184c3fe88df164d19ce0fe8227048914963558a9b152e212c16082b90f4a1e143cc839b060a2b6c0638756861b0c344344521977e23221f5c8930e690c36186868d0ce60c341f5852110c2117408b8863064e220443a8ceb1882212c3c2878f0a4a315a290c861061a0fac339886305d60c9c44089ff064e1e744198399160a0e6c34481af0a4221e46318299183919ce342830c8a5b08645d7452598c6305c44f80930a590eae395871716fa19ca186c8730d9a0eac1f5830d10d1137e09680ed175d0c3626f84870926220443a886110de12f40218a43061a20cc41f88df0f4a27ac292839d0566092c2d285ab0b5a21f443f8c45174d1cee581839c89bf045c17e848710ea124c431888110de12f426f89930e76219c536c35110b5264e0d48a6c8d9b0eac1f5886910c61b340ac84bf0352121c24988751102137c437869f00861cec5cf885b106620fc10388df0f4a1c7418886cf073a02a4336860d056605a449c8529008e16945b146cd90c6045c24384931102214c43a886f097a010c39d885b17ea0bac1938867140a290c58f81e90d9a20fa39dc043148620cc41f88df0f4a27ac27a852507360e74442873b14620852366c0d90d9a1e944c94bf590a621841038c4e90cf0c9c440869f097a1adc432886710652c7e47e87b6906f165c2ec8433106d29b61938bf4875721cc434868707551cee15982bd049616b443f430d842a0c344ef45298b1a091c43e85ad152a21fa26fc88518a2214a1d5c861075633cc4428c5110a611bc26f885b0e76119c2948ba889bf124c437885305d622141f581170d06137c43c886510ce1dec3ce8c57113e0c1c1cc839b160a07bc05a8701035e149439582991941219e35582eb11561e4c46f8c17066e2afc36880990946219a39dc8850e761dec3ce889f160a02d467b473b8926221408b88ab11be305c39d887903e6315c3c1889911761e841cc839b160a29b415d82b50a4a02d422a86d108d20edc58f473b9156318c10c8885182e03b446f886f0086045c2a885ab191e33d410d8c57113e07a40f880a9016a091438081290e7606cc07d898709f621fc30986d294db0e6458282bb056a29b407d430781920c1a515c2150621137e1b28043050a23c4005820900b626ac6688a2b0292036426f802898a306a46284cf7864e1dec3ce889f18ae0e6406481eb05760ad44534cf5864e1dec44c88ab0f42305c6318b050732086410e82b305761c5c122873d0422080407d809100151fb61aa87ec953f184c54f4cf387d6218a678c4ab1461054e0a9834293ff22ac46f831b13fe27aa675c1a9098a250a673c3c90ad533363c48a070f9d332659e8b1f0d9d331e228845501f5054e0c88152956f037c55b4ca3820a11fa650c6ab1062236c36848f186aa03340a2834304ce097c478817102ea017426d840498eb05146068404926f080c49b4c5190e621845fac0c7175331441cd4a659216009c1f94a2b81b231d247ec0cd11f927f6063889e928722dc521493380420f4247ec101129d23c60c583908fdb052453247b7850a002a366c05b02f605c401484ad126515fe02181071842246c47e452d8022075c06543eb91060fac296803d0d1a15fc5d4822d17ca28ac037457f8a5a010c1ef89b510ee010c435452d87d61a341f585230a5a308c43b452d820e308448d857e8a47033c206c0ff0259102e4c382e50206244c5c243eb90ee21a420588810d3e10341168a13064a21d40818487128621cc422883512e6290c5cf84b310a603742368cc50a4625d41ee83eb04921edc098452397ea328c2c5440d91021a7c43e840d07c221d427c852310a606a45cf84c5106620f424688df0fda) (ReplayFast.packedGroup 6 0x1b3c3208398933f0af44cf8bcc9a63213c2df8bf5179a216a5fac85317ea21824a1c69f0212132c4698943106620fc0d3819d1156237c3d28a950d9e0e6430b82bd10fa2184427885b0e2e1cf43b18d1710c63404432895d10620bcc663822103c22082680c207069a27e46804b9780862e5a697c255063534b60bd8d2b80b6002a68ec69f152a210444f4ced99da227a4e4c92503e6272441f4b598d3e0e641cd8b591a390c7e2f0831f033e2cc24e4c7851391096e34f825b152a34a64208ac291b7312446d4d27913e22643d088391541096e060869f0c262a5442588450f4a20d44ad839904b60e6a67fc19f19fd32161758a808cef1fc45a38acd1909132606388670fbe212c54a86790cee1a9c354830511321e841cc839b05820ae40ce88eb076e132423448678f4a1e144334d1d83562232676cc490ef50c7e079869f18a624945ac82bb10661c5c455876313860c7c17a822098eb06043ab4acd833e2b325d5c33516af077c11045bf8d3e20cc41f88df0f4a1b3c4f583990736185c0c082c10ead152e0a288b302e9096e56784b70572067c41582c10e5623e415e8b410f4e20cc41f854b0b7e1e1412d82ef1501295e06084b714ae030425b86b7107e20e43c287d91502255400987f095df227c23086b695431a7c5678399122e0e6c35b85cd0582067c5ab48b389aa139463a47a9906a17343d446d5834620a2292c8b311a50efe1768524823f08a411a86690cd617ac31b410981660424196802d8d0e218200ac04b03ea00b400a8aa0821302cc19688610d1602cc577887f0656218c19688610212168c1168be5130e090c10a89bb0d390426059887915de21fc1958863065a218436a886f0b5a047c1df820705b224a457d824300760894005810916cf064405343bf816621f46508aef10fe21bc22185ad0a8a220434f832b10c60cb4430885b0bc22494419883911be1fdc30d86d109ea2d9c0f482150ac20edc1dd83be96cf2bec2458875021a120257dc5ad130e0fc4114824287e316b44c38bab00dd0efe04888df10fa1a7c36786d10c3213d45e583af10de1a7c43a83e108a213f452583f1077e01c411b8c5510c9047e0598aef10fe21bc2d6832b10c60cb4430830f023e0b644948243007601041128229001601bc050819709021a7203ac0751119047e0598aef10fe21bc2d688810d3e0cac431832d10c2328442d8925106620fc46f87a5023e122c00b88750da20e7427a82b317960854005822504852bbe059832d10c21a2c05986d510de2204195886310f2215c43e89030d3921462cb8aee8dab125c0594529845a0c9408380ff02060f7436a440b808623d4096810707c10cbe205890c81670cbc294884f10a21a2c059891e8df32344098812b007a03f403740b399421a7c059886f0b4a010c5cb885311a620fc3d286f90262033c3368215044e091a37cc19911a20e741158b668167218c65080b310fe168c37c88530386036c0958d1314920404115897185a2085412146f98b461a7c24488d310ea20cc46f89eb0d9e13d43068a31042a2634336800b006e2e0412540b38d3e1abc43c82fd072a328436586390baa1be44b8861719da02cc42981c301b62d8c188885b069e0af443289c7134a10a457d40b38b2e17541d988d3099620e457787d90fee156c33d854908d20314059875f0e0a207457f4ced8b2e07a45774b978386036c0984b15972e11a24b8c69f12e114a6197884f10fa14a4428c88510c514a6345885110fe3284365845d162a14a44378881008616b422188f50dde2be41f08c59041a2f041e98401054d31662d6804318b2091a294cb1510de010c65088510d3e21e443f85450b5a23d44948af907c2216c1d789250bc220cc41c88df0fee1b3c2b0860d03d214a462cc24b0546261c4688bd3820a04ba58ac3e307be247c34f8879147a216c1038b6310a6234c41988df0da213d4244847d10e92146345891f0d3e214251ec9250bc2258641c87f7136d214654a8845106a215c4698bcd10a11f0e15e8b14865f213c65086cb08ba0cbc11687c310de16940218903064a1df412480ff020610d44c38b8512c218d45c3806f08022cec2228a3c970b08b46624849845a1a7c2ea89731066237c5e986ce8f8708b419281071a251b562d18ced046200dc005432f865e213c68e886f0086328443e88611a46041c07f810310ea0f84626845111ea21fc36a86ab10ca0dfc5c2822515ee316442d46d58b26184c2a28a95108a21243fa87370f862fc417686d510b621944a38c549a4b010c43e810701fe0f8462688f510ae21fa691c325025e08a44684d2190fa347e2ca8a909a3b0f8c1ef884f1a3726d46894d1986ce05ea197c84f065e345e68b8ba710fa08b41928be501fe3314158806f10de08542d28ba08427084c101800a970f2344095813102062e1a68bcba71a252bbe1d985d515de30f2197c32f123d34560d382bb0739344e2448874974f041c610891b0cd90cbe4278ba7065e1e4247ac5ad11e91e46437887f008616b429182150816092a197c68b0d3e0bf4427831310f20cbc3c88d1311a62494429885b17eb0d8c5fa4d138ada0f8c1ef869f106620e446f87f713d61b3c4db84f50c32177c4b683fd09fa21d2688c6b510721fdc4db8878974f1a7c54a8845106a234c5e688570d16214242bc5d5174d)))) (q (q (q (ReplayFast.packedGroup 6 0xf841c7885b147a21bc02188f4871f152c109435591fa08521a0c69f109e000443f8ca1021220a426588d3033a069c419883f107222ac46f87a50fb21b3c368861b0732186427a834110ea2234518821518b208fe11f886e86831cac228897b0772292a074c84f10c203a45d3887481d303a4430423f947a34d2074c0e9109d057e2ef855a81d300042448790800308fc00180e902be21940578ab50d563144176877b0346067c3c988df12d60cdc55d86cf0da2128c67f8611000108fe1c7886081d30e3c23b83e909920e3c11f815f022e1b2c22e83951942218442980c101d2216c443879f11c222440a0c89f10c503a62738355050a03a42c6800b00b60d0416b82c900de06dc0a081768b1b05141a182ab04ce06dc1c881770a96065c02e80a308090d061aa820900b630fc144829304be18040db8c31080903a6273835512b2071c02b82d702ee05ec0a2834101d2008c41644c982be02ec1c783e910c213243ce879f11be2244182889f0cf2218c54a8c9f10f913261f489b902bd11de001886087d30e3c0af83bf865a21821c7c687047f18e423b800310c218e423b869510c618e423b86910cde057c36583951102048c43e822d13762f9410a83bf047e0e3c00582b1054a23742c68bd910f23114437859107d10efe1168c5517421694649415f909e057c34a86910d960786091887d1426218a0afc63908ee07840af84c90f3a1e7c3c988df11221a1c1df88608993057c0f08ca10a3a18e423b81090991190639e875689931324016415f83c2057c31c847719420424365839510c6213c42981c309ce00b4320885b110e1e7c4488c5703e62a42320c3550c811cf60bf8ac10d5319e418d464191e20a14239c2591a59096e17986ab175620c20f0c1e10f3e22440af810910c627f447b41e1821223dc1cc839b033a0ae416080c702be328428e863908ee042443182eb15fa227c40e872b0e1e1dec3c087850e7a1d8c3f588ab11be22846638c6303c2190436986cf0d5211cc28041e191be096c110868303ae078443c8ab90d521a0231ec3b70bae2c5212dc8ab0c26096c54a415f82be18f44f4879d0f3e1e4c46f889111ee0efe0848a8b10ca1aac17688b912fa1b4419a8337019207641df49e9821223dc31e815f19421474264c39905820ae41cd84c910c923de31c802d08ed1ca65fa885a8c7b213c0af863908ee328408488530d0e070c273835510c227a442d88e1110e02a43cf817b02ea1fd40a287290c7a21f2394c22d06fe31545c3803d00fe21bc62d824110f207a453f463d97e22a42264c75715061aac17686d114ce2b6a1dfc18511ed057e4278639021213240af879d0f3e237c44888651536345c644886082bf18e423b84c902120e641cd819d00ee328428e88650d561a1c43082ed018e0efc182887d0ef61e0c116879311be0cdc367815f02720574306863d0c862cf446e8729076e21e2541c39b073201dc63a460f88a2183a4e9c6951999126e194849a823f0c9c62440b78472047a00ac0b7002922be1938b4a8d2f1a5c4574711865a1c42338c5a513a50bfe17f8a828c1f19c4307449b989e126a63bc3511a6d31260018c488fab000c3ea4c37864e2a12608c69b1821047e116811e802b0ed400a4c098b2630da2b7c0030add2b463388ad09697000c6044693865a2d2a23ac69308e929061a88a40915f16544574bf78b262fda40dc0031035152e1a8854a989f1a6c6404c138006304a587c003161d22ce1a888b298630d546184c3f86a6313a613c041184d1dd634b8774926f0d3449b4c1786c631da583c327182d2b3e0e58a4c8f9f000c3e7475b80061d6a550c35718cd24ce210893293d30a144f444c988ee213c08484c8928700f412044c98d0e218406388e110b6250c43e84c91521250e412822d064a315407f8cb891c3221c15e879d0f3e237c448830b060a07cc33c88e110f22a544a14a8b816a1d96178830480a3003c02846cd821a01ba33bc2c1034e0e7a23bc18111010bbe51f831a84b71b4c36686790d520c6c23b8500830321fc3b28109151603040c08d2710c5060608487651516096c43e822d030225cc2ea86768303042412d869f106620fc46f87a513d61b3c1cd81810c2e0bba545c109133e216c3b2869f19421474365884f1516218c1758a0910a616fc4b98acf1486172462284b3096e082c550887d177e219458386cf10961e3c3cc8d2e960f183431e88dd073208645834bbf83860d44142825902ea06441a08c3f05152a860848ca10a3a15342308d1c9517213c084899f10b61d94650851d151625cc622820b154221941df887d045a167c5f289a317422502550ca4309661a7c4698853104a0d444f4c25906fe0e044f44a8b8d3e20cc41f85bf11be219c54a86cf10f2250e43e860d177d0bbe41f87a50f0a2a043f082ef03ee19de24b848b191d0bbe17786768ecb04244a186d5133e1b2c1ca886110b6214c10383631a72219467a886305e61d940cf81ab154222ac3c98a8b1062077c4b54aa18f3a20cc5504a8b85e61a7c455879311be257419b896b13d61b3c55d80ef151533d61888cf501a534e6084899f10c2250c36a8d309a6f0a1426a84e511661014005826700b60d0c1448191187d34d634588789a63214c1a7885b19ee319a4a1c109194214744a18d309a6720cc41f88df0f4a) (ReplayFast.packedGroup 6 0x218400186cb072a0c34419883f11be1e1436783090c1a02a40968107170a3492032c0c510c2005c00186cb072a213c186851d00ca214c0c38863110a315c4488076830f2184001830d09c2037423681c3192a04c407f8323006e00f40058c55183208040fe89331a31019600b868911021a7c0628861000621e40328863110a0bac62b8a050ef6226425d84cd1156237c3d088390eb62c1c4f586cf07362e641508187034e23aa032c84f002e031443080030d960e5418680b310ea0c4c43c886f110201944b98925188a216c15382d90b2a09e4432838106fe2094468806f104600f42248a11001600740984065909e0314430800301660f7443a831310f221bc440869f106620e446f87b50fee1b3c30681b110ca019443e82a7045a162443f8591005d06c64278017018a218400186cb072a0c34059888107020dfc468806f104600f40978323128e331468540b3936a041c52883de80cb165410f401780ca2204341801680cb005c2a88873000221fc0628861000602cc3658395109e0c3428e869f00ca169c0d881e9065e218c1758a0900ee224441a889f151625cc35b846101921cdc2a681dd0b6901de001879f0f1221141cc839b0eb601dc14c8640865f010c47a877d18b20f820d8c84f018a218400186cb072a0c34439800110fe005c032832f0b4e14740d88863008621b400580ff1a450cbe2d3803907922be2032c69f018a218400b8873000221fc00180b30d960e54427830d0a3a0cbc33d80650a9a16a443e8a8507ba3124233432f8d3e03144308873000602cc197886305d60e3c1dc8737108a1f4c4e943b985d61a7c00189ff0ef620cc577438f802e21cc000887f018a218400186cb072a213c186851d065e218c2d4869f10ea0f74228854d186e21f2197c873000221fc42783b9054d06c634f800301660bac62b8a090ef6226445588df0f421d6c36886cf05422a0a032c86f10e6000443f884f10c60a9c2b6838e802f21cc000887f018a218400186cb072a213c186801710fa168c0d886ef065e110c03286610cd22e744c384d3037623ca197c0c510c2000c3658395109e0c34439800110fe06c4377801710fa168c43c832f03e6216c2fd892d0ece112421e86230c5601bc20288d109a6142429e43559a2621ba197c0c510c2213c00186cb072a0c3443980b3000221fc0d883550ef622ac00b82a710c62c1c076875b043221f42d182c710ea2dd42c3848100ca141465e42c79a0a21ca153c52910f906c6062868e80cb1bbc311862b11a232ac2a1401790f221cc000887f018a218400186cb072a213c186856d0a8a0f9c44086ef065e218c03280430b5a110c57c892d075e216c0f98c570ef61e0445588a1160e158407685c90cc20a9c200862707a6234400b812880cb1b2c0628861109e000c439800110fe15b42a28395061a21bc1ef8d21076612245568875148a261c062886103e6216c0f781f700061b2c1ca884f061a21cc000887f016614741f4877b0f3a227c54583990736031c38280770eb21de4163806503610fa62fd80c510c2000c3658395109e0c3437788ab11be2c1c076847f09ea1b4436986ab0c1a219433383530a5e1b22197c873000221fc062886100061b2c1ca884f061a0f9c44086ef0ada0fa402185ad0886102c4968017065d0fa642783b98ada0ee443943e790f221cc000887f018a218400180b30d960e54427830d0d3e0f9c43183e9008616b447a8af907aa0ebc207856f0ef620cc62b855712e5103e2a28003155a07a40f9885b05b2091410c878d0eb50fa6062886100061b2c1ca884f061a14742a6845110ea115422982eb0d3e21e42a280b310de27fc2ca83b31a2228f43bd8aad0b9e0c1c65a43e78ada21cc000887f018a218400186cb072a213c18683e7008623d41f081071a450f9e427856d077321bc1c7c3df1a350d56377897d0616219405480c710a6070c63687ed17390d06443833191fe315a13cc69f043e290c25989730bbe2e6449282ed0a8a000c5a987bb0ec609e43f9855f066207bc0fd8af5026e298c34043318fe61dec5ca89ec84f31e4c3fe88df066a1dd430d8bc8843f0bb42a28003106620e43c987fd11be233c3fb83350eea186c22c855f03be087a017c69f000627ac367842d09fe13f430b86430582332438b83b10e4630f40fb802f08e20f9a019c0e10065031617e80c5047f1a3443941e1881e2b92062c6cb018a1a4434a81e1109d031643080c5123d03a617988ab0f26237c418896b0d9e0a842dd825b0c3a1da440940c5818a2194074886305e61a7c427886119421474084823f06621ca434588790bc2314c4928b3105760ad413c88330eae1e7c3c98ada86630bcc34f8109000220a4469819d034e20cc41f88ab0f26237c3d2883112d61b3c1cc829914f908fe0748863109e2184650834110a61ca45cb823e818b03a443180c510c104fe26a8404818b0cc44278ca10a3a04241aa856d018a214c06d834f03861a2c1888879071e216c2f08c53124a2cc415d82b510661d5c45588df0e79031634f8ca10a3a042400088290996234c0ce81a7106620fc41c88df0f4a1c743ec86cf0da20e6414d872f00ce1cac3f38749102218741fd85b90a02114441082f7147e04fc0628469001e059a1aac84f000221fc650887d0682214c06d834f03861a2c188887906aa)) (q (ReplayFast.packedGroup 6 0x114c30e854510420bd451f80bf07010426033846f10e6000443f844310f2005c1d5887d0d22151408486d510a616b41a6886505f6216c10382d906c6090c188822501a50bee084869f002e249462982b5106620fc41c879311be1e943ec89eb073609e467f84b708a6128c410833d05f6046c3808381877625521a6c381069a0c3c57d43ab87b62b8c2d0823107da0fd400583c317490e3e34e8016869b0dfc1a78381062201bc10a89f1028a0c8c05342ff85d61a7c2ea8787166220cc41f8d33033e22ac3d28785197e0bfc44f433f8172227a198c2ed0d3e000c2ea8787106634cc3c988df197e25ac36781ef1595019e033868519be005a0c3cbff030d09e634f88b507360e640cf81ab056a1cbc38787e70246140449f421f952a186c446406780ce21bc10f8870830f0a141a8817b0a9634aa091c5e50ba61f0208cc695065606b434f82eb11c6061c59888d7162e1e740fb85df0b9e02b43f14067802e21bc6538879110221bc00b806710ca048c43982790232097a197c69f0f1222ac3c58795106a1e744238337173225cc52189b913d6128c26741198d3e000c0d882ed02960e6c562839903560c7c2ea8119057225cc0fb81ef16c220fa18fc88d05360a5c5fd86ce84f3005c0918873065a097e34688608247087c4374077800221fc00b86cb065a04244308691024621f4528822d0b4609e4085897080cf147444088790d3e21bc00b825f10c60cac34a806710c2126c175807710e9019e431851d110221e4033823f0303216c1a6820710c61a5400b832b11021b2c1ca81810daa0b64429828503c231dc0058c1700b61daa033c695002e0cac34f89250ae2267c6298833033e06ac15a88df00ce1cbc4f586cf10221f9c197831f0c3a0fec280432f947a08fa12fc879110221bc00b825f10c203a4429821f10e613840a5885b05e30d44142896906fe06dc5ff817a82970cb449281f318a620fc15a814b0f4a067c47142a79132175464c411f850a0d4416c838106fe01bc22480570fde05dc0a2800a81d3047c07442a183e600ba13cca51045a168c08586cd042a2e8212fc86f047e087e24b801683c322cc2c641b183620cb40d180b9154906c6176832d00061a7c3ce879f0f26237c4488835066e27ac45c89731246061425180ad03c1069e34a8990830f0cb419889b082c70cb40d180b91751052e49282bb107e1c5c3c28692823f07bc0fb81f3065a068c05c839b0f3e224441a830512e62e645a982f103f504662ea859712e627ec65f40b3865a000c05940e9865a068c05c893107350316499846c816713e446b407780ca227c62b88c9015a02f40f7870500ee047c3ce839b033e04645ac40778baa317459882b915990196001877b1122237c57089d2805f17845c54017802e1a1400b868900ee0314430802f10fe01940f4884f10f207cc42d80430b5a249a03bc0170d12220434f80c510c200bc032884f00061b2c1ca830d002e117428e8879029621940598863110a01dc45588df01d225744f5847501da13d4240887480ef0bb40f781f70d3e000c3bd879d106622e41cd89730d6e154c0b180770196025e04b87368167052c432887910de2204017887f109e031443086cb072a005c18980b3030e0a9c43a88530b2a09e20a5c02f10fe0314430806510f207cc42d801700061b2c1ca884f061a06c40a5887d16e229e4427802f10fe168c0628863110a220434f886100ca07a400186cb072a0c3461b88db07ba1e744198ced073625cc35b85c902c62efc429414b818a213c43080030d960e54186801700ca07a443c81f310b600bc43f82d90362218c44288810296001c13181a7043e12cc53c8a4304d620cc10c88ab0eb5087e062888511021a7c4308003002e11b4054889f19da1dec23a8874834f24cc1e8841f0519052e062886100061b2c1ca884f061a220400b806510f207cc42d802f10fe15b434f814b0966134426e8a43080a20cc2f68267144e171a0a5c84f002e03441ef80c510c2000c3658395061a01940f4887903e6216c017887f05b206c42368933034e002c1e8814b07fe10f420f8293051a0cfc12f880311a22e8a0d3c017109e0344062886100061b2c1ca830d08da218c442802f10fe01940f9885b05b222040f4803707960a84144828d06a2087c42981a704890a86002826704be101446887e9132e0454094421f8b92195c32c8b310332150a0d3c21904661d6c45782950f12069c0ce8891075506c641280d106fe234437c8d0881a30344400402f802e1a14017863900ca07a442780c510c2000c3658395061a005c28e888100861a2443c8c4510ae25cc43e81b10b4a1df4431402f802e1a2400b8685018a218443c886f0b2e18e442780030d960e54186851d110231144b988331072237c3da87f70362218c059802f10e906c641f87850f4a000c4428a970b7d019600b8685018a218400186cb072a213c186851d11021a7c0328863110a0bac62b8a050ef6226444888ab11be1e8441c80770eb61b3c1cd8973034e06745a984cd0542202a032c0170d12213c0328043018a218444080030d960e541868879043e219417681b112e62494622885b11ea0b644458b3707c1087e4278043018a218400186cb072a0c3400b838106fe23440378823025e201c0838d25109221fa0d8c84f00ca010c440869f018a) (ReplayFast.packedGroup 6 0x7e43cf8891190a02bc1e5886283f3306c43b414b8296034c0fc850b052e0bbc28582f110c21204085888119ca285c1c48383064621fc43e863310ca1714057878111422fc465d42f19522220214bc50b10c2218c5038b0e83f3052c64e850b0dd22b5c4408cab071e324a0a5cc9d03f21abc069886105f60eac0a541f9993a034c2858b6f0c5a1204076819310c203040fc81a30996206c037886300e20e0c43286a5015e0bb43bd878311321e4c3a987a110720cdc19a816903360e5c35c8139052e16dc20888ea83f31ba456b885306fe04fc50b40d38d0e220464e850b01a6043e177887c81a7043c43f82f10d161a1c622887905fa15142c98bb90ab607a41dd84650d7620fc3d2839b0732068c15e82b910a6216c56683630eba0c440fc81d501a50bc63fd87f70f4a20e4198410f993a043c2858a17036f125c24083c310dd04fe0db82f1027e22c2087cc9d0d0e2204285810f05df25fc649410f821e142c345868710f23114431887d10fe164c34c8545090203b41fd839b0732245c0cf8cff065620cc41c88ab0fee0bbc1dd855a87f71e743cf88ab106a0c6c33c8786821f32745b7862d022e1a2c374850b08ba125c240886f0326110c2d6898700de043c3358041000a2f0457c42ff85fe0e6a1f4c1d906690f9e22389828757068c44083ab0d4a0f2e1c1886487932454041824887870c8c4f843b982d2104435c432f887a18a42d184190cc2245419743ab8a4a0e6a16fc1f31365076e0c5838c82131a94084414b90a621fc24580c110ea142c5e581db0f3e224441a87e1015e052c43287a9001a07c43db885a83b70e6c1cc8887033e0ae442d82df159a22643498a8b150202bc0ed870510ca00343db438f8dd229721c0c6df11290dfe1bf8c9c85f721844318381161e226407887a105f50dfe430886306fe2c3c43a80ed120d0e064308c8510c50bee430886310fe321448b82fa86ff21846278862869f1514608434d8bea169c330433d916e1ad2198c39b0732067c195432f884614fa195c14b023e2d0218fc85b057a30ea180c4bf02c90bfe4ad879e85f7226416fc839023e0cb43d0883905bd0be6202840711d50bd62ff885a85e306dc27288b085bf17340a588eb16822b4a13cc0011105087e4c38a388363131c0d841e18656218a0d8c5e50d7506061a788528297131c5a7411f8d46343208cc2f904a225aa010c421004104261768b0b117103a605980bf819207c418540b38e0a1fc40f5830280ef16b4021892880cf0c6418d821d04362732032c1f30681005e33e856080030194000845d17f10006032868310e6000443f806500ce005c03b886306561a5465086ef088602fc42984e70d0e21840598c4f18ae21d444c87a10a8614e40cc8505072e2e7407440bf800221fc03388630d2a328422180650dde005c1958159034602ec05f886101660bac62b83010ef622ac18c821908861bbc08b839501d22e744f884d3125501de439800110fe019403380170d960e5403b80bf10c2000c5da86ef088602cc3f088990f42042442984e70a8614e40cc839701d22e74282869c8213005c43980bf10c201dc00183950d9601945da800110fe019c377844301661f8444c87a10f0222843c18715018221e40d18397030221d41d5887d0212048407684430dde03a44c48b9c8213151401580e90b9216b450140e98566260a05fc68700c902ce430887903e6216c2d6892c80cb0194344801701d221dc0d6806508ba220443c80bf10c20efc00181190296218c42d80b311c633ac46b88750362214c27a8865050a2f2c240837f00160c8c52986cc81d303a4344806481d31474032845d1102019c00b86cb072a21e405f886100060cb40a5885b01d2218c175816305fe214c084886503620cbc4718399158a318c0d58c1c82130a141a88bff13b20f1c0f0800a81d3005c43c8881017e21840a5885b065a000c032869f01d2214c084886503620bb44718399158a06ac18f8017065a06c41cc88e302960ae467f88f90661042627082f0817f1a34032c881017e21cc00b810910c60cac08f88610182313c44f806510e9047e34580be8213000400b8077043e219434588610182047c084421f802e01dc36a8853000221fc3458861023e216c10585f705bd047e00b80c1023e1e7c448883512b630cc5af84b7098e1eea08fc0170d3e122c00188e3073209e40cf81ab056a295c38b40bf90e602fc64e8016817f21e44398881002e02fc430832d0182060443a811f10c6019444f411f830221d400b80c113920cb4000887f00ce1a7c481887d0daa214c17a88e30732047c0cf81ab10ca29ac10f42f5802e0304196800300021e7c63c8b34823f216c00b832d0d3e238c1cc8199033e06ac08f821f096630a20c0c48b002d042655a81b111720bb40cf81ab07321dec4468793052e25aa05fc873000221fc033844310f2220400b838f08de0424431832b0daa214c05f885b0302081c1b18865135a0bd443e83db16ee265c20242f585e6000443f885b05b2019c2d6801706561b5434a869f0a8a0bd43ce879f125e22ac3c9883515be12dc2638ad917590bd6179801706561a7c1cc839b158a06ac10f888d10960a5c3cc8334817f1a5400b832b00021a7c2b8892518a60ad40cf81ab19fe20cc41f88390e1e237c3d287d910261b3c13c83fb096e))) (q (q (ReplayFast.packedGroup 6 0x7a40f9885504950f0e48c8308873f2c2435c438f8bba1aea1c0c7ab0f910d46223866884e309c40f34331866e0614368432f85820ae43ab431f96a60e641cd819d16810c7617688c8862f02cc42742ff93e2285a17dc335053e1b3a0fcc5a3170507762ea8bdb133a301a0e3c3ff080618220d6c2eb141106ae1128af6834716a467c419f845632ca0c3c7f90ac5058e07181308247083c2d4824a823717d4335410f8ae6191a086ca07103502ce09180b281a7180466b40b3816609d4440810d066221840698877035a07e2069c8810166034c1988861015e21cc365851d1876043c0cc81a3033e214c0c3886502360c5a087c88101660bec086c88101a602cc431810d015e21cc36581990346067c0d6885310ee30ec087818710ca1a94179868d10c20c5c3e780bd015a1e244488795106a315c19b83351246076424f8702821b218c44080d3015e21cc0598275072a0cc4430810d11c606dc457816310ca1e7c076810f0432214c44886fb06a20a145ff8c5705b2253c0f482430016195c63540d38246034c0578873016622041988861038e21fc17f81990346067c0d581ad10a621dc270818714de219443a86a505da0c5c05481dd066e04cc0b98057142d077618b80bd05da1a9400187970f2622643ce883312fa0e6435a82b910562d1c22b81dd0f7d0c5e17686a51172074c3bd88990f261e8441c8337073231f435a42ff8166034c44082fb86620bec43041c7910202cc069833110c2071c0d182fb84ea07e608683ca838f02cc069833110c202bc439827510a60e0c43281c710ee06b408641c789c20b6450b81c7089222c451b86df0a0e1104202410d85da1a941cd879d0f3e1e4c4488835066a0cdc45c897d12461ad40ec85b7012a127c05e81fa81a7048c431810d10ea034c198886111020bac43f80f3015e21cc05981b70332068c0cf81ad10a621dc0c3894510ca1e2445586a50f2a20d43ce8c7f0d69034e431810d0662034c430418789c20a140c340d385d602cc16c887519c2034c0f48c570ef622ac4e140d38b5a0bac079869b015e21cc1218219063a1e24448889f0172214c06985ad088613840fc410d9102218c059833110c20bec43c810d10ee0bfc43f8c45093221bc18b81ad05d606dc4578c1b01da08643cf8481112214544c78ba11282090a18bc1ad05d616442d28cbf10fa07dc0f781b7115e306c10e87a3139a1f144bb42ff821a21dc0d682eb01660b6418f8899060607a418b82fe863f043443b81ad07010c5e2d68243043222ba17fcca9021b02bc439810f0a1606dc0b181991692214a059c1230165034e24788768167043443a80d310a6068c42d80af10e61b2c44082ff0d1a21842478c3b063e02ca17fc881021a034c42981a310b602bc43983c30d1a218417f887f057a02ce2ee839f0e221e7c0f88891106a02cc3e842ff815e0bfc439430b845a32c217fc85301721a2450b887905ca17840f9830b0f02228417f8c27062e0f8217fc86f07ba2ef443e85a311b1043606983c3024602bc43988530346216c440810d057a17741cf879f112220d4346886101722e22086c10d1102214c0d180af10e61b2c61d84c505fd074e49188bd1171043644088530346216c1ca8117065e0af42ee839f0f3e20d435d84b3098a21dc2858539090214f4086808b03a50cbe4298881015e21fc1978877098a21cc0d182ff8d1a218405c82fe865f11bc4398af3071e0cbc1ef43fb8402090a1e1c0d310b6218c42982fb10f20cc4430814b07861dec43b88ab021e1f3a197c6290a16159456b832f08090e3e285838f15ae29e21e1c0b9113e22643d086fe87570e6c3ce879f115620d45ef86a90d690dfe580883681a702bc439868501a60bec1bf887887031e84471437f90b62204198886103e617841c188650d4a25bc4be42bb8f761a8c5a640b38fe202ca069c12301a5052e0f98c56824702bc5fc40b3860a02b405940f183ae1bf2069c0d3035a216c43188810662218400182eb02460aec15a871f06360e6c078879f1122052a091c1ad16ba1e7c4488835139e227c5af81eb03e202b43828893169a1a8c091889b098223a2198c0af047d0cae2f082ef83e62ef20a5c9cf03d60bba069c86310ee220442d80d310ca0bcc08789a710fe052c18d89c30d3221d4660887c82971a943c488ab0f2a20d43ce88c281a702bc4318877021e216c43986cb0d1a2184069814b18750bee057887081a702bc43988770d1a2184087888110b6034c0a5887e85df273c0f88b468297052c44340d390ee02bc439868d10c20bac17780d30702252a177c5ad0b4616a4437887d10f217840f988c911462ef214bc2bd0f8621ec32441f992c62d120dbc39b029722b43e7410f81da03cc4838874821707dc5bc40af8002220c64e848b0a3a02bc1df814b10fe1a2c196813f0d5e31140f08d35000221d450b850b00e2042c1c188650d4a1e1c24b8839107621bc3fb87c5120601042408bcb10fa0c8c2a28593128e156c42d831f076e2bfc3e1864d0872067c30a87c68217142c05781e1077e0e2450b814b10fe0cb409f8d350dc20e0c43286a50f0e20ec3e2810f0c1a21fc2b685930c6612043e185c502160c8c65d414b815e32740f0848b142e21d428581b6827f247c43040af815e1a72069c6e915ae1b84316813f129502be06988610296) (ReplayFast.packedGroup 6 0x143c166462381da188a3c8c5070f2123860de850d0a8115be172856e91bb16b44b1406780e2019a46dc9d703a214a223ac79308e9236609b81391135235e1ee85848ab3081c11680530ab123562e686f880fb0a4c145807d1269234e1ff84030c050b36166866691a306f40e8806e919b141429c48c988860fd2463c4490a811cf6076873d0901228e451832a918b112433348bf8d4a22fa421c5ad1085230e0208244916f19ac36d8664916b261c33448b3870e297a43ec4c5140921de1a382db03a20dc2412c4430b420f6c3f3887d0a860fd450f8ba48fcf1bd40e881bd10491ec61ed847d0b4221da055c137015605923d5c7b10fcd113e308844e877b0ef43d587ba9163311c43948ad887a150a452c2cf045a26ec1ee48498de6212244ac497109d224e22283ee911b142c23e4105820a2862445c44503a2150243ec3db07d921ee22183ec847719a411d858890ef110c28283db0c820f041f6486d844e091a42bc53d011614e242ac50b15ad212627186c89087110c335482d844e1fc220ac3f507e61054202482b8a161b82414c5390a8606340e8882580de260430d86689047073c2a1458d8d2a1632033c69900cd1426352850885f71aac17d43318d560cc20dbc327036d019619380648213000c084481d864e27f216fc5d905bd087e034821e8fdb16b43f6475983961d62208c6950821152e34a854a90170ca44a2434d88760d32403c329190920062d48a468def1bc4400451d8a3a1bda278c51d09e113be28e84ee8df7147437d444d8a3a1132225c51d0895146628e85188a2f147428b45418a8221da29dc53b10ed14fe29f88768a7b14f443b45398a7221da2a1c54310ed07360e6887683a3074443b41bb837621da0dec1bd10ed1416282887689ab135443b44d389a621da29bc53710ed13462688876839f073c43b45338a6621da29ac53510ed10fe21f88768893112443b4445888a21da221c44310ed14c629888768a5f14bc43b450d8a1a21da287c50f10ed141e28388768a17142c43b443d887a21da26ec4dd10ed1396272887689c7138c43b46e98dd221da270c4e110ed070e0e1887689cf139c43b46f58dea21da377c6ef10ed1b9637288768ddb1bb443b41c9839221da379c6f310ed200e308899890031b8c13c47f187b6162a3f6c2e313c909e613c88688bcf15c42f34269868e09a23f5c657119916fe41785be89ff0ecc234867b09fd1fa6105828a8fc30f6c59547d384361c0a0ebc2ed0d4a000c49181d3140a20cc455879311be075a2acc2d904850cf62ac861e82fb1a944d08509067a05f419747c98b5a28023e3c74305191f0e18283030162042a2f7c2670bde0a423e0c1ff044e014c4624409844e07e21c0c409077a0e0421c47b7844e13e2205c2f308151ed60e58a0e8f532b3c4eb403f8b4a00fa3d1c545181e2ef220ec22d13e2275a20bc41d082e0fda0ecc1d90ebd12ee1ed84ba8f231734370478d87aa15d23bec6110b8d1de602986f105c617ac308866288eb046423a476b9062257411080ef158d15fe2bf83df13691d9e01281308da708b427c403f93ae00fc369476585d628745f0475d845601ba134c2db08ee06e4165422384d2088a3acc2e11421054e0048263050a054a090c02b02411d262d6844716d11cf627a86d68b4f0d14432456d8ada169a2b7c56d0add1cbe4f1887c833f067c43e4441888221f227cc4f910f907e60fc887c8e532e0c43e430b861621f20d3c1a710f91c8e680887c8e3f263443e42cf859e21f2339c67310f91c4662d887c8b3b167443e46f98ece21f236accd910f908c6118887c8ce319c443e46d3954621f2366ca5110f91aa6662887c8d2732dc43e468196e221f2337c95110f919864fc887c8c17182c43e464393a221f2320cb7710f918de5ba887c8c6727cc43e4631945e21f2317ca3b10f918ae46c887c8c53268c43e462391ce21f2117c22f10f908ae115887c8b07160c43e4227844e21f21edc3db10f9186e315887c8c2f18c443e46158c5e21f2308c62310f908b6116887c8b3f167c43e45a58b4a21f22d0c5a110f917fe2b688c68ba715b431942338ada08ca2c7c58f10f916262c4887c8b0f161c43e458b8b1621f22c2c58510f91736314887c87c315b41f045af8ada16ba1efc56d07bd16fe445887c8b37166c43e444f8bd2198220dc41b089d16e63fc87868b6f0d2c23b82e106e116d63528c708b4f0ac431b45a380862a4c50a458d8d56075a008c6ab002115ce01e8a168ae3042c3dd42db85b60eb2173c3ad05ce0dc22b7c44700d616b43348bb307cd159601b8bc487f708941fd454d8d4612d4359454b8d561b4204fc137013d058e02181628a532e441d64525844a250c50b404f81fe013c50b4509866e235435a44ff8baa165c2ad44fd815a1d9227cc0430b4a091a0d8cb5f0362047c3dd430d800611f44cb85110619133e2d58ce68993000c17686ab119d12ee0808482893713141c74477875a072c1b844758d560cdc4b58135026e210a238c1cb0759119e3fa87370abe057a232cc41108a20d45cf415f88b2115c57a8be702bd004617d801112d60cdc36785bb03b202544f341d785f600444ae883112d61b3c04981d714ed0f061e084048883078c662442d8166220a210ccbf114a19f44ea44118d561b3a207c2ab0b8d102e35288ce8797)) (q (ReplayFast.packedGroup 6 0x4441812508de01541c482c9009e08b427c8c6f07ba09c4005404f807e21a404480011106285c092804f001603fc2438944809f013c43c8125011200fc43480011106089429185ab1a09013e092846f07c2216c01f88690592219404480011106285c01e855100b2040c430804f0a4a02341f783af0b7204fa027c2c9007e21a40008883001619b402783110d0e0da2164c03f10d20004123c3831105040e1d080a9018e262c4294089807e21a40008883142e00f41c4885b024a11bc4398103048e0904637838312ea0224005886504e20b2450d8c4d0d1a02a41d08860859300fc434800111060e241c1812508de285c01e824712ea09c431c87ee84e31b541384103807e21a40008883142e00f4112800b0882103202ac03f10d200044418055142d0166437863910f216bc2ec8b650d2d0156092846f00aa0f744378b8d039a015443780370262049400384890881015601b803f10d20004441812508de1b4c1f08055142e07343b3889280ab00fc43480011106285c092846f0da60f8401b8ccb00670f1c5a18032805315cc1ba8059001600dc10482c9020624c416b80d1078e0624014805500dd0b5e665812480b30164092846f007e21a4000888318de08b41f08375142e30d40e64059807e21a400088830706285c1ba808b024a11bc637822d07c20b5c01e83ef07ea30e41e9823900b10dd62b9803f10d20004441837501fe26bc50b4573807e21a400088830ae6168a1bac00b06ea002c081c86f024a11bc1ee8037171a040a1bac03704120b24683812508de082436983e1006e20bc1ba80331995168e0048225106d0b1e28384d30a7d06ae39485cd0b420f742c74103820607340dd806f0592082411481ab18de002a081c2c7025e03fc081806f0356325c16442c780d206ac16b81250262168c105824b0b56034416345a3928a03fc03481ab0b4608b465c45a3928a03fc03481ab00160dd616b8bd700aa15fc047416d839a00f4047813106ea05b42a1457f888a168a2b4c0431191148e1008ba1142d009e3a4802707e10ce609c813511d50cce33e8675066d062e19986790671049643a89b510ea1f1c083891b001628c44a58c21024a148c4d4822d0afe244c04581bf00e202a410c818b122a06644a7893500020f7c43088731106214c1c186dd0dbe12fc432856910f21c9c2c8859316d91c9e2a282ed00060f7c1ea857b100a1ffc3c2871d0fae1fd418481e903e607bc0fb8afb0e4e18f443f47c790ea26d44a5891510ea308409280230496164406f800d135208b42bf8107122606fc03880a90432062c0cc894f126a0f541ef8afb178e000443c886110e6220c429887f0a8a000c1c184bf0af6219440287ff05da0e843e3494b90ea041c0978043007a26a4114822d129601ba4a7c875020e26a4114822d128a244c0378a211297065c1ef896c928b00f40e6812e8f8f1e1438e87d70fea0c2431e87c6926b00fc43447c783de1c9a2b4c5ab049615a41fb441f8a46085a1e9c005171e0f4a02cc401083e01643e345b98b2615142ea86a50b72156a41bca1717ca294c0d5800a902f20dc40b8bf08c570f74315482f978e02345e842c985922b9a3f7c6890b5d1b3601b8bd487f708941fd8be5130d16fe22485428b4711242d74425803e1fba1d0c2ed137d0dd621285428363073c098403f8b7e21bc36681c103621b341d0882f042a218421a8879007e15142df886f0b4621d4439845106ea09640f181fd0fda216c43f8bf10fe60de41b6888309922192366c3a1105e0854430843510f200fc2a285bf10de168c43a81e910a60db443286cd10e6114406389ed0ef61324447c37911051b361d0882f042a2184176843510f216fc437803f08ba0dd4054844103c607f43f6885b137e21fa1bac3750d9920be2df886f01fe0dd43a88a208b7f20bc54985be8f53123443a45bf93ae16fc01f83e307be2e322dfc1311552040c50c80ff064609242df88f90dea11244a3854302de10922dfc3a100462aa407f83e3007e002c10085ae87432a4c44783230b7e2a4c29483a1126916fe2df8229044a1d4436687a910ea252c4a286ec9297220c2df8219044a08a436687510f5221d401f83e112961bd4379844104b2220443f8853099612245db886f187221e24a5c5bf044a08a436687510f5221d44a2c48708811ea6083888e8d9b1d443da8995025516fe1d389348a371bd443f444181a221ca01fc22d172224d4417803f0f52085201fc9d7039601a403586cd03d22e442df836d045a26a41bc8945088218d4201851b007e1a1409880a910d721844328881188a1f3201fc03f0d1e21ac4a586c711f9252e43586f30a792516116832501fe275c0e5893f0015250e437894190ea1224439493f804604c249ac82f048124c60e681bb00dd06c606e8a1a81d320d407481b0925f1b8442b853d142e252c15881da925707342228540924f11142a14919819a252c1c28387037e2902483c4430a85240e16980530456090a47fc227001523f637988da91f31bd446d48f781522f8215dc4210b9e22443fa883506062dec59182ba91eb1bd447748f3811e19ac213806291e3000c4ee48e98bc21aea151c2a3046518ee37a8ae8885310a431d8b2e91cf16b422183f68f53033c07f87a881d32a2c07447118432161a366c6cd01fe1c42471c62515ae) (ReplayFast.packedGroup 6 0x1c42b7886f002a0bc2056c35f0bf62acc1bc89d700fa022c05b407b8e660de44278c9313ae218406082cf10f216ac5e388830d560bb443f8071008230040f4820b10b60b5418488fd03a211143bd8361011e1e4c4298063066e25ac1ff8401027204d4127825305f1016604280ff009e0064427811110c202b443988b106da219402c8281059e21e403d886f0b5602f203dc0ad00f50b5601a8d2915350b3e43f88610742216c1af849511f90a061b6886505da275c14086f713e221e443785450b2a0ecc164885b07862acc1af85fb03d201f202ccc9306da275c0388379017a27c402085910b5621fc1208c4503d20162164c1f3078502b60568c8a85031bdc2d485f3193619aa00ac0b905da15140f985950612005423a877a815b0444430808501fe013c00c80ad10b6275c1bc836d10ca0bb4164828103a2063c2a18c9b010e23ec2bf418f86f2220c34f836d10ca1abc1d286f510fe063c42588450f3220d419a86b5049a17243f48c448503216c3578281098a214c1ae8aa7038a015c28e817b01aa2ffc5fe81fd0fd50a06441886505da1a7c140885a85930db443282ed06f2220c34f885b13ae12cc1648281924620cc3c988df066a2a74126828110e90b26259837911061a7c1b6886513ae000c26e84d1080a248c41988df031e1b3c43f860d0dea112451a428193762522056c0ad188508c637a823084e324f42da42318b521124334866b0b8215b20c7c3791536220a056c86108ba000c42785450bc2063c1b6886505da1a9411887f30ff61fdc3c988cf0f0a20e461786b9015a127439a8c8304a20cd2118c86103e61514177855d10de164405e418f831e213a116c6ed0dea220c2d9887e831f11bc1f0886103e6154413a86af091e1244437818f10fe16cc447418f8dea16b422188430cd20fb40e385c10781044611f8111042a26ec43a8019024f122c427412391020d6c47e4111810a03fc00c884f04821a34439849713ae01044374103831e12c207fcb91010b0064042884e809f0064427804f010b21a4041c0af0066097c439404f805218e400c804f01fe21bc04180850c0a1a1403d40ff845a169405ec37713ae28644f74085803200a403d868d009e216c1f1808310f2213c43081f306da21941bc888313ae01c443c85970bb2218400182ed00b202f4042877a817b2184176831d061200d405c8cc311f90216355879311be0cd419b82fb06621b3c368824d04a604cc30684f50946276c2e382f880b321e4430886505da000c4418639110201644b9886b0a9220cc05e80ad0f26237c38282fb06621c5a041c22d0b3e22944eb8435174101ee00c8cad109d013e4eb8639009e1694437859f05aa08b4427806b14a60c941bc80ff1376002c4a381fd04ca020c03d808703ce18d42c7847b02060a0404286bd0c061474211853a82070a4c1d284990a8103fe02785a519c2213a02cc8790c722204622855d00ab1fe444b404f85aa08b45fe82491376275c02083dd0b1500a61168019109e21fc02980290ab20b64430803310d210745fe89bb0c5500a643f8053045a00a45f28987048608544dd804f10d20004441830b05fe0f72027c053083a18aa014c87f00a608b400c884f10c200cc434841d05c621bc1218bd9009e1264014404f82220f74167821680670004196842c8053014c11682e30dea23e44dd8bd90746002c19289d70462326c23d8540803300cc43f8019045a014c07f4019805200fc4348033059221fc0008883024a11bc1f08055009e21bc02185ad01fe08a402c838b0b5a261c1f8806f0032243202cc03310fe013c43785ad01fe08a401482c9024a11bc1f08055007e21a4000888307162bec346898700de08342238749178222da027c02900660164027812480b321fc01f88690002220c61d805881ff00fc43480011106230450b40898b5a15a202cca1705ca11240b6405580b2015402c8229126216a41fd803f10d200044418a17007a0b9422483230aca22dc04781270bea018a02cc5a907f631bc21a800b006e335202ac5a907f6219401f88690002220c50b803d05ca0c8c091824b10c207a40938853025e04b404580a9088222dc25f85c90be63094440404f88de0f845c64019888e0062019c03f10d2000444183830052216c01f8869009e00044418a17007a00cc00480ff024e015443c894510a60af40d4839d0f3e20d424d86831101015600480050aa2107a019c03f10d200044418a17007a00a442d8865009e085421a886110f201540058023026200fc43480011106285c01e82bd024a11bc0cc81cd006608b41e485a5073a0dfc4374033837e214c0e683e10742205c063886f006621ca02ac85b086a21e42ec803f10d221840008883142e00f443281e9057a01545dc83a10ff602a43d2873a80ab00fc43480011106089442d843510f21764432886105da285c01e806903d20af4092846f0d52183402a85a504920f2403f805911020d9c35287cd0a12244405481611726214a02cc03f10d200044418225024a11bc50b843510c21aa430686db0c2a1b7c02a85a50792326c42d88790bb2219417681e9057a0164668853f0112287418440898f0222643e287a10c9614ac1ce40598d0a28a450d405590b621e42ec886910ca0af4437859700b2015444040598d4a239202ac6851285013e014803f10d2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1be637a83f68def093414546cd856224c201ac03508e70bac2904259850a09644fa847288d7184447a411b887a046a1ddc6f509a2141429e88d108fa0f7c319401783e617843ef87db0f0a228400b8be085cf0dc40e882e6845b2fa460f822c81f303e418d43778b8e0984037433d87ae0bac2a280030d9607cc0a58aad0ef60ed445587fd06ee0c6c2ba821b043a03dc19e43a5874a0922139c00704e60a32013c06907ce1d240138bc0804b11ac0128b28864b0eec192407f8b1a01fc148420b8416216a1fdc3fb10b509d6366885a82db09d40b646dd9166216a166c2cd10b51b6e48c885a86d30da442d46d591aa216a03ec07d10b517be2f7885a84d309a442d46d3956e216a0a9c15310b51af652f885a8c6318c442d46738ce6216a330c66110b51a06340885a8d2f1be442d42db85b6216a305c60b10b5071e13a81c684cb099442d41a38346216a33ecc6710b5034e069885a8cf3200442d464d981a216a325cd0f10b501de03b885a88e711cc42d42138426216a31dcb6310b50a16142885a8c5f2a8442d462b98d2216a0a8c27502a10816102885a85970b2c42d4609951a216a303c80910b518164d5885a8c07257c42d4601925a216a2fec92910b517ee480885a8bef09d4486405780ae216a130c26110b5018e13a806284cf099c42d45f584ea181a143c28710b517c62f8885a8bdb09d4304405b80b6216a131c26310b50d961b2885a80c309d403042e984ea0ba2137c27504dd09b613a826c85230a4442d428d851a216a147c28f10b5017602e885a8ba7180442d421784ea085a145c28b10b50a4e149885a86d709d41b545b38bda216a2d1c5fd10b5163e2fd885a85070a0c42d435386a6216a104c20910b507f60fe885a8407080c42d4207840e216a1aec35d10b50d8e1b1885a86af0d5c42d458d926e216a033c06706e115fe15885d28ae71c8c42d456d81720ca440d4569816a29622acc75514e514ee03681b9149114a60f781f713cd14961208243008616ba144c28910b5148e25d83db0b4a026c4c2800a89f31a9c3de4115822a01a41b840a1825e028409844f7839e129631d885a893b0bcc46744998002213223ac5050a79117e33d845f08aa114c2b883c288cf110c2d087e6885b17ac31285c715ae0aac287806f130e2312164c2ed0591109638081a0883f17dc42d429b8c9a0a6c323438b88860e2a20ec50b125d082e2d5820b140110361fb83f9895615021e9c3d307f10fee4fb800a87f325f40eb84b507910fde221882287e71a7c2f086b887e3134c1f7c4e308090f4e175887c8793226441c877b0f2622ac175869f1246225c4ae84c104a90f1e3bf897c878b082c42d43a5927208ca1cfc4430dd214e21c5c9310a810e26179896a870721dc42d437f949e216a1bcc4bd0d650dde34c88ab0ffa312c2bd43758baa283216ec2dd10b50d1e1a3885a86d317b44714367922e0b3c3ce435f87ea242c1f9808b0ecd0cb61af885a864b15141d983b70c1d0c8e44c8839112d0c2e27b8b1c834306840d7872a805300a443142ff8d560cdc08c88d885f30bf417bcbed109d0bc600a886285df07cc2b141a78d56069a16cc22b13c9057e33d815e85af1ba442a42d58b4a190a167c7fd1156222410e8c4a815b010c05642818de61b22138c03d06e1006e1e8801b026108e62c6897c845b1a8435187ba84530bdc632422585ee317a0dac0530cd100464be80111171048e37a884281ff1ba4317409b8b4a20b202cc09b01e6116a027c04f066e127c252839e809f1e5c3c987bf1066127435c4015809e03fc04280590452005410f8883036a234411281e9040e08dc11c820f041a21e4091822d0b6614a443f89d706b211244794225810a01640da821f1106005410c804f0032213c3438881044a2194138868b11f221e403d887e84e31a1c44089d700d2220c346887306ae0d6442d885315ba20e43fb827110f2300c649427180f6178443f89b715f621ba118cc8d109d06d60da8014844b0db4042421f86f202120dac019031f213c088c68d191902f63468cda802b02141bc8014815b16ac12540158032013c07f808500b202b44278015017a044443789d7093208c2088c5a9002a21cc1e289d70082111c1fb40bd90e6218443c80bd1916220c4398229022221bc1ef8beb04321bd4468832313ae0db4038844910ca063c42980b9036a120c43a41b585da165434f854500061dd440287ff0f0a1e6439b89ed066e25ac22b845903de042c09a825707f2119a0c7c4e10a8504464eb83a50add02f64308879110621cc112822911f21a1444080bd17d6044442980b9034a2e7c41f871d1212011c4eb83a9088e087a088c1b506ee275c57d8041088e10944658216817b220c47c869f0a8a000c1b68b130646275c432885308ca15bc1768b9f098a21d41ef88331042237c56840ad8032013c07f808500b2086400a8c91110621fc03d887110f101ee5d88b5a802b218410c884f01820054440807b10fe0de44418495015a125c437836d10ca02f41ae885b0bba0e843e6887903d2300a05ec88110a60dac2658bb710f2082c60140ad91b60db443282ed04e2063c42d407b86f2213c03d84950de901ee42789d70ade324a00ac861109e01ec1bc86f7015a005442d40b790f215141d982c8802b220c37b836d10ca334c42986af13ae) (ReplayFast.packedGroup 6 0x1dc43f86871102002400683631a06214c43282f31a6a1a942ea85b917b61e1c2848013106604dc3c983e90ebd003600680cf0cf9003634388810da61a34439801910c6002434c807710fe084c005863b062207543458853015234d462284cb0b26151435d883310721ff43ec87f70c7a2ee427f855b0026183c205886504c6054c0068343029e234c5cd83910dba1632006c15314d2234c2c64009801219b431786af001219b403b801910c61f5c441868d0d1621cc622864b040e15cc429886505e60034284800b0266029c08080fd10ea067c35e806f091200f443785a50495003600c88630d4a003403b80090cda21fc17e8add10661e4c4a68335026e01fc4378d3503b2214203fc0370b4a09d40c486bc8013080c31d88530d0e220403b800910ca1a9400c886305e61a343458873188a132c35c88330f260cd412683608013080c34380070012340c345826307f608bc0a98343029e234c03f806e80ef0da4071887303f221a427b849300ee21ba0fcc1f906d2038c4398001110601dc1a2840886d307e4101831106ae1a343eb886910e6220c03b8369081107e603b866d03f218bc43441f98002220c3368b730d1a21cc1b481f90e5e014c11583dd0bfa09d401e800b00de04045b343698002220c1a2c86f07be124c20e417b82f6214a19ec69b05e61efa191c61b055a162218bc6f510490b9e418880f13f90b5e19188b8850b1bd4394427989b6214a12ec4d910a509661a282e684730bac11c88b88387184434b40b38d5e154417e87d710d20504441888510fe3114059825910ca01940e1425985d6225c0be8867107d070e43482fd110a1f5c441814110fe0c5c3578551188a0bac12e883f0d7612cc0e18853063e1f4444c87c2838729b40e1825884bb0bf444282eb0f0a219c1828853015229b414281c30db6096400584d509ca016c2028a7104ce1f6a10fc335066e097409c873482830bf44348885010903fe203897c810b041c3eb8883028209e404282d70a16101421e85410a7224c4211862d122a199a042c7d71106021410f8862810b09e407f83e1010a0224437408581fe05040428405087a21d413c87d7110621a40018107016e22040d585a306d220143c2833d00da18b416643698b2a0f5c2a285750c1a2dcc333433d9262041c45684dd09ca21cc40e8852835707cc45189ce81ff0504042840510d21f5c441810701fe1dec455875b043206aa07fc14b0b461b52042c7d71106041c3128ad70a1e261c042805301fe235a042c1070fae220c56b850f10d209e443a808510c616c431c83e1011221bc2ca833d06d216cc224840f00dd05063eb888310d2141c0a083ef109e02bc43984d1073d0fbe22187d71106041c28388dd071505063eb8883020e005c0a0887284f31f5c441831710d105062688507125d041e31c86f50fae30ea00bc86f08ba005c08388b1018e214c0e184d504f1041e3bd886f091221d444a85050902041c0a0401790de0ecc05b88811156125c42783ef096613542558853002e119c44187d704d221942448875090203b4083895d10c5119e437879107be10764468d12802f031c2f081f30eda005c3c0846911422c6a1f7c497109e0fbc3eb8883083a344a1f7c1cf04f10a9626385df0d7109e629e85051a2502de34283ef109e21cc64982a511060fbc427868510e602dc37784d304f21a1c43083bf0ade2194561877b0d0621e4221854308ce15142648451119a21d22b7c6ef04f21824152866b0ade0dc2335c6ef04f21824342887307de213c34188250d3918261f78caf109d174630d866287ef02ec05c885e87df1bbc05b84d304f21a140e783f70eaa250a1b0c22703cd02de05b8279854a09e219cc931149102de37780b70b222e7417183ef0cd621bc21e84051a3e1de205bc33906c202dc429445f8a1a266a207c627081d10b60e783ac86c31bbc2738361185502de37783390bd61a1c430868510e6031c00a886305c61de41f782eb10de125c42781cf075a0cb434180b6880f1dec3c9838887df0b8c42143398dde2e7420284e30672073c45643398dde21241ad8861069621945f98853109e02e4342887309c61824377868310f207cc17683090f02228419c877b080e0a94441849708be22b443784c90a8a119a1dfc01517d90ce62a385d10ab90b1e19a8337049e0ce2152c7e7054a1bbc3f483bf11a2150c3f486ef054a0efc46882c7085a0fba3f4c2a5089224ea1dfc2d314a90a9637787e70fd2138c21e88ad054a1a1c498884f10d20efc05942a58c5a0a9433347e9885a1014377850709a624ba3f3c6ef173a141c2698685073e14e4439886f0ca612243f3442d8dde10b23f3c6ef105621d2074c89101d11f7e001869510b91f6e35e820905111f5e000886881ff110c07f46418f22220a20ac0430b5a1904186c3db061a10523b6c0c716191cd61fe876c8ce7010c4f2867304561cd400546458386214a13bc27709f619123e3c3db0c1a16123dec03d014230123bfc0a506851d9e534832d0759037606e8852863f1e8441c8c73063d0d761ae88528eab134c23a4749850a214a39dcb050e2d1cd63a880a089c3138442941dd8b260772070c0e102611cce3b98cf28e53119c48341c98392214a393c5ad06a10b9e37a82e68e47042c116420b94d2082a25dc09b0976002a06fc0df1415)) (q (ReplayFast.packedGroup 6 0xdf41bd806e890b073c2a0816d032e121211dc0150bd20b4c2d98403042e108c25980b704761bd4171807f039e19a4224837108760dac0b7812b03261216037837b08ff2204437887910c20fcc3fc832a8477041c11d852f0fae16e211dc23b0cd2261c2a087d70a1d0b4e2d6844703c20b4c01244478b5a110c37a88ec804b010c50d802511cd0d5601b893f048107860f0884e82832184431814110f108ee0dd823a85a706ec29b823b8a6a22d210bc10706aa16cc20182d300a6005421180b7083608ec32f853508921c7c3eb83ad06e2111c005843b05ee085c1b58903019a28cc037444797b208ac03781930e8a0bdc21dc35905a31a34279423b80a619a417182d1130e078424c89310a8206542868a21025e0f7411d441b80a616e4297819711690d5621183ed05a602dc21185ed16e6014c00a843b048608ac11387d70dea0e0c468866907261294297844303260bdc20d812b08fe0d54220443b802a0a0c10382f700fe1f5a169c56705a6041c0298243045619a42978449088601bc0c98585083712041ee43ed833e190420242d385c6261c32e87d70a1e16e2154c19f0b710796334824b08920112093c5ad18c217b431789e10bf5040e0938874804f1bc426185a1004e040c36288ee8207130c05b810307b6333a081c2d30c36130c223806f0876184405b84050d0a040c2898c228207079430d84c305a6111c037843b0c2210140818685055202da081c19502050536202814d14b50b4e01386c50de2192a136c2d30ba107960f284d709d21de420241e5804e330c26185a1016e07941ed8a23143e0562013c4c3004e0f6c34281e5984602da013c6850986168434181e507fe1614013865304d9009e26185a10d0a07942c2861b0de21a0c05b86c90956009c154c485184509b61f68ba507e9009e0138a2483cb09b426186f10b42178c15485a103ca160c20d8ca50809178e26185a10b0a130c37886110bf109b626186f10b4209b4154c6370bf109b62d086f10bc6111c21d84050c2217ac20d83710cc60aa413682dc8bc7168437888030bc610122fcc4050876178e2fc864a89871a1431f44138bc6130c02683b1082519c6355879311be0e2408c86d704a6093c380880c8cdf0b8c326466b85d60c22326c1c10759192e02987e48c7f21bc4398493016d18ee66186c886a316841a84601829e12022f9c387070a01bc1238447089e0f9c300856f0b9217cc43c868710c207cc2a28041088e218c430814b0f022284501417780ae05da31ac4f501da19ba316c0dd09c211b2293c5d50d66164c29386468c4b20cc28cc8df1529145e28b85b88907120c0ca85188c2f051432640398072036409846158f1a11fa307c041088a015c0474609906620fc3c280108aff15fc2dc45cd829e11f21b1c0db06c619f2278c98716d505660ac84f086d705641b540eb82b203aa031c15900c5017e0ac805e82ab05640aa417182e2214a0bbc17710a505ce0b9885282f305e4429417582ea214a1b1c36310a50d961b2885289cf139c42944e589ca214a26ac4d510a506ce0d9885280af015c429416b82d6214a02dc05b10a5036606c885281cf039c42940e581ca214a0b7c16f10a507160e28852837f06fc42941c18382214a1a4c34910a50d661ac8852819b033442940d581aa214a06dc0db10a5017602e885289d713ac42944ed89da214a0a4c14910a5050e0a18852828f051c4294145828a214a28ec6cb0a390e4e36583928a331b2c28c45c78d9618d22dcc6e11105143e28788828b471bb4441459b8c2a220a1c2c38511050e1e1c3888286fb0df4441437b86f6220a288c5111105145628a88828b1b185c441437386e6220a2c4c62d110515ce31288828adf173444145698dbe220a294c6d91105142e37588828a0f1b8c44144db8dce220a214c67b0c1d0c5631f842885cb0c5439e402785ca009a027c6a3009d1366193886689a7031c2b444cf83e614a211dc05304751326194833e88cf0bcc18c43178f620c5a07cc69b01f10dd62cb8374874f0e9c6164019840e0062227c2e50e4d02b610780ac82470b8c091441d8b36113a03ec91500f90b6e1a382da83472dcc0d143e785ca0f9a1dfc2fd077d106e2f5877c881b08442674409853a2d5a0f0c1e110d10206040841a82ff12cc26888bf018e21ca078c2eb0066000c0f588870f3a1e7c455889101d20c6c413889e819f0bac01980030d4a03c43ce80cf07362b6c0bf87970f160c6a078c6a505d6000c455879301e20c6c04c894c880f315c44c88390ef61e4c45582eb00061a941e3894d112e0c6c24f85db04a903c618c89a701e10c7e40e8899063d0a7e14f8a7687f7245c39d43b9899a0ee21f7c50711050fa6342839f90e60e46057884e86d31b944414361818602c444d435f8a8a2ef42ae856110de16441d7887a868b1d440688a48865f07cc4e788bd07e5004646f879305da000c0084299820e110c0e7840c84c7010c50081b9943206e45e940bf817e2a2c5e78302845f0c6414c81a0842717fc146420394da214a0fcc1831379076613385c6833f1ba4441414f8a16220a067c6a50f3a20cc1cd83990d6e225c63d832e80ff0b8c37a842c80ef21844318bed113d00661ab8a690511004e43a809b07b6169433680430ce206241af84bb0eba2ce2006c2630685002600c886305fa) (ReplayFast.packedGroup 6 0x15742ad810b076e03dc21c8479021e23c20cec3690b4a06742dc85130b3606ec1f8853c833b0024430886305d6000c1b4850f0a261c4418c4125816e0da41b284e70d9217c42e9840507de12c40a481430b7215fc2c6838c80db21a4439839110e61504036814f08de0494434887910c62204059886105a221bc00980430d3214c40ce887f187607340ed419d899621e42a285e1057a164c1c789c5106620fc41c883b0ffa1e943fb87c50ab60a5c1db831507aa15ec1ce8d15033a2b22168c46f024a053c1f182e910fe30ec0e6802909d216242b782d107190ba60a78a31057a085427884cb071e20fc41c87a50fb21fdc1ce84ff033202a417444f1842a191406d82e981be0ce45cd800a80db0054440806d10fe30ec689886f0886095404484f107c215ba0dac56f036901b64348879057a02cc43088750ae2132c4748489106620fc41c886f0ffa1e943fb85a1008621d4431869b0c72178450d80a10b0619b4602821500da0ba4120824b0432089c2c889750a8a15dc18a89c48b4306641ce458380862c9451045718c8a036c50d8d048acf06041888175028a08522a0c8790a8221a2168c3df05a107360e688c68717110c1c588428a8315041cf411f98ae2a2c5cc811f0ae1150600a800910c202ce44080b310c514ee06e8a1a83b7076c274c4e90051076e01482b103b60e340c98a208a6f1d0c14645358ade1a5a298c64501b6286a289c58d0b3624c403783f1124d095603682548a1b0da40a780290d9a14f2261c38509850b4e1c3838505a605ea279c2ad00dd13a615884c3870e01ba1a8c50b06a21262012c0250df10e2e00b853884ab143c1c5417f837e06cc261417d89c203740bf40cf80661a941768327080e05f406785db019222e460981d30ef612dc3c9825489af139c1b486450a7a150c287844509870e1403744a58b82190a238c177087707141b84177829205dc1b8442b89ce18ea211c98108e1106e1718484882713ac02e817a87f3109c02f439783a22c42170c2e109310b66052817085a7015c037401f851e0a2c00f805e85a3143c65142a981b60c42151c42b08250a6644d88d90d5a0cda143c87f10f2165c43742478b0a00a41ee423b800e2cec1518564842f0b643a842118f6a14ec1b7806e832b13840e480c5818a05ea0bfc62d126605ea0b6c22704d5049e0cb81930901043600b86630a661992042c07f06d60dc4224816c80b30dac031837108921d62014c14f0b71005e21180b7020e005c20285c10b8600a40428861021a016412385b90a62053c346887309e6083c0c080db0efe04aa02cc86502fe110c2e484b3016e220400b857910f2043443486a50d7220fc3d28833115600a421184050b82041c09380150b5a106c27888630cd21514036850f0d320bcc23382b308160e2c027831b043a0e5c427820f00b22b320bfc5c9096602dc44080170af221e436086a50d7220e43fb88330f2622ac0148423080a17042d88107024e21bc00a841b10c616542a28bbd0d320bcc4a6855b03da07d4027831b01320ec444d410d810a218400b8107084602dc17182d10909021601480b71102005c2bc8879084610142e086c1020e049c2e484b3010a07cc0f0871310de165420d4029816e220400b857910f21b0409384b30c721f5c0f0821110c20cbc23f8028802f041c093810d0fae078410b821110f2005c430410d89aa12ac05b8881024e1724086886305520654430824702fe2192086c4d110e613542558107024e08ec43a85b9032a2184063810c847712ac08385b909a221cc23784ab020e194c2c485411262040a10bc1e1016e220409385c9096615e426884d510e6085c1088860842f031c45f8865042e226441c86b90d3e0dca10bc89f05e1078605b88810dea049c2e484b303c2218410b85790d1212ac14c88b1117e21944458370842f02dc44081e110c21bd409385c90966085c26881c7053222c445f838310c9085e21184050b82111a00bc4d1002e21ca108c21109ee108c21d80b70d16071a108c23f03cb324c42741e1888e065621185c1016e079432a85c10c9e108c05b819503c20abc10b840509a221cc107c84f015e21a20cac6550b82193c21180b7032a0abc0f0c20f0485065649886530ca2193c21180b70bfa00f403781e10422065409542118ca619442a041e181c6036c1fc84f2824f049c3278655016e108c2e08211041e090c157801503ca00240f0821791a21292108c1270ca619542e0864f002a108c05b82f705a601fc20284d5042e1d6401e8287049617b41088062842f0ac40e786530ca208ea0a0c03d0931049e00a812705a6111c10b83df08460504202886f09a221cc2448a2310e90b4e431888510d1079634585ec824f049c05b842302821a2c0f2420f841e17b410341e58bda0022093c141042e005421180b703c21bd417181e511a214d433482ad024d079622382e30dea02dc25285ed0b52083c63081e5055a001c1194141802a108c05b840302820bdc0f086f505c6121416984f2890b07241ac83ac85a700540a0868d05ed08ee2a0819700dd05062f48423002a0b4c2d98403042e02dc11d86570cb619640a0848505a21912242c423080617a400a82d3042e16cc11d86570cb619640a0843b0a821f5c437814f0d1a250221dc0b7087601fa0a0c015096602dc24281408933))) (q (q (ReplayFast.packedGroup 6 0xdc439809101ea01b443082f1110a213c049887f10de16b402185df0b9e172443982f105d62dcc4918b550d6e08b443283fd0cea1ebc40880970352003c0f481ef0bce09141b0821912b61e7c3c487ff073223c407b80e2801f0c0c4b38783077a1d4c061800f1211025e06b84eb04ba10142b981d8812303d42ef85cf00da218400182f105d6221404884b50d62047c2ef85cf00060bac44882bb113e154c04b85e6823f1e9c08e409181ea01b443082f1110a21fc5b98091012720cc41f88ab0f4a1e1462b889f03ee07bc04940918bbe173c5aa8091023e256c15d81ef06c1047e3cf86fe8123248c4328b550bbe173c2e482f10e92080c08f81e90bce0a4c048815580b6002a08fcb550f4e000c17582bb023b1e7c3c48113873208bc1cd40f580da21841788885084207dc0f780f500a301b443081ef03ee0bc4442884f098a044c419883f11561e14028889e8227131406e84b3112e2194101809e81f701b443081ef03ee0bc444280f58d7620cc41f88ab0f4a1e1444f80938dfe0146036886105e2221406580930f9d00de036886100060bc41758885006e01442e785df0aaa155c181867f0ef6226406480b5115620e45aa822d11361ee418c849304361662028c4bd05e20bac35d8833107e22ac3d28785160a315c545830703de1c1c243873f01f61f3a01bc06d10c2000c17882eb110a213c43f8b73092621bc02185ad00a2173c2ef80f5106620fc455878518ae07a401b824481eb12f4178811f16aa1adc116877b11320ff433a87af0ffa1e844088399090e038e437800310fe21d41ec84150aea2dfc30f4051897a000c17584210d7607a44198245115600de10c83188053213c43c80290b26165c434806d10c2001c08e806d10c2175401b806d10c2175431c80e310e60bc437d886f0a4603d44328051080d03d606b84eb04ba10142cd83870a2d038e17885d5165a20fc3c28a8b0f4a321c0718c56805321a40368861023a21e4003886900da218401485d5006f131435d883f09b20bc2014c84f10d221e40038113006e01b443085d5084207bc0fb845d0052037443c8869000e175421081e90e9221bc02180d709661aec41f87a5190e038c048800b00b6305201bc87900da21842ea842103de07dc22e8037005300a44324037800e1d24178843307c621e42ea842103de07a40018639103e0acc15c82c101ea20cc41f88ab0f4a1e141fd889f0ec6042c11480910432088400585af006e091207ac2b90baa15345a8822d17321e9c5a0810b034203d41d5411380da2184089811d864e0bc2089c5d500da21844398b2d10761f144bb883f0f0a1e94210810f9516038e08583fa81af080c06e809e817b141c43f40b38b36076204fc17f05a501460fb81ef00530bb43528897106620fc3c283050196025448e400780a202f41d180070d0a0144003888f01ae21e405e835b19860fdc1a58865065a02dc43f85a30166053c014809f0a79035e00380510932213c05e80d70d8e143206bc1cf007e1ef205ec5a3072e1262059c87510c2218c6278872813f0fc443083a10b35023e66d8874800f220443c8051000e005417885a306e60df424c88651432023c04f8875072e035c05e80b281af0d74242886117da202c407831c813f01c443282f10b460e5c06b80b306ae08fc2f082f30d4a02ec26586b9106620fc41e8793013e1c7419a833703360944129824f11520b1c395815d076e1c040fa811d0e1502ce43080b30ad9035e2d1807310de32b42708856811f014424c8015109e076c43c8051000e12642d1892b10de0df450c842d007a0dcc43286a506f60ce40e68857015221fc62284b302de1ae441c87d90fee13fc22088731272038c2e6836b0b02180a031c1d10f79001e028888f04f6045c287814f0226014450c83ef0b460dcc24c837b04fe043c43a8bed090a0554245887301ae08540e8849110de11140208c010a86023c12085a509ba08cc003806284ff014424c827b0b46043c1cb835717d9043e028837310ca1a9424c81d10ad209ec0a785a310ea1244178886f021e111422787890a86311441a84b30d7109ee028888f029e12640edc1d10f7a213a0ddc6a30d420ef20cec4dd115904962228822821f0dcc67e89c281f3134420240b381da03cc300887480e7053c2d1888b093101b6004884e80a3014434282f100a2097c18980b310f10146028806d10d221cc057884f016e21fc1b48879002a218c03980290a1a0fc42cd8965005901ce036886910e600544318051016e21fc3578875027e1a6c15e88790bb202bc0f9832702960bac3bd878111561dc445080f904f609fc16f886f00e6012c024831906360a740ef80f7114d01ce43c814b11321e8442784d710ca29d412780730ead0146036886910e621e4057884f016e21fc1b48009002a21840018125018e218c442881d0ef61ff4028814f0052143430683f11036166c07685450b261852028c0af109e0054092800910c2218c40e877b1156221405b887f10ea1224437819d103a1dec00182eb08a215144678593059e22ac07c88990f4219dc028870f0942140a028c81d0ef6000c17584510a8a233c2c982cf115603e4063848911321e843c087c511421e0c45d87530e7219dc387871b0e2e1f2c392810f0b96175c47584b9094e059c0288468821f164c2a284510006) (ReplayFast.packedGroup 6 0x2184178886f1102005417b81aa81b72184178801505ee273a06cc86103e60bc4440801505ee17844e7809f913220e404f40d7801e02f602e80068107218417882f71162272a02ec685046101561ac82a8801f001c02e800f10c2001c43c805517e21fdc41c80830936220400284db10c2015404188790b6e21941d080c717f1020e43c8bf10fee20e42ec80050106220404fc8970125022e43783751101020e041800480ab21e4430805d000a001c437887f05c6142c02a808b1102178419584c50fee20e435c86a50125022e674800680ab020c326888106921784195805510c901d61be842309310196076807480bb21e4032887f0b261764003800500ba00fc2a288630d32022c430802d1102126c41988390ffa1fdc5dc855b03da1a3443983250816024e1b98864811700fc431805d03e62fc417587fb0fee1e1441c83090936031c6484065800a010c01f806480bb020c01f80430382019443f8881011621841ac816300ba0aa45ee8864811707cc50e81dc8107136c66182e10c99019617180378b5a0122002c00510d100a613e8161067500160148007000a003e4378493047d00160148083000a019415e800710f21764045800f035222043ee803680cb00a411f800710f2001404588810bc2003c01b883f0f4a21fc2d6804300521174049806510fe010c5c0801510fe16b404bc0430091024e0d4866d12720acc1ce408b8d0e00a2032cccb002501264ab83a480532184019884f000a21e4003800f0092220401482f080932fe4430804905e20c9c1758493090e21bc43a841510fe0af458c404985e2218406384bf03e6000c0d4832712ca315c43f80bd0ef61e0c44c849311561d4c3d0886f060205a4025804900ca219453a8467026a04dc15a897880cb16b42f9400f801e1a1c43488610066213c43c800510c2003c00380650d0a21a4178832702961dec45587cf01da1e04450850703e621cc04585ad199621d404985890902141c2888515173a0f9c03740938a0e16e40cb89870cc62e742888c2281170bc44378a9900a615bc38f85b90122065c3e7898701da06d420c844d01162932032c2f110d2001443f887900ca2182007c005000e21e4434888105e200a40078083841e08fa007c879000e0014434800f11020bc4014868d10d22204178802901b621fc43984bd01060604432849310de010c2d68b0312420acc12582151996277c43a4083910212f4474883311560bc401480db0bc221fc188821500ba21941798509092604cc43780a7008616b4076810101fa21d44c3869b049201d610c832080bb036c188821503fe05440a28343070e0e14137806f080206fc277856680532184442814b05d6226458f87a11072130425a8b99164d003e178800f0d1a21a443980af109e21cc0078869000a0af400380db005206044328881097a124c490886f0332286a014c00510d2003c06d887910e60af42ec8007062207a410681ff005221941798881097a1a942848921122204cc0cc804702e100a618881e905fa04fc0058b2d028a20fc3998342801f001443082f110f207cc434832706810016003800f10d20014014887f0b1e141c29a868705e22184442805d06a621945fc8699035212fc40e80c70ef61e0c44c88ab0ea61e84233830102d229d410e813500e90176019884f05e206a443f8b730b1e1b2434284b310e6207406384870f0621d43a981690926011c4378293008616b40fe8209082e002c6788158805321fc5b985070b1e0d9436484ed04f2101400a857301ae198c33385ad113a1132002c2f110d2003c1f48869000e0014007800910c2264c5fc400590d2020c007886900520fa4007868506c621e42c9800f06ca21a4003887310c20c9c1b38005047a027c0498865012e332c10d887501b203b4071805d080a144424040e386c6218407180a9012222e40fe889905261e8467740e382f605e40cc81b302660e6c35e879d051e1e4c126818a81271d240488092813f08f4193859306ce0d942e98405013e219404b821b199621d42888a0701b3304c0db80c9016a109204fc7490122027a002c363000e218443c83650be2035c43280970432124c437804301b21b2407a8403012200140058ccb10ea040451881290a5206340df8376800b001402d817b02f206cc0ab40d9800e0d8c1b285f110f2218406b8865012e124c43780430432332c43a86bf01c6036407ac1fd04c9036604880d881c7016c10482910526171435e85150b710366005848710ea04045188129031a06fc0b586bd00de098414740d786ca1d2406b86170015035e02d82090c09024e1b2809e8053003c342886900da21841cf8873000e00a4003859b0125025e1938003115e119c0d78789115622443ce810f18ad024e249848710de0b5443a409181b2033400540298926121c437887500861694186400f90d2020c4408869000e21e4014800e80a3015c2614037898a1aea007c06d05e2218444282eb000600dc439800f00a2173c2ef855706061dec44c88ab0f4220e45aa87a702250146036886100060bc417588850122130425a80510606226444888391732047a048c06d10c20bc417588850d7603ec575400f806e21cc036886100060bc41758885109e03d42e785df001e12cc26284b50d62035c3d38865023a22443ca8c57113e253404a85e6801f)) (q (ReplayFast.packedGroup 6 0x652007c6331491001e002800f10f22184178801505d6001c17b8520800f008c4308007001e001417882eb000221a443f82e30d5e013c002800110d221e434f801b0bc207cc0018b9f106620fc41c883b0f0a1fdc5f080a9018602c406c886f0546012c01783e50ac1012e46f800510f2151c3f186d0804721e44308007001e001434f82f105d6006c439801510fe178435781f30006000443485450046012c42780db01c60bdc37a80b90ef61e0c3c0844702461ff446f8715114218342e08017038e0d7c1e0890707aa0f8447381990afa0b94090402385c61abc011804f8dea0212011c87910c2001417586af00062e7c2628833107e11fc455878500861fb45f08219015204b40768320803717840638905117a2f82007c88117f2220443c887f016e21840038005000221a4249886f018e07cc178866b090e1dec43a88ab013e16b417186f1000a16dc02187ed04c621942fb82190046137a003c861000a0004434887f05e200540038881001e041c0e4804f10e61384483886f003601d402e401b89c2241c17b80dd033a006c2364075800a0bac43c81f306060cbc0d580ff14c21dec24f824f11561e4c12d895d0ec202640c18858809f00140008869001e072443f810710c2001c440869f10f2178417882eb05c6005402782f7075a0d244328075143621bc04580930fe61fec3fb87930f0a20e44b5811917c20a9435c8253016a032425b889a812721e4002800110d2072450d886f0766041c17183ad0692219434f85e105d607cc00185610a8e152404980b501921c143a3809510660a9435c84b70f7502563c98671066e0614543409383e617840298107184a12cc24488750a7a04ac524847b0645022e43c83b310c207cc00180050a8a11fc2ca87a308c20b2203ac10703920b8c1d682f710c202a40b7809117c21be43c0886f11420cac2448053044e21d431b8475115a1012027c005000221a40e4810710f20cbc25984b7098e013c02ec8650b7e0dc2027c87903e60bac181877b115600144ae80ff14c2094c04c81830e99003e43080071102001434f82f105d60004434887f05c6005443c81f30006148449282f7106620fc41c81c10f26237c3c287f717c2003c439853b10de0cac029804f10ca0dc401e80e10bed013e1c4833108220bec19b8b7d04a6187404a813d0e962042007c0a9000a1a7c43c85e1097a124c231886f0a8a0362003c005000221a443f82e3016e1bc4661864d00b9001600780050222001a026c50b00e9003e002800f00d90016430804d01ee003c002800710f2013c262808b0baa1aec41f878509920bc2045c015077e02e443f886300ee142c3bd878311321d4c41c848f012602e40d284c502ca000c35280ab117e04e41dc85c90b9e14d4384854508161254398407181ce002a027c00f000a013407b88790126013c43f85d505da225c41f878506ba223c24c850900ae07140998171015201da027c35d0a160b7406b404d809a218442780cb000a03dc007800710f2013c002809300060bb407b86a5000a003c00384c510f2175435d883b0f8a20cc3c988ab0d5e0bc4439810b01ea21bc045843305360e5424c833700e204d416140f590e603d45348a1b01fa043a085c005001e29a431c88790b260a1c07d80d901fb07f4068404f90fe0bc400a850b00ea0e8c285826910ca0bac03a82dd0006131424c8071007a03f42c880530b5a1514437804f0b92173c2ef810b0e9e1dec3f9855f167e0c240f481ef048223642ff8167008e0a32085c5450d4a1e4c3fe840b066e0cd409b8139026a095c475845b043a1dd2027c6a500061ae4027883310721e4c3fb8337066a156c2ae8137026a0ec408582568197213c002809301ee001c43c800f000a032c43f85d5165a20e43fb87d910661ff406387cd03de07dc0f4849305da1a942628a6910de28042c8863d01f6151421487d4821f126401e824100ca04ba065c50b05ba01d400a849310de010c2d687c901960a0c1d285890cc503f6024824b050614d2026c00f000a001c07e835d009a142c427887314d2070406e853b0826112c24c8057142103f622e80f70d5e1a3a07dc5a5140103de645888101ee08c400340f7801e001426d876701eb072c24c40cb8ade0b741a840bd86ba29a4326409f892a213a026c35d14d2035a007c00f000e063c007804d047d00a604a84a8801f218405e809f001e21e40038881002a0bc417b80ca801f21e40078005000e2204178809305d613142f081f30d4a309435c80a9018602c4419883f10761e4c3b9802904a2094c06c886f05460a6206cc0430b4a286c0c48a19042d032e26282eb163d027e05e887910c207cc00288810bc2032c04f80da8197220443c82f1001e001400381c1009a21cc06e853b01b221bc143887f0866024c17581f30bc2267418481170d4a225c4e38aed106620e415b82bf0f261fdc1778aaf0aba0ed431085491026032c387813b066503660078005000e142c029856f05c606d420c83510f6a113205ec0bd17f201360078007092621bc2d28043000a001c22e848710ea0f6c5328262801f0134003800f031d035e1d681c50931013643c800f000a035c06c404b90c207cc2a282f11102005417b884f01b617840d584c5034a02e43c1878111321d4c450883902d232342b086b90096013422e81ba81c7) (ReplayFast.packedGroup 6 0x4a017c879000a1a7c2ea862506f1004e4378043000e002443082f105d612f44348a69000a21e443f87ed0b5a1f240f18a4304ea0f2c005883f01421e1400981c0805307040988091004f089c301401b99c621cc4378117090e006c2d280b110e9006e2438005000221bc003800910c200a406384bf000a00044348029004e001c00d8035005e21d201ac03f000e29a431c800510f207a42928881043217fc1968a7305160a2440287fd0b92011c38e881512a614ac0b4402f8086001400088690052001c00d8613004e00244308003005e17241788881065a00d4432821104d229a431580eb0752028201ac9ed10821042017c8790a8a00143098bb918121fcc3fb87fd11be20644e08b7f0616254c1ec842f086e035a014c869007e001c00281c1017a21bc0218131025e064c04881fd074e1d241c94027800e006c43c85910b2629a413a867310dd006e43f888110de005416e85ad012e009a009c0c70611001e00d868d005200d41788015000e001443c801b002621bc31c8287000221a42ec8861013607cc175899d12e62f84419883901521e4c46f87f70f6a158c1d783b1076a18b4017837110c900a601a82f1000e006c009886f0c720a1c12f80070866001434f88790bb207cc15082eb12e626744e3867b0a8e1524419883917c20adc15f88df0fee2af42b183b1076a2a243d38701096a00a201acc8b003721e4003801310de21cc00d80050d3e00d44308493000221a42ec82f100aa132c24b848912e6214406d884f10ea20cc41c81e9039e024c3c987d90fee089c27f81e70152093418883890b4d015600d8879000e004c4378873000a1a7c0008869112a124c0e4803510c201540ff8094806b07cc428401b9102006c48f8005000221a4379801505e221cc009886f000e21e443081f305be0bac3f987fb0f261e1404181cf0b6e21943558309066e02a406381331986139c0ba401b90e62f0c009c01308ba032c1f180350036001434f800710f21e1c41c87f70bb2184c2a2859317b62bc4576855b03ea0afc1c0403585e2004c06580050d3e001c43c878701ea006e34680cb05e20054002869f000e21e43c3883f0f0a0004434886101360bac47b80d8802700d40658873000a1a7c00388790f0e20cc46f800110d20bc434a80130036218406d85a50156213c24588750d3e1f1c36740ab8b4a073c02180df0142002c10a886c80370bac00d401385e221cc06580050d3e001c43c8787107e1e1424380f510ea12540558013109d032e64588810d0e032a03ac8790a8a001430982f30d561a543c987fd11be01d419b89c10dae114c09a83d90f561402065c873002a0bc44408035000a0004434800710f221840f982eb018e0c243bd8781115622845f885a501961bcc07082f7039e010c2db8a1b1442028443280eb01da14b459d40e1800a000443486f305e20384427848b10ea029c432834b072e0dc2070c00110d21bcc0e785b7144229ec43240a78c46257201ac03501c20014000886905e2005407181170d1a026e002887910c20bdc2394035800a0004434809b06b200d407080070c720bc400a8531109e036c2d280e710ca03dc07f8a2b028a302c05340ff99f60c3c113871f044603f613585c681ef16941ed87e10fe20c4411b8a6481cf001434a80070d3e16d441988ab11be1b3c30685870c86086443a80f3175d036e00280070d3e146443c8007000a17644198972813700140008869006a072400380e10d3e21e43c3883f0f0a21840f982f10eca036a01ac09b01c20014000886905e2038c3468007000a21e401a886081370014000886901ce0d6443c80070bb2038434f887306f220cc46f86390d5e147417880f50b4a121c43a83db013633ec188858b0c8608d4306804f0822219207ac0050d2a20ec3e288390fee20cc46f87fd000e1a7c43c85d90c2615142c98bbb156222243248647061609da073c879000e176400280e10d3e21cc1bc88390fee20fc3c2886117e2121c43a80ab87b621e443081f301b6169405540e199160014000886911020384379842b09ce330c43981c9000e18e443c891f002a21840f980e7109e020c3c088a117e2169434e8643094a1fc415785c681cf21a4092890f1441038664580e081c7213c0e0853a81c3247c065cc8d01c2169406540e190f221840f98005000e17645fb8bb9153e10dc21787f3056e237c59040d78f5a1ecc3d3870f0d4e13ec55840cb984602c61ed884f01570014000886904c6010c5324007800e21fa016c4cd0762061c35c4007800e08fc016886f092e02aa016c02d016221ca025c6f503921384483402d805a110c04286f50156045c002804b0d3e21e42f080cb0996040c35c831711c220cc348898111be0e2c22384f50c1a1b5a065c02d010a001c37a841a81631a3400340ab810a213c003823f005a022c437800700fe0d6402581cf000a21e42f084cb07e620e43fb89b70f82025668980938cda04ac06f81010015022e37c81e1024502163eb800480eb1aac24e402f85e60e24017841080bb237c455854b0c6a2572016c007005a063a027c43b075900b643f8007047e001c002800110d200b4440804f08ba121c0098bc2809f0b8c43c85e1047e21e42438b3310ea21bc2d680430f9224e410a866d13bd00b600382fd0059012e48f8006805f16ec17f40238152)))) (q (q (q (ReplayFast.packedGroup 6 0x21fc045886f0766122443a80550a8a16543ea83c308a611540f781f700f6173c0fd407b92c2241202ac007000a000443481cf00aa005c23a86c080ab014c13681270725012e00282eb000621e42ea8b5b0a1220cc41f879311be1e141c482fb09f20092020c00510ca218406382eb0d5e21e40008869000e1bd456e8c4510d620cc28481ef03ee1e4c46f813707120a7c208403b800e002443080290996031c002800110d229a417882eb0d3e073c43c82db0a361e1c419883f1072237c3c287d90fee2a5418484ff03d203ec4374029800e002443082f105d6001434f86af00060004434887906ba02f403f851b188a00b44328509112e269441984a3030a1e4c46f838905f62a6c27c802910de214424481ef0edd00a60218028805b073c1ae80150e920dbc1b880910672015c16c8ace803f001c00f800910c200140008869005a0db443182eb068e073c16d804b11020dc434f8a0900ae1d243ac80910a6601f2016c865000e007c0048861000a000443481cf05e2012c440802d06ba01fc6228054805b21e406389fd09961dec45f87930b9e177c016401f85e201043578023000e00140008869003e00ec34781c906ba33dc03e84e509aa101430b8a2a807701043578005000221a403d86f5188a213c432803b10c2030416b403b90ca0bcc002800110d201ec28d8313109e010434f801f000e21e4534862f040e039467d8b9b00e20e4c2fd824300d2064c0cb80450902169401d887480fb05ec0ba805b028a05240a9800a80f700140008869003e0724003835d00f5010602082f080f729a41d64041800e00140008869027e0bac189884f003e07241ae887911021bcc273842b01a605dc547886507261aac15882ad0eaa21d4354803b88a20d3a00fc2f10076007c015c3130996001434f8023000221a4003834710f2213c05d802b10c20964033887f09161acc43a88331072237c3ec87f7152a13fc07b886e8057213c002869f000221a401584c910fe226441c89050b92048c0f2403b803e001c002800110d222043798382803f219443c801f099600ec43080c7117222fc3bd85cf0bbe1e4c01682f08077132c00286ab000221a4003806d040e0d5c1788a6900ce1ae424b883310de22ac3c988310712086412685fb00320a2c01d804107f1019e002800110d2001c43c85c90baa146c033401f800a00044348007109e007c03ac04b110100b617680050d56001c1738389053a00b200fc007000a000443481bd11a207441658881065a01d427182ab0d86007a03ac879000a008c0008869000e04fc44080b710fe0cb414a8ac30f0222843bd88ab050217241788c4f00f601d42cb886f014e023a03dcac30f02228417680050d5621e43bd879311560b9c1c48c4f066e077c09c807504b61dac3b081f7157101d643c89b700e901c60028879043215641134067840e29a41ab807d0759011e19688fc805b077c10f40278bbe00b2012c9ed026e133a011c025000a008c02387d70086001c0028879039e286c64580d1004e180c10c807a808f00143eb8025000e001443c884f05e20054346886117da322c2ea802b09c20724023886500ab182444b4047868e011a015c879000a0a9c2644023810a009431c8023050e001c0028879039e00fc015868d0fbe012c62282f110de220443082eb0d3e2d6c41988390f26237c3fb805510ca0e2455d850909f204dc09c84cf10d600b42ae80c315a901560028007039e012c440869f007e0dbc1b88a9500c619841a2404b8de61d9a011c0050002322c43480150d1a0bdc01140478e9200bc0ba817b028a0552017c0d500e1008e4308007004a001443c8b5b106620fc3c2802f068e0bc4427889f0992008a017c8611156237c3c98005000e219411c82f08057001c1ae802a804b001401287d6805719140be4025800e21fc5b980550dea00ac0e7803f04d2067401282f110de00bc01a80f9009500be43c86f5000e02f427b826910ca0bcc012886116e6073c002803f0fbe067434f85450b2a0f7c017887507ae011c3f988330abe012c25986b90b9e177c033877517c61ffc07687370256057c0ea80d080cf0bcc10e821b043e2bd45f7404b800e001429e819707260ab41aa83d108da03440fe8b9a808f0f5c43c85950a8a0bcc002869f000e1e4c3fe88cf12d61dd42ba845908ae16ec10e821b053e133c5f380c3078500be01286f5039e06740038269007e0eec3608405005e11f40038005032e14bc1c982b1059900be0178004804b073c01240358b66070a017c53d032e103c1c9402b90fe1bd40038b7300aa0bc400a884f0d1a21845f682eb005e110c02585ad02460e2c05c80170d820a144838505033221d41f080f307ea00ac3a0402f909e21bc0178cdd00a61bd4003804707761b040e18404805f2184175884f17da001434a869f10f211742a2859507be124443a8035005e13243bd878111561e4c46788a10abe020c0338864810725744188083066d00d643c85950a8a0bac002869f000e0d741a38035017221943bd8781021222ac3c988a10ada1d6c19b855f010703bc10d813907d5015643f80b71101011e37a84dd087a20a201ac33f06b900be59581948037120c23e40138462001400d800110e6124c0178869000e29a4357800510de004c2d2863904ea147425d80bd08ca21d2017c02f0926) (ReplayFast.packedGroup 6 0x2ec01d81cf0136010c51080a1022900ee431886105d6001c439884f05ee282401d85dd0d6a22f4403403b80f20102008c8810042013c431886105d61a7c3eb801110de011c01d886500a601fc2ee89a51556142203fc7d710ca21bc1ff800710e6218c05d809314d202ac02585c9091208ac4d2802b10ea0ce427a80a280a7218c430800710e6213c17b8807034e1dea023c86110c6001c43980bb09aa12ac0d6848905ee21d45188481020a00aa01dc86f10c2001c439888110c602ec01d85dd0d6a20fc3c28807109e122443a8505151e28c4058403b809e2184431800710e6024c534834708e206b417b827104950046440886310c20bac34f87d7000e21cc05d803b010a213c17b8a0909aa011c4328ac3091600443bd403b88060ffc010863910c2001c43988810fae218c05d85dd0bea25cc01d883f0f0a201c42781cf0072010c01a81b0808f218c43082eb000e21cc042834705ee282423840218fae008402780bb0a3621fc1718095080a020c23540218fae014c20180bb10fe011c010804f0a360b8c04a863300d601640568393019a0532035c00703ca21ca029c00710e602ec43f80470042013c0f28059069201fa023c87f05c602ec28d800710e6110c421808b002e020c42788cd0d3900d605080ea806315bc029819f014a110c018806b07d9009e00d8026804329a4049804f000e1bd404a801b005e00d4023863300420f3c1a3827280b31bd4171809500fe017402c40a58ade067c1234075809e01d45348093017a1e6c025822b0b0a0e4c22f83dc80fb0d240ba80a5159e0dc202aca690c1e126201cc1c90086028401c800b004a1eda028c20300fa0154256805102e1015602a84ee8177001c4398487092a21d4249884f013621ba05cc5dd165902c650c802a80eb001c027809314d201d405582430042100429b40a7800e024c53480a700e902b6171802b809e017447f802a81570214003804f14d201d402e83ce80830d740498a6900820a4a013c027014f00841494019803221fa019c84f006621a2032c78f00c902760a38172800308ec000409b8b3a0002002c005019d025e002870c812b046c0004093878a0002042c20b0001020e2bc800080f70814000407985ea000203ac631000101c621a800080db02b4000406b883a0002034c0050df9019e2f7800080bb15940004055945a0002027c59f0001012e3148000808f182c000403b881a000201bc1a3000100c61a68000805f19e4000402b8d260002014c0050a9d009e1bf8000804b08040004023879a000200ec56b0001006e20f8000803316a400040138d160002007c683000100362d58000801300042cf83c514d2050412540078d120002002c55100030054004801310c61a14346886105d621e400c8545000a1f7c007801d0012220434f8b9f106620fc41c879311be1e143fb84c9109e000443783df0b2a157c003886505f60e24208854b066e186409b84cf004e1f8a003c86f00121ea400287d7000e0d1c004836f08fa006c1a284af001900063468861001e220443c8009000a2e7c41f87850992213c41988df0f2620f417584c50fbe1a7c00c85451042000400e800707c6008c43282fb07122a742088a95066e2df430c81370e5a1cc401287210eee2af438480c302b6058401882c5086201e2011c043000a1f5c0038a6900120d1c23b80370a39006643180050d1a21843ef8c8b05d621e4002800f0012001c357869f173e20cc41f88ab0f26237c3c284c9109e006443282fb07122a74208854b066e16ec43a84f5026e009424080c301da0a7c0ef8320803300143eb8007001209a4330851d01a2036443787a9000a1f5c3198344801f001400787d68023017443a400f8046005444088630012001443c8007001e00643468861065200a401d887f00221d24017843b05ba0d7401585b304ce0a3c020c05706e100ee002861310f21754004869f0c4a1acc293881511be147c5584029801e001c00c868d10c20ca4004800510f200a443f803b002321941e981d7096a0f2400884fd10661c8a01dc35d0d021984017843b005701f4209825d080900a600c88790baa003c003868d10c20ca40048005005221940eb8897096a20cc1e480108053001c53480090c72001428e835d009d003e427803f0046213c007801901ba0704003835d00120014036888110c62184071886f017a14740148865005612cc062402b90f216541758009000a1a7c348854512462084419883911561e4c46f87f7066e2afc54e8b7d0abe07e404e87d3064100a606e81c106ba01f41b8825d00ae1b043038170801f003c011c6850031003e42780070012004c00281c101ba038c05e851d0046003c43a402390de1234004401f8e92024403e401d88ba00660098009804621cc00f8005000221a40038009003204fc440804705f10066004801f000a000443480070d3e0bc400a8a6905ee0d5c033862f040e00a401584cb10ca1ae441987930712093400c828b084e007402f806b00d20e4a014c0070012007c00a82f7040e001400088690c5e29a4178869f10f234c424280e519f6219428d8071173617ec121839300d2064c0cb80450902169443a85451536114419e8846801300140008869000e073c03a80070012218443c8005000221a434f82f1002a0bac01480c7099600ec43280410096)) (q (ReplayFast.packedGroup 5 0xc600380110082213c1fb8a43107e1e140184041800e004426588728063213c00a8076805300a4015c875000e332a014c881005200c40088029000e21cc43080c7001a010c042826305e207a41758309113220e45cf849b005621fa018c043037201b2015c009007e0134171836b070a0e92008c02b0022072400a8031144211bc0c985828023004c008403995360022008c02b1102213c008886105e200e443f85dd000e21cc4038899107225cc01dc073011d00e60e48007020e110c09181e1010614fc282808e8023218442780071162002401c887f03920bc400a805506520044309886514d6104201cc01b024500ae014802b0382121c018c043001a21d4050807104c500ae08b80e310e500a604f8021800e21ca008c009001a29a4049836f06e21d2411988c28013005400780bb002200c443f8863000e21cc440800910d200a400980bb000e21cc0048869015e213c322802111020044018887f10c62184442800510ca00ac20284e50072007e101801e8057004400488691102218c05d803110fe001c4398861000a21944428021005600e61a081f101e100ae0088079016500a60098861110a0c7a010c011000e21cc0048869110202ec018887f10c6004c4308885063e02ec0038873001221a400883ef09aa2204018887f10c621840028865029212c2004c013002202ec010802906fa0dcc2d1800914320dac2164029802202ec2d18039005600a427284050b3600ec2dc4029805600e401080bb039e0044014803b809e053c1ee85690b0900a600880bb0b4616e4014853e805700e405d8021039e00442d1803107de135429f80810176073c00885a307de135429f8499010e023402789390056024404e4039817600e4010c00710e6213c0108c928053166c24c843f0809008600880bb00e6001c047884e8023003c009886111021f5c431800710e602ec02780210022010401d886500a600a456e88bd009500a6175869f0d2a01d42ee85b5134a1424419883f09460614455879311be1e141c4811909f2134c18481f10e0602641128baf00521da4204403b90de18e4430869f000e21cc3eb80bb0076011c2ee86b5107e1e14025807d06de1394202807f0672344a03fc0cd012201c40b6404b90de218c175800710e602ec0638489061221d40f4845f009e2864125804b007a1d7203ec0bb0fae013c1b7807d019a0244038822701fa1c7a03ec1cf06de0ce403e4047868e01e4053404180222204010804f10c62184175869f000e21cc3eb80bb0082219402980850072026c2ee85b5018e21d43e68509106620e4228833d03e207ac09b8793012e16f41c440419102) (ReplayFast.packedGroup 4 0x60048003004e213c000886f07be173466e4003802a009c01b88610022000c01d80090d3e0092001c01910c6003c440869f05d6000c00388730996290c41988df003a00e4432401d8012024c5348371152a00f44a2884b00ca0902008c027006e006443f803500210066004800f11021a7c00c801d004b18945e6401d8012003c44080190d3e218c1ae8a69012600b44328a95109621143cc8835071200c44b940198012001c0e780010a3621fc00880190cde0b8c02e809500920f3c01e8061003a02440b780250a7a090c0cb84f2803b00241718049007a025401481cf003a01c401f817309aa043420286270726064c095403f8322051c0378083056223d200ec01d0486005c04182ad02e6050c1c94011802221fa01dc00f110100de000806a8037002400083df09321734031401180120b7400d86f5003200dc008803f012609d404a84490486017c1094035816e006402c40318b921bda008c6f5006e112400c80bd06ba275c008402390de124c01040118022008a014c00906de09c41d24027804200045e14023800221fc171809310fe0064013401180120b8c000835d003600bc049829300460a2c02b85ff008a0912000c00f1102004c0188007007e002401481cf002200340218a1b000200d2018c013000e00a4018803b109d))) (q (q (ReplayFast.packedGroup 3 0x227c3cf8899006a20e41d78b550d6e1aec01786a10bca2c9a00ec87f004600a400e80370066261c03880388023007c0084007800e0142022c17f0021010e0488010804302e4010400180021f5a002c005004101063228010807f0c7c010403d817e008201dc0e9004100e63e48010806f062400840358e320082004c21b001100ce0808010806312f4010402d89120082014c0430021009e05a8020804b0324010401d825a004200dc3df00110066101805b00ce101200bc011033e095400c8987002e210a00cc0110012067c22180890a72053c1f04011802600040198860800721a4000c013002a000400180270035) (ReplayFast.packedGroup 2 0x74001888100122184442803f000e008a004c00310c20bac442803b00421e7c41f8c87160a245c3c2803d0e2d001e000800d1102024c00488650e92010c02280068013000c018888510c2248c0e983c710660094455875b004e0024034401d910221fc431801f01520074015401f800600c4442886112b6)) (q (ReplayFast.packedGroup 1 0x401f800510ca002401d879f110d002602087490406004426a84e5080a185c03d801900150006003800110fe005c437801b005a173443a400790c6) (ReplayFast.packedGroup 0 0x260054007800310c622144308881000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486810 : (runProg 6 (evenMask 217) (s2486810,get4 s2486810 0) p2486810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h30 h44 h58 h60 h64 h84 h92 h95 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2486810 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z894 84),(R u101 Z1892 101),Z2799⟩,⟨⟨(R u71 Z364 71),(R (R Z4165 u60 60) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1111,(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R u57 Z2929 57) u58 58)⟩,⟨Z523,(R Z1309 u30 30),(R Z2404 u39 39),Z3319⟩,⟨(R u7 Z714 7),(R u95 Z1591 95),Z2630,Z3568⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z940 u3 3) u20 20),(R u101 Z1938 101),(R Z2832 u39 39)⟩,⟨(R u65 Z415 65),(R u7 Z1148 7),(R u37 Z2290 37),(R u57 Z3110 57)⟩,⟨Z567,(R Z1367 u31 31),Z2439,Z3352⟩,⟨Z768,(R u95 Z1634 95),Z2679,Z3616⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3880,(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R u84 Z1017 84) u92 92),Z2053,Z2866⟩,⟨Z456,Z1202,Z2343,(R u122 Z3197 122)⟩,⟨Z628,(R u95 Z1487 95),(R Z2486 u108 108),Z3433⟩,⟨Z796,Z1749,(R u101 Z2729 101),Z3670⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4031 u60 60) u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1053,Z2124,Z2906⟩,⟨Z481,(R u84 Z1225 84),Z2368,(R (R Z3258 u123 123) u125 125)⟩,⟨Z657,Z1542,(R Z2566 u58 58),Z3500⟩,⟨(R u1 Z827 1),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2771,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z902 84),(R u37 Z1906 37),Z2804⟩,⟨(R u71 Z368 71),Z1123,(R u44 Z2225 44),(R u122 (R u121 Z2980 121) 122)⟩,⟨Z531,(R (R Z1313 u30 30) u58 58),Z2412,Z3324⟩,⟨(R u71 Z736 71),(R u95 Z1597 95),(R Z2643 u113 113),Z3574⟩⟩,⟨⟨⟨Z87,Z3854,Z87,Z87⟩,(R u84 Z948 84),Z2011,Z2837⟩,⟨Z440,(R u71 Z1167 71),Z2299,(R u57 Z3117 57)⟩,⟨(R Z594 u108 108),Z1397,(R u44 Z2448 44),Z3382⟩,⟨Z774,(R u95 Z1642 95),(R u84 Z2686 84),Z3632⟩⟩,⟨⟨⟨Z261,Z3884,Z261,Z261⟩,(R (R u84 Z1021 84) u92 92),Z2057,(R Z2881 u64 64)⟩,⟨Z460,(R u84 Z1209 84),Z2347,(R Z3208 u125 125)⟩,⟨Z635,Z1529,(R u57 Z2497 57),Z3446⟩,⟨Z800,Z1754,Z2753,Z3691⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4076 u60 60) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1060,(R Z2142 u58 58),Z2910⟩,⟨Z490,Z1232,Z2372,Z3298⟩,⟨(R Z678 u30 30),Z1550,(R u122 Z2587 122),Z3506⟩,⟨Z864,Z1845,Z2780,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z906 84),(R u37 Z1915 37),Z2808⟩,⟨Z387,Z1127,(R u44 Z2232 44),(R u57 Z3010 57)⟩,⟨(R Z541 u67 67),(R (R Z1335 u89 89) u92 92),Z2420,Z3331⟩,⟨(R u95 (R u71 Z745 71) 95),(R u95 Z1604 95),Z2647,Z3586⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z3868,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,Z958,Z2026,Z2850⟩,⟨Z446,(R u95 (R u71 Z1175 71) 95),(R (R Z2325 u105 105) u125 125),Z3166⟩,⟨(R (R Z598 u92 92) u108 108),Z1447,Z2465,Z3388⟩,⟨Z780,Z1724,Z2700,Z3647⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3974,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1028,(R u57 Z2067 57),Z2887⟩,⟨Z470,(R u84 Z1215 84),Z2356,(R (R Z3234 u31 31) u64 64)⟩,⟨Z644,Z1534,Z2541,Z3454⟩,⟨Z804,(R Z1761 u97 97),Z2760,Z3703⟩⟩,⟨⟨⟨Z334,Z4132,Z334,Z334⟩,(R Z1073 u69 69),(R u44 Z2175 44),(R u57 Z2921 57)⟩,⟨Z499,(R u57 Z1245 57),Z2377,Z3305⟩,⟨Z699,(R u95 Z1582 95),Z2607,Z3531⟩,⟨Z881,Z1867,Z2788,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3828,(R u65 Z64 65),(R u65 Z64 65)⟩,Z917,(R u101 Z1934 101),Z2817⟩,⟨(R u1 Z398 1),(R u7 Z1135 7),(R u44 Z2241 44),(R u57 Z3014 57)⟩,⟨Z547,(R Z1363 u31 31),(R Z2432 u103 103),Z3337⟩,⟨Z758,(R (R (R Z1628 u30 30) u31 31) u64 64),(R (R Z2672 u20 20) u60 60),Z3596⟩⟩,⟨⟨⟨Z182,Z3876,Z182,Z182⟩,(R u84 Z1000 84),(R Z2033 u39 39),Z2859⟩,⟨Z452,Z1191,Z2336,(R (R Z3183 u30 30) u58 58)⟩,⟨Z609,(R (R Z1471 u30 30) u31 31),(R Z2482 u108 108),Z3412⟩,⟨Z790,Z1730,(R u37 Z2712 37),Z3663⟩⟩,⟨⟨⟨Z289,Z4013,Z289,Z289⟩,Z1041,(R u57 Z2080 57),Z2897⟩,⟨Z477,(R u84 Z1221 84),Z2362,Z3245⟩,⟨Z652,Z1538,Z2560,Z3471⟩,⟨(R u1 Z817 1),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2766,Z3710⟩⟩,⟨⟨⟨Z360,(R (R Z4155 u60 60) u124 124),Z360,Z360⟩,Z1080,Z2196,(R u57 Z2925 57)⟩,⟨Z512,(R u57 Z1253 57),Z2388,(R Z3312 u124 124)⟩,⟨Z703,(R u95 Z1586 95),Z2617,Z3547⟩,⟨(R Z885 u20 20),(R u37 Z1876 37),Z2793,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3789,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z895,(R u101 Z1901 101),Z2800⟩,⟨⟨(R u71 Z365 71),(R (R Z4166 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1120,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u122 (R u121 Z2977 121) 122)⟩,⟨Z525,(R (R Z1310 u30 30) u58 58),(R Z2406 u39 39),Z3321⟩,⟨(R u7 Z716 7),(R u95 Z1592 95),Z2639,Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z944 84),(R u101 Z1939 101),Z2833⟩,⟨(R u65 Z418 65),(R u71 Z1161 71),(R u37 Z2291 37),(R u57 Z3111 57)⟩,⟨Z577,(R u95 Z1384 95),(R u44 Z2440 44),Z3353⟩,⟨Z770,(R u95 Z1635 95),(R u84 Z2680 84),Z3617⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3881,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R u84 Z1018 84) u92 92),Z2054,Z2869⟩,⟨Z457,(R Z1203 u20 20),Z2344,(R u122 Z3201 122)⟩,⟨Z629,(R (R Z1498 u89 89) u125 125),(R Z2487 u108 108),Z3437⟩,⟨Z797,Z1751,(R u101 Z2736 101),Z3675⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4047 u60 60) u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1054,Z2126,Z2907⟩,⟨Z482,(R u84 Z1226 84),Z2369,Z3292⟩,⟨Z665,Z1543,(R Z2567 u58 58),Z3501⟩,⟨(R u65 Z840 65),Z1818,Z2772,Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3816,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u84 Z903 84),(R u37 Z1911 37),Z2805⟩,⟨(R u71 Z369 71),Z1124,(R u44 Z2227 44),(R u122 (R u121 Z2981 121) 122)⟩,⟨Z535,(R (R Z1314 u30 30) u58 58),Z2414,Z3325⟩,⟨(R u95 (R u71 Z739 71) 95),(R u95 Z1598 95),(R (R Z2644 u113 113) u123 123),Z3575⟩⟩,⟨⟨⟨Z141,Z3857,Z141,Z141⟩,(R u84 Z950 84),Z2022,Z2839⟩,⟨Z441,(R u95 (R u71 Z1169 71) 95),(R u101 Z2304 101),(R u57 Z3118 57)⟩,⟨(R (R Z595 u92 92) u108 108),Z1400,(R u44 Z2453 44),Z3384⟩,⟨Z775,Z1652,(R u84 Z2689 84),Z3635⟩⟩,⟨⟨⟨Z264,Z3886,Z264,Z264⟩,(R (R u84 Z1022 84) u92 92),(R Z2058 u103 103),(R Z2883 u64 64)⟩,⟨Z462,Z1210,Z2348,Z3211⟩,⟨Z637,Z1530,(R u57 Z2499 57),Z3447⟩,⟨Z801,Z1756,Z2754,Z3696⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4105,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1067,Z2161,Z2911⟩,⟨Z491,(R u57 Z1239 57),Z2373,Z3299⟩,⟨Z693,Z1551,(R Z2590 u113 113),Z3519⟩,⟨Z869,Z1848,Z2781,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,Z907,Z1931,Z2811⟩,⟨(R u1 Z389 1),Z1128,(R u44 Z2234 44),(R u57 Z3011 57)⟩,⟨(R Z544 u67 67),Z1341,Z2421,Z3333⟩,⟨(R u95 (R u71 Z748 71) 95),(R u95 Z1605 95),Z2648,Z3589⟩⟩,⟨⟨⟨Z178,Z3873,Z178,Z178⟩,(R Z969 u67 67),Z2028,(R Z2855 u103 103)⟩,⟨Z447,Z1182,Z2329,(R (R Z3179 u58 58) u64 64)⟩,⟨Z599,(R (R Z1468 u30 30) u31 31),Z2475,Z3390⟩,⟨Z785,Z1726,(R u37 Z2703 37),Z3651⟩⟩,⟨⟨⟨Z284,(R (R Z3977 u60 60) u124 124),Z284,Z284⟩,Z1032,(R u57 Z2070 57),Z2888⟩,⟨Z472,Z1217,Z2358,(R (R Z3235 u31 31) u64 64)⟩,⟨(R Z647 u69 69),Z1535,Z2548,Z3456⟩,⟨Z805,(R Z1763 u97 97),Z2762,Z3706⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z4137 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1075 u69 69),(R u44 Z2177 44),(R u57 Z2922 57)⟩,⟨Z503,(R u57 Z1248 57),Z2380,Z3306⟩,⟨Z700,(R u95 Z1583 95),Z2613,Z3534⟩,⟨Z882,(R Z1868 u108 108),Z2790,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,Z932,(R u101 Z1935 101),Z2824⟩,⟨(R u1 Z402 1),(R u7 Z1139 7),(R u37 Z2278 37),(R u57 Z3015 57)⟩,⟨(R u44 Z559 44),(R Z1364 u31 31),(R Z2434 u103 103),Z3338⟩,⟨Z759,(R (R (R Z1629 u30 30) u31 31) u64 64),Z2674,Z3613⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3877,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1002 84),Z2049,Z2862⟩,⟨Z453,Z1196,Z2339,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z611,(R Z1472 u30 30),(R Z2483 u108 108),Z3424⟩,⟨Z791,Z1732,(R u37 Z2716 37),Z3665⟩⟩,⟨⟨⟨Z290,(R (R Z4014 u60 60) u124 124),Z290,Z290⟩,(R Z1044 u5 5),(R Z2086 u33 33),Z2898⟩,⟨Z478,Z1222,Z2365,(R u95 Z3246 95)⟩,⟨Z653,Z1539,(R Z2562 u58 58),Z3488⟩,⟨(R u1 Z819 1),Z1799,Z2767,Z3712⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4156,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1098 u30 30),Z2214,(R u57 Z2926 57)⟩,⟨(R Z515 u3 3),(R u57 Z1254 57),Z2392,(R Z3316 u124 124)⟩,⟨Z704,(R u95 Z1588 95),Z2618,Z3563⟩,⟨(R Z887 u20 20),(R u37 Z1885 37),Z2794,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,Z897,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2801⟩,⟨(R u71 Z366 71),Z1121,(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2978 121) 122)⟩,⟨Z526,(R (R Z1311 u30 30) u58 58),Z2409,Z3322⟩,⟨(R u7 Z720 7),(R u95 Z1594 95),(R (R Z2641 u113 113) u123 123),Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z945 84),(R u101 Z1940 101),Z2834⟩,⟨(R u65 Z424 65),(R u95 (R u71 Z1163 71) 95),(R u37 Z2294 37),(R u57 Z3112 57)⟩,⟨Z583,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u44 Z2442 44),Z3372⟩,⟨Z771,(R u95 Z1636 95),(R u84 Z2683 84),Z3619⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3882,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u84 Z1019 84),Z2055,Z2875⟩,⟨Z458,(R Z1204 u20 20),Z2345,(R u122 Z3202 122)⟩,⟨Z631,Z1527,(R u57 Z2490 57),Z3443⟩,⟨Z798,Z1752,(R u101 Z2742 101),Z3677⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4062 u60 60) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1056,(R u44 Z2128 44),Z2908⟩,⟨Z483,(R u84 Z1227 84),Z2370,Z3293⟩,⟨(R Z675 u30 30),Z1546,(R u122 Z2584 122),Z3503⟩,⟨(R u65 Z849 65),(R u44 Z1832 44),Z2773,Z3746⟩⟩⟩,⟨⟨⟨⟨Z35,Z3820,Z35,Z35⟩,(R u84 Z904 84),(R u37 Z1912 37),Z2806⟩,⟨(R u71 Z370 71),Z1125,(R u44 Z2228 44),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z538,Z1331,Z2415,Z3327⟩,⟨(R u71 Z740 71),(R u95 Z1600 95),(R Z2645 u123 123),Z3577⟩⟩,⟨⟨⟨Z156,Z3861,Z156,Z156⟩,(R u84 Z952 84),Z2023,Z2841⟩,⟨Z443,(R u95 (R u71 Z1172 71) 95),(R u101 Z2311 101),(R u57 Z3124 57)⟩,⟨(R (R Z596 u92 92) u108 108),Z1406,(R Z2459 u64 64),Z3385⟩,⟨Z777,(R Z1658 u92 92),(R u84 Z2692 84),Z3644⟩⟩,⟨⟨⟨Z267,Z3945,Z267,Z267⟩,Z1023,(R Z2059 u103 103),(R Z2885 u64 64)⟩,⟨Z467,Z1212,Z2349,(R Z3232 u64 64)⟩,⟨Z638,Z1531,(R u57 Z2503 57),Z3449⟩,⟨Z802,Z1758,Z2755,Z3699⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4106,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1070 u69 69),(R (R Z2165 u105 105) u108 108),(R u57 Z2919 57)⟩,⟨Z493,(R u57 Z1242 57),Z2375,Z3300⟩,⟨Z696,(R u95 Z1580 95),Z2594,Z3524⟩,⟨Z871,(R Z1865 u108 108),Z2783,Z3762⟩⟩⟩,⟨⟨⟨⟨Z61,Z3826,Z61,Z61⟩,Z909,(R u101 Z1932 101),Z2813⟩,⟨(R u1 Z392 1),Z1129,(R u44 Z2236 44),(R u57 Z3012 57)⟩,⟨(R Z545 u67 67),Z1361,Z2427,Z3335⟩,⟨(R u71 Z749 71),Z1606,Z2650,Z3591⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3874,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z997 84),Z2030,(R Z2856 u103 103)⟩,⟨Z450,Z1184,Z2332,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z602,(R (R Z1469 u30 30) u31 31),Z2476,Z3397⟩,⟨Z787,Z1728,(R u37 Z2706 37),Z3654⟩⟩,⟨⟨⟨Z285,Z4002,Z285,Z285⟩,Z1034,(R u57 Z2074 57),Z2889⟩,⟨Z473,(R u84 Z1219 84),Z2359,(R (R Z3236 u31 31) u64 64)⟩,⟨(R Z649 u69 69),Z1536,Z2553,Z3458⟩,⟨Z811,Z1765,Z2764,Z3707⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z4144 u60 60) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1076,Z2183,(R u57 Z2923 57)⟩,⟨Z505,(R u57 Z1250 57),Z2382,Z3310⟩,⟨Z701,(R u95 Z1584 95),Z2615,Z3545⟩,⟨Z883,(R Z1869 u108 108),Z2791,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,Z935,(R u101 Z1936 101),(R Z2829 u39 39)⟩,⟨(R u1 Z405 1),(R u7 Z1141 7),(R u37 Z2281 37),(R Z3024 u60 60)⟩,⟨(R u44 Z564 44),Z1365,Z2435,Z3339⟩,⟨Z761,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2676,Z3614⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3878,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1003 84),Z2051,Z2863⟩,⟨Z454,Z1197,Z2341,(R u122 Z3195 122)⟩,⟨(R Z621 u5 5),(R Z1473 u31 31),(R Z2484 u108 108),Z3425⟩,⟨Z794,(R Z1734 u33 33),(R u37 Z2719 37),Z3666⟩⟩,⟨⟨⟨Z293,Z4017,Z293,Z293⟩,(R Z1046 u5 5),Z2117,Z2900⟩,⟨Z479,Z1223,Z2366,(R u95 Z3247 95)⟩,⟨Z654,Z1540,(R Z2563 u58 58),Z3491⟩,⟨(R u1 Z821 1),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2768,Z3713⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z4159 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1101 u30 30),(R (R (R Z2217 u105 105) u108 108) u123 123),(R u57 Z2927 57)⟩,⟨Z520,Z1288,Z2394,Z3317⟩,⟨(R u7 Z707 7),(R u95 Z1589 95),Z2620,Z3564⟩,⟨(R u84 Z891 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2795,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z901 84),Z1905,Z2803⟩,⟨(R u71 Z367 71),Z1122,(R u44 Z2224 44),(R u122 (R u121 Z2979 121) 122)⟩,⟨Z529,(R Z1312 u58 58),Z2411,Z3323⟩,⟨(R u7 Z723 7),(R u95 Z1595 95),(R (R Z2642 u113 113) u123 123),Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z947 84),(R u101 Z1941 101),Z2836⟩,⟨(R (R Z436 u89 89) u105 105),(R u71 Z1165 71),(R u37 Z2296 37),(R u57 Z3116 57)⟩,⟨(R Z593 u92 92),Z1395,(R u44 Z2446 44),Z3375⟩,⟨Z772,(R u95 Z1641 95),Z2685,Z3620⟩⟩,⟨⟨⟨Z247,Z3883,Z247,Z247⟩,(R (R u84 Z1020 84) u92 92),Z2056,(R Z2880 u64 64)⟩,⟨Z459,(R Z1205 u20 20),Z2346,(R u122 Z3203 122)⟩,⟨Z632,Z1528,(R u57 Z2493 57),Z3445⟩,⟨Z799,Z1753,(R (R Z2748 u113 113) u125 125),Z3689⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4075,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1058,(R u44 Z2130 44),Z2909⟩,⟨Z484,Z1228,Z2371,Z3294⟩,⟨(R Z677 u30 30),Z1548,(R u122 Z2585 122),Z3505⟩,⟨(R (R Z859 u89 89) u113 113),Z1841,Z2776,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z905 84),(R u37 Z1913 37),Z2807⟩,⟨Z386,Z1126,(R u44 Z2230 44),(R (R u122 Z2998 122) u124 124)⟩,⟨(R Z540 u67 67),(R u122 Z1334 122),Z2418,Z3328⟩,⟨(R u71 Z742 71),(R u95 Z1603 95),(R (R Z2646 u113 113) u123 123),Z3579⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3866,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z956,Z2025,Z2843⟩,⟨Z444,(R u71 Z1174 71),(R u101 Z2317 101),Z3158⟩,⟨(R (R Z597 u92 92) u108 108),(R (R Z1418 u20 20) u60 60),Z2463,Z3386⟩,⟨Z778,Z1712,(R Z2694 u124 124),Z3645⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z3957 u60 60) u124 124),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1025,(R Z2060 u103 103),Z2886⟩,⟨Z469,(R u84 Z1213 84),Z2351,(R (R Z3233 u31 31) u64 64)⟩,⟨Z641,Z1532,(R Z2511 u33 33),Z3451⟩,⟨Z803,(R Z1760 u97 97),Z2758,Z3701⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z4111 u60 60) u124 124),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1072 u69 69),Z2170,(R u57 Z2920 57)⟩,⟨Z496,(R u57 Z1244 57),Z2376,Z3304⟩,⟨Z697,(R u95 Z1581 95),Z2601,Z3525⟩,⟨Z873,(R Z1866 u108 108),Z2786,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3827,(R u65 Z63 65),(R u65 Z63 65)⟩,Z915,(R u101 Z1933 101),Z2815⟩,⟨(R u1 Z396 1),(R u7 Z1132 7),(R u44 Z2238 44),(R u57 Z3013 57)⟩,⟨Z546,(R Z1362 u31 31),(R Z2430 u103 103),Z3336⟩,⟨(R u95 (R u71 Z751 71) 95),(R (R Z1627 u30 30) u31 31),Z2659,Z3593⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3875,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z999 84),Z2031,(R Z2858 u103 103)⟩,⟨Z451,Z1186,Z2335,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z605,(R (R Z1470 u30 30) u31 31),Z2477,Z3401⟩,⟨Z788,Z1729,(R u37 Z2710 37),Z3661⟩⟩,⟨⟨⟨Z287,Z4011,Z287,Z287⟩,Z1038,(R u57 Z2076 57),Z2896⟩,⟨Z476,(R u84 Z1220 84),Z2361,(R Z3237 u31 31)⟩,⟨(R Z651 u69 69),Z1537,Z2554,Z3469⟩,⟨(R u1 Z814 1),Z1773,Z2765,Z3708⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z4150 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1077,Z2188,(R u57 Z2924 57)⟩,⟨Z509,(R u57 Z1251 57),Z2385,(R Z3311 u124 124)⟩,⟨Z702,(R u95 Z1585 95),Z2616,Z3546⟩,⟨Z884,(R Z1870 u108 108),Z2792,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3832,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z938 u3 3) u20 20),(R u101 Z1937 101),(R Z2830 u39 39)⟩,⟨Z410,(R u7 Z1145 7),(R u37 Z2285 37),(R u57 Z3106 57)⟩,⟨(R u44 Z565 44),(R Z1366 u31 31),(R u44 Z2436 44),Z3341⟩,⟨Z764,(R (R Z1632 u30 30) u64 64),(R u84 Z2677 84),Z3615⟩⟩,⟨⟨⟨Z185,Z3879,Z185,Z185⟩,(R u84 Z1008 84),Z2052,Z2865⟩,⟨Z455,Z1198,Z2342,(R u122 Z3196 122)⟩,⟨(R Z625 u5 5),Z1481,Z2485,Z3427⟩,⟨Z795,(R Z1735 u33 33),Z2722,Z3668⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4025,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1051,(R u44 Z2119 44),Z2901⟩,⟨Z480,Z1224,Z2367,(R u95 Z3257 95)⟩,⟨Z656,Z1541,(R Z2565 u58 58),Z3495⟩,⟨(R u1 Z823 1),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2770,Z3715⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z4162 u60 60) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1102 u30 30),(R (R Z2218 u105 105) u108 108),(R u57 Z2928 57)⟩,⟨Z522,Z1302,Z2401,Z3318⟩,⟨(R u7 Z710 7),(R u95 Z1590 95),Z2626,Z3566⟩,⟨(R u84 Z892 84),(R u101 Z1891 101),Z2798,Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486810 ok2486810)
