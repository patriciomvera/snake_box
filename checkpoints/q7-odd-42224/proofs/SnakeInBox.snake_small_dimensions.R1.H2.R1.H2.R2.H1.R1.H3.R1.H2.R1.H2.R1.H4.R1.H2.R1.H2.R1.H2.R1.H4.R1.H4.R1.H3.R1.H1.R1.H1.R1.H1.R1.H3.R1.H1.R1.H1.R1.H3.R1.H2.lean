import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16912449543) (lf 286739) (lf 286739)) (lf 8560081976655523119240) (lf 123709085524113) (lf 974899)) (node (node (lf 1433745) (lf 12886392896) (lf 1433745) (lf 1433745)) (lf 6863008549520194945170) (lf 14564368585) (lf 140754468831420)) (node (node (lf 819742003734659206) (lf 15034081376) (lf 819742003734659206) (lf 819742003734659206)) (lf 4362592287) (lf 7181492323) (lf 3391797)) (node (lf 6509830161) (lf 8486430125394151096454) (lf 15638012073) (lf 3408231))) (node (node (node (lf 4630618117) (lf 125354795368476) (lf 4630618117) (lf 4630618117)) (lf 1417261) (lf 1744981) (lf 1728691)) (node (node (lf 10805715081) (lf 12482895930) (lf 10805715081) (lf 10805715081)) (lf 12819292311) (lf 68725718605909) (lf 3227907)) (node (node (lf 32437539397651) (lf 125359358771296) (lf 32437539397651) (lf 32437539397651)) (lf 21475368992) (lf 130307766132963) (lf 3342661)) (node (lf 11476967587) (lf 8560262138234951729288) (lf 1941613) (lf 3424627))) (node (node (node (lf 1122439) (lf 125355600674856) (lf 1122439) (lf 1122439)) (lf 1433647) (lf 52232775721031) (lf 2105577)) (node (node (lf 14161240211) (lf 125357211287616) (lf 14161240211) (lf 14161240211)) (lf 105015911211163) (lf 53332690034775) (lf 3260687)) (node (lf 846764701413228692) (lf 1613893) (lf 108203214782563847118798886) (lf 3342673)) (node (lf 99517413499013) (lf 6241787981) (lf 139104127639725) (lf 3473791))) (node (node (node (lf 900812293645844612) (lf 138550008840236) (lf 900812293645844612) (lf 900812293645844612)) (lf 97318390276241) (lf 5973401685) (lf 16846119099)) (node (node (lf 99516339626131) (lf 15436636262) (lf 99516339626131) (lf 99516339626131)) (lf 139100906021021) (lf 53332555800609) (lf 3490077)) (node (lf 10671579287) (lf 125908377247941) (lf 57731273498665) (lf 3211615)) (node (lf 127005875364007) (lf 778319) (lf 7449927727) (lf 1105987)))) (node (node (node (node (lf 1335429) (lf 98966515908636) (lf 1335429) (lf 1335429)) (lf 32438613270563) (lf 1728595) (lf 811091)) (node (node (lf 1695903) (lf 1491023) (lf 1695903) (lf 1695903)) (lf 169328347856916) (lf 6241869907) (lf 1720442135784570974)) (node (node (lf 2214780937) (lf 15436734566) (lf 2214780937) (lf 2214780937)) (lf 106115691405487) (lf 15369789603) (lf 3522869)) (node (lf 123705863954589) (lf 44535120437257) (lf 7315742763) (lf 3539303))) (node (node (node (lf 13221568645) (lf 98967321215016) (lf 13221568645) (lf 13221568645)) (lf 97318390292621) (lf 12544200349672429731860) (lf 974935)) (node (node (lf 14027071633) (lf 123157785346106) (lf 14027071633) (lf 14027071633)) (lf 1581239) (lf 68725987057749) (lf 3350935)) (node (node (lf 102814874558611) (lf 138553766936676) (lf 102814874558611) (lf 102814874558611)) (lf 141300197744801) (lf 130307766132933) (lf 3375433)) (node (lf 12013854883) (lf 12175328519692063703106) (lf 59930565189677) (lf 3219847))) (node (node (node (lf 1122313) (lf 12215222316) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 103367511405016791359471638) (lf 2056315)) (node (node (lf 5704425491) (lf 13423370312) (lf 5704425491) (lf 5704425491)) (lf 9224227824150620029082) (lf 6376087639) (lf 3227925)) (node (lf 2214846487) (lf 46734143692805) (lf 128108608643271) (lf 3473749)) (node (lf 6641602578041397330052) (lf 5167947789) (lf 139104127393965) (lf 10470088732))) (node (node (node (lf 42334217805837) (lf 12080144436) (lf 42334217805837) (lf 42334217805837)) (lf 3959857203) (lf 53332287332425) (lf 208915598884972)) (node (node (lf 117108525670533) (lf 13893173320) (lf 117108525670533) (lf 117108525670533)) (lf 139101174472861) (lf 12986944728738332016672) (lf 3408169)) (node (lf 14966841503) (lf 8412670172896167502018) (lf 7047258185) (lf 3440993)) (node (lf 8486322024707362447494) (lf 1827023) (lf 7449976937) (lf 1695751)))) (node (node (node (node (lf 1335443) (lf 10469531676) (lf 1335443) (lf 1335443)) (lf 10994520702001000833058) (lf 6107619411) (lf 2056439)) (node (node (lf 1140957193) (lf 15033876576) (lf 1140957193) (lf 1140957193)) (lf 12148170917) (lf 16846151899) (lf 1720439936224313406)) (node (node (lf 5972959241) (lf 123159530176596) (lf 5972959241) (lf 5972959241)) (lf 864796144299262110) (lf 8634112179769926238370) (lf 3408193)) (node (lf 864779649745649808) (lf 99135754527523827993837576) (lf 16846266603) (lf 3375473))) (node (node (node (lf 11074183301) (lf 11274838056) (lf 11074183301) (lf 11074183301)) (lf 130304812884133) (lf 119311307530437) (lf 2023607)) (node (node (lf 1812127763) (lf 12885450816) (lf 1812127763) (lf 1812127763)) (lf 1482921) (lf 68725987057693) (lf 3514795)) (node (lf 981886983952621714) (lf 565315) (lf 1062977070778040516) (lf 3490121)) (node (lf 95119098552483) (lf 1794255) (lf 7315693613) (lf 3441021))) (node (node (node (lf 4899086345) (lf 109962706092076) (lf 4899086345) (lf 4899086345)) (lf 12819226795) (lf 8191327264458147414166) (lf 8389615675)) (node (node (lf 5704491029) (lf 14228676692) (lf 5704491029) (lf 5704491029)) (lf 106115557187757) (lf 123710025162911) (lf 3408153)) (node (lf 4228112411) (lf 97926090784102505085681668) (lf 9076870068535266394278) (lf 3408215)) (node (lf 1368103) (lf 14027432077) (lf 7449960551) (lf 12080021511))) (node (node (node (lf 95118293049477) (lf 13893009460) (lf 95118293049477) (lf 95118293049477)) (lf 12550840499) (lf 12691792317210438565960) (lf 141304224768237)) (node (node (lf 954862087049461892) (lf 125357748158536) (lf 954862087049461892) (lf 954862087049461892)) (lf 139100905906333) (lf 1013431976446263456) (lf 3522857)) (node (lf 6509830175) (lf 8412670172895966150788) (lf 15638257893) (lf 3539297)) (node (lf 1333122667058085896) (lf 5436448841) (lf 202317522370664) (lf 14362001415)))) (node (node (node (node (lf 1089541) (lf 13892812828) (lf 1089541) (lf 1089541)) (lf 129205167038635) (lf 14698602707) (lf 2056403)) (node (node (lf 5436088337) (lf 105565599039546) (lf 5436088337) (lf 5436088337)) (lf 846776247694688404) (lf 1126021967331868826) (lf 17248821441)) (node (node (lf 1261056276323024904) (lf 123159664394326) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 21475369022) (lf 1603340847951945826) (lf 3522881)) (node (lf 1335331) (lf 128107132035269) (lf 16040943787) (lf 3482023))) (node (node (node (lf 73735) (lf 13892911144) (lf 73735) (lf 73735)) (lf 8707655931444491223180) (lf 972894631594852500) (lf 2105591)) (node (node (lf 12013707411) (lf 13893107776) (lf 12013707411) (lf 12013707411)) (lf 11585104751532957909034) (lf 105180088500219139439820828) (lf 3326221)) (node (lf 88521223397517) (lf 1614019) (lf 1062977070777794724) (lf 3244363)) (node (lf 125906229436579) (lf 1925339) (lf 68726792429613) (lf 3359103))) (node (node (node (lf 110512261111941) (lf 117659287601196) (lf 110512261111941) (lf 110512261111941)) (lf 16040583343) (lf 9076798001593970114710) (lf 16980599019)) (node (node (lf 29139004465157) (lf 15033983072) (lf 29139004465157) (lf 29139004465157)) (lf 103916399665309) (lf 1843297) (lf 3522841)) (node (lf 6375858207) (lf 112713432342661) (lf 9076870067985174806694) (lf 3227993)) (node (lf 96218610196643) (lf 1062963875027648652) (lf 7449927727) (lf 12482723847))) (node (node (node (lf 253969) (lf 125356405981236) (lf 253969) (lf 253969)) (lf 12282388643) (lf 15101272279) (lf 140754468946156)) (node (node (lf 5838725143) (lf 14228774996) (lf 5838725143) (lf 5838725143)) (lf 9298023808193998979228) (lf 1859683) (lf 3440941)) (node (lf 6509830173) (lf 98531217785703672605851654) (lf 15638257833) (lf 3457381)) (node (lf 11342766245) (lf 5436416017) (lf 202317388120144) (lf 15301640199))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912539772) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1400875) (lf 1008921229322191048) (lf 1007715)) (node (node (lf 1695889) (lf 1491011) (lf 1695889) (lf 1695889)) (lf 1482805) (lf 15101272265) (lf 7986864191)) (node (node (lf 963857191810515078) (lf 15301640271) (lf 963857191810515078) (lf 963857191810515078)) (lf 4228341807) (lf 6913024035) (lf 3424565)) (node (lf 6510092321) (lf 8486466157489704943750) (lf 1049465172316979368) (lf 3424615))) (node (node (node (lf 4630683653) (lf 126454307012636) (lf 4630683653) (lf 4630683653)) (lf 164929764409356) (lf 51132995624981) (lf 1126035161941164210)) (node (node (lf 11879456905) (lf 13893058618) (lf 11879456905) (lf 11879456905)) (lf 12282290327) (lf 51133398294557) (lf 3252619)) (node (node (lf 50031738724379) (lf 126458870415456) (lf 50031738724379) (lf 50031738724379)) (lf 12953575601) (lf 128108474425541) (lf 3211591)) (node (lf 12013838499) (lf 8560262142083443769480) (lf 7315742821) (lf 3252619))) (node (node (node (lf 1237127) (lf 126455112319016) (lf 1237127) (lf 1237127)) (lf 4228243495) (lf 47834326425623) (lf 2105561)) (node (node (lf 7748434236364146507923) (lf 126456722931776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 138001528610971) (lf 6510338139) (lf 3326223)) (node (lf 846764701413228684) (lf 46734412161093) (lf 108203214755541699262988326) (lf 3375445)) (node (lf 125906229502117) (lf 7315529805) (lf 139104127590605) (lf 3506559))) (node (node (node (lf 24740152582149) (lf 12215287860) (lf 24740152582149) (lf 24740152582149)) (lf 106114751766673) (lf 53332287348809) (lf 1135045110511911098)) (node (node (lf 117108525670547) (lf 16912449603) (lf 117108525670547) (lf 117108525670547)) (lf 139101174472885) (lf 53332555735073) (lf 3211559)) (node (lf 12819095707) (lf 117111747289221) (lf 7047274569) (lf 3342687)) (node (lf 6715398561535624495238) (lf 909391) (lf 131407344877774) (lf 1597575)))) (node (node (node (node (lf 1597573) (lf 12215091228) (lf 1597573) (lf 1597573)) (lf 58826892337187) (lf 5839167571) (lf 811059)) (node (node (lf 1695919) (lf 1695926) (lf 1695919) (lf 1695919)) (lf 169328347856916) (lf 6376087579) (lf 1720442135784570942)) (node (node (lf 2214764553) (lf 16912449615) (lf 2214764553) (lf 2214764553)) (lf 106115691405471) (lf 15772475619) (lf 3359035)) (node (lf 106113677893777) (lf 48933703852041) (lf 109412288176133265261609002) (lf 3359083))) (node (node (node (lf 10000375941) (lf 12215189544) (lf 10000375941) (lf 10000375941)) (lf 95119232770189) (lf 12544182333624451366932) (lf 7986798679)) (node (node (lf 14027202705) (lf 125356808634426) (lf 14027202705) (lf 14027202705)) (lf 1499305) (lf 53332555767837) (lf 3416479)) (node (node (lf 120409073885339) (lf 138553901154406) (lf 120409073885339) (lf 120409073885339)) (lf 12953559201) (lf 130307766132901) (lf 3408201)) (node (lf 15235080355) (lf 1695949) (lf 68726792478765) (lf 3375485))) (node (node (node (lf 2751537157) (lf 102266124582956) (lf 2751537157) (lf 2751537157)) (lf 12819243183) (lf 103367511432038939215052822) (lf 1024123)) (node (node (lf 46732801122323) (lf 1695811) (lf 46732801122323) (lf 46732801122323)) (lf 9224227824150619963546) (lf 6376054815) (lf 3227927)) (node (lf 4228128799) (lf 55530236715013) (lf 128108608413863) (lf 3490133)) (node (lf 8412526040113757855906) (lf 7315628109) (lf 1067481769849749676) (lf 11274616839))) (node (node (node (lf 9887797112474236461060) (lf 13087703092) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3557187619) (lf 6510288981) (lf 208915598884956)) (node (node (lf 117110136348821) (lf 116561655005256) (lf 117110136348821) (lf 117110136348821)) (lf 103915996946589) (lf 12986944727638820388896) (lf 3424553)) (node (lf 1318945) (lf 7822338331541218279556) (lf 7047258153) (lf 3473761)) (node (lf 1384489) (lf 1958095) (lf 7449976913) (lf 1695879)))) (node (node (node (node (lf 1597587) (lf 13087506460) (lf 1597587) (lf 1597587)) (lf 10994736881380318601250) (lf 14430150867) (lf 2023651)) (node (node (lf 5435957261) (lf 15302312036) (lf 5435957261) (lf 5435957261)) (lf 12685058213) (lf 14967070875) (lf 17249050849)) (node (node (lf 1261025489326342152) (lf 125358553464916) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 864796144030826654) (lf 1876069) (lf 3440961)) (node (lf 1008911880453079196) (lf 99135754527527676485877768) (lf 15906726059) (lf 3408241))) (node (node (node (lf 13221666949) (lf 13087604776) (lf 13221666949) (lf 13221666949)) (lf 130303739076749) (lf 117112149942421) (lf 16577781975)) (node (node (lf 82814444134824463330082835) (lf 13087801408) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1581225) (lf 68725718556749) (lf 3547567)) (node (lf 1286173) (lf 581699) (lf 1062977070778040484) (lf 3539273)) (node (lf 125905424130211) (lf 1925327) (lf 8389501005) (lf 3473789))) (node (node (node (lf 40134926016521) (lf 11543371820) (lf 40134926016521) (lf 40134926016521)) (lf 16040452267) (lf 9076798002144061571222) (lf 1007723)) (node (node (lf 3556941829) (lf 14362001475) (lf 3556941829) (lf 3556941829)) (lf 106115557187741) (lf 1008928926708908190) (lf 3424537)) (node (lf 6375596059) (lf 97926681079912863791333380) (lf 8781695141208057757862) (lf 3424599)) (node (lf 56627600613411) (lf 15906480325) (lf 909419) (lf 12080701492))) (node (node (node (lf 112711552966797) (lf 116560312827956) (lf 112711552966797) (lf 112711552966797)) (lf 12148170915) (lf 123709622509781) (lf 141304224768189)) (node (node (lf 1237015) (lf 126457259802696) (lf 1237015) (lf 1237015)) (lf 7084401006900703232156) (lf 1153045214564909216) (lf 3195179)) (node (lf 53330676293663) (lf 1630279) (lf 128108608659657) (lf 3375461)) (node (lf 1333122667058085896) (lf 6510223437) (lf 1657385143260479568) (lf 14362402902)))) (node (node (node (node (lf 872488965) (lf 116558702215196) (lf 872488965) (lf 872488965)) (lf 129205167022243) (lf 14430134419) (lf 2056371)) (node (node (lf 10035389081661512712200) (lf 12482797626) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 12282388647) (lf 53332555817045) (lf 141304157438144)) (node (node (lf 1261056276323008520) (lf 125358687682646) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 175926223028256) (lf 1603338648727339076) (lf 3547567)) (node (lf 2886000675) (lf 8560262142083443769540) (lf 15772442795) (lf 3506545))) (node (node (node (lf 188423) (lf 116559507521576) (lf 188423) (lf 188423)) (lf 8707709976289488486540) (lf 117112082825364) (lf 2023657)) (node (node (lf 14161191059) (lf 116561118134336) (lf 14161191059) (lf 14161191059)) (lf 11585104751532957909018) (lf 105181121531399715726917660) (lf 3162383)) (node (lf 86322065875085) (lf 1630403) (lf 1892455) (lf 3260747)) (node (lf 125905692598437) (lf 1053962173398220994) (lf 59930162339885) (lf 3383707))) (node (node (node (lf 110512261177481) (lf 123156845821996) (lf 110512261177481) (lf 110512261177481)) (lf 8781505959783715651750) (lf 1777753) (lf 16980599003)) (node (node (lf 46732801187861) (lf 15301640259) (lf 46732801187861) (lf 46732801187861)) (lf 139100906021045) (lf 53332690051153) (lf 3195163)) (node (lf 10805829787) (lf 125908377215173) (lf 1908841) (lf 3359067)) (node (lf 127004935774371) (lf 1695823) (lf 909359) (lf 12483354682))) (node (node (node (lf 647185) (lf 126455917625396) (lf 647185) (lf 647185)) (lf 12282388627) (lf 14564384969) (lf 1153060609606910140)) (node (node (lf 10256777031044682629126) (lf 14362001487) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1564735) (lf 6913040483) (lf 3457325)) (node (lf 35736342732817) (lf 98531217821735768159698950) (lf 15638241481) (lf 3506533)) (node (lf 11879653543) (lf 6510223377) (lf 1007735) (lf 15301927012))))) (node (node (node (node (node (lf 1106053) (lf 92369446043676) (lf 1106053) (lf 1106053)) (lf 32438747504683) (lf 941365585509941392) (lf 1007699)) (node (node (lf 1302663) (lf 1597622) (lf 1302663) (lf 1302663)) (lf 169328347856916) (lf 1794139) (lf 7986733119)) (node (node (lf 2214780949) (lf 15302516836) (lf 2214780949) (lf 2214780949)) (lf 4228341791) (lf 15504023779) (lf 3473717)) (node (lf 53330676293649) (lf 1646665) (lf 1925227) (lf 3457383))) (node (node (node (lf 10000343173) (lf 138548935098396) (lf 10000343173) (lf 10000343173)) (lf 164933992292394) (lf 51132995510293) (lf 2023543)) (node (node (lf 14026940553) (lf 116560715481146) (lf 14026940553) (lf 14026940553)) (lf 9076653868811560468630) (lf 68725718605853) (lf 3285391)) (node (node (lf 10404368998033204142098) (lf 138553498501216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953575585) (lf 130307497681061) (lf 3227975)) (node (lf 15235063971) (lf 8560262142083443753096) (lf 8389501035) (lf 3449251))) (node (node (node (lf 1368199) (lf 138549740404776) (lf 1368199) (lf 1368199)) (lf 7449468967) (lf 103367511432038939215151174) (lf 1908953)) (node (node (lf 1220629) (lf 138551351017536) (lf 1220629) (lf 1220629)) (lf 7010609527555859234970) (lf 6510338135) (lf 3457297)) (node (lf 846763051944411276) (lf 55530505183301) (lf 108203214782563847118569510) (lf 3391829)) (node (lf 125905692565637) (lf 6241755205) (lf 139104127590573) (lf 3539327))) (node (node (node (lf 24740957921293) (lf 102266661453876) (lf 24740957921293) (lf 24740957921293)) (lf 864788446912512144) (lf 6510288983) (lf 2072701)) (node (node (lf 117110136283283) (lf 16913031292) (lf 117110136283283) (lf 117110136283283)) (lf 106115557073053) (lf 12986944728738600517712) (lf 3227943)) (node (lf 14966579355) (lf 125907840311429) (lf 7047274537) (lf 3375457)) (node (lf 8486285992611741450374) (lf 1712335) (lf 131407344681134) (lf 13422362631)))) (node (node (node (node (lf 1204359) (lf 102265050841116) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 6107603027) (lf 679987)) (node (node (lf 927837191354318982) (lf 14228570196) (lf 927837191354318982) (lf 927837191354318982)) (lf 169328347856916) (lf 104576584825608357357961242) (lf 1720442135784439870)) (node (node (lf 5972959253) (lf 16913129596) (lf 5972959253) (lf 5972959253)) (lf 105015911309487) (lf 15504007331) (lf 3350935)) (node (lf 123705863938193) (lf 57729796874249) (lf 16040960235) (lf 3391851))) (node (node (node (lf 11074117765) (lf 102265856147496) (lf 11074117765) (lf 11074117765)) (lf 130303739125925) (lf 12544200348022960848916) (lf 2023655)) (node (node (lf 7674638256168252833928) (lf 126456320278586) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953493673) (lf 68725987057741) (lf 3449251)) (node (lf 120409073868947) (lf 17248559293) (lf 128108474179749) (lf 3424585)) (node (lf 15235113123) (lf 1794253) (lf 8389501029) (lf 3391869))) (node (node (node (lf 4899020805) (lf 105564659515436) (lf 4899020805) (lf 4899020805)) (lf 16040468655) (lf 119311441748167) (lf 8389615723)) (node (node (lf 1946329093) (lf 1695939) (lf 1946329093) (lf 1946329093)) (lf 9224218816401005428890) (lf 105784551419033653416149022) (lf 3277079)) (node (lf 6375612447) (lf 55531042086981) (lf 127008828350631) (lf 3539285)) (node (lf 8412526037914533249156) (lf 14027432133) (lf 1135037413930401964) (lf 11275395112))) (node (node (node (lf 9887797121271134789636) (lf 109963242962996) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3557187603) (lf 5973385289) (lf 1711436586065690716)) (node (node (lf 117110136283269) (lf 117661166649416) (lf 117110136283269) (lf 117110136283269)) (lf 139100905971885) (lf 141302345490641) (lf 3457321)) (node (lf 35736342749213) (lf 8412634141899923931268) (lf 57731139051561) (lf 3490145)) (node (lf 162730472685576) (lf 1712209) (lf 7449944145) (lf 14227767303)))) (node (node (node (node (lf 1597603) (lf 109961632350236) (lf 1597603) (lf 1597603)) (lf 102816082665643) (lf 14698586323) (lf 2023635)) (node (node (lf 2214731785) (lf 15436529766) (lf 2214731785) (lf 2214731785)) (lf 12685058197) (lf 14698569883) (lf 17249050817)) (node (node (lf 1261056276323024916) (lf 126458065109076) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 1581121) (lf 59930162520133) (lf 3473729)) (node (lf 1008911880453079184) (lf 99135754527527676485861384) (lf 16040943843) (lf 3441009))) (node (node (node (lf 13221798021) (lf 109962437656616) (lf 13221798021) (lf 13221798021)) (lf 6936768500368374268044) (lf 118761551708356) (lf 16577781943)) (node (node (lf 10134659219) (lf 109964048269376) (lf 10134659219) (lf 10134659219)) (lf 105565331554472) (lf 68725718556701) (lf 3178765)) (node (lf 10478164982626875818004) (lf 680003) (lf 1044961022799544484) (lf 3162443)) (node (lf 99517413499043) (lf 1794243) (lf 8389500973) (lf 3506557))) (node (node (node (lf 4899282953) (lf 13892943916) (lf 4899282953) (lf 4899282953)) (lf 12819226791) (lf 9076770979996205891734) (lf 1007707)) (node (node (lf 5704425477) (lf 14362894422) (lf 5704425477) (lf 5704425477)) (lf 139101174472891) (lf 1008928926440472734) (lf 3473689)) (node (lf 4228112407) (lf 117111747322053) (lf 9076843046387410583718) (lf 3490135)) (node (lf 56628003282983) (lf 13758931085) (lf 7449960495) (lf 1490951))) (node (node (node (lf 918828891648401540) (lf 117659824472116) (lf 918828891648401540) (lf 918828891648401540)) (lf 12148170899) (lf 119311441764553) (lf 139105067180221)) (node (node (lf 2080563219) (lf 138551887888456) (lf 2080563219) (lf 2080563219)) (lf 9298023808194401697964) (lf 1153045214564843680) (lf 3244331)) (node (lf 2214830097) (lf 56630687899719) (lf 128108608659625) (lf 3391845)) (node (lf 1333122667058085896) (lf 6510223433) (lf 202317522370640) (lf 15033171975)))) (node (node (node (node (lf 1409359877) (lf 117658213859356) (lf 1409359877) (lf 1409359877)) (lf 1053937981860438178) (lf 14698569875) (lf 1859795)) (node (node (lf 10805715085) (lf 13087752250) (lf 10805715085) (lf 10805715085)) (lf 12282388631) (lf 68725987057755) (lf 3187075)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (lf 175926223028256) (lf 1603340847750594628) (lf 3178821)) (node (lf 6644129827) (lf 7969930299079227113608) (lf 16846250155) (lf 3539313))) (node (node (node (lf 319495) (lf 117659019165736) (lf 319495) (lf 319495)) (lf 8707709974640019669132) (lf 118761551593620) (lf 2023641)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 11585104749883086422042) (lf 105181121517887267174711324) (lf 3211535)) (node (lf 103914386186389) (lf 1728707) (lf 61029808136231) (lf 3342667)) (node (lf 125906229469349) (lf 1679437) (lf 139104127639781) (lf 3408255))) (node (node (node (lf 756683911430455428) (lf 125355869110316) (lf 756683911430455428) (lf 756683911430455428)) (lf 97318524526761) (lf 53332287348821) (lf 16980598971)) (node (node (lf 46732801122309) (lf 15302418532) (lf 46732801122309) (lf 46732801122309)) (lf 103916399599773) (lf 53332690051105) (lf 3326235)) (node (lf 12819112095) (lf 117111478853765) (lf 7047274597) (lf 3277149)) (node (lf 127005338427555) (lf 663631) (lf 7449960551) (lf 12885426183))) (node (node (node (lf 9961593105864873607174) (lf 138550545711156) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12550824099) (lf 123709622493385) (lf 140754468946108)) (node (node (lf 118209782145171) (lf 14362992726) (lf 118209782145171) (lf 118209782145171)) (lf 4362592315) (lf 7181475939) (lf 3522861)) (node (lf 53330676293661) (lf 127008023060679) (lf 15638241449) (lf 3539301)) (node (lf 11342749833) (lf 101553310987325458780586000) (lf 974947) (lf 15435874311))))) (node (node (node (node (node (lf 1204357) (lf 94568469331996) (lf 1204357) (lf 1204357)) (lf 58827026571307) (lf 1008921229322190992) (lf 1007667)) (node (node (lf 1433759) (lf 13423263816) (lf 1433759) (lf 1433759)) (lf 20669964338) (lf 6376104027) (lf 7449862207)) (node (node (lf 1543675913) (lf 15435874383) (lf 1543675913) (lf 1543675913)) (lf 106115691405495) (lf 15772459235) (lf 3506485)) (node (lf 106113677910173) (lf 44535120453641) (lf 7449976939) (lf 3506535))) (node (node (node (lf 11074084997) (lf 94569274638376) (lf 11074084997) (lf 11074084997)) (lf 164933992292364) (lf 12544200349672429731908) (lf 974951)) (node (node (lf 11879587985) (lf 117660227125306) (lf 11879587985) (lf 11879587985)) (lf 1499317) (lf 53332555767885) (lf 3326211)) (node (node (lf 102815008792731) (lf 126459138850916) (lf 102815008792731) (lf 102815008792731)) (lf 17248559295) (lf 125909316706469) (lf 3342663)) (node (lf 11476983971) (lf 876621) (lf 7315742765) (lf 3187075))) (node (node (node (lf 1630343) (lf 98967589650476) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 103367511432038939215151126) (lf 140753999036632)) (node (node (lf 3556941843) (lf 13422362691) (lf 3556941843) (lf 3556941843)) (lf 9224227824150620029098) (lf 6510338079) (lf 3490067)) (node (lf 846764701413179532) (lf 55531042054213) (lf 108203214782563297027211302) (lf 3424597)) (node (lf 125906229436549) (lf 7315497029) (lf 130307497500845) (lf 10469212167))) (node (node (node (lf 24740957888517) (lf 105565196386356) (lf 24740957888517) (lf 24740957888517)) (lf 1466419) (lf 5973401673) (lf 1711436586065690716)) (node (node (lf 99516339626117) (lf 13422420040) (lf 99516339626117) (lf 99516339626117)) (lf 139101174472877) (lf 12986944728738600517664) (lf 3375401)) (node (lf 14966579351) (lf 125908377182341) (lf 57731273269289) (lf 3408225)) (node (lf 8486322021408760414342) (lf 1695943) (lf 131407076245678) (lf 13422878792)))) (node (node (node (node (lf 1335431) (lf 105563585773596) (lf 1335431) (lf 1335431)) (lf 58827831861283) (lf 5704933395) (lf 13651140118577370775602)) (node (node (lf 1187857) (lf 14362787926) (lf 1187857) (lf 1187857)) (lf 20669964308) (lf 14967070931) (lf 1720442135247568958)) (node (node (lf 5972860937) (lf 117661971955796) (lf 5972860937) (lf 5972860937)) (lf 105015911309471) (lf 15772442787) (lf 3375425)) (node (lf 123708011454621) (lf 99135754527527676485877828) (lf 15906726115) (lf 3285391))) (node (node (node (lf 13221601413) (lf 105564391079976) (lf 13221601413) (lf 13221601413)) (lf 130304007577765) (lf 12544200349672429617172) (lf 2023639)) (node (node (lf 1543675923) (lf 138550948364346) (lf 1543675923) (lf 1543675923)) (lf 1581237) (lf 53332555702301) (lf 3482023)) (node (lf 981871590655615122) (lf 9445602264933595480224) (lf 130307497435301) (lf 3457353)) (node (lf 8338730055520019054755) (lf 1925325) (lf 7315693645) (lf 3416479))) (node (node (node (lf 2751602697) (lf 11543273516) (lf 2751602697) (lf 2751602697)) (lf 11745452199) (lf 9076798002144061571270) (lf 8389615707)) (node (node (lf 3557007381) (lf 14227767363) (lf 3557007381) (lf 3557007381)) (lf 9224227823600260169882) (lf 123710025195735) (lf 3375385)) (node (lf 2080595991) (lf 55531042021381) (lf 9076870068535266394310) (lf 3359063)) (node (lf 8412526040113757855876) (lf 15906513101) (lf 1957999) (lf 11543085063))) (node (node (node (lf 95118293082253) (lf 12080242740) (lf 95118293082253) (lf 95118293082253)) (lf 3959840803) (lf 6510288969) (lf 208915598770268)) (node (node (lf 810733704834072708) (lf 123158724870216) (lf 810733704834072708) (lf 810733704834072708)) (lf 139100905971869) (lf 1153045214564909264) (lf 3506473)) (node (lf 4362346527) (lf 8412670170696942895236) (lf 7047028777) (lf 3514795)) (node (lf 162734700568614) (lf 53331750395977) (lf 1657385143260479568) (lf 14228185172)))) (node (node (node (node (lf 873787397950718084) (lf 10469629980) (lf 873787397950718084) (lf 873787397950718084)) (lf 102815948431523) (lf 14295916691) (lf 2056419)) (node (node (lf 5435957257) (lf 16912924796) (lf 5435957257) (lf 5435957257)) (lf 12148056213) (lf 16846119067) (lf 141304224555201)) (node (node (lf 1261056275651919880) (lf 138552693194836) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 175926223028256) (lf 13134568226422340206660) (lf 3506497)) (node (lf 1008911880453062800) (lf 128107132035271) (lf 16846282987) (lf 3457393))) (node (node (node (lf 1105927) (lf 11274936360) (lf 1105927) (lf 1105927)) (lf 8707709976289488486564) (lf 118761551708308) (lf 16577650871)) (node (node (lf 10403094675) (lf 12885549120) (lf 10403094675) (lf 10403094675)) (lf 1531963) (lf 68725718491165) (lf 3244301)) (node (lf 88521223397525) (lf 811075) (lf 1062975421309026468) (lf 3195211)) (node (lf 125905692565667) (lf 1925315) (lf 7315497005) (lf 3539325))) (node (node (node (lf 110510650499205) (lf 116559775957036) (lf 110510650499205) (lf 110510650499205)) (lf 16040452263) (lf 9076798002144061472918) (lf 1007675)) (node (node (lf 5704687637) (lf 15033172035) (lf 5704687637) (lf 5704687637)) (lf 103916399665325) (lf 1004422578034032798) (lf 3490073)) (node (lf 6375596055) (lf 125907840344261) (lf 9076870068535266164902) (lf 3539287)) (node (lf 10847144907794593103878) (lf 15906480269) (lf 909415) (lf 1491079))) (node (node (node (lf 139271) (lf 123157382692916) (lf 139271) (lf 139271)) (lf 12550856883) (lf 14564384981) (lf 141304224653501)) (node (node (lf 5838659603) (lf 14227767375) (lf 5838659603) (lf 5838659603)) (lf 9298023808194401632412) (lf 1153045214162190496) (lf 3391789)) (node (lf 4362346525) (lf 98530627489893313900199942) (lf 15638257865) (lf 3424613)) (node (lf 162734700568584) (lf 53331750363153) (lf 202317522337872) (lf 15033491552)))) (node (node (node (node (lf 4630585349) (lf 123155772080156) (lf 4630585349) (lf 4630585349)) (lf 1053944579064422562) (lf 8043744303020015894674) (lf 1859763)) (node (node (lf 14026940557) (lf 109963645616186) (lf 14026940557) (lf 14026940557)) (lf 12819292327) (lf 53332555816989) (lf 3195139)) (node (node (lf 32437673631771) (lf 138552827412566) (lf 32437673631771) (lf 32437673631771)) (lf 175926223028256) (lf 1603340847951945796) (lf 3227973)) (node (lf 11208532131) (lf 8560226109437932765320) (lf 9224444023324234498218) (lf 3359091))) (node (node (node (lf 581639) (lf 123156577386536) (lf 581639) (lf 581639)) (lf 8707709976289488437388) (lf 1761367) (lf 17248887001)) (node (node (lf 12013723795) (lf 123158187999296) (lf 12013723795) (lf 12013723795)) (lf 94905178124557991190806554) (lf 1826911) (lf 3244303)) (node (lf 103914654638229) (lf 1859779) (lf 108203214782563847118798918) (lf 3178833)) (node (lf 125905424130181) (lf 5436448837) (lf 130307900350637) (lf 3441023))) (node (node (node (lf 900799099506311300) (lf 126455380754476) (lf 900799099506311300) (lf 900799099506311300)) (lf 106114751783085) (lf 48934106603593) (lf 16846250171)) (node (node (lf 83418980840616371454885892) (lf 15435874371) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 139100906021037) (lf 53332689952801) (lf 3391773)) (node (lf 14966595743) (lf 125907571875973) (lf 57731273498697) (lf 3342685)) (node (lf 127005875298467) (lf 647239) (lf 7449960495) (lf 12886007872))) (node (node (node (lf 1302673) (lf 12483739706) (lf 1302673) (lf 1302673)) (lf 12550824083) (lf 15101272277) (lf 139105000063164)) (node (node (lf 118209782210711) (lf 15033172047) (lf 118209782210711) (lf 118209782210711)) (lf 4362592303) (lf 6778806307) (lf 3375413)) (node (lf 4362346513) (lf 7896134315035445444742) (lf 128108474212521) (lf 3359079)) (node (lf 15637749925) (lf 123709085556937) (lf 974931) (lf 15436144742))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cf64af842887531cf41d44adf85121c040894add88d6035c1424adb84e20b5c14c4ad98ad607da56bc1d105492b5652e832095a7168433f4ad1882611d421b4acf88fa10f2566c3f707252b2e21c8ac98c420a62563c76909d519b6303860b0cda2b163bc851893a3102c22f83470856274428b4ac38a02140c49b4ac1895210a255fc60508512a361a38a8c939b0a2c30684288ddb27343764abd8cda286e50d8428957707440fa4ab98cd226342fc4ab78afa14d255ac26304be02324edc17909d51de64ed8778953711bc54d4a7588de29d236cc5ad0cd11b4e3d286d28d671acc36c46bd8d7a01f2559c9310e550a16142870102352ac61ba8aaf89f614fa0b2c61909ee0f3421a413182ca04c2556c5770c8d2aae039823c8d5f1abc3764aa980fa1cfc3d386ba954f0f3c3404aa5928607da375c7a50dd52a8e0688a74954326542754a9f83ee0c7c4a1c9430dd52a764a1872c95370fd427547398e720ea253fc17706350c4604083109323264453f4a9983062a5e02a81f7152b046c549c6ed0f321b52548c51f151f1dd43744a8d89f6145a545c3470ad2147a544c1d103dd2a1e02481f6950b11ac0c18114950713ec2d885189503146c304842a94ff11a41a3842e94eb05e453a4a7d8c2229ee2418a798af6191a53bc46d14eb015408d4a7385ce1a543404a718aea14ca537c0d7085529b61ab853094d712fc27a4a698b8614ca533c3610a6d1cee3ae86a587521a9439d4a658c32298e1aa847508691b5e3b786d694c3185c33c4a5f86be14d252ec9430da528fe2828575147d296e2b783f507252966282863306fa15cc2aa4a278c5a15dc5134a578ab6147a52ac94b0631294e28c86030cd129463038601130d293e0c189970cd1293623f843c8e9f035c14741cf8f761d3a0e5c1cb0012073a525c09903de07dc121869d80fa1aec34e873f00aa0ff2524c3610869291e282835b0ae614d20dfc1bf06ce14d2522c4cf0832113a521c9551461290620a8434947f06cc29947b98f721eec37f4a3d8b2e188a51dc35508691cd634e8735075128e62eb84c50d1d28de1348286946b13ec28c4a3387f617e2518c64b0cd128be1348a2d851a25543344a2b8f4a1ec2514c58d0bca096412982c6944f0df44f181978c3a15520c9c19300fe065a512c1650926134a511c40b088d288606b846d0d230a24306842a8d1f1a442fd868e943f195c15c4a1d8c02181c346493f8c06181c28d893f050d286e3d887478f4a1d1a50cc40908a5285e303866a942b1b840468a13824e0c3c16446e1842a1b82508c35b0a61283e2eb85ee936304a44d847378e6e0ea2370c30d058d1ac635886e0941b085c1664a0b882610da504c6010515281e2eb85f686170c2418549f9898a1a320adc15b02bb0b24166815d13f1097612e808c940b0b8433e4a0386b610f2500c61d086d269e25484ea8eff269c3bf49ff8aa2230a4fec95f085527ee4af828c93f3094404649f793720c824fac5d70a8127ce28d89f18ef21abc382828e93df141429849ed85da06d414c49eb8b8a14ca36fc7af0dbd27a6190819193720a3a0afc4ef09ee057c0c849e787a619e24f2c9cb07420e8c1ab840693c70df4319845493c3192c2dc866893bf194433549dd8c5a18bc1c149c9844e272433449db8f321eca4ecc35b0a6907660d8825d03b208024ebc7090515275600b833906760e824e9c28b127e146a185c30b011927463bc87990e91273e125815d01192736357870493970f941f383a293931ecc37dc7990df5271e2fc851f138b1e4c3bac7af0ee9270e20a84368d5b1ab43b449c1881610aa355c7750d561c4418f46db8f521b6a37bc7af0ded26fe38187a50df12646275874593221d124dec5c50cf526ee14289b992621c42379c7a90de526de30e8534929f253c36f49b58eea1aac3c985f891a3234400b49b386b614c430e84349363105c06147778f4a1dda44ec89d0fb6005a4d7c8670d2a21f24c3c987063126b631685710c8d26ae4bf87649353170c34049a78f761e424d2c07d07521af43d4873693470a9c44349a192760c824cfc61d086214d24cec3d30d01266e23f84369333197433e499792960c824cac7170edb1dbc3b6499389ce1eb63d689918f5e1d9a4c7c41308a926364a48792931717c4344898992fe1e424c3c9630d1525b618f896392c61ee238cc71912da1a323c1c7a50f0526162be8532930712ac0be84e693031dcc4bfc7bb0f7125f63c187a50f7d25ee32e862292f3058405e810092ef175c2f84975898a139a4b9c177064125c625f868892df1c64344896d8d661f124b5c7bf12d31e943a94967882a188a4b2c183063d258e3dd870e8e131acc38449618826113a380c7010f5e1b424afc74b0e0d257625a866a8f3f1e7c307495b81d60a62361c7270d5301f435486c292b301bc04649578962139a4aac9350f611d2e358874a92a709a4144494d830625324a8c94b0635253e3d78710929b0c6c335894b8e2225263d787ac928f107431149458f761dfa4a1c7a50e251a8e001807d0d3e1ea435e46a180061a8c35049418a3224fe382893d8f321de249dc6b30e3124e63d78744926f000c1d486a10f461ce249ac6ad0e0524ce328866892631ebc3804189831a062404643b7876e005a257c3f3095e13aa497c49f0982139a496c35b0869) (q (ReplayFast.packedGroup 6 0x2e025c7c2fd06322e363888931146d2e2e3ba879312ed2e262e9871a970b14145c24b878a0a1afc3638b858bf217dc2d085cf0a62153c5c1c34106e60e3a4fcc62913f12e0631385d70d152dfe353872506f12df6396879496f711ec53c4b798ada0d1c5404b778b6e2db259dc00b16752dd622d846d0c8e15dc44f4b738aee15425b8c65b0cf92dbe2d0868096db130c26389a496d7013c0c0811a96d301542b781f680cb01941134b67881e10a23dcc7b90d152d961458ab307292d8e00a801300161e325b0c47b11692d7e00a801300161e5a5aec6f10e652d2e33e865b0d0217242e088b9169600543e44b5b88f2191a59ec8a316792d6618c8b578e222d56498828696a7035c1444b518aee2d3e23d8646967b2d2c59e4b4d87e626925a5c67d0d02196432d85c900152d26396876d16812d1e3168aac968b060c5a04b438c3a113a5a0c46b00aa15bc1fa8a77072a10942754ac780aa15bc5458a8f03ed2a8e0bc84ab08d62b1c5514b3f86fa0e7259ec67d0d02196432d85c916770054009889c9673015452d476f802a004c3b74a1981e612fc50c4b3780aa11bc52d47a7802a1e9a592c0d108b605dc19087130e2e1b4c3b6811b00aa221c241847b11222c944474b35855e2202599c6950d2622fa598c2050d452cbe21784eb06820fb41d24b2d81a21a5434988b5117e12ac0bc8a75158f0fd43698ac6965717e4594c6eb0f292c9e1ef86c306f52c8e17e8b22964b12ac4ba4b23960a189432b868d097e13142798890960b191c53c855b0aee2a0e4498a8311292b96316862f1239292e2b88505145f14d429983d306d5285616e806f0469277630c843691cb235c47f87f50d45238610b8b130029237613f8b050025100620080ac91b3198424c48d588a2114c319838091a3141c31143b584fe09f41da48cd84d609b435048c9916608ec1ea843a91670f4c21d47ef8cc21fbc1644885824e0c3c162425f85a2097c131881290d713fc3cf48338b5a2102409c30b011a049c16247f384fa0b322abc6210875154e2a986130aad1fbe09683b48f4f004c3d347e7867210ea3f1c215042e1c3404647c980261e5a3ddc14b14951ebe2378a988f530b7450a415b8ca228ba042c08502b5005e3fb80168f43200c3d047998fae1e623cbc7df0f2d1e363e9878c8f4f1fbc468478b8fe61e2a3c2c7ff0f091dbe3e4876e8eb71fec3ad47598f9a1d623aac7e70ea90eee3f583ba8677011c19d47a584b22b923d1c3e713b90e0e1f3838286ff0f9c1bf438187ce0e02386c7eb0e190dee1ef837a86f30f7c1bc437787be0dda1bdc33306f50de6199837886ef0ccc1bb43bb8fc60eea00ac0150775002e00583ba8027004c1dd401791b2005a3d0c8e5002d1e6644280168f2f22cc00b478d90d6005a3c5c8d5002d1e1647080168edf204c00b475b91ba005a3acc833002d1d5646480168e1b233400b43b5876a005a19dc33b002d0cf619e801686730ce400b433f867e005a001c70d00051b7638686dc8d731c3435c47378f461d62372c7a30dc91b2e3d186ca8d931e8c36447258f461c9238dc7a90e6d1a7e3d4869e80fb1e9c03e46f18e361bc237ec71b0df9183e3d2860e8e5b1e9439646bb8f5e1aea059c76f01651cc63b787548e5f1dbc398409b8f32026a363c7990f2d1b163cc87848d7f1e64397458b8f76162a246c7bb0919183e3d0860e8b171e2c2c546bb8f1a162a246c75b091902ce36380b281371b1404d407d8d7601f2353c6bf00f9000e353800295cb16342f24a4b87ba292a54cc56f15312a5e2b78a96942b09dc50a4ac3866e2b0a551c469154528a61f58a2882b702240ad4a278c5e2b924f6c47b144d1b8613b86e084e709cc4f641d7807a075a1a9c33106a513361f084cc86a30cc41a8437b807e0dea1bcc03f06f10dde01f837687fb0f741fe40fb807603ea4eec33b13b90dae19c836a80bb010402e405f8082017a202c3e50809101e1f2840688070f9420141038086040a080c043020107a602281e883cb01140f241e3808a078a269c3e909a5107e19e841e86d30ce41b4436d86720db21b7c33906dd178e1f585e28bcb0fac2f245e787d6179a288c33f0a21135e1f484d689ab0fa426a438386760e0a1bfc33b06fd079e02281e687030cec1c0406180820182575c25315d528961f48a2492f3010c4bc4b21957e19aa58fc63306fa153a165c2cb00f9115e25a84568d3f1a7c0014b1d927a147a385c7bb0e15273e05389ce9637050c05b81469633182c28c4b178c160a2a3cfc7bb0f3d0af609282bc962b085c1634b138cbe0b1a588c61d0aa12c3e25f844e961b19ac585c955051d286e50d866a961309dc16e8b04960f09dc582c65f04320b1a581c1a90c45132e26584c913491c0e2e7855888af036c381445188a2185422b478f8c9619aa39ac63306fa115a360c7350e390b2e3c786c0858b0b2c30d82c496030d041f6839f86e60e7a57fc8a9098a229a1b8c33906e12bf61be844e95f70a2c37681ee95f30d0429c4af7881610a257ac34107352bce2fe851895e3102c2244aef87ea17e2515c5050a9d1c0e1448703145619aa576c0f3097e114a575c59904392ba60d8821704692b9e10b81ae8983104426084448ea7192c346471f8f461c7a356c4e70d5a1d4a572c47908a52b8e4a287aa95c32514373495f8512) (ReplayFast.packedGroup 6 0x2ca5eccb5f0e9e1c1c3a586d70a26035c141888105e618c4099864716f6116c24188bd117e102c5b58a6f143200841e483530e3e1ada5bcc84d055221225afc8b5166b0aa44434b2d8cb62ef41548aa391722d7a3efc5a7165a1f7c5ed82e7113223041348b530dfe1c14357893d0d8e23964bf8269116e22c43ee855b01ae2bec56c804b00aa013c45a8577118613ec0ea81d30a3216842d785a30cf219242eb8627176217dc344879f060a0fb425f8b6d081e13d447247df8ab6035c2bd85710b8a1a0433c8a7305e2186430887dd116e1f7c44c880f116a230c1c0826900aa11b45518b53117e1c1c38486d7166a045c45e80f308f21152596c0d717b22f6c17882e711022264460880f0c6209a43238b5308b61c1c382874b127a2de445a848308f622fc59688bc97b71a045a5867d0b82172432d82a917792f6606b85c50d0219e453982f10c2e184444c880f0a62191c134834108b62d4c383874b085e29bc255840b117e11e445e4bd78e9e1c0453b4bd581ae2f4e4a989310e222f3e17e831a965b102c5c2476f80161dba580c7070e9629ba3ddc5a701ae2f3c2ad8b2d13d2060c0bb8add0fb222ac4068b0110961d3c2d8870512621abc37d893d0d8e1c441138a570bf20c641e487ba97a300ec01c8116965b156c2bd8add113e01545964bcf8b4e035c4f4818315ba21fc45486310c8e120c5e6c89f16ef01542b78b2d8e9e2c6e37681f696030bc459e4add81ae2e6250cca6f00420f2403545a78d2a2f3444085a7113103fe07f8454940f175c3138bc88b4f19041348657166611ac34a88b711621f7406b85a7118215ac14586ff0e0e1c144bf86d70e961abc49e86c716d62b64540804900aa0d041a688b5140e22f42058629175e1e7c2148303060a13f424d89a4940f11ec1d083a506fa0fb450388c28b4f09a43188b3308d61a542d388bd081618a42628a19146e2b7437f8707009201540e7874b0eda22d42228a6f160213a250ccb33098a18a420582690cae11ac34a8a370dfe2f3c0e7897f0f3e230c222868909f21f261b985cf0a9d169e13486310cae2ccc2358695116e22c43ee80d717a21f244268a3715ba1bfc3828055009e25fc36388b51756230c2b285d70c4e2e042f886890606169c5bb47c9966611ac34a80d70f920bc45a9880f0e0e2cb425586d70e961db423d8115170a286427347c98b8a2ccc235869511722c6c33f880f0c2e196432d8b2d0a6214cc01a8357036e1f225e8c2690cae2ccc34a82890c621c145e788c3175622d42b783f5170d2f3e38286c70dfe25fc2b285d70c4e17dc26f8688963722e42e2867f0c2e196432d85310a6600d40db8797002601cc58d4bcd8d26035c5cc8bc711512f2e387897f0d1d2f2639288cd06ee0a2c29f86c50e092f1e0c189e8978b0bfc18086a6952b2a5456c4b999732254a5dfc70f12fe2d42591c4fb0ac21462535c7750e551c6638c8a6b16462efc5e0c2a910cd2efe53582a716452cd62eb83750c56102c39987570f120e4c1c88445089214fc1f88349099203dc5614b23966a218a535cbb714d618c459182a710ea2e5c38787130e2a25fc37586c7177e21dc5e0848316d221b25e1c5c30b7a2c925e0c64709ee13cc2ad83ed097e17e42d086790c920bf4314868c977f2e5c387897f16462d8e43a8b518cae0bf44fc4b2590e22d8a591c631054e2e5c389872d05fa2e4c43d8b5110da0154236856f177621dc23c84f7135a0fb443c834707292c160c18177103d29ae4318b05111e29ac17682ef1092202c592817701a20c8438787110e2625fc3ba86d314ee2c8c4434a6b8cfa192432c865b177a0bf43148aa706321c3c4bf8baf0d1a29ac4484b058c5e2efc17682ef1092202c592817701a20c8438887130eea1b4c5828a77110d2efe340867d0b42196432d82fd177a170c449831917261c4444a877517722a2c4434bbd9116005400580130f312eee0c18b45063d2ee63178b508e331c645dbc87f16930a9c43249af839e1b3a3cdc3f50bee1e743ca879b0d662d2238cc6950e32220415389ae976b27142f840ff81fe134c2274bb38eda1e6a5c2c46b01a212ac21447198d261c643168631112a22440c18b4185fa25b64b68bb08e332d045c282a70e312ebe32b89f8975b14142b885328e331a4c43b88750cae0bf431484c50e322eba5c2cb85054e2eb25d8c65717012eb643d86270bae195c17e868b12c62eba5a2c7170eda1c4c39686d316892ea630b86190aaa0a8c22a4b85970a1a4c5d88641175a2ea25d8c0550ade07dc357871505fa2ebe349831f03062e925d6c47b06fa0a9c43b887903060bf42b5831f0e221c4c3ba86eb17412e165d58b8517512eae2b8850508f60df452c854f008a0a8c0f081df13c6179420d83b70b1a0d7c2984ba9854e21b25c2c5710d260154236856f03ee1bbc375872f0f2a2e141fa8ba5854e21da5a0c6931122060c32b82fd063e1c3c38887130e2e25fc3ba86d30dd61cb43b68b81168222544438ba5174f27e44474ba58aee11ec1be8b9d112615ac5d04ba38a9e155412b85e4974307bc0fb81d1009215541d084f9173f0d0428d4b9d86fa141452c854f04ae17940f1858d033e14ca4b5c68912d611124e3c5b107ea271a5cdc49b094e0ea25ccc9310e222e5e17e8318972b173c2f84b938cae0bf45c8c31912c6))) (q (q (ReplayFast.packedGroup 6 0x2a9655283208c1f183c3d8431d863a17e465ac6c70e292586317847712c132c61278cb0962b09f458a4cb384fe04a41644cb1834e0872657c84515870aac44b4a218e1e1c4c38a89450da61b1c29f811b070e17da251c931127228821a4c31f0d8a1c521a1c6d112721b3c0e786b308da0344315840b06ea31cc4e08c1915e2128c1a480f715860d0a656c5d70a7d169e2d3860b0c1232ae4fe828a995321f4653c2a7112d329639287388d87150429f81d50d852bb636b876d022a2bb427346c38d860dda651c435086e2f96019836c819b012c066811a8b5316a45f24ca1843606ba64fc27904f60ce2351c0f901ee1a8a64ec35b0a6a187421c4c6d932e19ba535c3f508da01542d68c6d068e180c28b8a6b0729326e4c485ee993328c439dc98d0be117562d6874f0e0a24c449a86c70e221ec439d434386ea11b402a87330eae1e241c8839315e2150c29f834906860fe407b80f903a6175264bc6d30ed13256153887e9927320c2dc8c91927a1ecc3344c8f8c5213143444c8d8cd226342f74c8b8b5a32263348955050d1f2631481cf12fe11143e48688990f11a42178be306862692642cc0f12aa277a641c5b90a31320631685550a9e2d6e12b81e28b1318bc5ad42b985720aec2c481250dba0ea263fc0d102ee29da631c40d0942318c3354c7d8b6a2ae263dc69914f531be23084a90cce1eac3d887b5039e1d1c3b68c6e98f3202c073879898ef03f420d89e2938311844e04c7585d6038414c4c7388c22bda633c4a918cd31c61be854f0aaa03fc12b83b90bc931b623585ad0ad601541a38c6c98df12a42058629098a2b04223810509cd31b625483f50cce0e5439687b098d721b42bb887a98d311ac560494d89522532633c65118cb060c4cb866a98c71ec43a3842698b323bc1be89188e771cec2f84157897231620a4c14902ae139a630c149022d317e304854298bb1ce427f86a098b71f1c40889a4857b183420782bc98b3315c4d2816f06020c6a62bc2ff0631315637986bc98a718d428681df0aa11cee25c86690cde0c8418c864d0c9e12cc0b78247134912e60bf8320857f1cec25c419d8f3e067415f4c51896616cc3334c4f866a0cc42134c4d83862122625cc1d06a5312627f8518988f14142b98532988b2f4460b89a49887174429f4c4182fe1a9a61fcb2d023130f6284833e9877142429b4c3995121542596cb2d03e92fe65f38bf90b5e1c6a61bc0c9126d2aa655483fc986b17c42e7859e9867243400a800b00261e82618c3ed09e11e9e47c87a6985f196432d8aa282eb013c0ba811a96972d2c4264ad785f62b5a5c4c5f917120fec35e4c2d82fa0c6a2eac69f0d421af42ea87389857126c2734c29807600e408c4c2787ba0f8c2fb4c2587820efc2174c23867a0cfc3114c21848607ba60fc3dd07c213a260ec04b03ed306e1f984a709c9306621483c50855305e19a83310855305631985731739304e2e2867e982310342438428981f035c4a94c0d881a126c261848c8e3b01f435e871d0d3e103c214842b078a0d4a0a6c14b029a1a32605c3e307c21a22604c335066e1e7a5efc657098e2f7a5c4c5f90be20fcc5c44c078cae0c0c2ed868a97f32f9c28f834d0e35019e0338bf897f720e45fd4bf997f220aa602c5cf0aa1300e3e086c50a7d2fe64168bf9054e20a2600c45b085610bc205883d08f212ac41f4bff8b5e1ce25fccbf910752ff617e868c97f7002c00a80130eb12fe61548add105d2fde17e8bb097e7195c3cf406780ce2fca5fac2a710f92fce44b82a717e52d160c18b4506412ece5d985f697e7245c43e80d7115e2fc45cc88c497e30aa444b4aef8ade2bba5f7c6e503ad2fb625f8beb8bae189c3444be9816e03c25f3c5a317cb13f428c4be3881a126c2144be18ba6168c2f84bdf860a1a32122c24503ad2f763b686ee97b70d5c2b98530931715942eb898a97b314640f784f903a215425c6c08700fe09925bcc9890be129fe32c85bd0cfd019e033888d054e29fc15488ba94ff2294472cb8f10e51e9e00587a68fbf0bf453f47bb83061c665c683208d830bbc33e43518d820d42033c0670e311a46154887e8b4f146c3be877b0e121d2c34840f58552224a033c0d70b4e1eec3ef80f5051e1c14363893d0d5e1bfc033855b16d22394455884b113e16c4541c5190aee13ec45648e58ab62da44728b350aee0aa4541884895f70aa444a48e591ca230207ac5a70fbe019c2bd80d701ea227c511cb690dd20e7e498828e81eb09a45a980f50e09019e06b8b7900ce1d3c37f87070e0a073c4bf874b0d5e24f43638b6916be0e7c57d889904d2288a57dc2e90552202c449856b0b622b642fc851f0a3201241f683410c120e945c284831121288e44088c10c6215ac2d885f10a322bec2e784f909f607444ff439f8d0219f430d86110cb2191c2e5845b090611ec55383d3073e0aa45118898873f224c448888f15b21314205862900920e7c2224a2384d2220446088bf117a15ac5d784c50c522bec17d8a23165b074407982a4840b0aa444c406780ce19e430b86590e9e14c4596870506ae03d63578b6916bd019e5bc85a10b8616f4596867d0e9e1c1c38286af0df6089c1128b6917b20ba415488830faa22244058bbd00ca01a4033848510fe035c1348209040a083439c83a90d421aa4207812101ea) (ReplayFast.packedGroup 6 0x2bfc231818319a90d266698349113e0bb431c864103d615942b588ad115617b44b48bab173925a63488899020e22a44b487c51276060c5d04969820e2bfc34888990d1e0c044b44ba18d220c8444c4969820e22a43488899114e2bfc3ec889b11421a3c64782ff0ca619545a68cd68bdb0bb41a48565115a15ac4558505113e18e432086911132041c45485cf0bda153c1be88a715fe335a1a4c6911132041c454818319ca1a4444c810711520d2443f818305fe0c0444f896919a610fc3ec889b11421bac3bb8783174222b42eb83210e1e1c544bf86c70bee189c2eb83fb07e61b0c301850116da1a221a4c6911132227c4b48cd3087e041c45487d9114221fc4b2870f0e221c4c38a897f0eea1bac3638ba1115a175c3138b810d1e17dc30184c706912e8617686390c8619041be8bab174222aa66ecb810c0614fa4b4c89f114e041c57f8cdd19c20dcc348889911521f6444d88a119be0c0417f818312d23396389832092d3060c3148969088a13043028ce50d12174c5a68cd4934326843b84ce593421f1266fc6290d22226408388a90fb2226c4508cdf12d2111430289630d19338e49d896499c3041c23288a899bb0bb4453810715fe190c320869119ba226266fc7130ed21e543df831f0d1e27e40b981850bb6174c32a89a517122d341e584e499bb22a40c1832108ca1c4c38b86eb0eda13a41f683a3009221fc15581f71059335e0c1846519ab0c844cac99509d11d163a284e68d6b14141d785bd06d72eb41b5853080d701f435a806a998b00cc1d6836c99830c7c65a85f497af194c5eb4cbb881611125ffc2ff063d168e2d18bfe97670fec0c28bb309d13256209843497af19544d244df8e6603144eb438f898a2db45938345071d0d261fd84df06921b0a5dbc50b0c451f6e456855b0fb60dcc1c0853f0af613ec4554b4d87f62d325c3c0d717ad2dd6384828e92c7258c4b2436b806a0daa3bfc77f0bed2d3e4ca831e85db334c176887e967b0fd42b785f696030fd45804b3b8b6217c254bc55b152d2ab6316848115592c7659e884a960311a427542ed8d22226408388a90c620bb42ad856f054e191c44f8865090222944e8c18314ad1e1e49c842885db1a4444c81071152060c65e86911132041c45481830f0e18c44e883210e221c4c38a89310dd61cb417688ab152e0a9c323886508b614f444f84810e9e229229ec3f500aa17dc5c381f514b614f44564a978af615c444f88ad07ea11bc02a85f703ea14f452d42ed8b62212c17682f110ca2034544c0cf051d27465b787878c621a4444c810711522744153864710ca060c3c3889f0902229452bc0d713d127463488899020e22a43c3889f0af615dc45588ad132313ec4bb87930eea14623c3c18307ea32f42fc477f8efe14fa380c28f0e0229d231dc53f0f0e1e0c39887bf088a1814647452d81a205e42558990868718bc5a741078d221a4c31d8107114a11fc58041078c761a4c08388ad0c5a191c241889f10fe0aac153882d10ca0d0c455856d0c5a2dd21a1c6930c76162408388ad0c5a191c3ed848306fe14b42de85051745041e4e88483113e14b434985a10c76162445381071156158c66088990686334a4dcc9b916a5041e2af810693a318ec3498b00820f117c1ba862b081613ec1a389d10a2e1dcc3bd81cf0e5e112408383908c77156c29688990d261f6c322863b14ae330465d85710af614a42be88ad0702227c4168a45114e0d0c52088a486871f6444d88a116ee2194177880d068631fa541c7050d5e2da252bca89114a22ac29685a114ae1df4384874f176d295e2ad8a57068e2a0c44f4a89998a1a4c2968645152e19f464a8a88952f228c30c865b0cb210d41e98b3a951320b445588650c8a156c29685a111462a5c54485c90b820bc459d880d082a033c21a828f06822c743824a8991562194322855b0a5a168434982f319aa335c27b85cb0b26163c66e8a4d086a031407180e90c420a3c44e8705035e1abc5444cdd8ab60d041cc851f113e336e3be8cd98de22da266bc52d0b4222640b5813f149a0d0428f89a10ef9335634983d3079e293409f84f6952f08c40e5452d8d26228c2968681152e229423f86790c32184432d865913ba10d43238b3b052a0d8c1ea83cd02ca04fc0af80ef05e602040538011043e08e40ff81cc952f14b44558899152e2edc31d855b0d261a0466a88ad0aee227c5bac34716ea169e06b85a699ab156c27d80d7051e1c1449a893d0e2614642d8884b05e225cc4064a9791561a4c3408a97113e120c580c6470c6221fa54bc6930b122a5c453479f8f3e1bfa54bc45f068e102c54b880d01a227043a686b318fe334a54bc2ef16022192296c52d114a2a5c669c82d198b0aac43f452d8d26298423f86790c32184466284350a5a191a580cb010e9d2a5e0f5869314c2330444c8a97113e15ec53d85330c62334614982b4952f10840f58693198219942368ad5101a0bbc43280d7152e333e0b5806695ab05dc56a4ccd8af614c2665c37512d533262e785d718a622b2663c6930b113316451865b0cb232ec5338b3a998705e408a4ad595aa31fa18bc713062d330633e865b19761a0265fc6930cf92a4e0fb8a9302311dae35f876a997b32d419043b7836e07141db4cbb914616f42e18b3a9287250c0fa4cb98a0a155265bc4bf11a9)) (q (ReplayFast.packedGroup 6 0x161c15f4d0f8bba269267dc181023217e4673c6c70da9059e34c847f0c8d04060b3810099bf1a642c44b7d934e0a225bcc34108692d261a0804907412b260c1846b0952139a55ec18313f2046435987c492df1a344d584e6915b104c23b862f115717b421b48a783862eb2452cb790d15228625089a4913f17e45be8394913703ac56484368fb72e042eb8b78820f041c43f47d992921ba229ec64f0cd5138633586690796127439c410d8bae337a083cb4919f6041c45782a91132192c0868abd114a18c43ec889b114214f427088a9113e11fc2b780550c8e2c6445589ad115a175c64c85b30b4a055c45384130fb61b9c0fb41578c4e175c2b7846706ea2d546748ce702ae132c4b74d0d819e05dc1cf4d0b851e0a1c06988cc9a0b031c1444b198b5a2b6437489310eea2a5e58c828689c32af4452810d0c6214f4454847f0c8e041c4578aad14f222b427088aa8a7b0aa444c82ab105a041c4578abd114a0434318818306421c443ba853d113e12045568a790c8e22b4455855b146b16b451a453d83060c84389872d0dd61c5402a846f07ea2b6454b853d11552a5e0c1855b020e22bc1908715152e1b1c45585ad0bf12af655e889f05562ddc4164abd957a116c08388af090622a4608c4a90e7b035c39e8bcd8f6e1ec4384874713991cf606b8a170cd62d4c302873c96eb2dd43a64aff868e169a55ec10d0c622af432345d58ad6175255ec2ab105a04343188abd115a2bfc4558a7917992bfe2ad8107115e13ec3a78705127a16b428c4abd8aee2f324d9c777127d1f6e4bf8945115a189c08388af0c96175c34487db161d24fe3d88a30901b147c49f8c90840b15ac0f7410d8c82341410288a9101a26cc452840b0c52041c457864b0d32226408687d91136228415388650baa035c4558abd0b4216cc2d289fd115a175c6088aff1a131c44498874e98231eac3db87b112fe24ec3a386891822055a55ec64b14622af464c87b7094212cc2e98d079276055a682c80d136622942058107115e04342ad82a70556219441680d70ad6159445588ad13fa1684681ca311a031edc665c7090e9d27f62828531068227f414749b3820e22bc10288a90c961a6444c810d0fb2226c4508421199626cc44f82ab054e20b44328ced19b20bfc18087b719f219ac51885b302ae269415f8713019e1b4c0ba49b3840a22a423f8107115e192c34c88990fb2226c45082ab054e1904416886513661edc49d87090de20c6425c8bc51a0233d44554d018ad6322c60e88cc99ff03141474ccb840a22a423f880d0c52041c457864b0d3222640868631099210441558641105a33fc44f89b30f561edc0e7897f1276111c34483210212175c66588ac936728c42d085ad136622aa67fc4110992041c457864b16aa01544568ccb146216b445585050f921b9c5b44ccb8f561edc3e486f10a0a2b644554b558822132431485d7199508165aa820499fb0bfc18089a499f70aac4164cf98b4a19343344cf78bb6174c4d24b558306041c45782a710ca190432182ab105a2034086863116aa22ac19087110e261c5449889390dd61cb429e889f1582229467ac35b19e70a3c062843c9583102c06b8ac09327264c3354cf192fe1d4a677c709050d332618d8a5d02311eb63d6866a92af05e44ab439f82360e7c3684af98826269e0628436901b229c40682048f0f1e1c3b3484b8b5a15a455c480d820e22bc3ec889b1142190467788ab134e22a423c82a7055621944168af912e6203442588a501ae2c2c57fc64b113b28c43358c510b4a12840ab484b882610dc49680e901c6227c44e856f1992142464c85a10b6a14cc57f884a95f3269c4548479055620b4153886519de22ac388871312621bac5b4874f113e2be445249a799de22ac3208107115e04343188183134e0a9c1558865105a0c8438887130e2a24c44a486eb0e5a14f444f8af9114a12a450b8b5295f3104c496453d8d8e15bc29e49a78306041c457847b08ee227c45283f509522d144d3882d0ece24e44a4866f0cd616842da86051096109c0dd8af896ab060c08388af0b5a0a9c4328321149e1c443038b5499df041c45785ad054e192c51882ab10ca1ec441687770ad62c646454ced863233ae38986eb16d133a602983f9173a2df42fb4ce78bae0bfc0ea8cdf970225f42a24ae38b5a1cdc5718a30973b158c1ba83929563199c3d684e4955f157431385d7155d1cde31485d7156113862d68b9c88e3136434d410f864217e40bf83fc821b0aa444c82a710ca0aac416845b19be22ac23880c501ae043c08688a5154a10f42b7835b113d11c608388af0c96228444d87d919ca19ac334828f126a1c4c4f48319126a1c4c25c87d911422f1439b87050d5e1bfc4bf83cb020e22bc325889b09c204440fb8b690b4a17a40ab848709421a24314847099bf1f6444d88a119be33963db893b0e120a3c14380d3021a2334670c31b09722f1266fc107115e335e32586d899ab03141cf4cd381d610da54bc7150d8e1c4c39686eb0afa2a5c4164ba189621e3a5cec55b0bae326257fc1b7038a227254cc2790c6a077c15249698c5a191a348c3f509d1041e083887e8bdb11542278167069302d408042ed93762592083c1070d22226417683490bda190c45482ab054e20b4432846f1532031406b8a0b114917b645483f5114e) (ReplayFast.packedGroup 6 0x2964153844910ed00b618a8571056a18c443b883f1202074402281df0536090c492841d10ee10fc28289011b5a207c0168449942224446a180d7081627f2016c6710b8617142de86770c460724018802d001612540a2441d8a0a311c29a86710b8616f41af8623083a0ce2121c5710a0a090c62389d90a6a1684488834101ae27043a687470e121ec469082888487190c2b8850504860c844f4871101ae24c467a89108487190c12180c501ae280c48842438c860a3c37f87070e0a24d40e7874b0d5e1c4c3d881ed06320124084811104860e8429883730b422b34224424396d223bc28983410a4e0d6c48889c11232090c2b28bab1245090e5b4817f02de23fc3fa81ef03ee36ac121804b0222248c0e9871c9b5b033c0bb89e89b5718bc21f8b6903de23bc62c81d10aee1552566c5fb0cd1014e0298acc813b05040a2809d00e936a64988949142e0a2206cc0d911991c060678700941b0b740958661076a28326d3c4811259369606b842896cf03245b34da38caa130c34485eb09c9368632e8a7f0cfe170c5de4d9f8dc6075a6cec347138d366e0628d189b33290c1474d978b722722123c68d048e1a226cac6f103ed364649c89cc8fe7197c3f94b138cc204ac16445938b262c4a6c7c2af10c5319617e887f0cba225c32f8661177a186463284a9111a0d54240843498cb0bf443f865d112e31942628d91030619244c94c65911e0bf443f865d112e197c3308bbd1b1e19246324d938f6e24ec68b4d8f8952363a6c8c2fd10fe197c3308bbd08ca11bc235888f110e363e532888c8d9b0b2c36680fa99e32594678870e9b1b18041434d8b951e2a2a573c27d0a1a06c45734d898ada07da455c4131155361e05082009b0b12ac06d840b08ba257a6a0c61d0a6133ee0278cfa86d718b41b54b198ad62c6215ec40d057929ae2b48a6a825b00340964d3b882634ea63ac50f18e9305e02280470aa528862b18a208e3b305c38e49fd8ae627f2643cd41190d33ee1fd8cfa98e318dc638479b8ade1e6a5d5c635175533a62b78ce8857b181415e4c218ad630824e3c56f138d0d2e198834a9acf18a46b34cf787c633da5a6c3dd16991a8e01d86a29317189c4c544cb87c2132a5b6c3e116d935d630e8d748a5b11b42964a358aca28d25aac65516a9316e40b8c5a9a7307ac03340ff8c6e03fa5d4c6371751204e169881291c309f447047378aba1cda560c46b1581318e3278c62825b19840964a8d8abe2a32650cd39139531d613e8ca084eb09d463a4c0d8caa30325edc50517b52c9e01f8b26810b01fc04244598c6e11625bdc62f16f530ce32f8c328f47011c3d14383808e0e0a1c0c0470701100603784009887103420780030e4e0ea41bb8c429b0715940f74d818dda0a1a6bfc6130af627626bec219059935ee4368d6d10e935e64788d6d12351fbe2d6880c891f10d427883cd080909460b4848f09a504b6096827f0022001c1dc87ef04a20b326bbc34101ae2702662c58b0ee5326e64d868e99732b4c2f845758aea32e21c7c56907ea11bc32585ad0cce2ac43d887b30f6a131c39686c70eda17bc27585d30bb606041c74b83870a11dc2098239170610d211cc63108ee104c68c80ff198a10d210fc21f04710dae282854f17460ebc2c6836a86ff011c1bf4d75886a10dc01980b5067d35ce17486809ae316c46a34d6f8b5a224c2d085b5175a06ec4244d6d8ac6175c31d4d6b8a1a076c2a84459883603f422c4d6985ba04a40a2434b868a0d2c49b4d67898a27e430284449acb192c344431d83060fd418e4d6386ce358a224c6690c0a1122648c5ad1922352a6b1c1bf01d2187421d4d618b4214c2590c46b04d22c826afc5b51461058605e81609643035c2548b20931b16b425485f1131a199a2f0c62705fe1784345441d883a004a6aec5a10be9356e1e784068f0f05f425587869a2b192c2d68d149ab3117425484c50c961ec43b487bf0cce13942f58c8e9aaf16b464c4d558cba09c416d82c886e30f4c1b84d538b5a26cc6a54d5184f209ec3cb4b2196420a326a7c8bb0d2a245a6a6c437086a039419c425184a208726a5c5ad1a8d3526263868c9a8f13ec2ae85188f0f1e1c2734d4589f615742a04d439a862444232890e9a8711ac23089189a730eac1f283e71a720e6a6a0c335066210b269fc1831a5505860b081029a7b034c026811a9a7711cc21b4d3980520dc2590c707126a1d2c3d88b209a6f09e419d4d3598b2244441f892115ff11b42b68afe9a67001c00881cc947b12c44c94819947a17923b7c8190edd34c632186809a5f09dc31685050ae215545d1854f03be197c2c685990c462eb429882cf018200d419e496b8c9618a42d68569114a174c2ed866910961eac1f883f912fe132c346463b86ea18a423184c50c76180c304896a9a5b104c2398ca29a570154237811a986719743308c3284ab094412a81ae9a53107405b84989a4f004c00580ee92b70bac4ad4d0584da3412692c42b0c12145a24fc49f0986139a691c3f509c9317627e8c5c8a7b129429e4d218c0e19a258bc435086e0d040628b170a3527ce21b8435018a0d044f94d1f8dca1a9a68ec18b030e023268dc097012a13a262fcc5f088934662098477086d16ae32685ab0cd1345e0c183209a2b15743ed4d13895211ac39e4d118cd61d4c34584870796)))) (q (q (q (ReplayFast.packedGroup 6 0x1242d082fb141e0c1c63a891f123a192c5958b8098eb2b8c3258b2b1b822e044914b2b8f7a1dd444a8d4b1125283e5078db48cdb2a44052866c941f2a4417d8a0f15c72494494892b147226045914a0f880207dc37584498e260c62200c8bf1182230c2248dc0872f0b7402f8481027609f410b8619058e07643a1800f1b7e0b340b18a150476168412a819f1a4218740fd8009141a299c17d8daf12d60fb41e780150b1a0e5c1d085590ab619b42008a0f060e36d457188bf1656230a507c2fb141e249448f892b165713142eb8c9a941f223c448864b13f21f043638a0f112919b61f685a105f60c2c3368ae38bf21e74559c93b06310e5e1cb85510705285624089cf0496023405180ab0e8625ae1d2839d0aee0e0a12ac2dd00be120409d861d04fa085c30c82c703b207ec4ad800f046a06bc12f82548e8710cc0a34255853e0ad20fdc21704fa06c457481fb035d017e10b82dd04fa003c02f847f0e86187430c82c7059a07640b1896b03622ba41308255011925ae16e800f0012283410b827d00be11fc3a18619058e0764533861d1b7e36bc6908a1512d5299e0db8aab0479285613e8217058e0b340b1800f09ae28544e7824b09e202ac0464a15842e09f411d8235033e28524b5c2fb0b062a440b3866d12d620d441e8841108a2b8c421496b85f625aa51acab3051d25ae51a892b11e6249c48e87fd120e237c4b54a35919223d448f89290e6e33643c448c986321c3c425c97f0c962e02336c8c5118220bc461864b170211264c08a34815b19bc3db8709050e19b4449405f85ba003c0048a0d00be238458a861714ce09f46908dbf042e0b140b08619024e04ec22480730c9236bc05688c91095299e0db85c714cd212e4488893112e221c1fa884a91932a64152819f047a168455588c9124a248464889229193293c47a8db7123d02b645e80ad15322202224cab5119204dc030c643065d017e6d7821705ba003c0ec805f139e092c12f8db302c602341308061047a06dc22488bf116a2314460882f0b5a15a45b483f51655112616e81d9042e018411e81b700be003c4e78db302c6092c04682611b7e36bc13e895b089122ce4368b691051112617d8dbd089203140a3406180be003c0ec89cf1b66058c125808d04c20b0c10b825f05f636fc6d78d2104fa002450682dd0b4208bc5558dbb1b8a2a4403080ad053e370c0d78c75018a187445980149b8b09f428681df1429370e6de83190e221c4c4a486d31462211469f88f49b83192c4fc4dbd8fea235c47f88ef124a24844b589189b77003c0048a0d1556168402f81d9139e36cc0b1824b011a098410b825f05f636ec6de88909b7736ec45f4dbf882611dc09d4dbd86321c54363888707ea36e42fc4dbb910e0fd46dc85f90f3a24ec18c88809b7327f42b488409b670b740a14aab8b7e2aaa030c91911da0c7445e405f83b2348413e821705ba017c030823b046a14ac0cf81a50b06285430c8645027528563118a290ab2104c1bf41d9842e003c0048a0d05ba09f4039806f002a0c2c28787f30cbe058c3d4831304aa0964119859e80c3085c0078009141a0b7413e81b115d2285403980150a1e1fcc12a8db280bf085c0078009141a0b7403081b115d22854039805f002a07643f98db382c60232030c2fb1b5e348413e895b042e003c16e8061110a0c1c186808d142a067c0db81a50d36191c23b837f0aaa28ec5488db51b66249447a8db79ada24aa6dac91f1236354c48e4db3815a36cc6d888ef15c624826d9c8f310f6249c02a8b189b6318ac6a1c4c519e102b645f88b51ada230a030c00900c209f44ad8217001e0b7415a8325061601bc11d8d43015936be0078009141a0b7432e867f1b5717242e080149a870f3c2014d218c2a18f409d495b836a256a555c5c7002928ee41f8835107a35b4421413b842e003c0048a0d05ba09f43a18a3b002a238428787f30cbe058c3118631125a204c09d823b0b822ba409d823b0b4210d41a0862d0c622aaa62ccb8110f52e9e5d3889094132a445044aab95222aaa5e3c841108a354c4214aab912e224c4d9851e827704ec21b48138496204a548ca910ad615944934a91908215744214a09907e20f442088430a3e260451c4959842e0b7413e800f04aa08d4409c25f06251d0e10b800f0012283416e827d0e86204c0db850904aa10d41b080150b7e1fcc11e816312b1204e3a18435042e0b7413e800f00120db41e983d5155608ec0d289cf0496097c0a182c302c6188c31883128e87085c0078009141a0b7458a88e10cba277406280eb086a0d041e98361155606c43a1884511ea21f449489fd16d21ba44988775162d1d0e4098829106a21042b489f10e85204e40989fd8ad615bc478481390261ba45b4886d0fde23c2409c9310eea1d0c14788788e8716b428f4527916a2314460882f0ada16b45488b6888932f1c43687af1051107649289210fde21da0eec19f034e077450a8812805b0d740748438804f190c15582a9004e22fc1538bab005a2462121c747127d009e2b882a710ee0e1431685050aaa29642a88373008e31640138c4713b214d43d289111a860d041af80d71382327c3a1874d054a073c38480f314122bc2013c5710c5a14142a882430d36163429785c30bca020420383a5004e0172121c5710c5a14141c2855518b2) (ReplayFast.packedGroup 6 0x299c12688790a4e20a2126c2dd042e003c0fd827d0a1a077c0d7822f026e002450681d914ce18d4130808f049a06c44898b7711e10b0e3258986849b20cc1cc41fb842e0b740ee808f026e003c0048a0d03b2299c184816b049a085c16e823b0b4209841c78399058622ec0fd89128587098416e821704fa14340ef81af036a08ec2d0838f073218d41618b8711e10e66420883b106a26cc545424d85ba085c28681df03b208ec31a888504990e3e10b82dd047609f428681df035e06d431a826110f20b0c414430985ba002410b827d0a1a077c0d781b503b225aa0eec21703b20b740078009026e097c11a81b503ba1f6a108c62d16e5077616e800f0012283410b825f04c2076411a81b514ce04dc11d83710b42077413e850d011e0adc0cc816b031e34740c58d5b00ba0904184825b162a238416285cf0c2219241de821102c20a944524211887e08444908877073220fa108c23b0b42084441d895b1051084611d85a10442084443c887314d61004436421192b6244c4ad88f70fda233c2b5838f093a260406980c700061a841d486f517ce13f41088cc4930326041fa8d2b19ce17ba1c7c8f70fda233c29d838f13031004475495b81ae12a42358bcd0ccd2296448888d18de223a293c1d9026e023c0d281b5036208bc16185a110c60b740fd88808587168410b82dd110a0aa412682c303f6256c45d41fb8ad6085c19282fb162a19243348c8b0f62182c3bb81fa858721cc563886c849b00442bb85510aaa16341be85e504b2040c54c41b1826e0b740078009141a085c0ec8a67036a06c40d2808f0476097c12685ad0ad6149c439864b13020bec125826501560b0c2bb85510aaa173c1be88a5141318a443a42c390e616b4004886d05862a2c00a87770cbe1e5461a49818a7606c40da8b071302314c2bb8c6b1b1622ca293c217034a299c11d856b0b5a06c43328a091302314c2bb8527064a0bec58a86490cd2322c579c7b10c161ddc28c4527917622d41a38526941315ac2d6865f160e167c17d85cf0be2192c3c988a50eea2bca409c31914a22d5a355c21703b20b7411d800f0012283440988e087b3204c16342c386de0f62126c1b5042e003c0ec82dd0476097c0d88b8d026e06940478813162a197c4c085510aee156c431888d110e0d1c3f7408f801e0024506808f1b562fc40078009141a023c6d5821705ba07641268ae9108a299c49485a105862c3c49542c385ba09f410b82c314120b1c0078009141a023c6d581d9049a08d40d2819f14ce04dc48b85a1145218b40b582fb118a24a42a8857711ea1aac5454b0f8ad62b8e5c58b2294130b7410b81d9049a08d40da800912d704dc3edc011072d0b0e004821705ba07641268235036a04dc00882c3072f03c40a342c385ba076409b800f001228340478dab042e093411a81b518660e5c1618127079e197c574884510fa067c53383711252245c2d0827d00222bfc47a87db03120634241825b00ba0e744b5837d0bc51f6e422887d1252184446289250d361f6c15288968fb72bfc47a80d701e6040c5428bb90da224ac3ba8b22872f002400880f10289093600482dd001e283410b81d914ce023c6d585a1045e09344228255024e0b144e78142849b24a42b5821704fa09340f7839703a21ddc0d787950a1a25dc495424d8dd21dd45918519125613e40d781df112d023e09b82dd001e0024506821703b2299c13e8011047a08ec0cf81b50362097c3ed89171002242c471892910fa2114462856b141224ac12685d7112e18c4442808f05f62c5415286190c92040c06b8aff087e23d423d8ae30dce2b9e4a2897f155e2fac1b98b0e95c7189c27d81f7183a013c5e48bc4811f003c10b82dd03b208ec12f88c5011e28563878318811f0b740ec8217047a08ec0078009141a299c49481b1108a09f444b86270bae238c40081a5128a25fc6a28b810d1e07543248653097e0b1c3d4859f139e023c0558015077a132c5b6891f124a11e4278424d849a179a504c2dd03b2085c11e800f0012283409b823b034a067c13e80110c5a2824507c5770aa21554126837d083e188c32f85e494131f6c16e81d9042e08f40d88845036a21f40078009141a299c4948137122e2bfc47a4981849a17924adcaff11691f6e16e841d8cba19fa200c47b167d0e664888d350aaa2bfc2bb88ee872f07bc28c81d109f206ba194cbef17890c962b583190e221dd44a48a5283b3003c0048a0d05ba01cc0ec88e084c3076c573425d8bae355a12ac00f15d2098412e41fb8476168428c413b8c961f6a09bc27d12b6085c0078009141a0b746908daf1b7e017c240813b0c3a186416382cd05f607640b18a6703f609540cf8a15047616843368a91072e04dc21e83410652191c192839909ae36d4277841d14122b8c4c08db108012606493880d10f50ca6690805f001e09f44ad8daf042e0b74240813b0c320b1c30e81d903f609540cf8dbf059a058c50a823b0cda0e5c194869b03120c3415a466d8aee1e942a84397801e0024506827d1b5e36fc02f84810276186410b82dd058e0b340b181d914ce18740fd8a1504760e5c33682fb09ae13c4507883f107a210442288431b8226046a54a0f80be12040078009141a09f46d78dbf0276186410b82dd058e0b340b181d914ce18740fd8a1504760e5c33684d709e2)) (q (ReplayFast.packedGroup 6 0x1a24243866a84c3025404b8321003f32d42fb401d91961fa41ed890903f624142b582610c961fbc2d68b1919162ae400e801f119a025c5e2426187620ecc1d5890d04c20bf40838c33140a0c766d6876e861330343ca8b8884c324240fd8905003b232c3f483190e221c4c49886eb050e0a3c56c820504d609b4528801d0d3e097e2ed8d9e83f715c40fd425d83a2250a014c39b0052017212ac2e10d01093632e8a37114508fe0e281b70e1908de11b823f00e21f8a125c1c315b502f613b865d0762022c04482c7059e0b8409780bd00220794152421b87ce020c1f284810736272c1ae805c83f70f9c1f5862d145506560ca88b883630a9c43841ab929628c20cac2a911150286153888a80eb01d404ec2ab0566220203acac3036201d4170865d0c7219f203ac65d05c201d433f40858a1207ea03ac65d05c232fc03a83b107660eac1558bbc80eb09f432e82e1062a06ac04e821b058e1fcc093850f0c460ee405182b1001200442d085bd0142107c1b8807505560c4c0408d5b1126092c2c0847b010901d618a800900e9028618a81ab013a16f410d82e10fe6049c13e865d058e143c31183b90146002433e80a100eb01d404082ab0625028620983830142356c201805b01521604240874307410286209838301460c5400480a106da1d0c21885810746016c0ca41ab81460b8432e82b104fa0eb433e86930cfe16842e183d707a60f3c0508623035606940d682c7059a049c12686430869093617d8315049a092c493892111e2158c18e424d801e0024008858101e2051c0ca89cf1b0d092e12585d70aba17c43c98775045e215c54688508497245449188f3151615a41fa89b481430c5415882ab0c82190c042841307060e6c05088950bae08bc42440a1924e35e4490408584fa002400880f1083e051c0a28085032a28944bc80a108a20e941c0409d81460b8432e82b104fa0024008801502560b3404e81ad12ce03c2117c5b11ae215745da41fb836626120eecd710eee1e542ae81d98b6225da0d8c50d0c5a076c2bc85510556225c316850d04fa197431182e10cba09f451481b0836b120c23c837e8363186433f413b8632252c4f040ad8aee2c7a051c08f04c207ec415808f049a07ec431808f03ba07ec44081b515b6031413e82dd042e076411a808f0a1a09840ee813b015a06c41de80a3035e07441e78009001e2834533813706e216840fd888d0ad608bc20082fb110e2c541c78c65112102b61cc808f815a0a9c04741e982aa0452047c08f05ba085c056800f03b204ec44283af0bc607a412582fb162a19240048a0d14ce095409b8a910cca2f1c004801101e209740b5814684bb097c184887904ba21ea184c9e906421c444a486690b5a0c1e06b891284bf230418488c284970b740ec8217015a221412a813b075e023c0078009141a299c2f181e90cca2f1c12588c11a2a230a124c287051e037446641e9860e07a2056c13b075e023c16e800f0012283410b81d914ce02b42f181e905f61f6c44941e9842e0b740ec800f04be08d40da819f026e0024008825b1a3a0e5a056c08f05ba003c0048a0d042e076453380ad03d209244e7832504aa049c0a14325815a20aa124cae9084907a605682dd042e0764162812704aa20aa056c1eb05ba003c10b81d904fa02b40da8235171a07a40d7861707b107a612481e8861316b458740ad811e0b7400781d90012283410b8a67026e218c0f58a91112616b4056424b83d62a4446483250b5a249a09dc2dd001e0024506821703b20054470850f0cbe04ec11d859f0496179c09d821705ba003c0048a0d002a1fcc09381fb0d5504ee16e81d9042e003c0048a0d002a1fcc093825511c20bec0478a67061204ec420882f03ba3454421413b84fa085c0078009141a0054287813b036a06bc16e88e103b21fcc093829f12b104ee16e81d9042e003c0048a0d002a1fcc0938255061204ec16e800f0012283410b81d914ce2a442b581dd118104ee18485a105ba003c0048a0d11c20bec047852710ce093409d88c28a4f003c0048a0d0b420b740ec821711c20bec0478a6703ba0c1c29347db9a2a2252293c8930a4e351c44a45278ee6212c44a4309801e0024506801505ba076410b87f3024e0954470850f14ce023c184842503f6093441481b512b110963328bc686130b740ec8217001e002450680150fe6049c12a8a6706122a4404785a111c20bec192c13b064a249a184c00f0012283416e88e105f608be1cc81dd04c214340ec821705ba09f41178309077b08d40d7824904c908be00482dd001e283410b81d914ce04dc1b8808f073207ec0ee827d010201fc1898b1511c219241e7822f061208d2117c5ad0ad6143411780a7014606bc0a381d1018a22341de888708030154236834703ea1ba449c87751a490ef6200838f07532e9c4b18890873307ec16e800f0012283410b81d914ce224a126c1fb05ba003c0048a0d042e0764533889305ba085c0078009141a07645338137011e07ec12681b10b4215ac056c0ad101a08f41478425111908f63828935127a1ec452941b18c5a076410b82dd047a067c0d8438f890615dc1d24309833e07743168526849b098441581fb8a1a04dc0078009141a09f400881df0c6a07ec50782dd042e003c13e850d03be06bc0da863503ba09840048a0d03b2) (ReplayFast.packedGroup 6 0x86a12ac3c10c52189c312825512461a4c13c8307124e29ec21888f2860f189c314825504f20f04491891d0d2616242ad85fd0c020a2c3828935127a1c4c28c85a10cf219745cb810684f3031406b83d884ab0f040f586290c0209e41ed8425192a0954488889101ae0c1c4908d350ad62bfc14588ef0e0a15dc1d086af150d0c1e5d5843111dd095613c862907820f6c2128c950d2616245dc89ad0ab6095418388f108631804201ca830515095634985fd0c02100c47580d707ca0a2c40a8705126a24f43898519172e168412a8106884b0f04314862512321a4c323855b0aee23b4201c05507cd0f6e1ed8919036a11fc241890f11da2bfc48d84018ae20daa1edc47908ee11ec4888b7711dd09e61e085ff0c020d0413c845b07b611e423b836f12210f6e22d86290bfe180448c847f121e0dbe53783698e9a1c245a9427986820f0431485fd0c4a09e448c8693135a191c48d855b0aee146c66d88ec84f30c540f58283056a0d041e085fd0c0209e406b836906de2eac1ed892086df10842ff862511de015457f846d0ade248453785050ae21ad43a48ba30d7e0dcc1c8436988421a4c5dc89ad06d20f344f384f70cba05ac5ea810684f30d041e082830bfa0dbc13c86930b122ee44d6855b07d623ac489805515b22a3c28d43eb9a7634b401983d313ce0594077813f0d0109e63128911082634640628033002e09e428686230cba2e64454436f87820c543128311122234641f280e3103d0c4620d80fd08aa31dc00688d504f6001c34984d10b1226b42a5854906de0db415286231a760f3432e80e30622057a1f4c92508f2247a1f3c6011b0207da1f2c601019e26ec4b943db85161c1449e856b0a350f6648e8d1912290c1e06283071a32246a1e0c1830c022d5c19043b38bf6180464543b18902280a18ec1fb18e1099627383c109d108fe23d8734846f1b2c07d421b923e346448b41fb8a1a187423a89e3032b010c6ba4185868e29ba0abca8d138a17ba00fc01f063d03660c28320817b000c39340a186ea111200ec88b003a0aac41c408b8b6619ba044c5b3096e19ba041c0d9051d00a668f81d6803b222c0ca80a110e200740f588cb0fd61fa41f383db0116022404183e90052258422c88f9017a24043498699121a22e413285d5120a07ec48485650bae2e4c64c81070b4216d442a823f05ba08da05ec0bd00520f9c1f4896111f2136400e80a110e2035c0ca83b107d60c540c187af0d362f54474810708f60b8432e845101fe03cc30e8a85015a1b5448486c70aca175c65c402991fa055c00e81eb07660f6447480290c82086a014c4d907ce020c1f2831d0052279210dc21b19410f660ab84c508ca00742b783f51ada093448488b903f61a54482890d0b5a0ef666c879d0bf10ece321801c849b060c111c9a10d21055e11180a110e2007446587e907b624043498699121a22e4325824d090611fc47488f90ade1754259890503f624242eb81570b4a3262126c0a110e200744808693121a1a6445c81950266232c3f483e707b60f941f484f102d60c84387871112fe24e44a48cf914620f2c2d6890503f624245f58157099223a415f857b1aee0e6a111c0a110e2007446587e907b60f941f4824d044624043498699121a22e4325866718da339439e816b11f211fc278422383d60f9c04183e5076624140fd831d12120ef46b6822287671314232824d0c620fac2b583b3121a192c3338ab113161edc3d883f512121bc43bb88e90aee2f621d9c56b098a11941268631003a0fac34a88b903062c3c27389090ee21d9c37887750c822f62126c0a110e2065400e83d9120a16b42d8890d10aa1a4c34a8901117211940c184c509ce1dc4384824d07650f660f583e701060f940fd8909077a0f644808d6d063a088e11188e887b307ec48480a110e200740f588cb0fd20f6c3498699121a22e432585a50b6619ac0ab8ce511d21cf42bd821b11f10ef60508871003a116c1de89010d2611fc486873d11f10ef622d80a110e200746b684c511d2120447c840b1b4a1d1c3b48d5909ce24340c1869511710ece2d085ad121a0eae178867e8733081462481d6863b07ec2bd89091ada23a20cac195014221c41d583b107660c721cbc1b9038e105c19e438b881613143c342618bae15940d8c5b519310076445801d0361088e1cd89cb06be01720f1c1a703c50076445801d017b0aa445c401d803a02f42eb8812817b00742eb856507620ecc1d582fd020e09844868c33017a17c42d0867b05c20c7205ec88b0c620bec17e810703d6007429d8261121a02f410183ab18660c0417f85650fd20f6c3ce87930dfa1bc43ba81f7009e012c1c5885504460dc46d6806a87170b7c33d85a10b8a2c8c48243718b6e0892130c01d0c4e175c2b288cb0fd20f6c64c85b30b4a09842fb879d064a341a130c01d0bae15946ab8905111618c413083fb07f2240453d88e884c300742b282610bae32642d285b30c960c0417f862711961fa41ed83e507d226941b886890986132c48088fd08f213ba1b8cd950f8909862eb8c990b4a16cc325830105fe189c46587e907b60f941f48261134a1aa43a083250bee0dc45f587c50f7a24ec4a483210cd605ac27184f512010dc646587e907ce0fa426184cb07fa23f41c4838b12c2318c47c43258c961e443c9897f1292))) (q (q (ReplayFast.packedGroup 6 0x1a4c4d6884106d20612188c2a9105d094e01382ab107e059c41d846b01ae17fc300825307d213444fd818484a7009c155883f02ce20ec23580d70c4a18a41e08647055220bc34d818317a620b413b865d04a60dbc282862308320c421b7c83507ea197423585ff0bfa21046dc8185068e14b43a48805127a0b845698516862320ec2ff86010d6a2fec2e1836f1a81094e13b837d0622187428589e3089e0a8c1508a250aa60b3c12985e486230df413b80ad174615542cc82a3053e0b3c512873482cf189c31480270782104c30086251a3210d406284250622225441585790c8e059c34988971ade138a0b3c0271056189c44a82b31102346401980c508261894448869b03062f4c083865d07ca188c282816711250f9605c827d0f310c46313802707d6123c3128627004e18a41e08d19084a0e14062828307ca144c18884ed8c0213c42bc84ec86230aa4209831089e31804312864705561a4c276c8450b5a138e521828887cb123c1548629004e0f0468c8413086a00cc06286010c4a134432382ab0d262104417884506c214141f28289008e24d464f87130f62188c51885a10b6a2eb441381b7067603f40718a27100a133c3ef8bfb0cbe20b2247c627004e0fac3138629004e0f0468c8625084a123c0b3c56902cd137e16f841c891f009c24784d18af215c4420448f8c52009c1e08d19082610d401980c50c4a191c15582a90d362104417883f0a0a060c1f28bd3008e20b464f897a884b104c2128895110e0df42f6442587d60fa4155805f10690fae155884287d315e42bb8834878320f418ec2ab111d059e23b84130bfa180468c8435018a0d044e9405f83f60df41f240278782009c0b3831d00be0fa4449405f804e059c18e862900be0aa41f543c18c52017c0138167063a0f041f5c8bd11820fa66cd8424863b017c013816707d2189414186290c4e11640f5831d070a0fac6dc85fd091e104c23b82a913e6224a1f5c881117a231445f841308ee0c46349843506220faa1f4c6250c52017c013862708b20c7402a816708de0fd41f481eb070a36e4300848f096f11dc68c8c95018a0d045b2448f8c520f021f4c6250c5207ac02f80270c4e116418e83f508de13641c281671b72220445e86011706137c68c431d96be0c7455684d90d260fa222cc8950552230a18ecb5f0aee2ab418e83e78d2a2fc218ec881117a22d4209847706390a7623a892c82cf009c02f86290c4e18940b388c3110222f4282857108ee0f941be816700be22d402a86271186009c31488bd0ae2104c28288810c4a15bc1f38459144e0a8c14e85510c46165c2f280810826289c07984770c02346424780c502d62b7a22cc4770a0a15c41f280470826133c68c8435018a00cc1b08c9f1546188c32f8597113215444a9843183a21c1435781f287cf017c0b388b50c4a009c31388c3110218a445e85050ae211dc1f28373117e11bc59c87330e1236321f2c98f054615520b3c2a902cd0f66022855482cf18943138629004e180444a888f0ae2104c23b8167112222b41b9837d110e11bc59c873307571c245be40278c4e0eac57d83ab004e0dae154888c804f0eac2ff86010c4a035c1ec85050ae2009c235836b07ca2e8c2a7858d0a620d0465543e58c520df41e0436b87b215c4013846b07ca0eac1b5837316722cd21f2c0d70c020f92013c3d90ae20eac3148625004e0dac1bf8cdf07560f6e1548890804f144c1c28c7b004d0f6606b83ab0c5218941ed83e707b20fa4212891b11260a6c49044258bfa18042b585ad12820a2a1f4c925123e0a6c44b43e787560f9c57f8b3487cf03d41d543db81ae180414584d901ae0eac31485ff0e0e1c143a5893d18d22e141f389fd07b61a541f48aff01e90fa62fe88f1102a14641748b6e87b70f6c49443e787b22fc21d5c05f0c52189c2ff85fd0c0218944618881117a22ec06b83e711822bfc2b5828b116a1c1c382857708f60df414d874b127a2ea445f8c69170a0ecc28c88c5101e21342d083aa87cf22ec06b862507ce22fc14d843111690f9e2b888bb01ae18042358bab116a0dac02a837314b60f964eb873286df0d041b743db8bfe180406b8aff051623d447787070e9631a21ecc69517720f06154888e876717f42d883598ad6146212ac4770d36191a02fc05f00aa15bc1f3421b8bfe180406b8b5308da1c1c49a874b0f6210ac51883411ac1017e10d83c10c52189c02f890711be1ff448e892311e609541ac891484ab11e420983b3125a249a02fc21b078218a412a802700be234c3f888fb11da246c2bb84830a0a0d644878cf5142224d42d0893e80bf007431483c104aa009c10d831503d60a0c3008625056a0a6c47387e5118e0f9440a835911d6346406280e301d20a243aa89350e261ec45cb8a31020e16d402f885086b3086c2fd860116a624d438987b111390a6e2bb858908f231dc1ac857705350d6600e847906fa29142bb855313da15542ca80430a1a0cfc005835907fe0e6a14dc01d06fa2ea463b804503be0a6c0f082a318461cd426884ed011a015c1d1402792322244477892108f6009c4d642558766086e1e086290c4e17f430082551006247c495889707d2086c14584310e0a24d447a86af127a1c4c1be8b97020e09e42bb8929060f15ac56c8b490a3509e61be8a59053e34ba10dc0c501ae) (ReplayFast.packedGroup 6 0x2e3c08342b7856e295c42b89111a2e1c4449886f711ee233c3f688130ba6176c5ac896b1a1609ac261837094af295c06b8add020e0b8458289e894af274453782fb05fa22440838a8f07ca2c1452b4aab9b5a207a547c2fd020e197417d889104ee216c16382030e9e1c1437d867f0b420892537c0d7032112f61fd8d1b0d0e357433f43e58cba12f400e863104ee2c243f5812b07c9287625383f309d51d7667b86c309b6330235dc4c719ed1a964c087668bbf141c29944fd97ae269467b84fd0d7512f62e4867e84db1c3c4bf8a1c819709b406542cb94de12f43ae86a50ca61a3434584c70bbe0b2a537c65509861a3219ac335066229bc4674a8d8af614e4299835f18790e5e1ad8397148d2a2e1ad8acb072f0e5c21c41db8af214340ed472395e21c8c1bc4a6b8bae25144bf8cdc938b271440e4a67912a28264478d6d110d1cc62c98bbc8a8f020c353440f8d0e151a0b9c4c702e5032e065840e87c30f8c1f0868e8d8b0b8450441db83b61552231c7c30f821cc4362846294c709fc311446388c6159c1ba8c5e86c713142318d22826f04dc16e86210c32105420b833d058e0d8c10c800a8edf0b7c32e8621082a105c09782190cfe17243b7412f858e04bc1664a5387a6172a525c50d06d9290e27d856113e50db613e897a82fb05f4258836c947b15c4282862d140a2e8c2de8bac8a83175c2a04a2799ee2f5c34546c38d1e1a3432a8cf6825f058c09745e18bae1314263831f003e1c3c1fa83fb07e625144bf86c30c061782507c5d717960c7a4a3c27f128d1bd613f81291afa004a1b8c6f50e72084c1b8495f8cba0b84116867e873315ac2d88d710731103e207895e930713144c142518e6a278c512862104a1025e04b84ea92a32d3c34849418c9625021b6c9510f1d071e0dc81c6805f00bc1b649f78c5a15c44fb40bd817a0de2506c64b18a233da504c12b028128162aa854f033e2d6a501c27112f527de2828c810aaa00240cf8a4a93db0d3c28d41c7838e1e624f5c2fd10fd15064a2897f0a82180c5f549e586b615fc1d0458993ba16224ebcd7b10f5274e5708544930711744c149cf9252265441049cb85be211a4acc959063527164118d6d102923ee384893b11f620724dec93b0e1226ca0c8c1910631156617d85591377173c347486596c621924dac2d710c123ee47d87f111a626ca128c251059126ce041816d98ae05b467049a184ca24bc4d2499793ba19fa4cac17d132e2e824c9c4fb0ac2146a0f2c27703c9262e0c8831a930f130c61547e7867a1f9a2f0c68b0bc217745b64457896a115a33dc65d0cf526165e98106930324c46c8496b86322566387871112fe24c450e828692870ccc19a88d3098a11120f2c94303c9112e01d803f0895250e15281a7058d079615282c7049e07924a0c4c502fa28f249fc4ab01b62bda0bdc505118105b60b6817b0d4d24362628cba87bf0f7c5bf490992fe073c1998d6711a5020e0418286915f247c5a888ae82e705cc27347798ef2147a482c64b147924061348b5119de1f1247ec071028d115e06d864b08ae183450d48f98c6a078418682a491d328dc08343eb830617ec23584a9129a1a144c940c384f6106c07e83eb0185238632c8bb6910b1434442479b8306009c4148bbb0d061e6a072c0e501da308a46ec0271411232e17389bc805300f401443e587760f922dbc0c5143501a62db8069044d22e61b388a9838a14da452c6271255228e3148918913b18a448f488b837627aa3adc00b002600543ad467b85be19ea442c1df0aa91cee39d866890e3189c44a48558c52223a425c5790b020e0241cc31915ae07b2416c2fd020d2036313862912390a76209829c8fe732cc3cc478b8b861e2a3f5c2e105911fa62098a628fc709ec69b447388e61ea464a478b8016004c00a878a802f004c0058015002d1f6e00581c88f530d9c1b087438776004c00a83388e1b142431146d586ba0ce235fc23d050d1aae1ae80e9087919be021804708a918062fd86d88bab168420e459d853e15521edc3db117d16664798467123916560c189950635162621e854b8a5219e2080c101089d14b61ad8d411b4d0a76178867f04a610d42e4836c835f16740d740a388260a7200ec01d0145023e00e808e8a4f00746d544f1803a2aaa276c01d14cd04de00e8136891f0074693400b803a002a009c01d0025112600e88dc884b007455a4015803a00520aec01d02b9106600e87a886170074185408d803a02320c4c01d03110fae512845287d3171c1b2436381d20d8c21e4365838a0d9429c43e5803a2c1c46e800b18450096012843c878324d4224436f8e32041a14dc2e11331094e21a8033086d059e21a843713ce2f92013c29b02ce18a44478477111a009c41582b3110211e4129889086d32124188c2df0cf90a6e0b380270c520a6c23c82ab10790a6e1558027107e009c0b38629107a11dc41d831104a7180412941858cba0b846094167804e18a4313860102ce061444a888f105622342bc829b198e225c5a989350f6235bc518429b82ce06144468891004e20ac30082b31102094e0c189f716a5086e2828a7f17450616013862707d6189431480270782094c14d8167055620ec0c2802702ce0aac41d80d70c4a18a41e08253053620d4276884509a22104282821a830b20d423685ff0c02)) (q (ReplayFast.packedGroup 6 0x126c253818308d60314153831f0e1e1c4c4bf86d31852082432b88830959082615384ab020e1974138867f04070a64424880b04e608cc0e08d690f31058e1018162812f1c4c38b86d30eda025c08d420388d6060c0cdc3fb15420c7a0b1c18302c6041c4b2846b0e1e1c44389871712fe24e4369876d1852195c4b784c3143a313c256417388d613ac4c3870f0e221c4c4bf89390da6066a0b1c18308d60c7c38787110e261c5c4bf89390da61db40b984eb07f611ac2758987185209c432e819b018a03440b182a70532065c163419b88d630a42178abf184a0cc4256416388d6261c1f08271018a03441538299189e058c50e8a2682c71974120831302c60b340cbc84912be202a00dc01b00d50616190894f026905d633e865d1639018e0c1846b063e1c3c38887130e2e25fc37b86d30eda261c50e86c105361a0432481070b4212b4113822500c602441068209186e046a0aac3370662147446d40b1800202c441480b38556218a058c00110ee060c235886f0fa205541908b450e1e1c44389871712fe1b7c369876d030a0b8440480d1095605d44c18a85016604d40b98bc5016208da0c2c86d020e219432b82fd176218bc23d868b18b21a3463585cf06fa2c7c25f8b4282ab07ac0008877030611ac0aa880901a212ac06180b305f60bf443181070c62197413b82c9144a061443c838b0ad621d423d819b0aee0df4128844f0546065a0cdc65d10f62b4c4c8418590ee060c0f584ab018603442358185071621d20c2c57b0c6207ac43b846b08f62eac43d81e50aca03cc549811500921b4436989390ed22cba059c001016621da0aac00110ee11ac43788690fa20554253849b030a0bec17e830105fe218c08386310cba0f9420e82770b42164c3f582c70256080c6588bc3054a21e4079856b19f62e2427e8792830b060c235886f10d21f444b28bbb0e1e1c4c43681cf12fe1bac15b887b18d618b40c2821b10f215ac0f781d10aa6173c00f84db0d1d06161b9837d121a21d20aac00110ee060c0f580c3070a02cc17d82fd10c6041c31882770cba32cc3f583e5058e2894095884701f621e42b585b1132221ec635815104ee107c0b088e1153223e410e41518c6211ec1be8735110a113c1518aeb162103ee5e1867e818721b44598bdd160102ce0c1846b10de21a43e8896517761c3c388871710da25fc49c876d130e13ac27383ed07e60fec26285e1095a21d443d8c6b0c0a11ec1be8af5084d026e31b80c28003061445f88bb08d6000460888c4809717245514001830a1adc0c288bb117e1d3c382893d0d5e1c1c3b6874b0dae03ec255880f0936129c04d866508d6035c3ee88b1116e2dac05988991a7209a4181830502d61aa435e86a7170e0a1408a87210d96012c000856b17f102ce06b88bf08d61b5c5b5874b0fba22c445b82e1083a066c2d088c10ad60d642d38be71892182c304834f1842311439c86a102a20554059419b94fe0bec32e841d0b862a8c09582c904ee220207dc185013622ec35b80d7117e1d3c383874b18e622f423584290c1210245b3842f0dfe1c2c4c087bd0ece1ba4368878105f61f7445b828316d61d2435d88c1101e273444c8c07060a220435486bd0d4e1c9c39086db0d960af407d811700aa012c45a83530e3a0ddc5d58c1b0336103c46149cd85c227423a4c0d708d626043688b6b0f7a1d9c37487dd116222dc2b58aff0b4e22d41a7834d184227343a687490e1224f41458be70c1623341ac8da30e71273623580d70fba22c445b8be3139a10a463987070e0a102445e893d0c5e11ec5fc8aed02e21af253ac5c30cfd274632e81eb085e0d044e8867f0b862a8c09582c904ee0ad24e8c5bd0a0e14c42bd8b691169026e0c2809b11751aee31786d702f229d45b08aec81371adc45f80d70e9e1c1c3b686ff12fe1d2c04d84ab101e129c2358be30e0a24f437d86d70fba22c445b8b6b095a180c30286570ca622645cd82e1083a1ae42d08a1906b223042e2822710991ade2d5882e813711ac5f187dd116222dc2148c730c0a22f4346868b0c5e131c2ed85d301362d3445a84eb0302321a2d5c2ab110112b634586bb0d19026e2148c730812181445e868d170211ec25f8afd1185010e02181e480db192c0c18d0b051e1adc5e280d30972013c38787110e2a293c4bf89490f1e138425685ab0b0e01b434484db013506164e881851222245c32588f7119e1fb468b8a4f0e22169449889491a16138252bc74f0c961bfc49a897f0e261ec4345831b18ae12e4518878f02de1af41e5858709421c6a000c46b0e3a000407d84c5138209941a949d1830a29bc18082ff13a224943fa88d711fe228632580d70e9e27a449a817f0f621e3c6288cf91141061652b818506e20b84547418594ae0614547cdad10350ade2f08a0e830b295c15b818505f60bf444683e5020d06160c2837092d7204c41d4185830a295c409c2ab1119061652b891112ca1c5436387130dd61c443ba89310e1e25fc15b818310760a3c5b480d312b20614262890e8bc315942f042cb8e2e1db4387897f04ca0b2c273418591d623dc4678185122615ac1028be103a217545c0868b122a173c2bb837d0aa5175630186550a3614642d78350856f295c42b82b705f60bf4446810704ee197416382031222345c38886f70baa089215bc2b706e3) (ReplayFast.packedGroup 6 0xe2c17e810706020bfc17d864b04120fcc15387d310120f7c2d085b5175a09cc0e281b705ba1e3409482c5045608540c4814287bf018c32582fd020e136429d838b07e60a9c3e887d30a0a15c418082ff0c5a19a43d587b70f621ecc0e7893b0e8e1b1c25c8321057a15bc43686a907be09e43a08875020b102c23087c915e21a1c08285f518320ff20dac1b508010af632586690f621d1c3db86f119322ae42e782bd157615421c5c5ad07150fce15388788717192c33487b712760c8425c87b10eee1d1c378830105fe15ac6248ab9057a07d401e8328857b00e4088810b184a0af2199c01d028e050403881290f190c9631685710a0a30e218bc33111b615ac3f7408f811e2114400890b1256225c153824110f90c4e02a81f4856f12ec63984cc8483175c120831914a226e2120c5d70aca1d3c38286c70be217dc1e18240822705fc25c804f0e261b4c3758b2d0225090603184d90aca175c06b82ff06020a3c49882b6811f192c04787cb106220dc42181631052086c5c8423f95661f12047c08f047e1ff448388df10f6086c52b423f811e08fc5c98241020d0c262b28d8303ee075415ec04f0d390ade374879316d207dc2fb804f15510906325856504820a166058989184d09062b285d7193216cc3258b9106020bfc13a806309b209041998331066e21a40ce877f0f121e0449d84a309722aa213ac03f007200f44e981f48483192c5c8830105fe22842b285d71932192c5c882ff0602090417d81b104e62c2416e85b30b4a09d438889490cd6128467e817f009e2a9213ac5d70aca06c464c864b17220bfc1808273048216cc2d2806309b20c8425c816b19fa1aa424284a1064a10343a08b250bee0ff4039846d0b6e051a139c847109e1f3c42988a0811f0a9c047889484971bd432f8012811f192c2b285d703620824047884881c3202c13a8c7915b5023e4058b931aa6041c449808f0496038463c423f912a175c3ea8889110608fc431426f8aca0612120c64b041220243e38817102208fe161821b85fe0c04450420992e6252c4ae42039abe36543db41a787e2132a0cec333066e14fa050c40b08be02820cdc4a10cd5065e1ba85d70ac62d542fb85f10a7e0f0c1fc8501134906162d8899082e716a462481f1044a084c01c8c54825b0b6c4da4063862a1084000806300ee21da092c2ab1051030e4d5869080f31db460f4063862a108407c8062807700ec36640638002018c653807910c61a6c15580c310fa12a432587ac818720a443e84a903062b242628875018603245bd887880f301e443e411d883603f422940f98952364c3c740c98952192c2d6856b0cce26343da86870eda2b22058c2a50c6a18dc48e40798c962532031c063016201de153889080c702c403182db020e01e425580d105fa01da03cc2ef01cd01de0c1846b00f1018e0c180b100ee018c17d82fd06020bfc0838d55023a025c06884ab0309025e06482710cba0b1c6aa8097016e0a9c63c841d0cfa202c15881a7035a1684514812b1056368431c8641112615442b589911129025e6aa811d04e219741638221054e0a643ea88891106202c15881a1196604ac4158aeb038e1ebc44988870b6215ac4c88097112a1464316857709f2280c58f841e8193355408e82710cba0b1c11080c501aa032415382990faa2224441880b05620684659882b15d6071c4498d9d0b6215ac4438991112a18b42bb80970a32147c5ec834d0dce303462e40978ee61ddc1844063830611ac03180d1095601e661680970259018e0318107054e060c235831b0e2e1db44c387130da6195c387897f0d162f7c1f087111272301c50e85d301f20a1403c823681f311ac0c1831b0e2e1db450e87130da630a438886f70e1e0354092819b09d601ac2f5822680c7018c062818308d60c7c07c807904e5058e153882a81f3060c23580c50e261b4c08a87170eda28744c38c290e1e25fc09682b10cba19fc2d080f307c2060c153888310560adc3ae8bbb112a03e44438241111d04b638b876d030605ca031c46b03060c7c38986d318521c3c4bf83e10dd61c443ba82b104e20a64153865d0442220c405882b056e018c44a86390c8219fc2d08a29025a224c2b58bd8825b071c0968da080ef11ac058807705f60bf4083865d04e235541638a2500f60344153884912f2086442481070cba05d433f86390c8617245de84950716114c447407b84e219741638d5500f602dc1538849162a31e2073c2a7101501ee13882a7032e0a6203bc0b102c6039c03b820280f3060c5b586d3062d01de32b807900f601dc0c1846b063e1c3c389897f0da62ebc3458bf70d1a174c25f8125023604545b5805101e60ac441a8843047e20f2092c70b0936129c25580d50192108c153888317361ce435086dd04de04940ce4203820e060c235831f0e261b4c10182a716d608da101c65d0cfe09c425580c5054e080a073c0b102c6129c24d821b0412039a142c5d3188909ce1538237856220aa104c18308d60a9c4b2870f0e2625fc36983e117be301c6148883144d039e083865d0cfe1684255818308d60a9c18f870f0e2625fc3698c29022a082411b849b094e12ac073424188f60942073c3e104e2060c441884910161f5c3ae82b7003a038407380f915ca308a11bc2b1100a209c00e80e101ce1d6210dc0b102c6))))) (q (q (q (ReplayFast.packedGroup 6 0x82440481eb11ba189c43d862905f61a0c06488790ae20114436879b0ade21dc0d88847003a0b74584815d162602c459280fd07d21e32064c08f004e0384437887d0c4e03241c54185868e145c44f877d0ef61ddc1fc893b0e5e1e5418f83910be205bc2ed8b2681c30a9c11b82a7011e21c444b80e113d6055c42483190e22252456686010b42229c44940e1811e17ec153889704120c5442a8871030a055c070869b11222ee45dd8886830b17ec104880b05b209c40f5885510e2108417d86831626147444985710a0a3054443856f036221240e181848a3b17ec10485fd019215ac64980e1112113f606286c489870b8416f880687bb102c261430987ba0c22070c0e11015017e31a805e8587009c161424d88de093200dc039003513ae22e893e8847117421144c38bfe310a25dcc1f1341043e68b810e88eb119455e405f88ea017a086c627021905462bb8150895b189c2a044638c4e29aa048c62b08c5006e048801a866f0cdc62e44a78c5a19b21f2c2e107c9108e314890c883715c435a40a18c5602821fec2771425092e16e824a87ab19743f543c38af614b208ec6370239076e31681da870f09dc47c424f8c6a22120f1c3851b7100be1ea802e8383093c0f1419785b6272a03ec07d0e7e175c0cb85f10bee0f0c1fe415794aa357a047c1c1011e055c031842108361a4c1558387070a06d444a441b811e2b0c21181c1011e106c44a8d6f1a050706031808f03821a4c21182ab15ba041c14d84279b5a202a10dc5c514c2222a0e0c08f0556108c44b88890faa220c10d41858a6628bc2e385bf0015055e0ab841b1125055e2118185011e055c0e082ab070f018c34988870906109a0e0c063011e0aac0e08cc70af222520abc1850846055c031808f08361a4c44385810906191c3088369020e303c37f897f17ed0da60ee836882af018c0c2842308360d1c25187bd0da21e043498bf7020e0a6c06b846d0abe202c2eb81dd155e05dc424811b0cf60e1c2d0815689370bbc65f445f856202ca213cb47112907061a380d7111e07044e044238836023c20fc2b110c5086e10d88c888370aac0474185830a023c20d82ab1125106e0478ac3011e0aac2d68a310f6e1c243a78862873323340828320830b0ac4047c18500c6023c1cc88290d261994210840f020e333c5ea440f85360f8e6d68804873306140b14311970225f439b41d78cba0c420c2c063011e1a4c18a81d709062d1c0c28a7b14fa18c415a86930cfa090616d8399020d06160c2837100c6023c0c2869303ae120c5a38a9100c61a4c14d82411b5a208a120c0630d260a6c2eb827507c60fcc481824087e72c3c6d685a10cf6201a1f1c26f07bf36b44104185811e018c0eb8483070a061408380630d26120c5a3838506ca0a9c1cccb93112905b60f7803d184e315c0b686e507310d965c98364830b1a4c32e867d05b60b7c43c88470ad606141b2cc6b12d221ea0ebc36500c6023c0eb874f126a1c4c3498b971b5a041c14d881486cb2ddc0eb42b78cca019a0ebc063011e1a4c21082b703da21b40da887b0d262e4c56a81d7020d07b64d184210d2606d40f68999020e32fc53f86810cb6170c009800b002a2e4c3c241ed85de0b6c08381ed1726208a199c65d05b619f215bc2b7064b268c43642b7811e078403141ed98fe29743ef41e193fa07b415381e084f317245de4273933227aa0f0c0550d2619942108ad503c2202a0f6c69300aa19942108ad51012078614d806702d62a920dac1b51359075e14d88088383332c3a6415d85ba0782070c8490fae0bac138801d01c2070414b8661025605040c6815c8383202c16c8849003a03840e082970f3235a4039824a811f07b40478a6e820b05bc620408f83da0414422808f1a1220044858ccb00c60bec17e8107112e200c0eb8d2f06e60c0417f80d709b212e44b986a90e9e1d8c3af87050d5e09cc48f804516d223d2139c7570e9a102c23084451832132415b41d785fa041c44b82771216238c400862d0a7624a42b5830105fe0bec06b874f1996044c37f87050efa2f1435e86af0dca2fe41028c1d0caa10340eb88cd10d507b60828ca8822315ac38a86c70e261bac3888775167616c42e78bd8820b192c08287cb106220dc0b1882901ae044458684b30942340467c87390782342a088c83710621f2c10d404584f2011452c41058c96023c08283dd07c6302c14287c50f7a1f042ad856b0e12252436389031abe17d428288530b4214cc0e1874f10dd04160478063020a29bc141853b09b20c541c58325056a192c2b880d70a0a2c3425084b305fa041c18082ff05f60a0c104862d04ee332c3a687b71abe33e451882730b4214c45d68341038a06dc4e0874f13d21c1c382893502fe1b5c3578713188a316c0888b0903da20e45d1803d067633f407e88d2864b0c5c3fc821a820b023c082832483c300743e9827703c20a7c0c48b1316122c9403985c706ca0ccc0a180b70f190c9632583190e1e1c44389897f12921bac3458a310b9e17a42d68325057b21e4115c2a711250416047862d0a76018c26c838b0456224c4318571020a16842da8c4d1759041603184d90a760e2c44985050faa0c0417f864b0cd21eac3db87b10f66073c49d87470d8e12e419086a9057a1c9c3a0856f06f2221c60a8105111d08ae03184d90a76) (q (ReplayFast.packedGroup 6 0x9c3258973097209d41428c99102216cc2d286ad19fa1edc3e2878f090e2faa0e3c45f038d167620b8a62838f071c083859d10560bf418c86378e261bac5b488868b3b071c08382fd054e0c6438986eb1165071e1f581250b3a0c5415a882b08fe221c02a856f038e202c0bb8aa4838f334c16c889b082e071a2cec3eb024a11fc3188277054e1f4c41482a10c6e15c4282862308260dfc2ce8d2e8c6f192c43d863705f62e4231bc86d0ade01543e982770c6211fc325838110f618dc423862b101205dc4b9870f0e2625fc36986eb17d630fc25f846712c221d231bc5d70ade06c21f5c3150c6e0fac291c02700010fae31b8523011e150c04783eb17491aee3dc8a368c6f14b4013808f102618da35ac027011e204a31bc4d90c6e009c04788cf11ee1fb432583c10d6a1edc3e28d1114611ad6013808f119e23dc3f6893b0e12315c18d81059a16041231bc027011e18dc47546ad92761c2425c8d0b178918de17f8027011e20ec02a88cf11ee1fb42b786368d0b21542f5c08f1119157e02b888c861b015c4b98ceb11d50b0e43988dd011d04961618caf024a0b0c49488f50abe01541868925030624a447a856d15490c3623f80550bd50626401862b003a0b74187830d064a0624046841700de1e8407481468d070bec17e862b020d17ae2b68d890dd224c43ba828f050e03143058b9f08790b0e2f5889305861ab2036c06d08de060c02a8707126a1b5c3898d3f023212e4063803a858704942af82c308ee17ac2098683086e03140c8468385fe23c402a890311b61fe44fe86368bd704943418125030a17aa161c2c30d0a224c356c2ab10811a1609286850d071a0c44340798c96302c47f87c3030601e234ec3f719f91a1616181250bd717ac341c5ad0ad219b65188af30d7d19ae44788910bff009c6a142c3824a157c2ff88f112360b0c490824d898a0932161c8f108ce19ac46d87f9120623c402a89fd0586176c31b466b85f60bf418082ff020e11fc02a87fb12063434410862b0036217231bcaa503ee041437486359262342a315c1370bf9180661489af089517fe0c28124857b05dc067898a824b049444b8bf5024b049415e45fd803a0c922fdc2531a9917d659b8a9d12c917b623b801d0c62104c33783248983130424e86ac883f13a43b58392864b10dc21a825301c60ce2092c125064a107c41545eb855620d2092c325054e0492192c3250b5a2da43ec8a30835716b40d589728bd318bc45545e188de119c48c45b7854e21d2208c487082211122afc52d004e023c48b896b004e023c0c289128a870fac44845418b72293a296c0570a4721cc28ec2a711190f063258027137a1edc3e28a310cd614f434583cb0b0e1ce41e0808287b300d419c432985fe0ca21d1c5cf04210e2e2c68bac868f1a4c53d86151b4d0c1e3848cfe857310d429186228543186432f866104a31ea421a42378bae192c4a287830f221efc2f885f717d616942d983f9099505b633c81670b42187420985f106fe1c0a0a8c56b1112220c3ea8895112e1a4c32e829b155a19f4405888705be26f4424877d0f3a05440b6420988c61c3a101c4131a7618bc663884b0bd905b60b686ed1365006e2b7864b0b6a31f410189c907e2006a0e1c5a107850616325856b191616b43058ac5146105761ec8d2e82a316c438887130e2a1dd437586c70a3e07dc1c485f8821b0dd42b1810c80c70694072403f87960ae201ec03f007a150a02bc05702a22b74083405780c6218c1558063011e218c313887b11ba17f40ae882900ae21dc3cd896518d621b4388871308f62eac1be87750dd60c1c43c405780c620a4047862710f6237402b84210d2611e46638b47036a0784635415d905a0546031808f004e218c155808f004e018c02b865d02ba20241708cbf10ee060c313887b10c623740a888290f360c7c436871108f62eac3ba825110f20a841d983e5108d05460ae80570cba018c17d808f004e189c46e880910c621ec17083e504ee0b1c1648cbf144a21dc155879b02a221b20aec15d00c602cc684897282bb25cc03180570e221c4c49c86d3011e17fc013862711ba2e14414887718fe31ac663407b8b3606b42884063854e08dc15381eb02ba018c2fe887110aa224403d8bbb12ca221c38887130aee305423d837d0eea1bac1838892812f0d0454383a080f7015c153815d00c622440c2880b05de108417d830105fe27ac04b807a830b11ac2ff80d1170a1e1c3a6868519c5057615381eb0506015c047887110aa331c2bb857103c2221a070c16b1a7103263ce893b12e5015e047802701c2218c092808f01c22374313802710f6218c43e81eb00ae041c17e8c670632055c43b87110e26211c23c89490dd62b3430085a110f22eb40e281b7116631dc3c6405781c2023c01385fb10fa082440481eb11ba189c43d88630c4a10840648157108e015c2b880450a0a1004436837308da1e6c2b7805510ee11e40ae85510b9e06142f885a113de0d044598b5d072106163c8879d0f2a25fc49d872d0d1e0c7c1c984bf02d630c202bc0e1011e009c2fd887d041220240648157108e0b7400e88dd0c4e21ec3e9886310f216b40c28c6b10da11ec1be8c7717521e3420c805707460e84054803311f906162b586290c4e17f4236805503090326047802701c2218c13b85fb10fa) (ReplayFast.packedGroup 6 0x2a940b584f309ee135c1e7807f08090496414887910ee15b402a8693154a0a6c0bb88088233023c18a883b10e60154686800110361a4c14d4113923620f443a856d00aa36b4552881d03060a6c3498918818f0a9c16d8887111e09cc233869300ee060c2628222815f197c46840918942103450d407d85fe27843db893b0e12008e08283208037006c561801b00460494422807d0122041c44b865705fa23d402a892508de060c40183150636332438780f312fe0a9c43e802700021a3423b8413196d024644b862f062a02442b880af04aa245a057c08f004e2fd2048c8a5011e245c23b806c80fb006c0118925024a01f408388af05fa258a03ec925123e13141bf88f508de060c03e892b112e249401e82fb12a101f648f8d6d11e9008e00d8ac30045010e2be862d0a0a15d45d1854f03f20e2a011c01b108a225c00d8057122e11fc47a81250c6201e40838277004601f41c08505008501f61508274804723d41bf889d0046247a03cc2fd19d9008e31884d9004601e449585710a0a044a03cc56f06ea118c50a402388ce15bc40088e312160bec18082ff007a24ac2eb8ce916d21b9c37589450f2a01f200dc12507d6006c0118079020e0bf415582b1112225944318889007d01e62be82ab00f211dc209862f115a0e0428281bf054208dc31140798556014c448837f0afa221c44789411016358c6b688950a0a076a011c01b07d604940578023020e0bf403c841f082622444b287130da620ac44389a71a7d01e6011831500f203fc0488380807f031c13480270c961c3c604803e81ff18c4209866f131e258407f80fd092232541298339193e1c3203cc05307ed008e18a802300f2104c31788ad070215c428282b504e2188c32f86610f5210e414b853480f3008c18a809100f2224442a841880f3014c42a807906020bfc415888711061f544478891112a01540c1811880470c54011809100db18c4209866f04ee0e0468c898f01fe02d43308c9504a6188c28483388047108418a80530122008c153882900da0f02048c69b1359008e0298421004601b40d840538bc211cc4774023901a192c5d2818308e601e422f85b7054e13144fc886910da21ec3e287c300aa0dd42b380910d661cbc23a839100a607540e98d2b00461a8a239c5e108ca23b222fc2ff06022e940c1880d00f216dc2628601054e21a4436887b00aa0462057c01b07d6049422d8477015e041c1fb841f90aa0bf4448841999e2131444743f78c620bf41bf864b07ee15c4282854f0b9e106401386ba88330bf45d289650e1e25fc153886487ef0bf440681b107ee33c426285b687ef0bf40d88ba4815f11dc057888f1122093444343ef8cc2188a1e3c6610f51046626283750ace130420f863b07de0fdc68740af88ee0dfc22d864b0c6202bc0138079023206c42b885050a9e173c34587c512761c244b28c5706361fd446b8104878320fc2ff883c8363009c03c864b036217fc4b2891d11a61fc4387871112fe24c44a4868b1a16177427041b18c962e44491411988b611dc1bf842105f600f4036ca3b004e046403c864b0362060c03684c50c02093446388f30d5a071e3e28bea80db0bfc180802711da234c3f8806c8363009c03c87f511ae23bc48c89230d5a01542b383750e661d5c3c487b7072228c43c783c708220afc2c381338a0214fa08cc133023225045d088fb0f6d0466477883f01bf015468640af8c6211dc1bf81c70ae21414127854f0b9e02bc5d282a711ba0f02057c27708ee116c210864b08322e940c181b1054e1f44437886d105221d402a84c5191e1f143e186b30eda34fc08c84e9018a02bc07983f7178a1b2406f801913621e3220ccba50b6e192c2628c8f1356255a0e3c477101a071c1538ba50783350c43a41c788b611dc4068079174a060c15387d110d221b4414887510f601542b384c506ea18ec260841f0bba0fbc34e41b1854e202200dc3eb024a071c00d82ab03620f0408389eb018e2224441803f06310f062be8505037e11fc31682ab03b60dfc021823784fe09f419d41db8c5a076c5d187990cbe16720d8c12507d611fc00d857d0556071c1c082850362232444a41b1910e1f5c44a888f0ac6175c0d8884903761a0c11b880a850b11fc2f44237819e05dc2eb8563004e119c64c83210b42288427c85328037071c00d8370818f05dc0678bd2807f09a417e80270c961c3c388870b12fe24c44a482bb0ea6254c51889df02a6122c063803e8037071c14183eb024a0c5400d82b482bb1a0c424401b88fe18c413b801b0ae21414021837f0227155414f803c8087104c1508622807b14142b8863102b9006e23f801b02ae00f415088c90ffe217c00e82dd08320c94037818d082e051c074833c807b232448388df0ffa0f04411401b846e0e0413b863108fe136418082ff007a04cc150804304ea044c42188f3120e006c42f427588262914468847280870bec34182dd008508de0ce88430ade23ca0cec5630aca20d2089c2ff0602009c2eb81b1104e214442787cf10a62164356823708ce1e74674807c807b0bec318803d1086241c46f87fd1046033c4b981130e222f144988082807b009c210864b0bae09d43878711128a25fc4988949033a302c5f58a310f1e33e42d984870e720afc06782890c1600f4041427584ea25cc40242758bae))) (q (q (ReplayFast.packedGroup 6 0x20f4314808f107605b4349847f135a2e4c421416d907a20d4233816c815302a403c88ed11de030e5df8b96815302a434980c308fe26b45c98ced11e5067630c86590cb60942061c8dd011e0672054c0c303da0dfc0ce82a703c628f444388550cae0154405817716821664054419d86fe10040b5cb931229046608c8835107a119c0b5816d907e060c4158631107a20fc262883506fe28ec34885710a0a153c0b6876482d718a4047883b106a1a4c14d847f100a26b44218375033a08244b9411986fe046413a816b11da23bc26288870c62060c507896511e61c3c2b885050a9e05b64bf89ba82d709d4029865d02da07d40b58183160a0b8453a8a7f002e13f40c841f58ade07d214ec183153d09d6349829b19da013a08cc65d05b632fc061c37f054e28f45338890809b006400d804d020e030c08c8b8f10d909b60008872847f15b458d8a3681c3199443980e10e310466061823f00a604641268055172e1c3c389897f0dd62d4456c8920847f030c46e808f0cae1a4c1368829107611fc11f871884db030c46e805502fe0934233847f0d26195c054823f82d613cc25f823f0d1909365c7887482ff237404788e48187268c0bf8053049a20f441f84c516a2060c061424d82fe01544fe82a7153e060c448422381d60bbc14c861b0c4219f4321843682ff00f40f182a702fe20aa0f1c47f09361864669417f854e05fc233888e82ff195c02a8855015205dc40540a988fe1a4c18f870f0e2625fc369868d023612fc06284f309de29341e680a9080905be451808f1221044e0678c2d04da0bb2027c86d057a2052026c113049a049402988dd08421994026883510da239c46387e511da23bc4fe84c5030625946d68a9f009e0b2a026c65d009a05bc08cc83d023220fa0b7c1e311ba015433f85a103ea05bc0bf8183123224843fa88d715b21b9c37486eb12fe1dd43ca851f17ce17c41a285db09961b0a0fac055153d05b643a811910ed01361708b0506361c3c389897f0da60f84614822303f2210441e8805009a20fa092c65d0d2611fc12e86150c8e156c14d858302da0494436416d8cba05b4207882882db015418c87130e2a1bac36381f503a205b2126c65d05b632fc1538053110e223c0edc8910233060c262895082270c5401e88dd011e21cc47580010d26046201ec2a70d09006600d82fd020e006401e857d0562044c31780b1082601b445683810a0a292c0df811592f609fc19d411386fe237404788130556221c06380df91220dfc2be8a670a0a06fc0ed40c78cba1a4c14d86790086202c2d0889502ee158c2eb8cbd0be100f600d82fd020e006418a803d01be01fc15a806d882611dc317865d04ee25ec282838104ea01b203fc07f004e075a01ec01b05fa041c18a80c7056a0bec00c80c711ba01fc089865d0c6209dc0d8811506fe0bec01e8a3b024a2aac4e280cf0f5d0456349847f0cf2191c2e185bd0a4216244b3848e82271974431863104ee044c43b837f007a275a089c69308fe19e43238bc3082a0ae203fc08f062a21cc000869305362a3a028c0cf13d1006632e807f0562006431780b108ee104c12e82ab1126218c44882551016221c0c187d511060bfc2b4846f019e0e7c14780510e0e1c143b6893d0d2212bc5f38b6c81631ad4059401980fe0064155888680330bec03f82b10166197417f866501620b846598cbf0362014c44488830faa223c4488075030613143cc869100321dc449d870907320a1a058c07f056202c4059404d898a033c1cf828f009a1c1c38286d70eda24f408a8265093e13a407b8337071a0e2428d40b18556109a03fc07f0c5e037c058886d004e023c475847704aa0492058c07f01be0bec317823708ee0954089824d01610956209866f0cba0a7412a40b18cba11dc209825d03f202c20cac65d08ee104c12e862f0c8e0ad413b823912f615241c040b18cba11dc209825d0c5e10fc415882704ee08e416f8b1512f60e042a6853b032a02c20fcc1e303f109763498166849b11dc31784130cde1974110824d04ab0b84192867f192a0db42878a52849b104c23b8dad100a2da43748cd5086d08de18a81d7004e00040478693053620ec186881a83af015c43940df85f60a9c6aa80df0fae25e43498643144a015c46a84131119046641d890f00aa119c14d8d0d1035037e15382db04e501fe17e82fb018e01fc06f886d110e06c409240df8cba08dc08c80df05c232fc0d88891049a223a06fc1d708de093406f40d981b2151a06fc83d01be20720ebc25508ce075c06f825c836318c41f281b083af20fc413869303ad097632e8807103e1dbc349847f02cd095642c891905be1a4c0ba411991ba023c4878467023108de32e8863105221e442381970c6209dc02a856d07ca0b24404816112e60974152407f818e197403f88931056221c44788630ada01542338aa51a1a060c405889105c232fa03fc221018e0bec318807f10da06c4092cdad1029044e0928183044501fe17d82210c62031c0898467036201fc0c1822307c601546868aa50ada2082111c82910f215b402a8aa480ff0bec1108631018e06c4092807f124220fc2b681f980aa2c1455241b184ee197417083d50cfe0b1c0b0859319620a9203fc0c711ba044c23381190c621974349847f053619e432381670ab610546d6880500aa) (ReplayFast.packedGroup 6 0x1eac4bf80370556160401181571702212403f88948047010c013864b003202ac06480e50f5625fc60587b70e1224ec01b82ab05fe1f54441802281bf18746d340c9806e0aac44b80370556010c03689eb1126192c064406d81be055c03640e18c96302c48187bd12921b62036c84905ba01b206fc89311121f5444181ab00fa202c16e8848806f006406f857b0156010c1418315006e039c6d383c30c3a2764070823105e903866d386150c420d6c56780c51006064417d80e081cf36b441240e186b615ec2418acf1b4e0a84074813d01c618741678c230342276201bc0190906010c05580df06b603943db80270c961eac4bf8c0b127600640708319172e25cc17d810701ce1ab401b87cf0c561f1a073c7e1102218ac42740e5838628c2070cd5f0f6e0c1c56740df803202ac02183850166242c4718801125221142b58b8f1b5a041c41282dd10c216c41378151125618c4063c57702220c6425c8c5706021af43548741018e1df43ce851f0bf20efc08740c78e121bc46828287183a09ac34f40b38c9602cc08382fd018e2104064ca550db1031e0c28b97120600fa059c0b3106e1f2c41888410356201416e882700fa055a059c317030a1fe4481804f0f6e28c46af85b310ba02a416e88208157010c013808f122e010c013808f09b2192c46788f70fda009c02787b70f8a28c46af878f19f216cc42b80a910360afc16e848717fa041a054ccf912e614f438886350e7101e63258027011e233c47b87ed0db21edc027c93b0d5a0c62021c52d0032010c3498aad009e21ec1a388790906175c2ae8019070a0d9408382e1032e20240648b3a809f14b400c80430d262ab41538240808714b402180b3003214b4021804d0af621f432584d9062a01e40278da707860bd430e823113b101e6414801910fa192c3e8831510120be44b9870f12fe01fc43d8c59060201e203fc35b148e08c44f740798e2a1b1c38986eb0bae15942f885f70b660c22027c48305420d6c2bd8acf1b4e0f0c074813d01c61874310878d13b206840cf82cf05f6129c5c8887a809b21f400c84830166192c43c86d90f621ddc3db86f10dfa24ec2d687d110de1f4c41489730ad612e462b8d530632202462482fd06021a0c1948173108d010e00c8043052615ec24182951939010e0268043020e329c32b82fd009e0c6438889490db221741758820809f195c3ef871112921b64115404d8086041c17e8019062a088417b80eb159e0d0415883190e221dd44a48d5f125221142d8856b0a3d010e16c80e705ae05dc021812d03562172021c2b100320c8438a86c70e2225243ba8d5f125221142d8856b154a17e459d851f00920fb42eb8341071e24aa00fc0570a39006e31286310bd5006600d8019003e013c02680430c5e11dc209866f00a60aac4568381109601e428281bf00fe041c32b8863004e22444b2870f12fe1a2c34685cf097e35ac46a833b016a346203fca4b022901e600d801f009e010c0298477055622b41c0884b009a18bc209866f003201e4083865710c6009c44889650e1e25fc345806d0b9e35ac192407984aa218c036c2bd1015014e23b82ab0405010e027801f0032014c02180790556037a021c01f00a615f4026837f009e006400d83150d2611fc021821b0556191c0ce8615197e19e44cd84350b8614bc036810705e604fc27b8405014a02ac10081d10cae221c447810d112901b61bf82ab018e221a029c01f003201b40294079820e0aac32b83a880a7014c15588870556076c18e406d809e007c00c801b0d2611fc155807f00da01e4083407f8c5a15e432340798cae221c447889306222252036c47f05561a4c32e825d0c2a191c2bc865d11260da444a404f803e02c4026c2b1003f006400d8315009a18bc027801f106a018c41d8477082601fc41f818308de0fd403c8829056a009c03680ff020e0e0432b8bcf0b2a15c4282870f097e25fc229868b0546301203cc01f02c5018e0478163004e20a200fc04f009a006400d8315003e11dc031807f056a01b4083807910da23bc1348af905d901fe23b8693198e32540ce854a80c70134027801b003e006403182a7112218dc4b2406388ee1a4c69d8295033a19f200fc04f0036007c03f8107062a018c053c0570101018e34981b500ae05aa00fc01b009e018c00c811900ae24442b783f50bea060c00f83730bae100448a406383da1472027c04d003600640278063062a029c4148027000211dc41f81830c5e0af44028a0b04aa03144c240a7809e058a031c3150d2611e40b18829004e023c031883a810321cc013826c80c70494040404f809a006400d80a7009e041c03180a901c221b43dd88ee81c311dc02a8a0b018a1ebc43b823f1241018e05489a300ee17d415383731159013e3178063015211dc12a81f9009d018e32e862f04e202a423b8413140619bc0708063086d038623b862f082619bc13882db0cba0a9c14c88ad01ca292c1c040a993fa046402a8057053a2442053c04d00360c5434984790152041c0b680e10103104c69d8d2d02ce094c21a83af02ca0f4c01783cd0d0204fc077815f05e600446998081014e087a070c0e102322ddc0f0416d88f21a4c153855f082634ec6968435052a2672054c693062a02a40ca82368233015c47540a98d260cca026c0190036013408c81070152)) (q (ReplayFast.packedGroup 6 0xdc00f82a7004a22b41be84130c5e008c01e8037004a03ac68c403d9016224c01e817d112100f600c82fb13d6224413880f918ca2c5431182c704321442012c01f054e02ca00fc019006e00f4051801f08f618bc209866f0aee0df44f18025050a093c07e86d4803f006401e80370842007c23d804d178e009c054403d803e006401b81d7004e023c41d803d122a01e44898b8f020e011460a403d804e023c46787ed11ee1364325804f0aca175c3db87c519321e3c67c8beb0b66121c023401f803200dc00f803d06fa0a9c142403d803200dc00f80a301cd00de0208051124a00dc43e8315003204f403689290902008c44b8631007a211448f8901020e225c262818312b20bec495856109f636b4412805f13e5014618a8019006e010409e805100db12042bd806d0f461a6c53c4051806e0c5415a8037008204f400c8315007a014203fc1370649014631880370032010409e84810046014441b87cb10621f3441f883d105221040c180c308ca13142ff8107120a0bec03e8805104e017c2fe4051806e2374047805080bf186420b81e507fa040a028c8dd152201fc05a864b030a038418b80510ff2249c262804f038d010601b8315056a017c4228019008200dc43e84830046031c494857b06b600941c189ef024a0c643888cd5159d031e40088e3121618c400c8483070a15ac5c78dad020e20940c488610b620774063892a80bf00640208483006e2374011805f0aee03b41ad89ef024a0c642bb835b0a0a291c32586310e1e25fc34585cf18a6153c6d3843d082e00c419d41258032291c17d82fd020e0a84082c2770b260b241638161034208b41c3821c81db192c00c8041090600dc46e808f009a02a441b87cb106220cc4208a3103561eac3db880512fe24ec38480ed0d160c6c2ed810481db1f3441887cb106e01f434188268153136418b818501c21fe43fd804f0f6e1f145188cf90f1e357c2d9885d01520afc41084870d061d4a05ac1851235017e020801909060e0c02f80a58af601b61ad802587420e6c052802500b9017e02084d9006e2374047804d15222f1c6da80518c960c5c0c280e10ff2249c02785d70f6e1f1464c868919f21e3c2d984c9008f02a415f4041806e23740eb806d011e23dc46784d9111a192c3f6801900f2013c48987b70f8a15ec5188cf90f1e357c2d085b310ae02a440d82bf090a121c3a98beb0d120bf448a85cf020e311c4f78bdb182e314c0e2824b067100f634d8aac806f006401e8481054e00dc31685770082291c2828297140a011c1cb40438c3a14342fd4041806e0a9c4158897003215dc31688930ad616b466b8d570f6e1ec42e786f10eee2f6201bc01900460a9c01e8481070603242bd835b07420e6c02080a5151603b402e402380320c54011804300a218bc23d80370b020aac158834300ae19cc33b80810786346464a8413115a03141ae837d1122060c431898505c203bc008827f016e02d431184530a220ee42cd84d302d20b3a01bc01900a2010c0118315024a015c040812d056a006402180510c5e049418a802300ae020409f8037020e0bf44b2870f0e2225fc4988bf7146e0e1443d8c6b00bd00de209801904ee25ec0fd8a91006e21e40cb887b1a2e32d40ec413f824a04fa096c10d16f5049600c805100860b6c08382fd0cae049415389650e1e25fc09688ad06fa21c434585d7112904b618a802300860bbc0c982db056d049618a802300860bbc0c982db00a2199441f82951a3234e2028c0430046049402888631122223c061810705c2109a028c2b100a1049615580518086006418a812d090201442bd810d0c8e18c46688d7e821b19dc1e1405180860494086886302a2060c1b7818305c20144405415180462242086c04300460b6c083810d1121049600c812d0902010c31882a7027e05440b3816502be060c170815708ca04920b3c15100320a9c09f80430aee059601b815f820e030c126415780a220720a8c019025a0a9c09f81830842010c1c2882910ea21e4437886901861194262810705c2065c40483210e221c4c38a87170eea1b4c363876d019a24bc132856b0b622f841a8851e827f010c0118877171e36b408382e1103d04b6011812d027b0c5446e8001058504b6011816f00860b6c153810710aa030c047890e80c7018c41d4125898a27a419080c50e1e1c4449882870c0e183450087c8823315dc02f4115821e2012088ca431045043e5d080cf16150436061888e81f3192c2a08848816722342a1808e815721cc43b80f910f901b648b889d011d010e0118019062a015c34d80430af62dec03682ab10aa02ac1368481155a0d6c3238383074207f46bf40ab856201b600c80430af6008c18a869b00da0a0c01380010902191c31882b480db006401183150d36010c2bd852d0902191c3188d7f0526218a021c023062a1a6c00c80430b0202ac1a182ab112e01b44f5866a8087008c18a869b0032010c55680ab016624a4422892b04de2e4c6d68861020e0b7441240ab80460c5434d801900862ab405580e7854e032644988971aa62252055c87d00ff21e46a9887a8087015c48b89131222192c2d68a4e80470064011869300860d1c00d8a7a8087006424180230d262d1c0218371006f0b846d684c310420774411402380462b0c01b40238c96006405580c901ca) (ReplayFast.packedGroup 6 0x218c44487d51106224423284c5007a044c0c1831b0b2a0fec165403d802e006400d80370046009444888830faa222400484810562218c447866505f627ac632803d101632cc03a86ab0f3100f6232804e806f005c44b8009006e006400d84810562005c4318d6f14621edc384803d19ea224a01ec009006e006400d84810562005c4318d6f14621edc49d81ab10160c6444187d511121f5c03e815c806f0064004858100460e0c00d8481007a009401b835b13ca0e6c02d8d5b078500de0218017111e13142328893112a220c3ea8889006e218c0c1803d0cca215404785d70aba2ecc022811305960c7a022c017006e218c44a81dd1092175c4478465098a15745d988830faa22243eb81830032006c240802305f627ac6328b15008a01fc405404585fe0c0426285470dfe1c1c4bf876d191e194c25d40438032008c00d803d004a005c448403d8032006c2408383001200f44f2835b0b0207f44db8da6807b005c44a8017112e354c44940378562002200dc685002f0aac004c009062a0ad400c8043006e028c00d80370032010c00488ad06fa22441b98413152200f44b2870f08c62252004c0370086006400b862f0902006c0118119008e20fc4218183054e028c2098019008a00244b68106808f00dc02180190146006c00c8017008600dc209862f0902008c02282a7008e0024083865712ca1c3c388897f126228dc62c4009882619bc13b897b00121fa420e83250b1e00742e5400984ee197402f8511002200240d680ef138604ba02fc2770772166c09782cd016e026a028c413034a188c32c865b14ca0052022c2fb05fa041c32e827712f601ec1634043862a010c15a80510086011400d883f107a13140c189591051014602180451052006c41f883d08ca005c41887cb106e008c17d82fd020e19740d88805009f033c17f83010306345c38887130e2a1c5c49886d30d8e1db42a384bd0235011601b8019008a2ab42bb801700861204011806d009e0d6c4f786711b4e10f420a80c5032203ea027c05f030601b4022853b00320e144b2870f0e2e073c4bf876d07c2013c46d891b08ca1314028404f80da006402f89650e1e25fc1f087170eda1c5436381cf0306011429d83850ad62f840318465098a359c4fc890904ca013c1bc40638ad6017c00c8017006e01b44b287130dd61c443ba89310306011402184810046093443a8063020e08140d8841d03a22c5c30e84a680bf00dc00c80450aee006c00b80430902008c3fb887700be2e3c08381b1083a1e9414f8c5304221874192406d803201142bb8037002e008c17d82fd020e1974036835b148e04144f7406d8036010c00b863105f60bf408381b100be09dc011865d0592058415281d100da0f7c43c406d9a2e1c4c375820480c7055c43a405f955621da022c01b0032005c01b86310086008c1c1804d008a017c41f883d1086258c51c405f9522108402388dd00320e144b2870f0e221c4c38a81cf12fe1dd437586c707c2017c2328a3913f2250c4938653183a175202fc3e111a6247448d8b81183a2f842ea4047924621dc49081dd161e216c2d08b8f09be041a022c2fb05fa041c32e8277059205840f24043854e011429d8043008e060c00c8385111e22244418465098a25943878717039e25fc3b680519ace1a3c4fc826506f2174c027c6551949011e153801b1121010e01b801b002e008c00c82fb00ee27ac63287d704e20b1c0e082710902010c20e8a290421011600c8037070601340118481054e006c00b804701d6088c4e1843d13ba0a441aa867f1122060c02282fb0e6227aa026c4810149011e5828a91008a0c0417f889300ee223c3ea8883112a202c23284c50bae25cc5d987150e2e1b1c3b68be10975011618d870f12fe224444a8a39111d00f600d80170046006417d807713d631941398271058e18e403d8a02806f006c18a855f054e029a00dc017004600642418693168e009400d8b7b00ae245448981dd172605d2012c483197e186432c865b003f094c21a83550e85006e00b801909061a4c5a3880d011e018c48a85d7111a006c1538a7903ae05fc489822f020e0a6c1f94017802e006401b801f10fa009c0478917062a0ad408c892b0826211423d8a43014624a200fcca7002f006401b8315003e009401e82b502320c540128019006e007c01e82b5082611ec01180470fd200b40518017106e20fc4148841004e01144b2813b19e200fc41384bf020e007408e8758808b20c43e5883705f60bf403e8107104e09dc5838b1317f5005e00c847b0826192c00b804512ca1c3c388897f12621dd44a483e11a3232540628341009a1fe446d8879124e342c01384e10bba1a2a026c28f132621ea022c8771246290c49040178826006423d802d0fd218bc337864b00460bec17e810704ee2c4c00b80450eb6197c65986230a1e308a022c2771626104c2a080450ac213ec4f985ed108d005e17d87f511ae23fc43b8921002e01f4583885a808f009400f804d008e20fc08a8828809b007c0128019006e028c01e4047803e009400c8037007a104c23d804d008e04444044047807a104c00c847b008d01364e78920808f265443b8a43124500f618a8081011e009c0554025803e006401b8315007a0092022c85f003a092c3c24041909200741258798807b1a6c5bd40258032)))) (q (q (q (ReplayFast.packedGroup 6 0x44e28580fa8223141407d410d8a760e0a085c53b03cd010629d8380801f1284020400d87a21012002c00f000a003408582a90fad042e0048796816f02dc075410988da1cf204ac0950725013e3da877b009d04163a58abe820712a44ef40918c9e024207fc65d05aa1a5433e40fb8012116207cc64f093a199a07bc4ab13b5005e3a3801681a713c461d40638b6215ac3ee88b100c614643be87770e121bc43ca8d05040a3074069826b0d3e1b8c2d8856b04de09142f840d38b6215ac03185190efa1bc410281d116d222d43848a3711321ddc3ca80f7051602ec32e80c501ae19f445d864304de17c450083a31185018e26c85b10ad6182c07b80d30dce1bfc3b2877303ee0a2c28f8523018a042c1a0806281ef1afc46240d3839e13ec46184f90b6215ac06987050d5e1b1c5b48205116a07445ca821081a713ec27f86090c16009c3ee88b1146e0a2c05d8899018a034c06b865d0cfa22ec68c8643117a10f423284c50682271c05ec447088a03dc05e40ef8a0a29c2076c0f70e4503ae249813081cf009c1348bf281cb0a344df822681c3195c15d8a1f023e04845984047808e0a1a025c04b1099037e1dd80150016004c19c833d086903262dd82270792147a05dc287051e09a4067889905c2203a053c5d903aa1512000c001014e1a4c0ce86790b8616f42948a411545029e00085710afa15ec06480a68003037c2d5882f0176000405340bb8d2602ea06fc0df06b602c64ec80510879029e053882f147a02c41bf40a7916a22fc46183811ada029a000c8b500aa22fc2b786310192141405888bd06fe00042aa86f11575032645f88b511860e046b680ff117902c623b84130c5e220405888c10a0a03fc064862304a61f8a058c881116a015445f846f08ee104c289823906e6296c399872b0e121dd4058856f162d03662e385bf1545032645f8611019226b453c88c3070222d46b688bd01fe22b2064c19d0d35031e226837e8097170402540c38ace0c4a00bc769002d02ee03d8646816b02a421084d90a46219a059c0b7059102c615388668157197c1e340a9854e2202053c8ad1179029618282bb02a61a3204dc5d10265023e30b8619185e170c21d80510a6d01f6349852280eb1a2c0ac868880a3014403a88c10b5620bc14b8867018a01e41478a83116901462d5882f00a2029c45a4051818a014414b8867051e24d43d880751182043407288c480f3120402687a314f101d62d582970062144c02881cb1a66219c06280ef051e0bc449a88c50f62335a028c07d116a01442bd805100ea068c284807d116a28442d0808f00f216f42e1867d154618e44b3408f852e219c0628d99118901d6028807d116a00c43cb80bb1b4d01462d588c1052e219c01880c503960734699828f01de1bfc4bf882f0ad601f445a807b00ea007444c81a3034a067c04d80510c822ccc45e8657098a323c5f585cf13fd01f6047807d118a029441780a7852e219c0628a22814b031414b8867051e24d43d881bb1abe213203ec5ab011e01e403e408f852e00c42d581cb039a34cc047409b8cfa1a0432d8526811f20bc43380c501de007444c8269080501d603a88c4811735b445e408188ee0dfa03fc0b70172009203ec297006201ec53f8c130cfe07242e185250346259c551407b8c62220203cc6170cb2196c3d48aa30b860674298863f0d0101de14687770c160d6203ac5ad047901b623b8c948003119426284d90c5210fc3b887570e6622d41bf836307ea35b434888c302f205c40c0862d101e01e4223810900ea220403b82ab105e0a9c2b78867072a00041a0806c80f318b43e2877d0e661f7445886050c12122434485cf19ee0f141e58079072a145c02a88c109a228aa03cc55b0ad205ec2a74075898a1dc423288b50d2205e44078d6d118618b40c0817106c60fd421f837f09b218a43e287330fba22c40798109110201e417d86c300ea0f1428283950ad2230203cc2ab054e2a6441788670ade00041ca8341087603a4071879680ef35b4461862d098a18a43e2861d0c32190c322854f1746173c2c68d650cf2231203ac7c50e661a3c36185cf078a153c2ad839480db18a43e28757086a10f430e8409082e03a4223879701e622040ef85591531018e68c843d117a116c24084c50d2222d202fc5bf0bbd014e4ef895512a5013e333860306b1011e134887e808b11ac27340238ca2008a021c9e70b8627ba020c40d085100fe2558134807b052c0f440378966022a016c64f0335009632f8d7c804709a43cf895280370074424401788ca25d2004c019002e006c05180190012005c317847b0562006c155802500a622b41b9837d10c6104c337802311262254448818303ba2abc424878912761c245e78bff020e197455988830faa222417d8301162a0364192880a804b005c00d8413003211ec012835b0872031400482ab0562225c4318b0b01c9009600c8009002e11ec00d82ab004a22b41be8871082618bc158889710c622244498891006e33c409d82bd12ca12fc405803f08a61fa4016810712f2236402040378032002400b847b00360aac44187d511120ac4431841300460bec4f58c6500fa212458a810f101600b43f940258032002400b801b05560a141be80c88037002415880b0802f006400d80370046009433280090562005c42a808f111e) (ReplayFast.packedGroup 6 0x5b609e816c847b076432341f7855207da11cc64d0ba21cea11bc1c702f5008666b87ab0f6e1ec437e87770041078e0f18498835f143c0d78622845f002445e40338066066a0c0c417030102ce05c80b28247139c04c84e4820b16e4336404f88d612a406b85ad009e04144ad4121827a044409240e18afe2762049c20d038e05ca035c17f058d00864bf870b0c9616c42b58c7d1926365c1d985a91892032428f8c990c1618240498c070042029467b806b01c204842528687091904860908123044508b600488ba8423076c323420d838e076c1bf41fd882a24b20e1cb6916ba2cda0d6c71f037106762e0827881cb071c53c407f83b2075c323405790ce015c2d0807f1176000422d863d03b211dc2408645117a22d41bf83f501ca1ada047c6a1011d03962b78b6900aa1bbc375872f0f2a2e742f981110b9e046a03fc86700fe039445e80d7084201f40ce88b50b560ad414786310e0e29e43a584eb038d067651186b681cb108403e8b7b116a18bc06b8a23105e15f432380f703b501fe43380d7084201f402b85c50b42203c14d81070d6e219c13482890e0a1bec383874b0dae213445880e5044a0834440863103fa22d45bd8a79038e22f422d8b6b081631cc50c86b90421015e00c805700fa19e2033c53106822dd42174057803201fc000401980120274004801901520abc00cc01900ce21cc41d801900ae19940048d4f1176196432d87a71ae6206c0d6820111d5019e0048067045e20bc433819d001206dc11681c2845f019c02b8a72845b015c0ce865b0cb2185c2bd81ad0a62004c002406780ce08ae00488670552218a033c00900ce20bc0fdc2a91055019e0ce86590cb607ec0d6822b00ae006403e865d0cca019c340422b8012070e32e810704d207f445a41ad80ae185c0d64029838600a2113c1c30b4503860e180e08447070c49b403b838600ea10fc1c3066d08760e183dc8437070c1a5421183862e6a035c1c300d508260e189a4840b070c15f420383862fe20ffc1c30e3506f60e186bc8373070c39c408f83861a9a033c32b00cd001e00380110391015e32c865b0b86004c005801500321e9c02b8797011e067432d86590b86004c005801500321e9c02b87970b8a0a0c15981c8833b196c32c865d0c2e041c0bb8269033a06f40dc85c3002600540058bfb032214d42bd875503fb035c20141b9803205dc03e81b90d0101f634a807c837b06e400480190cb6196433287a71a9e26a20dcc19d02ee002400c86170cea14cc0dc8203117506e630b86750a6615ec0048b5f02ee185c33a8537068219cc0ce865d020e09a4004865b0cb206e45fd882f079a0ba440280f7037a0cac0f241bd81b627ec60041b982ee185c33a85370682128c3748b68833b0acc0ce40f788da036c1fa84ab0d4a03da0cec0090cb6196430b8aa30afa29a20bbc17710c60abc004888082ef0a9c0048bc08033196c32c86170f52006429b85c300122a8c0bb808f855e2f0a00cc19d037a14ac0dc83850cb2196c3d48019027a18fc102806d011e1a040bb82e31af506f60de86590cb61ea430c86170a6a07f414b843a837306f432c865b0f52185c10485310a6a07f42e181ff0372004c0ce84810ea908262bd8209001222d20ffc619006210ea0dec6590cb61ea430c861703fe14c429a81bd08762f0c004817700a107fe32c865b0f52185c0ff85370b86004c00a800b00121e5c1568bc302ef196432d87a905060acc0fe8209070a196432d87a90afa04f410281771ada01b441e42098af62cd20bbc2050d2a196432d87a90e0201b40bb82e91ada1e2c340420583b20672101c65b0cb21e9c41d85c30d2a15ec6b988eb103608060678a2283fb196c32c86170a6214d42e185c503f700543ed41f9892a125c31141f780122132098c13102222842027c5ad009d029632b80a483eb19446454023804e008a053c565014d07b626c840683d3136426a412f89ea04ba0f3c4f3025d079627b812e83c7133c09741e187fe04ba0c6c18d025d077e34c812e83b711e409741d988fe04ba0c7c18f025d075e349812e839b1a5c09741cb88fa04ba077c1bb01dd071e241812e8387002445b82a9111102060b480810c8d065e13382690c461984083408b811622d2047c65b0cb21ea4047407f8c8619e201ec03d1a91017e03f819700bd07062338b9c837f14240c441b58222188a0d8c137027e259c00e41ad86ae3332097c00907b500760088217003a04ba09dc4130276188a002c00507b106ae0028324834b001454641a1800a1f9a0cdc005193d065e00283b6832b00141da4193800a10920c8c00506710626002833e830700144ea4181800a0cf20bfc00506150236002808c82fb044409e8534803721fc00d880a829b131c0a684e68203033c66140fb88ee040422a40ef81de03ea021c04301f505ee5a380fa82ef14ec4e24175940a03ea0b9c9f701f505c612780fa815b02b407d416f842203ea0b6c9ef01f505ae20d80fa82d32ab407d41678f9203ea0b2cc8101f5058663b80fa82bf2eb407d415d977203ea0abca3f01f5054e4f180fa82a326b407d414b86fa03ea09fc50d01f504f62b880fa827718cc07d41378c5a03ea09ac57901f504ce2bb80fa826315cc07d412d8aa603ea092c55101f5047e2aa80fa8237153c07d41198a76178a08ac53b0bcd)) (q (ReplayFast.packedGroup 6 0xd0429a853104621684119815b018a036c0a240ad8ca209a401383a70b4a140467c85d102b60b643d580dd128a162c107821a806f00944628899000623042bd80d901aa14c42c28341005b02a44338a370ca202a4433826900fa009c45886ff0e0e24d4385897f0e961ec401b802d020607fc3b085d7014a1a2406b807b93821332012c003118215ec03e802504fe01ec09080d901aa197c10c86230b3e03041678259022900960548867004a036c00188c1017a15ec05687970cc2065400a85350a660d042d08279118a12d403d86230812090c21640258006230405e857b04e2009405686610256065416682170f2d00961388003118215ec13f8129004a035403d812081ab03645368aa2817b071415840ad81b209b4128879680fb01f438286af0006230409e80a910ce04dc14188c5022216ac4178d13015a03940a888b505aa083402a8abb023d02b64588003118202a44338283118a01f449a87b119f200dc01681b90e4a035c2d582b50e0e1d2c397882f0c8628c416b85a102da057c1a08015000a270445e837b02c222d416a805508da0e4203ec0a90e9e219a007c07d02f5000e2d5882f0152219c2b5842111621f7406b8aff116a000c2d685af118a01f4126800f113209a414586ff015a08dc27d89ed128a039c0e9821a815b16ac41780a910ce035c00185ad118a108403e824d113209a414587070e961bfc0e7800f0b622bfc2b588b10fba11ac5f185a701aa089c28a8725015a281c0dd8291169502b621080a910ce01f445a815d06f20ada001c0a910ce16ac4178aff116a035c2b58027084222c400188c500fa003c59183590a3e312411b815d0c1618241a7846b117a0a2c37f87070e0a073c3a586c7017a31cc26d85f8801f035c4f840038b5620bc054886701ae22c43ee82a3069e0d3400188bd051e118457f80d70ad6009c37f87070e0a073c3a5893d001e2c8c1ac820301da087a001c2a3068202a42d582b50c62219c4178aff116a013c0e380d70ad6000c59183590266052c27c860b0742047c14580490861000e21f82a3069e02a42d582b5105e219c0278aff116a035c45887dd0ee61df43bb89450e121e54682828b0c0e09ac001872706ee054c2b58aaf0c3a2e5405642a3815216ac417856b10ce035c4f8851e82a718c40e3856b05a6190457385f10296054c2e782a302590b4e31881c715ce0572097c12f0045078e29a85390c2e078c06c42bd80fa190c4e1414382860af20a2c145057905060a082bc85230a4415e418d831a0af20c3c187057901be03782bc80e301c415e40e981d20af20c5c18b0579087616982bc829b0ba415e40e381c60af2039c073057904ae09582bc824f049c15e413982720af2094c1290579048e0a68122817b112c05e421b8c1208720dac1b5043508e62d282388177002405d41bd88ba06f20d8c27d036103ee31780fa83eb09a40fa42658ad6099216ec56b1675074e31381d284db005413641218cc2251a00ec27d003902063d18080813f04dc090400d813e0032168c93105a109c613882bc85b7137410242d98c1e19a20a3c147057908460ef821085af16d46cc42218506088411542838506015a0b3c4c508ca059a16ac56f116909de13b83ee850f252450b828684a30d7c12840d181a2033c43941b78c9606da165c8b50596231211bc1d7046d092637f87ab049108be00488b51ada08ba0d5c2bd030206aa139c273057904be3068605145902de05b812e85a3252412442cb8b6a2bba041c9310105063e0c782bc858f073433c4249805a00dc67c824903710af600482bd101d0b0e0ef8236857f192c4b840d3802a034a15ec2a910150ae6689889683f70acc0fd4017802e31ca06ac34f01aa2a0215bc42311790ac62bd8a5e854b2a6c64b8d2a8153002415780a884db0a942994221801202a20fbc26d03ed086e110821a833b06740fb42ad917207da02fc05f03ed06c60d881f6803b00740fb40078442001a077c0ef03ed036606c81f6804b00940fb42ab89be07da153c3e903ed0a9627881f6853f13b40fb429d889207da0c9c19303ed0a6e53981f685331b840fb406f80de07da114c22903ed086610c81f6852f08842e64233846607da14ac5bf03ed0a4e11085ca80e301c40fb4217842e07da148c2f103ed072611081c8847708ec0fb407380e607da146c5c703ed0a162e481f684f317140fb4231846207da13ac2df03ed07160e281f684c7098c0fb427385ca07da138c2dd03ed09b600c88ca842b08540fb41bd895613140de4235846a07da069c0d303ed020e4a4808284cb16c42fc4205890e081212ec341148101ae00285570876186403540938126054211ec1df0479095600488c0836f16d46444015836e07da009c0150016004c19d422f8c5e08ba123c89700120aa446242458ada0fd412241bd8e8a13aa0ddc2691b0902660dd81f6812b026404a4123848e048c0de41d38a06074a108c62f0421094645481f6849f0b440fb424d8b4216c433d81f683670b9c0fb40e18366038200fc481003d092e1548d8e805700ac07842458b620ef2120c1cb03f908fe284827d0c45086e33e86810c3219645298434836b006433e4089803206d2041c0890a7a020c67c81b881c3142407041f783ee21220e9c1d313e903e62d6856f12621dd44a48d051892147c5f380f90435) (ReplayFast.packedGroup 6 0x1e5a025c003045a00b420a801116f200b4001822d082a0e1411780a910ce00cc4608509032e20bc2b280c507ea20bc054886708de01545b2402d800608b402880c500662304054886700b6141c01680e301d21e5c029804b06820d6c21988b5045e01fc2b183f5010a025441740858066230400088c5010a1684045409588de015451a83948097000455b853501a620bc2bd82cb009622d2029c003045a00b407480e30f2e00cc460805b0a0e014400088c500a62adc04a80d280a700cc4608025116a158c001822d005a03a4071879700b6161402880c500c602a44338001118a22c421988810c6235440d780af03a222644a986ff095a0814029402d805a22d4054886704021ada04ac261105d016e001822d0066230455187a900b501f600088c5096201f4417405b80b600b445a8003045a014404a402d806600b446040958066230405488670022000c1168201105e292430e8ab680b7000c11680510066230400880e301d21e5c64a8509021a2adc026882f116a2a0c02d40638b5620bc2b28001118a16cc03187b30d8e25da045c5d7191901fe00088c50c92194411f889880c716cc518405b8152219c008800319e608b202bc3a10736016c0f640338b56000446285ad0aba2b8c417402984e2085c00e812b0599004635b8177000608b424088b500aa00044628011118216b4019802903b20fd423b837f0fba03e4374879303e617bc0e885cf0c8a04b2008c5ab105e018c02b80110f2d018e001822d08ee12041bf8029027a05c444040578052000c1168481116a0764000836702fa0714165804b96522da2008c029027a04dc001822d08ee12041bf81110236047c12b8011082e059413d88188067000c116848105aa1ada014c003045a012c0ec4001800608b401480330002012e24084770115000601480a910ce000c000822c8067000c11680a910ce00a40ec80018002015c4604029800608b409b802900fe1adc09b80a910ce00a411088c1000608b40f5856b012a22d415a809b1132195c02580bb0dfe00cc30e84090826059c45e4033800608b424081370152219c11088c1006613e44f9404b8136088446080a910ce0254031813703d60ad4001822d116a12042b580a30e0a24f402580a70cfd012e2d0804b04ba147a053c6170c3200ca051c0a911d2219a04dc221118202a4433809500c604dc0f582b5000608b445a848102d2197413a81b10556012c20a82bd04ee094c0c480b302c234a418781e8812b0fd40548867044223042b5805508de02545b486ef0dd61cbc3ca83950bf2145404d409588de01540678179152900a611088c10152219c001822d026a04cc41788b5012a00a40258285082a328c0ec864316961c041484095848a02540ec81d7036900a60548867026a20bc09988b50052075c04a8b4a805304cc45a8135105e000c11680550152219c11088c10ab60fd423782ab113209a425b88bd0052031406782911a62265a014c65704d211bc02a802705161bfc383870512fe1b5c39786af007a301c08b8b6b166e07cc221802909fe039a03ec1790549015e35b84fb00ae24c43ba88e906b235c413a85a109f61574001807d0459026e001822d0b4216c4148807d8cfe1a0430c864313e5015e2eb87930dd21e0401384fb0aba000c116853f06e6015c2d085f715b22da41f68049116a12041ce834106aa146c617877d0e1202ec33f40578f2615742f84033800608b42408437086a00cc1aa8c2f0c4500b6001822d09020d6c2bd80b1000608b42408001004a184c2388a78804b15ec001822d06b61204012839b01460432012c003045a09042bd835b0902078455185070161000e45887dd0152219c01385ab105e01f42b2802509f2184c30e8057116a00b446280b5038e175c325800308ae020c3c087bd0a7e2fac1b984bf0882113c45e40038b5620bc03e8057116a00b446280b5004a000c46082610c96175c0e3857b0a12159404d810d014e06241af81c5073606941f685a11919029e04d88bd015216ac417807d005a231405a802504c2187c30b84f90816219c15a80d700462264138812905320b24187808d031a028603781428137015c45a802d118a02d401286130c9601f42eb81c70c3a13e42d5882f0aca02a4433802701360ad407e811d08aa12fc1b98c030d11026e05488670b5620bc03e802d118a098406b8057116a000c46080250a1206241af80b50152219c01688c50af6141c30e84f9054e071455181a503c61684095812f1131024606b898080af00b446280a910ce01f42d5882f11621f740484025800623040548057004902565b486ed017500960548867118a22c43ee82d1015a16ac4178025116a015423680a910ce035c368811701e629dc3de872b0ea21e04462807d0082159401388b10fba02f445e83750382028404d80a7012a069a05ec1db08a2175c15f40ad918a009445a80a910ce12a4234873c80eb02b4367897f00e902b6236805518c229da048c46d01ae192c2eb802704920b44048873d12fe1ba43c984b30d121a2c01bc1590aca030c11c85f703aa0fe410440258b5620bc03e8025005a0984462402d8006088446040258006230405488670506000c46080bd004a354444040259102000c46088c50c6200dc0fc80250152219c44c857b070a16ac417807d0aca22c43ee80ad005a))) (q (q (ReplayFast.packedGroup 6 0x19e0338000813f027c000405f80be0002056c3b1000102ae0b98000814f0444000404380860002050c15f0001027609e8000813705f4000407980f2000204ac0ab000101360268000811f0a84000408d93ca0002045c99f00010216153800080fb05ac00040098012312a03bcb7b000101ce14a800080df16f4000406b80120d4a032c28d0001013e2e1800080970d84000404986ce000201dc539000100be1ab8000803b0d6c000401b8afe0002007c57b000100262898001807a02a411580090002225a004c05b001e06cc00440018002043c047400180b60aa4000800f04e6002634a807680030aa444b8d8f0012000200bc273030e062c0c9817f011a0854045823a8013003c139804b03ea041c00d80490012061c0c58193011a05fc10a82c5027204a403582348013003c0328141028e12040948071005e068400e843a800322340478095015208ac004800100de12ac06d846b02f2260400b86d10ece1ef45b58101029200ec03982a9009d00ee0138c07019600ea039c00900021a54025808f08d602542b580a90456169c1a6806f02f212ac06d89810ece127c19886d116d62f44080814919ee1e4c083824d0be101be00480010552023c04a804b0ad602a4115802708d6035c2d38331069a013c037826905161bfc383870512fe1b5c3a5893d0faa301c5ef8b6b17c62f9c104406f8012000434a800f020e1974042404f912e023c02580950152013c1154031831e09cc039832302fe01bc050807d028e0b04018823480e7063c039800384e6000c0c9408f811e016a00ec619082a007200fc181003d023e125804b012a061400782a900ff225c0d9889703be01de14d8b71033901964ee8029028e10f40a0807102520642024c0e301d21e62022c21504b500b6004809c8023023410a82c4801f003c02580950ad6002400081050495003e004800104960024000800f0552221c44b802d012a0804008402d801200041578095009608ac02283f504ca1e54025856b0b6200b2022c00f00122d7a01ec0090552000201cc2070416023a010c2b310550046004800103be063c0a6801101fe19f432c8293154e01fa007c0090002012c05880210072003c00480a7000100e6137804a80430024000800f01360774025400f807a012c2d8800f0c961b643d587b70f621ecc3da897f0dfa1bc43bb86c70eda0114099813700ee15ac63e80650766320c62485a905ba08940aa80c90a3e0fb427c85cf0bb60d040b7811b03a207c401c804900420e94109845b041a1bcc2588b6d024501de00780090002012c15980ae808b192c02586d90f621ddc6b8400f8012000400782c30096025401e85b116461df43848a8902ed003e004800106d60024000824b007a12ac0048001012a012c137856b0b62036c03b87690f2a1be42f88a3317c201a42ed800f1002238c5b681790089003e2b580db001e0aa422d8883015901de49a8076815f058c057822a807b00f40258009000202c612580af85520acc0c2882a807b0024000803d048e071c0ef818f029a00440f2867d03c21964149407f87ae01fa01ec03d00120004025809504de029e1f38168813705a41598695108900f60048001055e0024000836b0136012c11580270b6211ac06b809504de169c198834d014e0a2c303860b06b21dcc3be877b0eee25fc359874b0f2a00f45b58bd117c633dc16e409580120252056c74f014f16c438387050e961abc49e86c717c607bc62482dd0406097a051c2b31075026e004804b0ad602560fd8000811704e4162408584e619f2019c187006501fe0a380b7028501f60508be9028d01ce0c78273065d018e039814280b700240004053896a0422028c06f028d000e0938002809703d412a402984fa00a2019c18b011900b649a8777152d009609f8b02802305343404003828608a41624001800608b4012802d000223140548867002210f4028817d00662302016c003045a00b400088c506b6012a016c02d068222d446085690002016c462402d805a009409b8001118a02a44338011000608b408883670f5210540cb89c300c603142d084e2805b000c116802d00a60d9c1ad8025027a044c09b8003045a018c2c6811b024a0dfc09d8d19017206a43cb4063804a04f409b8011000608b40af8051086e34640c0837f02ae05c40ba405b99ae000446285ad0ef1014e00088c50097230405488670067061435b402d8002231405488670022000c11686190c92197c2c8889904d200b446086d907561eda016c0250022000c116815f00a22772012c011000608b4012803313ba00b2019c0250022000c116843d004a00cc4608011000608b44e187a8805b018c01988c10152219c00088c5000608b445887dd0b5620bc029835b116a010402588bd110218c40164053804a0044001843d045900b6233837500aa15942c2802706820d9c0cd802d11a21ca4399872b081206040e787090d66020c2228199050e341416d84111a7a088a025c025006623040088003045a18bc20984550872234405f83671aa203ea016c37508ce0e42012c5ab105e00cc460804b004a22d40168485018a018c00088c50152219c45887dd051e1bfc382897f0d5e1b1c01bc64b0bae2fac01b8b80809700b402988b50b56012a029c0331182004400181fd0459012e0628003045a012c03e80e301d2) (ReplayFast.packedGroup 5 0x2ec08c810b0025000615480070456000417d8003064e01da001c0050c962e04446888f0f7a24e456040018456001c0fd801b020e07ac001800704e6003c000805f002a002c078829d0252018a00ac0150cc202ca000c0510282051c094812b00e2000405c805d0305000e003827300c2000c083801b96422232003c00f003a120400d804d000e015a00dc005003a01b40864009800a254c49a87b10e0e1d2c1348565004e192c642824905a21284259870b12fe1ba40528beb19f206e40ff871f0ec2002403d401582560874064802b0281004610e80108027062c0c3803302fe064c02240078132006c0328014800b016c002803d003204dc04e80a705661a5415482af0c8e024c06080430456116c016807d01560dcc0638013009e02240cb8039019e12ac14487070e9610bc1a0809b000e068c07f8280807300f4012c0190d2a0092016c137013a00f434a864708b60abc11580c1000a0acc1548093014e0e1401680cf009212ac03389810196168436887d502f204040fd828f16d6033438387050d621d2c37d803f066a10bc5f18069044a053c01c40498552012201cc06b007206b2040c1790379012e10080a2807b00f4054800500b6012c0ef82b30125013e00288eb038620ea025c22b05720126002888c808f1944134802704921c2c4bf8a37014a0aec3458753126a122c3d88a0c80170214005403b8032013c33c4035839a00b2017c1cd0181000e131817f000500b600c8025829a19f200ac02f007500460c5818702fe0042002c05b000a006409b809d014e0acc15486950c8e02040ba8165023e022c012400580b60aa404e8137015208ac0538005002a1684123864b0cd200b43db858d0e12046c51b8081020e02a402d822b005a0cb4193859304ce06da016c0a90456027409b805b0566029c14b804b00da026c0ba82d706fe03140564015800a02a409b809d014e02c405080b7006a00b40e48175033e068c040837f013e190c209813b012a165c33185e50922270c043834908a5001604e813700b6029c002806500e60acc0238015012a198404d801302e9011e0548005112e08ac08385a112661edc3848046802b00541598137013a029c12781b102ca0cec0908012802b0124061809a800b027409b80a900b608f411580a7014202f405f80b7002a05d400281810102190c44b810f01c610da037c06f01bd032610e812b028500060df800081870714000409981320002060c1f7000102fe0778000817b0ab400040bb853e000205cc26d0001005600a8000816f05b400040938126000205ac0e1000102260448000816304c4000401980320002057c2410001)) (q (ReplayFast.packedGroup 4 0x23c01440038012003c005822b000603dc0254003800a0fd42b18003004a2fc2001c0050bae192c0014009801e002c15480110012225a008c22b056620ac44684a9000a11bc2eb80910f262cf2007c2a90002221a005c2a9000a000402088ad1411002634a80c0800f098400240038b6a3232000c2af000a000434a8077021a003c154822b000e00d400181c701a222340fd856515121c1c382888f0e961abc230840b012e10aa003c22b000e000434a807705520024040888e801300940004007800a000434a8077021a001c1b540038002073401d8019015e072c03782c680030004001800f03be084415982a900f20abc1158897111a115c230888e80072fc4125800100120aa40014009800a009c258800706e6043456881fb018a1e3c6d487b70f021c24144860b0aca32b2003c2b30099000600082a9112e001415482b3000e0984415400783be0aa41598079055e08ac1c2882b0faa220c44680d7001200c40834001855e0002001cd13111900065f88005000208ac001810d000e001432585d70b6a19a43d5897f191e344c4874007801e0074240804d011a015c05a8059075a0ebc00f4003800a0acc00182610456344c41d4003803a01b2000c2a9112e08ac00082a9000a00cc00382730566006c083801700220854039812b0272) (ReplayFast.packedGroup 3 0x2d82af0552003c115800300022fc401a820100410006000800703f50006001802f17e208ac0008005001e014c1b54005800600bc5f880050456000c15480010bae003c013864b03f6002c3ea8883111a223c004846d01ae01d42058ce916aa041c0118047190a140418184b30411002e002864b0456000c0ef82a9031e00040ed87d511062234124897f17da079a004c1df00610006002800303be076400482b30552003c1158001008201fc00281d9105601542f487d51106223c04184670dd21cac3c987bd16aa2e741f88036801300040c7827303ce079400681470286038c07480eb0356))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h12 h18 h24 h27 h30 h56 h58 h60 h63 h64 h92 h110 h122 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3935,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1019,Z2055,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z321 71),(R Z4035 u27 27),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1282,(R u124 Z2263 124),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R Z540 u76 76),Z4119,(R Z540 u76 76),(R Z540 u76 76)⟩,(R u63 Z1563 63),(R u57 Z2499 57),Z3564⟩,⟨(R u12 Z776 12),Z1814,(R u124 Z2693 124),Z3786⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3974,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1076,Z2117,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z365 71),Z4054,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u92 Z1373 92),Z2335,Z3321⟩,⟨⟨Z605,Z4147,Z605,Z605⟩,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z2568,Z3641⟩,⟨(R u65 Z843 65),Z1868,Z2753,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3993,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1129,Z2175,(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨(R u65 Z431 65),Z4073,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1487,Z2383,Z3386⟩,⟨(R Z701 u110 110),Z1712,Z2616,Z3696⟩,⟨Z907,(R u37 Z1907 37),Z2788,Z3884⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4015,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1220,(R u12 Z2227 12),(R u121 Z3150 121)⟩,⟨⟨Z472,Z4094,Z472,Z472⟩,Z1536,Z2448,Z3456⟩,⟨(R u71 Z742 71),Z1755,Z2651,Z3752⟩,⟨Z961,(R u37 (R u7 Z1973 7) 37),(R u63 Z2824 63),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3962,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1028,Z2064,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z331 71),(R Z4039 u27 27),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u37 Z2281 37),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R u12 Z551 12),Z4123,(R u12 Z551 12),(R u12 Z551 12)⟩,Z1581,(R u121 Z2523 121),Z3570⟩,⟨Z788,Z1831,(R u37 Z2710 37),Z3792⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3981,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1105,(R Z2140 u58 58),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R u71 Z369 71),Z4058,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u124 (R u92 Z1427 92) 124),Z2341,Z3328⟩,⟨⟨Z631,Z4156,Z631,Z631⟩,Z1642,Z2579,Z3652⟩,⟨(R u65 Z851 65),(R u37 (R Z1888 u5 5) 37),Z2760,Z3868⟩⟩,⟨⟨⟨Z141,(R Z4000 u27 27),Z141,Z141⟩,(R u71 Z1161 71),Z2194,Z3105⟩,⟨⟨(R u12 Z444 12),Z4080,(R u12 Z444 12),(R u12 Z444 12)⟩,Z1496,(R u63 Z2394 63),Z3415⟩,⟨(R u7 Z710 7),Z1727,Z2623,Z3712⟩,⟨Z911,(R u37 Z1912 37),Z2799,Z3898⟩⟩,⟨⟨⟨Z267,Z4020,Z267,Z267⟩,(R u57 Z1242 57),Z2234,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z484,Z4104,Z484,Z484⟩,Z1542,(R Z2460 u64 64),Z3509⟩,⟨(R u71 Z751 71),Z1759,(R u56 Z2659 56),Z3760⟩,⟨Z968,(R u101 (R u71 Z1999 71) 101),(R u56 Z2860 56),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3966,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1044 u5 5),(R u57 Z2076 57),(R u121 Z2935 121)⟩,⟨⟨(R u7 Z335 7),(R Z4043 u27 27),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u92 Z1316 92),(R u101 Z2316 101),(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R u12 Z564 12),Z4133,(R u12 Z564 12),(R u12 Z564 12)⟩,(R Z1603 u127 127),Z2537,Z3615⟩,⟨(R Z805 u76 76),Z1842,(R u101 Z2734 101),Z3826⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3985,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1120,Z2145,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u1 Z398 1),Z4065,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u124 (R u92 Z1435 92) 124),Z2345,Z3337⟩,⟨(R Z651 u69 69),(R u37 (R u1 Z1666 1) 37),(R Z2588 u122 122),Z3658⟩,⟨Z891,(R u101 Z1895 101),(R u56 Z2766 56),Z3876⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4005,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u71 Z1169 71),Z2218,(R u57 Z3112 57)⟩,⟨⟨(R u12 Z453 12),Z4086,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1528,Z2415,Z3433⟩,⟨(R u7 Z719 7),Z1734,Z2642,Z3718⟩,⟨Z917,(R u101 Z1935 101),(R u56 Z2807 56),Z3903⟩⟩,⟨⟨⟨Z290,Z4024,Z290,Z290⟩,(R u121 Z1268 121),(R Z2244 u60 60),Z3186⟩,⟨⟨(R Z490 u76 76),Z4108,(R Z490 u76 76),(R Z490 u76 76)⟩,Z1546,(R Z2483 u110 110),Z3515⟩,⟨(R u12 Z765 12),Z1763,(R u124 Z2675 124),Z3764⟩,⟨(R (R Z993 u18 18) u24 24),(R u56 Z2023 56),(R (R u56 (R Z2881 u24 24) 56) u64 64),Z3923⟩⟩⟩,⟨⟨⟨⟨Z35,Z3970,Z35,Z35⟩,Z1058,(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z343 7),Z4050,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1339 u122 122),(R Z2325 u110 110),(R u124 Z3309 124)⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4140,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z2563 u18 18) u58 58),Z3619⟩,⟨Z811,Z1856,(R u101 Z2742 101),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3989,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1125,(R Z2167 u122 122),(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨(R u65 Z421 65),Z4069,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1469 u30 30),Z2351,Z3380⟩,⟨Z680,(R u101 (R u65 Z1692 65) 101),(R Z2593 u122 122),Z3665⟩,⟨Z899,(R u101 Z1901 101),Z2771,Z3880⟩⟩,⟨⟨⟨Z183,Z4009,Z183,Z183⟩,(R u71 Z1175 71),Z2222,(R u121 Z3136 121)⟩,⟨⟨Z457,Z4090,Z457,Z457⟩,Z1532,Z2435,Z3439⟩,⟨(R u7 Z725 7),Z1751,Z2646,Z3727⟩,⟨Z944,(R Z1957 u110 110),(R u56 Z2813 56),Z3907⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4028,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u121 Z1276 121),(R u124 Z2255 124),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u12 Z500 12),Z4115,(R u12 Z500 12),(R u12 Z500 12)⟩,Z1552,Z2488,Z3530⟩,⟨(R u12 Z771 12),Z1788,(R u124 Z2682 124),Z3780⟩,⟨(R u92 Z998 92),(R u56 Z2030 56),(R (R u56 (R Z2885 u24 24) 56) u64 64),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3936,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1023,(R Z2058 u120 120),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z322 71),(R Z4036 u27 27),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1288,(R u124 Z2266 124),(R u63 Z3229 63)⟩,⟨⟨(R Z541 u76 76),Z4120,(R Z541 u76 76),(R Z541 u76 76)⟩,(R u63 Z1568 63),(R u57 Z2503 57),Z3566⟩,⟨(R u12 Z777 12),Z1817,(R Z2696 u120 120),Z3787⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3975,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1097 u18 18) u24 24) u30 30),Z2124,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u71 Z366 71),Z4055,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u92 Z1375 92),Z2336,Z3322⟩,⟨⟨Z609,Z4148,Z609,Z609⟩,(R u92 Z1637 92),Z2570,Z3644⟩,⟨(R u65 Z845 65),Z1869,(R u56 Z2754 56),Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3994,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1146 7),Z2185,(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨Z436,Z4074,Z436,Z436⟩,Z1489,(R u63 Z2385 63),Z3390⟩,⟨(R Z702 u110 110),Z1723,Z2618,Z3707⟩,⟨Z908,(R u37 Z1908 37),Z2796,Z3885⟩⟩,⟨⟨⟨Z259,(R Z4017 u27 27),Z259,Z259⟩,Z1222,Z2228,(R Z3155 u127 127)⟩,⟨⟨Z473,Z4099,Z473,Z473⟩,Z1539,Z2450,Z3500⟩,⟨(R u71 Z745 71),Z1756,(R u56 Z2653 56),Z3757⟩,⟨Z964,(R u37 (R u7 Z1974 7) 37),(R (R Z2853 u120 120) u127 127),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3963 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1030,(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z332 71),(R Z4040 u27 27),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R Z1312 u18 18) u28 28) u58 58),(R u37 Z2291 37),(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R u12 Z557 12),Z4128,(R u12 Z557 12),(R u12 Z557 12)⟩,Z1582,(R u121 Z2525 121),Z3589⟩,⟨Z798,Z1836,Z2722,Z3801⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3982 u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1108,(R Z2141 u58 58),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z370 71),Z4059,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u124 (R u92 Z1429 92) 124),Z2342,Z3331⟩,⟨⟨Z635,Z4160,Z635,Z635⟩,(R u92 Z1644 92),Z2580,Z3653⟩,⟨(R u65 Z853 65),(R u101 Z1889 101),Z2762,Z3873⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4001,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u71 Z1163 71),Z2195,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z450,Z4082,Z450,Z450⟩,Z1497,(R u63 Z2401 63),Z3425⟩,⟨(R u7 Z713 7),Z1728,Z2630,Z3713⟩,⟨Z912,(R u37 Z1913 37),(R Z2802 u120 120),Z3899⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4021,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u57 Z1244 57),(R u12 Z2236 12),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z485,Z4105,Z485,Z485⟩,Z1543,(R Z2461 u64 64),Z3510⟩,⟨Z758,Z1760,(R u56 Z2660 56),Z3761⟩,⟨Z970,(R u101 (R u71 Z2000 71) 101),(R u56 Z2862 56),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3967,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1049 u5 5),(R u121 Z2093 121),(R u121 Z2936 121)⟩,⟨⟨(R u7 Z338 7),(R Z4044 u27 27),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u92 Z1325 92),(R u101 Z2317 101),(R u124 Z3302 124)⟩,⟨⟨(R (R u12 Z567 12) u28 28),Z4134,(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,(R Z1604 u127 127),Z2541,Z3616⟩,⟨(R Z807 u76 76),Z1843,(R u101 Z2736 101),Z3827⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3986,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1121,Z2152,(R u121 Z3039 121)⟩,⟨⟨Z410,Z4066,Z410,Z410⟩,(R u124 (R u92 Z1438 92) 124),Z2346,Z3339⟩,⟨Z652,(R u37 (R u1 Z1672 1) 37),(R Z2589 u122 122),Z3660⟩,⟨Z894,(R u101 Z1896 101),(R u56 Z2767 56),Z3877⟩⟩,⟨⟨⟨Z160,Z4006,Z160,Z160⟩,(R u71 Z1171 71),Z2219,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u12 Z454 12),Z4087,(R u12 Z454 12),(R u12 Z454 12)⟩,Z1529,(R Z2432 u127 127),Z3434⟩,⟨(R u7 Z720 7),Z1735,Z2643,Z3719⟩,⟨Z921,(R u101 Z1937 101),(R u63 (R u56 Z2808 56) 63),Z3904⟩⟩,⟨⟨⟨Z293,Z4025,Z293,Z293⟩,(R u121 Z1270 121),Z2250,Z3188⟩,⟨⟨Z493,Z4109,Z493,Z493⟩,Z1547,(R Z2484 u110 110),Z3519⟩,⟨Z768,Z1765,Z2676,Z3775⟩,⟨(R (R Z994 u18 18) u28 28),(R u56 Z2025 56),(R u56 (R Z2882 u24 24) 56),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3971,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1067,(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨⟨(R Z360 u24 24),Z4051,(R Z360 u24 24),(R Z360 u24 24)⟩,(R u92 Z1369 92),Z2330,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4141,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2565 u18 18) u58 58),Z3620⟩,⟨(R u1 Z823 1),Z1865,(R u101 Z2745 101),Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3990,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1126,(R (R Z2168 u110 110) u122 122),(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨(R u65 Z422 65),Z4070,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1470 u30 30),Z2353,Z3382⟩,⟨Z683,(R u101 (R u65 Z1698 65) 101),Z2594,Z3666⟩,⟨Z903,(R u101 (R Z1904 u69 69) 101),Z2772,Z3881⟩⟩,⟨⟨⟨Z186,Z4010,Z186,Z186⟩,Z1177,Z2223,(R u121 Z3137 121)⟩,⟨⟨Z459,Z4091,Z459,Z459⟩,Z1533,Z2437,Z3443⟩,⟨(R u71 Z733 71),Z1752,Z2647,Z3733⟩,⟨Z947,Z1958,(R u63 (R u56 Z2815 56) 63),Z3908⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4029,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u121 Z1277 121),(R u124 Z2257 124),(R Z3206 u122 122)⟩,⟨⟨(R Z519 u27 27),Z4116,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1553,(R u57 Z2490 57),Z3531⟩,⟨Z772,Z1791,(R u124 Z2687 124),Z3782⟩,⟨(R u92 Z1001 92),(R u56 Z2031 56),(R u57 Z2919 57),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3960,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1025,(R Z2060 u120 120),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z327 71),(R Z4037 u27 27),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1309 u18 18) u28 28) u30 30),Z2276,(R u63 Z3230 63)⟩,⟨⟨(R u12 Z547 12),Z4121,(R u12 Z547 12),(R u12 Z547 12)⟩,(R u63 Z1569 63),(R u121 Z2516 121),Z3568⟩,⟨Z778,Z1818,Z2700,Z3789⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3978,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1098 u18 18) u24 24) u30 30),Z2135,Z2999⟩,⟨⟨(R u71 Z367 71),Z4056,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1393,Z2339,Z3324⟩,⟨⟨(R Z621 u5 5),Z4151,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u92 Z1638 92),Z2574,Z3645⟩,⟨(R u65 Z847 65),Z1870,(R u56 Z2755 56),Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3997,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1148 7),Z2191,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨Z440,Z4077,Z440,Z440⟩,Z1494,(R u63 Z2388 63),Z3395⟩,⟨(R Z703 u110 110),Z1724,Z2619,Z3708⟩,⟨Z909,(R u37 Z1910 37),Z2797,Z3886⟩⟩,⟨⟨⟨Z261,Z4018,Z261,Z261⟩,(R Z1233 u120 120),(R u12 Z2230 12),Z3158⟩,⟨⟨Z476,Z4100,Z476,Z476⟩,Z1540,(R Z2456 u64 64),Z3501⟩,⟨(R u71 Z746 71),Z1757,(R u56 Z2654 56),Z3758⟩,⟨Z966,(R u101 (R u71 Z1988 71) 101),(R (R Z2856 u120 120) u127 127),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3964,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4041 u27 27),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R (R Z1313 u18 18) u30 30) u58 58),Z2299,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R u12 Z559 12),Z4129,(R u12 Z559 12),(R u12 Z559 12)⟩,Z1590,(R u121 Z2529 121),Z3613⟩,⟨Z799,Z1837,(R u101 Z2729 101),Z3803⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3983,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1109,(R Z2142 u58 58),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z386,Z4060,Z386,Z386⟩,(R u92 Z1431 92),Z2343,Z3333⟩,⟨Z644,(R u92 Z1645 92),Z2583,Z3654⟩,⟨(R u65 Z856 65),(R u101 Z1891 101),(R u56 Z2764 56),Z3874⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4002,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u71 Z1165 71),Z2198,(R u57 Z3110 57)⟩,⟨⟨(R u12 Z451 12),Z4084,(R u12 Z451 12),(R u12 Z451 12)⟩,Z1498,Z2404,Z3427⟩,⟨(R u7 Z714 7),Z1729,Z2636,Z3715⟩,⟨Z914,(R u101 Z1932 101),(R Z2803 u120 120),Z3900⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4022,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u57 Z1245 57),(R u12 Z2238 12),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z486,Z4106,Z486,Z486⟩,Z1544,Z2469,Z3512⟩,⟨Z761,Z1761,Z2663,Z3762⟩,⟨(R (R (R Z991 u18 18) u24 24) u28 28),Z2011,(R u56 Z2865 56),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3968,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1051,(R u121 Z2096 121),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z339 7),(R Z4045 u27 27),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u92 Z1326 92),(R u101 Z2320 101),(R u124 Z3303 124)⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4135,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,Z1606,Z2547,Z3617⟩,⟨(R Z809 u76 76),Z1844,(R u101 Z2738 101),Z3828⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3987,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1123,(R (R Z2164 u110 110) u122 122),(R u121 Z3040 121)⟩,⟨⟨(R u65 Z415 65),Z4067,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u92 (R Z1441 u76 76) 92),Z2348,Z3372⟩,⟨(R Z675 u30 30),(R u37 (R u1 Z1677 1) 37),(R Z2591 u122 122),Z3661⟩,⟨Z895,(R u101 Z1898 101),(R u56 Z2768 56),Z3878⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4007,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u71 Z1172 71),Z2220,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u12 Z455 12),Z4088,(R u12 Z455 12),(R u12 Z455 12)⟩,Z1530,(R Z2433 u127 127),Z3436⟩,⟨(R u7 Z722 7),Z1749,Z2644,Z3722⟩,⟨Z924,(R u101 Z1938 101),(R u56 Z2810 56),(R Z3905 u27 27)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4026,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1271 121),Z2251,Z3193⟩,⟨⟨(R u12 Z494 12),Z4112,(R u12 Z494 12),(R u12 Z494 12)⟩,Z1548,(R Z2485 u110 110),Z3521⟩,⟨(R u12 Z769 12),Z1773,Z2677,Z3776⟩,⟨(R (R Z995 u24 24) u28 28),(R u56 Z2028 56),(R (R u56 (R Z2883 u24 24) 56) u64 64),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3972,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1072 u69 69),(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z362 71),Z4052,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u92 Z1370 92),Z2332,Z3318⟩,⟨⟨Z599,Z4142,Z599,Z599⟩,(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R Z2566 u18 18) u58 58),Z3632⟩,⟨(R u1 Z830 1),Z1866,(R u101 Z2746 101),Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3991,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1127,(R (R Z2169 u110 110) u122 122),(R u124 (R u92 Z3088 92) 124)⟩,⟨⟨(R u65 Z424 65),Z4071,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1472 u30 30),Z2354,Z3384⟩,⟨Z684,(R u101 (R u65 Z1703 65) 101),Z2613,Z3670⟩,⟨Z905,Z1905,Z2784,Z3882⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4011,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1209,Z2224,(R u121 Z3138 121)⟩,⟨⟨Z460,Z4092,Z460,Z460⟩,Z1534,Z2439,Z3449⟩,⟨(R u71 Z739 71),Z1753,(R u56 Z2648 56),Z3746⟩,⟨Z956,(R u37 (R u7 Z1962 7) 37),(R u63 Z2817 63),Z3909⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4032,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1279 121),Z2260,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z535,Z4117,Z535,Z535⟩,(R u63 Z1557 63),(R u57 Z2493 57),Z3534⟩,⟨Z774,Z1799,(R u124 Z2688 124),Z3783⟩,⟨(R u92 Z1010 92),Z2033,(R u57 Z2920 57),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3961,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1027,(R Z2061 u120 120),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z330 71),(R Z4038 u27 27),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),(R u37 Z2278 37),(R u63 Z3231 63)⟩,⟨⟨(R u12 Z548 12),Z4122,(R u12 Z548 12),(R u12 Z548 12)⟩,Z1580,(R u121 Z2519 121),Z3569⟩,⟨Z787,Z1825,(R u37 Z2703 37),Z3791⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3980,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1102 u18 18) u24 24) u30 30),(R Z2138 u58 58),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u71 Z368 71),Z4057,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u124 (R u92 Z1424 92) 124),Z2340,Z3327⟩,⟨⟨Z628,Z4153,Z628,Z628⟩,(R u92 Z1639 92),Z2577,Z3651⟩,⟨(R u65 Z849 65),(R u37 Z1876 37),(R u56 Z2757 56),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3999,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1149 7),Z2193,(R u124 (R Z3099 u122 122) 124)⟩,⟨⟨(R u12 Z443 12),Z4079,(R u12 Z443 12),(R u12 Z443 12)⟩,Z1495,(R u63 Z2392 63),Z3408⟩,⟨(R Z704 u110 110),Z1726,Z2620,Z3710⟩,⟨Z910,(R u37 Z1911 37),Z2798,Z3897⟩⟩,⟨⟨⟨Z264,Z4019,Z264,Z264⟩,Z1235,(R u12 Z2232 12),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z483,Z4103,Z483,Z483⟩,Z1541,(R Z2458 u64 64),Z3508⟩,⟨(R u71 Z749 71),Z1758,Z2657,Z3759⟩,⟨Z967,(R u101 (R u71 Z1997 71) 101),(R (R Z2857 u120 120) u127 127),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3965,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,(R u57 Z2074 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z334,(R Z4042 u27 27),Z334,Z334⟩,(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),(R u101 Z2313 101),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨(R u12 Z561 12),Z4132,(R u12 Z561 12),(R u12 Z561 12)⟩,Z1591,(R u121 Z2532 121),Z3614⟩,⟨Z800,Z1839,(R u101 Z2732 101),Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1115,(R Z2143 u58 58),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u1 Z389 1),Z4063,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u124 (R u92 Z1433 92) 124),Z2344,Z3335⟩,⟨(R Z647 u69 69),Z1656,Z2586,Z3656⟩,⟨Z859,(R u101 Z1892 101),(R u56 Z2765 56),Z3875⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4003,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u71 Z1167 71),Z2217,(R u57 Z3111 57)⟩,⟨⟨(R u12 Z452 12),Z4085,(R u12 Z452 12),(R u12 Z452 12)⟩,Z1499,Z2409,Z3432⟩,⟨(R u7 Z716 7),Z1732,Z2641,Z3716⟩,⟨Z916,(R u101 Z1934 101),Z2806,Z3901⟩⟩,⟨⟨⟨Z287,Z4023,Z287,Z287⟩,(R u57 Z1253 57),(R u12 Z2241 12),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z487 u76 76),Z4107,(R Z487 u76 76),(R Z487 u76 76)⟩,Z1545,(R Z2482 u110 110),Z3514⟩,⟨(R u12 Z764 12),Z1762,(R u56 Z2666 56),Z3763⟩,⟨(R (R (R Z992 u18 18) u24 24) u28 28),Z2022,(R (R u56 Z2880 56) u64 64),Z3922⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3969,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1054,(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z341 7),(R Z4048 u27 27),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u92 Z1328 92),(R u101 Z2322 101),Z3306⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4138,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z2562 u58 58),Z3618⟩,⟨(R Z810 u76 76),Z1850,(R u101 Z2740 101),Z3829⟩⟩,⟨⟨⟨Z88,Z3988,Z88,Z88⟩,Z1124,(R (R Z2166 u110 110) u122 122),(R u121 Z3041 121)⟩,⟨⟨(R u65 Z418 65),Z4068,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1447,Z2349,Z3375⟩,⟨Z679,(R u37 (R u1 Z1678 1) 37),(R Z2592 u122 122),Z3663⟩,⟨Z897,(R u101 Z1899 101),(R u56 Z2769 56),Z3879⟩⟩,⟨⟨⟨Z180,Z4008,Z180,Z180⟩,(R u71 Z1174 71),Z2221,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u12 Z456 12),Z4089,(R u12 Z456 12),(R u12 Z456 12)⟩,Z1531,(R Z2434 u127 127),Z3437⟩,⟨(R u7 Z723 7),Z1750,Z2645,Z3724⟩,⟨(R Z943 u27 27),(R u101 Z1941 101),(R u63 (R u56 Z2811 56) 63),(R Z3906 u27 27)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4027,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u121 Z1274 121),(R u124 Z2252 124),Z3199⟩,⟨⟨(R u12 Z497 12),Z4114,(R u12 Z497 12),(R u12 Z497 12)⟩,Z1550,(R Z2487 u110 110),Z3528⟩,⟨(R u12 Z770 12),Z1787,(R u124 Z2681 124),Z3778⟩,⟨(R (R (R Z996 u18 18) u24 24) u28 28),Z2029,(R (R u56 (R Z2884 u24 24) 56) u64 64),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3973,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1075 u69 69),Z2112,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z364 71),Z4053,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u92 Z1372 92),Z2333,Z3319⟩,⟨⟨Z602,Z4145,Z602,Z602⟩,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R Z2567 u18 18) u58 58),Z3635⟩,⟨(R u65 Z840 65),Z1867,Z2748,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3992,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1128,Z2170,(R u124 Z3095 124)⟩,⟨⟨(R u65 Z427 65),Z4072,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1473,Z2382,Z3385⟩,⟨Z690,(R u101 (R u65 Z1704 65) 101),Z2615,Z3689⟩,⟨Z906,(R u37 Z1906 37),Z2786,Z3883⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4012,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1210,Z2225,(R u121 Z3149 121)⟩,⟨⟨Z465,Z4093,Z465,Z465⟩,Z1535,Z2444,Z3452⟩,⟨(R u71 Z740 71),Z1754,Z2650,Z3749⟩,⟨Z958,(R u37 (R u7 Z1971 7) 37),(R u63 Z2821 63),Z3910⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4034 u27 27),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1280 121),(R u124 Z2261 124),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z538,Z4118,Z538,Z538⟩,(R u63 Z1562 63),(R u57 Z2497 57),Z3563⟩,⟨(R u12 Z775 12),Z1813,Z2689,Z3784⟩,⟨(R u92 Z1011 92),Z2048,(R u57 Z2921 57),Z3930⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
