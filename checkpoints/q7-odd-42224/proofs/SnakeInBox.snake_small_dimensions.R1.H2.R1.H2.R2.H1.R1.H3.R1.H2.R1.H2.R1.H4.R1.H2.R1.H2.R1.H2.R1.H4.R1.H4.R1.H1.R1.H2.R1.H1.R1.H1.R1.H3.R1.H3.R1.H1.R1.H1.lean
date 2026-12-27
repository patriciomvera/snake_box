import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178801) (lf 286725) (lf 286725)) (lf 18144022470681) (lf 69823216705583) (lf 8634112179769926238370)) (node (node (lf 42333143932933) (lf 3440993) (lf 42333143932933) (lf 42333143932933)) (lf 1368103) (lf 99135754527523827993837576) (lf 109412288176133265261609002)) (node (node (lf 86321931657363) (lf 2064519) (lf 86321931657363) (lf 86321931657363)) (lf 33538124898341) (lf 12544200349672429731908) (lf 2056403)) (node (node (lf 972865490711134344) (lf 15033172035) (lf 972865490711134344) (lf 972865490711134344)) (lf 3557187603) (lf 104576584825608357357961242) (lf 3514795))) (node (node (node (lf 2483134469) (lf 3473723) (lf 2483134469) (lf 2483134469)) (lf 8265006124671624741008) (lf 140200551866543) (lf 130307497681061)) (node (node (lf 1433745) (lf 3506535) (lf 1433745) (lf 1433745)) (lf 127005875314855) (lf 5167947789) (lf 59930162339885)) (node (node (lf 6641530511650192507012) (lf 16644276252) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 792728653582860428) (lf 972894631594852500) (lf 17114833147)) (node (node (lf 120409073901723) (lf 16644735060) (lf 120409073901723) (lf 120409073901723)) (lf 12148048020) (lf 53332555767837) (lf 3375377))) (node (node (node (lf 73735) (lf 3375433) (lf 73735) (lf 73735)) (lf 29140078338083) (lf 1613893) (lf 131407277777063)) (node (node (lf 11879456909) (lf 3391859) (lf 11879456909) (lf 11879456909)) (lf 89464347826474012186542088) (lf 778319) (lf 8523735147)) (node (node (lf 100615582834835) (lf 12886376500) (lf 100615582834835) (lf 100615582834835)) (lf 11879702695) (lf 972895731106496662) (lf 14093884496544902529118)) (node (node (lf 121506840682651) (lf 2064632) (lf 121506840682651) (lf 121506840682651)) (lf 12282282134) (lf 69825498701911) (lf 3522841))) (node (node (node (lf 40134926082057) (lf 3391829) (lf 40134926082057) (lf 40134926082057)) (lf 99517413531813) (lf 1630279) (lf 7047258153)) (node (node (lf 945840594210685075) (lf 10469212167) (lf 945840594210685075) (lf 945840594210685075)) (lf 58827831861283) (lf 6107603027) (lf 1657385143260479536)) (node (node (lf 31338296188949) (lf 16912957498) (lf 31338296188949) (lf 31338296188949)) (lf 3288702993) (lf 119311441764505) (lf 16711950529)) (node (lf 4228112407) (lf 138001528610971) (lf 123709890961617) (lf 3457315)))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 1204357) (lf 1204357)) (lf 53328528777241) (lf 11732412989545260630046) (lf 59930162520101)) (node (node (lf 9887797112474236461060) (lf 3539297) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 30239724216359) (lf 1679555) (lf 15906726059)) (node (node (lf 117108525670547) (lf 16644243480) (lf 117108525670547) (lf 117108525670547)) (lf 59927477723173) (lf 12544200349672429617172) (lf 8523800663)) (node (node (lf 32437539397651) (lf 2064451) (lf 32437539397651) (lf 32437539397651)) (lf 3959840787) (lf 14832853147) (lf 3211529))) (node (node (node (lf 78582687194285503361908741) (lf 3244349) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 6644097059) (lf 12953575601) (lf 1062977070778040516)) (node (node (lf 927837191354318982) (lf 3457387) (lf 927837191354318982) (lf 927837191354318982)) (lf 8486285992611741450374) (lf 14027432133) (lf 139104127639725)) (node (node (lf 7822230220957885309060) (lf 100066832859176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1062944631225090188) (lf 47834326425623) (lf 17114816699)) (node (node (lf 1286173) (lf 16644751446) (lf 1286173) (lf 1286173)) (lf 34638307581975) (lf 121510733455517) (lf 3358995))) (node (node (node (lf 1122439) (lf 3490121) (lf 1122439) (lf 1122439)) (lf 55528357437477) (lf 46734143692805) (lf 1071984270166999206)) (node (node (lf 11879587985) (lf 3252619) (lf 11879587985) (lf 11879587985)) (lf 128104447402149) (lf 1827023) (lf 8523735087)) (node (node (lf 118209782161559) (lf 16644472884) (lf 118209782161559) (lf 118209782161559)) (lf 12819226795) (lf 53332287348821) (lf 14093884494345342271550)) (node (lf 8117288054694580748428) (lf 31339772813337) (lf 69825364418591) (lf 3326235))) (node (node (node (lf 84122371432581) (lf 3539285) (lf 84122371432581) (lf 84122371432581)) (lf 125906229469349) (lf 98531217821735768159698950) (lf 128108608659625)) (node (node (lf 29139004465171) (lf 1572871) (lf 29139004465171) (lf 29139004465171)) (lf 102815948431523) (lf 102157552558725185994768402) (lf 1007735)) (node (node (lf 84628054252196339615170568) (lf 1572943) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106114751783085) (lf 136904298930389) (lf 3195139)) (node (lf 10805829787) (lf 137451504222362) (lf 6913040483) (lf 3326247)))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 1335431) (lf 1335431)) (lf 88521357631641) (lf 106115691405471) (lf 13134568226422340206660)) (node (node (lf 112710479126669) (lf 3424613) (lf 112710479126669) (lf 112710479126669)) (lf 56628540203047) (lf 1925315) (lf 9224444023324234498218)) (node (node (lf 117108525703317) (lf 12886179868) (lf 117108525703317) (lf 117108525703317)) (lf 90673421184014633310388236) (lf 121510330785941) (lf 7986667575)) (node (node (lf 10404369013426501156891) (lf 2031688) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11363464596172608782372) (lf 14698569883) (lf 3260685))) (node (node (node (lf 13221568645) (lf 3277119) (lf 13221568645) (lf 13221568645)) (lf 15235063971) (lf 565315) (lf 1062977070777794724)) (node (node (lf 3288473609) (lf 3375473) (lf 3288473609) (lf 3288473609)) (lf 22542605918217) (lf 15906480325) (lf 139104127393965)) (node (node (lf 47830433718291) (lf 125355600674856) (lf 47830433718291) (lf 47830433718291)) (lf 4228259887) (lf 103367511432038939215052822) (lf 16980599005)) (node (node (lf 51129505521677) (lf 16913268832) (lf 51129505521677) (lf 51129505521677)) (lf 93696104730989123407855638) (lf 121510330736797) (lf 3227927))) (node (node (node (lf 1122313) (lf 3244363) (lf 1122313) (lf 1122313)) (lf 55528894341157) (lf 55531042021381) (lf 1908841)) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (lf 8560081976655523119240) (lf 6510223437) (lf 1144045712696983758)) (node (node (lf 6715326495144419672198) (lf 12886392886) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16040583343) (lf 53332287348761) (lf 140204578824383)) (node (lf 990879889489035404) (lf 34638710399019) (lf 1843297) (lf 3473693))) (node (node (node (lf 684626317392527492) (lf 3473751) (lf 684626317392527492) (lf 684626317392527492)) (lf 125905692565637) (lf 40136939708425) (lf 128108541542568)) (node (node (lf 46731190542357) (lf 1105992) (lf 46731190542357) (lf 46731190542357)) (lf 129205167055019) (lf 14698602707) (lf 1007715)) (node (node (lf 119307280507029) (lf 15033958496) (lf 119307280507029) (lf 119307280507029)) (lf 106114751766673) (lf 1117015867454570708) (lf 3285391)) (node (lf 10671579287) (lf 33539064438813) (lf 6913024035) (lf 3457321)))) (node (node (node (node (lf 873787397950718084) (lf 3522871) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677893785) (lf 140200686117047) (lf 13134568224772871192612)) (node (node (lf 918820095555379332) (lf 3359079) (lf 918820095555379332) (lf 918820095555379332)) (lf 100616656707747) (lf 6241787981) (lf 59930565189677)) (node (node (lf 99516339626117) (lf 10469629980) (lf 99516339626117) (lf 99516339626117)) (lf 130303739125925) (lf 119311307415701) (lf 8523833451)) (node (node (lf 102814874558611) (lf 2031823) (lf 102814874558611) (lf 102814874558611)) (lf 11363464596172608667668) (lf 53332555817045) (lf 3244303))) (node (node (node (lf 11074183301) (lf 3342661) (lf 11074183301) (lf 11074183301)) (lf 1351717) (lf 1614019) (lf 108203214755541699262988326)) (node (node (lf 5436219409) (lf 3482023) (lf 5436219409) (lf 5436219409)) (lf 57727112224777) (lf 15906480269) (lf 1135037413930401964)) (node (node (lf 47832446984211) (lf 12886310956) (lf 47832446984211) (lf 47832446984211)) (lf 4228243495) (lf 118211661586583) (lf 2089087)) (node (node (lf 85837127663780156267462668) (lf 16913301604) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 105015642742935) (lf 8265136760400524181660) (lf 3408153))) (node (node (node (lf 40134925950981) (lf 3457357) (lf 40134925950981) (lf 40134925950981)) (lf 125905424130211) (lf 125908377182341) (lf 7047274569)) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (lf 1400875) (lf 123709085556881) (lf 7449976881)) (node (node (lf 18143619768341) (lf 16644489270) (lf 18143619768341) (lf 18143619768341)) (lf 3288719405) (lf 48933972287513) (lf 17114800321)) (node (lf 6375612447) (lf 94905178124558541550665754) (lf 12986944728738600517712) (lf 3522847))) (node (node (node (lf 24740152582149) (lf 3178845) (lf 24740152582149) (lf 24740152582149)) (lf 8412490009117514285188) (lf 48933166948361) (lf 7315742819)) (node (node (lf 29139004465157) (lf 15301927012) (lf 29139004465157) (lf 29139004465157)) (lf 1053944579064430763) (lf 1744981) (lf 811059)) (node (node (lf 720660063086346376) (lf 2064576) (lf 720660063086346376) (lf 720660063086346376)) (lf 864788446912512144) (lf 1794139) (lf 3391749)) (node (lf 14966579351) (lf 1564735) (lf 15369789603) (lf 3309867))))) (node (node (node (node (node (lf 286739) (lf 3375413) (lf 286739) (lf 286739)) (lf 53328528793629) (lf 69823216705567) (lf 1876069)) (node (node (lf 42334217674757) (lf 3473761) (lf 42334217674757) (lf 42334217674757)) (lf 25841275035683) (lf 99135754527527676485877768) (lf 16040960235)) (node (node (lf 99516071190675) (lf 17046757502) (lf 99516071190675) (lf 99516071190675)) (lf 24741897609229) (lf 12544200349672429731860) (lf 1859795)) (node (node (lf 972865490711117960) (lf 15301640259) (lf 972865490711117960) (lf 972865490711117960)) (lf 3959873587) (lf 14967087323) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3522875) (lf 4630618117) (lf 4630618117)) (lf 1335331) (lf 140200551866527) (lf 130307766132933)) (node (node (lf 1302663) (lf 3539303) (lf 1302663) (lf 1302663)) (lf 127005875298467) (lf 7315628109) (lf 13429720636300764741676)) (node (node (lf 7822122132367603810436) (lf 16912711708) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1062946280693907620) (lf 990909030104334484) (lf 16980599019)) (node (node (lf 120409073868947) (lf 16913170516) (lf 120409073868947) (lf 120409073868947)) (lf 12148048020) (lf 53332555702301) (lf 3408145))) (node (node (node (lf 188423) (lf 3408201) (lf 188423) (lf 188423)) (lf 55528894275619) (lf 46734412161093) (lf 128108608413863)) (node (node (lf 10805715081) (lf 3424627) (lf 10805715081) (lf 10805715081)) (lf 89464347826477860678582280) (lf 909391) (lf 7449960495)) (node (node (lf 118207768879251) (lf 13087703092) (lf 118207768879251) (lf 118207768879251)) (lf 12819243183) (lf 999917878962077846) (lf 14093884496544902529086)) (node (node (lf 121506572230805) (lf 17047683198) (lf 121506572230805) (lf 121506572230805)) (lf 104465886920854) (lf 53332690001951) (lf 3195163))) (node (node (node (lf 79790579942186610048679940) (lf 3424597) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 95119098552453) (lf 56630687899719) (lf 57731139051561)) (node (node (lf 1220629) (lf 10470088732) (lf 1220629) (lf 1220629)) (lf 10994520702001000833058) (lf 5704933395) (lf 1657385143260282928)) (node (node (lf 31338296188937) (lf 1572931) (lf 31338296188937) (lf 31338296188937)) (lf 3288670225) (lf 136904298930391) (lf 139654890193120)) (node (lf 6375596055) (lf 104466155389082) (lf 15101272273) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 1335429) (lf 1335429)) (lf 53328528777233) (lf 11732696719070832476190) (lf 55531981545509)) (node (node (lf 86321394720901) (lf 3228003) (lf 86321394720901) (lf 86321394720901)) (lf 56628003282983) (lf 1794253) (lf 16846282987)) (node (node (lf 117110136283283) (lf 16912678936) (lf 117110136283283) (lf 117110136283283)) (lf 59926403915789) (lf 121510599237843) (lf 8523800631)) (node (node (lf 50031738724379) (lf 2064579) (lf 50031738724379) (lf 50031738724379)) (lf 1482805) (lf 14967070931) (lf 3227913))) (node (node (node (lf 9463472261) (lf 3277117) (lf 9463472261) (lf 9463472261)) (lf 87650737709102135901454371) (lf 12953575585) (lf 1062977070778040484)) (node (node (lf 1187857) (lf 3539307) (lf 1187857) (lf 1187857)) (lf 8486322024707295297670) (lf 14832771277) (lf 139104127590605)) (node (node (lf 1237015) (lf 12886278184) (lf 1237015) (lf 1237015)) (lf 1062946280693858444) (lf 103367511432038939215151174) (lf 16846250171)) (node (node (lf 51129505521691) (lf 16913186902) (lf 51129505521691) (lf 51129505521691)) (lf 65425170161703) (lf 139103053766813) (lf 3424531))) (node (node (node (lf 1237127) (lf 3539273) (lf 1237127) (lf 1237127)) (lf 29139809902597) (lf 55530236715013) (lf 1044962122311188646)) (node (node (lf 7674638256168252833928) (lf 3449251) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 128104447385737) (lf 1958095) (lf 69826438324327)) (node (node (lf 100615985488019) (lf 16912908340) (lf 100615985488019) (lf 100615985488019)) (lf 16040452267) (lf 48934106603593) (lf 115457101795695841518534718)) (node (lf 990879889489084564) (lf 31339772715033) (lf 122610245099679) (lf 3375389))) (node (node (node (lf 92918464454789) (lf 3359063) (lf 92918464454789) (lf 92918464454789)) (lf 125905424130181) (lf 963883583311200390) (lf 136904835915945)) (node (node (lf 46731190509587) (lf 1572999) (lf 46731190509587) (lf 46731190509587)) (lf 129204227498147) (lf 14430150867) (lf 974947)) (node (node (lf 84628054252200188107210760) (lf 1695936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106114751783081) (lf 123709622493337) (lf 3227907)) (node (lf 10805829783) (lf 1126004372998013082) (lf 7181475939) (lf 3375401)))) (node (node (node (node (lf 1335443) (lf 3424567) (lf 1335443) (lf 1335443)) (lf 106113677910173) (lf 140200686117051) (lf 13134568226422340206628)) (node (node (lf 112711552868493) (lf 3457381) (lf 112711552868493) (lf 112711552868493)) (lf 88859811084653856798556166) (lf 1925339) (lf 1941613)) (node (node (lf 99516071190661) (lf 10469531676) (lf 99516071190661) (lf 99516071190661)) (lf 90673421238059478307602444) (lf 117112149942421) (lf 16712016089)) (node (node (lf 10404369013426501148690) (lf 2064456) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11363464596172608782356) (lf 16846119067) (lf 3326221))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (lf 11476983971) (lf 581699) (lf 1892455)) (node (node (lf 5435957257) (lf 3408241) (lf 5435957257) (lf 5435957257)) (lf 57727112241189) (lf 13758931085) (lf 1135037413930598604)) (node (node (lf 30238650343447) (lf 126455112319016) (lf 30238650343447) (lf 30238650343447)) (lf 7449485359) (lf 119311441748167) (lf 139105067180253)) (node (node (lf 51131384569877) (lf 139653010145376) (lf 51131384569877) (lf 51131384569877)) (lf 93696104703966975552176150) (lf 139103053717661) (lf 3277079))) (node (node (node (lf 40133315338245) (lf 3260747) (lf 40133315338245) (lf 40133315338245)) (lf 55528894275589) (lf 97926681079912863791333380) (lf 7047274597)) (node (node (lf 82814444134824463330082835) (lf 3359103) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1044928033423917192) (lf 6510223433) (lf 1144045712696787118)) (node (node (lf 7895918115861830975622) (lf 12214403126) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8781505959783715651750) (lf 48934106505241) (lf 17114833145)) (node (lf 2214846491) (lf 34638710399003) (lf 53332690051105) (lf 3490077))) (node (node (node (lf 756683911430455428) (lf 3490135) (lf 756683911430455428) (lf 756683911430455428)) (lf 125906229436549) (lf 57729796874311) (lf 136355080093864)) (node (node (lf 29138736029701) (lf 1695879) (lf 29138736029701) (lf 29138736029701)) (lf 129205167022243) (lf 14430134419) (lf 1007699)) (node (node (lf 119307817394327) (lf 15302393956) (lf 119307817394327) (lf 119307817394327)) (lf 106114751733905) (lf 1008925627905638552) (lf 3293443)) (node (lf 12819095707) (lf 33538661785629) (lf 106993846205060452603936802) (lf 3506473)))) (node (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (lf 106113677893777) (lf 105015911309487) (lf 13134568226422339960868)) (node (node (lf 918828891648401540) (lf 3408231) (lf 918828891648401540) (lf 918828891648401540)) (lf 127004935774371) (lf 7315529805) (lf 7315693645)) (node (node (lf 117108525670533) (lf 13892812828) (lf 117108525670533) (lf 117108525670533)) (lf 130303739125901) (lf 121510330671253) (lf 8523833435)) (node (node (lf 120407060603027) (lf 2064463) (lf 120407060603027) (lf 120407060603027)) (lf 1482916) (lf 53332555816989) (lf 3260687))) (node (node (node (lf 13221666949) (lf 3211591) (lf 13221666949) (lf 13221666949)) (lf 24741763391523) (lf 1630403) (lf 108203214782563847118569510)) (node (node (lf 82209907429036952849055752) (lf 3506545) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 31339370061833) (lf 8707854109071898083468) (lf 1135037413527748780)) (node (node (lf 84023517438318590189256710) (lf 16644407340) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7449468967) (lf 122609976533143) (lf 69827243663455)) (node (node (lf 85837127663781805736230924) (lf 16644882534) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 104465886920854) (lf 1826911) (lf 3424537))) (node (node (node (lf 22541666230281) (lf 3227987) (lf 22541666230281) (lf 22541666230281)) (lf 99517413499043) (lf 1026937276964839618) (lf 7047274537)) (node (node (lf 10403111059) (lf 3473791) (lf 10403111059) (lf 10403111059)) (lf 32438747504683) (lf 123159329751244) (lf 7449747505)) (node (node (lf 13745439023113) (lf 16912924726) (lf 13745439023113) (lf 13745439023113)) (lf 3288719401) (lf 53332287234073) (lf 16980582625)) (node (lf 2080595991) (lf 94905178115550791936065562) (lf 12986944728738600517664) (lf 3178785))) (node (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (lf 8412526037914533249156) (lf 57729796874249) (lf 7315742763)) (node (node (lf 46731190509573) (lf 2031623) (lf 46731190509573) (lf 46731190509573)) (lf 1053944579064422562) (lf 51132995625029) (lf 679987)) (node (node (lf 7969714099905612644488) (lf 17047224446) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691421747) (lf 6376104027) (lf 3424517)) (node (lf 14966841503) (lf 34638576148527) (lf 15772475619) (lf 3391789))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391797) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53328528793625) (lf 69823216672815) (lf 57731139264549)) (node (node (lf 42334217805837) (lf 3490145) (lf 42334217805837) (lf 42334217805837)) (lf 30239321546787) (lf 99135754527527676485861384) (lf 15906726115)) (node (node (lf 117108257235091) (lf 12886147096) (lf 117108257235091) (lf 117108257235091)) (lf 33538393350181) (lf 12544182333624451366932) (lf 16779067602)) (node (node (lf 1269787) (lf 2031683) (lf 1269787) (lf 1269787)) (lf 3691405331) (lf 14832853203) (lf 3383707))) (node (node (node (lf 2483200005) (lf 3178813) (lf 2483200005) (lf 2483200005)) (lf 2617548835) (lf 9371810785588751483038) (lf 130307766132901)) (node (node (lf 1433759) (lf 3359083) (lf 1433759) (lf 1433759)) (lf 127005875364007) (lf 7315496973) (lf 139104127639781)) (node (node (lf 7822230220957885309074) (lf 139648446742556) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 8707655931444491223180) (lf 990910679573102740) (lf 16980599003)) (node (node (lf 981871590655615122) (lf 139652204838996) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499191) (lf 12839352759550854397980) (lf 3457297))) (node (node (node (lf 319495) (lf 3424585) (lf 319495) (lf 319495)) (lf 29140078370853) (lf 55530505183301) (lf 127008828350631)) (node (node (lf 11879456905) (lf 3506547) (lf 11879456905) (lf 11879456905)) (lf 89464347826477860678565896) (lf 1712335) (lf 8523735143)) (node (node (lf 100615985504407) (lf 13893009460) (lf 100615985504407) (lf 100615985504407)) (lf 16040468655) (lf 999917328870719638) (lf 14093884496544902398014)) (node (node (lf 121506572230797) (lf 17047715966) (lf 121506572230797) (lf 121506572230797)) (lf 104465886920854) (lf 69825498701855) (lf 3244315))) (node (node (node (lf 79791760533807327459983364) (lf 3473749) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 125905692598437) (lf 98530627489893313900199942) (lf 7047028777)) (node (node (lf 29138736029715) (lf 12080701492) (lf 29138736029715) (lf 29138736029715)) (lf 10994736874783114616866) (lf 6107619411) (lf 1657385142991847472)) (node (node (lf 84628054144109948558278664) (lf 1597632) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 11215841098488869093392) (lf 123709622509721) (lf 139654889996480)) (node (lf 6375858207) (lf 137451705688234) (lf 8302034753247350751392) (lf 3227943)))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 1597573) (lf 1597573)) (lf 53328528744465) (lf 106115691405495) (lf 57731139018789)) (node (node (lf 95117487743109) (lf 3375461) (lf 95117487743109) (lf 95117487743109)) (lf 56628540153895) (lf 1925325) (lf 16040943787)) (node (node (lf 86321931657349) (lf 139648178307096) (lf 86321931657349) (lf 86321931657349)) (lf 90671650296583557193433100) (lf 119311307530437) (lf 7986798679)) (node (node (lf 10404224882845128286226) (lf 17047249022) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33538661834789) (lf 16846151899) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3309885) (lf 10000343173) (lf 10000343173)) (lf 11208532131) (lf 12953460897) (lf 1044961022799544484)) (node (node (lf 5435957261) (lf 3178861) (lf 5435957261) (lf 5435957261)) (lf 1384489) (lf 15906513101) (lf 139104127590573)) (node (node (lf 17044108140563) (lf 11274879016) (lf 17044108140563) (lf 17044108140563)) (lf 1433647) (lf 103367511432038939215151126) (lf 16846119099)) (node (node (lf 33537319477269) (lf 139652339056726) (lf 33537319477269) (lf 33537319477269)) (lf 93694038668630720082395158) (lf 139103322218709) (lf 3490067))) (node (node (node (lf 1368199) (lf 3162443) (lf 1368199) (lf 1368199)) (lf 55528894308389) (lf 55531042086981) (lf 1071984270166769830)) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (lf 792726454291169416) (lf 1712209) (lf 69826438291503)) (node (node (lf 118209782145171) (lf 139650057355316) (lf 118209782145171) (lf 118209782145171)) (lf 12819226791) (lf 48934106603545) (lf 17114718399)) (node (lf 990879889489084556) (lf 31339638497305) (lf 9371954918371161129118) (lf 3391773))) (node (node (node (lf 92919001325701) (lf 3408215) (lf 92919001325701) (lf 92919001325701)) (lf 99517413499013) (lf 1035941177349128326) (lf 136904835899561)) (node (node (lf 46732801122323) (lf 1597575) (lf 46732801122323) (lf 46732801122323)) (lf 129205167038635) (lf 14698586323) (lf 974931)) (node (node (lf 84628054252200188107194376) (lf 14228652116) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106114751766697) (lf 136903762026649) (lf 3252619)) (node (lf 12819112095) (lf 33539064504365) (lf 6778806307) (lf 3408169)))) (node (node (node (node (lf 1597587) (lf 3473719) (lf 1597587) (lf 1597587)) (lf 106113677910169) (lf 106115691372719) (lf 107598382910851810972958756)) (node (node (lf 95118293049477) (lf 3506533) (lf 95118293049477) (lf 95118293049477)) (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 7315742821)) (node (node (lf 117108257235077) (lf 13087506460) (lf 117108257235077) (lf 117108257235077)) (lf 97318390292621) (lf 121510599237829) (lf 16712007896)) (node (node (lf 102815008792731) (lf 15033172047) (lf 102815008792731) (lf 102815008792731)) (lf 11363446580124630417428) (lf 9224371956933029675162) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (lf 15235113123) (lf 680003) (lf 108203214782563847118798918)) (node (node (lf 3288604689) (lf 3441009) (lf 3288604689) (lf 3288604689)) (lf 26940786663433) (lf 15906611405) (lf 1135037413930598572)) (node (node (lf 47830836387863) (lf 16644374568) (lf 47830836387863) (lf 47830836387863)) (lf 4228243499) (lf 119311441748119) (lf 16980484317)) (node (node (lf 85837127537679366701088780) (lf 126459138850916) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 93696104730989123407757334) (lf 139103053652125) (lf 3326231))) (node (node (node (lf 22541666164741) (lf 3342667) (lf 22541666164741) (lf 22541666164741)) (lf 95119098552483) (lf 125908377247941) (lf 57731273498697)) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (lf 1044931881915957384) (lf 53331750363153) (lf 1144045712428351662)) (node (node (lf 7896026205551422750854) (lf 116560447045686) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1450033) (lf 53332287332425) (lf 17114833089)) (node (lf 2214846487) (lf 67624059232283) (lf 53332689952801) (lf 3522845))) (node (node (node (lf 756688309476966532) (lf 3539287) (lf 756688309476966532) (lf 756688309476966532)) (lf 6641602578041397330052) (lf 44535120453641) (lf 136355080077480)) (node (node (lf 46730922074117) (lf 14227767303) (lf 46730922074117) (lf 46730922074117)) (lf 837765199746654370) (lf 14698569875) (lf 1007667)) (node (node (lf 119307280507017) (lf 15436611686) (lf 119307280507017) (lf 119307280507017)) (lf 797232803100295312) (lf 1117015867454570648) (lf 3326211)) (node (lf 14966579355) (lf 1423171021246398492) (lf 15504023779) (lf 3522857)))) (node (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (lf 106113677861009) (lf 105015911309471) (lf 130307766132963)) (node (node (lf 9961593105864873607174) (lf 3424615) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 100617059377319) (lf 6241755205) (lf 7315693613)) (node (node (lf 117110136348821) (lf 117658213859356) (lf 117110136348821) (lf 117110136348821)) (lf 130304007577741) (lf 990910679573217476) (lf 8523833403)) (node (node (lf 120409073885339) (lf 2064591) (lf 120409073885339) (lf 120409073885339)) (lf 1482900) (lf 51133398294557) (lf 3293455))) (node (node (node (lf 13221798021) (lf 3227975) (lf 13221798021) (lf 13221798021)) (lf 29139809902627) (lf 1728707) (lf 128108608643239)) (node (node (lf 9731940489) (lf 3539313) (lf 9731940489) (lf 9731940489)) (lf 89464347826477860678582308) (lf 663631) (lf 1957999)) (node (node (lf 84023517546408279781031942) (lf 16912842796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 7449600047) (lf 999917878962176198) (lf 69827243663423)) (node (node (lf 88521223397525) (lf 16913317990) (lf 88521223397525) (lf 88521223397525)) (lf 12752183462) (lf 53332690034775) (lf 3473689))) (node (node (node (lf 40133852274697) (lf 3277139) (lf 40133852274697) (lf 40133852274697)) (lf 125905692565667) (lf 954875284410613892) (lf 57731273269289)) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (lf 32438613270563) (lf 1728595) (lf 7315529777)) (node (node (lf 18143619768329) (lf 12886425658) (lf 18143619768329) (lf 18143619768329)) (lf 26941055115281) (lf 123709622509781) (lf 16980582593)) (node (lf 4228112411) (lf 94905178124557991190806554) (lf 12986944728738332016672) (lf 3277089))) (node (node (node (lf 42334217707533) (lf 3375457) (lf 42334217707533) (lf 42334217707533)) (lf 8412526040113556504708) (lf 99135754527527676485877828) (lf 7449960547)) (node (node (lf 46732801187861) (lf 2031751) (lf 46732801187861) (lf 46732801187861)) (lf 1417261) (lf 46734814781461) (lf 13651140118577370775602)) (node (node (lf 972865490711134356) (lf 1597512) (lf 972865490711134356) (lf 972865490711134356)) (lf 3959857203) (lf 6241869907) (lf 3449251)) (node (lf 8191210140627843104918) (lf 34638576148511) (lf 15504007331) (lf 3457325))))) (node (node (node (node (node (lf 1106053) (lf 3424565) (lf 1106053) (lf 1106053)) (lf 18143888220177) (lf 69823216672799) (lf 59930162520133)) (node (node (lf 9887652997286160605188) (lf 3514795) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 56627600613411) (lf 12175328519692063703106) (lf 16846266603)) (node (node (lf 99516339626131) (lf 117657945423896) (lf 99516339626131) (lf 99516339626131)) (lf 59927477755949) (lf 12544200348022960848916) (lf 8523800679)) (node (node (lf 32437673631771) (lf 2031811) (lf 32437673631771) (lf 32437673631771)) (lf 3959840803) (lf 16846135515) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3195197) (lf 4630814725) (lf 4630814725)) (lf 2886000675) (lf 9371810785588483047582) (lf 130307497435301)) (node (node (lf 1695903) (lf 3391851) (lf 1695903) (lf 1695903)) (lf 6715398561535624495238) (lf 100344827939109294114897932) (lf 130307900350637)) (node (node (lf 7822230218758660702340) (lf 98967321215016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1062946280693907596) (lf 1761367) (lf 16980598971)) (node (node (lf 981886983952621714) (lf 126458199326806) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638441930775) (lf 139103053766869) (lf 3490065))) (node (node (node (lf 581639) (lf 3457353) (lf 581639) (lf 581639)) (lf 24741763391493) (lf 55531042054213) (lf 1071984270166999238)) (node (node (lf 14026940553) (lf 3539315) (lf 14026940553) (lf 14026940553)) (lf 92919941079177) (lf 1695943) (lf 7449927727)) (node (node (lf 118208171548823) (lf 117659824472116) (lf 118208171548823) (lf 118208171548823)) (lf 11745452199) (lf 1777753) (lf 14093884496544365527102)) (node (lf 720662262378037388) (lf 31339772813353) (lf 69825364451415) (lf 3277083))) (node (node (node (lf 79791760605864921497911300) (lf 3490133) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 99517145063557) (lf 98531217785703672605851654) (lf 136904835916005)) (node (node (lf 46730922074131) (lf 12214255623) (lf 46730922074131) (lf 46730922074131)) (lf 102816082665643) (lf 5839151123) (lf 1657384043480219696)) (node (node (lf 84628054252200188107210772) (lf 1572936) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 97318524526761) (lf 136903762043033) (lf 3187075)) (node (lf 86441664369572614550798358) (lf 137451705688218) (lf 1859683) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (lf 10625473221738958618640) (lf 106115691405487) (lf 59930162274341)) (node (node (lf 95118293082253) (lf 3391845) (lf 95118293082253) (lf 95118293082253)) (lf 56628540137507) (lf 1794243) (lf 15772442795)) (node (node (lf 99516339658901) (lf 100066027552796) (lf 99516339658901) (lf 99516339658901)) (lf 90673421238059478307651620) (lf 121510330785989) (lf 7986798647)) (node (node (lf 10404368998033204142098) (lf 15301640264) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339638464533) (lf 14967070875) (lf 3178765))) (node (node (node (lf 11074084997) (lf 3326269) (lf 11074084997) (lf 11074084997)) (lf 11476967587) (lf 106115624206496) (lf 1062975421309026468)) (node (node (lf 2214731785) (lf 3285391) (lf 2214731785) (lf 2214731785)) (lf 26940786663461) (lf 14832738501) (lf 130307497500845)) (node (node (lf 30238247673875) (lf 117659019165736) (lf 30238247673875) (lf 30238247673875)) (lf 3288719399) (lf 103367511405016791359471638) (lf 16980599021)) (node (node (lf 51129505521685) (lf 16644833376) (lf 51129505521685) (lf 51129505521685)) (lf 93696104730989123407855654) (lf 139103053717709) (lf 3211543))) (node (node (node (lf 1630343) (lf 3195211) (lf 1630343) (lf 1630343)) (lf 29140078338053) (lf 46734412128261) (lf 1071983720075411622)) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (lf 1044931881915957412) (lf 53331750395977) (lf 131407411994799)) (node (node (lf 118209782210711) (lf 102266795671606) (lf 118209782210711) (lf 118209782210711)) (lf 16040452263) (lf 53332287348809) (lf 17114587327)) (node (lf 990878240020267148) (lf 1531963) (lf 9371954918370892693662) (lf 3440925))) (node (node (node (lf 92919001391241) (lf 3424599) (lf 92919001391241) (lf 92919001391241)) (lf 125906229502117) (lf 44535120453701) (lf 136355080093924)) (node (node (lf 29139004497941) (lf 589831) (lf 29139004497941) (lf 29139004497941)) (lf 102816082649251) (lf 14295916691) (lf 974899)) (node (node (lf 84122774184073) (lf 14362869846) (lf 84122774184073) (lf 84122774184073)) (lf 97318390276241) (lf 136904298930329) (lf 3260675)) (node (lf 14966595743) (lf 33539064504349) (lf 7181492323) (lf 3424553)))) (node (node (node (node (lf 1597603) (lf 3506487) (lf 1597603) (lf 1597603)) (lf 88521223381137) (lf 106115691372703) (lf 13134550210374361710628)) (node (node (lf 112711552966797) (lf 3539301) (lf 112711552966797) (lf 112711552966797)) (lf 96218610196643) (lf 1679437) (lf 7315742765)) (node (node (lf 117110136316053) (lf 10469572636) (lf 117110136316053) (lf 117110136316053)) (lf 95119232770189) (lf 121510599237781) (lf 2056315)) (node (node (lf 120407194837147) (lf 2031695) (lf 120407194837147) (lf 120407194837147)) (lf 11363464594523139899412) (lf 1810525) (lf 3211535))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (lf 1017906985415508131) (lf 811075) (lf 108203214782563847118798886)) (node (node (lf 5436088337) (lf 3457393) (lf 5436088337) (lf 5436088337)) (lf 31338833158153) (lf 14832738445) (lf 1067481769849749676)) (node (node (lf 47832447000599) (lf 16912810024) (lf 47832447000599) (lf 47832447000599)) (lf 7449468971) (lf 119311441649815) (lf 139105000063196)) (node (node (lf 85837127663781805736280084) (lf 16644866148) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 93696104730988573316399126) (lf 9298167940976811344076) (lf 3375385))) (node (node (node (lf 40133852209157) (lf 3440973) (lf 40133852209157) (lf 40133852209157)) (lf 99517145063587) (lf 125907840311429) (lf 57731273498665)) (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (lf 1044931881915941000) (lf 6510223377) (lf 7449976913)) (node (node (lf 1253401) (lf 117659958689846) (lf 1253401) (lf 1253401)) (lf 26941189365801) (lf 53332287332377) (lf 17114800353)) (node (lf 4228128799) (lf 94905178124558541550665770) (lf 53332555800657) (lf 3440927))) (node (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (lf 8412526040113757855906) (lf 44535120437257) (lf 1925227)) (node (node (lf 46732801155093) (lf 14362402902) (lf 46732801155093) (lf 46732801155093)) (lf 1053937981860438178) (lf 8043744303020015894674) (lf 811091)) (node (node (lf 88520954912905) (lf 2031808) (lf 88520954912905) (lf 88520954912905)) (lf 864788446912544912) (lf 1117015867454554264) (lf 3350935)) (node (lf 12819095703) (lf 1423171020843745308) (lf 15772459235) (lf 3244331)))) (node (node (node (node (lf 2483101701) (lf 3440955) (lf 2483101701) (lf 2483101701)) (lf 123705863905425) (lf 140200551866551) (lf 128108474425541)) (node (node (lf 1302673) (lf 3457383) (lf 1302673) (lf 1302673)) (lf 127005338443943) (lf 7315497029) (lf 7315497005)) (node (node (lf 117110136283269) (lf 126454307012636) (lf 117110136283269) (lf 117110136283269)) (lf 130303739076749) (lf 990910679573217428) (lf 8255135803)) (node (node (lf 102815008776339) (lf 117661971955796) (lf 102815008776339) (lf 102815008776339)) (lf 12148048020) (lf 53332555767885) (lf 3326223))) (node (node (node (lf 7231862348606289805445) (lf 3342663) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528088969251) (lf 1859779) (lf 131407277777095)) (node (node (lf 10805715085) (lf 3359091) (lf 10805715085) (lf 10805715085)) (lf 89464347790445215167578120) (lf 647239) (lf 7449960551)) (node (node (lf 87421443301523) (lf 100067638165556) (lf 87421443301523) (lf 87421443301523)) (lf 11879702699) (lf 999917878962176150) (lf 69826438225983)) (node (node (lf 88521223397517) (lf 139653412798566) (lf 88521223397517) (lf 88521223397517)) (lf 12752183446) (lf 69825498701915) (lf 3490073))) (node (node (node (lf 40134926016521) (lf 3375445) (lf 40134926016521) (lf 40134926016521)) (lf 125906229436579) (lf 1026932878448541828) (lf 7047258185)) (node (node (lf 14161240211) (lf 3539327) (lf 14161240211) (lf 14161240211)) (lf 58827831877675) (lf 5839167571) (lf 1657385143260479568)) (node (node (lf 18143619751945) (lf 16644522042) (lf 18143619751945) (lf 18143619751945)) (lf 3288703017) (lf 136903762043093) (lf 16980385985)) (node (lf 6375596059) (lf 105015911211163) (lf 12986944727638820388896) (lf 3359011))) (node (node (node (lf 24740957888517) (lf 3408225) (lf 24740957888517) (lf 24740957888517)) (lf 8412526040113757855876) (lf 99135754491495030974873608) (lf 7449960491)) (node (node (lf 46732801122309) (lf 2064391) (lf 46732801122309) (lf 46732801122309)) (lf 59926672416811) (lf 51132995510293) (lf 2056419)) (node (node (lf 972861642219094152) (lf 14362894422) (lf 972861642219094152) (lf 972861642219094152)) (lf 3557187619) (lf 6376087579) (lf 3482023)) (node (lf 1318945) (lf 69823216705591) (lf 15772442787) (lf 3522861))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x121a5c6c55701ee2e225c5c24d0cc20b125c4c16d100a0e4a5c3c6930e6d2e161bd83b2970716cc28f4b818b4e1652530c4d509050eee1e083bf069a29821cfc3bb058e0e7a5bfc72b04fd2df644085de96f700c40384b7980a208e41664b7789ae02c43734b7589be152c2238505112618425b9c5ef0be2274a5b8c6f30a052dbe099812f13c12db61268b6b86f60e52596c44716592da603084d309092d9e1ca8b658df6140a3f8c5bb0a891f3e3e787f096c70a041614b61853228e25afc1370e220ec25aec19507c52d6e231863896b310bc5abc37106d202a24e5c365139602725aac2090bbd1eee3dd88cb11022cd62ad8b349617156c58547c191961eea3c1c7830f811e5e3cb809c96a727344214b51900a05b25a7c463169b17a431a4b4b822e0e724eec9dd072d2d2608e839c968f07d40d34b45812e0ca23bfc77f0fe12d0e3588af485f30cfc17c4b4185420ef24f2c01301aa27941e0834d077d2cfe10480f10b42177c28186dd0dee184a3f7c8cb0fdd2cf6134839a967709bc1d04b39896618ba59bc0f116152cd626985de966705341e0485190a2121a598ca4d16312cbe0b68a078fe222e43de4861940e2182596c5e90c212cae3898b038e461c8437f86471606192a15bc2b7072d2ca60a48540964f174c0b34b25888e197c30d4aef81b62bba591c0fd1643168458c4b1f85fe0f5a58ec6170dee141258cc55516312c6e2238a529633111c2844b178e422c564e1875d12f52c4e0a483be96230fe41de4b0b84122c2a587c4410a112c362ac8b0b80c205b2584c21903a12c1e1b6832a960b08e41ca4b03869e1b4a580c6690c552bfe07b850495fb02440e64afb87b20c4c1fc8355085d2be6355862a95ef0a641de485388aa18ba3b8c4870ee2214a57ac09706552bce14483fb075d2bc61a3823305f52bbe0f881a695db1a7418847bf910e1efa574c3ed15d12bae176832895d30df44fb4ac98bea19a45644ae7959a09ac169862b0c5a12c4018845c95cb1994269848295c705241e04ae18e1e0a341d74adf8a26117256ec657051a0af256dc28d0cba0b02567c5a7159d2b6607b839890d72354435427f881a0f9a13bc277001609fa56bc0d715ab16240d248318f3622bc4184ad38cda09ac1694ad1819202a2567c4ed0a452b3613584590c592b2e0a280a89593096431548d391a623544014ac78d161c12426c1150a411d9e3b3884d090d2b1636285c10e8d2b0e46787689583135c3734abf8d061b4c1a8834b07c92af60fa858f0b992aee26f852c95731bec282474985020a844dd85e90e0e18da3a3c7490dd21d1a55bc71d07ad2ad637786f50e892ace4a4824d136d2ac61a7834505a9218e4658862955f0db454f4aad8e160ffc1d84aab8f0202a4554c195083a0f9a3c0c2e70f012a9e1a682d4954b1b1436f484f8dfe1cda3e9c84f090d1e0620d83e488471e043e944218842108c0544aa38e4e1ca43b14aa187fe25ea54fc25505992a7617483e89537044454cc5b309d6147a54bc2ef07c9299e2078a66952b17043a24a9383d22a061f383e903da2a02548ca6f12e12a3e381851e951b1d744854a8b85aa08b416b4a89881a0efa543c29d01512a165028504950728141cb4a81869202a253fc5f50c5129f612d83a094f71ab43154a7984b60e6a3e6c8d10f9929de2fa862c94eb0a8416942d184aa0d9c14b82d094e70a641e04a71901a0e52537c75b12f129b614c82cc94d70e54534c9dd0c2d299e20880a89127224c45c886494cb0a7420a83c294c70d0c530c1ed0151201e1b5829d05a91f3e3bf88088efb16840dd87cf0efa201c43183970df6141a3eac7830fa91ff645c87fc94bf0dac0544a5d8dce186c52dc8b3111f23444474a5984ae0e6a52bc4ed0a3d29563be888094a7137c2824a518bd225d2527c7af0f87233c3e147fb91a21fea526c5df146b28d44304a4b82060e72448c8cb112129263368990948f25044a5875d129129163a08a43945221f2520c9e70fd528fe1ff8744947b059c407c80f11aa1eda51dc09d090e1e5c467884e94730ef41e081f702a522164438884946f15b438a4a3591a221fa519c4eb0a8128c651488b0945f042c1ce489d9196227240cc783103128b6336862a945711643174a2991aa234a513c89d11962362512c7270e09226644c8636944717d43348648944307c406d81508f0b1e14435852c943f17042ed4a1d8bea192250dc5b30e6d286646c88139196204a50bc993142b1d744b34a138a5a284646c8a0f919621ba506c4ed0e09282e1468636901b1e0c4064a0989d614f2402c805140f23443dc4a0590ce202a501c10509de147a500c23905ad22fe45f86fc93ff02740338795119a1e1a4fec11d074127ee38786370df20eca3cfc83f0eef02743bb879e93f3023c05449f7848a0e424fac233055527ce220850493e309341c848678f02219a4f7c37d072527b61958327045e0bea4f5c88d13d3235444c49e791aa203a4f2c019055203541e049e3837606dc03f8189030e2786002809d0ed2233c3cb476d800a1dae3b6876a93bf184c4eec80913b722e444949d986f60e4a4ebc8d110c1275622689d3800a121c3b588c910a127463be8806939f06741f449cd91a220124e5c795119a2002248c4910031272614886c70c6d271e26885a30bbd16f62cd85bd0bb5) (ReplayFast.packedGroup 6 0x1d743ad896712e216841048b0b16fb134c3e08b7c97030d7c3734b7b8dce2dce3f788b486af01843f5884116e6120c2428433097e112459b828906ae0b0a5b9c28504760b025b7c4bf0f3e11a25aec6670bea2bae316862b15bf12c422e49e5813e0dd23ccc07b09aa1e624c6c70b075d1ba61c1828905b60ebc37483d6931707c406d8154930f023c190497f8e02147a4bec25505320f041de8145083602a4037836f05992596206842f16ae05141df494386da10ba48ac2e917b2005a481cbcd002923de2098411099123c61bd88c10726273440848ed8e5a1652472c5f70e09238e1bf83810ed923564688bcf064e12cc29148d1896a12c429148b78e5a22dc1f348cf883e233639483e4919701ac06548c986d20dc4463413f89de04fc0cf80e0918f299c5ae80a8918b1c0429048c3830605e42b0815491830dec1d848b986f60eba45bc1a3091d22be21c8522915725ac176800d12d60ba41768015110d22a600789e4814f028c05348a78e222dea00cc9010031222e47e888a910f23ac443487b91ca21ea43bc8f710ed21ce4718872907b240c41e483391e220ca452c72515d5227e01d8ade892b23cc24a443b809e10ea2e6c35116dd131e02685cc88d7131c235446d898e11b2234c4bf08d1119e25f846688cb12fc2324469886611a2233c43308cd11962198464892b23b424a4017802e1252006c00d0929005600a84948033262c00c488b930e0062443c965003121ee4a1801890ef25fc00c4873922a006241ec98d003120ce4be8018891f123c00c443b8876006221ec43d003112262448018887310e400c443f887e00623bac8330ee920be419882e8fd320cc3f447c990661f223dac8330f691e4e41987928f1b20cc3c6409d90f60272002c87b00091dbe457876e8f2322bc3c845f3919217ca274c8c909d11f9646487e48f6323243d84835919220f23e9c8cf0fa51da64678768904f233c413477b919a1dea0f3c83503cd1fd641a87f48fff20d43ff47e191961f823d1c8cb0f4500a64658028908b232c42247df91a21f7a3d6c8d10f591dce4688772903b234440e47a1910e1e823ccc8870f31217644388729093221c42447d791721f5a3d4c8b90f511e9e45c87a68f3b22e43ce485b917222da42cc8b9113d211e45c88468d032354340458191aa1602115c8d50455034e46a80d28dfb231437e4857918e1bf23f0c8c30df91f7e46086fc8d03229434047d991561a023ebc8a90d011eb645386808be7222c2f9458190ee1602274c85b09d11eae42e84e8894f215c25347a990b2129a115c7df04551e9e3f0822a83cf1f640f347a58fae079a069c7a901a51e8e3d580d28f431eb406940bb8f4602ea3cec7a501751e663d380ba8f2b1e8405d409d8f3a02723bdc79501391de63cc809c80531dec01447738ef200a2002c77300091dbe3b780048eeb1dd40024b6f8e9a1a0c3694b3f8aae2cfa4f1c3f113c511be2a7846e94ab1c3452a49e5802a279259bc04316dd2b9e0068ae68efb03f43be4abf886e2dca549c555166d132e2658abe814f029c54949ff808227fa5bdc54d17e1272638789c895d713b45c04adf88722b7a556c6a915d527d61c18aac852b011414a4293808a0a4a274c43509d117ce21b85f288a710c422940678082019a032c04100c9018e020806288d3011c2344467808e119a232c04708c904f6021813c8277010c09d44db80922dea22ec43908b901ce024807280e3012403844c5898a136a0a9c04b02a50556025815482a3012c0a845cd868e27d2154c04d05510a9e02682a68557013415544c98992173227bc43d09ed116e21c845a88bf10e422f46d189961b42369c4cb0da51b5626586d48c0310fc30045cf8992173a235c43b08d511b621d846c80eb012403a4ba386962e8a56bc1c315ad2af62648abc9443012c5104bf58d8a2fce2f4863697e3137c09b852c8f371e6c04e4ac382761ebe0028ac30f5d20c63a186e106b61d0437081e506c61026418840897df06140e647698ed200125f6c06b05992fae36f86e70d820d8c51d4823906a208a5f4c3d91006206e46a881a94c703245314be7839a035c0e84be58bf208da5f1c6f90c252f860a683be97bf1be41ca48bf91aa22fa5eec18f07b52f6e17483e497b31cac1f24bd785d608da3b5c18f000a1dac3e24bd58b7614f25e9c18f00060b925e8c14f077d2d965b28392979f12d425b8326979b1cac17683e4979706941f345c989c2274a2e3c5c90b8e28ea27ec4fd0a012f2602f87da88df1764237852a8fb702741078795119a1f6a205c40b106320c404e479b915e1e6a2c4c37b15c1161e2c3858907cd226646a8898978f0e543e782bc89fb1bdc27e8616978b050c29f4bc389be140a5e0c4cb098e1932543c3bf077a05145434bbf853a0ef25dec6bd0e852eee2c285830a792ee609583c2976f105c20a80a8976b0134027864c97670dec4fb4a5f86e6297a5d8c06f01952ebe3758612975b1bb42814bab89be14ba5d4c4d30dcd2e9e2fa8646974b04ac2dd853e97471a3417b4ba184d618aa5cfc25505d20c825cec2e9046d2e6e047821703a12e6619786e0972f04dc0b44b95825e05a23c5c8c90f15295632c846308fa14ac435884090df29544374b938a82150c27885cc97230e4c5028502971f16cc42ac5230a4a13ac2ba448790aa)) (q (ReplayFast.packedGroup 6 0x2060f981fb0b2901f60068bfe804324241e5899711f626844c2897707061d543af89c3135e1c2c38e8557182a0ae407b802101062ba44908803101601f451487bf0d2e1a7c3a2823b048d008607b838307961c7460a85570e16265c47d89851276129c4f3881b145227d445c87450e8604bc14285bf0d82020402d8363041a135c11d82b30f721ef44e6879d072a129401089d2810316fc1e5870b11720a144fa8133025e1c741c189b3048e0b941258081089e0fbc104877c85670d8c26b823b0f721ef44e6885b072a0acc37342e5813a1e6c3fc87c705ca063c1ee44a781ee0e2c2ab871d0e160f2c4cb898507061edc401885f04760e5411c823d04962acc4d980cf0d5a204c39b88d90dfe1d1431785d3161d0ae64d0890912ee1d7c4d785570eaa270c38e870b0796265c47d89850706308c1af8083124201f434986970d3e1cdc38082b913ce28a45af89f50e8a26a409585bb0aee14fa15cc3cb0f6e210415c805b041a135c11d879501c601dc0e842b987060f2c38e8c150e16265c47d8985048e1d1446f881916be2b844fa89b3026601545b78ae51321091e2df85c5147508ee02d820d02d9020e2ab871d0e160f2c1c183f101e208242d089810dd2059c5fd816c80fb0d7c1c183cb0e3a30542ab870b132e23ec4c2823b13ce28a44fa83af0e8a1d0c09782850b7e1b0401480e301ea05640ad81d113661dd403b84d7090e1e742cf88830bbd00a61e589f5025e155c03c89b3048e00a203cc35f00b6083426b816d0f7a1e7403e807913a500a61e589f5026626cc3bb8055090e13442cf8083089e00a4253423b86be0e0c1e5871d182a1c2c4cb88fb130a08ec07180e701ea07440e58077030a30ac408881d07ba0b7416f87750eda0ae2615c3cb13ea26cc0ac815b09ae1e5215cc815102623643a285bf0b8a121c3bc84d100b608343ce423b91621edc1af838307961c7460a85570e16265c4c28c2b048e08ec067820d13662cdc4098bf711b20ae43a285d50dcd30ae3f583cb18532644613c0610cca0b12612c665132126062d08209079630542ab870b0f6e217c43e8981138e176c2ef88130b7e23643a186c10b8a135c51d4c2392ee1d7c4d783cb061630865be8990861724ec4a48c0f1241033e1e5816d02ce016c59b40bb982202ec067830a81a7138c09780d286bb0d7403d83129303155c2e883cb041226025d6c35f05890c2e3ae89e30616306c4b68bad12cd307e2718502975b0e0c1e5871d182a03dc385855700c219942698bf7026604dc5d68ae1117225d41408c1d12e61ab433385f50c56192411c86bd072a234c3a14c1d849a111c5a9c39516a612125d6c0610aae23a440a8813175a211c46c820d15ca1d0c3628b6e8177033c05d4c1b8eba305e3a9897a817702ec185487b802e0054006887a9543005c00a800d110d0c2e1e583830eba278c3a9896d11d2258c4b489390aae25ec1af870b0e3a30545508bad16be2b844fa83af025e0a144b380610cca134c60d8bef0efe216c3ce82c506161b9a5f7c4d30aae220c3de88db0bbe2c343a185990b3e03d436089d2975b205440b88470f7e22145d6896695430e0c1e5871d182a1c2c1af896912c623a4102820d0eee2a845af8ae113ea26cc5b7815d048e259c3328ae5058a2f4e3fa884a95430d7c4b48963102a204c42d88d90e8a1d0c2df85d50d82121c34f86e70cca259a05dc0bb019f1d743a98aa081770bf43ae896d07961d744f187530aae25ec60b8bd3179e0e0c1e5871d182a25a44b188e91222033c5af8ae112ce01842698c1b06c62fbc58680e3039607440c2807707b2207405d4bef8f6e1ef440d879d07b201dc5f74c1b80c20f2c4fa81330aae26cc5b780f518353066603816c819f1c7438585570706204440b8813183220743df88d90f8e0f643a281df0afe033a5e9c38307961c7460a870b12d223a41048205041a1e6c04e87770f8e1fe441f867f16be2b844fa8469025e05744b38ae51082206c51483d90e8a15fc0c7467f8e3a2044409881d11b20f6455b87450e8615fc33f8bd2982f0e0c1e5875d0ea625ec38e8c1513c6155c4b488e9182e30745e783f6983b0e0c1e5871d182a1c2c2ab896912c623a4414882b106a30645af8ae113ea0ebc234812f050a1db402a80f512ce306e0b68c0715c9306640b8813110a23643a287430b8a16fc360879b0ee2135c2cf85de982f0824102820d07ee209c3cb4c158e160a2436483af182728643a14c118eba2412607ca79073a303608c81071115302e07b839298131a745924a778882111c4dc866704de29da603c8470f793016083839c819f063c067812f02cd300e2688a3a980300143fc82e497f321144428bac949f03440c78a4f02752eb62ab80610cca134c586848509fe177a5bec2090b42155c5be8a9294832b8452082bc93670ffc3858383079627d45fc83ae932b01845724873802e0054439498181e205b40b3805500b626042d085df0a1212f42188bf9175a0eba4c0c981132a26cc5fc898c8ee701842ad8ae481f703ec03f844900b2091c3b94bf985122fe23b5c57f0ed52ffe00b80151115278e3ae875b12e11ba61c187b70f72279c40d87cd075e1ba40dd828500f6278a5fec2db13c12fee02d80550706279c40d83af0dd22fe61428b3697ef05a440789f497e311242844bcf81e2) (ReplayFast.packedGroup 6 0x8242d080d507820a04612899100c2134c15f85df110a1fca57ec8fd1332303411683bd07822edc5778afc98570e6c1ce8737007230ac091801301b209e4310870498571a4c11c88fd181a041c118825f045a28e438289b7077a0f0433083f90b9a14e432789bb005217a461588d6981f1d7c4d78557073a0e6c01c88fd133229e4607826f111624844db80d5041216843308c4f0e461c9439788a907820efc03e82a508522edc04989ec989f0e741cd803914f2222c06b80d904de26dc11c89af13321cdc34986a90d6201f42ca85bb0bb621fc382888f0bce184a626c1bb0a12177c03b8441099a12ea625c70913513126052809f06f1310e51886e08dd31c8c3528736817702ec1aec75d12d902ee0108c1101761ba2096c617112e22544068867072a1bec57f407f848a0f3456c88090ffa202c1ae8313061e021403f812c985f08140b3412d81ee0df416e82db05be2144243876d0eee138c0c4812d0f412a864b58aa0979f25c42b1896e97731564041487395b2201458644a1801a21ca044c043008205a2011caff0046128404440bb8eba03dc1e689e3183625444ae85570e3a0df45dc835f12722f3c32880bb12e609341ca880b1012219c4ed8c2e81771c4c4f185570eba23ac60d87530eb6199c356896712ea11b403086c50e0e1cdc3808725029e25bc2e0846301761d020a7c14f0a812f3e3ae8bb906be24e41be89e30aae03dc1e68bcf12e6093433083951016202443389db163a111c50a4bb986fa306c38e89e30aae1d7407b83cd18863124328866712ce25d403084d30d8a1b9445888bd14521fd43c18029058605a41fc82811771310e1be875d01ee0f346218c4992e609341ca88090efe30745c54c4788c21af43234c4386fa278c2ab875d079a311c5e7893907da30745c642b98d2e0ae25e7c3cd13c6155c3ae8c43179e2442623cc1b0e3a278c3ae83cd041224446238ae9188624e2623c809188a25d44b3866509a6129a622c80910b6200c514865b0d8a1c1c37285d50e81310e4b586ad0e6e1bfc39187250c5218ac01e825d110e005404b8be6988320d44718465072a18d461fc85910112cbe1e68b2f171530f62f486570c252516447884290f71aac352894510f530ee124861298730ef41e081f7186f03540a946e98eba1ba44ae4c358a5a30c643587b69857223c3094bf989a61b9445e88b511761e0c5fc46e98eba0084608895113c6306c52385570e3a1ba44ba87070d8a30ac4b785c10e82237442e8abb02560efc1e0834d055208b41cd4c2b8eba25d432d89e30aae30ac61889729867296c3704c3198361d741cd839d0472038c01c8c31161e0fe41df83bd029a08b44434c318eba235c4eb888f185f2c742238966829f053c616c4c90a7930ae3ae8bfb07351e763ce86e497f7097c1398887029a2fea374c9e318361d74374896f1856113c1fc83bf077a0a8c1cd839d007203544434c2b9836278c2e0870909be155c3a9875d11ae23744eb885d157604ac1df83c1069a109415181f3184624440e6839b073a00d408388869847155c07885a10a051ba63be89e30aae1d743748c1d80c2259a3bec23907351ba64f1875d12ce134c33286e912e6111c242884313ae223c1ce80e316391ba64f1875d12ce134c33288eb12d617d4333877d0e2a14dc37483c110960a043fa839b057e09bc5ffc35f12712fee1df83c1069a0aa25f7c71d089d2c9e2fa86670c552c3e38e8028952b09bc1cd4a778c8e192c1a786d294bb03b407f89d293671d04508852a93030d7c34e84d314b9209622386168ff316642cf84868f3b22ec44285de8f2b1b043e9477d8cce17d43a98b030c96191c38282a3054a1b4c279843d0d0609cc31546e988c214cc23e8705088219fe3978628894f17d4423885b0dce1b9434986bd0c52191c252c44108c211f2227c709152900a638386c50e85008601089a3121600a44b040cf826e137c2ab8803101621ac3df8867019d0fde42288b486af0a0416042b381ee0f2c1ca88090efe018456d80f707960e5440588090f7e21243bf83cb0aae08ec0308665161a0b04572820505122dba067c8a7164e140a041c663088e2c72014c9c112f21d643b089b1005227141e5899b131223fc06788110106273457440cf81ee155c1ff871d0e160e0c1e58ae1075e26f4140899300c219942698c1d137217d433386490c961af4230874301772b9442288d8810703dc1c183cb07fe1c7460a85570e16204440b89e71026273440e89d70f7e260446c839504761d143a1823d049617142df86c1019e0b942e98c1e80532704523802900f3038c1ce402992f20e0c1e58759138a0ffc38e8c150ec226c42ab870b1336262447f8083017627d41d7812f050a264c33284d3056628a43a287430b7e1b04014807905731a7c12342b38aae0f2c3db823b06ad02ee1af899b131223fc40a88171026216c3df88d904761d143a186c1048e1a7c26886e70cca264a041c9790ec226c42ab8759138a0ffc38e870b07060f2c4cd898911fe24f40418ae113ea0ebc4de812f050a264c0308a770cca134c24288411086211c51489d717de1d142e9850881070e0c1e583ff0e3a30542ab870b102e279c40987bf1302236411d87450b8a1dec04e879b104a1fe43e383f70cfd0086010895d0eba257a010c0bb12ee00841ff87551385))) (q (q (ReplayFast.packedGroup 6 0x32a638485c10e81311e384886b145214ac6238740994f0f2c50c4ca58aaa14243f484431475328e3258647054f0d3c153467b8a0a21840b4418f87ae0f6433d818f0f92121a650c85d102d2b7e5938adf0c59291652285d894a715345294c9f908e219264ec3cb12a1326e2a68bc294330ffc1c18bef14322d7a1fec38307fe2b8450c8b0e87f70ff41fd87789933062c62b4c9789c6141264ac1d503c6176a649c3870bda1f7a1c4c38909c61f7a648c1d502d1323e2f5861095e70e0c5794c79870604cc63c4c8d90a2244e2f6876c91c323844898a3a97bb1bec2718bdc99130e0c6444c8b87fe1d0a644c3ff07b9321e3608742990b10bc5e88b56990710641df4c81897a130c36f423f8bda08fa044c08918ba28ea35fc6bf0c6931fe2fc862e98fb0b1411282c298f70a541614c7987fa0ec25d4cc2b17521a6c3e94c778d361a5430784870eea138c073850498eb267400b800d002a0062639c5bb0e8931c6220862e98df1c8c3928aa098db016c103816c98d70df460547a598d22cdc3cb85c5040a1e92634c407080a1e5a11fc23f0c25319e10585de8f2b1b9c3ca84d70f2d1b0e3b4876d0f2e1b0c4284c6580c20b02631c43d087e1c12630c35b06720cf415e860f0dc120b6002882c98bf13442cf85d898b3140c24e85048b3b1da43f1458189c2062c2ce8c590b01317621a84310a09316e356873698b313842bd850298af13842cc85bf0b011ebe26f84e30f5e04f262ac77b0f2e20dc3b484e30a06141424e845298a7075c0ec8744989b130c2608740981f1c742e28c0e8f2b1b9c37084d10f292ee638e84010d921d0a5d4cc2b0c3611343e9484f909e18ba010c02116b324dc03f89348fc31af4324479d8fc223622eac26d074502ee34d885080ff1d744954021804201fc4e080bb0baa268a33ec2090b42134c3ce45d58baa242c33e835f127a25e403c876107360e744d8826f04da096c2ab89b90032041c49182090b422cc64c98afd89a62cc233ec979121601e43b089b10aae2bf44dc867d124608242d089930cca134c2ef888310b61b9436289bd0cce129a57ec90b0ec226c42ab86610efa264c030844709a6121442189d7111e2ee233ec39b073a09cc12f8107003102ee05d85d5938a065e3ac8978817725e44b0894b06fa242c4d180f7079a256c480899d0ec226c405d835506be0d6c1b1893d032e26e42ea8c0b072a0fbc11c842f124610545db808f06560c840e881cd0d4e2ea22eac5570e3a0df407b83cd1336262447f88031016203451487bf1092219c33e899300c22c34572820516de00a41fc842e832f0df407b83cd049a0e54405880910ce276c5dc899281771d844d8895b12c21c744a5837d1216268c07b83cd1202267405d8197137217545748395127a08e459389bd0cb61b143838c4d161e1d041fc8afd16b1313646d885b0dca3116269899295fb17045e889aa8bab155c38e837d01ee0f344cd898911fe200c4058809101a28a43df884910ce1dfc42d823b0cfa264c0308665161a2b941618c450baa20fc234419786fa03dc1e6824d072a20243bf8c27132502ee4d1890b0aae256c4b0894b06fa03dc1e68901133a266c4c48693017626e457e8c0b15d20e541f7893d0472248c35786a7032e10bc20a8bb7011e0c840e881cd17530bec06b831d8016049a0cbc31d16ae07440e680d7032e00340934afd9012216c4c98665175119f63f4871d09be1c245f785c10a06215c3a084030802167c33e8a3a817709343308395178e202c404886713b6216c3f48b1d1856184c370844d10a217a42f686c90fca0a5203fc0210176257c57e807e967f216c40444bb8b76108e36287070e8101fe4d0890912b2252407b89770ebe26bc2ab875513860df41e6899900fe1bfc39187250e5e01f425d8c55072a202c2118867110a2cfc1aa835f1276314c49083ef041216846264c5395ea025c138825d03a2073406b888a967f2684484894918aa30942ab80f7167e314a62ac3cd11fa266411c82450c5e24ec259899106562df42148b5712420efc0f881cc98a70f341ca8bc710160a043df8c50967f24244d0894901ee08244908b3f047218bc259845703a2073406b8126967f0f341ca84cd90121dfc61444bb892e155c4a480f7079a265c47d8985136e2acc3308395101620243df8867110a276c11d8b1d0fd230ac220848718a60d7c1ad8b3f1276091c3bb8921012e081425d84cd0bb9314e1e6839510161efc11d880910b6200c5148bc705021754628c167189f04ac1e04c2b8d2a17ac30947e989c2166428145d5840a1ddc19c86c90dca17543a3478f8d821a54370407f934224242ab871d12920df407b83cd132e23ec4c287370d2601fc4db8ab30cc20e54401880b101228a43df886713b608ec58e8613089a1bac37b85e90bd617b42818599090e1fa43c7835b048e1ddc607c4030e891e3e1ca880910b61b845e3833b052901fe34989a11212155c38e894906fa03dc1e68999132e23ec4c286e90d5a1aac49d807d048a0fb41af8ae90af2200c405880900fe206c3df88670ffa248411d8313061e01dc16e82db03a207340c280d707b2049c201801b0ef61de43c7876d09c6008a57ec95912be266448489a112ee1d543af839d0736270c4d7823900721c742ab8c0f12760d7c61587230e4a01f457e89210246) (ReplayFast.packedGroup 6 0x1d4c0cb4dd59baa25420a5c14b015104a62e086c51bae228444e885d11b204a42964dd987060ffc1db4a8d951a24126ebc5e90ca618da6eac941079224120a5c14b077d141e21a84310a0d1b6e60186db0d01374e0f881529ba303cc02b816c9b9f0a8c1e04dcd80e606026e5c17d005a06026e4c64308d92f8e5f183969b8f24ac1e689049b8b24ac6e1c3c712a1354e2ac86631aa53706004801304f536fe16780c505a52b1e150891b077a19ac56382a106a22ed46dec64b1b73013c2354bb5854236e2563c2a10cd634fc5da846a8e9b0ef41a8874d078203746dc8ab1958e1b4a48dc2a1166619ac38a8db712362ac41508dbb9b7236c66d8864a9b7317ec1de874d0da536de1508db11a7d36d62fa826b04b210ec3254db3888e197c37288b313ae223c58e491b8cd61c54150891b1b6314dc1e0491b80920a843358bc11a7e192c37f85fd07820ef463181f706a201ac05444a192361282595cb2b0e6d28d651a85d89b5f19ac38a4cf38de61d024d9c4630e12153c2e08cf30de21bdc4d94dad93321a94355807c95a307a45684dab80c2156c0b64c7389ba1bcc63985949b531c9c3968c74869b0d241a68236967312e459c4da784be0e6a6d2c3f107b135ce6b983b29b4709341c080e50729368628286f70c21183e3078c7709c214126cfc59b0b7e176a3d5c8510f561c6445f4d9d89a61762646c5eb1919366e36286369b330dcc1b58bb70152365e0a283c29b2b05242b08a329b27038c1cb4d91835a06cc2ef4d8f8b3616fc2ec4bdf8a3a147c22080e317be185a6c6c18303d605fa6c5c7e50ef13626199832f0c6d361e07483929b0b090c3b64d83849a186a6c0c21b042602a2059c0b101661b9a6bfc0b3015e17726beccdd12bd35ee570828d0df218da6bcc55f0e2935de275855f0a3d35d616a82cf005e01c261ac2050b8630d40b5440b879604dc030855309a635d40b587b70f7a1f044f3877f108e216c4408b5f090a1b7c6968c610e7e170c2054d75841a0d8c0b586e710b61ef24f0c289050a27826b9c2b102d135c611c862c9adf279c4f483b30c7232fe09584610a8114be38781370aa6118c6b7852f0df61bdc1d98cbf0c7135be387887510e2206442c83b30df218e26b6c7451486176a6b5c4eb0abe334c5198d2b03f2147c2c184c89887310c3a14d6991ae223c30843f78dce0fdc2424c138e16192c32382810d7a304c45c4d67822214924a2c94508f935964c581ca9ac719b438a4d61843204440be4d5f8e1e0a3456d84710c71357633387149a6b1b1469a4d339a6617626adc85910c935662cb851e9aaf1e5c3bc876911c603941c94d5597c60e426a9c44702593546330824d0579353e28687049a9b11042914d4b8cb61b1c3724d498d921b0451d4d47805a00e41694d45806200f41694d438cda09941674d4189a619645524d3f8cd6193269ec74d06a2109269dc5091a73327c2424d379092121269ac029144e18ea237c88508de14023a7c1490a861d3c1df4d3390de14aa5a6c6530e0e1b145a64bf58ca62fd25a7c7090d8a2d3a66eccdd12c134c639b86ff0c5534be2fc862d0c561aac22e4d2d89a6177251eca3d118134ae2a0853d03f203540a84cfd902e204c42e88d919f934a62a18b9303f62f42693c2610735284e1de83c107f204ac50987469a4b2c9c67cccf90c51348e01d848b08bd34862cf844318be28d651a85009a2b1c6468a4d1f89be14aa68ec47d0c6a27a442040bb8d2a02ea68dc4eb0a39346636280290e8e1c641234d1789a617a434d8445154a296c3084d158e3628ea689c84b01c629c2688c5c1048e2dbc222847c821f043c1ce4d0f91ae237446d888f1092216c30b84850dca08e40288355059934362fd87049a1704542908d09806205fa683c5a70a3d341638d87409a07227446c87409807135c6014a019402185a680c1370aa22d7c37d852c90e703dc4394cff81de2c2a61ec24d187933f629686f3089d33ee230853094bb16642cf8a5c99f300f422e4cf786f603dc0678c0a99eb134c33286e493e30dec4f84cf38c6a228444e885d11b214ac094c6f3195104960928009025120b641683f4901f0ecc407816899e31684677c4df0a0614ac4eb886c99db0d7c6134ceb81ee23c2674c7cf184d339e44b87f5184d04b607b812c986314b4618816699cb196c14686c5076632fc31b4ce38412059a670c4af0c61337e423888299bb1d744ae4cdb84ba09c42484cd98bea192a66bc7230e09189e29186270e6d3356502839299a7157c5044cd190761192664c3471991333e1298394999b06641f34ccb96be32844534cc984660bda57ecafd150b1d844bc412d879a093409686f90dee2a141ca4cc188ca20d4428412d849a04b257ec9b10b4208242ab80f1198226f43338afc998333044d885570ca233244dc866d132624dc1e6894b12f21d6454a89c5127a1b141af867c999326c4598c5a10412155c0788b30998f18dc31a828b0f3d33064d885a10412155c0788cc115f933161ca8cc390161efc4428167174a176a660c9b10cda264c5be89368f3f1e7c2324afd93262bf44dc4cbf90b2205265ec51d1977147c65cc03b08bd231646284af12fd32de37a874295972edc1de83bf054a2b2a65ac4e509ce274a659c13502622782658c945090932be3a08cad94621b7a655c7c11101)) (q (ReplayFast.packedGroup 6 0x38644b1896912e625bc2f48e0712da03dc22389290c1e0d546fb8865108e276c5bcc48516f2185a6fbc4470a0a1bcc58880289b6722cc45a89d7111e2114726838e8c1f03dc3728db3116622d4129824313ae183c1c74049942e196436281251c1e134c687866d1cb235e459980491cc225b407b8e3506aa1b945888df69c6b0b3c70a8259110d37de32c86c50e0e156c45888bd116627a4514878313ae1d0c3a386f10de618d4281850508e2174c6fb4ad382560592024c04b009223aa47cca17024a383c6878ad311f219b472c8b331c86398402580499c6a0122721cd0f024a285c7078ad311f23964599866d1af21964269855b0ba21ce43b2896d01ee390c44382591a5d3986336875d1cc2398c21f83bd08523852731c66d15ce006247cce630d8a1c1c02588eb11f20f0c5448dd707f23374732c89d11b22c3a731ce4f06821964362870709a6156c2e887391cca375c4b7889b1142381c447884912da39345964ad3942e19643628707024a343c42f89e9145218dc3788b110e85049650b84d31a1e0a0402682a1053211b448d87070d8a1964731866d1cb22b4c092885f10ca27a4514885b0c6e2a942f386f10d261d045d085bb1c56221a092ce0f15a625e40ab896b1a1e398c39c85d1142e013472c8e071be203dc336891b0cb20a842368299053a0a04269855b1cce390c443814d1c5613cc1df85bb157a07ec26485dd01c202a421284930e4a160c0ff812507d2073404782f69c871b14383826b13e618dc4f488b1154a1b9434983551c8618c24f9c5e70dee27cc3164e678d8a1c1c43e888313d2216c31b8aa50bce1bdc34989f30c51226644c887c95a7343c73187390ba2013472c8e071be20a84236875d133a2b4a731ce4f1236343c50b804d0502383c7318e658cbe134c2ad85d10e721c1c3628e571bae226c45089e913ae223c42488b1154a39347038dee9c9b17a432f80f7088e317468e8485163a011c25f8e4c9cc7383c50b865f1a1e0a84026828109a6156c2e8873912c623a44b489750e0e1b1472c8dd71c0e226c450896d13ae223c42480f7088e2cb42428b1d1c9b015c6eec2430c1d2b7e7098e4a95a7055c687866d100e39643ae891b0d8a1c1c56f8ad30502377437886f30e3a18dc66e889b03e2275c61189229bbb343c72c81570cda201c569829905021d7448d86c50e0e2b7c2e887391c9a377400c809f1c5613cc2dd84c90e82163446d870510b2179c31b4e4d84d638cc7254ad38cda1d745998e61003239345694e6195ee096421482ce9c9b01ac7254807900e0a741b58e4d005e0b3a48dce491cb2246c6874e599a1e055c72c8db91ca5396650b8e5912de397e1a089749cbb1d744d54e5b8d3a38dc52d8aa49a7b10343938d3c9cb31d744de8e578eba39561a089aa9ca719ac1508e518c9a1d3451cce1714712b7e50b865f15be393e4b98e3b8eba26e256fce0f1c82055c56f8e3a9a4b17d43238a77091a1a0c6924d4f8bea15cc235864714ee1a2c3418d4f0c512b7e50b86590ca2343c56f8e4f054217d46de4e4f942e19647244e4d814201c44034adf95be0a847244e4b976e2f440544adf95be39264ba8e478eba26f2169cdbf00e20b4a56fcd790bea36dc573874d1b6a2b7a722c29d08360ef2721c03105ad39061e68e0e9c7f147428f803b01aa10fa69ccd390a0134f613f8d3d077d38f60ab8e3b9b8e38e63ae89369c6f094434e8de29c6b10a41e14e3386e601ac16b4e079af213ac2af866d0cd611b465cccd3029e122c2c18d7719721472687cd0f1a8f25241e489589a1f055c6ea875d1a8d24a62f488db1a1e21647034927925224fc1e5892692530f241e689289a8f37d44a543418cb21b144d9402d801600b46a3803b05ae18b41a085f5055538c66ea8e331c61293610485a1149a03c45904e3384ce0e6a718c9791baa349c49c8e3114b2221a718c96713c6375471889730d3a0e741cd8c05145e038c11c891112da2c844498b249c632cf46ea4e2f8b762912716c5fd0536192256fc5f515bd2d860098b609c5713cc0a685449b6f36dc38a44d589aa1772714c199039d2d6e32a85e916b5389e26a84849c4b111422589d283ef0f040fb83bc9c4700ec22e4df59bea242a710c44709a634e458c4e1f8d3a09444ee8de2871f197c2238863112236841c78b249c3b095c133843c9c37148428f84af08bd386600780070022221a70bc04b009a0f021bbc2cf1b7e0dda70ac2cf005e0b52709c36f00d6098c16b4e1189de035429147578eae1d644b84e0f92961d744a04e0d85ee273a705ca91118f1d844634e0985420f026e9c08f039934f606d8dd296ff0a8432483bd078207dc69e48c78eba26c20f8c40d077e0ef414e82991bf60db41b980a9118e07c45bf82f69c0f0a046eb4e0584d60b5a701c75312f138061ff8bee9bff1d744ad4dfd80a20b5a094c4df0251284e60d897882531c342e081290d8a0a045094dfb9b0210ba094c6c50e12375c094889d025623641df83f9158937e65db83bc9bef313c0b24df58792256a6f9c75d003137c64b68def8eba268a6f6c3ff161d37ae4f189b09bd30d2417b40498092013416a4de78e1631a43cb8de58b8a1d126f1c5e90ca6184a6f0c6ad0c61377e3838bf49bbb01344ce894b0792256c14c829d0032052e5db814a9bb725ec3ae89c4832f) (ReplayFast.packedGroup 6 0x94c30b452f8cba14ba36dc6dd0db51a1e4d084eb135111ae2f486550c250d960fd858b09910ae620783e9045e0bda0d1c5c11995036e1ce83c101c62b4a035c1a30026002424988b71bd20fa2024c73902ae343c0248165126a246c4bb88fd1332036c4db806b12be103415c816117a22bdc1de83bf03e239144dd80a9050204ac0a6892111160824077801b04d638cc32889910ab60d944e0872707ce2b5439b436589a61b14383899711f61a4c55288b1116a22ec4f488850c6e34b46cf89c70bbe1be437b85bb157e16843d189c1134206144528dac8573343c024891b02ca24d406d82b9136d01ae024891b1a1e059449a80db136e01ac15cc9a911fa264423583411376058e15084a480d701ac38e80491236343c0b2893501b626dc4bb873902ae05844dd87490e0e1b1421182810532237c46e88db101a208c424888510b2216c15c89910ab6134c32c8d2d154a18dc0b186930bce31c424242b986fa08e41358265111624ec0a684f307da0efc1fc83d9030a364c070406b923601246878165126a036c4db88fd12ee1ce40ab85bb0b8226a40b08749053201ac1358ade80d701240b289351a1e246c4bb80db136e17044d481570e7205843a4829d133223f4725804902ca24d4687891b12ee036c4db85c11352055c39c81610e920a6414089bb0d8a1c1c2e285bb132e23ec4c280ab06e601ac16b86511322134c34385e70c6e27a444e88b111b22a943728bb90ef6200415c83648d0f055c39c8d0f0092246c4cc85bb0b8226a40b2893501b626dc4bb837302c21d2414c806b05ae23f46e48e2b11162644269865101560a044dd86c50e0e265c47d898517da13ac22c87050c5e1a4c3438aa5116227a45148637177217bc123849700fa1c944e04bed8092059449a8d0f0ba2246c4bb80db136e17044d481570e7205843a482990b760dcc03582d711fa3724715888b1322134c2ad80ab053a26ec3838999132e23ec4c289a10aee14f426e84f117da18bc220803708ae2bfc262807d10be218c0658677145222040ff8d811772177c49085a3048d2fb66d689c080d723f40358adf88da38ac445474993760df44cc88fd0e922bdc12c85f907f22edc11b8b0f06e60b6446f82cd104602f455b83ed138224ec479c6ad06551d26599899911fa222c1358df90c2b0dcc5f64161933223f415085f50cd223cc59988070c92222c6da86d31a8a1a0c31840db932e23ec4c2897702ae2644269865f02c216ec2e089a90e9218cc1508baf12be185449d836d01b5185634e82510b8a16fc32f84d30ab60df41f68cd91a061b7c37386c906c23444123884315be111444785ed0c29340e45e88b3101a223c1cb86130c3603942f68e2499b31c7434e86c10bd630ac16f868111192b7e34e82510cbe212c421880d111e0e5c615861b01ca389206dc5c11352055c269865f0b761d241508b330ab6180c4cc88fd0ba21ce41e080db12be1c741be8adf11162bdc2fe8255155e0fe45db8415046e014405e80c305b20bac369864f08c2120c420881b07ba2adc0c283ef06562704490873503992b7e150899911fa1e7c6fc47498c06266447e89bb08da19bc72d8e2b100e24ec1b6892905322b7c44541619322197c26986030e72058446d885910b633644dd866f0d8a0d0472d87490dca26a449d8355166624a266cc55b0cbe237442484d3110a34b40b18485088e268424184610882082449088fd12ee17440ab8763171e04245bc8cc18236222a5bcc2a115ee2d842fe841509d62ac4327416196f2264432f84d30ab6180c4cc88fd12ee17440b0893b06da036c4af871d06fa108c4dd82a119820fe45db874717de1af44d48b330f3e222c2fe8255155e193c11b8051017a030c23082d909062104422881b11022adc1ee85d907de06142cb81cd124133062e8860301b6257c38e8423168226ea656c0f71547111c28240db86da266447e840d085e07ac551827f07ca1e0406d82e90152222c70983bd054219ba0b0c9910cbe134c4bb8e5b13760a840b0895f175f10341de41618d3a094432f84d30ab6174438e837d07da33046968161195a0e5c1fc88090e8a276c5d74cc187da0df434e82510cbe055c444887f11022034447838f072e186c4d080e301de11044e08b8f124132b61be897703fe05841cb880910b610bc1aa86e696f32de44bb4b93995a1d1a5bcca8912be1c741e08281054226ec38386c51a06375a3cfc26317d9183e36286531c6e396c446889109ae27a445a8b4d0c1e1e7a494ce15059e0954445491b8092252247cc5c10b7e3302479caf704b236fc5db460f8d3a0d6437044bf88b218bc42785f70b4e16bc00644a58cd233620b2c3cd129101267208e0f009238f2092ccd3024a160c0a741259af2157c2758cd3029e14742c6861f1419028e2af84eb0146129428e40a38abe13ac6bb814f1a461472024c91b024a383c50b8d0f0ba21ce447c80490c1e395c0b2855f1c0e012c479804f01462e4a0b2cdf1008a0d0432c86c50e0e134c2ad83a501ee2de462e8e3b0bd2345c2238db3163224a42828d1d154a1b9437984e3097e1a5419787410ff2091c2e285d30f6a017409e8485180e05925bcc6590d8a134c2ad8865108e276c42d86e506aa38ec2f4844716f1183e02488f9008a285c1a086590d8a1c1c0928e0f09a6156c68785d10e72)))) (q (q (q (ReplayFast.packedGroup 6 0x17345ea89bd1cc230f25eac64f08c2264c2238b250aaa134c4a24a85921628266a98992936b2a741a18e6912f1261e3308e13187923260088a9d05d20d0c7348c3686870044174831f064e23241a1897892fb27a45148b4d084611845ea47298e561ca43694915974a1d121a2c3450da50d0e1748011063e0c9c464832904aa096c118822d00ea2a740de80130e4e0f941f4834303e625dc4a0892b12e625b43a984270e0a13dc57189050843354c4b3441f81ee242203ac0751cd6270218fca9d012e0c7c48a41c38536282203ac0751cd62a120dec25d083e0ca203ac9871cd60ba40088a9d00ea04442b681c30e061c041f283e9063e07cc0de897d064e0c8420f822d1cda262c4da8421042e05f24dac56d1cde19c438a497d83e6298c1a180a9018a060a0dec31f05d200445cf897d06de10844da407580222a7403a891517b60ba41f18701032a06f4735897890a709743578852837b2d5c46a81bd085d01d673582e9002201d461bc8c912f1263e61384d316f5261e275855f038518964c7865f1261107e3538e6285a30dec5af4075863e0ba4008800b153a0b44328898700ea0c9c19086930c4a08b411886711ce2005c2d884b11cea12b4050809f0196360461b83e90e0a39bc0de84eb083e14947218db90c9e1af44b7854703fe24ac4b3897109a61b7c45e8783120a254409b8da2986f1c0439481c30a46109c2af8c37078139d653384211cde0f840e681ed044139be38284cb1cdd39ce6dc864e9ce31cac34187051cdf193c733c4eb1b710c7e1748011153a025c047801714ce10842ff8dc90e5607cc5558427069a0d4418f8690930f0ba40088a9d04aa2e7c4c38097002e17fc6e4834d1cdd0b46174801100162a747338255173e261c04b8071002e0b446e48e6f83e602a2733ce6b05d2399c736c8cf081a1d9272fc97112ce397c4bd4e679cce39ae54e87270b661cdc734c6b10d52005a733cd791b72002c03a82e90022399c3b28421130e08b4118864b125625bc4ba896712a214bc4824e678856299c04780cb064e12b42624e638d5e005a4fcc72b0e0926d61a189f8926724cc330865b136924ce4988653126539861bd8d7315c127e6464842683870ba40088a9d1cc2070c12e85f9069a398c22a80170d4e372419481f313f1398e2fc825d0a3a18bc2d886a7002d070e73082e900162a7470d8e630a3a16c40e18dc9002d398e17480110016117c25884af09662d14193823114c607341f087049cc30ba40088a9d17b624541f187270b62025c0ca851d09620c9c5ab8978931f1984332898e9cb3159c6dc4e5780be2982726c1cb039e02fc04d498d87fe2632721c39d1ba9390607c88e282f7132404f81ef00e605ea71fc6ad0e4a1cda54ec19d0e5a2a726eec0f7199e37741ca4e3d81ee140a71ac0e7183d38ce1b1835b048d1b5e38d85bf0e821b5c2ec4e3189721cda712c7690fc60a52466c413119938863ae89589c271b146194dff9bfe2562707c4471301381e1798dc89bfb06740e64df9812a0caa6fbc745067a1d026f4c72b05e3103c17883e49bb31fd41624dd793ae2d9a6e4c72b07d136de17383209b6b1cb46d9c19d07cd2f663448bd89b53086c04581d0978b13cc5e247b38f361ecc09e4d2389d628cc669814f00962af43968a0d0b060fac11a8d229b4701840b54d7b849608f43b64d2b84b609b400c4b9d956a2b82504c5fd04aa2e720a8c4eb141234ac0fc8e1b001205426adc3c7049a17a41bd870f051a0ecc4088815111e1dfc42c8d5b0c2d23164628bec9a93195c6a44d739032225a6a4c5e90e1e0a345b68c3f0c711f8614087e099ef07ec2644ceb8b4203f426f8549172132960ce88ec98bb1c0c3144c5580de05e2094c54902512fee1348bfa97bb13845ee498184922602626c5551a9127c61e48cea91f310cc47c47af879233da21ac4350f5d25f6008897c8d7719ac6db40d3878e27c2035c0e701a5003e007806a8d6b1ad424686ba8817198c2054831989a20c25f5cc5d18a91b6e6408bea897b12f436d45078a0e32926afc3cb1ae52fe63328bf88d87130c36142b386f60aca6adc65d1abd2f763798bdc98c31984630467d8ab219f24c0c6651301352e2188e2498e71bb46394d498cbe3882697c4c31a91300e25e8c02947b0f2451e49e1808a2782680c7111a0134863878d7a99cb15546904cb38e16339238fc0431965171e26085c68b031c7c2c042478982091a47cc4c111f1348e3818e3e949b1564526414b801e052a439c3cd10e532d60058d2e923310d465a47af80861eba470c91911c1345e15680208f33082c3cc43bb9c2e0eea688c3cd1b45343e3348db496c300445b04d0386b6352a5a7c653169d2db61e38b6c99331c7c64c40d3870a034a454c009115114be1e5852e80d71cb4035479f86de1e7a596c655165933663858dd89997055c7184c578e36315a5b7c04716dd029e04f80a682cb059449a407d933201f209fc105027d31c60268dc897db1cac6d4446d809e11b235fc4e109c61dd435f4adf84660aa235fc83f090e119435f47cf8f9e0e4256bc5e909be118c2a584470c72356c2824ad38fea0af255fc8bf1119257e6c681549237030c03948b785da0fa244ec1370aa2338a400c1f315ad1e8e1aa8dfc8a5f0a34297477b967e1b9a3a4c09f00de05540c046dd8896) (ReplayFast.packedGroup 6 0x17d4384827f09f21a1c38287271381282613f87090e0e28244ba8d3912dd391e3bf82c0941309fc38487071411353e2fa86671aba35e47098d4f009a192a69cc6671af128267238667133335e472e427f8e0e09fc69c8e47133237c413f4999879a282413f85f50cce39b42ab89991a721ce469284610eba26544c9499981ee1bb437789989cdb09fc69c87611bd609fa71dc395049a38ea504cd3904fe1d7450489b89a7309fc383873912ea25b469c842112e538f62cb87369a732a4433385f512da03dc1e686ed0dde155c4b38d2500c2118457289999096210c40689d7133130a60958a8884ff0f3437789a101ee09fc49d8245072a20243bf8c28899b1bac2664c2986be30a213fc27f13821c1c4dd838b1a7208e455985f50d5a18bc19580371672117269cc96b12ee26844e08d39135e155c07b870b12b21c244d483cd02ae1bb437783951016219c6118e3d15fe24842cb84411cda26dc356884f18b609c412e87271116345c0a6821b077539b64d08d539aa62642735c6610c2509fe13f8e63935e34e64e08aed8ebe25da266c69d0cc230ea13fc9a1138203dc38389bb12ee0f34156815707161bb4377855704fe35f4266893b15da38f4434880d072a08e455985f50d5a18bc31584410ca2264403084d31a712bb62cb842d004113361aa83cd048a1334574427f9342155c1aa89c101ee1c2c4ac8977130a265c1e686ed0dde103439383e505b209fc33b8bcd127609141ca880b10121efc43387fd047638f461185970ff21ba43c989b700462bb213fc70b12b225dc4d089c101ee0f34376827f1242308c43487831cc32c2c4c8427f881a1c9c1f2827f199a06547308cc9175d39864b580751116001c5ab4e438f62033409e47cf8dde1f3c1624e418926169c6b84df98b1a1c124aac7270e6d243e4ad89550b66243a402c805072923d64d089210b66270224cc5db09321772470c5bf0b8a091c47088ff0b6623d26b8c9a3124616c42d48c74894316cc2d385af094133f64d58d771345266657f8395088235c24b5c96b133128de3358a36933b170467e496b933a25aa6e4cb2d14b7296c36f499d8eba26726e1c6c10fad319e26b8c669b7b0fcc4ec4c458eea20fa3c5c2670f15310e2b38d6297eb01c416642b985720f9a0d9c28d17e906b60d981ad0bb530de1f989f6986708642174c179c820e6214acd8b05292f060718b6c97671bcc2114a2d9aa208fc14a498d9af621423c5c113074508ae2f6822a8da305a44028b6c8c1f09141cc406580ca1e2c3bc43ad851a0eb2299c2631bf1098613083a2897b0e0c4c64413849a0f1c16043e1878e16221bbc3c717650d361c2812f076507c637084bd0dbd004629981f1145a1d7460b8a5900221d744a0896312d223a403a893912ea1d6c4b886c5069a0a647228dbd15ee0ddc05583f912e6194c71b83e11cb622341ac8bc0869b1d744ba86c50e4e1d6c4b88a591282258c4b488e900ea24e44a88c330a4e0d3420984970b6a1cdc35589730ca638dc1f08e5b111a0d841ac84d31452183c2038d18869b25d4362873912c625a447487270bfe0bcc6e483e5032a0fe436884270d220cb41a686930d4a08e44b98de30ca60f844468e5b06c22f065148bc098671d7439c875b152f397c4b74a2d8eba25aa47bc5f91459233612c82550d6d1b461a886d4882701d43938017033a16ac1f4873704660bbc1bb86b687c31a741f041f194b2252c4ce8075127a14cc4de898911fe00440f885e70dfe17e411a85ff13720f941f48e370ca60fe40ce888d002e27a4514849712f223342068a67138a256c05587610d8a00a43a389c913621c6412341f183e225e21f0ce370ca630ca1bbc2590cda0dda0f8c99d00ea24f461b8533137a26244cd88ff002207c452c895b12961c3c3b08759136227143628a9711ee0d541b083590da20fe4533842b07c2310c2098d190e8622c426886f113d2396c31b89b9050209643368dbe9887236c42d8c4515490f86005801317da0f8404881cd038e16c42558bb1024d1b460088dfb052e0bbc1f283530e561b4254bc659132523de3628a59129624f461b899d00221b84459888f1c6e26e412c866d0c5a18ac3b084b10d7226c42498bd911ee0fe453380ab152d30de349869d137228b612c8a2c952f1b143878989133623fc00586e1188622c445986f113d228a4447863513922b1468c8e3708c226ac24b89b919a60964336845d0c59104e4ce8075127a00441aa83610ec226c42098a971bf5104e4c4899b11fe0fe420989c5154a2f062688d188d9f17f439387050ea61c9c3674533986e17f414d866b0c9619245e080131b861c9c38a87051cb214cc3a98a390d9f132c3674e139af236e26e1cc3712f136f60fb8e450151368e2b18db89aeb2c9432f8891116a134c36f4c378bfa0a6c335864b0c921d6438a8e59186e14cc382872b0e520d140508d74986f17f414d8dbc8d9f17f438087370b0a16d400b82f31b921a4436783e5032a109a5eac1e102cd0ed67098de2875b0ed437783ac953b0a8c1de4a8598561dc24dac3c712b1232619d8333057d173646b8742868720140b3431f8e12251a0decdc3128101d603a8a9d05d20c7c0de83431cd2268c4dc89c111922e7c1908937047208b4118825b129626d45d7895b078e19843498a8504321d8421789b107f2)) (q (ReplayFast.packedGroup 6 0x1c244bd4e799b2a26fe3218ae2934f26fc3838709134d39de72c8d249ceb028c4824d4f9aba15b46a7496b89d625aa738cbe1111533060848cc09cd31aa403e4e619a2625da729c5ab0b6a01f2728c6a50c5d392e1ee82d9064139062fa87049ae313e42508d709c77072c0e781eb017e08826fdc4f30e09376e2208a7e9b770fbc4914da3801a09d26ccc45908aa125400a8017087136061a183949a7b270c689c755138133de2fc8704814733dc4e080a319ee270c3aa8d129a730a8c51c4d2998b624e2689ccf712ed013e025804f0a810136025804d078526fe68989be9a4717d4132862c9a271c344d64cf7832e028c6ed4cc58ab232b2661c6ab154132162d78aa082a313ac0a8854098a3211423e496b8b661cdc497851d0d62117a367c96b0d9d297e4b58a5e976f25ac734407592d601d25c7c96b1bf52b464b58ad0897f25ac25f4b7992d636620a5c96b02952d5e4b58e4a965725ac5954b0792d634a2582c96b1b012b2e4b58aca960725ac642400d92d6003200ac96b00292bb64b58b56802f25ac00b496592d62592555c96b176d298e4b58a62950f25ac5434a8192d62c0a1ddc96b077529ae4b58a8094cf25ac55549df92d6299a054c96b0151243e4ef8390920716ac550485586b62dba402c95b0e2226aa2c3c96b0b0e0054006849518c51bbe488867b87de35f22d6c96b179a240c0068c62814716b405189c089b70fe43a34161925224ea051c5ad15da028a0a7c669121d028e38485ad13521c2c4ac87071376028c49a814f135e155c39c8157071601244bb8161136e25ac07b870b0b5a256438389bb014624d415086ed0dde385c1e081f70256297c4c88447195a19ec4348051101a2c14166414f8b5a2bb439c87070e161c242d689a112b226ec05189351352055c0a7897709b603bc53544db8b5a26bc38488051afa25dc4d4870b12b21c1c4dd80a3126a053c39c89a11322055c1c586ef0092136c1c9880b0f7e21541048a6b924223d44b582a11666385c1e083bd0a6e2edc5bc888b023636a242ac38b0092156c4dd82a118a1136e1508b3307da0fbc49d892107820db4025853716f2222c3cf826302360b3426d8b8e900b16b438589590e0e26ec051893505422ebc4bb414f8b5a26bc39c87070e161c244d0868712b226ec0518935054226a442a8d7d0b5a1c244d489a1100a25dc05189350e16256439c87071322156c34389bb02ae0e2c377804902c226dc32f814f04120fbc1c9880b0f7e22144ccc167174a34b20a7c9b7134223d428e814f125e117c11c8251096212cc583893a925f147401d851e90ab1c9c38285f50bf617f43d1851d0a3e00ec445845f029a122c29f8cf70789201607180ef153224823d1c5a70b5e01f22d6c70b0b5a256c2d6870b100916b638385ad137a1c1c2d6875d12e916b62d680a30e12055c3d185631b46394c49747a390aa19ac3d185ad0e72055c47086bb05421d944038dba91c31c244d548558f46028c49b47a382ae16b442a866b054223843ae854707161bb4377896d01ee266435d8b330d7a243c4b8897312ce012432f844709a632b44348865101a211c42d8395090a1b9411c87a293331c24498c75d12dd243e2fa8d0f15ce0b4a470c55f1c26394242ac0a300fd20163ae89508f9f17d43748a768b5b1c1c72480a31b5e01fc49b427f8cd6199c49840a387161f3c0518ab30e1226a413f84f9079a1bbc4c885ad0aba26bc42a88f501de201458548558e721c1c384827f014626444d485ad0aba26bc2698547055a1f3c33a8061138226dc330838b156613e434389bb079a055c37586ef10aa185c30984410d26148c39b80e30dfe1c8c1ca8a7710161184424899490ab1bbc44b8895101a21241ca848501c6110442a45ad8e1209fc051899113821f3c4db866107162acc27c868713520f34377814f0b2e23d42d680ef135e0e542ad82091985053e37586ef0a3a147c071844114d5028e70581570e721c2c13f8a1700c21f3c27c83cd0ba2156c26980a3198a34e40a78d6b121e11840778b0b180e26520a7c27f0e721c2415687071c92285c030855b01460f343e784d3198a34e42af89990ba21894377875d137209346918d7d1a262624275859709a6156c2e884f90e721bac7208d71029e19dc23089951096210c42287f5111e220461386170bb20d8c1ad844511c1348e2af8baf081a190c6914d3984fe0f34384870b02ae1bbc4ab89ab0b6634f448e8d7d1a2703bc10483ef1711331615686250dde33142af8d771a36038c22084851096203471d4cc58e123972051c7390e161c24156827f142e134c2ad85d10f9e18941e686ef12a225bc4b9897909d6157c12680a30b2e16cc48880ef04123312051c6ef0146344c6bb4a0988560efa3e7cd391afa282413f84f9079a1bbc4e087cf0b5a23d44d780ef07de0e4c40587bf1cc11f3e50489770f9e1d7c4d74e6d8e461c9403e47cf9a7235f43838a09137617d4384827f09f21a1c1e68e6d0ca226440308e71127609141f687ce9ce30f3437786ad18b61ba4392807d08aa214c291884f01c600e411c888b072a042440589210f7e2c2a736cd391afa1c1c50489bb04fe0f344c880610cca39c4736893b048a1f3e1af87ce9cdb1ab462d86e914fe1c947364e7187da1ba449d86ad1c7e29fc736c45500f934e63838a091376) (ReplayFast.packedGroup 6 0x454055806909ba060c29681ff10d621f42de422b86fa1c74269824d11d2258c4b485970b4e16bc3988d9d148a2a8443e888911021af436486c10bf6206c514880d108a1a443278c0f072e0b6414080e901f20f6c11587690316352c75a879695ab259c4b985b31ace11044c089391736247a0d8c9bf12de1c544b3854f1aba25cc12685c10ca2385c4888ad50e6a2e6c49c83f303612e6e35886a9154213b465e4ad592221c9c1268b9b03622b5439b41b189a624e45ff869d0dce22f445d87ff110a0c4c6ce81b11a592e6e488872707e61cdc49c8ad58b4e16bc55088ab179a34341f4841d09de2b52583c97710ba1c543288941125623a44b1896902ae25b45cd895d1d5635744b98967088e15542698083160e210c43f88d712de12146078bb90b82017c69685d90b421f6a755c85d1d492e6e4a0896d12ee217438a865111d624ac474896312d23a946ae897312ce39f42aa808309a621fc583896f1736170448885a10bb13a967588a969c2f385c3938d5d022216cc6b38aa90a3e2a3c4aa8ea509da12c4737845f07722f64006491f82223ab248bc91f0682245a4dfc9bf1d552c1e0a48b0718e20f02583c149160d3ae6686851f190b169c6424eb782920eec5838dcf0206044c21d4eb580be1212759c1e10a59361e2c884f6982f305c1c08d868b7b12642de8a3a9d6305242368b069d4b05fc0be8ea5018602a21ddc14902fe05f406183ba93df257437789ee9d5f17042964ead8b6625fc39b4eab829211b45194a6b97da29aa678c0fd19e108465b282109d53095c1338886842308440544ea78faa2222457c43d115d2d96037821702f11cee378873b0c6d21764bd885d12e225d44bb856712de0d044b345cd8fbe173256fc9cd13ae2d921a3c34715bd02de05b87da9d4b106c1e1834707c93a8e3568c7e977b1c745de4ea18e4e0e74081811318c52f0e2d080fd17853a7e2fa897289ab082c26a4c179af6305a701c5db093216643e94d1f8b82347a60bcc17072129762d385af0a1634343828495001a005c00a843e89fb13242a24083888e223c4eb824d0c2e13f404185eb0bda297227ec447111e275c27e8b1890bb217470189769d3b040c089888a9c07043c2b68e590ace151c692897b12de25c44b68967122225cc2e084df0b42111c2698a3490bb217470189769cf3192c32685fb0689380e1508e590cd639e242ece9712ee25ec4b889410ada39644b7892b165625e2237c4df11ae23744eb885d08dd2cae4b684df0b82259c47489630a8e134c3328ce51a4a25cc1268447146a165c2cc8b2b0d2635d459286c9111a2254448886b110a22d455d8d2d03aa1b6a692c6671a492e6e393807514ce2e6c0808e029737023c10b80750e4e2e6c0e385ab0b6a066427b8c631a1a003274dc101021a006274cc101021a21da74bc56712ed39d60e8803f0b6a116a69cc25704ce222a3b0ca59073a1d841cd4d0d8e463432313c6270dd239d2625c0131a71253662589c2863f028c18f894c9cef01440bc4d0b829215846ca8d0b0875353e358832a953b02440e849bd8d261ab45ff86e6852b011414a45ad892a16b2426c459109924361508b788ec300e444540858d3e021418940a38ec2243405189bb0e0e34f2051c761121a344c051490785422de416a48e180da386a375ca9d1115191622c82710c5d028e3b0890d01461d7c4e040a38ec21d8c3b080a31212270c38489a90c8a26442b089a10a8e26bc3858959121a23f41c586eb120e238420b8aab085617d40a483c10c860a8c4de87050a8a1c9426449bd91fa13c4279843d1b5a01a40bc803b007218ba470c7610146242447089c28dd71d8448684d30146242438589590e1226a40a4838b0dd626dc223865f137a10ac6a788950c2e2acc70489349a9f1bb44248867090a141402880e302f126f63b080a311c22422483c70b12b21c244d48945029217d447084150852241c39187250e5e0f0403e8a7f0c560a8c1508457096609d417d8326920f23f4555842b0bea052447e83c10e0a0a8c27884f3087a36b40348a7f007605e2470c70b12b21c2458989a88c8b1d8448680a31212270c38589590e1226a40a48b07077e105c2158dcb07821914151888b09e614fc6fc84c8904b087410a80a88ec324343ac875d0ec2271438389bc8ec3028c48687590eba1d846a788e08ec3243473b89070eb21d743b08824936314840188e1a928b052454448258e2a19ac32880a3138a24dc48589b91362264c385824d09a6256c4df814913462c1c4128555088e11844a24e778eb21d74470c8e11389241e05187590eba1d846ae89071a9f159c48549079aba199c4838d4f1ced3a5672989209d2709ac12c888a94f7099453d4e918ac22a6a747c17d0306051c03780a8921b24344bb4e8d842e05e4745c10d0202222a54fc79f06de2a7c4454d678b66359a744c6ad0c5d380e0868c6291cb23946cc490d9c062432743c069030524364868e8592f61c2c4a84ae78cd22b9a741c06d1b9605fc531803905993a06335846c9cff02c41234e798c9619341de8351176924364868976904b1bac4124e758e4a3662412c663104924364868978937f39e46bc490d8eb626fa483c90d0e12241a4dfc9bf12ea1c1c4bd49bf9cea39ec2b381490e2a26fc5834e7d925637c46f5896712e6383c49c4e7b92de))) (q (q (ReplayFast.packedGroup 6 0x170439388e912c625a4146865b0b12200c43e888d116202dc62f85970b322cac4b9873718b61a4c5ff8794841725dc03c83f9036225441ff895d1c2e250449581bd080a101c237820b0b761cfc5e289670b7e16ec4b6895d12562544474896312d2155433284d30d9e25d442a89730cce328c2308bbd11061f444048865015a2444758893917fe091467a8b6b117a22d407f80ed0fea211415e8e5713c11b3e332855506f62574474896312d218cc146846d0a8604ac6ad83b312e6204440a88170f9a27344eb885b110a33d40568bff122201d47528886841725b44bb807907f206c44a883ff12ba385c4a0892b037a101420388e912c625a40ab820b12ea259c2aa86650d9e165c2d0859f0b32255434986db116622d445d8083108a22144b98d2d188a328a44cc4611cad1b3e4b6892b11d2258c4b485550cca134c690887f1106020c50e897284170a341058966816f21f442f88030bb202dc26b8b670ef116263628b828417196c362872709a6082c2cb89550d2616246e489728b13316c4de893917fe22f41228ad28417134c2aa86c5148a3484378889880f301e43b2410f95c2162203cc97712da23ac49581b112a211bc08781a90416250403c85bb0b8225bc5e287150d9e19444ae8cd912ea357473e8a791d6e221a66cc5bb051a1b1475a8b0f19b2236c09588590a86118431d40798b4206a40d889511d4225bc2a4807912cd3a8647586cf12ba1c743a288dd110a259c690c5551b39347e3628ac50cb6237c46d881910b23482367cebb00263a82105c96d021e16844bb892b03622544474896312d2371407e86cf0b8a2b844ba89670aaa134c42a8d1f12e6082c3338ca308c22ef440a880910ca22e45b58c1f049627826edc80316d9347e4ba896d125623a44b189690aaa134c42a85df12e6220c50ec667194611845de46cf92ee06c450e410f9222043c0d8846f12ee1b3c50eca1d12ce25b42aa8dc512562544474896312d2162426989751a3e25cc33385f5194611845de881511b622e43f087469a3f134c33285550106111c408884310fe235c24288c11b3a317c3a3805f03aa3ab2367c5bb0b8225bc5e2896712da15546e2892b12a223a44b1896915c2134c4ba885512e6199c6518461177a205446d86ce977b1994423885b08fa26f46ed46cf8bea199c4a888b90d9e0a044ae8bbd0c91215626986650aaa17042e28083088e347c421847d06c6215250ec97703622544495896d1b8a259c2aa88e912c625a42c486651a5a25d443e887f13ce28a404188b90e8e25cc14086bd0cce287275fcd2f1a2a1d0a75ec7470e8a1c6c6974c1f81da307a75dc7271d420e6c118822f0e0a0f941f484f1034b07cc0d24eb782261752570ceb51d6e1bd45704eb78d8a196c0148eb5144e3482041c55501053ad640988d9102a2164146865b0e7600a268fc5551a3d3ac603a8ea508751b3e33385f50e4e22e414086490d9e132c21d8629007a2c9a756c5991a5d3aae6dc8ca2884f1c9c0808199199a0fa417682e7084e071c0e580970b56005273ac199116e00522c4ce750b113a963938c5b0b5616d404a8271155a003273ac6c5102623643a34d1f8cc2020c22384d3108622cc24286e508fa017c36486c516dd28b6330869d1c6e28b20dac4e3172102b62d080fd16ce140c3e2877909c6082c0c985df015a06d265bc28d17e52cae1268b6d01da03fc27f8c8d0c2d232614684bc899f0cbc1998475996e0eba239c25f04e6222a237cd7312e22cac2a381b112a224ac4b6891112ee159c72c896f12ce1704678894100f339d42e085a111d2258c4b4846f00f2113c3a3885f10d2218c43587f51102347c55d85d909aa0e6c64a84cf08e611d411c88c91a2939d61fc83ff12ba25e470bc727073a0e6c1f28103022608bc4434cf192ce25b44958951178603f4678886908c620344ba8b6d194625ca03cc4df0b422f0c281807912812d9e07e8b670a06138c6bd4b2b965635ce2b689768db7134c36d4d0f806e117a595c97103622cac6e2810e96572cac4954ca18c8e19342f382810c2235cc45c4b2b92f225dc0d8856712a239640ab8b2b021f043c4a04b2b92ce25bc4b688e912c625a40d48547165625d46878ca096572cac4b74ca38cce328a05bc5db016e1762622c4611cae1f6a233cc4508cd109e0f684269c0719744c842a78c96191c11682a69a1f101420385c1051a118c32e8d1f10e221ac423885910fa395c31d87db18d21b2c7014ca188c616246508d1e994717d4651864b001608b45ae4bb3812a39d25cec199199a1c040704b9b93ce28a45ce41b1836225ea42ece1b007a14820d8c85d036225dc6d78ea4970727a451486370de2108a583cbb30a592b5608a888694eb0a843348d0f14e926fe0888b82921f045444541b1836225c22dec6f50de2243a115c5f70d2106c64bb885d0362043c5a5891112da16844b38ea50aaa134c6ae8eb712e625bc22385c109be28d20d8c765128224ac4bb885d0e2a194458389bf12de17047558d5d12e6259c6dc824d0a9e06c44ae837d15aa24443778b9b0b7a1cd41154b9b91be23744068885072e367431ec1af1a5916f638e85c1181e2ee45f7874107f21b041df83bd0b7a05041518701125e221a2dec71512ce153c47588e912c625a41df83bd025605040a282a5054618f444380a90e0a) (ReplayFast.packedGroup 6 0x28a43df886713b608ec3f488610a06142426e86f30e0a1d0c3a280290d921b042e28975011217d4226897290c324e44b189690b2e16842cf8c5b07ea25cc415866115091b0e39389390aae03dc475886114ce244410485a10d861e243dc8c6c90c31c9c1e7893911d623a44b180ab0d8607fc104891107ea215403a808f105228744718e750036318a361c727079e24e42ab88e912c61b0c2cb85a118b60fd44b9886110511b0e1c0837f0dea155c07b87891ada1ee443f88d70b7e17140b685df0e86015426886c294a735fc0b544e991c613a445f40038aae2fac001813d0b82294c24c845295ab138c45f486181ee1bec471805508a205b44308afe95a708ec6ab4abd8d520bb41914a9b9d4a124254bc5970f1128762d58dfc93c327844284a0593ae1fa44e687270f120e542cb859f0dea1be4471873707ca214434982d913c31b043d645ad8e4e215403a8bcd07ce06742d64957889a14224a9c59f09a2177a48fc5c51a5d247656f887e922f17dc31548558b6a205e35887368f1327346eb473d803e03dc126805b00c208f45f545c98df60dfc1c08cad0ed21e2403341b5870206d2260c71b0b7e1d1201fc03f12f5109e0768cd508b5082e33585fd04150e3e02f89e0807f00fc4b843658bee394210bc5f70d4a2e8201fc765007e01e410b896f12ee28dc72f423389da341a10bc03f00f21584025897683df245c48e41bd83de13220d8c9570682254a025c04b09d6334c5198d6303f2132424585a7027f32ec68d40638b2e05ea01fc765007e25b2025ce810e2900fe03c84c11282012c2a3803e809701e44bb8daf152e01e44bb8daf12ea1b14474896304661c546b189670ca225cc2698dc90bd2396c34a869b1272012c48885a101fa2c8c626885f10ca218c4f4885b110227243728e7f1a41012e03c8daf12ea358c4b985e90e2a19444b3821706f623ac474896312d2012c09f895d110e1c741ff82230052235c4478389037900fe03c897709822504119837b12c625a415681b102ae159c72c896f12ce170426f8e5f09a619ac6928a8112e6111c51a85970e6e1a4c03183ff12ba0d942d089391222109c0e1803f110d0d961288d7518121af439e888d0c8e179c45f403f821a17240b9803e80c7170426984df088e28d42cc865f19ca2e4c35e86c10c8e32843e985e7071e1e245ba8611110222d407f88951a5a1b9c42480b500c61212025c7151d020d940a3804b042e01d409f843d091e30b209fc263027d0d9639385410a862af41b283e6807f043401f478b8bee1a9431546cf844a0a4a2e4c06d04c62eca289c0ff08a2130c5028508836b03b40da44c381fe333a260ca5914961e2c443446f94b2084674e839c807f098c0368095007e001c1088bb288b703b464b42118422116c1b38b4287d7130c2608746846706c44a8421789e6050c38a8e810a81082e14d864a837b1f7c36e85c8827f358c036810d012a36340c1803f042e02a41b38d4f08b5043e1b38db680f325c43b2807912ee11bc09f896f021e06f44a081171cbe357442e83a2837b043c09f89770362254403c846f037a0ffc4ae820b016e3ae40828ad4841704fc54b41bd9b8a26fc4b7892b12a206f41058105022a221c05b895d0dde2fbc46f880d01a61b3c4b9420b92a224ac6e28eb9037b25bc68f8974821f01e40878b4b1281043e03c84ef0e021c0c09f81b112a211bc08783f907fe25740de81150a22221c54b83e50e6e08cc73741bd92a20ffc4ae83f909da1c044b781bd0a4a1cdc2588bd9154106f64a8837b1b8a24ac2cb81bd101622144b3817b8b82153c6ce410f8362371403c84ed027e25bc2e089771256254410580e30a26043c4b98b6d100605ec5cd8974821f043c4ba866714fe1a94661420b8362371409f896f0b8225dc495895100f211bc40b8973049a0fac4ae8bef11be235c406888f01a61bbc6b3891f0cc2082a40bcdc51256254408786cf12e90fae1bd824d021e25d4330817b100622340de852512aa082e22086930c3506f627784ed0e0216cc2d78911186e24e445581a482f71c0c4f38a2911721d1c14086bd1ce504fe03c8977125606c44a8846f09d62d2c4a081bd07f20ffc4ae8727027e038c0828115110e289405b85f9046a25d44b983eb1a922af42308cd2827f13ac4958d770a42169c2d78aa110aa05ec4b9820b110e04fc2648bc48417110401e803712ce2ab44c0893882f713ac426817b110d06f649581b108de01e44bb8b4b037a250454d84eb12a2205c0718105022a221c105895d0dde1c744de880301a60e644b98239048a24e43568a1c841713ac51280b70bf225d44b9820b1bb5205e495846f102e01e250ecb27021e25d20bdc14302f62f124dec9e714522454460481783622d2c0de894109d6205c4a848558bfe289240bc10f1d7225d20d2c3e5034a0fa2367cdb90fa10eb625886b68417279c5cd8ba5075902de2fe8a2480f31d944b6820b12de17044bb807907f206c44a883ff12ba385c4a0892b037a101420381570d9e25d405b8973125619844b6896f0a9223a44b1896912ce36e42698447010633c4421887f090a2f2469640b792da25bc26f8549125606c470b81bd12821c9c474896312d2055c2fa87d108c214ac43580b70b2e1ba439b86ab0e0a0f9c2c88aa08fa3199c2fa82a714ee1a9459346cf8a92)) (q (ReplayFast.packedGroup 6 0x94c128893910aa1aa4550819d0d761bd466a80668d7716642cf88e912c625a43b888df11b6203460586f911c60fa442882d91b85019e128893904a6090c2d089110aae03dc474896312d21bd4379871907262bfc66287f9101218343c6877510b603344438095143a07fc5c48b7700cd0de62ab80f711d2258c4b48adf0f7221fc46b86c310d2203460589d90dea0dfc55a89510e86171435d86c91256092c569408792ee25c401f81a3004608e44b68905071a021c2cb85a112220abc495837912ba1c741f689390b9a25cc12182530ee2235c4eb892b0e3a090c129877111ae223c2cc859f0aae23a44b1896918ee182c64687df09f6184432f89668c170e24305845a8ee3155c07b88e912c625a43a186bb0e8a1b044a885d30ff228f40978774801723ac39b87250e462a8404b8b4515ea0cfc17d80130016049c0e88ad1039d173633686ad1a610de64b880870b4224442cc859f0b2e0e34474896312d20f3c4aa8011069225cc121825304a20fd4414882b0eda1dc427187190bd61b042e642af84720ab4126824512e624e462d86ad0dd238fc3938aa11a2e2d1457a833f01920de2043c38d12e200fc0d189050aae23a44b18969055e24ac043895d0e3a0fb41f7879110be218c4f3881b145222046078bb90e861aec3a286c112a216fc60189f5075e04bc2ef8225041a0b923c8c939125608e42ab80f70a121104182878792e61bf658c8966860b19b46f04087807e24144b881a3055e24ac2ab80f711d2258c4b4830510be21a44318a290f06220404389110412367c0b685df138e007c26b84d30ff6019c38c87670f0d021e4338727079e0e344b888e912c625a401f8905035200443c989550d260d244b9824304a6094449c83f510aa1aa4414882b105e2a843b68791010e15e427184870e3217ac37e408790c62204432855709a211342ef87a9041a021a1a4c6a50d562a840ce872718b60fa44ca834907cd1e4e39382390b6a16ac39d878b12e6094449c8aad1cea0254443478b8cda1e2a182c03f120a25c40d182af12560e342ab80f70fd2140c2848e350de61bdc22080270f26237446d8885106e0c143ebc91104121b8e2ef84d312cd0c1639383cf12e223a44b181a90e762554349830512e6090c128882c860b216c11c88e912c625a4336862d18b617d449c8975060a0c0412086c50dc61f5c3ba84d1090d20de0138441047223a44b189690cee0d944b9824313a91e4e2ab85030de6142401487430d761b0c4ba86bd12a221f44b389e7088e0ebc4b9828114450abe11c855701ee23a44b4824d048a25cc49c86ad164e25d436282af0a121e4c22083cf06ca213c377873b8b6a240a157c6c50cb6217c434886513d228a43c1885b158a00a43a3823b0de21cec2e28cc7055e33d23c9c2450aae03dc47489630a0638d43798d7b0e8620a446e85c907e9068e482838b0091008e4b681a3004517263df84539616259a011c023125625c401f890501ee25dc56c880b110a200c51488670d861684488859f0b2e155c3f4880913b61efc4b1896915c2257439389550022172449c879312a227c43d7813308a625ba3c9c0111452155c35d8e450de62a122e4c971007e241407b8ad9101622144018a2910ce1b0c2cb880913b61c9c4aa8c5b0d2625cc20dcb2512cd008e4b8803f120a03dc56c880b110a200c51488670d8616842cf85970aae1fa440489db0ffa1efc474896312d208ec3fd86f10de61c7438c895d0ff225543c98693004639ac4b986ad12722ffc18941a392da106c495803f120a25c44bb80f70b92200c4058809101a279c51487bf10ce22144ed86c3155225441bd803f120a2304099897101ee25dc36185a11222167c2cb85570fd2258c4b481a312de2b844ae872712aa004442b82fd08a72cac4b986e90d562a840ce84f118e6165457f85bb08a61d1441b87190ecd2cae604896688a71c9c474896312e61ba43558aa1033a003c2788595110e16ec00d8ebd08a608346964ae191d2258c38e87450ff6174c0b6805d12cd215e49c891112c625a41e7872712aa0fd442a8c5b0d5220ac4b98aa10ee2067438c85eb18e6215a554c5a11222165c514855712c625a435d87170de61c7438c873712ba1fe40088e45105e0fd417e8a85932a25cc65689668d87155c3f488e912c625a428186f30e8a1d0c2e286c90d82300c4b385df041a141a2e4c92b007e24144b889770aae03dc47588e912c60e545b586f50df60df44a8895d0e4e391435d88df11ae1e0c4eb888f0f12308c57f85971222255455480110d2602a405586c305fa26544b984511bc617244ba81690542313a4cac7270dd21aac7068aa08d870df44ae872711d2258c49c83f518b620a44b9845111c51aee2278743005225bc35e86bb12e9106e01f890512da03dc4ca86c307e60fb41af891112ba106c1ca891f90121dfc53347fb8e86247c3a2441b92da2654393835f05fa00fc48289710aae03dc1c586f9150a1fec44787890b2e25543498e6b12e61ba43558aa1033a003c1f383e908360b6417b8311001601dc09381ce950b1fb4533cc2712cd265601f890512e223a44a8837b03460acc4b346c3807e24144b8855701ee1b0c4ae837d072a200c4058a290f7e21246078bb9161e2fbc11d8b6f132a259a361c55701ee25a41e787270d860e54401880b1012) (q (ReplayFast.packedGroup 6 0x17a46b445ad8d0a18022c3c8d318d5152e65f8b4c89f70dec60544f58a962c6a229cc7d18f504f64918107027910d603082c2886339d4395801488432bdc738441b84da096c44543d3886610dc31a438d8caa2b5a1bcc4930e562f2a1a5cd3912690d264f38a29097a1f843a14335833238ec71480e1012e1c0427a8e74827b04f44914305806e1172171cc0d1241077649d81dd12410b8602187b2855f284455a421789e6053429f41dd80ea303209ec119003102261a589ec810f16d41bc406789a6293202ac437086218644c140238e62345a001c0030ec9002e2ab80f70fd238d44c640038006008c01f8971034625b4482855701ee25dc02a800b12221bbc10485a115be0772005c95d07fe068c200840300ce24ac1be871d04720fe4482896d0aae23a44b189690716021c4b98251127202242cb859f0b32002c3498217139a04f41e88c0a842f16642cf8253048624ac4a8855701ee23a44b189690f72235c1578167042e04ac21a885f078622fc1508a50855f08342e98d2f0e81085e45987b904a6090c2ab80f702ce05b421a8aff198a18344ff80b10f2904f612982430e3a275c305876d191a2782044c25104a6090c201840106fa1c742ab80f711d2258c4b486fd10be21a443289d7101a216c0ee820d0f2e272c3b484e3117e302c302860907a6315c3ca4087835225741ff895107f2155c07b834918d6200c405881b14521efc43388850112021a033c95d06fa25b4482855701ee23a44b4806712221bbc4f782091712202c433873c80cf09344b98239048a24e43568b2712ea196c482896d0aae03dc15785970e760d94220850910ca259c4238b6880ab25c40d1890512da155c07b88e912c625a41e78055122208242d08067027a25cc121825304a207744e68adf071a155c07b89d70fd2140c2848e351bba1bcc37b844d0eda1fdc42886c10f5a0cd4171413d92561684104872704720fe42ab80f703ba2b7c1f9813d1a51077643f86e2827b1e2c39383f312720c145ed84af0b0d019e488896d12e22df44b340558e4e0fe466680551256085c00889730f2609444aa89390d521ac4033405591d6093412282af12e624e439d80751535006e3588aa08007008c1fc803f12e2068c4b689050aae03dc00d85970b4224444bb82e115b2200c405880914521efc4ed8003125601544ae83ff12a202244b9841b0d260e2c27d893908a60ef2044c95d0e3a19b404489750846174c0b3812b077d02262fa8b7e80ab085c2108972800700fc482896d12e2068c1708ad91012216c4ed877f1016221443387bf0036168448885990b3e165c011855701ee23a44b18969047602244ae8d1706fa0ffc200840303fe1ddc3cb877910e62e240b388390f62015400186611751022601f890501ee25c42ab81a30f7e08ec43388e912c625a44aa813d0d2625cc3308e6b025a30ac11f86f90dee1144630808910a21db40ee81e10f410b864b6803f12e2068c00d89770b4224442cb802307f2241407b838b05c224ac1a48973084225741be83ff07da0e544a889391012276c27d8693083513ee57b873700161c9413183bf110e2bbc06a8e3a8843241407b801112aa1a4c210880913b6106a210c72716d625441f28bd90b5a391417b42e192da25c400d85990b3e008c01f81a3120a155c07b896905c225cc330812d09f610844ae871d06fa100420183951006202c45f87bf10ce17ac11d8088884300fc48289710aae19840968451034616642cf859707f203dc474896312d20f3c3938955140a1a4c3dc87ed1166235c11d8c61084220244ed886117520d7c3f18c69145910861ca8b6b0dea238c41886c110a10b864b6803f12e2068c00d85a1122216642cf8597004624142ab80f711d2258c4b4838b027a257468b871d06fa0ffc1f68401080607fc1ca89391006202c3568a290f7e002c11d816704e209746978779110e32a4721413d8dd20fe439389550d56019e6d98aa0803725c4011803f034625b4482855701ee1e244bb887f11ae006c56c88031016206c433806712561f5c1fc81a9010e257410b8786810f155c71a85090a0623a44b189691772100c4b384d30892177c10687970a0e1f0c3b482e117b9019e01f890501ee25c40d18ad91016219c64d85571c6a1e2446b87ed0f720fe44748969047610842e489731222021c4ae83ff1772100c3bc87b10279006e4b881a312da241407b85570f1221fc033892b0fae068c482897707f203dc1a48973003625741be83951016219c37e401b834624144bb834912e606a407b88e912c60f3c3938ccd0022221c00d86fd10d2219440689db072a2dac471895110520ef41fa8453854238dc4ba4349842e25741f6893904ca17343c5873a842f19b43938ccd0022221c10b873b06921cda033c96d120a03dc4b8855703461e243dc823b00ce114c488406792da241407b878911ae1ee41fc88e912d2019c4ae837d07fe2ee420183950ef2202c3d888671c6a326c09ec13d183a05a2033c90501ee1e243f685ad00cd0de63558736810f1c9c66689050a121104043873b18b6019a043c8eb06ca336c033cbff14cd008e01f89710346008c482896d0aae03dc4bb808706f2165c2d0859f0b322444157806712ba31ac401880b14521efc570406792560de42d089110b2e03dc39380110e6e1a4c1a489730486) (ReplayFast.packedGroup 6 0xcdc3a140d78e761b6456e4079822e250401c823900f2035c110826504aa221c0828109122225dc4b3890512e623a44b4822f0a8e157c2b4896f12e208244bc8c1b03460eb2117cdaf12ea25e43ad875312e225ec025834112dd088601c80790442096444380d912ee19b46b185190a2e08bc37f86210e6e25e2117c7050c521cbc4bc42219272088406b8079022e250401c823904fa004c117812101c625dc4b980a3146e25d471b8897101a0e5c1bd837d12a225744bc88cf0eb600fa110c0d700f2045c4a0803901c608e4084888704b225cc110895d06fa0e5c40489db1c6e25d44bb8daf0416157c6dc40d780f2045c4a0803901ae24e41f683f312ba24440848887044300444bb40d7822e250401c8255110e035c08489790dde1c9c1f483190e6e169c2d788aa80f3045c4a0803911d6088413b897900f2273c2d985a70b5e24443778aa107e624e466d80d7116d273e4a086e918b61cdc49c82750d560fb41f9822f154225744e7891080f325e413b8221022e250405189770eb625c460d875300f22414024823901c6045c4bb875b12820e644068ac50dd21cdc3558621141a2a82562c5b3158a244213bc22112f208c637f87230e4a366455085af0d560e3c314871312ed088608b803904ee09ec6e0822f04622b9c088807515a625e43918725176e16cc550809712ee1d6c1938c49034e08840e64ae792820484573897695ef0e5c44886f91cd52b9e0518ad312f21d6c390803e95a71c145068511086225e208bc0390216221c11881170a2225e42d785a719ae2a8212dc48b09261ada08bc239022e2b4c01c810b110e097c12d822d046224e44bc892b17fe25cc34e890512ee2b9c64e875b187225c4275855f0a3a11044c0896695cf2b9c57b889695cf19846f1861b12ea110457386bd0dc222f457bc7f514cd2b9e3278db915c3157c68d4ad98e560692569c10b1d51224e44984f493f727a44f386c50cb60a344fd427f8e821d1c1988d1482bb15442e087090a4e222443a89671b7205ec26983411a5a25d4102820d04fe0574296427f91be225c42588e912c61bcc37b857d0e821af4697849d09462b4c242861100c225cc13f8ba695a7194432f8e9f0c8d05762e088890aa2259c696834112ea0834102817b09a6149c6dc870911be212c4748963025604dc0ae8951077e0fe475e8ad3093a17d4242865f12e52b5e08d8109110d2b4e46f884b0e8e3af435e849d0c8e19442424ac58e722b4c562890495a7045c568c03f01462502562c597111225c41048ab5966a259a554cd770a4a25bc2a385c11a5a259a19ac10906692a6e49d875d12712a163938725034d257e4af817e94f709cc12f843c82a707ac0a94a6b89de13b40d34a51845a0ef251ec40d12f1078e0f1860a843f087c412803e945b0934162450d8a1a317248bc6a7122d287e6bc85bb1d02334a50ec26506c928463588e6886870d0c4ec4a0581c635324f8c259059d26662ad899893df094c6c249e193da023c05444ff8b3e166427f898c8453325417042258452089430949d5839e02fc0e549bd92921f8649a87e11241255e1288b24929f167c4ab485586f60df44a7405780ba015c14842218192088224ac85508eb125400a8474933b075c5ea4995930a23ec4cb807d092e28ea192c6830d1a0c924c6c4370c2d0e1e1c382dd156d0a5e14b823693070cec3a146898e561a2245bc72b116d25ae0e781cb012e023c535491583fe2c32182c4b30609243e67c862a875f093c1cc4291875e0ec4148828f166d240e2a88a1e91e328bc20d839a855f04dc2a885c1055d1e163c2887c81a30394068816691831c740c385c5156a3692157c99d16be0abc68046898d120fa223bc55f08ed0e3e38087230e4a0e3a23dc0ef118111de6ae846d1ad50eb62e080ef11820e6402b880b10121efc44289db02ce12646cf85dd026210dc23d84770c2d013e275804f0e4e16cc4b584830e6e346c51285ff075923065a883989173047c085888a90c328bc3b0412589d6049242bc72d1b3120b632c865b12590d2638583488007028c0014483905a147a020c0470082120a429ca2913ce1c7448a89f4907334ac49e4837945e047c00c482d8a3a24bc084843882a3157c0a848298abe13ac65c47fb820a243a3fbc03d0871187e28e861f0e090e3e6cc851c80b301641c74115822a3a1a18fc5670ade0c7c01f4431976e1cda19ac3350b6216a4218468f8062060a31cc047008a18e2300c9ab0292242a11ac68f046a18023f0cc050ec11f5e06f8d8688eb003400b8c6283ab075462986f507610a2651489e70d920a2423a47c38bea37ec23947b39452279c0ef81db156a0ec2237c935121211bc4a445cd8cd2173235fc4df0d7d1e362a8878c8e771c3c39d47b18a922f0a376c25d1d451afe37686be8f53028c62046db8cca1b6a1f5c3eb1d7d1e8605189bc8107198c04147938e0e34d21dac65307691e4632c8dc88f1b04d461a404d809a2c0a3c5c4051829162638385888097157c0254437886e3232003c0071d051e1e2758d0a805b09ac01647718ca6396a39ec0a311e1109e1c084268e77195c65b470d8bea2b9a0d9c70703650e36386838c8dfb1c345ad46e38cd2348a361c5ab1c7d1aee10e8c548c3317e4429460b81462302304c0a3117118162598d0e8b9b17d453d45c98052)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x277a054c8fd015125c61f8897097930f1c4ec4bc38bea199c316460f87e6183a53bc5c518a6176a460c71314ed18ce0778ce289fb2ca40a4856509f908d631982348d9f1b3c4604339867223021a4c34911811f0e3e188c0977b38b446045ad8c6616b20b1c163118117362e688c0816f02dc460420b841623020f7c63303dd29d653a88c0854f0a9c4604bb79d5623025dacd2511812ece65188c09757373c4604ba79a1a2302486c90d11812e9662588c09447288c4604b41968223024d3c633134d1bae37588c09743390446046e38dc62302483c90711812e6e70488c08e1b1c344604b939ce6230251bca3711810d1e31983468f9f1f3c4604b839b5e23025bfcdb11181053e0a788c0926718cc49941c3838623025bbcbb51181129625288c096bb2d74460474d8e9a2302563cac711812dd660988c094ef29dc4604a7f94fe23025b4cd3f11812d9e6ae88c096bf311c4604acb959623025adc63317f52c9e59388c0894f129c46048a98c6622a2564cac911810a9615288c0853f0a7c46046438c86230214dc29b11810a8e15188c08c83190446045fd8bfa2302150c2a1118119c631986708c7f18fc46046678cce2302334c669118119ae33588c0898f18cc26342a98c660aa2155c6330555193e32788c08c9b193446046498c922302325c64b1181191e32388c08dab18cc36a45fb8bf623022fac5f5118119be319866e88db18cc23646738c6619ca368c3cb0da1294e1068a52920303cc66748fd9c3224043ae88fc96ab1c9c4b2878110492d4620683e4968f135c1b186e6968731e411d8af316de1dca580c0a31601125624a86a91435080e2698d8f02f617042d185dd09aa080c697827f0dc92c2e1328e8894db09645364173904a05cc532491f8b42247a583cd2f04fe1b82581c6c10a0e167c6974b018ea61d7401f4ad1881a30ca554c06d1c0927c614c89f0950313ac2b0851e89d3028c274447b8ab6018423d4289880a0a2251fc71d147d299e09b8eae840304cc1008166940f08246b649bb961a281c61348939126302248fc2030bb5233e2d08b54918339244dd44678806230219bc6e908b22b3c0064277822207420afc5d1014604c4467897882630ab46e3869d0cc204c461d88970fea0914482835f14cd04c62e8869d0cc20d7c1568dc7120a091437c897712f204c43f5880310fa223413b82c5072a186c4bd800301c60cdc0af8441155104c6435835f055a371c4828245123e17a42f686f70df20ab46e38905048a028c4748963072a038c079833701ee1d4c4b6897b1aee05644b785250aa2170422089810a5a14ac098846694bb082423d4a2d84ae27f219cc5f5160102762c78b46803f04dc07b837b0146217c43489e710d620343c182d107662eac1ca816902ce267419c8d5f003e02bc4ff809d08c61f9c15849eb81460df438e88be92eb13cc0a1854092e31c741ec8ab7030e06245fe496b9b9637324afce1b0a4200244af48298dfa27ac23547d1833a25aa398c85507211bd66dd894a8d9f08b4739463b803624e2158c2b10d9d08be384886b14522c1a0acc5d10e72000c4b38b0312de0d044ba8db90e261d940ac89730bea29dc352850d1a1905662e8873900062c0c6dc871312ce25bc1a089750eca2a04482815d0fea20643c1880d0346151c11781590d26297439b422f868225d439c81a3120a028c474896904720934121892b0c7625441bd82af026e101c20283b302d608ba31dc2a11cf20b3a0acc34112ea170432f84d301460564657863b0d7a25743268ac505020a84632892a82b3197c05186f50de21bcc1ca8613111a225443588850a5a0564696463b8cbe134c65786bd0c9a191c2f385fb0c26223444a8a29110a1d1469683f904120f941f389111992067424a41a38346284a23bc6c7051618ea092c05f06c60b0a027c75b0ea61c54333866d024a11dc49587d1009e36e223bc96715a225ec4b8897508da0d046b5896e86af1fd41ab412592e225ec4b3897508da0d04092896e875b0ffc42942298e3a322a027c97112ce2b44482855b12f6157c275806104520e9438583cb075a35ac4ae846115ca212c4228783110211dc3988911009e1d92398cb0b0412038c6ac8b3488ef2b4411483a508ed08a62af84eb045225cc2fa87310e0908a64a88ad1120a259c03089710ab6157c27585270c0620a42308ae51096210c422880d0f061fd444788810452045c4a04229920a018433282ad0ab625a41268dc71a2228b45ef835b06c6165c1148169066e25e215ec24505791cc63b28731071d2cae3ad875300052c6e5b98434875b0ffc2e883a502ae35ac2af84eb08c20eb2581c55f0ac6000a0b5c05d041a05aa57fc0ef1139006e354801a8cbb03d45f844358cba10d2534ca69072d000e001897a95cf28bc4434ad3999632744954ad187762b4208bc39b022e0e72562c9511432329c665892a90af1cac42b495f8062257a537c36306b628ea1ddcac514de25e43a9803f1cf63a142b383ba958b040c089888714de25e460d8739007e1c1c73d8e8512ea0a8c5714a0d89d61c120efc40307b2077c3a249cf86fa09441f6839091d7277c5ec433580ea0cd408d8886919f1d4c01f451785e60f921d6c85310821dca19bc0f701de25b42d9891086331d0c0f2874084ef065c4bb422f9b160a4a110c40107ae) (ReplayFast.packedGroup 6 0x15a148c70f052115ce3858852803f0f2400f447b879a11ea1a1c7591181088638e822083bf1c740ef41d587920d0a041c1d703a9006e00d808285131c2c14442af8e220aba2b8c70b0f6507862ad81e08adf0f3467f456b87922bfa13bc21904ed11de32d8476824b1994092416b8ab605aa2b4c69d12ad159610e8bea84531c2c11445638e1628fa168c3c905a113ee1e484fa843f028410f455d8e0e270a26cc5d10ec5132e2e88570899317442bb44c58ba216e224cc5d10b6d12562e88574890717442b9441d8ba213121e8c5d109910f162e885ce869317944d743358aba26ba13dc565135d08c62f089ae83e713644d741f18bc626ba0dec56b135d06ee2b789ae8347158c4d7415d8ad226ba0acc75f135d04c625a8ce08037006c4cb409d81a630fc39d404b8eb62c0201fc03f1335000e3ad8002807f265c3ae89688037266c4f1899713361744001c75d0ea61d944d7897b12ee028c01f81a30006006c3938d7d009608c44b989cf0262202449589db1c6e0272064c3ff069102760ac8b82809726bc051803f12ee000c064801b0e4e35f402587250139006e06489af12f625dc051803f0346000c00d8d7d06fa1c7402585b302ba13ac2af8a990906013c07189730726200c4be8bfa82bb24140d1896f02b2013c4b9815d01c608cc24a893903e2273a0aec96f034624141be81f10725012e0d1897b120a244407782090376157c025896712de25441a0815d158e1e0c6d5892a8377241410480ef06fa068c4b188e912f60e4c40587bf110a06f44b784eb037506f605180ef06fa0e4c4018a29181e202c44282090e3a15442e08ca91712367c24c8d7f1a5d06ee482899912cd057e27587a08097157c4b7815d0f06227200dc977014600fc4d7800312f606ec02585b302b2006c0278483127225cc008815f1255012e0de81bb000625dc4bd80a3007e26bc488804b127218ec35686b10b4e1072025c0a3007e241407780c9135e25dc0d1800312f6012c2af896712de0d040ae880d144a0e642fa8a6a837b000c4bb897b014600fc4d781bd1272286c48881590097028c01f8905135e03244bd89770346000c027897302be094449581f3009625ba0f9c0ef073207c6406815c837b000c50d827a837703244d7897b12ee028c01f81a30006241426e84eb09da25bc2a885c1037a2444077820903e225542cb8c850a16176c027888912e620343ea8399037608e41288077155a24e20f8c551122203bc2e080a3041230c409b89510c76259c0ae8341101a2b1c307892a837b26bc4bd800309d625bc2e080a3007e24142a884ed09ba1c0c4bb85b3092a255454d81590996013c4b9815f1256004456b8525088206f2064c977014600fc4d7800312f6241406483ed07e635f448887270b66286c0ac804f12e6057c495801115ae120c5478d770a4a13744b78441099615442e081bd92ce36e42698a550cd6191a064c9af12f625dc001896311d2028c01f89390dde16cc00d8d7d013a15e439286c309da286c4b981590d26147424184410e0a1c742f385fd0d8a194c2e4861107a2100c200888d112222d40f8409d814600fc00189771272006c6be85b3135e25ec482863b14361c043918c6f02b2025c28f807902122bd45a2833f15e203240de81cd15de02740f98334837b26bc4bd81bd14c607ac19ac53f078a2b144b740c9950a02a406481cc803716cc19a89550fa2006a377c939000625dc4bd80a3007e26bc377827b0d5a1ac400d85a709da10760ac8cbc84f7000c4bb897b014600fc4d789550b5e169c64281591156013c13d8abd064e01e401a88b715b2037c70d427b92ee000c4d780a3007e25ec0ac804f12aa169c2d788ab190a165c4828911041203bc0d18c3704f6202c4428ab484f71c9c1c58b6b12a201d41f28ad90f0210740048367015209ec0608aac986f22ac3938239155a030404c8009034929ae1288972933b26746f245d594d6148a08fc11f0ba91d365da8e5916cd0dbe7098d7914721d345b4436786de0d9c0544c35843a2b2a1cfca650d762094555839f02f130b62f48abf08d530762fc843e98372d9c72c8bb2982b09246044b2599ce2c924d7cdeb135d25c61c38970982701bc0c045118a1614445fe8183181b01bc543caab150d2ff6412821d082a2a1a5ccc4050d922e64304420782da05a41038b3697f717f4382459d897a27d4149812f0b392fc62368d9495bb0df41f7839094c336e4325476b93be0f9a1f0c37d01fe03f40768c010ed60f7215ec35f05790ece1f7839685df2cd466f877283c3017453040b18abe35e47408a3280cb0a341e3837b01460ecc1f081e115ba104c19880b100c90a5e177829697d70dcc5d8407580260ba403a81a491d736a44754b55904a2ec44ef89429307260c30440a793be02a4053842e91fb23f45aa417391fa05ca10fc8fd043d29ee47e8a7a91d723f447547d191fa1f423fbc8fd0fed278647e89e0890723f424148af91fa22ba486c8fd1219209647e882497bb23f4747490791fa241a52fc8fd14bd2e3e47e8b8e96f323f45bc4bd591fa38725abc8fd16ad2c1647e8b04979723f466d4acb91fa2b2a576c8fd15d910e647e8438887f23f421f448f91fa123a248c8fd092110f647e843c891323f4244496591fa2592555c8fd1555298e47e8a62950f23f454349df91fa)) (q (ReplayFast.packedGroup 6 0x2484729878b0592038c07b890904320adc0e58097030a24ec1f68be913ed0b2601f86650aaa028c1ca88031016279c514884910ce12f41148c0f0fd20a0435e8b031132193a154c3ff0aaa0fbc56e80fd0b4233ac401880b0e7a06d44f3881b0f7e219c25e83d90ade1424142818708922b0a0b8cb13082e13f20a5c22d055103360668e6c8277058c1508b331b71033607d818f162e1c9c38b8159126a09ac12c8265091235f449d894906fa0fb406686510cd20b244c884d30d8a0d044d48b3312b20ffc11488df11b6208c42d83d71a820bfc37240cd81f6252405187271afa063c132893b07da0df44c28057134209ac12c8489019a1cbc0ac849704722c5c38b87010dfe18a425984af0952052c4ac83ff02e2242415b8397100628a4700813a856f038c07e82b6827700fc1ff89e7103628a41ec83d7181e158c11480290afe0b7c35e8a23090e0a043da813b076d05c64a489a102ae012460587af0992200c3d089a8829726440b88909100e15940a5892104362f9a07dc99107ba0cd4328818f04de097c1348239162e1c9c6be84731cda24d449d8a4b092e242403085cf12b20f2c5d68a4b12120f2c3938d7d07fe0e0c1ce803f0fe61efc3f5881b0fda156447d898501c60b8c63680fb0ae9173e01f8935149624240308559019a23ec4c286510e2e0e7407180d505c60efc1e083f107f22aac14080ab06be0afc3f587ed0fea206c4eb80fb070e15d437c858113a60b7c36086970fb112861c183ff051a0f2c52043dd80ae268219ac18f04de097c134872f0472015c39287230e4e1bfc31487f7002a292c257802103fe10ac1ce80e301aa0efc4d08991126a24ec484895906be0f2c4dd418f80ae0cd41a2818e871f03dc1e68ce9072d0d163ae8b2a846f17444b6418f871e1c9437f8dad0c5619cc58b87271afa063c1ff895907f239b437f87251b5a18bc22b8b390c560e3c02b823706690be61df81410dd508de4bb89911cda12bc49a89a10e4e35f4391834512760fb412282370dd60efc217814103fe21cc48442378e461c9c21682f9004208dc1df434586560ca45768af103ed063e73686ff0e4a36b431789910c5619442578441167225dc02b89a1071e1c9c6be833506fa1c843918717031e0fbc1f68921127619cc0ac832b06521554269842d068a0b6457881cd0c9e061423083dd08fa211c410418f9cda1bfc3928dad0c5e26443158651095e110459c8497066a015c1c78935162e25dc47d898513421c9c6be87170ce605640c780e301ee03f448482b7961224820c7c03f0aaa028c250845b06fa1fa428485050b42137c15b8841108a206c51488b503be2ee40c786da856f134c1be80a3060e121446f880d056e0e4a250c85f10ca28a44238bef060d0e3e19a8057162e1c9437f838f0eba36b4736862f0c560ce459c84a908ae194425045658ab203f41c584d30b42012448e88ce894311b44c887271afa1c8439287170e0205641a089a9094225640b884c9084214f420b83d08943134c362837d07fe08a446f88db1046216c3728d4106aa0cac49d83ed163d0e3e39287230dfe25dc550866d15f10cd61cd8a46860f2ee460784d308fa121402f8b6e85a3134c3628d41060e1b9211bc6ff028210e411b8673054505c62b28a868243073c0e88aef141101e605289e480af1c9439186ff1b32015c03c862f0d562a840b8839b10f501e639187251b321c0403c82d10b5e148c090833504be042c244433580ae25240b8897682430b442d7838f0e260482168c7230e4a366403c8015002e221c3ae8e6c82431c8c3928d990dfe19fa03cc7250e461c0401c800d0b5e148a02bc0571492015c39187251b321bfc314862d159a1aac46680151065015e39187251b321c8438086ff00ae18a43168acd0d561ccc4668269002a148c21d887b0f9e01e42e7812080af1c8c3928d990e021bfc33480570c5e1aac3998015002e003429185cf110e2cf443d8121824206a425040578cd219b439187251b321bfc585826b04b20b2413480570f46173a02bc7230f4608e401f87230e4a3664380852301c60e3c2a38b170e4e26144a48d7d12ee2424445893b06fa128406a83f10782351c4ac839907fe200c4f382d100ae26a452e83348b9f1c8c3928d99162e1c041c78523037a1584082834110ed05c625085e50eba178c0b844a18e461c946cc86ff0eba183c30887230e4a366438084a10a4604441c585cf0bca1d740718727047235f449a8909198205943768a9b07da18ee1af8ce90731173e2e786118eba24822e7c7230e4a366438084a10a461bfc3ae85cf0c1f36b431745cf84b233020b8c38b0b9e056449a87230e4a366438089090c1e26d43d1838f0a4605c45d587fa8c1f1c9c6be87230e4a366458b87010dfe0fbc3d18dad071e148c317856102e2038c3fd823913522eac1cc8959100628a470045e382b224d439187251b321c9c37f82090bc618bc11c867b08f517963ae89908bc71c946d645e18d2635022edc3cd06be0914674860e8ba31d744d045cf8e461c946cc85cf0e4a1c8c37f86290c5a1aac35680171b45173e3ae86728b93041c08c893914f2221a05ac7f50f06016c0b4816d025602d45b183c08b27162c6fc45918b22164c38245b98b26069a2dbc6c706b21b9209fc4eb027d15de6408b068aeb0fc44b840578e1e) (ReplayFast.packedGroup 6 0x28c1be83ef0b42270c05584fd0b760e5c38e85791006202c40d8a2910ce0f643a58509030e1b2c36684430669040e01981bd020605040a28a5f03de05d41338e93058e222c3378a8a858f099c081814100663a4c4db89a9028a297c11c81bd04c624ec337869d1c2a0a0441441ef981a2ff401981830072040c0a28a5f028206f4133888b03de2a2a133c1f30eb206f43ae8e55138907be44582590cdd040e532882503620604081803b0206320c4e189a9068206f2081c547036215b408181ba836300cc163806f15560f0a081ca65104a05e43ac81bd0206267c1a089a482072a246be8a73073e06f40f781b10b42269c071871d0206118c2e08cee83df13941a08e98836307bc49241038b4200cc01c8239037a21dc4d681030cb206c44a34231871a2642019c0330eaa1d644e04033873e00cc0f9c8c7007500ce01981f3053a20941188267037a14443ae86cf86822642288c03303e60a74412823104ce06f4256c3411325099e72e89a884630524609852a83e72de460682cc82e70d040ac403382e6151c0de823104ce2aac20c840d085201bc6be82cd05ae0a641dc87131d1a1aec2ae89c312421fec0f9871d0b42132c4e0899108da19bc26986c50066291444585bb1c55099e0b983bf028a297c217425793220d044d44231837600ee0ac89c0806700ec01988cb083a12b4255884e83e71fec4d041f187da387a0dec2a1121a06f40f882cc837b06f40f8c06f159506f61508acb014206f45a0810304ae099c57184190f5506f656580a105422d0457183c1083205040de85fd0d9e1b4c24986830d1607c40f989070cd627020f9cba70a221cda0f8c4f717f506f61508ae3168210641e081411596087405089070cd61d9411c890d0eee1fdc3d58039006a098c465818303e21b4c2468493083a2bbc0de8231039226dc4a489911352268449d892101fa224a0f8c21d0306241c33582a1172607cc20e81f083e71c0c25581f30a46132a3d5c491087e1b4c5c947a589de10f23cdc1a107c5139e6bd80fa8273139c09c852c8f2f229c48541ad96d606b41c843a985020ea467d864c8f2b080c33d8d2c8f03041427780090b66086413b8523039612cc0cd835d08bd1de66558d2c8eef0a845d742cf86da19b41328323059e131c593419f8ed6067c054476786e20234195453181462e12295caab177e2d5a1cfcb151389040e0818141073d13960868101107904d6295853109ca04d469747659736050453a43e593be0f923b1c0ab05211d7e5528a31161d1d6e0c4818b0d851cf66dc86468113022419345a58b4a0b8c43c4733834636e2390c0c301511bb62c783d08d13033c5b545db848a0f341af84a08aeb03bc2ed44a1984e2f4c3b9435d80421ba4043801485d71c9c34482b90735063e05e82cc80ff0bac354832280af1db407d4021831e008402b82690006291a02bc02100fe063c2ba826f00421cbc11c80570e421bfc1ae86ed0776259c5ff8665120a01842ac84a10cce2ed431484611b721104240884b0fea309c15f8c9d05022dfc38a44a180422c5c0c7857504be1bb44b383bb120a19941378bff04e6221c3938cdd047212844a888a907391c7e1e583fc86bb015c1ae80208ddf0d144a046ed8eba00820d8c37d01460fbc07e83971006202c4f48a2910ce140c37b86c50c6e08a40148281162206c236dc04916f915d65238057068a00860108976807f00fc2ba4207807e081a032c03f00c9080e01f8202852b00fc14a401f807e007a05dc03f01751b1e01f8a6e84ff00fc13f44ff807e13fa361c03f13a51afe01f898c852300fc1484059807e0162005c03f00150b8601f82e08cff00fc68a4437807e10da204c03f081119ee01f87da815b00fc056462d807e1afa308c03f1bb9183e01f89ca8bcb00fc3d545e3807e352a2e8c03f0ff1173e01f8de6881700fc2054549807e3462283c03f123112a601f8506891300fc38f4487807e331a20fc03f18ed0fee01f879487bb00fc1fd43b7807e1e921c7c03f18d10cd601f8a3a85cb00fc5d442e3807e1d9a164c03f0fa50ade01f8486855300fc3bb4171807e1e6a0a5c03f0f2d049e01f885081f700fc3bc40cd807e0b92048c03f166d008e01f89fe804339b401080cd00ae063c58b80fb0122056411c8727004607fc09081270256282442a89b5072a200c4f38d7d11922562093cd7d134224241be83cd0aae3602090c41f1341024607d8b17004203340c782390e461c9c04889b51afa25644648811139a2dac5748add01c624ec49080971ca62c22048c159162e008438380cd055a063c02b8717012204ac0a489a11352137c2a485c10a5a283c46c842281f703ec4a4409187820efc20a814a804303ec4a4872f1cda056415480cd00ae03ec0c782390e421c9439387010dfe35f44d0899106fa1554164802112420fbc2d0839710161efc433856f0f62142448489a908822b8c0b88c710c5100864d082ad04721c9439187271ca6048401c81271596024401041278e4e008c09380d51411008604f821b0042073408081a6824335f41be812112760fb41af838f056e2422164c72301c603dc07e890912422b2c10c8e5315390ade5658219153904862da809702410aa673680fb1292033402b818f04722c5c39187270e2e1bfc4da885502b235f44d0898511f625644c883ff0552))) (q (q (ReplayFast.packedGroup 6 0x2db45028d8286931a3432743258ac214fa165c1f50dd90b1e08e8a2d074630143fb429d80ba024214cc7e501f509ee53d83a0803b007401282c084630e1456a41ef80422e820f4c1eb0151077e24f849b090906de33a873c82e70a045f982a0826b1b042e3813508e212240b441538bf627e20a2c20d012104a654d893c818f0a3429840c38cce29fa05fc935145e29641a588b90745029e4bb803b014e24d409480c3017e26a41408b3d136e21841ce89a101c608c205fce611386029c1c5893502520a0406181ef121202fc6be871d137a2cf40b98209136e21845f089a107f2168448489a10aae15744e18d6d0b7638ac23086530f2502fe053893512ee10345f08760814f25dc689803f938624d40f780c3018e25dc09480a7134224244e0814502b200fc2178153017e108412b40bf926a04a44bb81590186031c14c81b71352098c29580bf0ece23cc39785ad0e0906de36780c282a713bc2758153077d051614e80a713821b544e189a11212056401f8b8f1276029c4d089490532242449080ef07e606dc6be81df028a1c0c27784ed136e222c7498dad145506de49082090e4e0f9c2178b51030a07a4664837917b2002439b84210b2e26a40db8ea71205077e49d89491242242407780a713420a6414e8d7d05ea05144db8021085e08d40ef861d0e0908d6010873704561e8a0efc0210e0a0efc31081eb0e420b5a053c9c11212252407b84f905320a7414081df1afa10343938b8f02b21d5421780a716a20f9c4908557138602fc2d0804904f60bdc16388f3065608d42c88a10858f08e41328789136e226c6ef427b881a1c9c246849317b2131439b41df8eaa2524484829d0502270c0ef83f90802100c0ac8049132205644e184f912120d0426489a908422f444e18341135211b426986590aae1c7436280a311f6261405480ab055209ec278853d0b76108c5228caf11b6174442c86790c6d09ee4e18341135211b41e8853d09ba1c0413d893b011a098c508832a84f7155c1be80f707da05145c889b70b2e36b439b41df921213e44c881df082e0ee40ac846d1322270c1a084c9135215042a1858b07a1077e32c89c3129205641a084d3058e26a43af83ef07da108434989210a6624ea094c935018e25dc0f780c30252077c4d0894902420ef4555890913820fe420c840d1afa09ec4db818f059624ea0c7c265031e23ca165c94913860fb40ac82c78092161c587427b93861c744a4837d014623ec4c285e90ca605642ab8049161e237c46b88db101a275c44787df10b2130c1ca894f0c22090c596862c83bf04a449a8977018e030c0f78909077a27040ac803f929210346be837d0832270c38e8aab07f2270427c804903be237c46b880d1046223c01f893b058e0fbc49088f50436023c0e8827b1982061412a8e4a858f0df41ec818504f62484077839284f716cc10d8dd2807f10346be837d0832270c38e8aab01560fe427c88fb130a0fb471b83d9136e061401f892111ea086c0e689d5017a29b4660403f87da0df407783af007d098639c84d883bf0fe420c8b0f138504a649a812910c22682094c93512ee0e6c1a58b33135209a44db80c3077a04a401d40c7818e26420b9c34b0735031e061893512ee297c20b8bd1135227043aa81731385030e4bb8935054207bc061899104c2077c4db86b5018e09ec59984eb174e1e8c35b84b111a214741e083bd0a5614dc20c84150da6193c2fe843f0072185213dc2a104f61a0c3428b9284f71ad43d186b709620f047088a3883bf24d45a0893503de09844db80c7018624ec48488610eee35f420c89c3155602ac1fc89b71292028c1be83ed138209ec0ef880284f725244e7804902b1077e38e881b14520f5c1ec822103be1d0c3a282d905be061435e85bb0afe22944ca872304cf17ec348426185422d04334813b15563a4c6df40c783de24244d08935018624ec3bb8d7d0542031c13080f1137909864a48261112a219c27a89a916661d82130c77d1811031e4d0837d04a20fb409089dd0ad1030e0618aab1681030e133866906da0a84050879f07820ef420c82611666222c54f82550bfa2f5c06180bd018e1b4c32785390a7614dc195827b14221cbc39a85910b2909ee35984d9096a0d22130c77705421e7c1de841907f20f0404f80a104ce19a4328836d121226a45b087ab1872253406e8261129209ec16682c715622e4a163cd7d06fa26442a989c30e3a179c37f85fb05f60b1c4e0815913c21cdc2e089210b2e281a163c239136e1a4c309888d117e137c4d088d508be01f456786b284f702841b682cb017a09ec5c985fb05f60c8213dc3250da5099e1b682a112522ccc1de8419082a36e4325864d0bf61b4a10fc87f13ae1ec20f8c697066907be49a803312ed07b60c58187066906f60ff8d2c800f06f40198e97006606f40a48a7303e2221c0f7894100da028c0c08b13000e07b414e82a1015211b43a7821e83e300cc0de8b33054213cc2368e97165107be01983bb12ed06f6019896e83632094215835282eb105c6cb414586fa07c2019c1450eba00cc4c9414580662642094c4190252270a081c37d076500ce0198239037a11b40818bf10292251453281b114e635f4412818102f2151c2b3827b01c600e44c288fb13423a74745888b084225244908c830a56036471583f9082e) (ReplayFast.packedGroup 6 0xb8c45686a2895b1c6464341559316055404f876a830334240bf4065830203540c1401d851a1cec12688a3101a20643fa8b6d003a019224dc6930d5a126c370412599ea0494719867b12a5126e1af8128856f0adc2344063910a018a244c75d1211121e6088908841f1a745c0417189a605c412383350fba34b46c7820e84df09bc094447794f204a2235cc5b02510d764dc866d126d0cce37383330dbd0a2e32d86c509a6135c268886b13d228a413b846b0b121d1c3a0828b0de21bcc38c867f0c6a0b241ae8cd088d7196c36284d309ae13442e085c5090e17bc12388f908ed118e208879a806f09c4317803711e510f60ac897684bb09740944421802e003400a843a8833369c5258e9d08e60e8a20bc5fd087d100e09b8931135510063878d6e87bb2dcc67a40718492198c1af84d300e10f564c984d30a4e36e410585c10e72153c1ea880512b60ab427c84df176a26e432f8447146a165c2d0892307ba275c27a80e3080608646b28400880713e424181d2880308642a78b6502f201440368485003221045148e011afa277c5ce43dd8b42248c2a7886d10862aec3cb84850256086474d8e7687ab2b1c1e2c759118e12b44e243c3901a31aa1dcc5e90f3a108a1d7c0f70b82137c3848557055e04dc453837b003e033c2038c3110e2283c1ca850518b218443f4820d10b62364306857684cb099409442ab95160aaa1c6ce811af10dd61dd890486bb170c759428787060ffc55b414f8be20a1c6cd413b82760a840a743598d06191a1a4c66d06da1b8c13282d700622d72167c2cf02510cfe10480f1119e32ac0b3433785a60f14189c3d10916160c09f42d3813e08540fc896a85971d7449142c78bd2111c226862c856f20d405d427d8d321a84164425b84b6177a13bc5bf1a09096e2bd85dc846f166428042358a02138c27086c283a727045c1893683370f74304417f82fa246c0bf41978e0613ac27784ed14f618ac3178d9908b212446dc867305460d245f24135901a223c5f140c186c22b0202ac01113222854008c011046d004e6f889a08023004c0088159026a1d7402a8191022216cc10c81cb030a09dc03b87811d221d5409489c3126a26a44da824506be0d040608d7d07da0df438e819711be236c41187ff10b60f6c1898cf505b21a4c34e86bd046a26da060c72715a22d44060833f06e9065e088821903960f3c5f783f918661bac03c80370ba906461c58165121101561568055014e0e2c0b9cd47121101562d98e9104ee086408880330396262c35d817900da026c25980550a461c0450d41358eba2d244a4401180222d244a04011802616cc00881351ae6359a09ac38b120a371c6ea8977032e2b844bd8b6100922b5c0ae852480230e2c2d98129088204d4008810909de147c0b9890512ee065c0ae804912f505ce08485b309de35cc28f41359256371c4bb856d009e278c4c0897280230e2c0948135110e00444828977032e25ec02489e2802304a400886930d3a25cc47b8976802304a44bb80a30ada013c3a98011146e26fc4b9897b12ba1374128871d06fa30b209ac44108b225cc32f8135111a27a40c8828102e63a444b786fd146e25da0b9c0a3071637540b982a112ee1b14509419188b225cc08d85b31a8a25dc0cb8d770cd625ec5a7896e826b197c34e83ae8057000c4a04013871a004c3ae802b16962522015c01303a604a40158021143616cc4a48dad023a13b4567862713f903262ad8908805700ac31284d3129202fc48489b706be0924038c69d16f6309a015c5b30056252201fc52303221492015c2c7056d004e1c6875503a616cc094838b007e1d740158a1b0e021c9c010872512fe148c30281d1039e09dc1098b05043610b41658aef092a16e42a2800900261184236807104fa0324043c29f059900ae2d9875d00aa00ac19b8e4d0dd2021c6cc819b115e13b43978cf6819324d42ed8908810f16cc19b86e9159e148c1ae8017087901562d984b1097223442928277032100ae12d875d0b661adc02a85230a4a13ac277849504ee08640e5802b0136027c06080bd034e2b44461402b8432072c12d88eb00562bbc0bc40558e5e16cc302845f03a2073c0048213160a0bc40d3403f871a1d74084811b11160e343aa81d30252015401f85b3136e35f401080870dd217e400b84ed194a36d40fd8a0d078900fe08d811101c60e2c3aa83ed136e270c09a80210bf2134c50d869305a624d401f895907fe1d7c14d80c885a709141af877b0731032638e86691446032435e88b10dbd04d632889b70cca196449a829b04b20b4a02ac22302221d5409a8d7d0cbe273c404885b13b6200c514881b13ce0944301869d00aa0ebc235844b06fa0fb4051838b11f6270c484822109a61b9c1af803f0b3a256209ac2510c06088c08880e301461c9c50d869309a6197c1dc88031016202443587bf13b6216c02a83af08d61b9c36f8445089617f4506836106b223ec4e189091352156c09a43b984a20e545b586f90c26224445a86e706be0ece0538958871b2d241c68940875f094430d438d800625da1c2c71d0191074e0ac81d2856f047429184ef17aa27f20e9c9e312ed0646275849481a31cac28b406b8d860adc03587c907aa03440e9819086f3103c1f341e7840a101c0f3435389de13ac0aa41e7826615c42e281e68697)) (q (ReplayFast.packedGroup 6 0x524169412589a6121402f81570af635f41838bb9181e04920aac01b108619842aa844709a6121402f847d11ae21fc40883c702aa1b24360808305522dbc2e8817a8107028c0f180831a5905561e3801b108619842aa844709a6121446b88b3102209340518d7519ea09dc34a869b056a1b1c2038608824b17043ca40d382ae0dd446380d302261a744d585671326134c70781d302231b143c840d382ae0dd408980c58a4e264c0278e0f07aa24da014c029018a1d7402580290ace06ec27c839f1372013c3a640c587760c7a039c06f00ca1d22014c0290eba00a402584f907761bba014c9791372231c1cf8979009613e43a686c508da1c1c4c9898911fe055c2aa84d3068226ac621897505a624dc095860112b60a340398a47078e0dec1fe89fb0a6232cc3e587eb1006217c43e88b110261bc42f78d0311b200a42118277080e02b40924073851a1b1432c811306be33d445885890b7614f453d839a809737c402581b0809f39544c9404b9be20724156839f0146285c0278603009625e446380c512f215b403982191ac204442cb8183025626c426e84eb135617042a7878502f50316025839f142e37c42b681c9055a25e4463804f0c060cdc051838b02ae0b2c0628d7d0dea055429384eb0a7e18044ad83c701a60eb4401415592f2262447f8663049a180c051856d135639542e0854f0a4a034c081895b01c630d40be8183025626c426e852d10e221ac507885b10fa236410140c58596285c6f8856d03920e7c0258979118e262447f804f0cc6028c06289ab068206bc29281550af6256a0aac603074a2db4071895f118a13b427781a502aa0b9c412817c8a4b153c1d8c803101620245148353910a216c10141af89a6198c12682ad0d3a0fcc0d7820e818b012c50b8df10ada07241568979118e134c0278603066e198c2758d790a7e334c0a389450ce204ac31f864312b603141f98352818b0dec1e38603014615fc062842f07f2277c1d881151022386c4e68bc0835f153c2e084d3117a22cc45d880d111e2214322817b0bba1be40d7839686a70d4c107404f9be215b4027875d142e37c42b6804f118e0e7c4dc8b67068211b44d584eb19a628cc4ba8147109a0f442c68cf700310f161468055057a1fb44e68376809f25e4027897286a72cfc1bb431393160fa200ec3c7003907266f881b10392012c4bc41c98eba24dc51b856d118e0f144d58c4301620e340a3831283632d2c52340c5904a0b9c0d840738222149408882191ac2060c28f8a57006201cc04f80c5017a0d4c0e48ad115dd0e361c68cd2840f044416540238402079410380b300451aa610680b302d911ae010846a80ab0fcc02a82ca8663058c7338ba0810b0d7c1228084865f35f41268adc85970b2c49041e583ca1b8419783310c111a9e5cc860f0dcd1a8e63f82e910ae0f941b883228d1b0dc421746858bea00841cd839d0e0a036453d415d8eae05743998bb485a715042a184f105a60f4233fc5f516ce0d0c1ac8b268cf3156c3dd816c8c8b184c735865f125915ee61a857a881313042df8df70811042e08585f088f7091423d45c99852337223dc20907e611ea271c8110979007632b801c85570aac16a40eb89c603ac281426d84de1394317412380ce259a089c12306ea044c091875d08ee242c52580188227048c1ce81131519048e2e4812304da0e6a2e4c6451be2172433c875d0b1626e233cc58b12e517261ce81071c16285c2698a4d05970b2c488412382ae0e74322812308ee37cc2e442c788a20b1a11acc2b0c362c7430b869b09fe17b411a40f588a203d458e4651966a32ac6d546458c8a11dc08f8ae68c8b1d741cd8a2f107112d6104890319562272258c46110822b921a4c8c712f104a625884b50a3900de01b812885fb0d24094418f831e04a2008c2fd0021015617e80548c6f23cc09442eb85fa0baa31ac81702510226044812880ff01fc094462b8c8a04a203cc2fd00f1047e08f812880eb01d4094436786ce04a2313cb550251070e0e181288c4b23f40944431886204a2035c06b0251043e08781288c432844094461d943a04a230cc9170251185647881288c1b22dc094441b883604a22e6c5cd025117fe55e81288be32cec09445d597b604a215cc2fd0571171e30c8128801f0bf400745c39a4e04a22dccd43025116b617e8cc88b2b2f2c094458b952a04a2026c04d0251161e17e8bfe8b07250c094457f95da04a22bdc965025115de5cf81288ae30bf45d1455d979a04a229ccaad025114ce55781288a5729f4094408f811e04a2046c08d02510c6e18d8128862f0c5c0944315862a04a21b4c36902510bb617681288a2f0bf435c45118d5204a2282c6a70251025604a812885d30ba4094436d86da04a213cc2fd04f109d617e827481370bf404d42f785fa0bda17ac2fd05e914064f6812886530ca40944327864e04a204bc0970251024e049812889fb1abc09444f58d6204a2191c32302510cae195812889cb1ab4094426384c604a212ac255025109b6136812884e309c4094437186e204a2073c0e7172913661fc876313bd01ae2ff8bd6804f03dc37987190a0a3164013806a89732ddc32544b39cca377a19ec0a5042a2f7219dc56106750b9e1738128867713ac68d8a03125e10e20f2c33b067a18220f1c1e503c50c86190812885c7) (q (ReplayFast.packedGroup 6 0x1a0c1a14529818a2702290c095021a0742231ca59106d10fe047809513be175400c81990ed510860cc801887db0df41bd89610eee256a17fc7370e46140217bc51b1c450bd61ff81d285b727444488d54801b00342108017002a10fc327427d9afa0fb452341ed8b5a15c4324418b8926029417b846283130a9417a418189f226a4343856102920604290405387fe1c74401880b1012206c4ed82871b4a0e1c0f682db0312061c0c585e30c361a8417f86bf04fa014c3cc431d89260674007876b07d2086c17b831d0395131612880fd16420fcc541427d82960cd413e8c8e80571d7401544bb811e0732240c9cd13ae2ae41ca4315839a0c541f14435884a25da218c20715011096015897886b3199c1ac80c287770ba403a819d07d10ea62a98b96873f1b1411488df11b6206442c854b13e90dd6514886b014604dc2e0855106ea14b435e8cf286eb21ac4f381370b820abc1d4853086a310c43d243198ab60184126866101de08242b78b2f0ca21ee43e085a3111e22046158e331a590a5638e837d0ab6018412680a3072a200c405880914521efc424877f133a2ee40b4823b0ee60b0429482950bda27aa13cc55f1aee346c071844116a508ce10486508073148442e86050a7100ae01c802a822f08cc1e840398072045c4b6422f845e1eda0fcc54103f20f4212fca5b0c35002e07b89d700161e22115c1f70f6e28a418c41f78ab201846488b0c8347066430641238e0a1f5c1f340d5812e0caa01cc0391282000c4bc403983460dd4089839d01c6048c1cd822b12e600e452c85fd14a208b449581f70cc2259c2ac8061182a111c44a884910ce1204551846109ba193c3828351073e1ca42124039807209e444380d5173508ae1ce839b0072068c1154123873a068c1cd8039024625cc115c25f110e03640f7897882470e741cd8239045629641dd8a9102460dd2115c375045624ac08985870d3a2c944b343bb8232041c44341a39426068c4b38113077610d459e8972886b1a74596888d112227a445a8b4f1a822f3a1ddc6c50226358c4b9869d0f22134c54841a383461c5425d8670834724ac54881a30226259c1dd84f91c1e120c21a8972897724ac0d186c512ce19644bc89e3136625bc21acb5b0735068e4b383750226161c362865908da2544115828d0a5e10d44b787eb0fde27a451489fb116a119c0958cf50de2068c25d8542804703bc01142cb8ab62d0a0d4c1a9098902660d48098838f071c16541cd839a0b2a0e7c1cf0595072e0e582ca8427084c165408f811e0b2a04ac0950595022e04582ca821b0434165411b82360b2a08cc1190595086e10d82ca84330864165456d8b660b2a080c1010595042608482ca820f041c1654097812e0b2a2a6c5b1059514962da82ca833b067416541c183820b2a0e2c1c5059506560ca82ca837f06fc165419983320b2a212c73908490f4639c83d08a331ce436a44ef8e721b4a1cfc751073d13863aa839e83a70fc40e941ad86f606b21e2c6f70c590ebe1e483ae87730f1c1e2428b8e0e0a2a1d5c70707710ea61d583a8899f1014267433f86da189a069c00901a500de27280368277155c19f4007800e04ea0c7c36d031d007e2a6801e89570974351408587e6021223bc6670cfd083e330820e829f1c1c0a7423789c208da233c70f1415106e2ab88ce84cf1cac13340c7878e031a200c1130c2904e6388813887f7156432e41dd822607721ebc033100d058e3918162877f044c20d421182260842115cad312ed058e352822a800f001c0b185271b71034e08280d286cf16bc31a429d83aa0a745c4426381f203a436141718eaa37b41cf409f904a15843fd8bdc808b16842aa857501fa0fcc1af824501460df408188031016202440d8a29193222143fe885b08ce08841fd8c67010a1a5c0b840438086011429888e6811b027c1b3808d04c60caa1d6c29905250dae255841c83b7076c527426785da099a008c0ef01ee00441654349948e25646a389d8868b36d4165421188ee08420e8c1d105950cde6128665142d0bc6178819e842f053427585910b26038428c8216863f285c4c843078b560b2a16ec5a90595045661a811515950b4e1528648856b0ffc2b9422385ba0b7c36141e9877a0efc15281e883db17ac34c861283a70f5c6d282db03d906ee22186c283630dac21740af815e19ea014c0290eb225e43a98028835f028c385893e82ff0d9c131832082fb10043f5414184c6043a08ec11d059504963ac839e81a705040bf40c58eb200a2025c447072e29a440586f710ce2a8a014c04b09f200a41a2875d0776291a014c39f0692012c0148125018a24dc7078992818b034c4bc80c502f9034e0698a4704a21a743628d75132504961cf8979131223fc1a4804b0052034c52380a3024a06bc2f486530d8a06c438a8e811326013c2aa84d3088e1e444ba86930d2a1a6c0dd805100da121400c88411086088c51489d7111e09dc22d81c98dba1b0a0ddc36d0066072413181bb059907261b680330032095429981bb898e0c8a0d8c567009d06be4bc81a587aa05f64d585671705049649b898911fe0d241cf804b0052034c52389930036226c092895b03660552092c349073e012c01480d3148e23fc4c489371326006c4218661088e1554269847d08c2235c459887f12f2028c092804f0ace) (ReplayFast.packedGroup 6 0x36e2a985e90b5a1b146f183b5111a22444f48a29116a2d341e986391b1209dc552846509a2135c15440c180ca264204dc4bd17720eb2038ce0710020342029c053086a231c2a980c10cc20d7c12480530b5a10d434e8071018a026c269820f116222f445988b514521fd44478845099a036c485895b00c21dcc15f8281077a2ebc1fc8aab1afa2fbc055875f181e2ee45b740718182014c21a80c5013612242a983cb00e1030621a8053118e10d4060805316b204343ae83f0821b014c6f88a170b5a03045ac8053086a154c269810d17061d741ea89ab0ace242c0338a59027904362a9869d022216b2060c053086a231c02980c1148e16b421a8553021a036c49b899312b6134c3b8866b0542384c1eb84b916d104362d68053086a03040628a4700ca154c128869d074a0dec06d88ff131224dc4c9890b1bea134c2ad8771170619ac2af89ab0b820dd409b82af0f6e200c43e888d14a6101420383951202184c07d80e5122503060298435118e291c04d80db0aa616b42698771086a014c03282510d3a26244d1893707aa111c2b48d750aaa225444886c90d8221244338885116a11f411b80c10219036e21a875d00a5026e50b805280cb154c32f80031325014e21a89c102b2014c1af8065132214c42a9869d09a61b9c45e87830136291c09a895907360e745a5811d11722424064822d00c2082406d41358136291c2a9853100a6092434e835f00ca2d2c2ee409b8aa61a744c884d30a62014c1af85ad0dce22cc44788bd101a22d445882ad0cea092403289c109f201544c38e6b06ee0b6c2e185e70de21bdc4ac819101c606042e0854f16bd014e03289c1086a02fc0ac899109a616b41d9870b126a01944e084f90a6223ec4c285530d3a291c128805506f61dc40b589090136014c6be87270716186c3098c2b088a112c2f386f10dee17b410182c90b82153c1c8859b086e098c09a81388723153c2d685c10aa60944385869d03ca05ec43e888110d60b6c1d3852c840723ec4c280e3072e200c4058809141a28a4442885b040626a21c5c3b306f616b43858935132214c447d8985111a225c44a88911452203444288b5072e038c16482038a9e080a029c5531322134c2d6877107660dec128893500ca14c447d89850e3a014c08183ff01c603e407482c9089e079446f859b0b46208c1a642c989f210d44d48687010d07962278a4302f505ae2a984d30b5a1dc41bd82510e161a74024855b07220b6c2de88031016202444088b511b2279c3df89db01820ccc041861b0c26173c22585ed02d61da204dc065138215b421a80a7126a242410c8431040e072c0e8898b0c0a1aec0bc852300da1c04718809a80cb26844c884350aa627040328e0f02b101964e0843502b226844c8855300ca0e2c3f0806708dd01964d089910aaa134c2d683b30bfa154c2238531130a10d434e8a4703ca09442b4837b121235d444a8891098a086435e86c90d8221244338885116a11f424282370182118402880650996149c086c46916de20ec2e28c5f0591019649a8065030604342c884170536193a2fec5ad086a27042a9869d132226845968891116a35040ac45c393a22bda2dac2610b590d3e1a784ee89131224485413d827a0e72172c0c5151907964d0855702ae291c09088fb130a16b4024855304a21a741d980a70b6a200c405880913ce28a43df886713b6216c3f486130d52079417286f10b9d118e0018936855320ec41f82c905521c642e284228827050c44543f188c60e721a6c3f104460a1a14cc9a10a8e1544343851e85271c2c533416b869a04bc149816b0531100e36587ac82eb0a040ba43bf85920e3a1d1c11d074628bc1df425b837e0f8a0cfc11b111505f61b8857f06d206540cf8575038d056e2e18b588123059c09780910eda1aa426b825b0175035e485899300c2156c2a98b6d0da2202c09b884913561dcc2308150818f0dec1e68661049a17a414680f501ae031c0ad8403082613ac2af817c81af17a44088815111e1dfc42c80d71cd503d614685e906f619841268b6d178e200c40489e913b61cec36c8e6a819f155c32985e916d6202c40480cf10ce276c4a787e9185603d43d481268bbb24244c883cb131d021e2b0885d11c20cf40c18a5f010e20922eac2130a8504660838119092116d652383b302e604845b545b391c2217416b45b1818a0eca2d7c9c109c210d210ece39126901ce019821d00e516b621a85ab89c204944e042ab954e0aaa2d4cacf08e9164e3ba85d08347068c2484591821a04044454589892a32f22c3cb6f106a02ec19940ff888e15544348897046e02ec4f7804b01fe08d22bac09511150cae1958323011e02542638bf48ae7353430b45718aa617a449986128adf0b1c28444e7926a291c2ba8990825304a465e44bb82260844484413590ea04d443641f79a5e33d2073c55700c207dc15980e709cd0c560ca831483b713040ed40d589ea03521fdc19d097607344ef831b86360f8a0ddc55701ee028c45888b31452275c3c48277183e14241fd82410375007e07b801e83c7016416240ad815a078c48f401f803e326a29cc60d038a14e22acc21903a205e40e3830715dd154e72789b68a9b153404b81d08a971dac0ca80a88a87086c0544541864e0c8c01a80988a1f143c4724531936e197c4c8452f8c8e))))) (q (q (q (ReplayFast.packedGroup 6 0x154c0338990815f014c185818109f200042a98d530037014c25d8a47003603f40c085a109f200045598909138210d42a980af0c4a35f4081880b10ce2c644c840af80a612ec523818109f200044c2895911f6076200dc4f900a612ec5238181000223ec4c28553015e006c4c840af830213e40008553121216b421a89c100a612ec52380ed136a19843128d7d014623ec4c288431166235c60780af0b32167c4c88555088e134c24282bb00be07da057c9c11212014c2d684f9086a12ec5238181000203b44da86251afa028c46b8c0f177221fc42185530cc223ec4c88555088e134c2ef80af090903b648484f9086a08640c0800100a612ec5598a47138223ec4c2855303c225643128d7d06fa19840f585990b3e05d44e6888f09860e5407684fe82eb028c0c085ad0fda235c5dc8c0f02ea10bc1fc8aab015702ac1f5417580a6154c1aa857f02ea35420f5c18109f200042a989090b5a10d44e081e112b2198402986251afa1c7425d8a47014623ec4c289910aaa111c269801b108621fc46b848514ee177c5dc805f0cf507860c084f90002261447d80530976291c0ecc99102ab06042d685530036055444d81b2836f16d40c041a58b5a19d40db8db9034907262a986610b5a184c44888b5111a028c51488bf06fe0e0436186c1106105ae18a857e8177025c0b540b98aa6090c2d689ef0ed21b0c05d86c1095a1e3c36f80b9071d06961a7864a80eb1c0427680748253014c28e81290c0a0ca20cfc08f155506060f9843482e307442a6816b97da10fa0adc109023600620a1c113017d033e084819e80972eec023c1f90a79008e2ad805d041a30640f04001886a087400085ad086a014c2a9836d0046044c52380470cd6000c47f89891346242c1f68557009203dc4c9806507aa111c2698067019e121423e805108d20b5c16a883b04720a041508827009612044ad84e307e9033e07b884b0286210a023c0230002154c01589a312162cc40298113148e242c07b85ad0092155c4c488ff0d8a154c329843506da264c22384d30f22013c34d8695019e256c08880471afa28f4722858304362d5a023c557014616b42a9837d02b6303c5dc804682230174106816a819f134c2a985ad0d8a1e4434980f70aae014c1d2837b019e04441958239034904d67228a890b0607ac2a1410d95be235a011c5ad086a014c1b680010aa6261447d89a10766029c4e089090aae008c4c884470cbe019c3f08a4702e603dc1bd83af135204d42cb85990b3e056c0b88d7d021a08e402581a507ea1b040c0410d81aa17fc08641a58aa6197c029804b1aea0fd434a8181905e17420b8c4d30e16303c11485631a5e174c02e816b82da301c242415b81ee237c46b8143901a275c44786111b4104d62d68553075e03dc269865f088e155c38580531632313442f886910ca218c02e89e71452079c423885b11021a9c23e86d7056d03fe0ce83e68047268400089090aae029c1d988fb130a16b402985530ca61b14011844709a6019c3c887e10d2a291c0b980f706f6033c2e8882f02220fd41a48427101a03fa088c5ad07fe04d2067c5530b5a1b1426987910d2a1a6c22386530bd2155c3858509189a217c434805d13d228a40f389c9008f09dc19a40238b5a1b140298435000224241d989a111f626141b68553008e008c0ad8a468047168407882090ca6155c1e4837b019e144c1218022808f16b436289090aae014c4e080a7076623ec4c285530fc2291c0b980f706f60ebc06789a90472094c12180d5008e35f42ff8e95021b01f40ce84f111da25542e583fb043610ac048c0a905ce0f8a011c5a10122308c28487e9083e0b1c45189e90f06206445880228123194c2f4885f10d2219443189e90f06216c44089c90121011e2d686c50aa6194c2f4870b0e3a08a402388d711b6167c3ef88590789011e2d686c50aa6194c2f4870b0e3a08a446b88db13ae1f7c42c856e800310d410e8013008e16b421a80530422291c0008003034900062a9831f088e011c08680530422291c2d689850766270429884d300021684591886510c6211c42d888108fa319c0bd8d8f0bbe176423481d90b0d000626985ad086a14c40298553088e0db410c842f07f2050c6be80010e3a26a4265844f022223740288d36828708640e189df081e1644047833f06d60742000c05306da086421783f909a616b429888fb130a154c2238211148e028c6be814300a212144208843103628a44eb888f181e158c26084ad1772116c0b58001048608d20b5c45b0b5a1c74029855307c2253c58e82530d85050e10c808d0b2205e42ac81430ae9044610c81830b22023614d8532808f004c18f846d0aa619542f485ad086a04340298211148e028c223811109a61b143c88d1d0d361a5402384330eba16c4027856712ea02342d08b2310be218c4f488811392319c12385d8811b16b4362855309a61e44349805306da08445238219085e0fe409a8d7d13be023c0468577003104d62a985e9088e028c32a85ad0d8a134c68e8433008e1e4434a869b0e3a12cc114828f11ae275c4478389046e0722088c553063e111c32a85e9086a014c1b6810d0422291c1d989c10cde134c08880fd0b422c8c626886500a2276c500411180660db410c842f05560144037848513be21046be8a2902e1043618f85550025) (ReplayFast.packedGroup 6 0xc7c0218c79097a27d426084ad015e0a1409780cc814b1984401888d16da04b46c180e30e0211042d4409b8b5a06041fe83ff055a1c743ae87370dfe19d44c88b75070a156c03084b080cf02d402983a2801b0194710815500ca02d402980750182029434985ad0302050c0248a4700ce003400188fa80cf16b41ff837d0302154c587875f11be135c406881912020a42006c05300ca02d403a85ad07fe05540c0814300920304052851109ea1a4c523837d0aa606bc18f84d3001a200c420887d111a22c448083330136237c40c8066813716b40c084d30dbe1b0437383330ab600040298c0f098205d430785a501661274713400d8302134c2ad85ad07fe1c74029855313ce206c5148c79097a27d45dc8563045213042568281025e16ec35e800d114a061464482271802026c2f180f3022103060298143148e154c32f80c0814b16b40c0806502aa014c05a8143009201d438e83cf0ada055c000875d0e6e256449a87010e4a39b450c836d012e03544d482ff064e095405282d9019e0c7c29883d10532148c0e784d3088206145108c890a8a207c2308c5080eb15b46be8727005625541dd8621019e0fec0ce842b0636073a033c4bd044a1672032c1550002060402985ad0aa6031c4d188ff1382100452380a300ca01d449b8661049a03940338571111a224445a8d41154a036c2a8828a80cf019c4c940e58aa6014c0638001134610044e08a4702aa028c0328075126e093433085ad0302012447f89930ab601842698067015e263c1aa835b02fe337438e837d01ca157c27582791ae2012c33b846105de1dcc0ff82051082212c421842f103628a4406888f07f2344411f84c1019903962a98661030216b44d581e502f60fe444483570779019e0c084d302aa031c4e080530002268c2008a470146019403a893700c2156c2a9824d0cc216b402488ff0d261a6c34a80e519ba1c741be80671356157c27582790096118425086d91c662912033c18109a6028c2d685530b8205ec52288890db2019a072ca3d02d615746b840758b5a060400089a300ea072466e8993009e1b1438e855b09a638bc1c640658aa6014c0638001134610044e08a4711fe06042d6819500ca24dc330824d01ca15c44468891116a2a942eb828a81cb154c02980c70002268c20089c1148e06540328937049a19842cb80a302aa16b40c0804911fe0e940ab89930ab6018426980af131e0d541ad817f19ba1c741be827913562e9414a815b01ca03cc0a584dd0dee148c73584411961052e0c085530f1a052c3b485ed157e08fa0bfca3d02fd019605185ad030200044d1807519ba01944c9871d09a60724362804f143e32ba0cac5970aa6014c0638001134610044e08a4702aa16b40c0804902ae1a4c25186950b4a1c6c2df857d032a24dc0b58cdd06fa0eac1be8553049a198405185ad030223fc00089a3074a264c2ad806109a609e44d582950f1a039407981bd184e0b041ad83630db2389413f8c9311ad06f62a985ad0fd61fcc4f588490c0e12120b5ca3d02d506562a985ad0002268c03a8cdd06fa0eac33582a106dd05fe217821b03d105d60c080530bbe0ccc373820d0c1e0104477416b817602540e8816b02b60ba4193408f811e140209ac40d026905c612189ef0ede1792063c15502ae060402985ad0aa605d40638143148e256c4e089371bea05c403a8cdd143226ac2af84eb073d01d6029836d017615dc0ad80750426086c21580a905ce050421083e280eb014c1b6857700ea10bc0e38d71082206641ef817f092105c64e089370b5a06040298143148e2e0c33589930a8e157c70989ab0416170450c837502b635f443e81bd02e1057e2bf8326818f05540ba80530aa6256c4e08113148e031c2a980531382044c523824d0cc216b40c0895b0796065438e83ff143226ac2af84eb02be200c420888d17be012c2308773132506564ad80531382044c523837b03020f2c47f80010aa635f40ca817103fe084c10d809513be02a434982e707c6070467e840b132506560298113148e256c0ab818101c6035a0b8c053017606042d681710a9a071c6b88bed032a17ec2bf842f07f20abc50689aa812b084c10d857f13be02a4173825b064d01d602981cb03a2066404a8605115e01d4291415581da121c0aa80b483930a8433583d71c26192c32685fb09dd05d600089a282ab15b40298219040e07442908605159e148c3808350825b19841a540b58002004a057c5530cc206041b18b4700be22f4033c7f51715006e3f1814b00b60d8c2294001830213e400085530cc216b4029801b0226291c12680a3086a1d7447f898902aa155c07b83cd025a1134033837d072a200c405880914521efc43389db015d019e2a9818102aa155c27c80010cc2014c00d8113148e04b4228844d079a03dc2d6843500ce1d744c488ff074a09346be8baf15120a0409580b502ea17ac38c86951856072444b86fb14e105d61e6812711c60e545e3880b0d8e1efc61740b580ce060427c800100a6006c0898a4702aa0f3407b85570b5a10d43ae88ff074a154c330824d01461c6c2cc87e90f1221a43dc88d7016a26742044155886a0b9400d40ed8a52242a057cbb9181e08ec3f48c2b0669019e21a801b0eba014c00d8113148e060427c800111fe26244ad81551325006e00d8181015e)) (q (ReplayFast.packedGroup 6 0x16b42008a47001a06042a988fb138200e44848191010d00e62d68053086a1b140c088fb0aa6007432b8401148e093400686251afa1c741f7837d00ae26a42e08ca90756237c46b88db101a223c42c8397187a30ac0a780f90d36141a00dc435003600ae3ae843501da154c02985ad00061004523801d001a06041e688ff0632264a00dc55300a616b421a80030802291c00e824d055a028c006818111f600ac484857b1afa0fbc1be801b135219842e089910a9e00e41cb805b11ba221431e817a80b736e433a89a90b5a1c7421a818100a632a45f786bd07f219341528acb104a1a3201cc1810a9e00341d885ac805723ec001855300a616b42008a47003a00340c083cd010d0076053801d005606042d6846d009e157c275804b008e122c09f401d8b5a10d405381c91c71000e00080130006256c01589588007000c02d8a47086a007406280390eba00341e38553121603bc07a4039886a1d7421a80ed086a031401c8937135602c41c6853b02a100762a980030bd2016c52385ad001a060447d8065078e093432b80f503661b1407788a31136228404e801d0fea223c44284d315b6185c23c8d9080cb000c2d6843500020604029893506da06dc0328909132219bc1a08687135215842d987fb020a09540b0807f098e1e8c09440658aa6000c2d681b70ca61b140c088fb00b6291c0d7800d02ae08241e480ef007201d46be8991019201943db880310fa22c43198dd116d6367c4e38d41025e090c34a86c280eb003452380ef0b5a0fbc11488d3069100e62d68181001a15442e0856b026e08ba001c05b148e00e44ac800312b500e602d8a47086a01d401c875d086a03140068181121603bc06b403980b6291c03a83c70b5a06bc00680010302154c044890900720cbc6be88030e3a0ffc4f38a290c16113c3a2812b0d0e26a42dd83248073022448480750aa616b402d8a47035e2704330818111f609341e3800d007226a42e089910a9e023c514808d01c62db440583531011023e0068181100621f40d6408d8302153c02985ad1382134c2e085530cc223ec1268a29011a05ec43f8883011e223c42d87a30e6a30ac13386bd0e8e09dc36f86e5080e1a6c363408f90fe223c444880d00a6154c4aa86930c4213b4096408d9452279c0c084d300a616b439383670aa6198412683c7001a165c2d1859b12aa1a4c28880af0b5211046c1825f112a34bc44280828073014c393836709d6158405b813f0ff600e43d140898b5a016c52388fb00ea0f1c00681810aa6021e18c899080eb016c5238435011216b402d8a47001a01d46be83ff07de1c741bd8181126a27040478909010e26a42e08e0111be2374411888507b20c7c0f2854f035634b2043c0530b5a10d41b6818109d6158404387fb011a095403f817702de1e8c2c1853f027e07ec24583d0811f16b40c0805b148e06bc000800d00ea35f41ff83ef0e3a0dec10483c901de28644ec86871352200c40587a113ce206c51487bf063e151c25e8221050e3744113829c80eb016c523843500ea0226062802b12160f242d6800d030224dc3358d79135615ac1ba87b680eb10d4029800d030224d44e0836d03861c9c1b3807512121fec164841d0a4e0224567862100fa0bb418986bb0a81022621a80530c0a117c0a0833e80eb16b4029805b148e06bc4e0872706ce0604006815704120f240778075135215442e08137096a30c42cb84dd0b1101d6006805b148e03bc1e48181041216b40d789c111f6154c293831f0a62156c26980650f6e200c43e88b102ce05b41008dd116d6271c6cf812f00ba090c69786c30d2a1b7a032c1810b5a10d402984d3001a03bc1e48209126a0db447d89e700ca2cd433c88891106017440681e710b62dac35382390d2617fc3d1895480cb28a44f3818109a6156c00680ef079208242d6837b0aa6165c2d1859b12aa1a4c03287b90f7a1f044e6885b110224045b586df1a5a02e439f812f0c1501964f3818109a6156c00680ef079208242d6837b0aa60004029816702da08046e8812f00ba10dc35388bd101a05c45b5405b80a6100202bc5ad0aa613ac2b081491b2a14fc23085bb169a289c211401b806615840a480d317561e1a006c435001a26143ae8988801b014c0c085ad0aa60554032800d016a15b42008075148e01241be80a30eba23ec05386611566006c02d8de3130e223444b835b06c627a4514880d029e303c4808d1100ad016e2a985e90cc2028c1be85ad03021a4c39b87010112303c02d408991be235c406888f01120e5202dc5530d2a1a6c2d686c50cc21c740c08bb9084609dc719824718061b9402d80439bb222f200dc05300ca00343ae80b50802029c2a986610ada23ec52380a300ea0df42d6871d02aa060402483a502ae000402186930c421cbc2bc84ed17f6033c28f8acf0882360c4468897112228a440687f5116a303c5dc89011a22006c5a3876901f617b427485270929010e00680650eba029c15680b50ada1cdc37f8723034a014c032800d0eba02d42b687371cda025c05382ad00ea0f3c021408981c615ca033c08f1555010e33a804306e20da45ab40438e6e1c8c37f808905a60bfa006c06502aa003471083cb0b5a0604032800d00a602d403a871d0ada05542a9870b07fe0e0c3c58067148e026c34984f50a2202944f3881b1452) (ReplayFast.packedGroup 6 0x59c74a83bb012a007c2c8817d006e068a00fc1ad1d2a26442cb8a4712b2268447d8909003e0acc11c85388187077406a40b3839607440c2807715f502ae0988498814b10ec153409f89e60602048c1cf00421cdc0b381f7095e0bdc1ce4081862e058a03fc0210e6e00040b38053060a12bc22e82f7032a00c4216857f028e05e2039c0b3024d00f61fc80ab13bd00a639684f1010208540a385cb034207f200bc21b0426277c0484005863a06741bc4001807a00a44e0843d0b5e270400b8991014a001401082251b7203fc06084d31352153c52380a302ce25dc2e080731afa1c7403f859700021e8c52281e500a61af41fc8a51013d01fe4e0802101fe030439b40739382005c01080ff018200f4206818105f21cdc2858114802f27040398017087901ce0e0803c80bf13844bb40178b5e26444e08a47000a13e402a8959004201fc060805f126a005c4d487370b2e05ec444880d06ed005e00289c1148e0f1c27c8055007a158427580171afa0ad4401837680bf27044bb80c10236291c1bd8991130a23ec002816d02d605840d580d700e619dc4d4805f0b82153c6be871d07fe38040f288df11ba168c411888509aa074a03fc9c1148e26442698959130a001401085a7018626a403f8935066e0d7c0698b870dcd034e1af83c7048a153c2e088b1117a22ec4f3886b14521fd444281390106078c15e407f9b72124c4bb8155069e01fa061c227138102964e080ff01a5027e34881890c9d02762b6843080e700f40828561178a0cf408b405f82ce05b40528021007a056c39b80570b4e145421c80d700e60bc200bc4eb013d00164e08167039e06dc0028017030100962b681ac800b25dc4e081cf038600f427c84e1035a056408d85970b4e027447d898512b224d44c887a306f60cdc4da84d30cee030c6be871d07fe1e2c0f289a90d0e158402382b508c2200c42083ef06f6059c3988c17072608e4012823d01d2014c0028c0108821f9c143847f103e204c02f40c39382073c0b381b704061e9404fc167144902760b380bf148d01fe0b6803d02ce191c3248bbd1b720a7c04f406380fe027463a405f81462bcc02f82b1033500f60318425007a05040b38e130e2a04943238343041e124c3418207025604b201ec063018600f2084c665131d030e212814102ce384c2978714807b018c0a08167029604240a580c3007a0504212816702b6384c38a87a50c8e0d0c249868b0259042670982a681a70304084406b8502391a00bc4ed0f4a034c15181af00d6005a031c063074a13e44e08021090e08041d9897703f626445238165023a004402a82450c7504760e781ad0076046c2cb80ef0465046e010856d0e6d0426010820102fe0812006c4eb02120534715800d01c1016e02d811b007d042624782dd0212085c01f40ff89da0602031c0630b5d02fe0e781b7044207da031c9c112ee05644e0890912b20724010816701fe02fc19b83cb06be264408e82390bba309c5068b870fe6018c4d4411d817e2644030855b0796089c4d485c10742038c08e83a904121de2113c021044903fe4e0890912b2072401084f902ce05cc52380551322004409b816d01fe08e41cc880306ea28344d44137948e242401084f9126a139c19b824506be23d45c385dc81ff156c010816d02d6030411289a906ea04dc1578a190f6e18cc1fc80ff1af908960b38a0c8393070c11381c90449089e0b381cf036e070c0298221044b05cc5238977121200ec49a8991035a01842cb856d041203bc33c4221839e008408587370872146c29540bd817a0c8210ec24519d907360ce81cc8423059c5998a60841f059c3258647054a1a2c27740018a1e0002105cc1d0001081e1ac8000840b2e84000416382c60002101c4ab000105760ae80008217042c0004201866200020fdc685000107e623b800083ef09b400041f584e200020f7c61d000107ae13280008007000c1ae41e98b7200020f3c2fd000107862ca800083b3126c00041cf89ca00020e4c26f0001070e2e680008383106400041bd859e000201bc037000106de31580008367000c17141af84ba0002061c0c3000106b62358000831f063c00041ab9d2600020d2ccf70001065e13d8000832b18dc000418183de00020bfc19700010086010800082ef2aa40004131826200020bacc1b000105c65d9800082df1c34000416d8cd200020b5c3390001059e2fa800082c329fc000415b959200020aac4a5000105464f88000829f2d74000414b964e00020a1cbb7000105063338000827f2f0c000412d91ca0002095c50d000104a630c800081f3243c00040f58f860002079c61f000103b6239800081cb2bac00040db86ca000206bcd99000103562f8800081a7171c00040cd93e60002064c4bf0001031e6d38000818336b4000402d805a000205cccb5000102de2c58000816b1ba400040b3800617ca058c4a7000102be59e8000814b2b34000409d8a0a000204dc6a50001025e3118000811f0964000408d84d60002044c2730001021e22b800080ff13f400040758d560002032c4550001016e22c800080af18a400040538c5e000201cc631000100ae2fc8000803b17dc000401b8cda0002009c269000100360fa83d0800f001c00040038c06000621a8001130a1d744c480018002004c21a802b0036000c00e82ad00a6))) (q (q (ReplayFast.packedGroup 6 0x254092402d804600040048a470032079c0b88461118e00546fa890b132624dc3b98c071525006600c802d084a0022016c00902821c540b3839b073a031c0168089023200d200cc009028200040b384250e2a006400fce590c8e0d0c246868301f100660048425003e05044638715024a001c523800102ce0064485846313260124122835f0bb6042423086930686123407c40198012109400f8141118e000438a84830a4e151c0928007148e0e9400a803d19ba0df438e890b08c6264c02480f70cca01840298239035e07d41ca8019101201ac108405389a6018433280f70146002409f814b08821a4c088848507ee2104425884306b628a43c189d7133a05a422d82e0807b00240a0871502ce10342ae8a890a6e0d0a00fc01f001205040b380c7073600b40098089014900d621d8342805b041c1ce401f80121094011801f118d008e00481410002059c38a81751cb20d0c0fc848d040e023422e401f8012109409280010012291c00f80151bea242c4c980f70aae008c0b8893708c2176a011c95b001210940a0800100460234016816f027e052c14f8305010e145c2ea849301560742011c009084a0f544d58993131223fc0008a47014605040b3814f0472023c5b580191006202c27989e714520e144338885010635f43f481990e0a054c38b8bed03da125c1f183f9130600f200fc01512160024000842503ce050c293817108c2291c07b892711fe26244ad8937132619943b980231082212c144878301cd005600089a2801300240fd89c0801f0e6c1ce810701d900267318977148e003c0538015048a270400089a1130a23ec1af801f00b235f413e837d001203f42d081031322200c40588090aaa206c43387fd0b022dc407585030a12021437b844904460c3c18683db0d2e01ec0c3875b09520a0c3d34009802a003c4e0801f00b209f46be80a706be291c122802100020864270871d132219942698037060e0024080859105462fec57184f6801327045238001002a003c053824506be007c02c8d7d04fa0864270871d1322199426980370a4a0c1c74a87350b2e0ab400483f9155607944d48149175605e40348076801308644e0800f00b2005405382ad0002059c17c842f001201e40d381c7060a00d4029403786fa008439b86930dce22c445e881b101a1ffc6c980b2803f00044d089090aae291c00780a7055a0644090801513820d7c12280211322087408487ed0d2638f43c44015938210f44bb89c1039e003c00081ad00be15ec00a8acb030202841b8801f091a024c2804015835a003c10c8e950a4a00540f0803680bf291c00780a7055a00044d08909032230840008909148e04844e081ad1d2a00044d085570b2e003c0538991002a1994269806103c2036c2208d3a80b300840008167128a10340914037839e00040b3807f00a6132c22e8e230d1d00560d68525060e073c01b80010012005422e818101b6037406f80d9078228240e386410101010e2068344801f003c7314031833a0ae41cd402f881e06c200fc5850351003e4e0805f138200844ac80011342059c00781c1015e024448489350aae0f2c1af89910992134c332806116fa007c6be8a19135237ec076802f0d26030437384f1056a22c2017c0210e6e014c292844105ee12140cb82b51081007e4bb8091003e03040ce82ea803f264400089a1038224242ab89550b2e149400f89a909be05ec4378292803f00840b38dfb01ea28940cb889f00a5003e4ac870b000226844c288fb148e0dec00f8991001e35f413e83ff0e3a00bc0ab8031126a0f1c5748665100601144f3881b145227d41ec8e0103b500c60b6800f1afa1c744ac83ff003e09f44c88a4706f600044e0870b1342261401b80c10af200c44d484df0b82380467288df11ae208c3ef8287070e0b7c039403189e20602017c01f001e09f46be8991148e256438580011342059c48481730242286427d88031016279c3df8849070a0b2c0b68934801f00044d089910aaa007c4ac8a4706f627044bb870b130a01f40078935048a0f1c1af8665005e168407e83f3178e1e240da8b910fda21fc46b86f3058a29dc02c402f932225dc00789350cca0d7c52383c7048a134c00089a10aaa1c2c010821900ea1cdc2cb8e950a4a1074021859100ee00bc4d484df0b8205ec6998a35111211c46ec402f8062036c017809a806300c404dc2190302060c29a817880ef117413a80da8087008417980d11c0e058c1f28429038a1af406586e500a2010a03ac07501820c1c03b4037804200dc39b400f804200040b3816d01361cdc060800f0356039405c81770316297a04dc735006d01f64c8801f0002291c4e0897712b2268447d890902e6048404a807d126a091434482b2812b0fcc2b2407d82da01f474a809b006d01f601080010e6e00140604077804202d439b807d0d2606740e681cb00ee038c5b583e910120b643fe8310803f000452389c112ee25640e781c3035a24d42cb8991003e35f41ff871d03ca26a404a83ff0e3a07941bd83c70f1626842aa898511f624240908061056619445fb824b047a051200fc001148e25644e081c3126a0f1c4c88977035a165c4d0801f16fa242404f89a9043e05ea04fc1cf012b01fc0d781f5013e222a01bc00102ce058425780f8803f00044e081c3126a25dc0d681cf0042) (ReplayFast.packedGroup 6 0x164c0dd400b800a1d7448580050eba005c2698015148e012400689a30016159409d83ef0b91002e0008005148e00543ae89a301ee005c1a089ab131223fc00680490cb2134c00d8937003a33740058d410ebe22f41fc8783122a0132005c00100c203dc2ad86590016167c24f81df193e1422005c0010d26028c36280f70e3a08ac2ad84d30042194452281ff001619dc02684150852019a010c00106fa03dc05185970b32345c0d981ff0baa17bc5fc8b0d065a0d8c3dc80fb139a0e246bd8394803b00043ae8baf081a010c05d834717a2018c0af401b803604d41b681eb07ae054409485d505f6160c0cf8320801b00040248005148e1d7432c86c5134603dc00682090b422df433e8afd0cf224dc1aa805103d60b5a006c001000a291c07b875d12b60dec4c488ff0092156c32c84d30682028c006893700c21c7c14682b3101e092c11e8133025e1da43b787c7105606341fa8bc9171a200c4e8820d05120eda006c001037a00343498cdd07fe1d7a005c0010ab61b14719800b116633d200ac00108da001400a801999a613ac2af8d79008e012c2c680f2802f285c00240158eba013a006c00100360db40f5801703d210bc16b84c7017a277a002c0050075001e49b894b043a264a002cd3d0002001c27c826111f6261452389910cb20d0426989a9000a003400a8033014e2514339824506be35f413e871d008a086401b87351d2a007400c4015800226144c88555001a00444eb881d139a1f3426986590d8a23ec383895906f6008400a80fd0b420fcc1cb80eb0a12140c5b887e9049e090422186f7148a0d343b686c30b8a1f1434b840303260c0c0dc401180021964421887f1166235c008402180020d7c4da828d0dca2dcc15e40158002055c4c884d30cb21b1447d80230b2e005446e88db110a216c2ef8d9d0dca16dc2e283610cf5005600080230a4a107474a8935043226441a089a9004200546be802f0a32058c17985910a960dcc5d8808b08261aea011c001126a08644c8834113521b1401087370d2603046a084f1116228a400a8d7d033a00a44768a5f0b76136c217400d800226441a089a909a61b142aa84f90e0e11b40e781ad0b2e00340198625029219cc6be80190e3a1c0c3f88a44801b000427c802501fa06b40e7899109a619643628555130a23ec4ac800d055a19cc00c85e708ce228c44d88a113d2203440c87d513ae221445887e91a0626d41fe80ac803303e42578056801b00040d681cf126a0db40f58195064612dc263818f059a01b404c400580021b1400389910aaa291c130802109f224240908049001a025400280a7004608741228737152e1fb2002c0011322001c523890904c213e40908049001a025432c86c50aaa261447d8959000a165c74a867703760064168810c800b00044ac82611322001c523890909f20484024800d012a13241a089a900421cdc34980c11a8213c445882b5000a35f2006c0011322134c32c86c511f613e40d68597004a08245be813b083619f433c887d00ba279c51483b300021c1c099800c804b00040d681cf1d2a149400e80f90ce60db40f581ef060a0652008c0010e0e1b1413b84d31a82010437285b70d3e1a5c1b08549066a091c0eb8d2c801b133c307400793420004008846d001a00044e0802100220e944848a4713220ecc1e682ad068204744d4868709ce06942b68006801b365412b4007819e0004275846d00b600fc4578065001a053471580070b1e0382008c9a1000209840088a47004a11b4416899112b224d41a083b913521a1c0d685610095009600086c511f626144c889a112b219641a084d3004a0dec4d48687013a00ac6be83ff0e3a00543af88df11b61a7c34b882310b60bd41b086e4805700c408287fb035600ac03887a2805715840108737016a00ac68d837300de025c545403180021584236804b150100960008021039e00941b3836d03d6065406483230132131c0c7401980021c1c362827709a6350437285b70d3e1a5c1b083bf0a91004613081730022291c48489911342256449a801908f6047200cc9a1026e0092008c00102e609840088a4711f6261448489911342256410483410d0e006402a80010cb2134c362837b041203bc2ad87071b7a07545c4880310162024099805d1452221442d8277138e2a942db81f0803300044c88341135206b41b681eb0b2e1e8c59a85ff03de21f46be851505690046000817304c200844c28909148e26444d089590cb2134c012811b06f60154008869301822a9445888bd13ce28a44068015073235f4127819d003100ae2b0833b1a3600ac14b80d7005202a200bc1eb0baa005c0df810e803f0004362801e801300043f0871f1afa030c00480c112aa3a546f4851902c60bcc08c839c805b02fc085811f0415008e00080a70cb6291c1e680c103b2010c45e827d078635f200fc28b06be1b9200cc4d907cd00566f680008013124c3968030800f1bfc00e84748003002421280090eba00242128009028200040b38715003e00240a080070e2a151c0ae8001022600644d185a11216264c078820909a62cd443f888313ae1424220813f00262d641af86650161001e00481410002059c38a801f001205040118715024a05740038a470032005448584630db6264a011c009118e00245238023005a005400c890b1326)) (q (ReplayFast.packedGroup 3 0xc14686c5121200241e58b7d134200b41af8b1b19e9002e000865b051a27044858113079601841af83dd0585001600180af16b1000e00280030249001e02780008007000c0628004800700144638003090e242a001c00b002e00540028a47000602546f74003800201242ad8005148e19641a0800d11fe26244d589a3000600444e6801d0036001c49b87eb0fde22d400f401b9c8a175400d401d948e337413e8c6a803710342178bd114bd00363ae8004800700042ad86590d8a028c47f89891346256c00880f706f627344eb8393072a1fa4168830104720914184824f048222c445e80030f06033401386810462) (q (ReplayFast.packedGroup 2 0x168433e80f108360d7c284888316b2110442d80130bc200e2004c009000500160008005074a0ecc70189911212000c00780b7001a2684362835f0cf90036001839b145e03b2005c1c10005001600285aa8013031c09e4005800a14a400280030eba0702002cdff000a07cc00086c500060c7c005875d0002) (ReplayFast.packedGroup 1 0x21a81f30b560004062800b000300040028003016e11b43ae8a171216262400386c50cb2134c2ad80110032275c6f8800915fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h56 h58 h60 h62 h89 h92 h94 h100 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R u1 Z6 1),(R u1 Z6 1)⟩,Z759,Z1568,Z2537⟩,⟨⟨Z265,Z3760,Z265,Z265⟩,Z917,Z1842,Z2722⟩,⟨⟨Z467,(R Z3936 u62 62),Z467,Z467⟩,Z1081,(R Z2138 u58 58),(R u121 Z2940 121)⟩,⟨⟨(R Z597 u92 92),Z4089,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u57 Z1245 57),Z2299,Z3337⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3594,(R u1 Z41 1),(R u1 Z41 1)⟩,Z809,Z1594,Z2574⟩,⟨⟨(R u71 Z321 71),Z3791,(R u71 Z321 71),(R u71 Z321 71)⟩,Z952,(R u37 Z1912 37),Z2772⟩,⟨⟨Z487,(R Z3977 u60 60),Z487,Z487⟩,(R Z1123 u94 94),(R Z2167 u122 122),(R u121 Z3132 121)⟩,⟨⟨Z641,(R Z4137 u60 60),Z641,Z641⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2342,Z3392⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3652,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z869,Z1712,Z2627⟩,⟨⟨(R u71 Z363 71),Z3835,(R u71 Z363 71),(R u71 Z363 71)⟩,Z994,(R u37 (R u7 Z1973 7) 37),(R u56 Z2808 56)⟩,⟨⟨Z522,(R Z4019 u32 32),Z522,Z522⟩,(R u71 Z1161 71),(R Z2220 u123 123),(R Z3232 u64 64)⟩,⟨⟨Z682,(R (R Z4165 u60 60) u62 62),Z682,Z682⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2388,Z3439⟩⟩,⟨⟨⟨Z161,Z3708,Z161,Z161⟩,Z901,Z1765,(R u56 Z2660 56)⟩,⟨⟨(R Z436 u89 89),Z3897,(R Z436 u89 89),(R Z436 u89 89)⟩,Z1041,(R u57 Z2070 57),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z558,(R Z4063 u62 62),Z558,Z558⟩,(R u56 Z1198 56),Z2253,(R u128 Z3309 128)⟩,⟨(R u7 Z722 7),Z1489,Z2472,Z3483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R u65 Z21 65),(R u65 Z21 65)⟩,Z771,(R Z1574 u32 32),Z2548⟩,⟨⟨(R Z269 u5 5),Z3764,(R Z269 u5 5),(R Z269 u5 5)⟩,Z922,(R u101 Z1890 101),(R u101 Z2736 101)⟩,⟨⟨Z473,(R Z3957 u60 60),Z473,Z473⟩,Z1094,(R Z2143 u58 58),(R u57 Z3011 57)⟩,⟨⟨Z605,(R Z4099 u62 62),Z605,Z605⟩,(R u57 Z1254 57),(R u101 Z2311 101),Z3352⟩⟩,⟨⟨⟨Z61,Z3601,Z61,Z61⟩,(R u1 Z827 1),(R u128 Z1641 128),(R Z2588 u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3806,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z966,(R u101 Z1932 101),Z2788⟩,⟨⟨Z492,Z3982,Z492,Z492⟩,(R Z1127 u94 94),Z2185,(R u121 Z3144 121)⟩,⟨⟨Z652,(R Z4144 u60 60),Z652,Z652⟩,Z1358,Z2362,Z3401⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3658,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z877,Z1727,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z368 71),Z3854,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1000,(R u101 (R u71 Z1999 71) 101),(R u56 Z2815 56)⟩,⟨⟨Z529,(R Z4031 u60 60),Z529,Z529⟩,(R u71 Z1169 71),Z2224,(R Z3236 u64 64)⟩,⟨Z700,Z1397,Z2401,Z3449⟩⟩,⟨⟨⟨Z178,Z3715,Z178,Z178⟩,Z905,Z1791,Z2677⟩,⟨⟨Z446,(R Z3909 u32 32),Z446,Z446⟩,Z1054,Z2086,(R u57 Z2919 57)⟩,⟨⟨Z570,(R Z4068 u32 32),Z570,Z570⟩,Z1210,Z2261,Z3319⟩,⟨(R u71 Z733 71),(R (R Z1498 u89 89) u94 94),(R u57 Z2490 57),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,(R u65 Z26 65),(R u65 Z26 65)⟩,Z785,Z1582,(R Z2562 u58 58)⟩,⟨⟨Z288,Z3778,Z288,Z288⟩,Z935,(R u101 Z1899 101),Z2748⟩,⟨⟨Z479,(R Z3965 u32 32),Z479,Z479⟩,Z1099,Z2150,(R u57 Z3015 57)⟩,⟨⟨(R Z623 u5 5),(R (R Z4111 u60 60) u100 100),(R Z623 u5 5),(R Z623 u5 5)⟩,(R Z1310 u58 58),(R u101 Z2320 101),Z3376⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3610,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z847 65),(R u37 (R u1 Z1666 1) 37),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z340 7),Z3826,(R u7 Z340 7),(R u7 Z340 7)⟩,Z973,(R u101 Z1937 101),Z2799⟩,⟨⟨Z497,Z3993,Z497,Z497⟩,(R u7 Z1137 7),Z2195,(R u128 Z3187 128)⟩,⟨⟨Z667,(R Z4151 u62 62),Z667,Z667⟩,Z1364,Z2373,Z3425⟩⟩,⟨⟨⟨Z141,Z3665,Z141,Z141⟩,Z882,Z1732,Z2647⟩,⟨⟨(R u1 Z398 1),Z3875,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1019,(R u56 Z2025 56),(R Z2853 u120 120)⟩,⟨⟨Z540,(R Z4035 u32 32),Z540,Z540⟩,(R u71 Z1175 71),Z2230,Z3252⟩,⟨(R Z704 u94 94),Z1449,Z2435,Z3455⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3721,(R Z189 u100 100),(R Z189 u100 100)⟩,Z909,Z1822,(R (R Z2696 u100 100) u120 120)⟩,⟨⟨Z453,(R Z3916 u100 100),Z453,Z453⟩,Z1064,(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨⟨Z576,(R Z4072 u32 32),Z576,Z576⟩,Z1222,(R Z2270 u100 100),Z3324⟩,⟨(R u71 Z742 71),Z1508,(R u57 Z2503 57),Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3579,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z796,Z1586,(R Z2566 u58 58)⟩,⟨⟨(R Z295 u69 69),Z3784,(R Z295 u69 69),(R Z295 u69 69)⟩,Z945,(R u37 Z1907 37),Z2760⟩,⟨⟨Z483,Z3969,Z483,Z483⟩,Z1109,Z2158,(R u57 Z3116 57)⟩,⟨⟨Z631,(R Z4127 u60 60),Z631,Z631⟩,(R Z1314 u58 58),Z2330,Z3385⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R u65 Z69 65),(R u65 Z69 65)⟩,Z864,(R u101 (R u65 Z1692 65) 101),Z2618⟩,⟨⟨(R u7 Z344 7),Z3830,(R u7 Z344 7),(R u7 Z344 7)⟩,Z986,(R u101 Z1941 101),(R Z2803 u120 120)⟩,⟨⟨Z509,(R Z4002 u32 32),Z509,Z509⟩,(R u7 Z1146 7),Z2211,Z3211⟩,⟨⟨Z677,(R Z4156 u62 62),Z677,Z677⟩,Z1384,Z2377,Z3433⟩⟩,⟨⟨⟨Z157,Z3675,Z157,Z157⟩,Z894,Z1758,(R u56 Z2653 56)⟩,⟨⟨(R u65 Z422 65),Z3883,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1023,Z2052,(R u56 Z2863 56)⟩,⟨⟨Z547,(R Z4047 u60 60),Z547,Z547⟩,(R u56 Z1186 56),Z2238,(R u128 Z3297 128)⟩,⟨(R u7 Z714 7),Z1470,(R Z2456 u64 64),Z3467⟩⟩,⟨⟨⟨Z259,Z3742,Z259,Z259⟩,Z913,Z1833,(R u37 Z2706 37)⟩,⟨⟨Z457,Z3928,Z457,Z457⟩,(R Z1073 u69 69),Z2117,(R u57 Z2927 57)⟩,⟨⟨(R Z593 u92 92),(R (R Z4077 u32 32) u62 62),(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1233 u120 120),Z2276,Z3330⟩,⟨(R u71 Z749 71),Z1553,(R u121 Z2523 121),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R u1 Z15 1),(R u1 Z15 1)⟩,Z762,Z1569,Z2541⟩,⟨⟨Z266,Z3761,Z266,Z266⟩,Z918,Z1843,(R u101 Z2729 101)⟩,⟨⟨Z469,Z3938,Z469,Z469⟩,Z1082,(R Z2140 u58 58),(R u121 Z2942 121)⟩,⟨⟨(R Z598 u92 92),Z4091,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u57 Z1248 57),(R u101 Z2304 101),Z3339⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R u1 Z42 1),(R u1 Z42 1)⟩,Z811,Z1595,Z2579⟩,⟨⟨(R u71 Z327 71),Z3792,(R u71 Z327 71),(R u71 Z327 71)⟩,Z958,(R u37 Z1913 37),(R Z2778 u62 62)⟩,⟨⟨Z488,(R Z3978 u62 62),Z488,Z488⟩,(R Z1124 u94 94),(R Z2168 u122 122),(R u121 Z3136 121)⟩,⟨⟨Z644,(R Z4138 u62 62),Z644,Z644⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2344,Z3393⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3653,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z873,Z1723,Z2630⟩,⟨⟨(R u71 Z365 71),Z3837,(R u71 Z365 71),(R u71 Z365 71)⟩,Z995,(R u37 (R u7 Z1974 7) 37),(R u56 Z2810 56)⟩,⟨⟨Z523,Z4021,Z523,Z523⟩,(R u71 Z1163 71),(R Z2221 u123 123),(R Z3233 u64 64)⟩,⟨⟨Z685,(R Z4166 u60 60),Z685,Z685⟩,(R (R Z1392 u92 92) u123 123),Z2389,Z3443⟩⟩,⟨⟨⟨Z162,Z3710,Z162,Z162⟩,Z902,Z1773,Z2663⟩,⟨⟨Z440,Z3898,Z440,Z440⟩,(R Z1044 u5 5),(R u57 Z2074 57),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z563,(R Z4065 u32 32),Z563,Z563⟩,(R u56 Z1201 56),Z2255,(R u128 (R Z3311 u120 120) 128)⟩,⟨(R u7 Z723 7),(R (R Z1494 u89 89) u94 94),(R u128 Z2478 128),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,(R u65 Z22 65),(R u65 Z22 65)⟩,Z773,(R Z1577 u32 32),Z2551⟩,⟨⟨Z284,Z3769,Z284,Z284⟩,Z924,(R u101 Z1891 101),(R u101 Z2740 101)⟩,⟨⟨Z476,(R Z3958 u62 62),Z476,Z476⟩,Z1095,Z2144,(R u57 Z3012 57)⟩,⟨⟨Z609,(R Z4100 u62 62),Z609,Z609⟩,Z1288,(R u101 Z2313 101),Z3353⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3602,(R u65 Z62 65),(R u65 Z62 65)⟩,Z833,(R u128 Z1642 128),(R Z2589 u122 122)⟩,⟨⟨Z334,Z3809,Z334,Z334⟩,Z969,(R u101 Z1933 101),Z2796⟩,⟨⟨Z493,(R Z3984 u32 32),Z493,Z493⟩,(R Z1128 u94 94),Z2191,(R u121 Z3149 121)⟩,⟨⟨Z656,(R Z4145 u62 62),Z656,Z656⟩,Z1359,Z2365,Z3405⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3660,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z878,Z1728,(R Z2644 u123 123)⟩,⟨⟨Z386,Z3861,Z386,Z386⟩,Z1012,(R u101 (R u71 Z2000 71) 101),Z2817⟩,⟨⟨Z531,(R Z4032 u62 62),Z531,Z531⟩,(R u71 Z1171 71),Z2225,Z3237⟩,⟨(R Z701 u94 94),Z1402,Z2421,Z3451⟩⟩,⟨⟨⟨Z179,Z3716,Z179,Z179⟩,Z906,(R Z1813 u100 100),Z2682⟩,⟨⟨Z447,(R Z3910 u32 32),Z447,Z447⟩,Z1056,(R u121 Z2093 121),(R u57 Z2920 57)⟩,⟨⟨Z571,(R Z4069 u32 32),Z571,Z571⟩,Z1213,Z2262,Z3321⟩,⟨(R u71 Z736 71),(R Z1499 u89 89),(R u57 Z2493 57),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3575,(R u65 Z31 65),(R u65 Z31 65)⟩,Z787,Z1583,(R Z2563 u58 58)⟩,⟨⟨Z289,Z3780,Z289,Z289⟩,Z940,(R u101 Z1901 101),Z2753⟩,⟨⟨Z480,Z3966,Z480,Z480⟩,Z1102,Z2152,(R u128 Z3095 128)⟩,⟨⟨(R Z625 u5 5),(R (R Z4112 u62 62) u100 100),(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1311 u58 58),(R u101 Z2322 101),Z3380⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z849 65),(R u37 (R u1 Z1672 1) 37),Z2594⟩,⟨⟨(R u7 Z341 7),Z3827,(R u7 Z341 7),(R u7 Z341 7)⟩,Z974,(R u101 Z1938 101),(R Z2800 u120 120)⟩,⟨⟨Z499,Z3994,Z499,Z499⟩,(R u7 Z1139 7),Z2198,Z3192⟩,⟨⟨Z671,Z4152,Z671,Z671⟩,Z1365,Z2374,Z3427⟩⟩,⟨⟨⟨Z154,Z3666,Z154,Z154⟩,Z884,Z1735,(R u56 Z2648 56)⟩,⟨⟨Z410,Z3880,Z410,Z410⟩,(R Z1020 u92 92),(R u56 Z2028 56),(R Z2856 u120 120)⟩,⟨⟨Z541,(R Z4038 u100 100),Z541,Z541⟩,Z1177,Z2232,(R u128 Z3291 128)⟩,⟨(R u7 Z707 7),Z1450,Z2439,Z3456⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3722,(R Z190 u100 100),(R Z190 u100 100)⟩,Z910,Z1824,(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z454,Z3920,Z454,Z454⟩,Z1067,(R u121 Z2106 121),(R u57 Z2924 57)⟩,⟨⟨Z579,(R Z4073 u32 32),Z579,Z579⟩,Z1225,(R Z2271 u100 100),Z3325⟩,⟨(R u71 Z745 71),Z1517,Z2511,Z3514⟩⟩⟩,⟨⟨⟨⟨Z35,Z3589,Z35,Z35⟩,Z798,Z1590,(R Z2567 u58 58)⟩,⟨⟨(R Z296 u69 69),Z3786,(R Z296 u69 69),(R Z296 u69 69)⟩,Z947,(R u37 Z1908 37),(R u56 Z2765 56)⟩,⟨⟨Z484,Z3970,Z484,Z484⟩,Z1112,Z2161,(R u57 Z3117 57)⟩,⟨⟨Z632,(R Z4128 u62 62),Z632,Z632⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2333,Z3386⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R u65 Z70 65),(R u65 Z70 65)⟩,Z865,(R u101 (R u65 Z1698 65) 101),Z2619⟩,⟨⟨Z360,Z3831,Z360,Z360⟩,Z987,Z1957,(R Z2805 u120 120)⟩,⟨⟨Z515,(R Z4014 u60 60),Z515,Z515⟩,(R u7 Z1148 7),Z2214,Z3225⟩,⟨⟨Z678,(R Z4159 u60 60),Z678,Z678⟩,(R (R Z1388 u89 89) u92 92),Z2382,Z3434⟩⟩,⟨⟨⟨Z158,Z3701,Z158,Z158⟩,Z895,(R Z1759 u100 100),(R u56 Z2654 56)⟩,⟨⟨(R u65 Z424 65),Z3884,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1025,(R (R Z2058 u100 100) u120 120),(R u56 Z2869 56)⟩,⟨⟨Z548,(R Z4048 u62 62),Z548,Z548⟩,(R u56 Z1189 56),Z2241,(R u128 Z3302 128)⟩,⟨(R u7 Z716 7),Z1472,(R Z2458 u64 64),Z3469⟩⟩,⟨⟨⟨Z261,Z3756,Z261,Z261⟩,Z914,Z1837,(R u37 Z2710 37)⟩,⟨⟨Z458,(R Z3933 u60 60),Z458,Z458⟩,(R Z1075 u69 69),Z2122,(R u57 Z2928 57)⟩,⟨⟨Z594,(R Z4078 u32 32),Z594,Z594⟩,(R u57 Z1239 57),(R u37 Z2278 37),Z3332⟩,⟨(R u71 Z751 71),Z1564,(R u121 Z2525 121),Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3564,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z765,Z1571,Z2545⟩,⟨⟨Z267,Z3762,Z267,Z267⟩,Z919,Z1844,(R u101 Z2732 101)⟩,⟨⟨Z470,(R Z3945 u32 32),Z470,Z470⟩,Z1087,(R Z2141 u58 58),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z599,(R Z4097 u60 60),Z599,Z599⟩,(R u57 Z1251 57),(R u101 Z2307 101),Z3341⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3598,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z814 1),Z1603,Z2580⟩,⟨⟨(R u71 Z330 71),Z3801,(R u71 Z330 71),(R u71 Z330 71)⟩,Z961,(R u37 Z1915 37),Z2784⟩,⟨⟨Z489,Z3979,Z489,Z489⟩,Z1125,(R Z2169 u122 122),(R u121 Z3137 121)⟩,⟨⟨(R Z647 u69 69),Z4139,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1341,(R Z2354 u62 62),Z3395⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3654,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z875,Z1724,Z2636⟩,⟨⟨(R u71 Z366 71),Z3840,(R u71 Z366 71),(R u71 Z366 71)⟩,Z996,(R u101 (R u71 Z1988 71) 101),(R u56 Z2811 56)⟩,⟨⟨Z525,Z4024,Z525,Z525⟩,(R u71 Z1165 71),(R Z2222 u123 123),(R Z3234 u64 64)⟩,⟨⟨Z687,(R Z4167 u62 62),Z687,Z687⟩,(R (R Z1393 u89 89) u123 123),Z2392,Z3445⟩⟩,⟨⟨⟨Z163,Z3712,Z163,Z163⟩,Z903,Z1787,(R u56 Z2666 56)⟩,⟨⟨Z443,Z3904,Z443,Z443⟩,(R Z1046 u5 5),(R u57 Z2076 57),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z568,(R Z4066 u32 32),Z568,Z568⟩,(R Z1203 u32 32),Z2256,(R u128 (R Z3314 u120 120) 128)⟩,⟨(R u7 Z725 7),(R (R Z1495 u89 89) u94 94),Z2483,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R u65 Z23 65),(R u65 Z23 65)⟩,Z776,Z1580,Z2557⟩,⟨⟨Z285,Z3775,Z285,Z285⟩,Z926,(R u101 Z1892 101),(R u101 Z2742 101)⟩,⟨⟨Z477,Z3959,Z477,Z477⟩,Z1097,Z2145,(R u57 Z3013 57)⟩,⟨⟨(R Z620 u5 5),Z4102,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1293,(R u101 Z2316 101),Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3603,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z840 65),(R u128 Z1652 128),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z338 7),Z3810,(R u7 Z338 7),(R u7 Z338 7)⟩,Z970,(R u101 Z1934 101),Z2797⟩,⟨⟨Z494,(R Z3987 u100 100),Z494,Z494⟩,Z1129,Z2193,(R u121 Z3150 121)⟩,⟨⟨Z664,Z4146,Z664,Z664⟩,Z1362,Z2367,Z3408⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3661,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z879,Z1729,(R Z2645 u123 123)⟩,⟨⟨Z387,Z3866,Z387,Z387⟩,(R Z1017 u92 92),Z2011,Z2824⟩,⟨⟨Z535,Z4033,Z535,Z535⟩,(R u71 Z1172 71),Z2227,(R u128 Z3246 128)⟩,⟨(R Z702 u94 94),Z1408,Z2432,Z3452⟩⟩,⟨⟨⟨Z181,Z3718,Z181,Z181⟩,Z907,(R Z1814 u100 100),Z2688⟩,⟨⟨Z450,Z3914,Z450,Z450⟩,Z1058,(R u121 Z2096 121),(R u57 Z2921 57)⟩,⟨⟨Z572,(R Z4070 u32 32),Z572,Z572⟩,Z1219,Z2265,Z3322⟩,⟨(R u71 Z739 71),Z1505,(R u57 Z2497 57),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3577,(R u65 Z32 65),(R u65 Z32 65)⟩,Z790,Z1584,Z2564⟩,⟨⟨Z290,Z3782,Z290,Z290⟩,Z943,(R u101 (R Z1904 u69 69) 101),(R u56 Z2754 56)⟩,⟨⟨Z481,Z3967,Z481,Z481⟩,Z1105,Z2154,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z628,Z4118,Z628,Z628⟩,(R Z1312 u58 58),Z2325,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z856 65),(R u37 (R u1 Z1677 1) 37),Z2615⟩,⟨⟨(R u7 Z342 7),Z3828,(R u7 Z342 7),(R u7 Z342 7)⟩,Z976,(R u101 Z1939 101),(R Z2801 u120 120)⟩,⟨⟨Z500,(R Z3996 u60 60),Z500,Z500⟩,(R u7 Z1143 7),Z2200,(R u128 Z3198 128)⟩,⟨⟨Z674,Z4153,Z674,Z674⟩,Z1366,Z2375,Z3430⟩⟩,⟨⟨⟨Z155,Z3670,Z155,Z155⟩,Z891,Z1755,Z2650⟩,⟨⟨(R u65 Z415 65),Z3881,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1021 u92 92),Z2029,(R Z2857 u120 120)⟩,⟨⟨Z545,Z4041,Z545,Z545⟩,Z1182,Z2234,(R u128 Z3294 128)⟩,⟨(R u7 Z710 7),Z1457,Z2444,Z3458⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3724,(R Z191 u100 100),(R Z191 u100 100)⟩,Z911,Z1825,(R (R Z2699 u100 100) u120 120)⟩,⟨⟨Z455,Z3921,Z455,Z455⟩,(R Z1070 u69 69),(R u121 Z2109 121),(R u57 Z2925 57)⟩,⟨⟨Z581,(R Z4074 u32 32),Z581,Z581⟩,(R Z1231 u120 120),(R Z2274 u100 100),Z3327⟩,⟨(R u71 Z746 71),(R (R Z1524 u32 32) u62 62),(R u121 Z2516 121),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,Z801,Z1591,Z2568⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3787,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z948,(R u37 Z1910 37),(R u56 Z2766 56)⟩,⟨⟨Z485,Z3972,Z485,Z485⟩,Z1118,(R Z2164 u122 122),(R u57 Z3118 57)⟩,⟨⟨Z635,(R Z4129 u62 62),Z635,Z635⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2336,Z3388⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R u65 Z71 65),(R u65 Z71 65)⟩,Z866,(R u101 (R u65 Z1703 65) 101),Z2624⟩,⟨⟨(R u71 Z361 71),Z3832,(R u71 Z361 71),(R u71 Z361 71)⟩,Z992,(R u37 (R u7 Z1962 7) 37),Z2806⟩,⟨⟨Z519,(R Z4015 u62 62),Z519,Z519⟩,(R u7 Z1149 7),(R Z2217 u123 123),Z3226⟩,⟨⟨Z679,(R Z4160 u62 62),Z679,Z679⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2383,Z3436⟩⟩,⟨⟨⟨Z159,Z3703,Z159,Z159⟩,Z897,(R Z1760 u100 100),Z2657⟩,⟨⟨(R u65 Z428 65),Z3885,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1028,Z2064,(R u56 Z2875 56)⟩,⟨⟨Z551,(R Z4050 u32 32),Z551,Z551⟩,Z1194,Z2250,(R u128 Z3303 128)⟩,⟨(R u7 Z719 7),Z1473,(R Z2460 u64 64),Z3472⟩⟩,⟨⟨⟨Z263,Z3758,Z263,Z263⟩,Z915,Z1839,(R u37 Z2712 37)⟩,⟨⟨Z459,(R Z3934 u60 60),Z459,Z459⟩,Z1076,Z2126,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z595 u92 92),(R Z4080 u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u57 Z1242 57),(R u37 Z2281 37),Z3333⟩,⟨Z754,Z1565,(R u121 Z2529 121),Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R u65 Z19 65),(R u65 Z19 65)⟩,Z769,Z1572,Z2547⟩,⟨⟨(R Z268 u5 5),Z3763,(R Z268 u5 5),(R Z268 u5 5)⟩,Z921,(R u37 (R Z1888 u5 5) 37),(R u101 Z2734 101)⟩,⟨⟨Z472,Z3952,Z472,Z472⟩,Z1091,(R Z2142 u58 58),(R u57 Z3010 57)⟩,⟨⟨Z602,(R Z4098 u60 60),Z602,Z602⟩,(R u57 Z1253 57),(R u101 Z2310 101),Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3599,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z823 1),Z1604,Z2586⟩,⟨⟨(R u71 Z331 71),Z3803,(R u71 Z331 71),(R u71 Z331 71)⟩,Z964,Z1931,Z2786⟩,⟨⟨Z490,Z3981,Z490,Z490⟩,(R Z1126 u94 94),Z2170,(R u121 Z3138 121)⟩,⟨⟨(R Z651 u69 69),Z4142,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1347,Z2361,Z3397⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3656,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z876,Z1726,(R Z2641 u123 123)⟩,⟨⟨(R u71 Z367 71),Z3841,(R u71 Z367 71),(R u71 Z367 71)⟩,Z999,(R u101 (R u71 Z1997 71) 101),(R u56 Z2813 56)⟩,⟨⟨Z526,Z4026,Z526,Z526⟩,(R u71 Z1167 71),Z2223,(R Z3235 u64 64)⟩,⟨(R Z699 u94 94),Z1396,Z2394,Z3446⟩⟩,⟨⟨⟨Z164,Z3713,Z164,Z164⟩,Z904,Z1788,Z2675⟩,⟨⟨Z444,Z3905,Z444,Z444⟩,Z1051,(R u57 Z2080 57),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z569,(R (R Z4067 u32 32) u100 100),Z569,Z569⟩,Z1209,Z2259,Z3318⟩,⟨Z728,(R (R Z1496 u89 89) u94 94),Z2488,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z779 u32 32),Z1581,Z2560⟩,⟨⟨Z287,Z3776,Z287,Z287⟩,Z932,(R u101 Z1898 101),(R u101 Z2745 101)⟩,⟨⟨Z478,Z3963,Z478,Z478⟩,Z1098,Z2148,(R u57 Z3014 57)⟩,⟨⟨(R Z621 u5 5),(R Z4108 u100 100),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1302,(R u101 Z2317 101),Z3372⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3604,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z843 65),(R (R Z1653 u92 92) u94 94),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z339 7),Z3823,(R u7 Z339 7),(R u7 Z339 7)⟩,Z971,(R u101 Z1936 101),Z2798⟩,⟨⟨Z496,Z3991,Z496,Z496⟩,(R u7 Z1135 7),Z2194,(R u128 Z3186 128)⟩,⟨⟨Z665,(R Z4150 u60 60),Z665,Z665⟩,Z1363,Z2372,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3663,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z881,Z1730,(R Z2646 u123 123)⟩,⟨⟨(R u1 Z392 1),Z3868,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1018 u92 92),Z2022,Z2845⟩,⟨⟨Z538,Z4034,Z538,Z538⟩,(R u71 Z1174 71),Z2228,(R u128 Z3247 128)⟩,⟨(R Z703 u94 94),Z1447,Z2433,Z3454⟩⟩,⟨⟨⟨Z184,Z3719,Z184,Z184⟩,Z908,Z1819,(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z452,(R Z3915 u100 100),Z452,Z452⟩,Z1060,(R u121 Z2100 121),(R u57 Z2922 57)⟩,⟨⟨Z574,(R Z4071 u32 32),Z574,Z574⟩,Z1220,Z2268,Z3323⟩,⟨(R u71 Z740 71),Z1506,(R u57 Z2499 57),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3578,(R u65 Z33 65),(R u65 Z33 65)⟩,Z795,Z1585,(R Z2565 u58 58)⟩,⟨⟨Z293,Z3783,Z293,Z293⟩,Z944,Z1905,(R u56 Z2757 56)⟩,⟨⟨Z482,(R Z3968 u100 100),Z482,Z482⟩,Z1108,Z2156,Z3105⟩,⟨⟨Z629,(R Z4126 u60 60),Z629,Z629⟩,(R Z1313 u58 58),Z2329,Z3384⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z859 u89 89),(R u37 (R u1 Z1678 1) 37),Z2616⟩,⟨⟨(R u7 Z343 7),Z3829,(R u7 Z343 7),(R u7 Z343 7)⟩,Z984,(R u101 Z1940 101),(R Z2802 u120 120)⟩,⟨⟨Z503,(R Z3997 u62 62),Z503,Z503⟩,(R u7 Z1145 7),Z2205,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z675,(R Z4155 u60 60),Z675,Z675⟩,Z1367,Z2376,Z3432⟩⟩,⟨⟨⟨Z156,Z3674,Z156,Z156⟩,Z892,Z1757,Z2651⟩,⟨⟨(R u65 Z418 65),Z3882,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1022 u92 92),(R u56 Z2031 56),(R u56 Z2862 56)⟩,⟨⟨Z546,Z4042,Z546,Z546⟩,Z1183,Z2236,(R u128 Z3296 128)⟩,⟨(R u7 Z713 7),Z1469,Z2446,Z3463⟩⟩,⟨⟨⟨Z247,Z3733,Z247,Z247⟩,Z912,Z1831,Z2700⟩,⟨⟨Z456,Z3924,Z456,Z456⟩,(R Z1072 u69 69),Z2112,(R u57 Z2926 57)⟩,⟨⟨Z583,(R (R Z4076 u32 32) u60 60),Z583,Z583⟩,(R Z1232 u120 120),(R Z2275 u100 100),Z3328⟩,⟨(R u71 Z748 71),(R (R Z1526 u32 32) u62 62),(R u121 Z2519 121),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3593,(R u1 Z38 1),(R u1 Z38 1)⟩,Z802,Z1592,Z2570⟩,⟨⟨(R u71 Z320 71),Z3789,(R u71 Z320 71),(R u71 Z320 71)⟩,Z950,(R u37 Z1911 37),(R u56 Z2769 56)⟩,⟨⟨Z486,Z3975,Z486,Z486⟩,Z1121,(R Z2166 u122 122),(R u57 Z3124 57)⟩,⟨⟨Z637,Z4132,Z637,Z637⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2340,Z3390⟩⟩,⟨⟨⟨Z87,Z3651,Z87,Z87⟩,Z868,(R u101 (R u65 Z1704 65) 101),Z2626⟩,⟨⟨(R u71 Z362 71),Z3833,(R u71 Z362 71),(R u71 Z362 71)⟩,Z993,(R u37 (R u7 Z1971 7) 37),(R u56 Z2807 56)⟩,⟨⟨Z520,Z4017,Z520,Z520⟩,(R u71 Z1158 71),(R Z2219 u123 123),Z3231⟩,⟨⟨Z680,Z4161,Z680,Z680⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2385,Z3437⟩⟩,⟨⟨⟨Z160,Z3707,Z160,Z160⟩,Z899,(R Z1761 u100 100),(R u56 Z2659 56)⟩,⟨⟨(R u65 Z431 65),Z3886,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1032,(R u57 Z2067 57),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z557,(R Z4062 u60 60),Z557,Z557⟩,(R u56 Z1195 56),Z2252,(R u128 Z3306 128)⟩,⟨(R u7 Z720 7),Z1487,(R Z2461 u64 64),Z3477⟩⟩,⟨⟨⟨Z264,Z3759,Z264,Z264⟩,Z916,Z1841,(R u37 Z2716 37)⟩,⟨⟨Z460,(R Z3935 u62 62),Z460,Z460⟩,Z1080,Z2135,(R u121 Z2939 121)⟩,⟨⟨(R Z596 u92 92),Z4088,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u57 Z1244 57),(R u37 Z2291 37),Z3335⟩,⟨Z758,Z1566,(R u121 Z2532 121),Z3534⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
