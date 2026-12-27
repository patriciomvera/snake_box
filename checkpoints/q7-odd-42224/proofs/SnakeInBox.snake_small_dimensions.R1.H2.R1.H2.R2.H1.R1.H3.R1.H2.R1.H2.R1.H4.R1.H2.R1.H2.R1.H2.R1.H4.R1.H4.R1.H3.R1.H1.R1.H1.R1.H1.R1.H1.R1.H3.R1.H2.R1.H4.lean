import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 128104447385737) (lf 136903761928345) (lf 3342667)) (node (lf 927837191354318982) (lf 103915996881045) (lf 13134568226422339960868) (lf 3539327)) (node (lf 84628054144109948558278664) (lf 869299194305052832) (lf 132507057823949) (lf 11274936360)) (node (lf 106113677893777) (lf 14832738445) (lf 3285391) (lf 16644571200))) (node (node (lf 78582687194285503361908741) (lf 11068532859376786243596) (lf 68725718605853) (lf 3539287)) (node (lf 1237139) (lf 4362510377) (lf 127558852591782) (lf 14228185172)) (node (lf 120407194837147) (lf 117111747322053) (lf 16175177937) (lf 100067638165556)) (node (lf 55528357437477) (lf 132505178546321) (lf 3211543) (lf 16644636744))) (node (node (lf 1368199) (lf 16040452263) (lf 139103053717661) (lf 3424615)) (node (lf 117108257235091) (lf 106115557138589) (lf 128108608430249) (lf 10201096216)) (node (lf 2214846487) (lf 44535120453701) (lf 8255266875) (lf 105565330604086)) (node (lf 99517145063557) (lf 121510599237829) (lf 3375413) (lf 138552693194836))) (node (node (lf 24740957921293) (lf 106114751733905) (lf 12986944728738332016672) (lf 3449251)) (node (lf 2080579607) (lf 4228341791) (lf 7449960491) (lf 105563585773596)) (node (lf 53330676293663) (lf 1794253) (lf 16980582625) (lf 123157785346106)) (node (lf 88859811084653856798556166) (lf 5973385241) (lf 3350935) (lf 88859811084653856798556166)))) (node (node (node (lf 1597573) (lf 1044931881915957384) (lf 6241869907) (lf 3342673)) (node (lf 9731940489) (lf 3691307031) (lf 127558718357668) (lf 11274616839)) (node (lf 720660063086346376) (lf 811075) (lf 132507057627309) (lf 126455112319016)) (node (lf 8265006124671624773776) (lf 909391) (lf 3514795) (lf 15033983072))) (node (node (lf 11074117765) (lf 8707709976289488486540) (lf 68725987057741) (lf 3375457)) (node (lf 29139004465171) (lf 1531963) (lf 57731273498665) (lf 1966087)) (node (lf 120407194820755) (lf 125908377247941) (lf 1007699) (lf 13087703092)) (node (lf 55528894341157) (lf 696403) (lf 3244315) (lf 15435874383))) (node (node (lf 40134926016521) (lf 26941055115281) (lf 9298167940976811278492) (lf 3211631)) (node (lf 86321931657349) (lf 103915996946589) (lf 136904835899593) (lf 13892780056)) (node (lf 6375596059) (lf 99135164195684672269221896) (lf 208915598884956) (lf 13893025846)) (node (lf 125905692565637) (lf 120960776315028) (lf 3506485) (lf 16644833376))) (node (node (lf 95118293082253) (lf 1499317) (lf 15101206689) (lf 3391869)) (node (lf 84022336846697872777953286) (lf 106115691405487) (lf 1941613) (lf 125354795368476)) (node (lf 53330676293661) (lf 1794243) (lf 16712081633) (lf 16644522042)) (node (lf 127005338443943) (lf 53332287332425) (lf 3178821) (lf 127005338443943)))) (node (node (node (lf 1597587) (lf 32438613270563) (lf 14832853147) (lf 3473749)) (node (lf 14027071633) (lf 105015642742935) (lf 61029942616163) (lf 12214255623)) (node (lf 972865490711134344) (lf 46734412161093) (lf 7449927727) (lf 98967589650476)) (node (lf 11208532131) (lf 1712209) (lf 3326217) (lf 1966275))) (node (node (lf 13221798021) (lf 3154468903) (lf 68725718556701) (lf 3514795)) (node (lf 46730922074117) (lf 105015911211163) (lf 136904835916005) (lf 16912539772)) (node (lf 15944730714125) (lf 8412670172895966150788) (lf 16712007896) (lf 116560312827956)) (node (lf 95119098552483) (lf 679955) (lf 3522847) (lf 2031823))) (node (node (lf 110511187370117) (lf 106114751783081) (lf 794719) (lf 3342703)) (node (lf 117108257235077) (lf 9298010295745849426076) (lf 136905372803241) (lf 126454038577176)) (node (lf 10805829783) (lf 8560262142083443769540) (lf 16980353213) (lf 16107618358)) (node (lf 8412490009117514285188) (lf 1540282755513466950) (lf 3506487) (lf 138553766936676))) (node (node (lf 918828892453732493) (lf 1532087) (lf 7181492323) (lf 3506557)) (node (lf 819742003734659206) (lf 105015911309487) (lf 68726792429645) (lf 138548935098396)) (node (lf 87045020344130017658339344) (lf 6241787981) (lf 138555110064352) (lf 109964048269376)) (node (lf 6715398561535624495238) (lf 123709622493385) (lf 3424585) (lf 6715398561535624495238)))) (node (node (node (lf 1409359877) (lf 129205167038635) (lf 53332555817045) (lf 3408215)) (node (lf 1543675923) (lf 3691421721) (lf 13208364209366475784230) (lf 12886007872)) (node (lf 32437673631771) (lf 55530236715013) (lf 1080995317913600174) (lf 123156845821996)) (node (lf 55528088969251) (lf 12396644407632502292496) (lf 3260687) (lf 16913031292))) (node (node (lf 319495) (lf 12819243183) (lf 121510733455517) (lf 3457381)) (node (lf 46732801122309) (lf 106115557187741) (lf 132506789404873) (lf 98966247473176)) (node (lf 6936696433977169445004) (lf 927851487757353094) (lf 8389615675) (lf 16107601972)) (node (lf 125906229436579) (lf 12544200349672429731860) (lf 3227943) (lf 125358553464916))) (node (node (lf 110512261177481) (lf 132503030833321) (lf 1843297) (lf 3424627)) (node (lf 117110136348821) (lf 4362592303) (lf 8855486620552901755048) (lf 92369446043676)) (node (lf 14966579351) (lf 8560262142083443753096) (lf 210014909087806) (lf 12482797626)) (node (lf 1368103) (lf 1540282755110715414) (lf 3440955) (lf 2031856))) (node (node (lf 1433745) (lf 1532051) (lf 13134568226422340206660) (lf 3408255)) (node (lf 2214797335) (lf 4362592289) (lf 13429720636300764741676) (lf 105564391079976)) (node (lf 123705863954585) (lf 15906513101) (lf 3187075) (lf 123158187999296)) (node (lf 2751782921) (lf 136903762026649) (lf 3195211) (lf 2751782921))))) (node (node (node (node (lf 1106053) (lf 792726454291169416) (lf 1117015867454554312) (lf 3457357)) (node (lf 2214731785) (lf 103366241058964) (lf 130307497435301) (lf 10200743943)) (node (lf 88520954929301) (lf 565315) (lf 132507057823917) (lf 13892911144)) (node (lf 106113677861009) (lf 663631) (lf 3326211) (lf 138551351017536))) (node (node (lf 10000343173) (lf 130304812916909) (lf 53332555767885) (lf 3359067)) (node (lf 1269907) (lf 4362510361) (lf 130857387475110) (lf 15033491552)) (node (lf 102814874558611) (lf 125908377215173) (lf 16175177905) (lf 102266661453876)) (node (lf 55528894308389) (lf 8855446076609906966728) (lf 3277079) (lf 138551887888456))) (node (node (lf 1630343) (lf 8781505959783715651750) (lf 139103053652125) (lf 3457383)) (node (lf 99516339626131) (lf 139101174472885) (lf 136905372803301) (lf 13087473688)) (node (lf 4228128799) (lf 57729796874309) (lf 2072701) (lf 12214362166)) (node (lf 125906229469349) (lf 121510599237781) (lf 3391797) (lf 125359358771296))) (node (node (lf 24740957888517) (lf 132504104607913) (lf 12986944727638820388896) (lf 3187075)) (node (lf 3691192343) (lf 4228309023) (lf 7181459499) (lf 13087506460)) (node (lf 53328528777241) (lf 1925325) (lf 16980582593) (lf 125356808634426)) (node (lf 100616656707747) (lf 6510288969) (lf 3408193) (lf 100616656707747)))) (node (node (node (lf 1204359) (lf 1044931881915941000) (lf 6241869851) (lf 3375445)) (node (lf 14026940557) (lf 1396149973036613654) (lf 129757741613220) (lf 11275395112)) (node (lf 7969714099905612644488) (lf 1614019) (lf 139104127590573) (lf 16107503656)) (node (lf 1335331) (lf 1712335) (lf 3522821) (lf 15435874371))) (node (node (lf 13221601413) (lf 8707709976289488437388) (lf 53332555702301) (lf 3408225)) (node (lf 46732801122323) (lf 1414197357364863018) (lf 57731273269289) (lf 1966215)) (node (lf 981886983952621714) (lf 125908377182341) (lf 811091) (lf 109963242962996)) (node (lf 55528357404677) (lf 6107603027) (lf 3277083) (lf 1966159))) (node (node (lf 79790579942186610048679940) (lf 35737416605713) (lf 9298167940976408625308) (lf 3244399)) (node (lf 99516339658901) (lf 139100905971885) (lf 136904835899561) (lf 116558433779736)) (node (lf 4228112407) (lf 99135754527523827993837576) (lf 1711436586065690716) (lf 116560447045686)) (node (lf 125906229436549) (lf 118761551593620) (lf 3522869) (lf 138553498501216))) (node (node (lf 95118293049477) (lf 1532085) (lf 6913040483) (lf 3416479)) (node (lf 87421443301523) (lf 106115691405471) (lf 68726792478821) (lf 126454307012636)) (node (lf 53328528744465) (lf 1925315) (lf 16712081601) (lf 138550948364346)) (node (lf 127005875314855) (lf 53332287332377) (lf 3227975) (lf 127005875314855)))) (node (node (node (lf 1597603) (lf 58827831877675) (lf 14967070875) (lf 3490133)) (node (lf 14027202705) (lf 104465886920854) (lf 61029942616135) (lf 12214919222)) (node (lf 972865490711117960) (lf 55530505183301) (lf 13503516619794991923246) (lf 100067101294636)) (node (lf 1351843) (lf 53331750395977) (lf 3162383) (lf 2031683))) (node (node (lf 7231862348606289805445) (lf 7449468971) (lf 68725718491165) (lf 3375461)) (node (lf 46732801155093) (lf 855787295844155546) (lf 128108608659657) (lf 85772107743256)) (node (lf 51129237069845) (lf 1630279) (lf 1024123) (lf 123157382692916)) (node (lf 99517145063587) (lf 1744981) (lf 3178785) (lf 16912449615))) (node (node (lf 110512261111941) (lf 132503030849705) (lf 6510338079) (lf 3482023)) (node (lf 117110136316053) (lf 1564735) (lf 132506789159081) (lf 16107372568)) (node (lf 12819112095) (lf 8560226109437932765320) (lf 139104060407996) (lf 16644489270)) (node (lf 8412526037914533249156) (lf 1540282755513466902) (lf 3522871) (lf 16108011622))) (node (node (lf 918828892453707908) (lf 1499299) (lf 6913024035) (lf 3539325)) (node (lf 1253401) (lf 105015911309471) (lf 68726792429613) (lf 98967321215016)) (node (lf 88521357631641) (lf 7315628109) (lf 138554573062336) (lf 12885549120)) (node (lf 8486322024707295297670) (lf 123709622493337) (lf 3457353) (lf 8486322024707295297670)))) (node (node (node (lf 1409392645) (lf 1053944579064422562) (lf 68725987057755) (lf 3424599)) (node (lf 1812111379) (lf 4362526761) (lf 130857454854342) (lf 1597575)) (node (lf 32437539397651) (lf 55530505150469) (lf 16175194349) (lf 125355869110316)) (node (lf 29140078338083) (lf 132505178579145) (lf 3326223) (lf 116561655005256))) (node (node (lf 581639) (lf 16040468655) (lf 123709890928845) (lf 3506533)) (node (lf 83418980732527781374738436) (lf 103916399665309) (lf 132506789404841) (lf 100065759117336)) (node (lf 8117288054694580748428) (lf 8486430125394151096454) (lf 1007723) (lf 16644472884)) (node (lf 99517413531813) (lf 12544182333624451366932) (lf 3457325) (lf 126458065109076))) (node (node (lf 110512261243017) (lf 106114751766673) (lf 12986944728738600517712) (lf 3506547)) (node (lf 117110136283269) (lf 4362592287) (lf 7449976939) (lf 98966515908636)) (node (lf 14966841503) (lf 12175328519692063703106) (lf 210014908956734) (lf 109963645616186)) (node (lf 56627600613411) (lf 1777753) (lf 3522875) (lf 16913399932))) (node (node (lf 1302663) (lf 1482805) (lf 13134568226422340206628) (lf 3441023)) (node (lf 1677910025) (lf 1441187619047604256) (lf 132507057873125) (lf 11274838056)) (node (lf 88521223381137) (lf 14832738501) (lf 3195139) (lf 125357211287616)) (node (lf 7046832169) (lf 136904298930377) (lf 3244363) (lf 7046832169))))) (node (node (node (node (lf 1204357) (lf 1044931881915957412) (lf 1117015867454455960) (lf 3178833)) (node (lf 5435957257) (lf 1499191) (lf 129757943210180) (lf 10201653272)) (node (lf 88520954929289) (lf 581699) (lf 139104396091597) (lf 116559507521576)) (node (lf 123705863905425) (lf 647239) (lf 3350935) (lf 13423370312))) (node (node (lf 11074084997) (lf 6936768500368374268044) (lf 68725987057749) (lf 3277149)) (node (lf 1220629) (lf 3557105689) (lf 1908841) (lf 15435874311)) (node (lf 120407060603027) (lf 117111478853765) (lf 8892402629997261095088) (lf 105565196386356)) (node (lf 55528088969221) (lf 8265082710607389065360) (lf 3490073) (lf 14228774996))) (node (node (lf 1122313) (lf 1450033) (lf 9298167940976811344076) (lf 3506535)) (node (lf 117108525670547) (lf 106115557073053) (lf 132506789388489) (lf 109961363914776)) (node (lf 6375612447) (lf 57730333745221) (lf 1711436586065690716) (lf 13087719478)) (node (lf 125905424130181) (lf 121510330671253) (lf 3424565) (lf 126458870415456))) (node (node (lf 42334217805837) (lf 132503030800529) (lf 15101305049) (lf 3219847)) (node (lf 3691175955) (lf 96111964126363120197550110) (lf 16040960235) (lf 116558702215196)) (node (lf 35736342732817) (lf 1794255) (lf 16980517089) (lf 126456320278586)) (node (lf 127004935774371) (lf 6510288921) (lf 3522881) (lf 127004935774371)))) (node (node (node (lf 1335431) (lf 1400875) (lf 6107586587) (lf 3391829)) (node (lf 14026940553) (lf 12819292327) (lf 1062977070777794724) (lf 12080021511)) (node (lf 972865490711134356) (lf 1630403) (lf 1957999) (lf 16644374568)) (node (lf 2886000675) (lf 1695943) (lf 3547567) (lf 15436636262))) (node (node (lf 11074183301) (lf 3288719399) (lf 68725987057693) (lf 3440993)) (node (lf 29139004497941) (lf 1414197357364863002) (lf 57731139051561) (lf 2031623)) (node (lf 1286173) (lf 7822338331541218279556) (lf 203417839222866) (lf 12080242740)) (node (lf 55528894275589) (lf 5704933395) (lf 3293467) (lf 1966287))) (node (node (lf 92918464454789) (lf 11215841098488869093392) (lf 6510338139) (lf 3285391)) (node (lf 117108525703317) (lf 139100905971869) (lf 128108474212521) (lf 123155503644696)) (node (lf 6375596055) (lf 99135754527527676485877768) (lf 208915598770268) (lf 123157516910646)) (node (lf 6641602578041397330052) (lf 120960574849172) (lf 3359031) (lf 16107995236))) (node (node (lf 112711552966797) (lf 1482915) (lf 7181475939) (lf 3441021)) (node (lf 100615582834835) (lf 106115691372719) (lf 59930565189677) (lf 16107405340)) (node (lf 53330676293657) (lf 1053962173398220994) (lf 16711950529) (lf 12885450816)) (node (lf 127005875298467) (lf 48933972287513) (lf 3375433) (lf 127005875298467)))) (node (node (node (lf 873787397950718084) (lf 58827831861283) (lf 122060556427418) (lf 3539285)) (node (lf 7674638256168252833928) (lf 4362526773) (lf 13208364209916567371846) (lf 12482723847)) (node (lf 1269787) (lf 42336097181701) (lf 132507192090855) (lf 105564659515436)) (node (lf 11476983971) (lf 53331750363153) (lf 3211535) (lf 2031811))) (node (node (lf 73735) (lf 7449600047) (lf 105180088500219139439820828) (lf 3391845)) (node (lf 29139004465157) (lf 106115557187765) (lf 128108608659625) (lf 92369177608216)) (node (lf 88521223397517) (lf 6912811079) (lf 8389615723) (lf 125356405981236)) (node (lf 125905424130211) (lf 46734814781461) (lf 3178789) (lf 16913129596))) (node (node (lf 92919001391241) (lf 132504104607919) (lf 778331) (lf 3359091)) (node (lf 99516339626117) (lf 4362592315) (lf 136904835670185) (lf 16644243480)) (node (lf 10671579287) (lf 8560262138234951729288) (lf 7449862207) (lf 138550679928886)) (node (lf 8412526040113556504708) (lf 1540279456575832086) (lf 3359035) (lf 16644882534))) (node (node (lf 9961593105864873607174) (lf 1499283) (lf 1876069) (lf 3359103)) (node (lf 18143619768341) (lf 864796144299262110) (lf 59930162339885) (lf 100066832859176)) (node (lf 106113677910173) (lf 100344827939109294114897932) (lf 136355549806784) (lf 13893107776)) (node (lf 1384489) (lf 136903762026697) (lf 3490121) (lf 1384489)))) (node (node (node (lf 4630683653) (lf 1417261) (lf 53332555816989) (lf 3473751)) (node (lf 1812127763) (lf 4362526745) (lf 130857454854310) (lf 13422878792)) (node (lf 50031738724379) (lf 55531042021381) (lf 132507192107185) (lf 16107536428)) (node (lf 55528894275619) (lf 132506252353737) (lf 3178773) (lf 123158724870216))) (node (node (lf 1122439) (lf 11745452199) (lf 123709890928797) (lf 3359079)) (node (lf 86321931657363) (lf 139100906021045) (lf 136904835915977) (lf 102264782405656)) (node (lf 8117414157133615939732) (lf 1035941177349128326) (lf 1007707) (lf 138550545711156)) (node (lf 95119098552453) (lf 12544200348022960848916) (lf 3522861) (lf 16107864148))) (node (node (lf 6198790635083801870468) (lf 132504104607917) (lf 12986944728738600517664) (lf 3539315)) (node (lf 7822230220957683957892) (lf 4228341815) (lf 7315742819) (lf 100066027552796)) (node (lf 1318945) (lf 1695949) (lf 210014103650366) (lf 12482895930)) (node (lf 56628540153895) (lf 6510288981) (lf 3211583) (lf 16913465468))) (node (node (lf 1433735) (lf 3557072917) (lf 13134550210374361710628) (lf 3473791)) (node (lf 2214797333) (lf 12953575601) (lf 132507057873069) (lf 13087604776)) (node (lf 106113677893785) (lf 15906480325) (lf 3227907) (lf 126456722931776)) (node (lf 92919941079177) (lf 123709622395033) (lf 3260747) (lf 92919941079177))))) (node (node (node (node (lf 1335429) (lf 1044928033423917192) (lf 1794139) (lf 3211601)) (node (lf 5436088337) (lf 4228309015) (lf 129757943210148) (lf 10470088732)) (node (lf 119307280507017) (lf 680003) (lf 139104396091565) (lf 123156577386536)) (node (lf 123708011454617) (lf 778319) (lf 3449251) (lf 14228676692))) (node (node (lf 13221568645) (lf 8707709976289488486564) (lf 53332555767837) (lf 3318163)) (node (lf 46730922074131) (lf 4362412057) (lf 57731273498697) (lf 15436144742)) (node (lf 120409073885339) (lf 125907571875973) (lf 1007715) (lf 12080144436)) (node (lf 29140078338053) (lf 8855446076609906966672) (lf 3195163) (lf 15034081376))) (node (node (lf 13745036271621) (lf 35737416622125) (lf 9298167940976811344028) (lf 3309933)) (node (lf 117110136283283) (lf 139101174472861) (lf 132506789388457) (lf 10201194520)) (node (lf 2080595991) (lf 99135754527527676485877828) (lf 208915598884972) (lf 109963377180726)) (node (lf 99517413499013) (lf 120960776315076) (lf 3473717) (lf 16107962464))) (node (node (lf 86321394720901) (lf 8855301943827497320592) (lf 15101304993) (lf 3375485)) (node (lf 3691241495) (lf 106115691405495) (lf 15906726059) (lf 123155772080156)) (node (lf 53328528777233) (lf 1925327) (lf 16980517057) (lf 16107651130)) (node (lf 100617059377319) (lf 5973286937) (lf 3547567) (lf 100617059377319)))) (node (node (node (lf 1335443) (lf 32438747504683) (lf 104576584825608357357961242) (lf 3424597)) (node (lf 11879587985) (lf 12282290327) (lf 1892455) (lf 12080701492)) (node (lf 972861642219094152) (lf 1613893) (lf 7449960551) (lf 138549740404776)) (node (lf 6644129827) (lf 1958095) (lf 3383707) (lf 1966147))) (node (node (lf 13221666949) (lf 7449485359) (lf 68725718556749) (lf 3490145)) (node (lf 46731190542357) (lf 1414197357163397146) (lf 132506789404901) (lf 2031751)) (node (lf 18143888236565) (lf 8412634141899923931268) (lf 16712016089) (lf 13893009460)) (node (lf 88255274378863047984037892) (lf 745555) (lf 3326235) (lf 2031695))) (node (node (lf 92919001325701) (lf 106114751783085) (lf 6510338139) (lf 3309935)) (node (lf 99516071190661) (lf 139100905906333) (lf 136905372803273) (lf 125354526933016)) (node (lf 86441664369572614550798358) (lf 110514274869385) (lf 16980484285) (lf 125356540198966)) (node (lf 8412526040113757855906) (lf 990910679573102740) (lf 3424567) (lf 16644866148))) (node (node (lf 918828891648401540) (lf 1482899) (lf 6778806307) (lf 3473789)) (node (lf 100615985504407) (lf 106115691372703) (lf 68726792478765) (lf 16644276252)) (node (lf 53330676293649) (lf 5436448837) (lf 16175079617) (lf 13087801408)) (node (lf 127005875364007) (lf 53332287234073) (lf 3408201) (lf 127005875364007)))) (node (node (node (lf 1089541) (lf 102816082665643) (lf 1810525) (lf 3359063)) (node (lf 1204243) (lf 3691421737) (lf 13208337187768711561254) (lf 12885426183)) (node (lf 17044376608787) (lf 55531042054213) (lf 132507192058031) (lf 116559775957036)) (node (lf 1351717) (lf 12396576851988690042896) (lf 3244303) (lf 16912449603))) (node (node (lf 188423) (lf 11879702695) (lf 123709890978005) (lf 3424613)) (node (lf 46732801187861) (lf 106115557187757) (lf 136905372803303) (lf 94568200896536)) (node (lf 121506572230797) (lf 98531217785703672605851654) (lf 8389615707) (lf 126455917625396)) (node (lf 99517413499043) (lf 12544200349672429731908) (lf 3211559) (lf 123159530176596))) (node (node (lf 110511187435657) (lf 106114751766697) (lf 778271) (lf 3391859)) (node (lf 117108525670533) (lf 4362592311) (lf 9150666052579048063176) (lf 138548666662936)) (node (lf 12819095707) (lf 8560262142083443769480) (lf 210014909087838) (lf 105565599039546)) (node (lf 8412526040113757855876) (lf 1540282755513368598) (lf 3391803) (lf 138553901154406))) (node (node (lf 1302673) (lf 1532067) (lf 59930162274341) (lf 3383707)) (node (lf 1677910037) (lf 1581121) (lf 68726792233005) (lf 102265856147496)) (node (lf 106113677910169) (lf 14027432133) (lf 3162371) (lf 116561118134336)) (node (lf 22542605918217) (lf 119311307448473) (lf 3162443) (lf 22542605918217)))) (node (node (node (lf 4630814725) (lf 11068532859376786292772) (lf 68725718605909) (lf 3490135)) (node (lf 10403111059) (lf 3691323417) (lf 1071984270166769830) (lf 1695879)) (node (lf 10404368998033204142098) (lf 97926681115943859833552900) (lf 16175177961) (lf 16644407340)) (node (lf 29140078370853) (lf 123709085524113) (lf 3227925) (lf 16107765832))) (node (node (lf 1237127) (lf 12819226791) (lf 121510330736797) (lf 3408231)) (node (lf 99516071190675) (lf 106115557138605) (lf 136904835915945) (lf 105563317338136)) (node (lf 8117414157133615890572) (lf 1646665) (lf 1007675) (lf 102266795671606)) (node (lf 125905692598437) (lf 12544200349672429617172) (lf 3309873) (lf 16644735060))) (node (node (lf 24740152582149) (lf 132503030833297) (lf 12986944728738600452128) (lf 3252619)) (node (lf 1237015) (lf 4228341807) (lf 7315742763) (lf 102265050841116)) (node (lf 53328528793629) (lf 1679555) (lf 16980582641) (lf 116560715481146)) (node (lf 88858040197222780681601030) (lf 5973385289) (lf 3277119) (lf 88858040197222780681601030))) (node (node (lf 1433759) (lf 169328347742228) (lf 13134568224772871192612) (lf 3506559)) (node (lf 5972893717) (lf 12953559201) (lf 139104396091621) (lf 109962437656616)) (node (lf 123705863938201) (lf 13758931085) (lf 3252619) (lf 16107700288)) (node (lf 128104984289447) (lf 136904298930329) (lf 3293515) (lf 128104984289447))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x522ffc6fd002917863c2801486d30da400a430d861a00521afc35f00290c2e18580148003178400045af8bc216ba2c8c5e10b210d6e313835a8b5b189c2d645b98cbe16e22cfc65f0b3d17ae32f85ea8bcf1994431457b8cca15ea0a7c5e7029d00862f380208b7b179c2de458b8cc2162a2f8c6610be1160e33585828bf318c430f45f58c6217d21bac65306e917ce32986428b63194c2f9440f8cee103a296c65b0a59165e32e852c8b17196429645838cae14b2207c623081d0dd6301837486b717fc1ad414f8b62053a03ac59700e900862c580208003160c000434187c60d020c2c009030917de1c485f888e70c24239437790920dda289c173117911a626988ac874f0fdc2fb43a5861a21da048c09108d10e6602d881e83bf00e40ef40e9806e03a20f0c03903c10c7e1c4851280970c0c18f4035806a012a19bc03b066d0e3e1c1839884770e3c11d432d86160cb202ec03d00b90e2e1c583a487470e2c1d3423d87160e8a078c03f01e1065611e819483e301040f841f3808207ca197c30b065d14661c78518867b0c3419e4339861a0ce219dc30d0675225644a85488b33166403a4879800221e42d045df8bbe0b922bdc57b0001175e2eb866b0cf1230e0a688a8918319cc41fc2ad0bb7179c2ed45d58cee17523fdc08f107d1fe633b87fa8b53015c3fc457d823e00042be85a88bf30d6c28985f90cca1922427c84f0a91198e02d81128b67068c3e6459388ae115440b434188b60d041e8417180ea05c42c986630b65193629985488bbf177c03a45998c9a166245fc25d03021fe2459c4510ec11fe61d087f8866322cc1988358917b02f4075810c917714ac1da847c9173029408648938752224a45ac333116922de17782ed010122d6187835091670c2c18683509077098441d48b180aa0252457c3a907a9112e27987cc888f112c1b08446910b014c44248ad84ca016410448ab85220822226c3af089a0f42454c5330ab515de33185770001229e02d82088c37075c2f6458788ba161c30d48a58a7210b42a446018c020d6a451c5311143133c2b9489f88820f221a6c3950699227644b88670a91226e31c847a9133100426a805b06a911ce23884730fd5225e21283b8912b14a41dc482b862e20aa449c54b109f219c1dc425b866a125a127c25b049e0202420c5450c73213c31c45a5908216922cac59500e918161e6830f06950e5e1cb80750c0a198c2c94891895e121a2fdc5fb06b5223e10682aa905711ac23c465588d60ea41dd882b0c1619dc32a488d880214c2445c09f111520de05b8427077f0fa41df4625862e20da1dfc317077d17f60df8486820b041410145818c4a0d6c2c085fc91170554095418591020714103848709120df4013832c82f305e40c248898a661144212855b0c2f21742a441d78cee185a0e7c1cf000e075a2efc5990c9a177a443c4cb110b0714103459d800202ec2bb86630b39220e19184b3091122060e2832b0911200640085d490ff094c040487d89f6121243dc0d1079517de028832506a908ee047823b010115e62bc85f706b521e6332857a90ef0cf4260833890eb14cc2a3487384fe184c2a3487187520f4a437c34b010a0d1a436c53f055521ae39d81a30f9d21a6120823b0411219e336860f8cc2183a234c15108d108fe11f820890cb0c8c24248638bf20d6a423c3f50a61163e2c785d505590ba6174884690c311442ad480b8d5e1e5440546758a7e11442c786750ab5217e26987d882170fdc066810a90bb203c333485b84120644105485989aa14c242bc1b5040d142e285848684b30964105485583d6081a429c53309e6151a428c5390a911fc63f8847c88d311a40c445bb844216ec2a3484f8ca619ba426c3230911212e00a884986160c341aa45c78b8e11f2423c2eb0101211631c86530c21210e0f382ed052521063188670907f08e40a98080907b09440f382088b7719bc32985ba9077094404046358cd618d241cc20b041206440ea462d84c61f621bbc35706aa0ddc19845878b0e18b241bc3a9077520d6218854a906716842d3c6650b4d19061ed85308c1b190430648319062095c12c877e90631c54131871c8bc7170c2f1482f87ee0304087482d89a613543ec47878f0e0052415c3a90a5920a61ce8356904f10041fe87c8904b10041fb87be8c6f198431b482381a60fdc08748218e7a158c39d481f899a070c103481d901e18a240dc45107a5206616e855a902f01d41ad85950cca17e240ac30f079518be318862e90270fe4298481188ba19a633486418cd618aa2e9c6610c8116362c685d2901f19dc33a480d81b60a0a405c26f04da0052404c45108b9173e33085ce900f19ec402c6610c35172e2c685ca900714b42a48655100319dc33347ff81820f223fec4310a9106160c280808ff71954296459b80d208aa2c2c0750b0a166a3fcc069012906560ca81f28fef099402a82088c27171433645898b12184a3fac3a907711fce33586688fe318cc31ec6770c79173633b85cc8fdf000403a857b0cca16522bfc0010afb15fc2be45c78b8e194c31c45e58b1a17923f6c66b0c191fae000835b0afa197c2fd45c58b0e17122e1c66b0b851fa625d81eb04111f9e3ad87630ebe0c5c1db436b86d600523f2c0e307ca0f523f1c41d089a11723f0c2950e751f7e14a829d0d71) (q (ReplayFast.packedGroup 6 0xc3425048cb83d61bf625f84a08ba712fc2984527866a0f8c22885d30a4e14ac37e48b388da232a130c26104a222dc04080ef0525226e076882e903b226c4294421884224723f3c0ef022105460898151021d1da60f582090226043c0a882648ec306742bf450583461202221c4430a0a154a2fec1810bf91d7e13182048eb700043b445fd82ea02021c0c13d02720e0403740858a0617f2041c08501061182308c8cd07a10006000873f0c220a7447b4759848a082229ac53509de151a35ec16d07d6109422e46998ab6207422e46118c221d6c46f88b30d7a238c34c46f7819a0f3a34cc76100021cfc34c876b0eae0b5c40988890ebd184635e89150dee24143088765097e246429846118c22132c3ac88130ebd1d661f184590eb11846000873f067e1a643b58763094e23841f1833510261d7c21287e70c22182c14481d7115d249e29b844d122324442a44925899614c2491c17d12430334086491f8836247629b854886e715242a38373083617ea48dc2d302ba0c0248cc3ff07f21d7c1ed87598d321d643b54917896214c248ac8b30eae000414d873e92270294022811292231fcc30c461188ea11ac3f384970be61842487c4d5108d22761d484251139186e30d834a921b0ea40598896902320442a4490b89ce241c1e649098cd21522483c023005a081a273c0270062081a000c00111ed086e273821a8003000435e82a304d21c8a482c8e30ec1240e275887487730ee4315490190ba21d2000c8e3000123de3ab88b38ad61d9a000c6990ed600041fc875f08021d6c47b87588ebb0264074475987521d8421288b30a661524333866d0ce2075c30786df8c5e0d041db46958a8a19a422d40018ece14c43b088f70d321dac34a87590eba15ac26784d109861d5c459875b0dee1d8c29980010ebe1b7c47fc5330a92199c338880f0c5e218447ec2f908b91b7e20b842d0792033436f48f787b61d9c2b487610a62133c47b48fb896e14c247cc4590ae5174620b85488b9f10b43264477898612221dec5970ff2172c305866704fe0ef423b854a8b6317442e785f90cf616c247bc3e30eb5183630683b691e714ec47948f587520f4229ec53d0f3123ce29e881691e314f443048ef81a20f2c013810e91db0c9443d48eb8a5611fa3c3c1a30f0d16c61e9852910c107de253846b03ed0ee63f683b883ef186430e86350b6217cc23e834b03ee125a2e9c4950c8a174c2fc867b07a214a43cc48e9884e239e1d483b907a223963f6861891c715a43b34845908a0eda470c4d10ecd1f9e1d483b30eb60f7c3f348df899e1d9a46ec1b9109915462a8828290ff0f2c137826d10fd23661fb83ca90ff0cac18546a78b1619b21d2c6a705420e92132c26510fd2026213816307d6202421380af0c56233e3f683e0887b0fcc21e88bb819a0f2243bc0a101e1180627688ce87d30ebc1d887ea834b09cc13a830a80030fa421285490cda18dc3078667062e12b41df88d911aa0edc27884eb075a22ec3008877034a00023b7c4f30edd236e250849b03e309040f848d9862e12b423cc4790a560eda46bc2ad013a0aac15684df023e16bc30048d58756107c469854887f70fec29840f58cce19b433881d70c1e18bc07a43e187c21fd207ac4250752114444b83d301ea1172469c66d0c1e0eda468c3ad0775233e236876e8c93192418f40c381aa030c301422f845e17da466c52b092d232e2fd846f0afd232625c81ed0939166e2cd8300918f09bc321464785ba156227cc4f906b6191a38cc6a90f1e205a2c0c6e705921c6221ac581086923160a382ac87070e0c1c3845a917b09bc3134303860e0c0c1db419988de06622cdc59b116d06660cc847a915b0e0c1c38460828b050c0a2855a8f2b14fc229879490ef066423788bb0ff10e9638183a490e7162c33d486381aa21260e38282903f157c38543a58012004c00883a48fdf14fc3fc479988a2155a3cac2e10ab51e463c0878d8ace1f623c4c55f0f791e1e23584a908f51e1610988168e5f14fc16a88608d4f1cbc353476f834211ea3a2c4b1090d1ca624d84a10482146237ec557100e0f42371c31708f91b0e20c84230c011ac61ca83930d61056e235849682af055c0ad84148d0f002434346b1889e114c40b42498492018411046ab875a0ee2353c0130022002430f46a18b9e19ec430469f81aa030c318469d8a7e218234dc2fd0dad1a662af87668d1f157c376468b842617da343c013002218c233bc20f0fdd19ae33287830ad61f6a332c5630cc3157c3bf465f85360a7435a465d85fa1b521bec489090e0df4196465b842221b217ec55f0da505560aa809f01e10ac612b8300812b0adc15882fd0451013602680948b6b03c4084457788a222a20d7c5770afe16d42fd84f1035d196629c8872802b1aac00a46578d461962329c6b10cad190e34286528c631abc32146278d2618c2311c6990c4d187e34786228c071a843c345ff8d4e187a2f0c6870c050e9634585fe871b1a742f04385871a0e921b6c69f06d90c36021830c832b01040ca433d871a0cf219cc38d06710cee1c6833a866f0e14182833686db1a6c1b6401380260db2004c00906d90046008836c802b1e4400a46598f12005232bc7990029194e36180148c871e5400a46318e8a0052313c76f0029188e39480148c3f1e3400a46038dc6) (ReplayFast.packedGroup 6 0x3c408843e1863206b423e43bf88d6129c23d4379858a166a029c4cd064e014c1bc848c870709d431842f983d60be219cc0d70c610cb647e8205036218c2181c4cd11090be625a84a082db0a9439d40fd80860ce207dc4510d2903e639d82990ea503d60578751053a1dfa057c3e109a215ac2af856905f203d43ef874712d225f41f780f912f603ec057898081f713440e18987130a134423b84870a020cb2057c3ef084a14cc2a486710c5e0e0c336860f060619cc2f286670baa0c5c1df88d501fa02bc053881108c603ec2298393072a05b413680d50c4d05b607d82c9057600040b686970e821c5416e886d041e15020b6c29d05aa05b43488713048e150207cc53308a224fc07d80d90c8a09bc14182c9057609b400080f9110216944c0464583660704313c26f01f116962d2829d0e5e24f438945a58a661d0438a82dd10a6217443040fb8dba0a7437040f98c4e0a744b140f585f215a42af856b07c209a44998905128a252419c83ef01ea11444ae827301f609d42d280d711be10b407c88cb0c8a255a0adc4a702b5181620b80f90c0903ee13982f904d215ac07d82750b4903ee17c82690ad6157c4a283e1129215a448283ef01ea257426888810ad60be413484d107c224cc19c855f128a25242b4890507de03d44ae88cb12ae114449a80fb082e03e4322c53308a20cd4302c91107ad03e629980f9102103ee48581d903d6255c19a84a708d6125c32285f50bf20f5c07d86048d07075c1e845c3894e11ac37142f98ad21b3434282f90cce203c2af86d70a6615ac35f886105aa09c400042f98abe1b5c2b586bf0a6615a436683e10d8a1b0434186c709a2151c2a48429083614c41ed84510b8618ac33c88610f320b6c17c82d909b6205c359c39508c1170e2af86d710e61ae435985690d9a14cc2a484250d961a1420b85c3032e09cc13a827f0c86029401883cc8d6715a4366855f0dae14cc2a484250d9610b435984170a8e13a434284d104e609d424386430d9e035c42983cd0d6e009c12c425b894e11ac12d487384d21a12368c90306e51a162af86d70ad21b342b586bf07c21a143ef86bb05ae260c36889890d9e21cc44486ca90e714cc43086790fe6214c2a486b7085a1acc16480d910e5262626881c30e8a146c19c849a93071aec2b586bf05ae157c36b87df0a6615a436684d113061b3c0e188610cf21fcc43a84e9090d261e1058523090d2616013848893070f8435d856b0d7e157c36b85330ad21b34362846b094e0b5c1f1845110c20cd433f867d0bf217cc1eb89758512125a499c9750d091f7e49987df0d7d26063bd829d0e9d25fe29985568a5b0f542fc852c92fb1d3414e877892f71d2c14e877692f317e431d44798a9619b4307863708f125de0d4827e86f70f2c1e4837b065d25164a2873c92eb002c001800d0b4925a63aa829d0f051d1e3b8829d0e8d25263b882a30e5523f61028025041119060de820a80a7014c193835287c30f8447e89490c82243c4ae896512d225ce39e89718abe1ce24b4c2a30cd505b616a816d05f525961f580f48c83135432089490ad6243c47e896901ea1ef24aec95d0e61255e39b82a30ef9252647e83e107f61ccc151895087f713541fd49358e6a0a8c3bd48fd89aa23f41fd86cc91fb1b4c47e855f0dad23f647e856b0d7d23f649a88fc8aab155422f48fd921e1b2c21285330a9219c431788fc928f06340ef493b85b214442ac48fd884a114447e8888919f014c463c1c504150de61bc83a2877305a421383b890e70a0c0d981c1118d035606a8872912f0b7434e487383820a0a34dc53f10e61cba1f0c69b0cd6257c4a88451119e15ac35f893b07c2243c4a743e187520f8407e80f912ca225a467c69b12be254433586d3127609ac000890f0f7a233c13482dd0ea11a6e4ab869b12ae0a744a4855f128d252614e894892df1f2c4b6c55f0f8d255e4b686d30ad21b344ab82690d760b5c444496d853a09a43a885690e9a05b422883e1121e1d2a1f0c3e5084a1174314862b03ae1fb443880f707c125ae3c487c0927b24f433c49698ad6158c3ed49678fa615ac3be45c5832e10941f580b30b8a09fa486c3eb08a224344b2c8e510e1258e311856b002925861e483c7018e0c2a4afc56d0ad21dfa07ac4250a6603d42a4495d85461dda401c53308a224fa1dac5450cda18dc23f83b510050ee61dc845c92b7216c0f9495988a2075c4078871050e21823efc7df0d75255e48786ca92ab1dfc151873892a709d400a49518ef215ac3e348cf8a66114421288610d3219e407e88ce929f1ddc4a6c56b0f79252e1358000929309a43aa494784d21d424a2c2a30f051a8607182dd0d4224e249bc2c9050524ce49989370e8124ce15189328b4b187c15186228203169408049438ea2250614c8738927f10b40b18810927b1fcc429493b92761dfc1f285690ef124ee2b6856b07ca1f1a49cc2dd051524de39282990d7d24d626a864092671f7c39049318ad21d42497c5690da524b626a805b041516ae02c820a8a8316642d58817023e1504156492b821a008c0884929923a1be415186b4923b0a8415286be9233225437c82950de9225615085c9852e1d022e2c5c90b8a16243368894922b09cc18649058ef20a8c39948f782d2238e29988e1885a204246fc6db05461b82466c1c5036a))) (q (q (ReplayFast.packedGroup 6 0x1ebc1ed828501e6051c4d789b3029f05a422883350a7e0b5439786990d0219fc33e842b083a17942ed85f90c5e17cc17d82ad07ae0f443598119013a14ac07485a10b46179c2cc850f045a126208bc16908a20cd41eb862103ae18a43f186b308ba0dc408b82db05b1045e2e585e50ab6157417d853b0a220d6c40b85fb0b7e053c08b824d026609fc0cd81a70afd0b6616c881711e6143c3cc414788a20f6c14280f3025a09c43ad853f05aa1cbc340867f0bb617e415683d7089a02740a3811f106603a20bdc05502f604224b9c3db12e6037c22889b790e226d6402867b0e5e26ce138875a88d311a43ec497390220ecc37e83db0f5e1ab43ea84510752263c377827504e609c446f875b002e032429f82d50e5e201c4b986810cf2108c20c85db0b060ab404e8472926701044998292847309c414682f504720822444c42702d21a6429483b88ecb1d9444485fe92e718c43ad8889809e14fc16a810902ba1a62422c46b062e211423e4587866a05a4213858711e92046134897288e311c42878583111105be1b7873c82c314cc228864d1022249c338816102de18bc40b89b18726116a3ebc36f0fad26be37783f90dc9254611a845d08b60514043817089ff154c27f8574806f00dc01d83d6807b00f44a848e182d223824d0c9a10e1d1fd621380b70fe926b622881eb0aae143425146b382ce1aca47ac45111e91dae397876a8a0f141c2ba46fd84d21bf24d5c0bf019e18c24d4c36f0fb91bc64cd87768c1b11441d4836f0de21e8c3e88169084e0c5c306845c8d8f14cc363480788a21a7440388708fd318e424046fd92e61bf43c087e907ee269e07e87d9132707ac25d84a08fd31bf43e483db0fd21bbc228898e8fd31bf4357840300b6264c3f480ef02e6262c08449938fb21bf60f5834d0df925ce4b98992934b14cc36249a38f82263437846e98dd22636228898c93430dbc382499f903e1c3a4b9c973133b1ccc38382a10ef1266611a85f70aad25ce1fc89990e620dbc4b9499987f226643bb866113370dbc3c146df875219e433f87ed0bf21b7a4ccc3f905421c1440f836f0e1d265e05e80c90ca5265605e80c90c05264e39d878113230a84386498f8e761efc4c6c3a90771262e06488de91af06cc0e08630918b231446b43b9816e0ee24c4c34710de0e3a43dc32b10f5261e0f58260930b07ac130820883930cac0e4848a9307060c0bb80809303044c1e5802706f5142638f850912fb13f41c244fb8a0213ec1c2497b838a06d4318450b837e142a4b4c0550101256606480bd0c611fa613287e88ff71abc14987fb11bd1bde1398631120e0c941e545a988821bda12fc25f02f616a221dc43b070907b60f684a090af078c42b4067838a019c019418980f206224abc3dd07c61e6a4a8c0570101061625a81848ff7013c495810f0ff600b41014949897e135419d4945882e10b41e480cd0ddd24fe3f9864c8947128c021849c8673031419c493583d6128447e89149267079c040491b9222122248ac27512292446195832912170db400880130615241621c843f070923be19283ce91bf09cc1c14041807e0104149483b83b20b4c14944df89be13e21aec35d10750de61ae837884c30d7413046b186ba1ac22fec35d0bf909961ae826480130d74004401186ba0042127c35d049d004e1ae8012916f0d7445b47fb86ba1fea0bcc35d02f10ba61ae82e881030d7404048d58a0621923dac30f079d1ec625d87d88f5b0f1c01783c88f4f023404982088f4b12f4423437188ba0dc423047758faa13443e94749897e204a2d8c4510b611c0e0e083668d930cd41e843a582fa0c021b3c0cf05050d763d887ad06ba1dd20fbc3170752114419a81f707a10d9606f83d686bb0d9c1b2835d0f5a1ec436484d1074a1c0c14d82690e911b263d887ad0ad21e9c2af87b50d921c0c3d280ae919f070c24347df837a1f7a466c45110c2246c22e47758ad61dd2364c2a70d921e96409836f0f49232e26381c30ebd22f62918204913b211c07e4895852e1d4a444c6790ab11c8644a872505361c82059c0b30da921e643c875c8b671c2c2d98738910f1c2c442c2a10e7121ce14d8750905721843a646ab8f9a12b43cf434d880203f2024c0490699029e05386aa8d9f1b3c3a8481588a21a623efc06b04551da613688bc846b156c11a85568b1f04542c746e389e606a4371474789e614cc2a5471989f6121a371c53904fe184c2a546cf8ad61d4a363c42d02d211441f186988d8b10c41d483df109d0e5e267884687130154084436f884a14cc2a48667101e1e641ee81d707521144336860f076e19c4317834110c208d4438814b071200dc22e845b010e0dbc1cb46b189761da21c3c3870d611ade1ee89588b270e1c2c94053838a014a350c53f0d411a461ee889c810b12bc04243e9860e0fa2181c7ab0e31061618181848d0f12d446646858a6e235231dc4a7105517d626688ce81eb03cc07a458992be25420b6c16d0e19030e06c80c2870b1ec4343404380860e1219ec04306790cee021833a87ab0f7c19a83a908d6129c18b847d0c6618ec0eb85f50b120f541a583bb01be0114052810e8c8b013c4438627841608dc0f945a58c6611f22cdc04f11de05440784541814a205223bc08d00b9118e19183ca8123016c08983570122043a1f7c07700aa) (ReplayFast.packedGroup 6 0x2ec00b86af0fba14cc0b081eb0ff603bc1b789ad0f7e19e43f9864d0b9e105c37780cd079e128c0b9804301fa0d3c104823b022505ce3d884a082c31f743ea833d08a2058437781690b9e10b447b867107c618bc3d0845f00b61f641c884d306ad05863ee836f0f7e1abc0c780ed01de05841f181730f410b6e02788de82c31f740c780ef01da037c1b787bf08a21abc138875b0e5e19fc2fc83d70fb20cd40b087a0831f0dbc3df86af00fb0334087804f034a0f2a029c781031e005c05d805303d61fec37780ed08a205a403e82db07c61e8426086f685b711440f587fb01be0b6c314845d082e1eb446f42db88a2075c40783d30a5226b20c7c0170176014c0f587fb01be063c0fb87be831f11441d483dd136a0f4a0b9c7d902c3016c2698265074e05820a7c05b064613341aa414784ca082203dc3d7066a1e6a029c017017601ec029814f008205cc3ec84d3028d05ce02d8273021e20bc0b7c0d10c61058642d884a829f114403ec7bf07ba05ca029c053002e07dc3ea87bf08d60ea4138869b0eb501ee14280f300f6014c39d807d002e16a4187818f0faa1e8438f846b07c6129c19a84510352066c2d2407d92ae1f54138816080a702ec020801700a601f419e87cf00b613341aa8327034901f614280f300f709c43d787930d5a1f543d0875b0dde0f8c0a740538176010400b816f0f9e016c12684cd10ae212c064833d02a2014a020c07b00fa010413882f4849b03b405e810e82df005c138816f03ef033444f416f8faa255c0b0c7a10f7e0b6c3ad40bb84d22674134824d002e05843b9876d0d2e1be4392816f0f060e344098573094a12dc26183970efa1dec3b881a308d611441f1833504e21d5c05d86e1114a199c0cdc1d706ca066a05dc3b30a6603cc09680cd03ee1a0433c85cb0c6a1fcc2c1827f07c21b441d8859f017507de1f1845103ee14cc428866912a10e360b086f102df0584332824c82c3093400b816f102612941c68573096e0e5c21187010df61a2438787090dfe11441f18527066a23dc287851102c21b6420b88ba8847204c25282a10e6e1a34393872d0e7a1cac299845107c6149c19a850f0a22238436d80cd02c207de20b83c882df0e344d08017049a07dc0b788fb0f7905be1c682a102dd0ee647d857283ef0e344d08017049a14c4126838d114209341c6857312ae130c15087370e621cd40fb872a871b093440f824d0abe22120c7c507031d0936126878086e30dc43f1881686b711ac254876e85b30c8c2628350859f1c34150873a849b264411cc2690e75063e22082cf0aa505ee262886482e7263c377414781de016c132828f0411005e1348016811f065c0e187c308d6129c18b87f104b5005e0a3801704e60fe43db84010f3a1ccc04780a5049a05ec373408f828e0fe400b87b710221bf43e2817308021e7404786e7016e05ee4d2896e82e710043ce833507f21edc35183db01be03b40778107115e18742f9815b02e609943e3417390b60824105865703b2071412d87c2811f09d4408814704e6005c32b804f011e056e26887c6802f09a40a383f908021bf41ed801704e6056c392877d0ee21ddc228803f066a054c370415b87f20f6c0ad87370f760ea422883b90dd6032405e85fe82b70fe420083db08a200fc01b817b0dca23dc0c787bc807f11440528995019202f41c68335002a239c2af8425132d005e0a383f90802204437e83db002e037c01f80ed01de041c0b9877d0ee21dfc3bb8451066a1344132887110b60824105861d0c4607640e285f302b61dea0bdc36f02f6063e2af89a2831313443de817b88a20ea41dc86ec82e7051c1fc86fd02e61eec3eb855f0fa505ce00b810701de03b401f80df028e0fe4200881107b611440b9879b066a1ef41eb84d104ca187442d8209041617cc30181d9038a096c3dc417388a2037c1ed89b6802f051c1fc840110221bf41ed8273002e1c943be87710efe1ddc228833509a2054c370808f009e09d43114153816e23a2047c10902f605cc11c8932802f09d400b40378e561cc436d84510b0d005e408814704e60fe437e83db002e023c02780370e6e1eec4c686ea811f187c301898d0bc100de00b8811028e09cc1fc83db050a0424138800105aa054c14981e706b6000416a853f02ba0fe420083db01e60b64047818f08d6114439786790cfe160c2fc862f060e0ea401b88ad0f36053c372408f8996121c105808f0a4615cc285826682a7054c0c482f486b7187c30185e108a2222216cc3f908020f6c0cb81c5031e0b6439587310db6129c1d4842710890b66228815d05b21b94471896a85b3114430688890d1d063e39a86e90f71005e408814704e60fe437e83db04e2000429f82d505b21a943c587a90f7617fc1d4880708a21cbc00b87650d0219e421184190bb6160c15682ab09c6063c04e87ea85b3051c4088271000209cc1fc840107b60b640278603071a0b6e39783350cfe17e447a42d99022051c0bd810902e624cc2978238828f051c3e4406784ca082a029c32700ce014c13285f4849b032412641df8af616dc0ef419b901e066a126c0bd0cad051e1348146845b0dbc3df41a7836607043014147828e1e020cdc1d70c7a0f44294852b0ab620ec24b414792e6051a08bc33508a20f5c402867b022d051e37e87d5104a1e8419a86ad0f26)) (q (ReplayFast.packedGroup 6 0x25d2049c26d0e0609bc32b409189961912033c00112da1f24000c06700860004048878080cf00040218017012605a40c7875300ce1f7416b8577128a0d92033c3f70fba14cc1ed82d703ea1ebc3c9823b0f421144363857711fe1bbc34086790cfe10a420d826b059216342ed87f30bf21d6c38f8875118a14d4436828b07ae0dcc118818d066a019a0b4c00102d2010c049818f8ae613444094169802e03c639d80e7852a1d4a049c0010086005c1cb80e707f21d242af818f01261ce40698925079200dc2a840e78002010c00b80e706ce1d4c16b826b0f5e1e4c35681f70dde08ec3ad845102d20b2c29f872f0e3e1a0433f85e50b1a176c31782fb10da0ab4122824b048e084c08c87d906e20f8c3d0805b1046134c06f820903b224e2073c3970002010c00b83db07ee1d4c16b845101ce05a439d87af0f261ab43d0823b05960af438f875b0a7e1cbc34c86810cfe10ac20e85e50bb618bc17d82ad10da1acc12381190f09039e00083b3135e010c00083f706ce110406683d1059a0a0c2ba81c1079a110c19740e5852a1d42049c3f900b6135444c83570642024a000c04300021efc07280010eee005c3a582d701e21f0402187bf01ce1cc42bb86790fe6069c3cd86c70dca0b2438b88530f72132c0e18573090e0df4291804f0415039e0008777002e0a543a5400181e2266c02182f500020396200885880030bd4078842312ae0dbc0f8873d075211443d187b30f2e0b5c13580010ed614fc403869b0d021b7c07280e70bb6109c20c886d055a138c08f85af0d85108e078829503e3005c0f843b98c6e183c47583b685eb26a4078c0f10f120bd20c7c9490a61024e1d180790126256c3d340f181e2198417a40f187ba03c416b82f507720a542af818f0e710ee61dc80f105ea157c14a86ed059a25c21dcc3dd01e20b5c17a8043077209b413787030846063c2f0442384de09b406a855f00290ee617a855f0e720e5e14a80f0871b013c00a42f58f7e1e04078804306ce0bd411d86ef057a1d6c1ee853f084e05a416b881486cf1f8407841a784da09bc30181a706cd08ee13689ab04750bd616680cb047709bc46b8282815702ac46841e1812e18c20c7c451072d03c600b81e1071902ee0a880f1021d010e00b82f5047602ec0c783b90086063c3c180bb0df2005c3a0823b0efa0774211872508a2117c2bb83d311461dc21e9c67f0cfa17e42f983e309560cd4308418f8086150c33580bb8f02010e05d8043002e246437980d30dea063c11d870f05ae15dc33c87f30a660f4a021c18f017608ec00b829b0e421d5426786dd09fe1c84135804289ff10b429986171055133e00b87550a66034c1358043105619e43f984cf0e260b2414181c70ed1133e069869310a621fc3a743d38ba20f220c7c507031e005c14d81e087a30b3422084fe82c3058438640bb87a6005c3a080bb05ba1d5c1e88423802e246205dc3d30eee063c11d850b0f0610943bf845107ba0ea42bb80bb0cf219fc3b887ed0bf218bc26784228a17063c2a183d30cd50e5e2138169072e1a621e9c3d313420f4c283c81f031d130e3f985ce896f033c424442388b60edc47a839111690f4e14d818f002e1d2c228801703c21d5421283dd11fd0d9649f8678849b0ddc018835484770d9400b82f5049a0f6c00b823b0e821ddc370878108021dc41e9872508be114421386df0d3a108a22fc2dd084709ac3ab43d38b921be21e8c26b0e490e5e29f894a871b005c3a9424d849a0d961fc818e864f09ac3ad402b80560cba126c017049a0bd63a6870705361de2126c12d07b6005c079818f080208ec3b986970e821ddc3b884510cca1e0c29984250d6e1b7c31489508477005c0c7840107b6093414d823a849b1bd438282d70dfe02ec4cf423b8e9607840f8c36f0ea907862af8750831f005c0c4c70d02e71e040b0c29b0ea5053625587a0828f128424d819103e102ee22884250dbe15da033c5b903c1010e16b82d50e7d00fe0e581b90c6100de1bd80310795005e13480bb002e0a1402189250ba600dc3be876d0d2e1c943bd80910eee00fc022805b00ce1dc2048c81309a21dfa01fc8590ba61ddc492877b0efa1dfc3b883d5032e06a401f871480cf0cd425380f307520f7c18b83d5069606740d685ed0bde075c3f688af07a20eec0a6809910f100de00b80bb0086174c01b805382b614c201fc4d104b100de02180bb00a600fc0a38036807f204c2688738806f014c05d80430082005c42c873107ba249439a87370e561ce401b83d509a200fc0cb80ef00cd014e05d80430122013c029881309a2045e139895280a7005c02180bb0122016c029895702c1024602980bb0086005c08b80911026243c26883e30f3d0246492833d0122255a08bc0530176010c00b8173121e204c268818901be1dd40fa86ed0f3e1aa43c787ab022d062608782730182034400a409189aa2264048802f06ed05ce05d8043002e014c0b0c1890a61014e05d8053028f013c00b80bb008609cc13a853109a20052029c0170176010c029814710b2255a029c0170176010c0298147902613440fb857280a7005c05d804310b2005c05d8043008200fc06f827100020b54228872f100e19fc3dd85f900a501ee268814680a721c403d403f849a0cf40878273019217fc1858899007d010e3e4878100a6) (ReplayFast.packedGroup 6 0x8ec03b80bf073101de0e184b5090e0df4067804f030a082c0f4822302f2042443b80fd00ee126c28e8266817f016c1fe81e903ca05e44d5811280a7014c19740ab82f2044c086805501d60202029c1610d5e019c29980530f420ff4260805b01561bbc3fe86730bca05a408980bf1356235c0f2820682d305740bc82fb03d21d62029c16100ce1f3c18b87d902d21bbc24781890156015425d833f05ee05cc35780fd07520f7c02981f703fa144c24f85170101062629987cf0f2605841ed83a900a6065c0dd871f10a613cc33386730cda1a1440785bd0c6e0ee42ac847f085e11b42fb822f0466087a029c0cb0a661f3c3c9805305061c7c15d88530d0a1d6c333866d0baa203c30787f910da15641db846d046610bc2fb41698a660782055c17f0196044a047c0670032027401e83ff0ba6019c00c80aa807b023c01e409d803206241a681690faa03c404e87d9098e070c136880b0912013c31384e6813b027403382fd0a661f3c18b818f0e3e06ec02986ef03c30ea41ef824a82d30d340c4801902d10396072873882d3019c2b483ff02d221643cf416980ce15a43e9806707fe24942b4875100ce15a40b485610fb505a63e683df075214cc0b4418f90a613cc33686370c75062600c82f70312019c055c5690ea20a6c385403d8cbe1aea01ac0550225006620e834d00ce0ecc17b801903d6010401a80ab0f420ff4260805b0ff6215410480ed01de1a1c132818f10d2146401e808106c6241c1cf8330831f07ac25140b9809e18c2055c33f00ce269c01ac3ff0ba5006620e834d00ce0ecc00c8035013b1e8402d806707fa0cf41b987d8806b0bdc2b48041067a1e7c1e883ff09aa016c44c824d06ee24b4103802f046e00f200cc423065e108c35687af0faa0ecc134873b00ce0d3420e833f067600641ef87d90a6602743e784c7066a0ea4166818f006a182c33387fd10ea152437784e9085e107c0bf82c9091a0c3c1dd80ab014a02e4239810d01be14b201ac3a90a6600d20c7c4230faa019c1a68019066a0f7c1d4853303c2092c377817f031e17b4305834b12260eea0c7c3a90a660d340eb818f115e10bc06f88b9109d078621187d5076609a439d8067069a107419f833b00320f7c3ec8533013a1f3c2638335061e0c440c7866710ea13a4164848c831f1ebc3c986af083a0d3414282cd00ce075c407819b115e156422a845701be143c3fd82730bce079c2d0817901d224ac0f0409d87be0c5c13e401988461f541b3841d0f261ab43d783b304d21cec1ed8067069a1f642638335075214cc19f833b050a0b3400c809d0c16199c43a854909d210bc20f82c9091a0c3c1dd80ab017211c423985e70b1614b42d0867b11861d7204ec3a90a660b3401ac80f0ab212443fc401988461f541b3841d0f261ebc1d9826907b6019c1a687d9098e0cd41d48533067e0cec0fa8459013a1ff443a85490dde13a4217841f02fe262c164848d061e117c2f6860b068e21bc1a583bb071e00640c7803488bf10741a68285059a075c407819b115e156422b80df0a1e09cc08485e7009e1684318809701d10b2616488de813b0cd41d483db0a661ab43c982cd0cce19b42ea81d7101e066c2f8860f115e24ec2ac845508ae143c04e886f076e10bc2c9409d8f5e1e4c14283110bce1684074809d055a26ca1b3c067066a0f6c29987af0f2611643e7846b094e0c5c1b3868509d613c42f38607088617b44c4444387521fe2220c2730c61108e03385690ac21f6c03385690fa609a4033834d083a0f442b483ff0f9a14cc18b873907be09f61ea827d0ca9107613482cf00ce15a44434419838e06dc318403d87fa05e4086811301de00f21e8c3ff12490e5e36286ee849710c446987fc82cb059412582fa86e7134c414437189561c321b3c5470cda18dc31d87ce86cb0ea41ef86c8869b1b544978066865f019c17ec7dd05eb15943ec42898ac20a22166c2d700ce0b344988752859b0b544d942c9832e0b3c01281bd038a0b241fe885f04990b263ea87a10e3e1f3c42984f30c720efa15ec2cf040609943ec42958ad21ce2047c08f0da90a262b487da83ef235c386406780ce07dc38382f700021f2405787c683ef019c17b8001054e1b320e0c1b9090d024e34f86ee80cf0bdc1d98067012600040e086d7054e1c3c05787da81270bdc1d9809303ee109449f862a8127019c0008092848f1ce405786f283ef114435e41c180ce26a20adc1c103660052033c15b00ce07dc118c29d054e09a407a86f483ef019c0ad829d03e309a43a9406783e2019c4b841f180ce1cea0d3c08f0d69056e00086d30abe000436a40678002019c0ad418f8b2218220adc6bf04f624a44aa80af0f01019e13d800100ce2574365406780ce0a8c00086cd01270dbc36b40678546019a048c4bf03d60812033c00105fa019a047c0af0da5019e00082a30da9014e06589368003005c021800100a6069c39987c907f2063a029c00100ce1f2c3bc801700861f240d3873300a61d3416b85330f6e0244333880f0ab214341ed8401069a023c3e284bf09350246049864d10ea10c4274858110a61f1c3e184d1119d023e3ce8335091e1edc1d4874d03ae22bc0ad828902d2023c3e1837d000e02420d3c001002e1d3414a8778831f034c137826d0b36195a0b4c335094e11ac2c1852d0c7e)))) (q (q (ReplayFast.packedGroup 6 0x1f6c1fc820d122e1f6c17b858907f215dc33c87f304661bb4066817d130108ce2e787da841b0bdc2c4879f07f21c2c3e984510aee0f8c19a83d30cf219fc0ee87f30bf21d440d3827101be1d9c49188a50dd907b617b894d0e92259c2b5866b0b120fe42bb86790cfe1fcc2fc820d03da1e7a106c3f910b107b61f18335034e037c49185cf0dd9077e0d4801704fe0c4c18c85c107d21a0a0a7c01b013215fa009c47d08d61f4a008c0cf099a053c44081b5061900261b680130012004418583c6837314fc32340178b8e09fa000c95f0002005c35f40af82c6238a00bc1b90efe02bc37c8269002d06e64af80010d7e03d63a0829f01ea1be20d7c36f0b1106b6353854a834f11441eb414985c20ab40a4855a833b1324446418d92be000200bc7250e4224743c08569002d05fe16f82ab046615620bcc4ad0edd05ce44181b903960c32061c911018505be27981a9077d05a60d6876081e305a44728364813b071c137809c80bb0fd4264805c81cf1eb41e383211215027600a81b70e390176191835506a2023402e80251099010e06d80c70c6100660218019053a0272072c1a9005502be07980ae81871404242404380320a8c021406780ce0f2205cc7ad12c1019e1e387ad018a0c2a021c0670086006417b80f5053a1bd2033c043003203cc134824680a7036c063801480870a9c00c403d850609b4061402b89e6207200cc2f700561b5400087d90aca00ac3ec8043032e0064029803d06461314244403d80a600ac01e873b0fb2010c0cb86d50f9e21ac0d4870d0e3e016c269825880a700ac3ec8043032e1b5417b800100320fcc0728067098e1c640b98053090e22f401e802b0e76078c0734067805600f4078816f0eb60b5401587cf01ca07d43d087dd0fb21b5401e873b05ee000400c83f30f5e1ab43c982850172019c37784a7033905ce21b843a82df00ac01e827101e104ce060816e819f1334426405380a61ffc31840ab81a223ba029c32b02fd010e021803d005603c405580e500561b5402d82f7000200641f986af019e0dcc19e80530d61033e01587d8815700ac00c82f70daa02ac37780b9887a0002055c02b007a03c4015818d01ca1b5400c803d0e760bdc00083f301fa0be43ea847502e61f7429987af0d5a1e4c05c80ab0a92105c3ff8133019e1d6a099c02b0daa00f417b800100320fcc35782f305e205e404080550222044c14880d10c6206d415e40ab80561b54299803d0e760bdc000801907e61abc33386730baa17942e587d9098e04cc3ad82ad04fe029409782fb048a02ac0b2c8fd11bd02ae0f381e3052205e4055892b0c6104ce17982f104ca05e404080551156044205cc02b031a039436a8019007a1cec17b800107e603f417c87d508ea05cc3ee87af0d5a1e4c0d3875b0172214420b80cf819e170413f80a50791033e4288433084214cc2ea880f055a0aac4548559127604cc27080cf0b2609fc2f18164817300f4015873b0daa14cc17b800100320fcc35786670ce6175440785e50b96156428687d9098e0ab4155827f025e083405282fb048a06bc0f381e302f202ac05c8112835f0a4c121820901de25a20d3c2a913650636015803d01e20a1401587cf02e603940fa87a10fba00f439d86d505ee000400c83f30f5e1ab43c987d900ce129c0ce89b282ff03441e7417385aa1d6c01582d704e21d4a072c02b007a0b3a03ec4af112212140f6807780620c2a033c7d509761abc029806703d61ac43fd804f01da03f40f68630808700ac17b824b0da9006601580190f7d00ae17b804302e600ac49282668083203c11a402b8056010c17b8289000100ae02182f7000215a43e6803d008601dc0d382f70002099c2b487490fa60bdc000856902e6039417b80010ad207d4354878f0f5614cc22c83b3050a0fec29880410f3e129414a82710eb6063443a864d120613c420b819d0dda10d40bf80cd00fa101c1e7888b005604ea0cec533031a193420b887509e2240c429846b084217ec2dc81df0c660f8414d819d035e0fa408d883f0b2d0a6e31985c104fe11f405287b483bf175431e880f0556096c49d8946831b11ac333866d0baa18f440787f90c6e0aac12d893b07620f840c681de852b0b5413ec2710ecd099e01e804305ee00042b481a705421c2a0d3c2f7052a000203bc04300ee099a0b9c3ff0001010e01e81a705421ae201ec03d00ee010c3df82f700020fcc06986af02e621fc17b800107e6034c14d870c82e7010c17b826902e5010e01e827d00860bdc00083f901a615a4385892505370f2414d846702250a6e02d804f06f5010e0fa803d05ee010c134856910e509f603b8267007b09a401e426785ee00042b487bc84970bd4000423981b6031c321403b895211ac23e86390a9100e601d8039092d08de0fb828284630f743fa422f8836249a033c3fd00cd02ae00580aa84470c24459415387ba054a0f0c3f711d9063e25788d48313060c1c4402b86fe00aa0c2c2690ed105a61ef862482c3110c2e040cf8a660aac26f8874817f008c101407780320a7403b809d8ea60a8c11c408f89a6099404781e70409023e26982650b56020203bc019054e0a8c07982f700ee1bcc057895480ef006417b823080cf03f44c9405383d612ec48388de80330b3400c809d007a023c078816105ee1abc03383b300a6) (q (ReplayFast.packedGroup 6 0x9d4139838c812307ac1be824501220b6c101424586fa0914100837a86ef1cd43e887630e36112c32c424586ee0bd41be82450fb10956413866282e3095417d81e90409021e043817108b910d61318300810f021c22e442380b60fdc0894087810e116a167c26d04de17840e3880c84a703f416742078386001c027829504d2081c12981f288431ef42118420886303f415e442f85ba2052211c56b0f7d108600c8776883f192c18f441d81a6260220dc71912350b0e1618282880f15ac3cf4405803200021b2c0190f0105a61b2816882830d940a0422386ca088a201c3650bbd05c61b2817087ff0d9446243e986ca0fa21fec365102d0fee1b2857887e70d942f343f186ca16121f0c3650b2901d61b28074816702cc3df43df800a003c0e643dd8a1a06e21e8c0190f210b5e40788968397006438a40c785ae0e3c06383230662118c1aa83510386072c0698476879f0b5c43241df86ca077a132c53904c905fe29f817e829314fc0a440c386c2030a181c4d3060502ae1fb80aa8793159c17243c788b215c21e2c45908050efe22c84488777116422243b988b210121c5c45907150e8e22c83a2847b116411e418788b2111a0b9c18702e50e761ce8172876f15bc0b9439f88ca05ca1ccc3f302e50e561ff8172871f0fc40b943798ada0dbc0b9436d8ad60b921b2c2e50f5e15ac3d543498ac60b92181c263114d0bc615e836709ca1212172c019048d05a60b484f885c7147c1bc41058712079c082884285c314e409f8139082e0454460885085bf13cc29c8431112509f60d981e505f61d7a01ac183006907b617885308337098c122417382d61f22001c26f01a60fe4141826d00060f2a0b5c0190b11031e0b980c708c5050632d81ec80230fdc00840e381de0202041c3b301060fe41fa86d30f3e03f429780e30ea209c43b382f704d21ce405780e183d60b22041c7bd01be0db417b8531121e12943cf866b0b120cd41f1845101c21bb4041816b03360502070c90f01c1050636980e30ea1038622885330f3e0cd4070880f046a155c287838e81c3199c2e740838cce18a43cf83350b12114433585330efe020c1b281a7089a19342a3842901be1ef4096816b0da6038c070814082d70fe449140838cd614cc2c48451100a19ec2ab850f0ab609f4333879f066a06bc3de854908a214cc402867b046a18a42f68417083610a40b583030da6020c1ca83f9019a1ed41a440af866a16241f284510cd614cc3bf80af035e08bc3de82e10c52199c4288547085203840d38621100a176c33d814902fe155c287816a81c31bb419a84510f561e3c06f80e30ea20b8c340867d0bb617cc46282d305be0a4c07081d90a1e137424c42e388a208d42ab850f01c10b8633581af0f7a162422883e504f60cd429981d7101e069c2ad889701be0b4c3a8829303360b8c0f184a5094e1f3413a8881002905ae2998451100a19ec2ad81d70c521eac3c7841b0852179c18185dd02d611841ca879f05c20fd4402867b112e1d44134885905c71ce4152870a85c31d9c172828504d6250a13ec2e305c2050613e875081c31e3c3d585e70f7a0f8c0a08461072a0c0c070814b0025050606f87ab0d5205740a0859502d61b4c1fc8920871f10b41f1845111c602742e7822f0286059c33883030c5e26c203bc66b0fb1004e3ec80130da5000e001807680cf000c033407d800601f205cc0030171023e001808e80f7000c03d437d80060df21c4c00313050dde001837686bb000c1ae437980060de2130c00304c10dfe00185fc834b000c0d2424f8006093a185c00306150da6001836886d7000c1b5435f80060d7a174c003116d096600182e88103000c04041458d9e1d02006c453028a1172005c56b0a5e0d9a001c6af001a000c005801912c50916122825882e705cc12c407d80fa0962048c09104b1051e0a3825886fb261c12c437b926a09621bbc98504b10dce3a4825886db174c12c418f831e0962042c08504b10d9e394825886b7224412c434d922e09621a3c8db04b10cf63a282588677232412c4331910609620f7c1ef04b107a60f4825883cb079412c432f8a2e0962188c51504b107ae0f58258861b123c26c42fd8962096217dc4bb04b10be625a825885eb12fc12c42f389820962178c4bd04b10b5e259825885ab12e412c4195891e06520f9c48f03e50b3e24f8258859b127412c42c98942096215ec49b04b10aee247833c8553123c26b42a7895e0962151c13d058a01ba150c0190c45012e1e083c50225007e2128850803b012c00e801f04fd05a60b485fa853b14e4348429b85720b9c1d24295809e231a144c53f1031099e169820c84b31f5412c82f712cd099615688010a8d096600c877c84970f8c1ca845a808314cc32680410ccd091e0008780848b12ec49a41ed8a7e0ab44368119023619da009c1ed0ad6004a106c93d0aed004e3de820d0f4a004a121c35b09e62102009c23305ee004c06686ed0cd602762bb84c30cf1004e04e87390e160834119845107f20bdc14b8751108e19ac25284c911521f342d986790c6a1fcc009830f079e105c428827c813b0834385824301a6027411987d305860b043ed86ed0aee10b433c86350fe60d6c2a687cd09d21324432424381a60bdc141826f032607844b1409d8e3a0afc04e828284670bdc2c4420d8ac6) (ReplayFast.packedGroup 6 0x3b6076873882070cac0d2410189ca0af2047c2fd011d03fe212854481f3242422d40f784ba018a078c2b700c503b62b580190e49033e0da80ce81cf0fd407340e584f6038e0b686d4818f09ec05fc0f90da902f600b8752816707a445340ad864a036c1e54091873a0e3c06382bb05b1023e15e8367028e139419e407b87ea07b2033c2fd0909018e38e871f0ad6072a030c06300c2050201bc26f04da07dc02182828047008c156840b081a06b2011c5d90baa162c33384090a95005e134870d00f6024405e8365002e008c3df81e30daa1f6401b808f0f420edc1e483350fba14cc3d086d507ce0ee422880ef0dde1814033408f83c617d41c140378e761f3c01b808f07921f72047c3b7011e0ae4162875b0e3e13cc0d4865901fe03dc07640378e761f3c0f181e7076e0f243ee80ad006e023e07786ee806f0dfc18082ef05d2023c02c83a1006e22fc0ea40ad88d61efc3d080e30e3e03bc377837f06720c0416982e905ce01a4170875a80471f641e887dd06de0eda00bc70d012202f41b282690e76008c3df807b016602fc36a83d10e760b9c3ad87dd01ca1e841f687d901e21f3c23584a7062e005c0cb80ad040903c626383b70b8a0812072c46905d1038e25380e4817f0f443ee829301be1cec36a890d005d02b615485670fba02b421283b6815b14e43d084a50d5a1e4c3e7846b0dc60c5c1de8479002e0eac1d684eb09e205a2011c023005b0f443ee402384d21c341b280bd012201ec071802305a60ba417380ad005e1c7c2a1802d085a1bbc162818100d20f1c09f80c506720cb40d882e2815b0b9c1698417005e00b63ad88510cea199a011c0e30e3e1cec36a829301be237c0de8203008a008c013802d07960f6c1cf8543015a1bbc162843f08721f7c4be83c6815b02b405f40ef87ca200a071c0e30f9e1f64263816481c71cec36a80e3005e099c14980df01db13cc235845101ca21d433381d7101e0f5c249897e81c70f9401740dd885a0eda05fc1630202173a05ec70d0c5a0d92016c8df079a00b405f40918e1a1f6400c819b0f0101ee386801f06c901ce08e811907f901360278640806f00a4026401f80e6007c01b8406803f007c048805b09aa243c0ce840105760932039c0370f4201ec0be8073019a108a039c07b003e00dc3d087bf00e602f44ac407380f605f4048801f00e625ec3e7846b006e1e8402d819701ba0954077835d05361d6c07683a501c60b1c16287dd0e3e109429c84f3076903b6174829108d1038e03d80370f42016c06e80ef06ba0a6c0be811304aa0e94163816080f707d400f807303ee1cec4bd87cf012211ac0cb86ef04e21d6c03d87bf075202dc13f87ef0b8101ee00f80370f420ecc03d80bd03fd01ee01b87a107ee038c0f3807a81bb210c1c48108817b064403dc3030fb101ce01b87a100b6007c0cb8269113603b439d87bf10860e241228109014a02f437782310c2a172c13f4037867e007c0cb809103ea044406f80ed01de0d7401b83db020e01ec0fb83350e7625ec3e780730f7e0e6407886310362216c38f82a901ba069a078c07b003e06f438f80370122065c08880df07b603b44bd87cf00e61efc1cc81f503ee1cec19a81a70fb2037630c863502de0a3a03dc11101da007c2b5807b038a06d400a407b822200dc2b5809107f20f6c06f801f032e1f343de8073866a22bc4bc85c2806f0444077833f003e065c04880dd00e60e2408181e701e2249403d80370f9a0f543de40f181ba01cc1c4883d0222040c0be817301da007c04881f503ee1bbc39d8335067e11440a987bf0fb2131c01b40dd803e0094100853111bd01ce08880ef06ba03b419f801f0122044c016807305d2020418081eb107a0a040c5827504e6098406e4073803e044c016811101de0d74076833f012207ac0c580730c6209d442d407383d6062c00f8113005a02940cb8091124a09c403980cd0196158c13081b108a203c2039c11101de0d7400f802d01da0cfc06e81bb03660d7c03940dd803e00b408880ed01ba158c139800880e708f403988b080130dac1b4835f077e00220c5c1130ad6024400f802d014a0444077835d01da037c0cb81f50d5a0f8c0fb8631066a1cec0c581b1036a216c22881a70e3e1f3c25286190c3a11ac31a85f308f6125426d81de81e30ddc07887bc84eb18c40da82a88223210c1c4828d022209d4017827510860e241468109067e0f141398132851f159c3ee427587b60a341fc827507290a3600f81fd00aa0ba4149427590860e24084856b0f7a09cc048801f005a09843768427014a0cd422888e684c302f400a424580b6209c08841eb876e08cc3ec417786de07fa071c389006a038c086411786de00ba082c78d0fb900be1db87d8803f09cc0f581170406082c082828f051a0c0408881090a5e00bc00f84cd091605dc0ffc1330f7d05de2a780a512b21e843ee8533072d007e297827304e209a404881770e761d6c3e781330f7e256437787d909a6159c3d087dd106e219c00f4177876e209c1544161904a1d6c14e87dc805f00bc0d2411786ba05dc0f580ef021202943f3826103fe045c06880c9005e122413483db04ae09c40b087230e6a1c4439886db05be20820b0c26304e2024417b876710621ef43e6853f035211ac0b0827e822f098c08b41eb809e07ac2b588de83d7))) (q (q (ReplayFast.packedGroup 6 0x1e003814702d1001e0a3808f000e061c019801b0f9d00ce27d83ce803700cc0478147030a1f740d6803d0222067c22885330d5a1e4c19f84f310a6199c33981d7101e172c2de82350f320a5c3a982710eb609fc0fd85bb043e006c1098211063e192c2f5857f029e0cdc1d883d8807b040c13487cf0ea6062c1934033828e06b400c87810066044402981df04da00f2019c147030a1f740c3808f000e142400c878101ee06b41fb8533094a00cc07a85cf0cce203c3cc82970a1a1d4c292839b11be0efc3d640338032051c3c0808f01062252003c08f0032051c3c08187035a12940c28057006609b40888007024100ce252808f028e00643c08185030e06b402b81f5021600cc1fb8071015a00f6137803c80e3051c252808f030e06b40c280190f02015c08881e1024100ce3e7836107ee1f740fa80bb02ee056419280ab015a01440c68439036a01c401941598c6209bc0888121852e24543a940bb87ee003c090811104d2034c46c834f0175048627985330a8e199c4078799052e143419d875282170fdc198818f020621ec066c1930375015e3ee810b00ae0e9c1b08533057a143419787990712020433c87f30b9e03d421c80cd02420a8c09d410b87ee0d5c15e83a10a66143419787990712020433c87f30216173c07a843902421052085c1590216173c07a41ad828e07d436a816d028e1b5414f81f0830f051c3ec4185828e1f6400c8147030d053607786d4828f023c2528846811f051c0c287d9033a07d40474147833a12940d68485065606940ce84a506da05340d681f5090e03f40a341ad86da0534252851b08610676355836d0f4212b43e7418589561e7a0b5c1e702c700641b6828f048d020e04180f7074a073c1744153887203d2013c0d10226009c1e5414b86da0edc1b2414388da13b423d407385560ab4107807281b3036407a412f84b20aca043c0130e1901ee11a841e80c7000c3ec404f8ac6013a001c0190b12000c1b78062808b0db43e6404186da1f6a001c00300c5004e1b680ae80070db400183f90f79000e0b58019129e150c1b688f90a6603cc0a98163008a11d40578013000601ec121864d001219cc07685b30b9609fc2a0803a8007150c1b688f900821d4416e875b00ea03b415a800280eb0db414b80ae80830db423a879f0d521e3c2a188f902a6058c409830d029603b42d98451008218ac3f98851136501061f182850a660064079824b08ba050c32680410cce19cc201808707e201d42ea880f0b9609fc3288799016a02a4097831f0afe0854157414b80f6000c17f841c808b150c1b688f902c603cc00987cd008a03d41a6836d029606743cf414b86da1aa43c780af08a214cc25583e3066a149c288850f030a069c226814b11c603e40b3819b87260ff20c2c4c30c3101161a6836d019a05f4491811301be01141e580af061e0c8c3cf84ab07c60cd430d81a682c7105c45d842d01e9054e1b68014823b033407a4119810603d2008c3230022030446c40f581ea1bba081c32307ee06b207ac36d0dd9023e17e836d113a023c08182f081b70d3400581010679035608f85a707c100e623584a900720cd412d849503b6136c1f440b982a60822057c0150e1500f6318800980120064000c0010ac600042b5804e801300f4004819b04da046406d80af050500f62b180098032002405780d504de258a004c26b076605ac3ad826d01ea014c004803d04de000c14181e301b608e40b180b90ca606141ed853f085a10ba07ac019023a09a407a41e78fb2018e00c866a80130024031404d809a018a0f1c2cf00c507260e4806283bf12dc03141d5843a0f7a0c7c18f00c5074620c8062839f097c0314085810a018a0e6c2b100c5072e1278062812b025403141c7843a20e2034c06900c5071610c806280d701ac03141bf84ae018a0dec21d03a106ee10e81cc80e30874038406f843a01ba0dbc22900c501b60368062836b08740e741af844e018a0b0c22b00c5056e10e82d081c313f403140d5836e018a057c1c700c5020e162806280a70afc031404f8f7a06bc3ed403582d61f6200ac7d9080a06d400a875b009e09ac4a1894d0466114417b804f01061b4c01a83730dda0aec0dd81610cce1e7c0eb833507c60f5a027c9b3002b253417b80150ea2007c369804f04d21ce2027c90f01fa1e7c05782f501c1005600a86ed129a0b74009804f01de08ca027c2850fb6250c136826f00a6056c1614015802a250401ac6d3003e1d4401a82b90eb6013c16e8012809f00d416383790fb500d617b82330cd60dbc369801f02fa253400980cd07f20b4c01a810d02260ac40aa804f07010056160826f04da035400a41bb8b9e19aa0dac7d9003219ac0d7c019035e1f620d9c21700c506c61128062835b034c1e5419b8596018a0c8c50300c506361d0805706b1062e16e820c830f159c3c0418388520ffa0b2c4fb10ca05920b9c1690f7e0dbc0164169803200bc3c04165890a24441888252807f00fc141416187ea135444c805b06420d5c1d1818307de030401a408d837e018a03cc38b0f4e01e4046815390b607ca08ec18d0d7d046613782a080130bdc15f826d046604641378009038e258a004c26f07660a0c01e800882330afc136818704de218c08c400981b60f0c004411986be0da41dd411181da1cea083c2dd10d9) (ReplayFast.packedGroup 6 0x1041848307060a1e5c29985830c321f92002c06b00a2001400bc013002d001617b8145000e00140358057006e0a64088404781ee0464023805f01c207140db8069024a04ba02fc04700da054c1c2405780d60146003811900a2044406c80ba80a30a94002400f823205640a781cb04b202040d980cb036d0016031809100a2001c08c8041028e007c138806b000604741e3826901ee0c0417682e905de01a401e80f502a604ac002800f00ad0146031809100d604740018147000e0464020804f00be014429980710e1a07341e382d300ee1d6c03f8417027a045415685d7112d01fe020885105ae199a03bc11d0006051c08c804704b2054c03480cd012a03d2038c297022101ae00c842080c71974001878c80a31d4c00186ba8033014400c866b022d017e0bb86d680a30dbc0204047807a04f4035810b04ee18c2021c1ef065e05f2020c1eb05c9009e2788026806f00240294029818a00a2012c013045a009201ac5b10515009600c8247004a02ba011c13704da008a010c00300a2237a003c021000e00d2013c43306261fa42a54021800e052a006c289020e06e4227817f0d15001e01380070032011403b8269064e062c0c0400782c6003400380ef012100360038091004e0034134829f0301006e055808f02b61d6a006c0270032091c09b81630a660114279836d000e0244055808f010e00dc3df801b07d603fc33386730cda19c42ea880f0c1e18bc00680a7004209f4011c09304de08da010c36d026e00dc3df80bd008a11ac1358533008a13cc3ad82dd04ca008c32d80710afa06ac18e80b1008e017c01040258ace0102003c063004e001c1348180800f00941e48041008a10b429985490cda18dc33985bd0cce175427980270156023c02181a1000e09242408143064e05040224043804a0f24020842d0a661524333880f06da0064123802700861efc01b82b500cb225c3ad4043879200ae1b78040804b0db40138019048e04dc11d8024804f0444013811f0025009e00c82470fb20444013816b00560edc02180450b9e19cc2e5866d0c6e16f4333842d0a6613cc0d480ab011e25dc05a80a9101e01142288799046a01940fd81990c020402032c80f043e08842708065026226641d7840e80871f6429980450032091c06e82428057005c05f80430222009c0b58019048e1f6404383b70032091c022853301321efc27981a90156023c2e7842d0cce19cc336866f0b9618dc4bb80a5016a02a405980ad02c201ec015847f06860d1407d407b901e0114236846f044611442bf807b0a79010e013816b017a005c04387d90032091c0c783b7008a11ac088853301321efc13184f30a8606a42e7842d0056199c339866d0ce205d425285cd0c7a172c31b862f104a016c18180b912ee11fc0e381d900fe029418783a701a2043c021833302ba037c1c884990aaa0a2a04cc4f3016e20d43098976804f044404d811f024604440b5809b0032091c3ec83b703ea039402288530ce6172c14b81810cda18dc33381d70f7e13cc055808f0032091c0798147019202b40ce81790a0a14ac0cc831912ee167404b809902de009c220416f87b6206a064c147104a032446f41238222026c08b811f854a000c048411782d6006408b8246813702bc0a58111024601042998013017a006412380af010e098c00b804510a602fc33386730cda051c2ea880f0b9618dc4bb836f0f7e0634056816f05f6026c3ad813f086a0bac12c805501a2071a04dc2dd020e05240dc817f055a23c4109831f0136047c2d6864e824700641238567015d035e0a98413027902ee141826f0175032e09182b28053035c3184025826e051c065826b050609b40de80250052042401e80f50822222a020c0410fb902ce179842307120944059415180b60bcc412842302a20d7405940d1800a03442da418f802e02fa0c2c0df0309063608e8422830f08fc05c418583b20a2a0c0c75306da1d42029c053006d013e004804f0da905f616a82cc808b01143e7406d826a01b401e4161872605820bbc0030fb902ce059838882830b740a0831b00e505d63ee87a10f9e04443a3863902dd05ce0fa801682db1d6c350809082c313d4215806506260dd20adc2dd0baa203c0bf81070cb606e410981018af61922033c2fd0202019a02cc35506a201641d140c980a20324089413985fa0db416482bd068e090428c84e5038104b6096815a81eb04e407a413b827603d209ec13d01e905660ba80f480d301a407a406b80d603d2064c0c901e9035e06b80f4829f060407a414782fa03d209fc2b901e904de16080f4818b031407a40cb819603d2036c06d01e904d621f80f4824f049c07a4125826e03d2091c13501e9048609280f48217048c07a40238a6e008a00dc36d0035036e17e80da81ab131c10340cd86da1422061c36d09f502ee00481d0809f002402740ad8f420db43cf40ab8d5a0db435440918daa0db4369408f8f260db43c7408386c6030a038c17f01aa0ab202bc1d30362086c0b0404f80321e0402981df101500f609f80f480371094147400780360064123800706da013a00dc173000f0064252808f028e1e0400384a90f9e1f6401e801a80870aec1a9403d864621f4081856711ba1b543ee804301220f340778033920a03d200dc01b032205ea00dc1f502da1b5442681e10199)) (q (ReplayFast.packedGroup 6 0xa14000800f01e6044400586ad0f261f743d080bd06e20f8c4d980050a6611440088335045e001a008c4f708520e4c34a4007800a149c287851108a20cd41f983fb0b4217a400885c10bda001c024834b07fa07e41e987948023001422883350baa075c40781490d9201440d3400b800a000435687930fba1e843ec853306e20f8c19a84510a4e1444287800b085a238c07c822f02ce057c0cd400b805a03dc29981470232002c180875b05a60ba42bb80690d0206dc2ed888e801f038c006c17300131e3400481110ea60a5c386400b805a003c13b8029008d00263df80090ea600043d087dd000a173c33381d707c60cd404e8287034d002600280bf0002005400d82630fba1e843a98533001a04fc08c875b0012002c20b813502a6214403c80750cce149440783dc801701b41318061028e04741e6803b001500263a98793040a076416e80090a660f8c43080350d0219e42ed87f30c9a060c43a400d800a098c0308147023a10d4169818700aa09643ad800d0022105c09a885100de199c2c780f4802300f41e6803b00dd0036002802d00ee06bc0ca8204801323c442e891e800300242b1800080131f642b3800183d60024001800100221b5c00688090f810036006800880230004004800d01de0dbc365400d80322274487804e80131f7400282bb001208b41fb87d9008a148402640098fba0534000c00900060024119800500120bdc15d800100320db401083f5009e01641b08363026a039a004c02f00121f741b787bf07ee0474039400980121f744b286d480131efc00482690daa005c011400981c620b40108009003a1f62004c06b005200cc01083cc800b002420280090ac60024202823300560014210400982d20f443ee822d000b001400180088017028c050813b02120224037400986ca1e341b2800b0f261f74004827b001a00bc3ec8533000a007c02f802701fa0af4008850d09d224043cc4027800a078446f400d801600343ec401180ae0754029400b8f260042002c027080a00dc02e889d0a6201ec00580050062069201bc02700ce03b400982970301009e3c983d1004e002436a8285054a02f2013c79307a2004200dc0270029004617287dd0fb201f40048753076e018c44a81970e1a016c03680970022173c33386730b9609fc05a82790035004602f81470022054c03a8071009600da008c451028e01b406082630022016c02f80410ea601fc1e68039010201c41c281fd0622042429281550716022c09d4081828e030404181210eb604ec16e828900de1a040c487f70b1a0612031c27b052e018c386404b83fa012a031c26300b6017c020807f00c600fc102820b02e2079402a8389061601bc04080c101d609e4094810d0782055c09d812d0869020e09f812701ae105203ec0c700130024076806784d20b9402e889d00f6009403e4009801209a4088400580ce001203fc083000901f609c800480230044002407b81b6001203bc08d000901d6061800480e7118c002407182ca0012036c97b000901ae067800480cb0354002406388360012030c2950009007643e8004800f001c00e405f854e001202ec2fd0009016e042800480af0d6c002405380fa0012027c05d0009013616c8004808b05ec002404391960012020c881000900fe244800480770ca400240398906001201bc485000900b60c88004804f131c002402583860012010c323000900662648004801b00141538191090a07240d240098fba0b940f580050222002402786d501a6040c29986ad0ea609ac3d0875b05ba006409b842d0042153427b84ef001a18a41f1845110c21acc34085db00e500362ea880f00190086216875b05ba1ab429986670cde17544078061020e0ab40dc817f051223c4109811b0bee0e1c00d84f7062a0dd200cc00504de00fa004c009002f0a7c3a94009800a044438682f91102202a003c475000b0b9400287930ac600143c980030d82001c00480ed005a00da002c0190842009c17281050042011401282690222005c0d18005008214cc21685cf0076199c336867103ae18f431b862f0f0e13c402187a10632114401c83408087009401082690222005c15286d5008200142e786730b9601140d1842d0a6600ec187827f014a2362010c021004f000c026809080430b94082802504d204440028045002e068c02686d504e21d6c02085cf0ce6172c13f80a9016a19b431b8667101e14fc35687d900421e840ce802700f611ec3f784eb08a20ebc4cc4021808a0b941348111002e068c00280410b9e19cc2e5827f014a006441280210226010c1c4404d804a09a4088802d854a005a012c019005a001c3df800901da1d2c0208297004900b60c08053022201d40298111052e0b943c6870d000a01043ee85cf0cce19c4407862f005a01943d0800500821f74216853305ca001c0df80f100ad00b60298111000a1f7402085cf05321b54333880f005a1c34032805b05ca001c0df804101e20f1c2698303009a061c42d81950c620acc04f882e805b0604029811100be018c029811100be00b2031c00306920a6436b405f800a0104299842d0b9e199c338880f0c5e0a5c14c80130daa1c3403282e5000e06fc00c804101e209dc09981510f42015e1f188cc80a7001c0048753009e0b9414f805280a30ec40744005800a0b9201bc7430d82) (ReplayFast.packedGroup 2 0xb94001826903d600040038181000609ac3ad800503ba11441e98896800f001c0028003010e09bc01280af0036019401f826d0615001e05780870302000c135804303b205b2001c0090006001a000c0010159002600380ed06da1b4c1528012800f07ac3c689a90f1a1efc002800d0012)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h43 h56 h58 h60 h63 h64 h89 h92 h122 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1012,Z2269,Z3670⟩,⟨(R u71 (R Z333 u69 69) 71),Z1331,(R Z2567 u58 58),Z3886⟩,⟨Z568,(R Z1653 u92 92),Z2791,Z3988⟩,⟨Z798,(R u101 Z1940 101),Z3324,(R Z4076 u60 60)⟩⟩,⟨⟨Z61,(R Z1102 u30 30),Z2339,Z3724⟩,⟨(R u89 (R u65 Z427 65) 89),(R u28 Z1405 28),(R (R Z2644 u113 113) u123 123),Z3922⟩,⟨Z629,Z1749,(R u128 Z2899 128),Z4017⟩,⟨Z877,Z2056,Z3424,(R Z4111 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1174 71),Z2374,Z3787⟩,⟨Z470,Z1538,Z2683,Z3946⟩,⟨(R u7 Z710 7),Z1819,(R u57 Z3123 57),Z4035⟩,⟨Z904,Z2154,Z3563,Z4138⟩⟩,⟨⟨Z261,Z1225,(R Z2460 u64 64),Z3861⟩,⟨(R u43 Z500 43),(R u63 Z1569 63),(R u37 Z2716 37),Z3965⟩,⟨Z768,(R u101 Z1891 101),(R u128 Z3302 128),Z4058⟩,⟨Z940,(R u43 Z2227 43),Z3613,Z940⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1021 u92 92),(R u37 Z2281 37),Z3696⟩,⟨(R u71 Z361 71),(R u28 Z1349 28),(R (R Z2591 u113 113) u122 122),Z3899⟩,⟨(R Z593 u92 92),(R u37 (R u1 Z1678 1) 37),Z2795,Z3994⟩,⟨Z808,(R u37 (R u7 Z1974 7) 37),Z3337,Z4090⟩⟩,⟨⟨(R u65 Z67 65),Z1126,Z2343,Z3758⟩,⟨Z446,Z1447,Z2651,(R Z3931 u56 56)⟩,⟨Z638,Z1755,(R u57 Z2924 57),Z4021⟩,⟨Z882,(R u57 (R u43 Z2067 43) 57),Z3445,Z4122⟩⟩,⟨⟨Z160,Z1194,Z2379,Z3820⟩,⟨Z477,Z1543,Z2687,Z3950⟩,⟨(R u7 Z720 7),Z1840,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4040⟩,⟨Z909,(R (R Z2166 u105 105) u122 122),Z3569,(R Z4150 u60 60)⟩⟩,⟨⟨Z287,(R u121 (R u89 Z1265 89) 121),(R u128 Z2481 128),Z3874⟩,⟨Z514,Z1581,Z2753,Z3974⟩,⟨Z774,(R u101 Z1898 101),(R u128 Z3307 128),(R Z4062 u60 60)⟩,⟨Z950,Z2234,Z3632,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1028,(R u101 Z2311 101),Z3712⟩,⟨(R u71 Z369 71),Z1384,Z2595,Z3905⟩,⟨(R Z597 u92 92),Z1723,(R u63 Z2824 63),Z3999⟩,⟨(R u65 Z840 65),Z2011,Z3359,(R Z4096 u56 56)⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1141 7),Z2348,Z3763⟩,⟨Z455,Z1487,Z2675,Z3936⟩,⟨Z657,Z1763,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4025⟩,⟨Z891,(R u57 (R u43 Z2080 43) 57),Z3467,(R Z4127 u60 60)⟩⟩,⟨⟨Z182,Z1213,(R u63 (R u43 Z2388 43) 63),Z3825⟩,⟨Z481,Z1551,Z2691,Z3955⟩,⟨(R u71 Z736 71),Z1865,(R u128 Z3200 128),(R Z4046 u56 56)⟩,⟨Z913,(R (R u43 Z2191 43) u59 59),Z3578,Z4156⟩⟩,⟨⟨(R Z297 u69 69),(R u121 (R u89 Z1274 89) 121),(R u57 Z2499 57),Z3878⟩,⟨(R Z545 u107 107),Z1590,Z2770,Z3978⟩,⟨Z779,(R u37 Z1907 37),(R u128 (R Z3311 u127 127) 128),Z4067⟩,⟨Z964,Z2260,Z3654,Z964⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1058,Z2330,Z3718⟩,⟨(R u1 Z389 1),(R u28 Z1397 28),(R Z2620 u59 59),Z3910⟩,⟨Z602,Z1728,(R Z2856 u127 127),Z4010⟩,⟨Z868,(R Z2035 u56 56),Z3386,Z4100⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1163 71),Z2362,Z3780⟩,⟨Z460,Z1529,Z2679,Z3942⟩,⟨Z699,(R Z1813 u107 107),(R u57 Z3112 57),(R Z4030 u56 56)⟩,⟨Z899,(R Z2140 u58 58),Z3501,Z4134⟩⟩,⟨⟨Z186,Z1221,Z2435,Z3837⟩,⟨Z485,(R u63 Z1562 63),Z2696,Z3960⟩,⟨(R u71 Z749 71),Z1870,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4051⟩,⟨Z917,(R (R u43 Z2196 43) u59 59),Z3593,(R (R Z4162 u56 56) u60 60)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 (R u89 Z1280 89) 121),(R Z2562 u58 58),Z3882⟩,⟨(R u28 Z552 28),(R u28 Z1612 28),(R Z2776 u56 56),Z3984⟩,⟨Z791,(R u101 Z1934 101),Z3318,Z4072⟩,⟨(R u28 Z978 28),Z2265,Z3663,(R u28 Z978 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1017 u92 92),(R Z2270 u107 107),Z3675⟩,⟨(R u7 Z339 7),(R (R Z1340 u92 92) u122 122),Z2586,Z3895⟩,⟨Z573,(R u37 (R u1 Z1666 1) 37),Z2792,Z3989⟩,⟨Z801,(R u37 (R u7 Z1962 7) 37),Z3327,Z4077⟩⟩,⟨⟨(R u65 Z63 65),Z1117,Z2340,Z3733⟩,⟨(R u89 (R u65 Z430 65) 89),(R u28 Z1406 28),(R (R Z2646 u113 113) u123 123),Z3926⟩,⟨Z631,Z1752,(R u128 Z2900 128),Z4018⟩,⟨Z879,Z2058,Z3427,Z4112⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1177,Z2375,Z3789⟩,⟨Z472,Z1539,Z2684,Z3947⟩,⟨(R u7 Z713 7),Z1830,Z3158,Z4036⟩,⟨Z905,Z2156,Z3564,Z4147⟩⟩,⟨⟨Z264,Z1226,(R Z2461 u64 64),Z3866⟩,⟨(R u43 Z503 43),(R u63 Z1572 63),(R u37 Z2719 37),Z3967⟩,⟨Z771,(R u101 Z1892 101),(R u128 Z3303 128),Z4059⟩,⟨Z945,(R u43 Z2228 43),Z3615,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1022 u92 92),(R u37 Z2285 37),Z3707⟩,⟨(R u71 Z364 71),(R (R Z1367 u25 25) u59 59),(R (R Z2592 u113 113) u122 122),Z3900⟩,⟨Z594,(R u101 (R u65 Z1692 65) 101),Z2797,(R Z3995 u56 56)⟩,⟨Z811,(R u101 (R u71 Z1988 71) 101),Z3338,Z4093⟩⟩,⟨⟨(R u65 Z68 65),Z1128,Z2344,Z3759⟩,⟨Z450,(R (R Z1469 u25 25) u30 30),Z2657,(R Z3932 u56 56)⟩,⟨(R Z651 u69 69),Z1758,(R u57 Z2926 57),Z4022⟩,⟨Z883,(R u57 Z2070 57),Z3446,(R Z4124 u56 56)⟩⟩,⟨⟨Z162,Z1196,Z2381,Z3821⟩,⟨Z478,Z1544,Z2688,Z3951⟩,⟨(R u7 Z722 7),Z1842,(R (R Z3183 u30 30) u58 58),Z4041⟩,⟨Z910,(R (R Z2167 u105 105) u122 122),Z3570,Z4151⟩⟩,⟨⟨Z290,(R u121 (R u89 Z1268 89) 121),(R u57 Z2490 57),Z3875⟩,⟨Z520,Z1582,Z2758,Z3975⟩,⟨Z776,(R u101 Z1899 101),(R u128 Z3308 128),Z4063⟩,⟨Z952,Z2236,Z3645,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1032,(R u101 Z2317 101),Z3713⟩,⟨(R u71 Z370 71),(R (R Z1392 u92 92) u123 123),Z2600,Z3906⟩,⟨(R Z598 u92 92),Z1724,(R Z2829 u56 56),Z4000⟩,⟨(R u89 (R u65 Z845 65) 89),Z2022,Z3382,(R Z4097 u60 60)⟩⟩,⟨⟨Z87,(R u7 Z1145 7),Z2349,Z3775⟩,⟨Z456,(R Z1497 u125 125),Z2676,Z3939⟩,⟨Z659,Z1765,(R u63 (R u57 Z3106 57) 63),Z4027⟩,⟨Z892,Z2117,Z3469,Z4128⟩⟩,⟨⟨Z183,Z1215,(R u63 Z2392 63),Z3830⟩,⟨Z482,Z1553,Z2692,(R Z3956 u56 56)⟩,⟨(R u71 Z739 71),Z1867,(R (R Z3209 u122 122) u125 125),(R Z4047 u60 60)⟩,⟨Z914,(R (R u43 Z2193 43) u59 59),Z3579,(R Z4158 u56 56)⟩⟩,⟨⟨(R Z298 u69 69),(R u121 (R u89 Z1276 89) 121),(R u57 Z2503 57),Z3879⟩,⟨Z546,Z1591,Z2771,Z3981⟩,⟨Z785,(R u37 Z1913 37),(R u128 (R Z3314 u127 127) 128),Z4068⟩,⟨Z969,Z2262,Z3656,Z969⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1075 u69 69),Z2332,Z3719⟩,⟨(R u1 Z392 1),(R u28 Z1399 28),(R (R Z2641 u113 113) u123 123),Z3914⟩,⟨Z605,Z1731,(R u128 Z2887 128),Z4011⟩,⟨Z869,Z2049,Z3390,Z4105⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1165 71),Z2366,Z3782⟩,⟨Z462,Z1532,Z2680,Z3943⟩,⟨Z700,Z1814,(R u63 (R u57 Z3116 57) 63),(R Z4031 u60 60)⟩,⟨Z901,(R Z2141 u58 58),Z3531,Z4135⟩⟩,⟨⟨Z187,Z1222,(R Z2456 u64 64),Z3840⟩,⟨Z486,(R u63 Z1563 63),(R u37 Z2703 37),Z3962⟩,⟨(R u71 Z751 71),(R u37 (R Z1888 u5 5) 37),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4053⟩,⟨Z921,Z2223,Z3596,(R Z4163 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),Z1288,(R Z2563 u58 58),Z3883⟩,⟨(R u28 Z554 28),(R (R Z1630 u30 30) u64 64),Z2780,Z3985⟩,⟨Z795,(R u101 Z1936 101),Z3319,Z4073⟩,⟨(R u28 Z988 28),Z2266,Z3665,(R u28 Z988 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1018 u92 92),(R Z2274 u107 107),Z3689⟩,⟨(R u7 Z341 7),Z1341,(R (R Z2588 u113 113) u122 122),Z3896⟩,⟨Z577,(R u37 (R u1 Z1672 1) 37),Z2793,Z3990⟩,⟨Z802,(R u37 (R u7 Z1971 7) 37),Z3328,Z4080⟩⟩,⟨⟨(R u65 Z64 65),Z1123,Z2341,Z3746⟩,⟨Z440,(R u28 Z1408 28),Z2647,Z3929⟩,⟨Z632,Z1753,Z2908,Z4019⟩,⟨Z880,Z2059,Z3437,Z4115⟩⟩,⟨⟨Z141,Z1182,Z2376,Z3791⟩,⟨Z473,Z1540,Z2685,Z3948⟩,⟨(R u7 Z714 7),Z1832,(R (R Z3179 u58 58) u64 64),Z4037⟩,⟨Z906,Z2161,Z3566,Z4148⟩⟩,⟨⟨Z267,Z1227,(R u128 Z2473 128),Z3868⟩,⟨(R u43 Z509 43),Z1574,(R u101 Z2729 101),Z3971⟩,⟨Z772,(R u101 Z1895 101),(R u128 Z3304 128),Z4060⟩,⟨Z947,(R u43 Z2230 43),Z3619,Z947⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1023,(R u37 Z2294 37),Z3708⟩,⟨(R u71 Z367 71),(R u89 Z1378 89),(R Z2593 u122 122),Z3903⟩,⟨(R Z595 u92 92),(R u101 (R u65 Z1698 65) 101),Z2806,(R Z3996 u60 60)⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z1997 71) 101),Z3339,Z4094⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1135 7),Z2345,Z3760⟩,⟨Z452,(R (R Z1470 u25 25) u30 30),Z2663,(R Z3933 u60 60)⟩,⟨Z652,Z1760,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),Z4023⟩,⟨Z884,(R u57 Z2074 57),Z3447,(R Z4125 u56 56)⟩⟩,⟨⟨Z179,(R Z1205 u56 56),(R u43 Z2383 43),Z3823⟩,⟨Z479,Z1545,Z2689,Z3953⟩,⟨(R u7 Z723 7),Z1843,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4043⟩,⟨Z911,(R (R Z2168 u105 105) u122 122),Z3572,(R Z4154 u56 56)⟩⟩,⟨⟨Z293,(R u121 (R u89 Z1270 89) 121),(R u57 Z2493 57),Z3876⟩,⟨Z522,Z1584,Z2760,(R Z3976 u56 56)⟩,⟨Z777,(R u101 (R Z1904 u69 69) 101),(R u128 Z3309 128),Z4065⟩,⟨Z958,Z2238,Z3652,Z958⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1041,(R (R Z2325 u105 105) u125 125),Z3715⟩,⟨Z386,(R u28 Z1395 28),(R Z2615 u59 59),Z3907⟩,⟨Z599,Z1725,Z2833,Z4002⟩,⟨(R u65 Z849 65),Z2029,Z3384,(R Z4098 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1149 7),Z2351,Z3776⟩,⟨Z457,Z1527,Z2677,Z3940⟩,⟨Z680,(R u43 Z1773 43),(R u57 Z3110 57),Z4028⟩,⟨Z894,Z2126,Z3488,Z4129⟩⟩,⟨⟨Z184,Z1217,(R u63 (R u43 Z2394 43) 63),Z3833⟩,⟨Z483,(R u63 Z1557 63),Z2693,(R Z3957 u60 60)⟩,⟨(R u71 Z742 71),Z1868,(R u63 Z3231 63),Z4048⟩,⟨Z915,(R (R u43 Z2194 43) u59 59),Z3589,(R Z4159 u60 60)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 (R u89 Z1277 89) 121),Z2541,Z3880⟩,⟨Z547,(R Z1603 u127 127),Z2772,Z3982⟩,⟨Z787,Z1931,(R u128 (R Z3315 u127 127) 128),Z4069⟩,⟨Z970,Z2263,Z3658,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1076,Z2333,Z3721⟩,⟨(R u1 Z398 1),(R u28 Z1400 28),(R (R Z2642 u113 113) u123 123),Z3916⟩,⟨Z609,Z1732,Z2889,(R Z4013 u56 56)⟩,⟨Z873,Z2054,Z3412,Z4107⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1167 71),Z2368,Z3784⟩,⟨Z467,Z1533,Z2681,Z3944⟩,⟨Z701,(R Z1817 u107 107),(R u63 (R u57 Z3117 57) 63),Z4032⟩,⟨Z902,(R Z2142 u58 58),Z3534,(R Z4136 u56 56)⟩⟩,⟨⟨Z188,Z1223,(R Z2458 u64 64),Z3841⟩,⟨Z491,(R u63 Z1566 63),(R u37 Z2706 37),Z3963⟩,⟨Z758,(R u101 Z1889 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4054⟩,⟨Z926,(R u43 Z2224 43),Z3608,(R Z4165 u60 60)⟩⟩,⟨⟨(R u71 Z328 71),(R u28 Z1302 28),(R Z2565 u58 58),Z3884⟩,⟨(R u28 Z558 28),(R u128 Z1641 128),Z2783,Z3986⟩,⟨Z796,(R u101 Z1937 101),Z3321,Z4074⟩,⟨Z999,Z2267,Z3666,Z999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1020 u92 92),Z2276,Z3690⟩,⟨(R u7 Z343 7),(R u28 Z1347 28),(R (R Z2589 u113 113) u122 122),Z3898⟩,⟨Z581,(R u37 (R u1 Z1677 1) 37),Z2794,Z3992⟩,⟨Z803,(R u37 (R u7 Z1973 7) 37),Z3333,Z4086⟩⟩,⟨⟨(R u65 Z65 65),Z1124,Z2342,Z3756⟩,⟨Z444,(R u28 Z1411 28),Z2650,Z3930⟩,⟨Z635,Z1754,(R u57 Z2923 57),Z4020⟩,⟨Z881,Z2061,Z3443,Z4119⟩⟩,⟨⟨Z152,Z1184,Z2378,Z3816⟩,⟨Z476,Z1542,Z2686,Z3949⟩,⟨(R u7 Z716 7),Z1839,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4038⟩,⟨Z907,(R (R Z2164 u105 105) u122 122),Z3568,(R Z4149 u56 56)⟩⟩,⟨⟨Z284,Z1232,(R u128 Z2477 128),Z3873⟩,⟨(R u43 Z512 43),Z1580,(R u101 Z2736 101),Z3973⟩,⟨Z773,(R u101 Z1896 101),(R u128 Z3305 128),(R Z4061 u56 56)⟩,⟨Z948,(R u43 Z2232 43),Z3620,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1025,Z2299,Z3710⟩,⟨(R u71 Z368 71),(R u89 Z1381 89),Z2594,Z3904⟩,⟨(R Z596 u92 92),Z1712,(R u63 Z2817 63),Z3997⟩,⟨(R u1 Z830 1),(R u101 (R u71 Z2000 71) 101),Z3341,(R Z4095 u56 56)⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1139 7),Z2346,Z3762⟩,⟨Z453,(R (R Z1472 u25 25) u30 30),Z2674,(R Z3934 u60 60)⟩,⟨Z653,Z1761,(R u128 Z3095 128),Z4024⟩,⟨Z887,(R u57 (R u43 Z2076 43) 57),Z3449,(R Z4126 u60 60)⟩⟩,⟨⟨Z181,Z1210,(R u63 Z2385 63),Z3824⟩,⟨Z480,Z1546,Z2690,Z3954⟩,⟨Z728,Z1848,(R u128 Z3199 128),Z4044⟩,⟨Z912,(R Z2169 u122 122),Z3575,(R Z4155 u60 60)⟩⟩,⟨⟨(R Z296 u69 69),(R u121 (R u89 Z1271 89) 121),(R u57 Z2497 57),Z3877⟩,⟨Z525,Z1585,Z2762,(R Z3977 u60 60)⟩,⟨Z778,(R u37 Z1906 37),(R u128 Z3310 128),Z4066⟩,⟨Z961,Z2241,Z3653,Z961⟩⟩⟩,⟨⟨⟨Z35,Z1051,Z2329,Z3716⟩,⟨Z387,(R u28 Z1396 28),(R Z2618 u59 59),Z3909⟩,⟨Z600,Z1726,Z2839,Z4008⟩,⟨Z864,(R Z2034 u56 56),Z3385,Z4099⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1161 71),Z2356,Z3778⟩,⟨Z459,Z1528,Z2678,Z3941⟩,⟨Z687,Z1788,(R u57 Z3111 57),Z4029⟩,⟨Z895,(R Z2138 u58 58),Z3500,Z4133⟩⟩,⟨⟨Z185,Z1219,(R u63 (R u43 Z2401 43) 63),Z3835⟩,⟨Z484,(R u63 Z1560 63),Z2694,Z3958⟩,⟨(R u71 Z745 71),Z1869,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4050⟩,⟨Z916,(R (R u43 Z2195 43) u59 59),Z3591,Z4160⟩⟩,⟨⟨(R u71 Z320 71),(R u121 (R u89 Z1279 89) 121),Z2560,Z3881⟩,⟨(R u28 Z549 28),Z1606,Z2773,Z3983⟩,⟨Z790,(R u101 Z1932 101),Z3317,Z4070⟩,⟨Z973,Z2264,Z3661,Z973⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1098 u30 30),Z2335,Z3722⟩,⟨(R u65 Z424 65),(R u28 Z1402 28),(R Z2643 u113 113),Z3920⟩,⟨(R Z621 u5 5),Z1737,(R u128 Z2896 128),(R Z4014 u60 60)⟩,⟨Z875,Z2055,Z3415,(R Z4110 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1172 71),Z2373,Z3786⟩,⟨Z469,Z1537,Z2682,Z3945⟩,⟨Z704,Z1818,(R u63 (R u57 Z3118 57) 63),Z4034⟩,⟨Z903,(R Z2143 u58 58),Z3550,(R Z4137 u60 60)⟩⟩,⟨⟨Z259,Z1224,(R Z2459 u64 64),Z3854⟩,⟨Z493,(R u63 Z1568 63),(R u37 Z2710 37),Z3964⟩,⟨Z762,(R u101 Z1890 101),(R u128 Z3301 128),Z4056⟩,⟨Z938,(R u43 Z2225 43),Z3610,Z938⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1313 u25 25) u30 30) u58 58),(R Z2566 u58 58),Z3885⟩,⟨(R u28 Z562 28),(R u128 Z1648 128),Z2790,Z3987⟩,⟨Z797,(R u101 Z1938 101),Z3322,(R Z4075 u56 56)⟩,⟨Z1003,Z2268,Z3668,Z1003⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
