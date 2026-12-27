import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2443309 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349643374616) (lf 57349) (lf 57349)) (lf 55528088969251) (lf 140200551866527) (lf 9150666052578913616040)) (node (node (lf 9887797121271134789636) (lf 13893025846) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 216195324652584968) (lf 1925325) (lf 62129789829168)) (node (node (lf 10182836931263069331460) (lf 139653412798566) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 12819226791) (lf 48384350666774) (lf 3211535)) (node (lf 121506572230797) (lf 104465886920854) (lf 6913040483) (lf 3195229))) (node (node (node (lf 4630683653) (lf 136349911810076) (lf 4630683653) (lf 4630683653)) (lf 125905424130211) (lf 11953832472922519257092) (lf 59930565189677)) (node (node (lf 253959) (lf 131953878499386) (lf 253959) (lf 253959)) (lf 8560118009301034123400) (lf 14027432077) (lf 136904768684216)) (node (lf 30238650343447) (lf 132503030849709) (lf 16711885001) (lf 3293473)) (node (lf 6375596055) (lf 12416524441) (lf 130307766132901) (lf 3219847))) (node (node (node (lf 319495) (lf 139649252048936) (lf 319495) (lf 319495)) (lf 8412490009117514285188) (lf 98531217821735768159698950) (lf 132507057627309)) (node (node (lf 2214731785) (lf 131954818023496) (lf 2214731785) (lf 2214731785)) (lf 1053944579064422562) (lf 53331750395977) (lf 69826438225983)) (node (lf 396334361072549908) (lf 3557187603) (lf 6510321693) (lf 3211569)) (node (lf 53328528777233) (lf 3959857197) (lf 60480052314150) (lf 1105987))) (node (node (node (lf 79791760605864921497911300) (lf 102266661453876) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 100616656707747) (lf 114912455598217) (lf 110620845065368920025317422)) (node (node (lf 14027202705) (lf 15301640278) (lf 14027202705) (lf 14027202705)) (lf 1062944631225090188) (lf 132505178546321) (lf 3187075)) (node (lf 10404369013426501156891) (lf 34638307680295) (lf 105784551419033653416149022) (lf 3195205)) (node (lf 15100813465) (lf 69823216672815) (lf 136904835915945) (lf 17046683655)))) (node (node (node (node (lf 286739) (lf 98966515908636) (lf 286739) (lf 286739)) (lf 24741763391493) (lf 1564849) (lf 7449960547)) (node (node (lf 112710479126669) (lf 126456051843126) (lf 112710479126669) (lf 112710479126669)) (lf 26391030841352) (lf 5436448837) (lf 16175194321)) (node (lf 99516071190661) (lf 1450033) (lf 66526963769431) (lf 3326223)) (node (lf 990879889489084564) (lf 136901614297269) (lf 6913024035) (lf 3277151))) (node (node (node (lf 11074084997) (lf 100066832859176) (lf 11074084997) (lf 11074084997)) (lf 99517413531813) (lf 15369576645) (lf 62129722662957)) (node (node (lf 9961593105864873607174) (lf 1695811) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10994736874783114616866) (lf 15906480269) (lf 1007675)) (node (lf 47832446984211) (lf 97318390276241) (lf 136903761928345) (lf 3309861)) (node (lf 12819112095) (lf 9150418326558640242840) (lf 1062977070777794724) (lf 10470088732))) (node (node (node (lf 1368199) (lf 11543273516) (lf 1368199) (lf 1368199)) (lf 25841275035683) (lf 1646665) (lf 1067481769849749676)) (node (node (lf 5436088337) (lf 1695830) (lf 5436088337) (lf 5436088337)) (lf 7315267629) (lf 62128917192777) (lf 69826371108926)) (node (lf 119307817394327) (lf 3959840787) (lf 15101304989) (lf 3244349)) (node (lf 88521357631641) (lf 483357) (lf 1071984270166769830) (lf 1695879))) (node (node (node (lf 92919001325701) (lf 13893009460) (lf 92919001325701) (lf 92919001325701)) (lf 127005875314855) (lf 8560226109437932765320) (lf 132507192058031)) (node (node (lf 3422724115) (lf 17046683734) (lf 3422724115) (lf 3422724115)) (lf 4228259887) (lf 1777861) (lf 3260675)) (node (lf 12483543195) (lf 34088551858214) (lf 139652943691934) (lf 3227975)) (node (lf 2617548835) (lf 12819325111) (lf 136904835899593) (lf 94568200896536)))) (node (node (node (node (lf 1335429) (lf 109961632350236) (lf 1335429) (lf 1335429)) (lf 55528088969221) (lf 1450145) (lf 16040960235)) (node (node (lf 112711552835717) (lf 12482797626) (lf 112711552835717) (lf 112711552835717)) (lf 128104447402149) (lf 6241755205) (lf 8892402629997261095088)) (node (lf 10537312389) (lf 26941055115281) (lf 66526426882073) (lf 3277077)) (node (lf 1302559) (lf 101717107875993) (lf 59930162520101) (lf 3342691))) (node (node (node (lf 13221601413) (lf 11274936360) (lf 13221601413) (lf 13221601413)) (lf 125906229469349) (lf 13758931077) (lf 7315693613)) (node (node (lf 1695889) (lf 15435874371) (lf 1695889) (lf 1695889)) (lf 102816082665643) (lf 647239) (lf 8255266875)) (node (lf 86871620378758) (lf 132503030833297) (lf 6376087579) (lf 3309863)) (node (lf 12819095703) (lf 4228341787) (lf 1892455) (lf 11543830572))) (node (node (node (lf 22541666164741) (lf 11543429164) (lf 22541666164741) (lf 22541666164741)) (lf 56628003282983) (lf 44535120437257) (lf 69826572574827)) (node (node (lf 10805715085) (lf 15435874383) (lf 10805715085) (lf 10805715085)) (lf 97318390292621) (lf 101553310987325458780586000) (lf 2089209)) (node (lf 7969714099905612644488) (lf 29140413874196) (lf 53332690034775) (lf 3162431)) (node (lf 15100813471) (lf 368669) (lf 132506789404901) (lf 15301640199))) (node (node (node (lf 110511187435657) (lf 126455917625396) (lf 110511187435657) (lf 110511187435657)) (lf 6715398561535624495238) (lf 647245) (lf 9372026984762365821102)) (node (node (lf 1220629) (lf 136354475212896) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 14832836805) (lf 3350935)) (node (lf 2214830101) (lf 279253416822489110) (lf 53332689952801) (lf 3244363)) (node (lf 3615787041520735256611) (lf 12819292335) (lf 136905372803241) (lf 10201096216)))) (node (node (node (node (lf 1409359877) (lf 123155772080156) (lf 1409359877) (lf 1409359877)) (lf 88253503491431971867082756) (lf 811075) (lf 1941613)) (node (node (lf 918828892453707908) (lf 12482953274) (lf 918828892453707908) (lf 918828892453707908)) (lf 6789194545579406164104) (lf 3984911095072614285324) (lf 8188084274)) (node (lf 1237015) (lf 11215841098488869093392) (lf 66526426767385) (lf 3326231)) (node (lf 2080595991) (lf 12416622745) (lf 55531914428452) (lf 3309935))) (node (node (node (lf 7231862348606289805445) (lf 125355600674856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565637) (lf 1630279) (lf 132507057873069)) (node (node (lf 1695903) (lf 13893173320) (lf 1695903) (lf 1695903)) (lf 102816082649251) (lf 1695943) (lf 893021)) (node (lf 13745439023113) (lf 8855234388183685070992) (lf 53332555816989) (lf 3260715)) (node (lf 53328528793629) (lf 12752216218) (lf 61029808136231) (lf 12214919222))) (node (node (node (lf 40133852274697) (lf 131952938975276) (lf 40133852274697) (lf 40133852274697)) (lf 88858040197222780681601030) (lf 396360752573218824) (lf 69826572574767)) (node (node (lf 11879456905) (lf 16644694136) (lf 11879456905) (lf 11879456905)) (lf 130303739125901) (lf 114912724066449) (lf 2040033)) (node (lf 7969822190145161560200) (lf 12349513876) (lf 53332690001951) (lf 3309887)) (node (lf 10805813393) (lf 34638576148511) (lf 136905372803303) (lf 16107044871))) (node (node (node (lf 7379454313395251101828) (lf 102266795671606) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26940786663461) (lf 876623) (lf 62129856946225)) (node (node (lf 29139004497941) (lf 136354743648356) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 48934106488855) (lf 3326217)) (node (lf 88521223397525) (lf 104465954168998) (lf 436900846807679008) (lf 3178833)) (node (lf 93469629776035) (lf 17114325151) (lf 9150666052579048063144) (lf 123155503644696))))) (node (node (node (node (node (lf 155653) (lf 139648178307096) (lf 155653) (lf 155653)) (lf 55528357404707) (lf 140200551833775) (lf 1925227)) (node (node (lf 86321394720901) (lf 12214517814) (lf 86321394720901) (lf 86321394720901)) (lf 26391030841380) (lf 1925327) (lf 62129789599792)) (node (node (lf 86321931657349) (lf 136355548954736) (lf 86321931657349) (lf 86321931657349)) (lf 16040452263) (lf 423386749323493398) (lf 3244303)) (node (lf 121506572181645) (lf 12416639157) (lf 7181475939) (lf 3277149))) (node (node (node (lf 4630814725) (lf 139648446742556) (lf 4630814725) (lf 4630814725)) (lf 99517413499043) (lf 11953940561512599404548) (lf 7315742765)) (node (node (lf 385055) (lf 136351925076026) (lf 385055) (lf 385055)) (lf 8560118009301034107016) (lf 13758931085) (lf 1040507)) (node (lf 47830836387863) (lf 11879702697) (lf 14564270233) (lf 3178789)) (node (lf 6375858207) (lf 16711622825) (lf 128108474179749) (lf 10200743943))) (node (node (node (lf 581639) (lf 98967589650476) (lf 581639) (lf 581639)) (lf 8412526037914533249156) (lf 113263121064070) (lf 130307497500845)) (node (node (lf 3288473609) (lf 136352864600136) (lf 3288473609) (lf 3288473609)) (lf 1417261) (lf 62127843418185) (lf 69827176546398)) (node (lf 396330512580509704) (lf 3959873587) (lf 6241755165) (lf 3309873)) (node (lf 53328528744465) (lf 3959857181) (lf 128108608413863) (lf 13422878792))) (node (node (node (lf 84122371432581) (lf 12080144436) (lf 84122371432581) (lf 84122371432581)) (lf 127004935774371) (lf 128106595131529) (lf 110621361574202983892762670)) (node (node (lf 7674638256168252833928) (lf 15435874390) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062946280693858444) (lf 8855446076609906966728) (lf 3195139)) (node (lf 10404369013426501148690) (lf 34638307680279) (lf 105785658228184424664121374) (lf 3227973)) (node (lf 15100813457) (lf 69823216672799) (lf 128108608430249) (lf 17046757502)))) (node (node (node (node (lf 548883) (lf 100066027552796) (lf 548883) (lf 548883)) (lf 55528357437477) (lf 1564833) (lf 8255299691)) (node (node (lf 112711552868493) (lf 131953610063926) (lf 112711552868493) (lf 112711552868493)) (lf 26391030824968) (lf 6241787981) (lf 16175177961)) (node (lf 10268876933) (lf 26941189365801) (lf 53332287348761) (lf 3178773)) (node (lf 990879889489084556) (lf 12416639145) (lf 106993846205060452603936802) (lf 3318163))) (node (node (node (lf 13221568645) (lf 102265856147496) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 13490495621) (lf 7584194637)) (node (node (lf 1187975) (lf 704579) (lf 1187975) (lf 1187975)) (lf 10994736881380318609451) (lf 8707854109071898083468) (lf 8523833451)) (node (lf 47832447049751) (lf 132503030833321) (lf 1117015867454455960) (lf 3326245)) (node (lf 10671579287) (lf 1531963) (lf 127558718357668) (lf 11274616839))) (node (node (node (lf 1630343) (lf 109962706092076) (lf 1630343) (lf 1630343)) (lf 30239321546787) (lf 44535120453701) (lf 1080994217999302828)) (node (node (lf 5436219409) (lf 15033172047) (lf 5436219409) (lf 5436219409)) (lf 7315234853) (lf 53331750363153) (lf 17114718431)) (node (lf 101715094462601) (lf 1482805) (lf 14832738461) (lf 3277117)) (node (lf 10805829789) (lf 3557138461) (lf 127558852591782) (lf 704519))) (node (node (node (lf 110511187370117) (lf 12080300084) (lf 110511187370117) (lf 110511187370117)) (lf 100617059360931) (lf 8560262138234951729288) (lf 140203773485287)) (node (node (lf 1812127763) (lf 125359358771296) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 1777813) (lf 3285391)) (node (lf 1286173) (lf 34088551858198) (lf 1843297) (lf 3342663)) (node (lf 2885984291) (lf 12819325103) (lf 136904835899561) (lf 98966247473176)))) (node (node (node (node (lf 1335431) (lf 10469629980) (lf 1335431) (lf 1335431)) (lf 55528894341157) (lf 104465954111648) (lf 15906726059)) (node (node (lf 112711552966797) (lf 109963645616186) (lf 112711552966797) (lf 112711552966797)) (lf 101716705222823) (lf 7315497029) (lf 1007715)) (node (lf 12147990677) (lf 62125695672361) (lf 66526963769417) (lf 3211543)) (node (lf 2214846487) (lf 136901614297257) (lf 59930162274341) (lf 3309933))) (node (node (node (lf 11074183301) (lf 13892911144) (lf 11074183301) (lf 11074183301)) (lf 125905424130181) (lf 125907840311429) (lf 7315497005)) (node (node (lf 1302663) (lf 16107044931) (lf 1302663) (lf 1302663)) (lf 102815948431523) (lf 778319) (lf 8255283293)) (node (lf 100066162565254) (lf 11879653521) (lf 549490837760466970) (lf 3326247)) (node (lf 8191210140627843104918) (lf 4501284809600976371738) (lf 61029808365639) (lf 12080021511))) (node (node (node (lf 40133852209157) (lf 123156845821996) (lf 40133852209157) (lf 40133852209157)) (lf 56628540153895) (lf 396360752573235268) (lf 62129856929839)) (node (node (lf 11879456909) (lf 15436734566) (lf 11879456909) (lf 11879456909)) (lf 130304007577771) (lf 101553901283135817486237712) (lf 2089201)) (node (lf 7969822190145161576596) (lf 101716973625493) (lf 69825498701915) (lf 3211583)) (node (lf 88521223381137) (lf 1423169371576303644) (lf 136904835916005) (lf 15301927012))) (node (node (node (lf 110512261243017) (lf 131953475846196) (lf 110512261243017) (lf 110512261243017)) (lf 8486285992611741450374) (lf 630851) (lf 9372022478413690945710)) (node (node (lf 15944596496403) (lf 139653010145376) (lf 15944596496403) (lf 15944596496403)) (lf 7449468967) (lf 14832672917) (lf 3178761)) (node (lf 6241394717) (lf 105015777091735) (lf 53332555735073) (lf 3260747)) (node (lf 11208532131) (lf 12819292319) (lf 132506789159081) (lf 109961363914776)))) (node (node (node (node (lf 2483101701) (lf 125354795368476) (lf 2483101701) (lf 2483101701)) (lf 88255274414894044026257412) (lf 1613893) (lf 62129722712165)) (node (node (lf 253969) (lf 123157785346106) (lf 253969) (lf 253969)) (lf 8560118009301034123428) (lf 14027432133) (lf 2039929)) (node (lf 17044108140563) (lf 11216124826914795126800) (lf 15101272265) (lf 3195163)) (node (lf 4228112411) (lf 16711622837) (lf 486444291670442020) (lf 3342703))) (node (node (node (lf 1105927) (lf 126455112319016) (lf 1105927) (lf 1105927)) (lf 125906229436549) (lf 56630687899719) (lf 130307900350637)) (node (node (lf 1695919) (lf 13422477384) (lf 1695919) (lf 1695919)) (lf 129205167055019) (lf 1827023) (lf 8188166236)) (node (lf 18143619768329) (lf 3691421747) (lf 6241869853) (lf 3309867)) (node (lf 53328528793625) (lf 104466155389082) (lf 60480052543558) (lf 12482723847))) (node (node (node (lf 40134926016521) (lf 136350985551916) (lf 40134926016521) (lf 40134926016521)) (lf 88859811084653856798556166) (lf 128107132035271) (lf 69826438324327)) (node (node (lf 14026940553) (lf 17046683727) (lf 14026940553) (lf 14026940553)) (lf 792728653582860428) (lf 132506252353741) (lf 1974497)) (node (lf 1269787) (lf 101167217803412) (lf 69825498701855) (lf 3326271)) (node (lf 15100813469) (lf 69823216705591) (lf 132506789404873) (lf 16107233392))) (node (node (node (lf 7379454317793297612932) (lf 12214362166) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 22542605918217) (lf 745539) (lf 62129856716849)) (node (node (lf 29138736029701) (lf 139653278580836) (lf 29138736029701) (lf 29138736029701)) (lf 11745452199) (lf 52232641372183) (lf 3178765)) (node (lf 88521223397517) (lf 104465954168982) (lf 436899747296051232) (lf 3211601)) (node (lf 1351717) (lf 105015911309487) (lf 8855486620552901755048) (lf 125354526933016))))) (node (node (node (node (node (lf 286725) (lf 92369446043676) (lf 286725) (lf 286725)) (lf 55528894275619) (lf 12819308705) (lf 7449976939)) (node (node (lf 95117487743109) (lf 123157516910646) (lf 95117487743109) (lf 95117487743109)) (lf 216195324652584968) (lf 15705161932) (lf 62129655382064)) (node (node (lf 99516339658901) (lf 139654083887216) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 1777753) (lf 3260687)) (node (lf 720662262378037388) (lf 101717107974313) (lf 6778806307) (lf 3211615))) (node (node (node (lf 9463472261) (lf 94569274638376) (lf 9463472261) (lf 9463472261)) (lf 125905692565667) (lf 13758963909) (lf 7584194661)) (node (node (lf 647199) (lf 139650460008506) (lf 647199) (lf 647199)) (lf 1400875) (lf 15906611405) (lf 1007723)) (node (lf 47832447000599) (lf 16174686383) (lf 16711884953) (lf 3227941)) (node (lf 3468267126628559306774) (lf 16711622809) (lf 129757943210180) (lf 10201653272))) (node (node (node (lf 1122439) (lf 100067101294636) (lf 1122439) (lf 1122439)) (lf 8412526040113757855876) (lf 1035941177416278150) (lf 1080994218402152652)) (node (node (lf 5435957257) (lf 139651399532616) (lf 5435957257) (lf 5435957257)) (lf 3288703013) (lf 62128917192781) (lf 69827176546366)) (node (lf 396334361072549896) (lf 3691405347) (lf 12839366271999406604316) (lf 3178813)) (node (lf 10625473221738958618640) (lf 483381) (lf 130857454854342) (lf 1695751))) (node (node (node (lf 92918464454789) (lf 109963242962996) (lf 92918464454789) (lf 92918464454789)) (lf 100617059377319) (lf 8560262142083443769540) (lf 132507192090855)) (node (node (lf 1543675923) (lf 16107044950) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 8855378520966094717072) (lf 3227907)) (node (lf 102815008792731) (lf 30239992635415) (lf 105785658223678075989245982) (lf 3293509)) (node (lf 8264866511433774596240) (lf 11732412989545260630046) (lf 132506789388489) (lf 85772107743256)))) (node (node (node (node (lf 9518817198302440767492) (lf 102265050841116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29139809902597) (lf 1515697) (lf 7449960491)) (node (node (lf 95118293049477) (lf 136351656640566) (lf 95118293049477) (lf 95118293049477)) (lf 97318121824421) (lf 7315529805) (lf 16175145169)) (node (lf 12147957909) (lf 62125695688749) (lf 66526426882121) (lf 3195157)) (node (lf 990878240020267148) (lf 12416639129) (lf 1876069) (lf 3342687))) (node (node (node (lf 10000375941) (lf 11274838056) (lf 10000375941) (lf 10000375941)) (lf 125905692598437) (lf 125907571875973) (lf 7584194605)) (node (node (lf 1302673) (lf 15033172035) (lf 1302673) (lf 1302673)) (lf 10994736881380318601250) (lf 1695823) (lf 8523833435)) (node (lf 84023517438318590189256710) (lf 11879686289) (lf 6376104027) (lf 3211559)) (node (lf 12819095707) (lf 4228341811) (lf 129757741613220) (lf 11275395112))) (node (node (node (lf 1122313) (lf 11543371820) (lf 1122313) (lf 1122313)) (lf 56627600613411) (lf 40136939708425) (lf 1957999)) (node (node (lf 2951695242168969035784) (lf 15034081376) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3984712917445207425036) (lf 62127843385361) (lf 17114718399)) (node (lf 119307280507017) (lf 3557187621) (lf 123160135041180) (lf 3309885)) (node (lf 10805829785) (lf 434221) (lf 1071984270166769830) (lf 1106006))) (node (node (node (lf 110512261111941) (lf 123157382692916) (lf 110512261111941) (lf 110512261111941)) (lf 127005875298467) (lf 8560262142083443769480) (lf 140203773452463)) (node (node (lf 3422740499) (lf 126458870415456) (lf 3422740499) (lf 3422740499)) (lf 4228243499) (lf 1810629) (lf 3293443)) (node (lf 2214830107) (lf 30239925518358) (lf 53332690051153) (lf 3162443)) (node (lf 2886000675) (lf 12819325087) (lf 128108474212521) (lf 100065759117336)))) (node (node (node (node (lf 10872733828) (lf 13892812828) (lf 10872733828) (lf 10872733828)) (lf 55528357404677) (lf 565315) (lf 16040943787)) (node (node (lf 918820095555379332) (lf 12482895930) (lf 918820095555379332) (lf 918820095555379332)) (lf 101716168335497) (lf 5167947789) (lf 1007667)) (node (lf 12147925125) (lf 62125695672337) (lf 53332287234073) (lf 3227927)) (node (lf 4228128799) (lf 136901614297241) (lf 59380406698052) (lf 3211631))) (node (node (node (lf 13221666949) (lf 11274993704) (lf 13221666949) (lf 13221666949)) (lf 99517413499013) (lf 15369543813) (lf 110016382146554406048989228)) (node (node (lf 1433735) (lf 16643981379) (lf 1433735) (lf 1433735)) (lf 129204227498147) (lf 909391) (lf 1007725)) (node (lf 1253401) (lf 16174686377) (lf 1810525) (lf 3195179)) (node (lf 1318945) (lf 105015911211163) (lf 61029808365607) (lf 12080701492))) (node (node (node (lf 40134925950981) (lf 125355869110316) (lf 40134925950981) (lf 40134925950981)) (lf 56628540137507) (lf 396356904081195016) (lf 69826572574823)) (node (node (lf 14026940557) (lf 16107823216) (lf 14026940557) (lf 14026940557)) (lf 95119232770189) (lf 123709085556937) (lf 2089185)) (node (lf 7969822186296669536392) (lf 101167217803412) (lf 53332690034719) (lf 3244351)) (node (lf 10805813401) (lf 1564735) (lf 128108608659657) (lf 15435874311))) (node (node (node (lf 6198790635083801870468) (lf 136351522422836) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486322024707295297670) (lf 876621) (lf 1974385)) (node (node (lf 29138736029715) (lf 126459138850916) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 120960776175764) (lf 3211529)) (node (lf 6241361941) (lf 105015642742935) (lf 436900847076180048) (lf 3293515)) (node (lf 11476967587) (lf 17114325175) (lf 136904835670185) (lf 13892780056)))) (node (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (lf 95119098552483) (lf 55530505183301) (lf 7584194667)) (node (node (lf 385041) (lf 125356808634426) (lf 385041) (lf 385041)) (lf 8560081976655523119240) (lf 14832771277) (lf 16712016089)) (node (lf 30238247673875) (lf 97318524526761) (lf 16711950553) (lf 3244315)) (node (lf 6375596059) (lf 101716973658265) (lf 59380406452260) (lf 3252619))) (node (node (node (lf 73735) (lf 131952670539816) (lf 73735) (lf 73735)) (lf 6641602578041397330052) (lf 98530627489893313900199942) (lf 132507057823949)) (node (node (lf 927837191354318982) (lf 125357748158536) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167022243) (lf 1958095) (lf 2089087)) (node (lf 48929945346057) (lf 3959857203) (lf 6510321741) (lf 3326251)) (node (lf 18143888220177) (lf 12550750362) (lf 60480052543526) (lf 12483354682))) (node (node (node (lf 40134926082057) (lf 139649520484396) (lf 40134926082057) (lf 40134926082057)) (lf 88859811120685952352403462) (lf 128106595147913) (lf 69826438324271)) (node (node (lf 11879587985) (lf 17047347326) (lf 11879587985) (lf 11879587985)) (lf 1062946280693907620) (lf 132506252353737) (lf 139654621692128)) (node (lf 10404224882845128286226) (lf 12148048020) (lf 69825364451415) (lf 3350935)) (node (lf 10805780625) (lf 69823216705583) (lf 132506789404841) (lf 16643981319))) (node (node (node (lf 1155085) (lf 109963377180726) (lf 1155085) (lf 1155085)) (lf 26940786663433) (lf 12175328519692063703106) (lf 62129722499121)) (node (node (lf 10182728842672787832836) (lf 131956831289446) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12819226795) (lf 51682952798278) (lf 3195149)) (node (lf 121506840682651) (lf 101167352037526) (lf 15101305049) (lf 3244369)) (node (lf 24741763391523) (lf 140200551866551) (lf 9150634525732254580904) (lf 126454038577176))))) (node (node (node (node (node (lf 548869) (lf 94568469331996) (lf 548869) (lf 548869)) (lf 29140078370853) (lf 1564857) (lf 7315742819)) (node (node (lf 95118293082253) (lf 125356540198966) (lf 95118293082253) (lf 95118293082253)) (lf 22542538801160) (lf 1679437) (lf 16175194349)) (node (node (lf 10537345173) (lf 139654620758136) (lf 10537345173) (lf 10537345173)) (lf 8781505959783715651750) (lf 53332287348809) (lf 3293455)) (node (lf 8117288054694580748428) (lf 101717107974297) (lf 7181492323) (lf 3244383))) (node (node (node (lf 10000343173) (lf 98967321215016) (lf 10000343173) (lf 10000343173)) (lf 125906229436579) (lf 125907840344261) (lf 62129722662989)) (node (node (lf 647215) (lf 13422362691) (lf 647215) (lf 647215)) (lf 10994520702001000833058) (lf 14832738445) (lf 1007707)) (node (lf 30238650327059) (lf 11879686313) (lf 123709622395033) (lf 3260709)) (node (lf 10805829783) (lf 136901614182553) (lf 129757943210148) (lf 10469212167))) (node (node (node (lf 1237127) (lf 102266124582956) (lf 1237127) (lf 1237127)) (lf 1368103) (lf 126457663250566) (lf 1080994218402152620)) (node (node (lf 3288604689) (lf 704591) (lf 3288604689) (lf 3288604689)) (lf 3288702989) (lf 53331750395921) (lf 69827176415294)) (node (lf 396334361072533512) (lf 3691405331) (lf 15101305037) (lf 3195197)) (node (lf 10625756950164884652048) (lf 483373) (lf 130857454854310) (lf 1105999))) (node (node (node (lf 110510650499205) (lf 12080242740) (lf 110510650499205) (lf 110510650499205)) (lf 127005338443943) (lf 7969930299079227113608) (lf 140203907735783)) (node (node (lf 1812111379) (lf 16643981398) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 8855446076609906966672) (lf 3252619)) (node (lf 10604478619) (lf 34638307581975) (lf 123160269275294) (lf 3211591)) (node (lf 1335331) (lf 11732696719070832476190) (lf 132506789388457) (lf 92369177608216)))) (node (node (node (node (lf 1106053) (lf 10469531676) (lf 1106053) (lf 1106053)) (lf 55528894308389) (lf 1515681) (lf 4501501009324950700074)) (node (node (lf 112710479093893) (lf 139650191573046) (lf 112710479093893) (lf 112710479093893)) (lf 92919941079177) (lf 5436448781) (lf 16175145137)) (node (lf 99516339626117) (lf 62125695688745) (lf 48934106505241) (lf 3227925)) (node (lf 990879889489035404) (lf 16711622839) (lf 59930162520133) (lf 3195235))) (node (node (node (lf 11074117765) (lf 109962437656616) (lf 11074117765) (lf 11074117765)) (lf 99517145063557) (lf 15369609413) (lf 7315693645)) (node (node (lf 1433745) (lf 15301640259) (lf 1433745) (lf 1433745)) (lf 96218878664867) (lf 663631) (lf 8523833403)) (node (lf 100615985504407) (lf 16174686381) (lf 8255168603) (lf 3227943)) (node (lf 14966579355) (lf 4228341803) (lf 1062977070777794724) (lf 11543085063))) (node (node (node (lf 22541129293829) (lf 13892943916) (lf 22541129293829) (lf 22541129293829)) (lf 30239724216359) (lf 44535120453641) (lf 62129856929895)) (node (node (lf 9731940489) (lf 15302516836) (lf 9731940489) (lf 9731940489)) (lf 97318390292645) (lf 62128917192721) (lf 140203706269886)) (node (lf 6789122479188201341064) (lf 3557072917) (lf 1826911) (lf 3326269)) (node (lf 123705863954585) (lf 434205) (lf 130857387475110) (lf 15033491552))) (node (node (node (lf 92919001391241) (lf 125356405981236) (lf 92919001391241) (lf 92919001391241)) (lf 127005875364007) (lf 8560262142083443753096) (lf 8855513644349823500462)) (node (node (lf 225194276496244755) (lf 131956428636256) (lf 225194276496244755) (lf 225194276496244755)) (lf 7449468971) (lf 1613973) (lf 3326211)) (node (lf 6241361947) (lf 34088551759894) (lf 53332690051105) (lf 3195211)) (node (lf 6644097059) (lf 17114325179) (lf 136905372803273) (lf 102264782405656)))) (node (node (node (node (lf 1089541) (lf 10469687324) (lf 1089541) (lf 1089541)) (lf 55528894275589) (lf 581699) (lf 130857723322538)) (node (node (lf 918828891648401540) (lf 13893058618) (lf 918828891648401540) (lf 918828891648401540)) (lf 128104984289445) (lf 7315628109) (lf 811059)) (node (lf 810733705035423876) (lf 62125695639569) (lf 66526963769369) (lf 3277079)) (node (lf 6375612447) (lf 12416622761) (lf 59380406698020) (lf 3285391))) (node (node (node (lf 13221798021) (lf 123156577386536) (lf 13221798021) (lf 13221798021)) (lf 125906229502117) (lf 1026932878649892996) (lf 132507057873125)) (node (node (lf 1433759) (lf 17046683715) (lf 1433759) (lf 1433759)) (lf 129205167038635) (lf 1712335) (lf 1007709)) (node (lf 18143619768341) (lf 16174686353) (lf 6510321755) (lf 3244331)) (node (lf 18144022470681) (lf 12752216234) (lf 56631493189671) (lf 12214255623))) (node (node (node (lf 22541666230281) (lf 126455380754476) (lf 22541666230281) (lf 22541666230281)) (lf 56628540203047) (lf 396360752573235208) (lf 62129856897071)) (node (node (lf 10805715081) (lf 16643981391) (lf 10805715081) (lf 10805715081)) (lf 130303739125925) (lf 132505178579145) (lf 2040049)) (node (lf 7969822190145161576584) (lf 12349513892) (lf 69825498701911) (lf 3277119)) (node (lf 123705863938201) (lf 34638576148527) (lf 128108608659625) (lf 15436144742))) (node (node (node (lf 7379382255801213173892) (lf 139650057355316) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1384489) (lf 745551) (lf 62129856946257)) (node (node (lf 15944596496389) (lf 131956697071716) (lf 15944596496389) (lf 15944596496389)) (lf 11879702695) (lf 52232775720983) (lf 3227913)) (node (lf 3394345040695296950284) (lf 855785096552431766) (lf 436900847076180000) (lf 3342667)) (node (lf 11476983971) (lf 17114325167) (lf 9150666052579048063176) (lf 10201251864)))) (node (node (node (node (lf 2483200005) (lf 131951865233436) (lf 2483200005) (lf 2483200005)) (lf 99517145063587) (lf 55530236715013) (lf 7315742821)) (node (node (lf 647185) (lf 126456320278586) (lf 647185) (lf 647185)) (lf 8560118005452542083208) (lf 15906513101) (lf 16712016057)) (node (lf 47830433718291) (lf 11879702701) (lf 15101272217) (lf 3178785)) (node (lf 4228112407) (lf 136901614280857) (lf 130307766132933) (lf 3187075))) (node (node (node (lf 188423) (lf 136350717116456) (lf 188423) (lf 188423)) (lf 8412526040113757855906) (lf 98531217785703672605851654) (lf 132507057823917)) (node (node (lf 1187857) (lf 126457259802696) (lf 1187857) (lf 1187857)) (lf 1053937981860438178) (lf 1712209) (lf 69827243663423)) (node (lf 18143619751945) (lf 3557187619) (lf 53332555702301) (lf 3178801)) (node (lf 53328528777241) (lf 104466155389082) (lf 56631426072614) (lf 548871))) (node (node (node (lf 79791760533807327459983364) (lf 100067638165556) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 96218610196643) (lf 128107132035269) (lf 69826438291503)) (node (node (lf 14027071633) (lf 15033172054) (lf 14027071633) (lf 14027071633)) (lf 1062946280693907596) (lf 123709085524113) (lf 3162371)) (node (lf 10404368998033204142098) (lf 1499191) (lf 69825364418591) (lf 3178821)) (node (lf 123705863905425) (lf 69823216705567) (lf 136904835915977) (lf 16644104312))) (node (node (node (lf 9887797121270329483268) (lf 12214460470) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26940786647049) (lf 1695949) (lf 62129789829200)) (node (node (lf 10182836931262867980292) (lf 136354877866086) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16040452267) (lf 51682952798230) (lf 3162383)) (node (lf 86322065875085) (lf 855785096552431766) (lf 8302034753247350751392) (lf 3342673)) (node (lf 29139809902627) (lf 140200551866543) (lf 9150666052579047833768) (lf 131951596797976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x242628485170fed 0x242e29c85510aed 0x243612b86570b79 0x243e092850b0a01) (w 0xda2488c22f0029 0x94c2de89138d2e 0x177413482a0922b 0x244610f8910922f)) (q (w 0x1cfa48cc3b505bd 0x1bba48dc6ff0f3e 0x1dc2377c00d0de2 0x3423e86e50f3a) (w 0x247e078835c923b 0x34372c6e70dc9 0x1b8c3d087008dcf 0x169a490c00d0152))) (q (q (w 0x2192491c63f046e 0x7dc13a4925878a 0x249e2a0857684eb 0x1bc605486f10e11) (w 0x21c17147098ed6 0x16f434b836c9253 0x24b6089835c9257 0x18437f879f0de5)) (q (w 0x1340a2492f8152 0x24ce11080149263 0x5249ac5111175 0x16f249bc2270476) (w 0x155c2bb493984a6 0x24f62ab84fe9277 0xd6249fc4350b59 0x8dc1ab4941821a)))) (q (q (q (w 0x251627785ac9287 0x16aa4a3c5250d41 0x6c4098494989d2 0x1dba4a5c37906fa) (w 0x2a423e87010f42 0x253e32b864f129b 0x59a4a8c3db0d8d 0x24dc1ae4953835e)) (q (w 0x434291815492ab 0x1ce63cb873892af 0x524acc5ed0b49 0x1f0c488495b8f7a) (w 0x257e21485a492bb 0x17b44b0c4290b55 0x259611685aa92c7 0x5239ac7a10e69))) (q (q (w 0x17a435047b18f62 0x25a63da801492cf 0x25ae193833510b1 0xc9c11483970531) (w 0x25be3ef801492db 0x259a38dc7a10e35 0x10a42d649678a52 0x25ce29486a092e3)) (q (w 0xee24bac6390909 0x87c1ab497787de 0x25ee19180bc92f3 0x25f625b84b908d9) (w 0x25fe19182650541 0xdf24c0c3f106ed 0x6a405e498384c2 0x9944c0498585f2))))) (q (q (q (q (w 0xfb61f680bc9303 0xb6c16e84a90129 0x26262c08598930f 0x139a4c5c33b06a1) (w 0x2636236846b084a 0x87418e825f0539 0x263e29086a084bf 0x264619382290545)) (q (w 0xd6a4c9c22906ad 0x109c27349959222 0x11b64be846b08da 0xa7a4cbc3a7128d) (w 0x88c1ab499984d2 0x2676111835c9337 0x2f24cfc98b1051 0x8b415149a185fa))) (q (q (w 0xacc16e49a38656 0x269e13280bc934b 0xa8a4d4c3e906f5 0x263a4d5c2a103e6) (w 0x10a427a49ad8bea 0x148c0838150935f 0xef40d489a09363 0x155c36349a18772)) (q (w 0xfb61f583ec9367 0x5424dac2b9076d 0x155c43549b783ae 0x26ee10e82989373) (w 0x26f61ff84010179 0xeda0d9c1650365 0x1dbc23e49bf87f6 0x270e32a867e9383)))) (q (q (q (w 0x26fa4c8c3971321 0x4341ae49bf8562 0x271e1ed836a938b 0x1b1a4ddc3271375) (w 0x16042de49c98d2a 0x115406284529397 0xc1417f83b6939b 0x110a4e7c6110ce2)) (q (w 0x1a124e8c4470bc6 0x16042cb49d3899e 0x19542ab86c893ab 0x1b843b6847c93af) (w 0xcdc19280bc8dc3 0x276631b85a48edb 0x171a4edc42908c9 0x4bc05e49dd8cca))) (q (q (w 0x278633285c493bf 0x278e11984350b55 0x1c2a4f2c5d512c1 0x3407e86df0f3e) (w 0x1c143cb87568e17 0x8fc008824493cf 0x9161f483b8847f 0xa0a4f4c253050d)) (q (w 0x1041b649eb84a6 0x49447449ed807e 0x27c6129836893df 0x50a4f9c4c908ad) (w 0x5a24fac05d0a32 0xf5c1b449f78356 0x1bac3b949f9849e 0x1dce3c186eb88fa)))))) (q (q (q (q (q (w 0x16b23c1c2090515 0x9841bc49fb885e 0x27fe184841293fb 0xd42500c5d70b4d) (w 0x1740a34a0383f6 0x11f2503c1bf140b 0x13242bd47718ee2 0x282e2e885a69413)) (q (w 0xd72506c4a30b59 0xe5c1ab4a0f846e 0x9a41bc4a118462 0x1de43cf86fe9427) (w 0x6bc0b44a158152 0x28660898358942f 0x10ec50dc5810b75 0x1c0638080a8943b))) (q (q (w 0x2822503c515140d 0x6fc2bd4a1f8a2a 0xc6448d80a89443 0xcb418f80bc9237) (w 0x289621d85be9447 0xdaa513c1d907d9 0x9844a54a29824a 0x28b6107898a9457)) (q (w 0x28be090811d1241 0x28c62c385891239 0x115a519c68b0db9 0x146c27a4a358996) (w 0xcec1b64a378a92 0x28ee31f85ae9473 0x11f251ec20f0515 0xe5c1aa47778eee)))) (q (q (q (w 0x290629584f4947f 0x1bda4c0c38b1301 0x4940a146f78f3a 0x1d8e3ce87629487) (w 0x1b7e3cf86df0019 0x13f2522c6a30d8d 0xacc0fc4a478aa2 0x87415982da9493)) (q (w 0x293630a82be9497 0x1692527c7bd0179 0x13243424a518bca 0x18c431688f694a7) (w 0x295e03780e294ab 0x20e24bdc33312f5 0x2f252cc213040e 0x1b1252dc3f307e2))) (q (q (w 0x297e1ea8a5d8c9a 0xdec1bc812f134d 0x12f425c85cc934f 0x16a611685a88b9b) (w 0x29143f183ed1149 0x155c44c4a6187aa 0x27c2531c89b114a 0x83c42a4a658676)) (q (w 0x29a61d4841294cf 0x2a2382c7970e09 0x29ae1f389e793ce 0x16a2536c30f062e) (w 0x1e7c38f45a98c7e 0x2a40e2871f8dfe 0x29be32685ce838b 0x19fa38fc71f0151))))) (q (q (q (q (w 0x15744a64a718c9a 0x59c1dc4a738abe 0xf3c1e2880c94eb 0x29e635186ba94ef) (w 0x56253dc2b7076d 0x225c5274a7d80e6 0x11c0248376949f 0x129425382de94ff)) (q (w 0x2a0e24082be9503 0x2a1607881fb1315 0x19843b787a10f29 0x1b9438e476f88fa) (w 0x7e20afc15f001a 0xacc1db46e5856a 0xcc419080bc950f 0x37606e89848643))) (q (q (w 0xb72198c54f0d9d 0x3141454985856a 0x2a2e03282989513 0xc1a371c6e30019) (w 0x4941b64a8d84ce 0x279e4f383e4951f 0x1b0c34081a3062e 0x2a463628681061e)) (q (w 0x2a2549c64d0d9d 0x49427f47058e0a 0x2a5e32a89ca952b 0x1ea526c2ff1499) (w 0x12f4339407b808a 0x159e25d85668ce7 0x19c22b4c4bb0ad1 0x1241384671897a)))) (q (q (q (w 0x19be25e866e84e3 0x9d2139c04904e5 0x11c099427585f6 0x4c602381308267) (w 0x139a271c4b709c5 0x12dc27244e7896e 0x1de022807689cb 0x1e203ac04500e9)) (q (w 0xff43674079808a 0x4b601f812c9533 0x10f2268c4af09a1 0x10c21f443d8086) (w 0x11060218440887f 0x18202fc03d00bd 0x10542104061807a 0x108e20a84228843))) (q (q (w 0x15822b1c4b30ac5 0x12cc2b245618966 0x198e25a86628acb 0x134a330c4b50cc1) (w 0x10642c544d3895e 0x96e020825a8b17 0x97212cc04104b1 0xe2c4bf425d8082)) (q (w 0x268e2f389a292ff 0x24ba4e3c343138d 0x12f44e7492f807a 0x28c620c8a30939f) (w 0x28ba3b7c4b50edd 0xe444d34a2f807e 0x18443438670934f 0x1ba400646878d9a))))))) (q (q (q (q (q (q (w 0x36376800c8d9b 0x2a2374c7030151 0x1c1c05446ed8dfe 0x11f63ba847c8153) (w 0x162a37fc78f0b15 0x1e7c3a8458b8f22 0x1bb63cf86ec8e07 0x1c3237ec7a10df9)) (q (w 0x1e843a347078f42 0x1d1e3d087608e1b 0x1b8a3a8c7a10f01 0x1e844e046e38f42) (w 0x1bfe3d086fe8ec3 0x1c3a3b4c79d0ed1 0x1e7438a470f8f3a 0x1c963ce87248e2b))) (q (q (w 0x1c9a397c79d0e5d 0x1e5c36647278f2e 0x1c863c587208d9b 0x323b2c78b0ec9) (w 0x1e2c054400d8f16 0x11f63c5847c8153 0x1c6237cc75d0df1 0x1d7439547198eba)) (q (w 0x1cce3ae87328e57 0x1d3a39ec75d0e79 0x1d743ad474f8eba 0x10f620b843c8eb7) (w 0x110221fc417087d 0x12c421e4441882e 0x10fe258843e887b 0x52220c4b10881)))) (q (q (q (w 0x12e4222475d8f92 0x110e25c8442888b 0x9d2223c4b9088d 0xc1434342758092) (w 0x1a1e3e08014860b 0x523bac04b0029 0x1f1c00a47818076 0x1e3e3e484848f17)) (q (w 0x523c8c4b913a1 0x1eb400a47978f86 0x1e7e3f180148f3b 0x523d0c7d30029) (w 0x1f5c00a47a98f52 0x27463e680149383 0x5254dc7b90029 0x1f3c00a47a58f4a))) (q (q (w 0x2a763ed80148f9f 0xb7a504c5131411 0xc404a497592ea 0xacc3ae80bc953f) (w 0xcec1b44aa18562 0x2a9619d836a9547 0x2a9e402820f1035 0xeea554c133029d)) (q (w 0x2aae1f680bd02ca 0x2ab641c86251079 0x1ddc37785850d31 0x160c34c4aaf8aa6) (w 0xc7c1968aaa9563 0x19603280e2863f 0x1b9a559c3fd076d 0x1fda19fc33f0682))))) (q (q (q (q (w 0x1fca55ac50d0a32 0xb7a49acab5126a 0x23221dac3b50812 0x14443fc4ab58a12) (w 0x274255bc90911be 0x38a55cc7a50a22 0x144c4664abb89be 0x2ad44664abd9172)) (q (w 0x233428b87f4956b 0xc9c1d08412957f 0x288c097837a9583 0x2b0e1f4838d0826) (w 0x1e2e343878b1241 0x4640a8829502a5 0xb6a14ac24706da 0x6ac0994ac5810e))) (q (q (w 0x2b26105828a958f 0x2b2e25887090881 0x2b3612581fd050d 0x28ba567c3130d09) (w 0x27ca568c24f0496 0xda24f9c05d0a2a 0xf6c1a189c715a2 0x3439d82a895a7)) (q (w 0x2b5e262894c95ab 0x2b6605487990cc1 0x28ba56dc051050d 0x2b760a3814100ae) (w 0x51a56fc05d0515 0x2b8e02b8ae18386 0x2b962a9855b1299 0x94c573c5810b7d)))) (q (q (q (w 0x1ba43b4843e95d3 0x2bb632a86c495d7 0x1d82577c43908a5 0x13045724af18ca2) (w 0xc0c3384af38996 0x220a57ac5c50b96 0x1abc5764af79366 0x2bee1c486a095f3)) (q (w 0x121257ec5d30b4d 0x6c40984aff9102 0x50a580c37906fa 0x82c2cb4b038232) (w 0x2c1e4348484960b 0x2c2626986e10ef1 0x2c2e21c864d0b89 0x2c3601f803d0285))) (q (q (w 0x234a533c20714cd 0x4641c04b0f8b9e 0x91c2e34b11848e 0x19543404b138506) (w 0x2c5e2138a50962b 0xe021efc3df0d8d 0x2c6e1be8b19880e 0x186c58ec5830b2d)) (q (w 0x2c8632a86c2963f 0x1b12591c8330909 0x1abc1ee8b258cb2 0x1a042628af0964f) (w 0x156c1ef4af18d0a 0x133c0664b298d5e 0x1a62595c057062e 0x12cc3614b2d8832)))))) (q (q (q (q (q (w 0x1c7c0e34b2f896a 0x6540cb86c68e3f 0x1abc0d083de9663 0x2cae0e18b2a87bf) (w 0x1abc59883df0281 0x2cce184828287bf 0x2cd625784b30af1 0x1a1417985930505)) (q (w 0x1a0a2c9c30f0d06 0xd6259bc4af096a 0xf40a24b398706 0x16242df4b3b807e) (w 0x2cb41a1887a967b 0x2d0602e8286967f 0x2d0e429823711d5 0x1b9c38086530ee1))) (q (q (w 0x6c1444b458dc6 0x133c3804b478506 0x502578c68515e2 0x2d2e0dd8b49833e) (w 0x165a5a6c38306ad 0xf843804b4f8402 0x23542424b5187c6 0x15c0de814696a7)) (q (w 0x2d5e188828a96ab 0x1a141798a1509a1 0xfd41bc4a158d02 0xdaa5adc38316b3) (w 0x194c3404b5d87b2 0x2d7e12e82888ca7 0x2d8614581e90511 0x2d8e02882110515)))) (q (q (q (w 0xdaa5b2c7230435 0xa0a5b3c36915a2 0x1e0a5b4c1fd0496 0x2da4373878380a2) (w 0x1ebc424894c96d7 0x16145a7484d909a 0x12bc25a867e969f 0x2dbe4f687b696db)) (q (w 0x2dc60cf81990765 0x15d25b9c139050d 0x1ec25bac4af0966 0x8ec11b8b77844e) (w 0xe0c5bdc35716f3 0xc5c064868496fb 0x2e0631586ba96ff 0x1b123b9c7730a89))) (q (q (w 0x17422a4b838ca2 0x6ec0908144970b 0x1f8445b894c970f 0x2e2e06381469713) (w 0x18d631a847d0f25 0xeca3a1c7430635 0xf6c362479387b6 0x1e4e1a18792971b)) (q (w 0x171a142c25d0509 0xc5c5a84b8f84da 0x2d44592894c9723 0xd9c1444b258ec2) (w 0x1e9c407894c9727 0x1dc42c286e6972b 0x194e1878652972f 0x2d725b2c6df16c9))))) (q (q (q (q (w 0x27e25aec3430242 0x160c2ca49f98686 0x2e6e33186829733 0x2e7617982eb0505) (w 0x51a5cfc1bb0289 0x15da5d0c05716fe 0x2c125d1c1930342 0xcb44944ba58b06)) (q (w 0xf641eb86e89253 0x21942ef8870974f 0x133c262894e9753 0x1a624a7c6850d02) (w 0x43c4e04bab8c12 0x8ec5bb4bad903a 0x28ee11b8a3a96ef 0x17145d7c30304e1))) (q (q (w 0x18c45824bb18b96 0x13f458586c29767 0x2ed62ab86c29617 0xdba5dbc6a31641) (w 0x1d1c37a4bb9824a 0xd1c3714bbb8842 0xc4c4f54bbd868a 0xaf40fc4bbf8416)) (q (w 0x2e963108ba49783 0xde41bd826f13bd 0x1b124efc38d14b6 0x3dc0a34bc38d2a) (w 0x1c2421e4bc580a2 0x1c262de85bb04a2 0x2f1e21e87690ee1 0xd425e4c1f7057d)))) (q (q (q (w 0xbec5e44bcb842e 0x2f3626b84aa9793 0x1b8c5e7c7670879 0x2f4e1188a3e97a3) (w 0x525eac5cb113d 0xd625ebc2250472 0x6fc0a04bd98712 0x2f761c28a2a97b7)) (q (w 0xdb25efc90d145d 0x10ec44c4be184a6 0x2f9608a895a97c7 0x2b7a5f3c43b0a01) (w 0x94c5474be98626 0x2fae0fd835a951f 0x140a5f6c4c90d05 0x83c4ea4bef8872))) (q (q (w 0x2fce27485a497e3 0x2fd6092850b09fd 0x1b0a56bc4cf15ad 0xac0aa4bf78d5a) (w 0x226c4eb889897f3 0x4141ac49d7914a 0x2ff6356894c97f7 0x2bb436486ab15c9)) (q (w 0x1aac5fe4bff8caa 0x224c283889897fb 0xde41ea86c89803 0x301621d85c09807) (w 0x301e57686930b75 0x173a604c4c90af1 0x7ec1ae4c0b8cce 0x303e1368380981b)))))))) (q (q (q (q (q (q (q (w 0x2eda608c6a30d85 0x1b6436888a514c6 0x83c5a688609827 0x229260ac59703f6) (w 0x30544154c178da2 0x227431285810bea 0x1a4c35d4c198bd2 0x16043128c149837)) (q (w 0x177c60c889e982b 0x22841c785050d42 0x300444d4c198dae 0x2872600cc190db2) (w 0x8dc1ad4a1d8caa 0x195450d4c19821a 0x1b5c60988a09437 0x30763518c169827))) (q (q (w 0x63c01580cf00f1 0x41c0ea84f502b2 0x1aec29a8541101a 0x22743128c1d183f) (w 0x177c2e985e11142 0x226c609889f0bb2 0x115a610c3950d42 0x14946104c238876)) (q (w 0x16c2668c229843 0x308636c8c20984b 0x252a613c2470b81 0x2ce24a5cc210f7a) (w 0x249a5f2c26117ca 0x184c1604c29837e 0x8ac04682e305b6 0x30b626489c29857)))) (q (q (q (w 0x211c1938c2b12b5 0xa6a615ca77079a 0x224a617c5eb045a 0x17842fa889f185a) (w 0xe4c4a54c318c4a 0x22844eb8bd48727 0xde41ea86d10dae 0x2edc450494b8ad6)) (q (w 0x1b4436b88a514c6 0x110c4a549d78ad6 0x252e3de86a10a42 0x177c44e8c15113d) (w 0x29bc3614bd58bd2 0x2f5422189d7113e 0x229453188a10d46 0x15ac3de86d10dae))) (q (q (w 0xe3c4a583931056 0x1964328894c8727 0xe3c5ea898e8f7b 0x275e2ab8c109297) (w 0x6ec3de4a6f9132 0x224c02e8ae3028e 0x1fbc60087bb1296 0x1b5c4508a6f1842)) (q (w 0x225660b88951122 0x9845f28c2b10c1 0x20ac537c39304ca 0x13242ba4895912a) (w 0x22642a88c0117ab 0x2f9629b86d71142 0xe3c4d6894b1055 0x2f9444986d71142))))) (q (q (q (q (w 0x18ac60e86ba97cb 0x300629e86d71142 0xa1a60ac6570d05 0x91c59c8861069e) (w 0x300444a80f10726 0x224c61087ef00ba 0x2284537882b1296 0x2c821c9cbe50dae)) (q (w 0x1b6444d48958aba 0xa9c30743938726 0x29be10782829297 0xdea5f2cc1b0b29) (w 0x18945f84c01834e 0x15642a8894c983b 0x30ae2e986a09843 0x1a8c60f4c338a4a))) (q (q (w 0x17644508625114a 0x30cc292889d0d42 0x304c44f844904ee 0x176636c86d11136) (w 0x304e1ea81b50825 0x1fbc1d285d90fdd 0x307e29b87708bb3 0x106c619c53509e9)) (q (w 0x7540838152986b 0x1b64618889a986f 0x17c42f588a1113a 0xe9c29286a1114a) (w 0x30e656381889863 0x176441586d11861 0xe9c4b945d98fde 0x176444987ef0bea)))) (q (q (q (w 0x17644b98892874f 0x2a5a4b9c7ef074a 0x228444e889f04a6 0x25cc2f785e90bbe) (w 0x1764449839310f2 0xe9e60b83a71056 0xdb22ecc2471545 0x2e4c0a245ef977a)) (q (w 0x2e4e5de870092e7 0x305e092850f17cd 0x13fa618c6550b79 0x226c28586d114c6) (w 0xe4c43c83a7024a 0x50a1c9c8990db2 0x92c49043a784f6 0x70c0a24921849e))) (q (q (w 0x5140ca8a2894c7 0x2bc03b4c3b824a 0x16462c88698987b 0x15e261fc43b09f9) (w 0x108a620c0c50182 0x3143424c43803a 0x8b42d34c458186 0x18fc4af4c478c7e)) (q (w 0x312e0e580bc9893 0x313619a83970535 0x248a625c1d91895 0x83c2ce49238ba2) (w 0x314610286e6989f 0x314e17582e70b79 0x15dc06581a30dd1 0x55262ac2e90af6)))))) (q (q (q (q (q (w 0x171a62bc159034e 0x4bc0ab4c598cce 0x91c14e4c5b8722 0x26661c8899898bb) (w 0x108262fc629108d 0x15d2630c6df0ebe 0x15ea631c5390aa6 0xdfa632c17102ea)) (q (w 0x296c05e837f825e 0x319e1d083330646 0x2e5a634c6ab0d31 0x31a43b84b978b06) (w 0x14e42a9857698d3 0x31ae34b85968a73 0x83c1a080f506a1 0xd440108c6098db))) (q (q (w 0xe9c1b64c6f98da 0x1fac60b8864874f 0x31c6438885f10d6 0x2832639c22706ad) (w 0xc040fc4a0d8952 0xf2441142fd85fa 0x1a4c3614c75914a 0x31de21d85570b76)) (q (w 0x121263cc0370029 0x1dd42e54c7b902a 0xa7a63ec2330442 0x111263fc29b01b2) (w 0x14c0a344458b86 0x148c27a45c381f6 0x6ac0984c81820e 0x321636b88ee9907)))) (q (q (q (w 0x321e36886d71209 0x1aea644c62514f1 0x156c3634c8b8cf2 0x323e5a88701191b) (w 0x58a648c62513a9 0x1b5c54e41638a62 0x324e36b88e48a63 0x300a64acc4b0825)) (q (w 0x155c54b8655048e 0x325e02682a29807 0x326610f822f1539 0x1e7a64dca4d0d9d) (w 0x258264ec21f045e 0x1a8c5764c9f8462 0x328e32a8bb49943 0x329632a86250d01))) (q (q (w 0xccc05e81ab0489 0xdec1bc8265192a 0xf1c4214c9587d2 0x320c1bd4ca7878a) (w 0xa41504ca98772 0x18642d34cab8536 0x32be08a8014995b 0x32c6023804906f9)) (q (w 0x1fda659c1150f49 0x44c51f4cb58876 0x206c08787a0996f 0xdf40d883789973) (w 0x32f62ab84fc9977 0x32fe20e841f1239 0x15e2660c5811449 0x98c2e34cc38996))))) (q (q (q (q (w 0x331e08a835a998b 0x275263bc65518ed 0x332e1098cc98c52 0x21aa666c5e9131d) (w 0x155c6044ccf98ee 0x334e088896899a3 0x335613283fb06f1 0xa7a66bc3e906f1)) (q (w 0x25fa14fcc7f00ee 0x110a63fc0af00ee 0xa414d44438096 0x25fc132832318fe) (w 0x33662ab883498ff 0x20d266dc6250d75 0x175c2e54cdd98ee 0x18a4186868099bf))) (q (q (w 0x155c2a98bc699c3 0xa6c10e896e978f 0x8ac5454ce39956 0x3396088896e9517) (w 0x337a673cc7711cd 0x8cc4b74ce984d2 0x7d415f4ceb8442 0x59a676c3eb077a)) (q (w 0xee407184ab02fa 0xdc01482cf05ae 0x126c2724cef810a 0x333e66788648937) (w 0x1662678c8dd0909 0x114a679c41f042e 0x142c5ed4cf58992 0x28e443b4bdb824a)))) (q (q (q (w 0x35e06b807899ef 0xd6a62bcc570265 0xeda67cc109045e 0x1445c94cfb8562) (w 0x7dc1394b9380ae 0x2aee0438aba99fb 0x33fe0c7808d0f3d 0x228a4c2c2251309)) (q (w 0x12c22348a38726 0x1e460258790888f 0x111254fc4a3153d 0x236424244458092) (w 0x340e44b84849a03 0x3212682c84f0909 0x10c5654c858db2 0x2c5e31e8b169597))) (q (q (w 0x2612545c3291515 0xc3c60a49858c76 0x327e2f68c9e982b 0x28aa63fc38b18fd) (w 0x175c63e4a2b8026 0x204e4098b9498fb 0x22525c4c8db1711 0x105463048958d5a)) (q (w 0x31861c58c94972b 0x26325e3c4b3178d 0x12cc572498d92fa 0x1e063c0878a95cb) (w 0x29ca3c5c5171695 0x1044904a738966 0x2d2e2598c209243 0x1ef2257c4af15ad))))))) (q (q (q (q (q (q (w 0xe5c4c947bd896a 0x2b5e2598af29327 0x2e4a579c415197d 0x2cd462a4b93807a) (w 0x2d1625a8b449843 0x28524a7cb37129d 0x2cbc5924a15966e 0x2a465978a90964b)) (q (w 0x192a557c4b3155d 0x2f72323c6470902 0x105c5e3464b8026 0x2f1e02b8a62966f) (w 0x2aba50ac0411429 0x1bc0a74aaf965a 0x199430b4bdd8742 0x292262ac2b70c72))) (q (q (w 0x190c2d64a49843a 0x32fe1c6837a992b 0x1b9a683c5811609 0x2a6a684c20d03fe) (w 0xd74685c223046a 0x18e457f4d0d8226 0xb8c688c6411a1f 0x217c1978235011a)) (q (w 0x21e41e383c5108a 0x764041818e9a27 0x345e30983b69a2b 0x343a68cc2b105b5) (w 0x7d454d4d0f894a 0xcbc0c182df05c6 0x88c54d41838222 0x60e68781829a37)))) (q (q (q (w 0x169a687c54b15fd 0xf344224d1d8c6e 0x60e089885f0306 0x347e1db82bd1535) (w 0xeda690c3c510f1 0x34961f68d238576 0x1ee444083c510f2 0x2aaa693cd0f015e)) (q (w 0x18e415b82df010e 0xf3443c8845065e 0x22046878d27078a 0x1a8c57b4d278f72) (w 0x34a611d835c95ef 0x348a695c05d10f9 0x18c44434d2387d6 0x347c53c88450476))) (q (q (w 0xd641ae84071a1a 0x344c68d88449a5b 0x34b443c835d078e 0x217c68786d3111e) (w 0x60e29a81831a4e 0x1b0a687c0570289 0xb8a693c6c705ea 0x5946894d2d811a)) (q (w 0x5a2697c1830312 0x2f40c181891a4a 0x34bc57f88810f72 0x34960c1818f012e) (w 0x2114697c3c710f1 0x2f44da8a9a9a63 0x220469883ed02ca 0x63c04781890f72))))) (q (q (q (q (w 0x217a4dacd250306 0x349642283cd0226 0xaf41de49b5936a 0x104c1ea8af69a63) (w 0x347e68f8afe95ef 0x221419b8af7080e 0x349468a818f0112 0xf1c43c89b50306)) (q (w 0x223a4dac6db108a 0x24b24dac9b50da6 0x2bde68989b51a36 0x2bdc692c3c510bd) (w 0x344448c4af790f2 0x22041f680870316 0x26d419781830f72 0x292c54d4d3395ee))) (q (q (w 0x63c08381110752 0x24c0468d1e9a6b 0x217a68fc34b1a6a 0x104c36b8d1f1a1a) (w 0x26d41978af71a66 0x344416f41838306 0x26d615883bb02f6 0x217a528ca511481)) (q (w 0x26d442283cd06b2 0x220462581cb0eda 0x103c0c181790f72 0x22044d049b58306) (w 0x60c4da81d90f72 0x26d60658a889343 0x3492544cd0b1089 0x2bde4d08879125a)))) (q (q (q (w 0x217a685c9a11a5d 0x21e468983c51a36 0x268457b8d0b108a 0xeea0c1c1830816) (w 0xfbc1db49a187d6 0x842b7814695ef 0x10fc21084fd00a2 0x1d8437087670ebe)) (q (w 0x141444288830a6e 0x106c24884f5146e 0x21ec2c085830b3a 0x1aec29a844910fe) (w 0xe643f685970d26 0x7ec08983971052 0xc4c544475f9432 0x1fb43af887d15be))) (q (q (w 0x28641cb88290732 0x1d7e0fd81831116 0x107c371872d04b9 0x27542ce8b4f061e) (w 0x342e02e8adf050e 0x1d7e089875f06b9 0x24b411d82271535 0x2a223afc75f110e)) (q (w 0x1d7c089835d0c5a 0x15d23afc1831116 0x1ab42a986c30cee 0xc5c1878ae49513) (w 0x60c312888a9a1b 0x164c0dd86e89a23 0x12244428b2b0af6 0x31bc3738a37092a)))))) (q (q (q (q (q (w 0x3c407d841b10fa 0xd445a78c4f1a16 0x21ec6888c6b18da 0x60c445887f0f6e) (w 0x12563af885f041e 0x313c685849118dd 0x21ec6358c6d169e 0x83c0c1888b0f6e)) (q (w 0x189424a875f10be 0xd4224ac1831116 0xf6c1b4459398d6 0x170436084fc8ebf) (w 0x94c21d850d13e2 0x28de02d8a3490ff 0x1212595c6250b39 0x88c4964c6f8c86))) (q (q (w 0xb7c32089749a23 0xb7c24f84e292eb 0x102c1f6808701c6 0x1ec15980130dae) (w 0x6b405e4d138022 0x1dc12f83bd1a37 0x44689821d158a 0x346a12fc2b30026)) (q (w 0x87456283bd05fa 0xfb217ec2b30026 0x173a562c013010e 0x346e3088d138886) (w 0x26f44e7c9cf1a25 0x2bc62580e2937b 0x346c24289bd093e 0x25d42d081f30bf6)))) (q (q (q (w 0xbf403d82df05b6 0xacc009801104be 0xcec514407b958a 0xbf631d8c6e84bf) (w 0x26ca2d0c2b30779 0xc7c03d49bd8d46 0x27ea03dc2b30026 0x2a1a4fdc2250c86)) (q (w 0xc844ba407b80f6 0xef40d68ac50026 0x292a190c2b3076e 0x2b141598013063e) (w 0x5641b98ac698df 0xbe405e80d902a2 0x1a821b9c1ad01ba 0x14944e785fb074a))) (q (q (w 0xb6c17e81f307de 0xc84637837305be 0x14941db83bd158a 0xacc009807b020e) (w 0x89417e82e080f7 0x1ee36c807a86e7 0x874525829303f1 0x63a149c2b3135a)) (q (w 0xb6a276c4ef09da 0x2b1400984ef863e 0x111a2fdc2b3076e 0x273e23784670bbe) (w 0x2f406c80e109da 0x37629080dd05f2 0x38622d85c7088d 0x20ec17cc557176d))))) (q (q (q (q (w 0x20dc41a883d1082 0x2f8619d8be088b7 0x21b44768885024a 0x238a689c9bd0ff2) (w 0x344c47288e11922 0x94c0928cf69a27 0x223c47488031202 0x116e0fd845b1a26)) (q (w 0xf5456389b107de 0x173c1f68abb07d2 0x127c242861101c2 0xdcc6888321139e) (w 0xb7c2fd81f30526 0x4c1de81ad01ba 0xacc1db8ac509da 0xfb2070c07b0a42))) (q (q (w 0x15242bf44ed81b6 0xfb4038845a939f 0x15a44e783d507d2 0xa4c2fd80e109da) (w 0xef40d68ac506e6 0x344415983b70642 0xfbc03d85210026 0x171a070c2b3076e)) (q (w 0x382149c5df060a 0x37416f82930816 0x7cc5628013035a 0x1ec1de83b70bf6) (w 0x4c513407b8566 0x1a8c2cb88fa81bb 0xc7a070c6bb0d26 0x2002149c0130566)))) (q (q (q (w 0x230c44688e7182e 0x221a190c8ff060b 0x24d44c587ed092a 0x137c638899f0642) (w 0x152427585690afe 0x15240c7810701e2 0xfa457b83ed0dba 0xa4c16d897503f6)) (q (w 0xacc1b9807b1a22 0x16840d68c6f0026 0x165a03dcac501ba 0xb7c16d861903f6) (w 0x1ee03d8a8681bb 0x14dc07a8af31729 0x76c0ea88370fce 0xd440788021031e))) (q (q (w 0x167458f86970922 0x2bdc070853501ba 0x25d430c81fb107a 0x20c40f382df05b6) (w 0x1eac15983731072 0xacc18f8d11104e 0x98c52443218026 0x12565628a8688b7)) (q (w 0x4c15981f309dd 0x152c0c744eb892a 0x3c429a818e89db 0x223c0ec80e11316) (w 0x13be57b83e907da 0x7ec14982df0c32 0xdcc54384eb03f2 0x168624a80130566))))))))) (q (q (q (q (q (q (q (q (w 0xd44443869701b9 0x7640c780f11316 0x29e429a83e907da 0x7ec16f86190b42) (w 0xa4c54384eb03f2 0x4c159849506e6 0x2cac24886ea8b43 0x1b143a5852d0ca2)) (q (w 0xeac53c83d3148a 0x1a8c433886307aa 0x17ec57b88768bf7 0xb0c0b585a110de) (w 0x7e40fd82df0c32 0x34441498a8709d6 0x1686159849506e6 0x1dba277c4ef10e5))) (q (q (w 0x313c29685830922 0x29143628b9d01ba 0x13bc35e86a301c2 0x168443988b311ee) (w 0xb7c30c83d50b62 0x2a1c27581f903f6 0xc84688829312ea 0x12541b9807b08b6)) (q (w 0x335a03dc0130566 0xf5454340e1871e 0xc8609d82888527 0x23021b9c62511e9) (w 0x132433f4495982e 0x13be4c7844289d7 0x31322d0c39712f1 0xd0c3af45fb8d16)))) (q (q (q (w 0x20c636988dc8ebf 0xe0c44082530ebe 0x21a42fd883306ae 0x7d40fb8b0f078a) (w 0x120c25e88970582 0x31ea160c4b90176 0x7840ea88cd0a82 0x23222fdc48308fe)) (q (w 0x24b463d4867824a 0x1d724cfc869131f 0x1d724e7c18f021e 0x2322513c18f0222) (w 0x12e42e24a498a22 0x234c3458abb897a 0x4741b64ac591aa 0xe6c1ab4b0f868e))) (q (q (w 0x31be19d8698982f 0x31c61ae81150eb9 0x20ca67bc68b11a9 0xd3c5f88147192e) (w 0x17ec3fa8abf13aa 0x31ec51381b5081e 0x21a435d83cf0a6a 0x237446c86a318e2)) (q (w 0x33dc36986db0dae 0xb4c16c863f119e 0x120c23f82b305ae 0x2b1446a82c10c32) (w 0xb661e8899e8583 0x267e241847f079a 0x267a562c5e512c1 0xb0442782bf03ea))))) (q (q (q (q (w 0x1732160c0bb0906 0x8bc3ae45cd8bba 0x16841cb8357133f 0x33de1ea86ce992f) (w 0x21a2689c5c511a5 0x11fc32483cd1422 0x1926419884f0906 0x1fd268dc0e506d9)) (q (w 0x1bbc0bd811d1582 0x7ec102821705b6 0x2aba68fc8a90f8a 0x116c361875d002e) (w 0xd44469876f01ca 0x12b43bb8d1f13aa 0x20cc19588a90f8a 0x1a8c35d853d0a6e))) (q (q (w 0x340c16083bb0676 0x18641e78c7b078a 0x2354324863f119e 0xf84558847f0906) (w 0xcec551836d07aa 0x237435186db119a 0x192431f88cf0da6 0x5ec06e4d1f91aa)) (q (w 0x234c20983bb0b02 0x3496134838b07d2 0x31ec6928d1f1101 0x11fc1e283cf1a06) (w 0x20cc19582c10906 0x2354324863f119e 0x8a44964d25848e 0x34bc0b383bc9a5f)))) (q (q (q (w 0x32dc63d4d338172 0x8a469988970792 0x3494434848308fe 0xb0641986490582) (w 0x1a8c6818a9911b9 0x12ec23f84bd0d52 0xe2c14d4cb78906 0x186434589d503f6)) (q (w 0x234c31f88cf0656 0x70c5174d258b9a 0x2afc3fa8143028e 0x95c36d83a1119a) (w 0x12b4102834f1a3e 0x8c69288811152 0x234c30c85810b2a 0xa6c31f88cf0b9a))) (q (q (w 0xb04345829d009a 0x7ec46a86490656 0x3134434432b9066 0x7ec160868b0656) (w 0x18644ea883311aa 0x18fc46785cd11a6 0x235441986490582 0xb0436b88d88583)) (q (w 0x147446642c191aa 0x25f421580748657 0x2c425b852108ca 0x83c14345cd8972) (w 0x347e36b88d48c93 0x3496357833d0d31 0x273a699c3e9076d 0x89c11d840f012e)))))) (q (q (q (q (q (w 0x31ec089835d06b2 0xf341e8853510d2 0x2c4241847f0d76 0x18fc41886a3109e) (w 0x24b2418c61911aa 0x2aec46949cf83f6 0x34de4ea88ce9a6b 0x21a435d8541131d)) (q (w 0x11fc69b81fb041e 0x233c46686a30906 0x1b4c36d88dd1a6a 0xb0430c88d51062) (w 0x20c612385ce8583 0x13f41b3844d050d 0x23242ab89b309fe 0x167445c8abd0d26))) (q (q (w 0x275446985db160a 0x2ce269ac20b119a 0x1a2c1604d37821a 0x8d43ae42c191aa) (w 0x304c2bb468b8446 0x104a609c5571366 0x26cc1ea8c130bf6 0x237446485fb8d46)) (q (w 0x23341c6868f0da6 0x235436d88d5156a 0x2ad636d88d48d1f 0x31ec69cc1131671) (w 0x2924241847f1852 0x235436988dd0aae 0xf143c589e69a77 0x1e2e3e284ad15c6)))) (q (q (q (w 0x34f63e284ad13cd 0x1dec469865b0ec1 0x17445c84d30bb6 0x15e40a285370a7a) (w 0x34f40dd81230aee 0x155c46a88a9095a 0x32c684828a9a7b 0x70c1f285790eaa)) (q (w 0x1f1469e809b00ae 0x3d41e285571152 0x26f46088d270f16 0x155c69d8869196e) (w 0x233446486d311ba 0x1a3c3fa8a49156a 0x1fd2347c8d506be 0x17944e288b900ba))) (q (q (w 0x82c10388cf10d2 0xc24141828903f6 0x34d23c5c32f109e 0x234c2e888cf0c62) (w 0xcbc427878b04a6 0x13fa3c5c6d311ba 0x23244d9855706ce 0x94c46985db157a)) (q (w 0x15ac36988dd0d46 0x235446c868f1102 0x323c38380fc956b 0xdb402a805b01ca) (w 0xcec5168649079e 0x2af635187c5095a 0x22e22fdc3990bf5 0x17442ed88cf157a))))) (q (q (q (q (w 0x160434c4abd826a 0x22e42f288cf1a6b 0xcec55e88d310fe 0x26cc1f085fb10d2) (w 0x1b4c46e86a30a12 0x2204464856b0f16 0x50a2fdc8d50d1e 0x2e4c5de8287003e)) (q (w 0x2f1c1f083e3191e 0x1f14256836d06de 0x1fd455f88671152 0x23743518ab50bf6) (w 0x1a3c44088d50da6 0x23322fdc56b11b2 0x17ee46a85fb0db6 0xe5c51f8979133d))) (q (q (w 0x2a8410e82dc8d1f 0x1f2405c80b10eba 0x1f261158d2c8f17 0x340c1e78c7b0f16) (w 0x21a41e683c5109e 0x20cc241847f192e 0x23542fd8833066a 0x94c1b745fb8582)) (q (w 0x267e41888d290cf 0x2a861ea89f106d2 0x2ad602f86f70dd1 0x2af611c82250eb9) (w 0x27f255fca291191 0xac03a4d2d8722 0x286463d4d3b88ca 0xf344348d3d87a2)))) (q (q (q (w 0x120c23f884f081a 0x23542fd8691065e 0x347c25e84b70582 0x17ee2e98aba8583) (w 0x1d246ac1f704e1 0x25f6232897d085a 0x22e268fc58503e1 0x1a2c5a64d3f8a42)) (q (w 0x350e08283549a83 0x305a6a2c1f31601 0x11fc69e4d478d16 0x213a69ec39b0906) (w 0x31ea69ecd3d1a8e 0x21a423f8483079e 0x2ed44644d479a7a 0x234c63b88b89a93))) (q (q (w 0x352e16085fb0bd2 0x14d453c4d4d8d42 0x40c046818f1a9f 0x3294469826d0eba) (w 0xc246a688cf0c4a 0xfa407088cd0826 0x228c42786d903aa 0x1a6c16083c5079a)) (q (w 0xe546a38d3d10d2 0x353636888dc994b 0x34fa652c525194a 0xb0436888dd18ee) (w 0x25f445c432b8656 0x1b4446e8c771a96 0x234c19586d9119a 0x12e405884b70bf6))))))) (q (q (q (q (q (q (w 0xcae65282770582 0xb041958625119d 0xcac65b86ba8657 0x25f636c88cc8657) (w 0x173445c8c771a25 0xb0425c84bd0d3a 0x344e4be8ca504ee 0xc5c3808123173d)) (q (w 0xb043e284ad15be 0x19443b0805d0a16 0x14dc29e86c30cb2 0x17ec467820f196e) (w 0x22a42568c7711a6 0xcac69e88690582 0x25f42ab8ca50fea 0x352c69d846c8657))) (q (q (w 0x19d425c80b1096e 0xb02236c56b0582 0x1a7c2ef88d31806 0x22e423688cf0b9a) (w 0x25f413b8d130656 0xcae6a688c9194a 0x1a8c36c8d491199 0xb0436888dd0caa)) (q (w 0x49461b87f488db 0x20c22e6c1191192 0x11b446984b9097a 0xcec6a385cd06da) (w 0x21a434e869f1102 0x234c1958abb1a7a 0x40c0c7432b88da 0x164a236c75d011a)))) (q (q (q (w 0x75420945cd841e 0x15da34fc38d0bf7 0x2502418c17502e2 0x33b41dc48cd8732) (w 0x2fec1ab81670d16 0x2aee05c84830732 0x213c1138bb3119d 0xd64019868b0eba)) (q (w 0x2afc34b840706ae 0x1fd41ea83e91102 0x7d434582be973f 0x24b45fdc0bb0906) (w 0x2e7c05c8167076e 0xcec67b8abe973f 0x12ec25e8a991102 0x104c0da81449807))) (q (q (w 0x13fa652c30904fa 0x32943408cf78d82 0x2324288812506da 0xea419d8abf07aa) (w 0x300c46e82771102 0xcac46c82c10fea 0x22e2652cb9f10d2 0x165c02e88cf0baa)) (q (w 0xd3434c4d13850e 0x12f42e782471a26 0x46c0774d138972 0x162c5d086ef0de2) (w 0x12b40ff820f069e 0x1a5c16088a90f8a 0xe42cf86448ddf 0xc2402680f105c6))))) (q (q (q (q (w 0x1bbc141828706a2 0x2bd41238d130d2e 0x234c00b808d0b9e 0x195432c86510eba) (w 0x29241f48a91150e 0xf3c63d8ca506be 0x11fc25e83cd109e 0x19d43e284b90906)) (q (w 0x237435183ab02b6 0xb045cf88691806 0x1bbe19588d90fea 0x115c0d18a731595) (w 0x19e433e86c50d86 0x1741448317061e 0x91c2ea88b90a32 0x120c25e85cf15ea))) (q (q (w 0x19d445487c50972 0xcac46c88dd0d46 0x233c2d8861d0c56 0x29263fa82c10c4a) (w 0x18643ae842d0b59 0x2b2e1608625119e 0x17fc2d784350eb9 0x233c19586751596)) (q (w 0x9dc30c82c10c4a 0x2b2c1498aec9597 0x18b44278a4911a6 0xa4e35186bd0582) (w 0x213c3128abd119d 0x2372524c2c10c5a 0x1fd452482931806 0x2afa149cb9f10d2)))) (q (q (q (w 0x2e546858adf1722 0x164c24880fb0dc6 0x31b45958c6b169e 0x237453c8abd119e) (w 0x1bbc42781fb1806 0x2e7c4348293079a 0x1fd445487c5095a 0xa4e05c81690582)) (q (w 0x2e4377c3ab02d1 0x1fd455d8d028feb 0x2926149848308fe 0x40c0ac857d031d) (w 0xa243ae804d011a 0x15f61bc824704da 0x2741788c0509a1 0x1b843ac877907ca))) (q (q (w 0x1574315861d08fa 0x2c8454886830346 0x15f4469865515da 0xc2419c856b1192) (w 0x7541c684130dba 0x1f1425680bb0162 0xa4c13b86751152 0x32dc1af832b0582)) (q (w 0x12f425d8a9911ba 0x120c23f87f51a06 0x11fc3fa8d0307d2 0x2a1c3ae409d8906) (w 0x18944678abd127e 0x1fd468182c10c32 0x11b2058c48308fe 0x2c435d8535150e)))))) (q (q (q (q (q (w 0x120c23f87f51a06 0x2374351829303aa 0x213c25d84bd0d9e 0x2c65248869079a) (w 0xf54532899f1545 0x21a404e88810162 0x27625c84bd1492 0x12ec25e83ef0d9d)) (q (w 0x2c6241847f1a06 0x27605c809d02cd 0xf1c4348d41109d 0x2741228897078a) (w 0x2a8404e83b88173 0x220419d84b9097a 0xf1444b40b98172 0xf244c740b98172))) (q (q (w 0x213c345847f0906 0x2e44348897078e 0x2ec04e83bc8177 0xa4c1598c708527) (w 0x2ec05c88690d16 0x213c05c82d88527 0xb6623f84830526 0xb645fd8ced0775)) (q (w 0x2e443480bb0526 0x116204ec09d0906 0x175c2e240b98182 0x27441984b9097a) (w 0x20ca149c8d30177 0x1ca410c409d813a 0x17842e2400d801a 0x27425c84bd11a6)))) (q (q (q (w 0x1a8c32a8d4885b3 0x35344be82c105b2 0x22041c5837685b3 0x464123836707aa) (w 0x10ec5f385c115da 0x2364351809d0a1a 0xcae160865505b2 0x5219ccc970139)) (q (w 0x1e2a236c35b043e 0x234c22d8a27011a 0x146c46488b90656 0x225c19381db0afe) (w 0xf1429a884f102a 0x21a453c83cd079e 0x233c32286250672 0x120c25b84bb08fe))) (q (q (w 0xb6435e86dd013a 0xa4a19cc2c10cea 0x146c46488b90656 0x19d416c86bd0dba) (w 0x2322149c3390582 0xce405d88d30656 0x12dc2f689da8177 0x22e2160c09d0972)) (q (w 0xce414982c10176 0x20541e480b08177 0x1a3a149c0bb11ba 0x2741e288690226) (w 0x2ec05888dc813b 0xde204ec293013a 0x75456040b18716 0xa4e06286828177))))) (q (q (q (q (w 0x15e2160c5e1132d 0x11aa16cc5770916 0x177c417432b8836 0xbfc33843398bc2) (w 0x120e07088a288ff 0x1212256cce310b5 0x10cc2d74485813a 0x10c427a44338472)) (q (w 0x190c21944318222 0x2a04019818e8867 0x217225bc09305b6 0x27405e44b9879a) (w 0xfb604e83ec817b 0x269a25dc09d0ed9 0x27453044bd813a 0x1a2e04e8a5a8afb))) (q (q (w 0x2aaa347c09d1585 0x27418f4729813a 0x1d6604e8a22863f 0x312a3aec09d13bd) (w 0x274630476d813a 0x1f1604e8c668f17 0x25d203dc09d00f5 0x27417e47f5813a)) (q (w 0x27604e897a85fb 0x159240ac42f0909 0x1ea22b2c57b0a5a 0x299c4124833886a) (w 0x7cc138484f94b2 0x21a61ea837684e3 0x512440c0f11869 0x10ac27a4897833e)))) (q (q (q (w 0x22e608c81449153 0x2326321863b1a01 0x15d2218c54b0861 0xf3c40c48cf89a6) (w 0x236640a85aa91a7 0xe0246ec2650179 0x12466b493f87fa 0x22623c5c38b0f16)) (q (w 0x19ac2e74975878a 0x173c3c885c692f7 0x25f603880bc8f23 0x172a4c7c06302b1) (w 0x7dc30b499f84da 0x276e28f8158934f 0x216c32086391a01 0x288e038815893bf))) (q (q (w 0x289e0ee81cd0179 0x292621a82390b59 0x52405e826f06ed 0x228a52cc1dd039a) (w 0x1f141504a5b878a 0x9a43e24a6184d2 0x2a6631d85ac94cf 0x256a550c0db0d21)) (q (w 0x2aae4238a4f1516 0x11a255dc2050dc5 0x25ba55ec029006e 0xe0255fc21f045e) (w 0x1b0a561c26f07f6 0x2baa565cd270ede 0x5840774aeb8962 0x7060e08cc282c3)))))))) (q (q (q (q (q (q (q (w 0x1f3a5c8c19f09fd 0xbec1394b9f846a 0xeda139c381076e 0x25f20fbc38103ee) (w 0x10c281497d808a 0x7dc1394ba1807e 0x9ce0e4818483ef 0x2fee20b8cbd1155)) (q (w 0xa2a601c43b1979 0xbec67e4c359882 0x31861db83791897 0x2b5a633c5251041) (w 0x89c3e74c718cb6 0x23741bb4c978476 0xe441bd48dd94fe 0x87c11789d094ff))) (q (q (w 0x1b8c3968258994b 0x87c11787ce996f 0x330e1328298997b 0x1402671cccf10e5) (w 0x142427f4ced81ca 0x32c2bc4cfd8aae 0x344e2f2895e9a17 0x34ee21485e508c9)) (q (w 0x1212139c16504e5 0x344c58bcb170c6e 0x34fe62082889a7b 0x23aa58bcb1712bd) (w 0x88c3e74d41992e 0x212c63b88589a8f 0x31dc4084d4990a2 0x13f26a5c81d103e)))) (q (q (q (w 0x25ba6a6c43b0a0e 0x1140aa4d518216 0x10a42f6846a9aa7 0x26626abc0731aab) (w 0x266613485d718fa 0x35662de86931641 0x5541ad80471221 0x4342364d5b821a)) (q (w 0x11b66ad8069008a 0x89c3ce4d5b8722 0x1afc2de4d5d8476 0x12d456c4d5f8d32) (w 0x193412385c895b3 0x342e0638d0a9ac3 0x172c2e281f3175d 0xc60188436975f))) (q (q (w 0xdba21bc6930b2d 0xd626b1c03f0082 0x8ec4e0439f873e 0x8d41ae4d65844e) (w 0x35a611a89c09acf 0x25a6b5cb4700bd 0x88c4d24d6d815a 0x35be5e18368934b)) (q (w 0x272a6b8c2530ebd 0x6b40b34d7384a6 0x266c6b48356835b 0xe603580389aeb) (w 0x35de3de8bfd0d89 0x16626acc6551ab1 0x31544724d798d26 0x35ee4718851090a))))) (q (q (q (q (w 0x1dbc3cd84c70de1 0xef2263c4af0cc2 0xe7a0d6c3b7035a 0x1a8c596439f821a) (w 0x10c415b8484877b 0x35f603d8015076e 0x2f562ab850717a9 0x34626bfcb9f06b9)) (q (w 0x12cc3644d81863a 0x7a412d4d83896a 0xc0618083b69b0b 0x222c4418c7710f9) (w 0x11b61ce846c9b0f 0x15e26a5cd4b102d 0x16c422340b98172 0x874131829c9b13))) (q (q (w 0x301e32a8c069b17 0x2e6a6c6c05b1241 0x24dc4f24b9b8f2a 0x42411d83549b1f) (w 0x124424b859c9b23 0x1ab42a986c69b27 0x365e62081449b2b 0x1a426ccc6f90efd)) (q (w 0xbc42de4d9b8c9a 0x2b943bf88ce9b3b 0x166c45748cf8de2 0x1e722cdc419082a) (w 0x2014412807b021e 0x36861278b929b3f 0x1dba6d1c48d0af5 0x89c2d34da58c12)))) (q (q (q (w 0x36a631c84849b4f 0x209411a82230f39 0x87c11787b09b57 0x3572114cdab0452) (w 0x8bc3d44d5d8462 0x2afc41f4dab900a 0x33261058cc8957f 0x36b620b84190b75)) (q (w 0x36be113823b1539 0x36c611a822312dd 0x36ce2e784390a01 0x1a626dac06f02b1) (w 0x8a41ab4db78692 0x1ec5d68a0e9b73 0x35a41ae4dbb903a 0x15826b4c07b175a))) (q (q (w 0x1741444dbd8f1a 0x63c04689689b7f 0x10642ca4dc180f6 0x4944284dc3882a) (w 0x2d7e5b08b5e9b8b 0x2d8640e8d6910ad 0x35a610481fd0dcd 0x244c3b0872d04b5)) (q (w 0x371e2ca8b990b0a 0x3726321863b160d 0x372e0c7808d12dd 0x5125b0cb61113d) (w 0x2ef41b54b119622 0xbee17d88d49b9b 0x350a018c4a30061 0x7745ee48d58732)))))) (q (q (q (q (q (w 0x31262e88c4897bb 0x311a4b2c5d712c9 0x10c5754c478ba2 0x33fe03d8cfe95d7) (w 0x2e5a52cc38d14b1 0xe2c5304b978832 0x12d625a84c694c3 0x35da263c0ad19dd)) (q (w 0x2dd44674cef9b06 0x2dd64bc8daa919f 0x6740cc89c906d5 0x19641278d6e8333) (w 0x2cc434a836a833b 0x8a41aa4d438326 0x2f0e5e18a289adf 0x105420c8599115d))) (q (q (w 0x360e399879a9aef 0x36ae02180410b7d 0x8f26e7ca190fc9 0x1e9211ec5a5086a) (w 0x42c4c74dd18222 0x374e0188186931f 0x31e26c6c0551b19 0x174450585a5133e)) (q (w 0x10d408584f49bab 0x376608588a89baf 0xdba6edcd1d11b1 0x35860928bc31ac2) (w 0x2a726eec55d09f9 0x4543d44ddf822a 0x378e08887ce9bc3 0x2a5a6f2c111031d)))) (q (q (q (w 0x4942804de7848e 0x37ae2c385ba9bd3 0x16926f6c1150f9d 0x188c3bb4def8c7a) (w 0x1ec6e546338c66 0x37c608a896e9b97 0x372a31ec63d0b5d 0x3ac0a04ce599ca)) (q (w 0x37ce11087749b97 0x25826facb9f1259 0x119406d80750052 0x216203ac42908d6) (w 0x1d2232ca9d0446 0x2fd2235c5210bd2 0x142c49d45e98aae 0x258600787a49277))) (q (q (w 0x18f26fbcbbd0d31 0x366c3614427884e 0x35766ae835c8c7b 0x22e26cdc07b1089) (w 0x163c35d48b9809a 0x9fc0a2458f8d32 0x37ee5cb85989bf3 0x347a597c6a3165d)) (q (w 0x1f2c4a642ab8556 0x43c6944dfd9156 0x2326464885a821f 0x2d22694c8c71bf9) (w 0x127c0324b49832a 0x37fe0fd8ade9bfb 0x19ba700c20b0505 0xd5a337c61505fe))))) (q (q (q (q (w 0x345c5e44c9d993a 0xd1448e4e03876e 0xcf443c4e05868e 0x10dc35d4e078676) (w 0xedc17f86ce9c13 0xbf42d642ff87fe 0x314610b8c509c17 0x84e318821313a9)) (q (w 0x229a706c54b0909 0x33d620b841519ea 0x37ba707c50b11cd 0x20542d64def902a) (w 0x339603d8ce49c23 0x169a285c50b11e1 0x1ec3e74e138c76 0x251617e89449c2b))) (q (q (w 0x13fa70bc1a309fd 0x243c4554e198a5a 0x225e0ca88969c37 0x3876019802f0309) (w 0x2a9270fc38306f1 0x7cc1bc4e218342 0x276e08689da9c47 0x2adc473850b1001)) (q (w 0x119c2ed84468a17 0xbc6b6446f88de 0x35b60c4818f02d2 0x172c2e786670c01) (w 0x354e0238d529c4b 0x2d3262bcc5702a9 0x3a434c4e278452 0x5040a2801901fe)))) (q (q (q (w 0x1b241748bfc81d3 0x94c4954e298d86 0xc4c7004e2b8caa 0x13f40958aea9c03) (w 0xbc45354e2d89fe 0x38c633c89ea9c5f 0x45a719c5571529 0xaf41db4e358066)) (q (w 0x38e621284849c6f 0x26863b682b11341 0x38ee15b831f05bd 0x37aa68bc3ed1a2d) (w 0x24b43f24deb8c9e 0x11a425f86829c7b 0x1ec04680149c7f 0x390e089818e9c83))) (q (q (w 0x24ca722c5570a05 0x1fa2499c9e513c6 0x1d8c3be4e4780f6 0x1a9430f86ba9c93) (w 0xc5c187894c9c97 0x393e38683d29c9b 0x1f26161896b0f91 0x2e4a6b3c1151acd)) (q (w 0x219c6b9836d05ea 0x30438f4e5184a6 0x395619885029ca7 0x298a72bc0f917b5) (w 0x1aa434c4a6380b2 0x44421a84f49cb3 0x397610382829cb7 0xa225c6c6af1719))))))) (q (q (q (q (q (q (w 0x398602d8e5f862e 0x398e32b82510b81 0x1e426c2c27b1b09 0x202211fc23f03e6) (w 0x37ca732ca770792 0x258c2f68d5713c6 0x59e0b383ba9be7 0x4b2733c12511c1)) (q (w 0x39a61b68369033e 0x321464989bd190d 0x1b8c02a8456990f 0x28dc4a687010982) (w 0xc3c18b8704946f 0x7f4104891c9cd7 0xbd40948a3683fb 0x16242c3891306da))) (q (q (w 0x291c2e085590d2e 0x94c21d8d4d144a 0x152c2128c809227 0x15ec065828a946f) (w 0x2b7a6a6c1c300ae 0x1652736c2c90596 0x14444714e6f8c4a 0x39ce4d0818a9ce3)) (q (w 0x27046f2c08d1bc9 0x198273bc07b1ceb 0x2d8c0548795062e 0xaa456a873b0e6a) (w 0xecc362811d0c1a 0x1d7c12589c716ba 0x18361ed83430d46 0xcc0868d451381)))) (q (q (q (w 0x1cee1c183571672 0xd62156c2ad0599 0x392c57242cd822a 0x22c43ea86d31202) (w 0xf4450c881c95ab 0x1ff26a2cd7510ae 0xe6c47f83991ce2 0x6dc0a04d759a8a)) (q (w 0x93c2f74e798242 0x17be21f8aeb0ece 0x27d40a180510a02 0x39ee0928b551cf2) (w 0xd742f7830f1bfd 0xdb45de85010e02 0x234445887d51242 0x1ff409283971076))) (q (q (w 0x1cec4448d450732 0x6f60de8d0e9bff 0x23d42fc832b1655 0x7ec45f851b12aa) (w 0x5141ae804d00ba 0x3dc0de8dff036e 0x49473d80f101e6 0x1f546ba844711c6)) (q (w 0xe643fe88b10fae 0x23fc1cb883b0cea 0x351439d88890736 0x11d424782ac836f) (w 0x1cdc3be8adf09a2 0x2dac5b481fb0d0a 0x2d841ae862d0626 0x6dc2b588b10faa))))) (q (q (q (q (w 0x1ff45ae809b0146 0x22241cb883b0732 0x13fa04dcd450e76 0xab60908141032e) (w 0x26c1a38e171451 0x1ff409082ad01e2 0x1cec4448d450732 0x31c38f409b91c6)) (q (w 0x7ec18982828657 0xdb41a1892d16c2 0xe5c41d873b1112 0xa2a223c81d1a8a) (w 0x1c7c18b8057139e 0x23443ea844705e2 0x20ec2b583990ffa 0x6dc40e8d45072e))) (q (q (w 0x33b46ff44478136 0x17402b80190bde 0x1f540a0814501e2 0x20ec1cc87fd1162) (w 0x1cec4448d45072e 0x3c4606828a891f 0x2e4c38f8143062e 0x111c514836f049e)) (q (w 0x22c43ea88e3091e 0x15ac1cc87fd11a2 0x1cec44483971076 0x26e04d81b71a8a) (w 0x1ff404d812511c5 0x351439d88890732 0x23fc1cc87fd1ce2 0x29e204dcd450736)))) (q (q (q (w 0x1b6c47e41b78c32 0x159c17f409b8136 0x24dc3698646888f 0x3534584448f925a) (w 0x145c3118e6d0596 0x18c41058e088bf3 0x345447a85350e6f 0x5944e080bd021e)) (q (w 0x215c1e8881d175a 0x348c1db82b7057a 0xe5c41d87d70772 0x1bc23becd45080e) (w 0x1dbc29e857b0386 0x1e6c2a9855b096a 0x1b145228b618cc2 0x1df444f89f907b6))) (q (q (w 0x1f5435186dd0cea 0xe5c41d88d11162 0x23b428b873b1112 0x1ff41cd88ff0136) (w 0x1af43018d450732 0x254635789508efb 0x672606c02901c5 0x18b4567419d87c2)) (q (w 0x14f40dd857a99db 0x1e543cd87610de2 0x19fc3428663062e 0x39345ae889e9a1f) (w 0x198c16e8683056e 0x1d8447a8795046e 0x343c30c862b0c4a 0x103446888b10faa)))))) (q (q (q (q (q (w 0x145c67688570c06 0xe643fe809b11da 0xe6c47f873b1112 0x1df448086d311fa) (w 0x35d66a283971076 0x14dc2ba855111c5 0x1ff404d88ed0a2e 0x35141cd88ff0732)) (q (w 0x37fe53d889e91c7 0x215c4718d7513f2 0x1b4c47e840719da 0x1df448083971076) (w 0x238e39d88891a8a 0x215c1e88bad06b9 0xedc0fd82b7057a 0x93c187889f0506))) (q (q (w 0x1b4c47e840713f2 0x1df448083971076 0x2eb639d88891a8a 0x1a9c29b85550a65) (w 0x37343b086f10336 0x198c51787950f36 0xc4c5b486810f06 0x8dc4b8419b8c5a)) (q (w 0x1aec30c862511ea 0x132445f86a70a6e 0x13145d6819b10ae 0x1b4c47e88e3099e) (w 0x23b4301877d1202 0x1ff41cb883b0136 0x1cec4448d450732 0x15563ea88b111a2)))) (q (q (q (w 0x15542578b5d1bfd 0x13145d6819b10ae 0x1b4c47e88e3099e 0x1f54301877d1202) (w 0xe5c41d88d11162 0x26c476873b1112 0x351420383990ffa 0x38c04584848aab)) (q (w 0x227c1db82b1017a 0x6445c38b5d009a 0x145c39d88890fae 0xe6c47f809b11da) (w 0x103420383990ffa 0x22e2aa8d45081e 0x150440e8d111ce9 0x1a9430e86bb0a6a))) (q (q (w 0x351404d88ed081e 0x1d847268b9a8efb 0x22fe2578d0f0c56 0x3c46878a0f06e5) (w 0x4840458141097e 0x22c43ea88bf0376 0x20ec39d888911a2 0x1ff44768517072e)) (q (w 0x1b7435e88ff0732 0x19d404d8d450736 0x3c40bb408b8efa 0x36ec50781bf0a82) (w 0x189417188f500fa 0xa0c0fd840d0c32 0x25dc0ad830f049e 0x1ff447689f9113e))))) (q (q (q (q (w 0x22241cb883b0732 0x35141cd86dd0e76 0xda203ec6750136 0x1a0426282f51c0a) (w 0xc3c5a3807d0d0a 0x22c43ea808b049e 0x20ec39d888911a2 0x351404d88ed072e)) (q (w 0x2834171407d8efa 0x186431288f5046e 0x1a9c29b84850d76 0x23b42aa840d00fa) (w 0x1aea03ec09b1a8a 0x66a045c6a70a6e 0x1a543528b6705ea 0xc4c3c1862d0d02))) (q (q (w 0x66e67684c5099e 0x23c0fa8d650481 0xedc721892d090a 0xf1c35d889f0a6a) (w 0xf44316881d0336 0x1b7435e807d10ae 0x222446888b10faa 0x155420784070e76)) (q (w 0x23b41cb883b0cea 0xe6c1cc87fd0136 0xb44e0407d9a8a 0x23d411b8a0f05c6) (w 0x66e6a2840d134a 0x15c06589730d89 0x66c30f8ad5096a 0x154c2ad85f910ae)))) (q (q (q (w 0x1f542bd8577091a 0xe5c41d88d11162 0x1b4c48086190d46 0x23b428b807d11fa) (w 0x23fc1cc87fd0136 0x1cec4448d450736 0x188c73688ce8337 0x1c3424283d3090e)) (q (w 0x6fc0e181bb0e02 0x234445887d50336 0x15541cb883b0696 0x23f436989010756) (w 0x26c476851700fa 0xe6c47f83990ffa 0x4ec6d1419b9a8a 0xd145a38289123a))) (q (q (w 0x154c30282eb023a 0x349c362836f06d2 0x1f540cd83e1049e 0xe5c41d88d11162) (w 0x23f436989010d46 0x26c476851700fa 0xe6c47f83990ffa 0x1ae439d88891a8a)) (q (w 0xdce0fa83b68337 0x24b4721802f1382 0x29e429a8541103a 0x101c04d88ed0336) (w 0x1b4c4808d45081e 0x2d820cdc07d11fa 0xf6c4a886c51756 0x66c44f834313f2)))))))))) (q (q (q (q (w 0x23f436989010d46 0x26c476851700fa 0xe5c3fe88ff1076 0x1f546a283990736) (w 0x1cec44488d11162 0x26e37c879a80fb 0x24820cdc6411b51 0x50c1b680fb01ea)) (q (w 0x15565c3833b178e 0x2684158817b05bd 0x2344e045f98eda 0x1a7e1f4869e8c47) (w 0x2704242808d1c75 0x1cee03d87d70a96 0x1a023bec1791341 0x2d423eac7bd1c52))) (q (q (w 0xa8a3fec98b1576 0x355a41dc0730742 0x5244c048898a46 0xfb467d4149944e) (w 0x1f5c73b81d90eda 0x1ef471486829163 0x14fc2bc81c10372 0x13246318bd50aae)) (q (w 0x238e1158d8091a3 0x26f408c83d5197d 0x1ef2476c55709fe 0x188a47ec1c30376) (w 0x22c442b462380f6 0xf141e6881d113e 0x22c603e8871079e 0x1a1239dc73b10ad)))) (q (q (q (w 0xea247fc4cf062e 0x1cec44f49019a66 0xf3c1e283cd103a 0x1cee458807d10e2) (w 0xb6c4b8c1fb1c11 0x184c31d831f11ea 0x1cec30c84a5090a 0x207444f88570c46)) (q (w 0x1f5c1e783c5079a 0x22c429a807d10e2 0x188e060845680fb 0x13c627884f302b1) (w 0x13ce34789bf144d 0x32fa39dcd830cc5 0x1254445481d825e 0x1f3224ac7ff11ca))) (q (w 0x4740b048579452 0x1d4c373871b01ea 0x1f0401d83e70eaa 0x3c3cf893f0f72) (w 0x293c02380490026 0x58605980ab016a 0x32c402480471631 0x7b98f72)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,1338767792904755849467804898082820),(24,125357748953229),(28,60755754297986471634763909),(47,9740205143287027277828),(48,9740205152083120300036),(50,62870636635070970534658181),(58,70126147119322284827148440),(59,900803498022609028),(60,900812294115631236),(61,102815948365981),(62,1884262),(69,7248552027),(77,3006729),(78,97318121750662),(84,14942214005766452543494),(88,104465886945446),(92,29319919509901367455547409),(93,855779048298881177),(94,95668115996806),(107,900812295256481924),(110,6494033130149181694050),(112,136901748514982),(116,5598247137599376111516679091200022),(135,125906229371013),(150,10256777031044749778962),(152,10604445847),(153,12215107735),(164,8006711179641292529798),(175,1825580282690812405835944039596036),(176,12332825134439121740117154354839924655765800034308),(177,10404391531424638001170),(179,855786744947392668),(193,132503366246454),(204,571991241227755547),(205,16175177901),(206,572019278774394921),(214,12550750364),(217,67102393593621030745907350),(219,15905841244),(222,3246811620502199779345),(224,3579091737048036646929),(226,193132549993065123368197554182),(251,8486358060652213633174),(254,17614096554156082120578501895277133830),(265,56631627259949),(276,99516875636776),(286,584377824689656666505696551074),(287,71939609689752172338913443),(290,12550856858),(300,10846928735012546469922),(301,10847144907794660253730),(302,10847144912193109418018),(303,391847256133115929),(312,819750800968704165),(313,6899798442230055862412),(314,126456052408487),(322,5963280979563874981633266538528776),(329,508967234253758473),(330,534841180249096177520994607154),(335,574464631308560197744541761668),(341,49515893028487522547644576202355933219),(342,3247018800379112661012),(352,136904701190297),(358,12349513861),(364,436900846807654432),(380,572019281996030039),(381,100067035119783),(382,15906676909),(383,140202632241327),(384,102816082641063),(386,9150485880551171358823),(399,6899879515820582477958),(400,1771072099553774870551),(405,237708063404263600999889076230),(408,140203706007647),(412,1121524415822626856),(415,14647012061241271173124),(441,104466155348131),(447,7010591510957521100953),(457,16711630906),(463,16711590041),(467,217894071489105704831718440980),(474,8707723493135684427916),(478,8523374642),(495,4685869343927108313108),(502,105015910989958),(528,1459208065542299652),(529,1459221259950268420),(531,8892375604549394178212),(536,118761014403205),(537,1044961021390069893),(539,67627213692964),(542,179226167279687),(543,179227241021511),(544,179227241136199),(545,1638599),(546,128106528039079),(547,1148541062832578718),(557,1040434329870999715),(562,8855252397631707414572),(565,9187509983536232071320),(566,118759403888793),(567,8892303535410215682184),(574,14942340130748496445506),(575,1144046262788374699),(577,1121496923670249530),(578,1917132),(583,9408906930220904456326),(586,8855337975371818467431),(589,1080978822957408400),(598,614088383972280810421504376876),(599,2292174757820739162940200003551238),(602,18445188629502782599727253331441336326),(603,61963942288379895728021637),(604,139649520484405),(605,132503030710406),(606,7010586999660439797894),(611,4219248810406530747288944932692101),(616,12396644407632368042000),(617,12396716465226405969936),(625,1080987069898653896),(626,1080978823225868432),(627,1080987069898653840),(629,508967238280945737),(630,923325895078477964),(631,136904768544952),(632,8154348190872022229128),(633,842273747243311238),(645,136354475475033),(664,136900070375536),(668,4685909893919765954589),(682,16118674494075821739879493659625963528),(688,12913153249393756520478),(689,12913288357932669026334),(690,7099155351487940967603626408411166),(691,15034212510),(692,17047478430),(702,1144019318377005114),(709,15053020601789300105250),(711,549494686050983986),(712,549499084701319205),(713,486444288650280980),(717,125351573872676),(720,12148088995),(724,8892375604548789969065),(737,3246955748884884955141),(742,486444288650321940),(748,91813382119477),(756,572010484828921881),(759,138847170195919463904610032227525337333764),(764,71333523232275341658792070),(765,855785096082595993),(774,11601806721806204522825136240354796246042310549510),(785,3246987285079943028753),(793,15053034105989635784749),(794,2271899778577775274351287710793772),(798,596758434119136651311957622878),(803,131957302001836),(804,454892702174330888),(805,824258248953847960),(809,508966138701799465),(816,13503521126143666995246),(817,13503584176538450182190),(823,131957436235947),(824,1144046262788374702),(825,1144045712696983726),(835,10872717379),(837,105015642554502),(839,6899906537417675579526),(847,842273747444670617),(870,14794586003383372529668),(879,14351864145614343290884),(880,14352044320389790793794),(881,14499438098204019703812),(882,1058441031329284259),(883,14647012050793696116740),(884,14610172612439680614406),(885,14794766178158820032578),(886,14351918195407746891782),(887,10604470331),(888,15089787958356128956422),(891,3252489),(892,3350793),(894,3219725),(895,14499618279578013556770),(896,14462598659850004201478),(897,3187007),(898,14794640053176776130566),(899,3219733),(900,18278974272894011857553619267084222470),(901,163418362088262686699541282820),(902,3219773),(903,3252501),(906,3252503),(908,3350807),(909,3219739),(911,237708063293524588113074192390),(912,3318049),(914,3252517),(915,3285285),(916,6899866003371560403078),(917,3350821),(919,3252519),(921,3350823),(922,3219755),(923,55531511586857),(924,3285291),(925,10884146518071693852718),(926,3350827),(929,14905473641656705450000),(931,3219781),(935,3350845),(936,3219805),(940,97318390186118),(941,3350847),(942,1040432129505362054),(943,69822948237350),(944,14499618272979467206722),(945,3252549),(946,3318085),(948,3252551),(950,95668317429894),(951,277332120402588647808542720046),(952,14610298737421724516418),(953,262472305979671133941301526556),(954,13355991172),(955,15053020595190753755202),(958,6899861494824130748550),(960,401132468977764085492573405188),(961,216197523877076997),(965,102816619503773),(967,15705145479),(968,130857387237542),(969,4686022466316049661978),(971,109962035494984),(974,92369849450536),(975,139648849444990),(976,125355198283876),(978,89070643478552),(980,89070911914012),(984,94568872706092),(988,1105974),(990,2576145827663652890332513010057222),(994,6752305561031614341254),(996,8707642418445713186928),(999,123156175028320),(1002,172882219932010198501574099842561583742982),(1018,1085464278830760076),(1022,1416234807144242382560597720137242237185605636),(1033,386269332112014665571836854288),(1034,15705350341),(1038,104465886863513),(1048,436900846807261205),(1049,1031432627436093468),(1053,8560194570494699405465),(1062,425883413369146834369548369936),(1063,1026915284315185189),(1067,608020038246875161),(1075,463904850170945558),(1076,828762947891413055),(1087,314473343784951064844527091753),(1088,118753497489429),(1092,1031434828875374745),(1098,572019281995980887),(1099,396351403905458184),(1105,12483231802),(1108,990910678767403141),(1116,680118866185289753),(1119,94294716664883205407557782504267046386700525672538118),(1124,1117023015084687404),(1126,1482905),(1127,11601918232341001958264058928453664007402966614022),(1128,21103786585557719320585928026620141574),(1129,123155772080181),(1130,99516809453721),(1132,128658431582372),(1134,57430765657765662059315344),(1137,6899870508621260488837),(1142,6752197451546182221911),(1150,21103786620222760614342162031935954950),(1151,508966138030661649),(1152,74960300731655474724012184),(1156,83571004678233),(1157,3579078226250094084125),(1158,508963389318815791),(1159,436896997308817433),(1160,99517145063558),(1161,17115778057366090004492059910343041030),(1162,495452588020785193),(1163,72846303856306410151551112),(1164,71333670855769177309012108),(1165,193133457167108237248782532614),(1166,2150158270771006118228631549427716),(1167,12148047893),(1168,1582191373794258791636246970105860),(1169,1085494519158710445),(1170,109963242963003),(1171,436900846807285789),(1172,1062944630822379665),(1173,495452587550883862),(1174,12148048029),(1175,193140408490553001469529890820),(1176,617041529609068566),(1177,8560329707622726180998),(1178,109961364316249),(1179,125906229436550),(1180,495452590436704297),(1181,4685909894469454659609),(1182,572010484896292886),(1184,12349513881),(1185,125906430894253),(1186,125905692557461),(1187,136904768422041),(1188,127558718529700),(1189,49516217569339215357416406451875053602),(1190,2150158270771006118235229424582662),(1191,2292179711394543328832672076382214),(1192,69825297080375),(1193,14966554779),(1194,125906229297286),(1195,7416419879478747119752),(1196,1062975419631304873),(1197,102265454100538),(1198,900819442619162696),(1199,129757943210185),(1200,89070643503128),(1201,125907571646628),(1202,1040457421158719657),(1203,1121522214787023001),(1204,98966919217204),(1205,97318121373740),(1206,815246651652620424),(1207,136350314561656),(1208,90716957876316),(1209,217896489525243902224048005128),(1210,12482953269),(1211,17114292378),(1212,101167217844387),(1213,1148547113099509926),(1214,905319193217540233),(1215,1044935730609332360),(1216,100617059377302),(1217,828762948092846230),(1218,1058471818326024355),(1219,53199119402195294268555396),(1220,56631627382820),(1221,30240126828564),(1222,594281344819634413499311063176),(1223,7969822190145161535621),(1224,1044934630963486856),(1225,12148121769),(1226,828761848581095558),(1227,136904768299161),(1228,8523427186985137283208),(1229,101167217877155),(1230,99517413482644),(1231,1044962120432017571),(1232,6899861494824130789510),(1233,8892362069009352695944),(1234,8707705475438841536675),(1235,1071986469458206883),(1236,102816686727318),(1237,8560118009301034098824),(1238,136902688047273),(1239,1031445275444060308),(1240,7416311779893550694536),(1241,572024229395619902),(1242,44532972683281),(1243,68010047053911997807755400),(1244,810717758425391156),(1245,6789181034780524044424),(1246,69825498636350),(1247,102816619552941),(1249,572019282331623504),(1250,12148048025),(1251,69822948237334),(1252,69825297104947),(1253,60480052568102),(1254,396356904081195025),(1255,12147990565),(1256,10872717398),(1257,508966138030718993),(1258,59380540940324),(1259,69826371133527),(1260,1085496718383685828),(1261,8301863595017275383944),(1262,1085496718383702182),(1263,1117025214644813868),(1264,1085496718383702214),(1265,127558718136453),(1266,127008962584740),(1267,193137688850243785514731831302),(1268,463901000940683272),(1269,463901001410486308),(1270,3691397127),(1271,1143983578275848215),(1272,463904850171019305),(1273,4169401049959085973529),(1274,4464440851152175808532),(1275,12483518615),(1276,32439284391977),(1277,125907840114851),(1278,855785096552456355),(1279,104465953980465),(1280,1062976521021759652),(1281,90713266470932),(1282,3246955742287815188500),(1283,3578997135614385790996),(1284,4464621025928092917792),(1285,1085497268072390820),(1286,125907840041101),(1287,125906229502100),(1288,15369412777),(1289,1040435979876753577),(1290,2292179709278148300181285718179856),(1291,14966800539),(1292,12349513885),(1293,572019281996062790),(1294,4685981958111746515017),(1295,4169401060404647690265),(1296,3579082729849251667993),(1297,65289410679057909309145233),(1298,463924643527991334),(1299,95668317397126),(1300,391847256133091353),(1301,828762948092846232),(1302,454893802491289620),(1303,1582191373794443236556237485244420),(1304,255045572327589054522597621764),(1305,1144050660700659936),(1306,3579064707203733790728),(1307,112713432015001),(1308,30240126844950),(1309,8892375604548790034605),(1310,454892702644117512),(1311,99517145055380),(1312,74961665948353913049776276),(1313,3247018800378709966856),(1314,8523595838),(1315,436899197540294726),(1316,129757741424773),(1317,6899875012220888047756),(1318,131403183644834),(1319,837765198806908986),(1320,5030634340139622793407575943741588),(1321,508966138030923824),(1322,131956697047085),(1323,62870636635070971071570060),(1324,69823472825457370104799366),(1325,12483231797),(1326,131400163344446),(1327,131404458352762),(1328,70126220757662196755923078),(1329,3579064707200713932817),(1330,463904850171043881),(1331,8523220018103743357062),(1332,614075690177405898767266480280),(1333,311984466277949301900057903110),(1334,2555863408085367002833756348465158),(1335,454892702644117542),(1336,131399223705680),(1337,2576128491667288936085706539925510),(1338,104466155290780),(1339,12483526709),(1340,8523710556),(1341,129205368479917),(1342,65289410679062857581273236),(1343,855784545856987286),(1344,995408229403304106),(1345,923333592666693794),(1346,90719708962869),(1347,104466155413667),(1348,38387564227870826527678552),(1349,6789181034780523896965),(1350,71939609518613187676946601),(1351,3800421122591674408985),(1352,2576168111189560950858515803873286),(1353,140202632265839),(1354,423386749323370521),(1355,572019281996062758),(1356,1058471819668201636),(1357,100066430844982),(1358,131952268050544),(1359,108312365498509),(1360,72846562344937560743223433),(1361,34088551882790),(1362,34088551882774),(1363,8412471988114417819676),(1364,55617303037778584380014728),(1365,3772983800808176619215243734106156),(1366,1080989266169667624),(1367,172883715272957970601425144716768766377988),(1368,67077390770226),(1369,140200283398314),(1370,1582206226354241226135316910358532),(1371,123155503849561),(1372,729666711377092697),(1374,8560226109437932511365),(1375,1116992224464142376),(1376,855779048298905753),(1377,1040434330542137494),(1378,132506520723620),(1379,12215083159),(1380,454889953663721480),(1381,2576168110887181895000464695066690),(1382,247722721268752392),(1383,508966136889843753),(1384,1582191373794258791633498526580740),(1385,2576059158259343650326785458044932),(1387,2576128492272047016320048250077190),(1388,277332120402588623616199491590),(1389,184668477859241989),(1390,119792354467904463218360025467838519214084),(1391,328789163828871193),(1392,3579064680812099280904),(1393,3579064689608527872017),(1394,2576128492272046993798200480104454),(1395,56631627399206),(1396,463926291654434857),(1397,3763460089245669244944),(1398,572024230469492798),(1399,896264709727658052),(1400,172882219932017626141809767078320173989894),(1401,2150185509078721673959301611405318),(1402,9372026982013452738758),(1403,17114292394),(1404,572019281995743291),(1405,1121523865061089461),(1406,1121526065091354788),(1407,128656552149046),(1408,101167352037528),(1409,680091923922452488),(1410,486444291670253609),(1411,128656552132660),(1412,2271892346101135253292025345753104),(1413,70126220505434775140106327),(1414,48380189507591),(1415,30239120105491),(1416,57430728336364073327468552),(1417,8781695141196111093796),(1418,572019282331623472),(1419,132506722279625),(1421,12282282134),(1422,59380809375780),(1423,62129588445220),(1424,572024230469492830),(1425,128656552034344),(1426,172883715414947215111058485853499808677894),(1427,69826572148783),(1428,69825498406943),(1429,62129185521700),(1430,8187830322),(1431,1040463),(1432,69827175915551),(1433,97309530832932),(1434,53332220174368),(1435,38387305919409498479984711),(1436,12282405012),(1437,48380659310599),(1438,56629546762275),(1439,100063745957947),(1440,328785315336847385),(1441,8264956587270854148140),(1442,153826074712310752356334116195437035700228),(1443,26391030841349),(1444,396351403905458196),(1445,2150175607069896720337866078683142),(1446,12282405028),(1447,59380406231075),(1448,118479416146543790589607942),(1449,131957100478576),(1450,3246811620502199762961),(1451,202684525636100104),(1452,140200082071718),(1453,140200014946470),(1454,32439284260889),(1455,88859811120687052333850632),(1456,11601918239148144881024470928290007057440847372294),(1457,454889953395154949),(1458,2028404384168011847711556643110916),(1459,1582191375910395534341555578077188),(1460,247724370804678691),(1461,8052280037359399938320097612021766),(1462,7584186447),(1463,12214222855),(1464,4501271293853754974231),(1465,1512804170622910521365),(1466,55617266184826682098384924),(1467,1031423832014233644),(1468,125906229436460),(1469,125906430894124),(1470,125906363785260),(1471,508966134272499729),(1472,67077793349709),(1473,572024230469525566),(1474,3246955758233149841433),(1475,3579064697305511960584),(1476,628911625031406149845175746576),(1477,3246847647099859902472),(1478,69826370822199),(1479,1071984270166646947),(1480,423386749323436063),(1481,1582191373794627758048966672064521),(1482,22972247214591635689095172),(1483,250093812170447533423001124868),(1484,59380809375812),(1486,61026049794084),(1487,8264956591673263276128),(1488,51682952798215),(1489,436899747295649815),(1490,58830650449961),(1491,119686534117683002794442758),(1492,9187527986383426224180),(1493,67077659254834),(1495,8560329690579020873893),(1496,8560329690579020873890),(1497,55531914240041),(1498,572024230268117079),(1499,69826572509278),(1500,391847256132993049),(1501,1193495687527440388),(1502,14499438109751106387972),(1503,4169428086949006385193),(1504,1058448727910678691),(1505,4685968438514153873433),(1506,3246811622151735681029),(1507,3579064689608527888401),(1508,128654404575399),(1509,454892702778163205),(1510,72846488485888830138253452),(1511,215510050996295),(1512,212947450041573385342862540804),(1513,125906229469332),(1514,4685981954812607651913),(1515,125905692565638),(1516,136901480063124),(1517,3579060193705750372372),(1518,761192459732680849),(1519,153824745646579196030606498570397433331716),(1520,463901001746030614),(1521,837726160439271482),(1522,59380406648900),(1523,463919145969852438),(1524,4169292948172920094745),(1525,101167217672229),(1526,508967237542551600),(1527,896268008799526934),(1528,486445391383273513),(1529,129757943210201),(1530,436900846740365337),(1531,69826371108955),(1532,65289263105101471140708485),(1533,69825498644547),(1534,2576170576490284032236265043787782),(1535,172882219830605574496700169146098136514566),(1536,855785096552390815),(1537,4685936918816065511497),(1538,495452589698654246),(1539,572019281995808830),(1540,4169401061505166286880),(1541,1148550411634393254),(1542,62870636617056572025176197),(1543,1040435979809480854),(1544,8523726942),(1545,455615131879105472055818780759),(1546,508963388110790697),(1547,16711590052),(1548,1031425481885720729),(1549,7248568412),(1550,508963389520125993),(1551,119687567288492211101597762),(1552,980477830959744093445263982598),(1553,3800425643785501351944),(1554,34155954829757059216777233),(1555,91816603738182),(1556,436900846807261209),(1557,1121523316177961144),(1558,4685981960860659884105),(1559,75264081708555525170733222),(1560,572019281996038182),(1561,118760410349661),(1562,29319919509883773121757201),(1563,972878685119127702),(1564,8117387135535851692180),(1565,26599578012716136682168328),(1566,900816142943199364),(1567,463922444571959369),(1568,436900846807162889),(1569,1459221259950268425),(1570,62129654865929),(1571,1085494519158644905),(1572,1085494519158874285),(1573,126455314186407),(1574,8892375578158698905764),(1575,486444289657053225),(1576,119989614136321549866778630),(1577,56631425900591),(1578,1085496718316232877),(1579,7969822202239789465736),(1580,1148550411701772454),(1581,65288746528717261757423752),(1582,8560081976655388672039),(1583,6862963476685583589434),(1584,8486358060652280864936),(1586,436897547735506965),(1587,977366891315003420),(1588,980486898124761147495993065522),(1589,59380406312996),(1590,454892702174224403),(1591,67076786413621),(1592,21103746035596512866925192324785225734),(1593,125906430894243),(1594,139650460254334),(1595,4685981958111478079561),(1596,108312969625734),(1597,128656551936028),(1598,1040457419346722981),(1599,8560190070743765426328),(1600,990902432094724249),(1601,10403119255),(1602,16711024736),(1603,16711024702),(1604,69826572492892),(1605,549501284396007473),(1606,572024229395415071),(1607,7951019038277249810684646955024390),(1608,62129320009764),(1609,16711024726),(1610,1031437027764445348),(1611,1031447472118210656),(1612,1080963427713982576),(1613,9408839381174296338594),(1614,1144015472569950334),(1615,125907571744937),(1616,69826572509246),(1617,4686022496006085288023),(1618,99517145063510),(1619,12081004603),(1620,855786745887121560),(1621,8560118009301034123397),(1622,127558718095469),(1623,99516675170438),(1625,815240603197677592),(1626,684603773108674584),(1627,1338772745269375909803418336673796),(1628,8412530538214551486492),(1629,101167352037535),(1630,1008905833676054624),(1632,463926292795432998),(1633,55617340003333672759754888),(1634,1071984270166532259),(1635,101167217803397),(1636,508963389520060457),(1637,508963389520125997),(1638,136904567234744),(1639,60452932380617276169920564),(1640,38387564173822682861215776),(1641,810737003905851444),(1642,842274297670394025),(1643,102816686727334),(1644,756674562896945192),(1645,67077793423452),(1646,50779570405772536815624232),(1647,1040457421292904614),(1648,508967237810774061),(1649,72542928685224993131077684),(1650,74961518225767689847283832),(1651,74958086829595815662329929),(1652,1040457421293019305),(1653,1117018613012013176),(1654,62127776047145),(1655,21103786568222931218296436754846187526),(1656,139653681873022),(1657,454917443333562373),(1658,900782054391349315),(1659,4685972942665214844950),(1660,828761848581136517),(1661,104466155430061),(1662,572023679639805974),(1663,628940037776913478527738871934),(1664,136355146989688),(1665,128656552181818),(1666,128656552067116),(1667,486445391383207977),(1668,119988322805682997972582406),(1669,436900846807425041),(1670,21103786607843360405955800021114101766),(1672,99517413482653),(1673,132506990715081),(1674,990878239617589381),(1675,1067482316853608582),(1676,6899875013320668119180),(1677,247725469846380563),(1678,1085496718383685796),(1679,3726467505962992566307),(1680,102266795638837),(1681,15772115119),(1682,69825565515829),(1683,69827176415279),(1684,32039855021072293331976208),(1685,7379517314305567694857),(1686,855784545857069209),(1687,99517413531805),(1688,129205166956698),(1689,12550856874),(1690,67077122334770),(1691,12282405017),(1692,12282405021),(1693,8892362086603887812806),(1694,16175112393),(1695,29319919509883773121773585),(1696,1008905833407086688),(1697,571991241227771935),(1699,8264956591673263030368),(1700,72542928649196196112113708),(1701,72544035579957352780800028),(1702,29319845722903629657219089),(1703,14832099436),(1704,1116981778298609784),(1705,972878684850651271),(1706,8449581673792694198408),(1708,572019281996005414),(1709,972878136974057625),(1710,125906229297192),(1711,4685936919364143300646),(1712,574474000999981850562608422937),(1713,4161200135),(1715,12148121733),(1716,119988322769654200953618438),(1717,653654103178505948025053118473),(1718,544755279365331172319833596052),(1719,828761847170957352),(1720,572013781484757033),(1721,495452590638030889),(1723,15301369892),(1724,67626743660580),(1725,7527113816783312306220),(1726,7969849226587675009158),(1727,8264956591673061834848),(1728,6899870508621260685452),(1730,10847144907794593128457),(1731,72542928694232192385818678),(1732,1630311),(1733,70126220726139199461548168),(1734,1582208708279871308746537518120969),(1735,1040457421494329478),(1736,1031425481885556869),(1737,55531578957860),(1738,69825498669118),(1739,29319919509874975954878481),(1740,2760969),(1741,6899902028320287932460),(1742,495452590436769839),(1743,56523960545025250742829084),(1744,1582191373794627735529869023584265),(1746,277332120255001184419984195630),(1747,1062977070777671843),(1749,6913015815),(1750,7382818883),(1751,1080989816798355568),(1752,1116992225001382008),(1753,8781690601865040551958),(1754,65288783422205408773832849),(1755,67076786446355),(1756,101167216820264),(1758,15052975561944064507934),(1759,328789163828887577),(1760,544750141209241382111973376052),(1761,7248584771),(1762,774649375430483991),(1763,1204379092709686449326531617458029598448402472),(1764,1067479017849200692),(1765,3246771087006041800723),(1766,118779397026608461018873860),(1767,828761847439261720),(1768,729669461498568728),(1769,564567156213797136540489695380),(1770,72846488535441619977429126),(1771,1031445275443667077),(1772,990910678767444101),(1773,132506722279588),(1774,572007186361409606),(1775,1080963427244089456),(1776,815240603466113052),(1777,1008895387510153312),(1778,990887036516016261),(1779,752170964343382117),(1780,396364600662482969),(1781,62129588461638),(1782,1008905833206161504),(1783,1085496168627871949),(1784,1116992224263053432),(1785,1031443075413909657),(1786,8264956591673061908576),(1787,118781463224080352602537988),(1788,26598175997108993214586902),(1789,2048746222752747775117194059366404),(1790,586845542563540610300838510725),(1792,508962286250303526),(1793,1067457577842213031),(1795,102266795630643),(1796,59380406648868),(1797,125907236135076),(1798,15705284765),(1799,1116958684795838489),(1800,129758077427876),(1801,1058473471150235812),(1802,8264983613270490382432),(1804,418884799030812694),(1805,436887651258654745),(1806,743181909983707269),(1807,104465887043750),(1808,427876053152079903),(1809,855785096552423587),(1810,631424381959782739940690165926),(1811,100617461006376),(1813,4685981958108659130390),(1814,252568181017997329591599218704),(1815,311984466277949298051767205894),(1816,34156250072246625629446180),(1817,4685909892270431592473),(1818,810738653106208917),(1819,129205368479907),(1820,15705120965),(1821,71335294169246013408247942),(1822,815241702708314136),(1823,574464934056645516159544574000),(1824,842268248611332230),(1825,990891434562527372),(1826,4685909892270431715350),(1827,6899816456628497383448),(1828,2761029),(1829,7181475932),(1830,18777495598732707710884511605890203654),(1831,1769946542883831836),(1832,17115859162239356116218811026260541449),(1833,237708063293524588113074135046),(1834,77077802506344009185148950),(1835,3579060193707361017881),(1836,6577152050),(1837,1031445275443699845),(1838,238717171549937702),(1839,508929300431511560),(1840,508946892819054609),(1841,508963387439702057),(1842,102266662256699),(1843,1026875694313054231),(1844,84023517550922875531362322),(1845,121198982731834944844447750),(1847,62129185767492),(1849,66497819940297229514932358),(1852,3246874671996763054100),(1853,164713615031747940631140837165203701530630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2443309,get4 s2443309 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2443309 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c63e785090f99 0x41c44fc3cf0f51 0x3c02381e102a2 0x1ed428280450026) (w 0x4341cc8d529163 0x2ae428288b111eb 0x3c4388013001e 0x7540a848718026)) (q (w 0x227c0228047020e 0x22c63da8013001e 0x2cac3eb8c0b0fb5 0x7ec50787d31312) (w 0x24fe0258049125a 0x502458c8f51161 0x13fa47ac1210376 0x1ee409281410ade))) (q (q (w 0x1f4c312867e9383 0x1f6c3268615102a 0x155c3cf86d30d9e 0x13d41db84ff0ada) (w 0x2ae629a8013001e 0x1f3a55dc93d0fc5 0x1f34009800f1572 0x2b56059856707aa)) (q (w 0x180c0f780f51239 0x24fc24286990f6a 0x13d43d8841b0946 0x14f429b86a9078e) (w 0x271c1b6879f031a 0x2b544ad81690686 0x6d40f281450032 0x2ac3e087c70076)))) (q (q (q (w 0x270407881250a6a 0x2cc00787cf0f9a 0x4c458896110e2 0x6243d4418d8f72) (w 0x3c4ad81690792 0x2ae256ac0b30026 0x159c0c68ad507aa 0x4944e080f10166)) (q (w 0x258443885350f9a 0x3c3e787b91162 0x5d407f418d8026 0x51400c86cd0e22) (w 0x97c1a283470ade 0x1f0401d8a2917ea 0x1f3c3e687b9024a 0x27040c68013001e))) (q (q (w 0x258400787cf0f9a 0x63643880131162 0xf2452783ef14e9 0x2d405980ab02d6) (w 0x172c21d807c9383 0x9044d785a30f86 0xd74487893f072e 0x3c27a841b06b2)) (q (w 0x1ee402580490026 0x1a5464587da8b47 0xdb4141892b0da6 0xe5c0fd87ad04a6) (w 0x1f43dc835906ba 0x24fe025804912f6 0x1ea42d1854b0f1e 0x63400787cf1382))))) (q (q (q (q (w 0x22c44b087b9024a 0x3c3e78abb0026 0x25843dc812510e2 0x38ca2d1c0131162) (w 0x173a4e0c7b910e2 0x13d253ac04b0092 0x18942a587d3085e 0x1e3c1e786bb0f52)) (q (w 0x1f6c025804912f6 0x27043cf8a750cce 0x25840c685a30f6a 0x4c00787cf1162) (w 0x12bc0e1857a9573 0x15441e286a514d6 0x1f6c55c84ff0ab2 0x1f1c01d8a750cce))) (q (q (w 0xcec1b682f10f82 0x1ee4438825f024a 0x168c3da89c10f3e 0x1f3c4588961031a) (w 0x2f2a0c6c013001e 0x35543e9866781f6 0x15642a887c302c2 0x11448784ff0876)) (q (w 0x95412f82f10096 0xcec1b682530f5a 0x1b9a0b0c7b9024a 0x1d540a081450032) (w 0xec53583e70386 0x5823aac7c10f8e 0x63403e8e57078a 0x1f3c2d187b51382)))) (q (q (q (w 0x25843dc8871001e 0x5863e680131162 0x1f3c3f189c10f99 0x4c4588961001e) (w 0x1e041d880ee831b 0x7a4060801b14d6 0xdb40a1814105e2 0x1f3409282ad04be)) (q (w 0xcec4c5818d0d7a 0x3c3e3803b0f6a 0x21c400988b112c2 0x1ea20c6c0f10f72) (w 0x4c0078bdb0226 0x6343e680f10f72 0x22c44b0800f0f9e 0xdb20b0c1610026))) (q (q (w 0x38cc3dc418d8b72 0x275401185948b47 0x27060e18d969163 0x16643da8bd30fa5) (w 0x6400d801d1316 0x187445f4a758f72 0x1b4c3d687db04a6 0x18cc3da87b112da)) (q (w 0x15bc1f386bb078a 0x21c402480450f82 0x4c007879f0f72 0xec38287570de2) (w 0x24aa319c7c705e2 0x3c3cf87b91526 0x1e3a45fc3d50026 0x1f6c528863709ae)))))) (q (q (q (q (q (w 0x3142bd8e3f0a6a 0x24bc23481c30186 0x94c3d68a750bda 0x22fc17885b90b6e) (w 0x12c02287c70852 0x13fc2ac854f0892 0x3c3e785a3121e 0x49434d81610a56)) (q (w 0x4c4b087b910e2 0x11a434486ce89af 0x1652234c04b008a 0x17cc234841b0d66) (w 0x3142bd86830fb6 0x24bc34c81c30186 0x1f1c17883610b72 0x16041ea84490f72))) (q (q (w 0xbd43aa44698f5a 0x24ac1a283470686 0x1eb453a846906da 0x135c3e98e510b02) (w 0x168c3cf87c10f8e 0x13fc2ac854f121e 0x49434d81610a56 0x1f3c3dc887112c2)) (q (w 0x172a234c013001e 0x135e02580490bc6 0x1eb45e380510bdd 0xec23487d709ae) (w 0x156448784490f82 0x1a6c0b0852b09fe 0x1ee44388961024a 0x11a6009800f0f9e)))) (q (q (q (w 0x1ee43e087c71b41 0x95c26b87d68b6f 0x150407442578f72 0x70c06287110af6) (w 0x95c53a87810d9a 0xd141a385b70f5a 0x97c1b786950d2e 0x1f0401d84691452)) (q (w 0x58429584ff0ab2 0x21c44b081250d36 0x4c00787cf0f72 0x11a61cb8a1884af) (w 0x1ee412f84d78f6a 0x1ee419d84d68bdf 0x18cc3548a6a89af 0x17bc26b836d05e2))) (q (q (w 0x1ee409287c70076 0x1ea40e185510ab2 0x135e0078013037e 0xdb4178825315d5) (w 0x13b22a8c1251452 0x2bdc3c782bf05aa 0xd0c1ae893f149e 0x1eb42aa87b50aa2)) (q (w 0x6fc2b787a909ae 0x95c0a281b50386 0x1f1c48784ff0ab2 0x2d405980ab0f82) (w 0x168c3cf8449024a 0x258434d81610a56 0x3c3dc88710f9e 0xf1471742578026))))) (q (q (q (q (w 0x1ed419d825f06da 0x5043d481c30226 0x95c0788bdb055a 0x1f1c01d81250b46) (w 0x4c4b0800f0f9e 0x2a6212bc7b910e2 0x1744f444d7846e 0x95e12b87cc89db)) (q (w 0x95a2aac39906b1 0x152c3c745a3919a 0x63c049878e8bdf 0x1e7c4bd85ef8bde) (w 0x124009800f0aae 0x15f41db46338096 0x18cc2f7897b056e 0xe843d689130fae))) (q (q (w 0x1ec408381d51552 0xf141e687a9149e 0x1f043e3803b079e 0x2ac0258049008a) (w 0x1f3c1af80b50166 0x148c3e18013001e 0x1ed40b082570f9a 0x5863dc88710b46)) (q (w 0x95e14180c3050d 0xf4a2bec6db0fb5 0x128427245a38e96 0xb5454180968943) (w 0x15240ed892d1c86 0x2d40558013001e 0x258454787ac85ab 0x1ee40098399072e)))) (q (q (q (w 0x7841cc89da89cb 0x49443884fe8c67 0x1140b0863312c2 0x1a263e687b90026) (w 0x1a5c5c982f50b79 0xab4272825310ce 0x283c0788e7b0286 0x1f043e3803b1286)) (q (w 0x18cc4b0812510e2 0x1f343dc801302c2 0x114024896d0f5a 0x50c1568e5089cb) (w 0x1f1c01d8e7b0d67 0x1ee409288710f82 0x1aec312857c8d9b 0x1eb43e986cd02ea))) (q (q (w 0xf443d8896d09ca 0x18cc4b087cd0092 0x4c3d48161008a 0x1d6c3c644e5801e) (w 0x68c178856307ce 0x1a8c2978a2906da 0x1ea41e484e50d2a 0x2584092856b001e)) (q (w 0x4c02281610c66 0x139634487cd0f72 0x16dc0a2832b0515 0x28a45e1836f173a) (w 0x1eb43f183d50abe 0x7ec1cb8af7076e 0x293c4968a1905aa 0x5ac43887c70076))))))) (q (q (q (q (q (q (w 0x25843e681250d12 0x15ac00980450c66 0x2d405984e50f72 0x62437781610156) (w 0x13942a481db0226 0x26da059c1610166 0x1ed2023c045008e 0x3c4ad80b3078a)) (q (w 0x29ec2f740b58026 0xcae266868285ab 0x11e28f8107008d 0xec0a08e530285) (w 0x3c416a403b8f8e 0x15ac3e681250076 0x1f8c1f083e302d6 0xf343d883d50daa))) (q (q (w 0x258442b81db001e 0x2d44388013008e 0x2cc3da833b02c2 0x4c007889f0f72) (w 0x14c201dc0b30f6a 0xec3ef8013001e 0xec36887de808f 0xec36c87de8167)) (q (w 0x2ce059879e816b 0x1f20b0c5b10bfd 0x245c03e42d58ba2 0x14be2d885f689cb) (w 0x1f2298c5b10ce5 0x172c03e457d8b8a 0x17162e3807c8b6f 0x1f22e3c5c900f9)))) (q (q (q (w 0x16c413a45c98b9e 0x172e2ed807c84eb 0x1f22e7c5d500f9 0x16c42fe45d18bbe) (w 0x176e2f1807c8bab 0x1f22efc5e100f9 0x177403e45d78bae 0x174e2e9807c8bbb)) (q (w 0x1f2134c26900f9 0x19ac03e45e18cca 0x17be336807c8bc7 0x1f22fbc66900f9) (w 0x98c03e426d84da 0x99e133807c84c7 0x1f2137c26f00f9 0x2a3403e45fd93ca))) (q (q (w 0x18ce589807c8bff 0x1f2332cb8f00f9 0x1d7403e466995fa 0x19b65d8807c8cd7) (w 0x1f2339cb0b00f9 0x282c03e46899856 0x1bbe4ee807c8d9b 0x1f23aacc0f00f9)) (q (w 0x248c03e475b95ea 0x1e0663e807c8ebb 0x1f23c6ccdf00f9 0x315403e445b88b6) (w 0x1eb6624807c8f1f 0x1f23dac5b11895 0xce403e42c18582 0x1e463c8807c8673))))) (q (q (q (q (w 0x1f23dcca6100f9 0x259403e47c1933e 0x1f1e52c807c8f87 0x1f23e6c97b00f9) (w 0x284c03e47d3988e 0x1f6e533807c8faf 0x1f23f1cac300f9 0x16c40fb4857975e)) (q (w 0x21c64cc807c83ef 0x352a44fc5b118c1 0x362c03e48bf8b62 0x248e6c7807c922f) (w 0x1f249fcce900f9 0x331403e49439b66 0x25966ea807c92c3 0x1f24b6cd6100f9))) (q (q (w 0x316403e497b93c2 0x267e712807c9333 0x1f24dbca0100f9 0x24cc03e423f847e) (w 0x16c62d8866e80fb 0x172201dc03b0fbd 0x31dc2ab86c30c9a 0x124368879f0d46)) (q (w 0xec05a87cf0096 0x11c007801313a2 0x4c00780b28093 0x155c5db80468167) (w 0x2cc05a87cf13a2 0x2632023c013001e 0x148402385d10dae 0x4c00780490f2e)))) (q (q (q (w 0xec055804b008a 0x4e00a800f816a 0x2f9c08c8869180d 0xc4c34040158876) (w 0x1b5c34e875a8077 0x156c5988576808b 0x202c0c1888a808f 0x21e46cd880a8093)) (q (w 0xac426380bc8097 0x1d6425b82e31232 0x1294046816502fa 0x2cf2055c00f093a) (w 0x174c2d540b3887a 0x60e2528b52816b 0xd74263c3cf10e5 0x184c17f82bf05ae))) (q (q (w 0xafe0088953103e 0x207c15f8115098d 0xbfe1e88858857f 0xafc54e466f8566) (w 0x2f215fc81f0cde 0x3c0888d15088e 0x19be1e68872888f 0x2a7403d8859091e)) (q (w 0x5945a984a5088e 0xafe0078613057e 0xfb205ec00f0179 0x3c25d43ed801e) (w 0x123e00784bc888f 0x1a3a25dc00f0d15 0x3c39444bd801e 0xc7e007831e8d17)))))) (q (q (q (q (q (w 0x19aa347c00f0eb1 0x3c5eb466b801e 0x1d66007876c8e53 0x1f123b6c00f1221) (w 0x3c04e47c5801e 0x1f7e0078cae813b 0x1f1a3dcc00f0f71 0x3c51347c7801e)) (q (w 0x1f6e00787da90d3 0x2552488c00f1329 0x3c4914919801e 0x24ce0078d7c9247) (w 0x31e24aac00f12c9 0x3c7204965801e 0x265600789a0931b 0x345a49bc00f126d))) (q (q (w 0x3c03e49a1801e 0x276e0078e3a80fb 0x17e24eec00f1ce5 0x3c3be45f9801e) (w 0x52600781488efb 0xee2007c00f09e5 0xfbc36a8af7057e 0xb5c32342bf9142)) (q (w 0x21cc6ef835d1b5e 0x2d4a279c011079e 0x13cc40f49e18c86 0x191c087866e89e7) (w 0x63c3ac82b110b2 0x4443098b530952 0x13ce30984f30306 0x191a4f2cc871205)))) (q (q (q (w 0x377c1ae8daf046a 0x60c68a4a018022 0xfb41e7881f0222 0x13cc1db8a0110e6) (w 0x280608881ac8307 0x1aea4d0cd151341 0x6b44d08a0b8a6a 0x186450089050d46)) (q (w 0x24b20c1c4f30306 0x191c1e68873044e 0x2a740d6807b10b2 0xb0c32344f38c26) (w 0x11961ab8daf08ca 0xf3440f807b10b1 0x280654e8613879e 0x11960c1846510e6))) (q (q (w 0x284e159807b0359 0x26741ae8daf0c8d 0x12a420682da8c8f 0xbfc15982fd0c8a) (w 0x191c0898353103e 0x2a742798a0110e6 0xafc450818308ca 0xa1c16282888307)) (q (w 0xbfe1938a4a857f 0x2a72232c33314ad 0x30c55a41098212 0x67c4f5864905d2) (w 0x94c19d836d14ca 0xf1430988a089e7 0x27ae1e488a08c8f 0xde2500c0591469))))) (q (q (q (q (w 0x1996136866514be 0x2f2513c125138d 0xac405e4a35825e 0x293e1c887d69497) (w 0x2722ecc3d50bb1 0x294620983b902ca 0x5252cc6551719 0x297e32a843b184e)) (q (w 0xdfe204837f0139 0xb2e16582c50d01 0x12ea530c3131cb9 0xee2533c7d700de) (w 0x1345814a7587da 0xdf613484e506fa 0x55a541c07b1bc5 0x148c6f94a8d90d2))) (q (q (w 0x7741f8848e951f 0x12ec2474a9390d2 0x1bc0ab4a9980de 0x2ad62e7895e9553) (w 0x2ae63e78cbd198d 0x364255dc2c90b39 0x26746bf4387870e 0x2b561e888529587)) (q (w 0xd6257ac9371291 0x206257ec99b1bda 0x214a581c3d11432 0x2bf61cd8b0315fa) (w 0x1a3c168816513b9 0x378c0c749dd863e 0xfb4043807b03b2 0x1a8c3624b0b9032)))) (q (q (q (w 0x266616a89989627 0x2c6602f80031cd1 0x1ee259ec5d10d41 0x214a3dcc5db00e6) (w 0x7743354b8f879a 0x214c1cc8b029737 0x36d2581cb8f10da 0xd0c72c4bad83ba)) (q (w 0x16c62d886ce975f 0x21b25d8c4bb06f1 0xf4440c8b8f125a 0x39242684bb790a6) (w 0x35025e1c4890842 0x33b402b8bc31656 0xc4c56f87830516 0x20dc5db81fb10a6))) (q (q (w 0x2e3c4368b030ff2 0x21b45db8cbd11de 0x325c4364bcb971e 0x87c51f4bd3971e) (w 0x98c2ee8c4c97af 0x2f4c4964bf5843e 0x2b5440c8b8f10da 0x18c40fd89d497a7)) (q (w 0x24b45e988eb10a6 0x2e3c4368ad51032 0x302e3698bca980f 0x142c296867311bd) (w 0x364c52087730b96 0x167435d841b0a6a 0x302c47986a3174a 0x44c46588ad106e)))))))) (q (q (q (q (q (q (q (w 0x2bf456a8bcb1032 0x18c45818b8f10da 0x301c4298bd311d6 0x2ae2339cbb703f6) (w 0x44c339839717ae 0x2e3c4368ad51032 0x214e1c1835a8ce7 0xb821c2c38506b5)) (q (w 0x19ca170c2b70c76 0x34bc4364a419c2a 0x17e256ac673078a 0x19ca581c6730336) (w 0xadc706419b8336 0x8ac0468de505b6 0x19cc03d83270f9e 0x5ec47187ce971f))) (q (q (w 0x19cc03d8759132a 0x238e56a889b171e 0xe5c55c499591a6 0x21b255cc99510da) (w 0x26424cacafd132a 0x26541e7886d1466 0x2bdc16e8987019e 0x4417f821d0566)) (q (w 0x206433983271572 0xf2444d401191c6 0x4647188190022 0x2f217fca6709c9) (w 0x1212194c329063a 0x1f3a272c67313b6 0xb8c339807b011a 0xb4c18f48e38ce6)))) (q (q (q (w 0xb3e167831e85a7 0x63c70e80ab09c9 0xcc167808d0bf2 0x1a3c68c42cf8ce6) (w 0xb6a272c1cb0eb2 0xc5c19545f9863e 0x261e1d289468657 0x13924c8c4390b6d)) (q (w 0x26340c78a410472 0x2656339807b1bc6 0x18ec394831f05b9 0x19cc4ca8e0d056e) (w 0xc5c5a88b66932b 0x83c6368adf0dc6 0x32244754a338676 0xf3c40c8535132a))) (q (q (w 0x23ca520c3c51136 0x383415b8a4115ee 0xf1444d83cf1032 0x33ec3ac4a418ce6) (w 0x2c2c3e78a679bca 0x206444d807b1482 0x290633983cf078a 0x2ae6339807b1be9)) (q (w 0x19cc11189451339 0x2b563e78a4110da 0x5cc2858bc515b9 0x2b54475862514f2) (w 0x1fe444288f3033a 0x27145a68af701e2 0x79c11182b3133a 0x19cc46588ad0f9e))))) (q (q (q (q (w 0x2064008883715fa 0x359c520886d1572 0x142e3398a4110da 0x21b408983c91031) (w 0x142c44d8a411573 0x2904436835d0a17 0x21b4285899d173e 0x1aca285c6731482)) (q (w 0x22b446f8ab7024a 0x1fe400888371196 0x2064541889a8d67 0x1fe633983cf078a) (w 0x26244f4844d15d1 0x226c4ca88d2915b 0xb3c12148cb878a 0x206430c807b11c6))) (q (q (w 0x232c47583cf17e2 0x4441b83c51136 0x142c477832f0696 0x269444d42cf8ce6) (w 0x283c129875f1bda 0x1b4c5a688f3110a 0x18fc0088837065e 0x21b4339850b11de)) (q (w 0xb0c4758b43059e 0x46167886d0ce6 0x271444280f10d65 0x32144788b4d06ba) (w 0x44167886d0a16 0x21b43398d671a8e 0x66c4774011859e 0xf1455c419b8a16)))) (q (q (q (w 0x37b40cd89a4859f 0x19cc19787f910da 0xb3c44d850b11de 0xb3e561886c8337) (w 0x1e3c7068de50f9d 0x206444d807b1606 0xcbc00883cf078a 0xb3c339850b11de)) (q (w 0x29ca008c6730336 0x66e36286c307c2 0x3232167c93b102d 0x14f42bd450b9692) (w 0x18442d246738982 0x307a359c57d0eb6 0x1d6e59a8c210a7a 0x30fa3e7c4fd118d))) (q (q (w 0x17422b47f98a1a 0x1b6636c80109033 0x20de59786d111b5 0x1f3a40cc5191031) (w 0x26da258c4b30962 0x176c03e44b3845a 0x2dc056868a80fb 0x146e28d80108d17)) (q (w 0x420edc1db0021 0x1b54008451d8a3a 0x147e28f80108dab 0x4236dc6db0021) (w 0x152400841d783ae 0x135626a80108a93 0x422a3c5470021 0x137400844db89b6)))))) (q (q (q (q (q (w 0x137e26f801089bb 0x42293c5270021 0x74400841e183c2 0x73e0e7801083a3) (w 0x420f1c1e30021 0x15fc00841df83be 0x159e2b585668023 0x139a271c56b09c5)) (q (w 0x15ac29544e78ad6 0x15362b5854c8a57 0x1b720f2c56b03c9 0x148c6ec456b8ad6) (w 0x16a62f385a88aff 0x119236ec3ab1cc9 0xe845d6446583ba 0x6a60d48c008f9f))) (q (q (w 0x2802436c51514c5 0xe8417f48858a2a 0x226e0208cb685ff 0x1120cac1951a85) (w 0x2db43ea40458da2 0x231e2848d288fab 0x232e36a8b2f11b5 0x29404f88c70961)) (q (w 0x11e423b8471014e 0x20dc46b409f9196 0x3624235409f813e 0x29e2648458814b) (w 0x11c634b83651449 0xd9634b83650b7d 0x24ba08bc16b022d 0x27c5174477813e)))) (q (q (q (w 0x12c604f8a3088f3 0x2b4a41bc09f14d9 0x27c56e48c7813e 0x1ba604f86e89197) (w 0x2b423b8c09f0ee1 0x27c37648d3813e 0x2a604f80a88ddb 0x1c12380c09f0e01)) (q (w 0x27c3784705813e 0x1dde04f87768de3 0x1baa3b0c09f0ec1 0x27c37046eb813e) (w 0x11f604f847c8dc3 0x18d23b9c09f0ee5 0x27c4a64635813e 0x236e04f8b5091af))) (q (q (w 0x1c7a46fc09f16cd 0x27c5d3471f813e 0x23ae04f8af091c7 0x2f7a384c09f0e11) (w 0x27c53548ef813e 0x23ce04f892091e3 0x323a490c09f17fd 0x27c579492f813e)) (q (w 0x265604f8c68929b 0x2e4a48dc09f1235 0x27c0e249b7813e 0x279e04f89e6838b) (w 0x2ff24f4c09f172d 0x27c6c64a01813e 0x28be04f8dc6944b 0x2472518c09f1bf5))))) (q (q (q (q (w 0x27c0fe491d813e 0x290604f8b0883fb 0x39aa531c09f1c99 0x27c4894a6b813e) (w 0x183604f860c9227 0x23423fec09f0ff9 0x27c5b048d1813e 0x13ce04f84f294db)) (q (w 0x1c7a04fc09f1465 0x19342be4a338182 0x2ade3168a789507 0x108255cc54715fd) (w 0x2eec0304ac38e8e 0x2b4e3b1877095a3 0x284c0094ad58842 0x43449b835a95bb))) (q (q (w 0x10a42a48c8095e3 0x2bf60fa896495e7 0x34744ec86370c2e 0xc4423c45e18bc2) (w 0x36fc56682090616 0x2b36129805d09da 0x3822581c63113a9 0x78c05e4b098c4a)) (q (w 0x110c2be41d183a2 0x742288bc283c7 0xa2c2ce8685188a 0x1146314820b0626) (w 0x1a4c2108747125d 0x132426284cf003a 0x1a141458b050b3a 0x82c3148451033a)))) (q (q (q (w 0x1d943cc47478626 0x131400e86630842 0x2e745d2859d0992 0x114434286810516) (w 0x1d96189820b0c52 0x6bc2b3492f977e 0x2c2e1298cc0960b 0xeda597c50d1805)) (q (w 0x247c0a14b3587da 0x2d0e21d85ba923f 0x13e18b804f0515 0x2d463128c1b1cdd) (w 0x2d862ee82690ddd 0x17f25b3c3971939 0x18145a147818f02 0x15c72f46078c0e))) (q (q (w 0x2b6e1088ada96db 0x1e7a5c7c54b19e1 0x33fc3ac83eb14ce 0x2f2533cb8f00f6) (w 0xb8c158849f01c6 0x1e7c01984b7004e 0x1ec049818b02ca 0x2774533877d19e2)) (q (w 0xcc4d044b7971e 0xadc04685f913b6 0x1df603d84b70f3e 0x24143be85351611) (w 0x18ec31c81fb11f6 0x1e7c04689db0bf2 0x12de03d84b7056e 0xb742d6832d153d))))))) (q (q (q (q (q (q (w 0xb8615b863b05c2 0xa623bec86902b1 0x4641238bdd150a 0xe840378aa51546) (w 0x47412586e29343 0x299e5de8dcd06d2 0x1ba423c87690165 0x262a059c1250242)) (q (w 0x208a542c20d01f6 0xf3c25c88a5096e 0x30447844b9878a 0xe2c1348cd6953f) (w 0x217c50c880a971f 0x1ea411a8cc69727 0x1ef41f086c4972f 0x5040a180c10e3e))) (q (q (w 0x1e9c4078125055a 0x5045198142973f 0x2e5e4cd8b969467 0x104a5d3c5571a15) (w 0x17742e3826710d2 0x207c32683a1066a 0x155c5d38d3e975b 0xa1c6b4831a976f)) (q (w 0x15e439f844f0512 0x2edc0e286ed0dd2 0x4a41b38bad100a 0x4d43fc84fd09fe) (w 0x203c22484430a1a 0x2ed42ab8d270f4e 0x28044d983e307aa 0x2edc0e28c0905b2)))) (q (q (q (w 0x155c09283670fca 0xf8c28487a7101e 0x14242ab84ff07c2 0x1dbc011804e975b) (w 0x11642488a01123a 0x92c51284b50aea 0x4ac094836905e6 0x1b244e486ad0d56)) (q (w 0x244c5d689b309fe 0x155c28487a7101e 0x12d60648574809f 0x562356c21f0025) (w 0x21ba4e4c0730a46 0x1fac41388651112 0xd644bc87de9113 0x16cc5da4a25872e))) (q (q (w 0x155c27e85b38d26 0xd8e1b184fe975b 0x2eee1298bad1abe 0x2efe2ab85091529) (w 0x155c2848ba71869 0x2f4e30286609797 0x2fec46881c51811 0x712468c5571742)) (q (w 0x12bc16c85750a7e 0x38b229fc6510f7a 0x171a5ebc55711a2 0x2f7e123836717de) (w 0x1f9a25ac4b50aed 0x1faa5f7c399072e 0x15044048c811c66 0x173c4af861914f2))))) (q (q (q (q (w 0x2eea5f8c4290a12 0x2eee4de85570a12 0xd8c281818d1769 0x36245dd8889024a) (w 0x1a8c4de85570a12 0x257c29a81b6831b 0x11240c685cf17e2 0xcd42b5418d8b1a)) (q (w 0x233a5f8c3a10826 0x29e425a86250c5e 0x4940e24bfd9c96 0x134c21f85791c8a) (w 0x235c3bc876b0cb6 0x155c37686f10f7a 0x1fac71c8c808ef3 0x172c5ef836d024a))) (q (q (w 0x19341b186030cb6 0xd9c2dc850297ff 0x26f41b18bad1abe 0x1dba600c5090aae) (w 0x218c1f0887317fe 0x2ffc31288ea97ff 0x20243bc8ba71802 0x14d42a085370a7a)) (q (w 0x155c2848bb517fa 0x1a8c4de83e107c6 0x1ecc224818d10de 0x14cc46b418d90c6) (w 0x15d40b686050982 0x150449381c114f2 0x5b635185570a12 0x15dc25a8a950389)))) (q (q (q (w 0xf841f185570a12 0x2ecc43741c1937a 0xf4c2ee82d5104e 0x182432d836d17be) (w 0x71446b870d024a 0xf841f183db11b6 0x19341b187b310c6 0x21bc16a8bde952b)) (q (w 0x210c43f8ac9176e 0x41c5f88dc1104e 0x31045d381c30fd6 0x1af434d81b5152a) (w 0xd8c1ed886107aa 0x14d4404864d0aae 0x5b40e0853d0a6e 0x2ed44de83e307c2))) (q (q (w 0x63443285090d46 0x1a4254ac8630f66 0x111c43784a905aa 0x209c0b28ba5160e) (w 0x41c5f8818f0312 0x111e301869b03aa 0x111c3f5812501d1 0x1c34304865b07a6)) (q (w 0x132c46d88d70e0e 0x1af454a8579097e 0xf6c43083d50aae 0x14dc29a88090c9a) (w 0xf840b681c10a7a 0x1a8c5da89bd07c6 0x1ecc0c688650a12 0x1af434d856b10c6)))))) (q (q (q (q (q (w 0x1af434d856a81d3 0x111e1cc85fa831b 0x104a2fdca191009 0x369434c4603866a) (w 0x70429b853d0ff2 0x2e845fd86bf07c2 0x14242ab89bd06c6 0x6344eb86750d7f)) (q (w 0x13e02788048ff3 0x304254acb7506ad 0x14245fd8ba102da 0x26f41f083e30aae) (w 0x16e46af416d8ff2 0xf841f18aeb175a 0x13f43fcc55706c6 0x14242ab84b502da))) (q (q (w 0x15042ab8c11137a 0x27043fc85029593 0x1dc2281c557024a 0x16cc304843f0ed2) (w 0x12d429e85370d32 0x2fec351816d0ff2 0x142460889bd06c6 0x89c3d245b38aae)) (q (w 0x2edc3bc4609821e 0x18243fd8bfd0a7a 0x2fbc1cc87e51c7a 0x16cc7228a4706ce) (w 0x2fec5d08c110a06 0x5b456483e10a12 0x155c4de83e301d2 0x4942d98e4482db)))) (q (q (q (w 0x14240b689411b9e 0x37420b6cac901d2 0x140e3f787e51c8e 0x26f41ed83cd1c66) (w 0x16ce0b68509079e 0x1f9c3ff8bb717ad 0xf841f185db0b96 0x33f41b38bbf0a12)) (q (w 0xb643bc4609937a 0x155c3fc81c5148e 0x139216cc3e107c6 0x1e9455e8de5011a) (w 0x12fc1e687e900f6 0xbdc1338a6889cb 0x6d40c48165017a 0xd2c2e384e50af2))) (q (q (w 0x10e427e42678c9a 0x1a6c304826685ef 0x1f9405f82f707aa 0x12d429a83db0fde) (w 0x2dbc60883cf05b2 0x26f419d83bd06be 0x5b42d98bbf0fe6 0x1a62133c5090aae)) (q (w 0x1a8c19d8267175a 0x2342133c16d0a12 0x155c28484c90172 0x14d427a841b0d7e) (w 0x99c22481c10a56 0xf8c34d85b3177e 0xcec5b789bd07c2 0xf3c2ab8c1106be))))) (q (q (q (q (w 0xe8430140b982da 0x12d40e285768383 0x14fc5008bb484cf 0x13fa17bc557099e) (w 0x277445044e58252 0x376a27ec81f10b2 0x20944278bbb05aa 0x26340fd816d079a)) (q (w 0x227431f86cc8a7f 0x211c4158bbb041e 0x5b44de83cd07b6 0x14fc0c745b383f6) (w 0x14d40c685b3020e 0xd7c5b7826717e2 0x4d41e783e307c2 0x14242ab816d0676))) (q (q (w 0x1af44de83d50172 0x2eec3d6453f8d36 0x20142d9caa71022 0x63429f8807009e) (w 0xf3434d86bd17e2 0xf540b683cf0172 0x2f7c140453f937a 0x2eec6208ba70b96)) (q (w 0x13c40282d91022 0xcec5b783bd137a 0xf3c05c813506be 0x5b42ab8c110c9a) (w 0x6414542818a12 0x1c1c39f80fd0636 0xf345e588db0dda 0xf8c1f0835f16de)))) (q (q (q (w 0x2e409a83cf137a 0x262c2ab84e50676 0x1e7216cc16d0a12 0x2094415807b1bca) (w 0x19d429f828105b2 0x1af434d8bf1031a 0xf3429a83db07aa 0x2e409a83cf04ce)) (q (w 0x5b41af833b16de 0x155c4de83e307c2 0x30042ff418d8a12 0x207c192864d07aa) (w 0xac40da857905ee 0x14dc1e6880710d2 0xd7c5b782670a7a 0x4d460883e307c2))) (q (q (w 0x20342ab833b077a 0xf6c05c818d03aa 0x5b428483cf137a 0x20142d9828085b3) (w 0x201c40f82d9009e 0x6d42bc82f703aa 0x14f429b83cd031a 0x2e409a83cf04ce)) (q (w 0x5b419d83bd16de 0x155c4de83e307c2 0x26ba027c35f0a12 0x18644c580f11a9e) (w 0x173c2fe895f03f6 0x29cc272870a831b 0xa2c125805b00aa 0x203c31586790506))))))))) (q (q (q (q (q (q (q (q (w 0x2b7202dc6510f4e 0x16c53c85351bae 0x147c09a898b14ee 0x201c0ce850d009e) (w 0x17640fc405b879a 0xf1440682b3150e 0x7ec4038dd70f52 0x31ec1708a768503)) (q (w 0x16c0fd82810a8e 0x13c28f83cd100e 0x207c16a857c80b7 0x2044221864d00b6) (w 0x16e027851f031a 0x2cac140c6db103d 0x13d429a858e85b3 0x147c35182d90836))) (q (q (w 0x3c413b8aa70676 0x2eaa16cc81b145a 0x16c16c42f78d56 0x137469d405b809e) (w 0x204440d831b8a4e 0x207c6af887f0b02 0x362432a825313e2 0x16e19d804f00b6)) (q (w 0x24ac34984fb0d85 0xc9612985c10b7a 0x262c143805501f9 0x236c37487071a12) (w 0x4a436d881f1cc2 0xda451c83e307c2 0xcec09a87a7101e 0x16c192818d1022)))) (q (q (q (w 0x156027851f05b2 0x11d430e854514f1 0x236a07ec7510dfe 0x157414080fd0656) (w 0x16343d386c50d86 0x16c192818d1022 0x1a4c027851f05b2 0x1a8c34c80550496)) (q (w 0x1f3c1f640558676 0xf544d083ec80b7 0xf3440383271582 0x1544028a7703c2) (w 0x23344044055809e 0x2e5c403405580aa 0x29f20c6c3c701fb 0x7d40d642d98a4e))) (q (q (w 0x206c5078806835b 0x38b2192c6250c5a 0x1742ae819d1c56 0x50c5cf880500ae) (w 0xc9440d80f11422 0x49435186250c56 0x157427f42818502 0x165c6c985830dd6)) (q (w 0x3c41a383a6864b 0x7ec108835d0dce 0x14440928b4f064a 0xab402b81c6864b) (w 0x3c440281430282 0x71e0928a0f1422 0x206c19289931009 0x1d2c3a68721038e))))) (q (q (q (q (w 0xa0453c83d30e92 0x1e9c407804f0586 0x4944e3834b0a22 0x2a520e3c0550fca) (w 0x1dca140c805072e 0xc966c984ff0aba 0x29e4140820b174a 0x1444407804f0c62)) (q (w 0x201c02a87e5024a 0x1c7c0a24281838e 0x2b7c02e830b0622 0x9ec1f0836e8657) (w 0x3c40a183a7136e 0x207a13dc1fb06ba 0x362471580750bca 0x11d640289230a36))) (q (q (w 0x5140ca827b0655 0x201423a881100ba 0x201c140881b1422 0x1e9c407804f038e) (w 0x1543f281250a22 0xf841a78a32838f 0x4942888aa507c6 0x1543f2804f0f4e)) (q (w 0xa2a13dc1c71012 0x23cc02b8145018e 0x20243f28a39101e 0x207c67b86828503) (w 0x1c7c06380c90db6 0x2a941f187a707c2 0x49428881c71012 0xcae02780550fca)))) (q (q (q (w 0x7bc23ac6250b2d 0x2f7a26ec6e90dce 0x193436086550bb6 0x31402c86831022) (w 0x9543c644e58186 0x1124373881b0886 0x139423b86e909ba 0x28e4123880f103e)) (q (w 0x3ec13d8281100a 0x1e9c1f08a3301ea 0x71c4048aa507c6 0x14441958145009e) (w 0x1b6c02a87e5024a 0x13c36d4055809e 0x9ee6888012838f 0x542140c3c50fd5))) (q (q (w 0x4a195c10b00d6 0x9a43c844dd8856 0x77c0e780bc89cb 0x124c2468452839f) (w 0x124e110896283bf 0x5640a8838d0265 0x13d424d80ad01b6 0x149e221893e8937)) (q (w 0x1abc362864d0f21 0x293c1ea83f5120a 0xbfc1348b8f1142 0xf1444e453f8fb6) (w 0x147a2c7c86f0a8b 0x1394338848109c6 0xcc017806502b2 0x1f6c17f87b90026)))))) (q (q (q (q (q (w 0xfd433581dd015e 0x317a17fc391149e 0x139636284370d5e 0x139443b83c51149) (w 0x21c45c7853f0b1e 0xbfc10e823f0c9a 0x7ec52783d507ea 0x19aa11fc76d10e2)) (q (w 0x8fe11f82ff80de 0x1f6c11f82ff0531 0x1b3a11fc39104d2 0x2cbc3cf42ff8ace) (w 0x295c01689d10f2e 0x9841ba868d029e 0x12ec03782990546 0xe4419a81c10da6))) (q (q (w 0x14fe291823f0292 0x194271849f0b59 0x53c0098035005a 0xa8c13083750a5e) (w 0x104c25d806f0532 0x148c34d81490722 0x123a016c53f047e 0x147c01683330812)) (q (w 0x4bc04e8412805b 0xd60a4839114fe 0xdd434e8d5117b9 0x1bc14c82a304c2) (w 0xe4401a84bb0812 0x2a6414c402d805a 0x54a01ac3910f8a 0x21a41c887cf146a)))) (q (q (q (w 0x98408580128293 0xd4132802d0292 0xd645f8822805b 0xa3c03784bb06ed) (w 0x3542147c02d0722 0x21a4147814f1306 0x55c29283911302 0xe444c08869051e)) (q (w 0x25bc110852e82af 0x41c1e58820851f 0x25bc43a821d10b6 0xb40198277157e) (w 0xdde1c881590dae 0x228a204c391128d 0xb401986ad0dba 0x102414880e1020e))) (q (q (w 0x1026016839102b2 0x10244b7828f1355 0x274224823f06ee 0x5640198157025e) (w 0x104a147c02d0722 0x2a4c14743778976 0x1026292828f9532 0x239c28f843b1c89)) (q (w 0x8fc0ab81190a0a 0x3302247c409051e 0x1b4c2978cab048e 0x8fc1c8848f120e) (w 0x239c097809d0892 0x55c0168ceb11f2 0x3914483448f8812 0x25bc4d5852f0da6))))) (q (q (q (q (w 0x10ec675851f091e 0x14140a6840911ce 0x464097809d051e 0xb411f839102ae) (w 0xdcc016414d8892 0x21a40a7415787d2 0x522147c3911302 0x25bc019852319aa)) (q (w 0x230c016839102ae 0x2a4c4e44149829a 0x55e0a688c30722 0x354410e83c110b5) (w 0xb455f887502ae 0x5260a488a304ee 0xb20abc3911359 0x5240ab814d12ba))) (q (q (w 0x10264c08a8c86e7 0x384247c3c51125 0xdcc43289870522 0xb40a6814902ae) (w 0x8ac1e6884a8293 0xf04425414d805a 0x224c0a68797043a 0xb4148839119ae)) (q (w 0xb410f814d90ca 0x1e5c117814c82af 0x5620a6c02d02ae 0x21420abc1e10a3e) (w 0x8ac5978373879a 0xf0611f8149005a 0xf0447d821310b9 0x8cc29786d30456)))) (q (q (q (w 0x52434d823f005a 0x21ac59788768783 0x14bc36981570782 0xe4411782330066) (w 0x5340a4869b005a 0x2cbc11f422f847e 0x1b6c29743c18292 0x52434d823f0442)) (q (w 0x5454e453f805a 0x14341e0853f0db6 0xb414881490722 0x8741b94015847e) (w 0x544e88ca510d6 0x56117814d005a 0x217447d821310ed 0x88410f852f0da6))) (q (q (w 0x8fc34d802d043a 0xf1c3d8414d8292 0x14bc66b822d12b6 0x540a6879f0da6) (w 0x52434d8391045e 0x5611f802d0522 0x1f3c233849d09cd 0xcc291857f02ae)) (q (w 0x15a201bcd89006e 0x316c27880110daa 0xdda0a6c39103c2 0x2724083809908ca) (w 0x1abc5da40998722 0x262447d88e1113a 0x12ec183864d076e 0x7ec04c81dd10d2))))))) (q (q (q (q (q (q (w 0x27f204cc23f005a 0x8740a6809907ea 0x259422f842503ea 0xb414882970836) (w 0x2661c885230bda 0x10220a6c39116b1 0x137c5d842138722 0x362429184670722)) (q (w 0x27f4009421f847e 0x270c47b422f8976 0x227214bc9d511f6 0xc1e47d88f715f2) (w 0x207a1b9c65509c9 0xdde43988a10786 0xddc314837310b9 0xf541f48297060e))) (q (q (w 0x7ec11f821d1a5a 0x1f3c0838d5b005a 0x274467e879e843b 0x87c0a6822f043a) (w 0x119c25f82130232 0x362401b85230132 0xa4400a85f30bda 0x8fc0a4802d0722)) (q (w 0x7cc1bf89aa802b 0x104a01bc02d0722 0x4bc04e82a106ea 0xe440098033051e) (w 0xdc4bf8869005a 0x330a00aca99002a 0x254c2d8402d863a 0xde1fe83b70772)))) (q (q (q (w 0x26611a82230025 0x4be27a841b1311 0x20fa0a6c4430b91 0x37c41c241498292) (w 0x876130828d0427 0x87441f838b1975 0x216a10ec83f013a 0x87443a8327079a)) (q (w 0x524325421d907e 0x2afc41f8213107e 0x2c41f48a5a8293 0x84e0a48875107e) (w 0xf1420983e91145 0x104c2b581d0843f 0x20843ac821e845f 0x21d4132838b079e))) (q (q (w 0x52441f821d0426 0x84e6f88a3e8293 0x20fc1cb8979157e 0x8fe160885a843b) (w 0x1b5c3688d4910b9 0xa364cb885a84c3 0x17d42f88d490db1 0x8fe11f885b051a)) (q (w 0x8fc146c6d110b9 0x2ed4428423f90b6 0xa5e1e78842851f 0xa860838807021a) (w 0x23b2160c6d710b5 0x174442588510a0e 0xc2451e4307930e 0x1341b583d50826))))) (q (q (q (q (w 0x75461b81590232 0x211419d83cf100e 0x20943448855060e 0xa3a183c3a50a4a) (w 0x1b6435183070caa 0xc1c1cf8842860f 0x2164150885b047e 0x1fa442d828d0582)) (q (w 0x9e613c8680847f 0x1c7a146c6d910b5 0x4543d8430796da 0x2c7c045894c863b) (w 0x18946368b4f189e 0xdd61e4884686e7 0x19a21bbc0bf0975 0x15f43e08611047a))) (q (q (w 0x1a242778045127e 0x98411ec38f0ba6 0x98669c885b051a 0x1e2c1c7889f0479) (w 0xfa442d83cf100e 0x8f64218ca71146 0x2d3c5ca86970ccd 0x31b41b985970b3a)) (q (w 0x8f442a884f06ff 0x20943d7853d0d72 0x201c65388a30f16 0xb0442c8843079e) (w 0x98211ec28d047e 0x8f46448855199a 0x1b441c7880710ba 0xb0442c8843079e)))) (q (q (q (w 0xf24241423d90b6 0x286418e880703e6 0x8f41c4835717b2 0x148459e423d90b6) (w 0xb0654186c284c3 0x17a442843858aae 0x8f4422823f051a 0x8f642d86d110ba)) (q (w 0x286211fc9371259 0x159c2a4428d880e 0x259452684f50d9e 0xee41db816503ea) (w 0x326a1c4c113051a 0xedc0b281f50ace 0x146c14683918772 0xfbc1c8428d8712))) (q (q (w 0x2bf41db43c18a36 0x26f42a443c389ea 0x117e6bc89b28813 0x18643498a5d0c2d) (w 0x38e40fa859d0b32 0x215427a841b12ca 0x120e08981fb1246 0x13c26fc3831089)) (q (w 0x286420484830a36 0xa3442e8851047a 0x4bc2048850851b 0xe2442e412f90aa) (w 0x44c0fd8919025e 0xf0442e412f851a 0xa3405c84de851b 0x4bc28d852310a2)))))) (q (q (q (q (q (w 0x63a097ca19047a 0x106c018845f03b6 0x214442a840909ea 0xbec1808270851b) (w 0x21144568271933e 0x110c146885d1a72 0x1a6c42a876d0452 0x212c08981fb047a)) (q (w 0x9c2146cb77025e 0x1a6c69c88451616 0x214442a884b047a 0x9c6114876d0886) (w 0x1a6428080ed1299 0x262421d865b049a 0xa1c12385c90b02 0x15743f4864d00ba))) (q (q (w 0x1a8c522851f0d8a 0x217428287af137a 0x212c0fd822904e2 0x110c4288855051a) (w 0xf0a076cb77025e 0x1ec2097c5490a36 0x1f7c1ae4271859a 0xb3626e84f4851b)) (q (w 0x962180c2330f61 0xe262dd85bf05e6 0x112c33f4409887a 0x160432a8a1b0b2a) (w 0x120e6f78d0488bf 0xdfa26ec34b194d 0xe34641437f8c4a 0x2f241bc838109bf)))) (q (q (q (w 0x12041fa82451566 0x29d2272c4dd108e 0x1b542b380ad035e 0xfd457b86150d9e) (w 0x139468284dd108e 0x2c613480b089bb 0x13961e28e03108d 0x55c425805d0fd1)) (q (w 0xcc01485cf050e 0x13942d685a503f6 0x20943d8843519fa 0x1f5c123826d0232) (w 0x214411e837906f6 0xa1c02e884a82af 0x16b42d281fb0b9e 0x9b427287b1086a))) (q (q (w 0xf1442344e7848e 0x19c430a83bf09e3 0x320c0988943016e 0x144427383810232) (w 0xe2c1c688250fd2 0x217411e885102ae 0x1a8c1e28a90816f 0xf1412288468263)) (q (w 0xde41c0838d1906 0x1ed41db884682af 0x212c2148959078a 0x13942e088510876) (w 0x2dc32a8157048e 0x246a05bc85d0cea 0x19fc17481578196 0x2da1dfca910d02))))) (q (q (q (q (w 0x68c1df40b789ba 0x1ebc65086551642 0x78a1dfc6a306be 0x15ac0f1c51b0c02) (w 0x19341a880f109ea 0x313c09886970836 0x2e3c412884f0b2e 0x29e44238535077e)) (q (w 0x2dc42a8625078a 0xd7c34d87af0cea 0x2de26e885d047a 0x160c3b7808b0db5) (w 0x213c6c98597173a 0x209442c884910aa 0xb542f084828263 0x14b41478772877f))) (q (q (w 0x364c2cb86c30b06 0xefc42a884f0262 0xf3c42c8849171e 0x1aec1a58ca7108e) (w 0x4c626e885d0d46 0x91444f84df03ed 0x211c1e788070f16 0x2dc098834b194e)) (q (w 0xa3e22189548263 0x377431a43bf9a26 0x143421d860703be 0x212c428823d1092) (w 0x18641df8d130b1a 0x11c4f343bf90b2 0x2ed44de8bcb173a 0x1ae442886a30a1a)))) (q (q (q (w 0x8f41af87af0db6 0x2e7402388ce8907 0x21445da85091796 0xf1424186db0d72) (w 0x2154427862f0c3e 0x21243d78825077e 0x1a8c11e80b710b2 0xefe09884dd10ba)) (q (w 0x14dc0e18b311099 0x12fc2ba8579092e 0x1934302865f0d22 0x18643518bb50aae) (w 0x1b6c428823d0a22 0x1f5c00a87e90be6 0x120e4b588590716 0x212c4288b2f0db5))) (q (q (w 0xefc1c587d70906 0x137442e823d0262 0x13c205bc0b710b2 0xdd205bc0b707d2) (w 0x210c69c880707d2 0x7cc18e4131816e 0x2dc4218b39169a 0x2dc42181311c3e)) (q (w 0x4c60d380bc816f 0x34120d3c8db11bd 0x19fa0f9c18f141a 0x346a0abc68102ae) (w 0x7c143431d868e 0x1a9c3b840198032 0x4943f443758d4a 0x143442843bf90a2)))))))) (q (q (q (q (q (q (w 0x71c42e4483847a 0x2dc422823d0da6 0x198a24bc851038f 0x13762ca8b990b02) (w 0x18642cf8a830cfd 0x291c094894c89bf 0x106c27a851f0a02 0x10ec73782551bd6)) (q (w 0x13fa272c5811982 0x1a946fb44e78906 0x141e2ac8b4b0e02 0x28fc35b8c6f1085) (w 0xc5c06388250af6 0x211442487af0a0e 0x4ac0e24507816e 0x15d468584e702e6))) (q (q (w 0x165c0fd85071812 0x19fc52982eb0f5e 0x2dc42284830992 0x4ae20e841f0c4a) (w 0x198c273c47d0f31 0x13c20e812b0b06 0x212452982eb0116 0x2dc42284c90cfe)) (q (w 0x139a095c625047a 0x2d4426e8b990a7a 0x19fc175812b0c4a 0x13c2648a530116) (w 0x139431281351092 0x214424b88590542 0x2dc422823d0906 0x78414a412b8f5e)))) (q (q (q (w 0xd74421884f0b92 0x147c0fd80b7108a 0x73c3658010852b 0x13340cd885d0bde) (w 0x193433f84bf0986 0x2e6434b8693052a 0x13d420d8e6f1656 0x1894272812b0a3e)) (q (w 0x214442487af10aa 0x216415084490886 0x2dc4228483092e 0x2bdc34585688257) (w 0x78424d82bd0022 0x329c1e78847100e 0x73e3d882a11086 0x178c3e684df134d))) (q (q (w 0x132442e84530876 0x205448c81cf009e 0x375c27a841b0f62 0xa84224844310a2) (w 0x2114241849710b2 0x73e095823d016e 0x329c42382bd15ed 0x1b3c0d782fe852b)) (q (w 0xfbc4bb8a4d05ff 0xa54653884715ee 0x217409582a11232 0x21140e7851f009e) (w 0xa5611e8851016e 0xfbc0ea839103e5 0x329c1e78847100e 0x4ac15089191086))))) (q (q (q (q (w 0x73c28f804f10ba 0x8f442880b7108a 0x262c421412b852a 0x2dc42281fb16ee) (w 0x20946e289f4839f 0x1fa41e788431422 0x2dc422823d0256 0x3e448c884283e7)) (q (w 0x1fa407cc1f301e2 0x13c42841f38256 0xa5605b8845047a 0x16412f83e10e3d) (w 0xab40a081431086 0x201c3d780f10226 0x2dc42281250906 0x250c36d847e8543))) (q (q (w 0x28e41ea8247076e 0x1af448c884304be 0x2dc4228851024a 0x49415085010876) (w 0x120c0f9829510a2 0x2dc422812b0fd2 0xa5611f884283e7 0x209442c883717d9)) (q (w 0x1e344cc86d50c9a 0x91c21d81a31286 0x97c51c850109fe 0x1124221885d0f5e) (w 0x2dc4228851024a 0x1fa424182950756 0x201a0f9c1f30256 0x4ac3f481f301f2)))) (q (q (q (w 0x211c1e4880681f3 0x21420f9c23f01f2 0x7cc65342959452 0x50207cc0f9108e) (w 0xc920f9c17502e6 0xf8c519834f163e 0x4941e7862514f2 0xab636a885c8543)) (q (w 0x97c51c82f10542 0x21243d78851024a 0x210c24b88590906 0x4ac3f480f910aa) (w 0x39ba192c0b7108a 0x68c2b1447f929a 0x1a543518a2909fe 0x7cc3b94497824a))) (q (q (w 0x1d843c284970d76 0x386435d4497824a 0x113448f44e58d4e 0x7ec42881250a02) (w 0x215424185970b2a 0x211409587e901f2 0x1ba2192c325016e 0x1646c284e78e5e)) (q (w 0x122c6c9849108b2 0x13fc0d1849705e2 0x49451484e506da 0x16042c18c1b10a2) (w 0x21243d783250d2e 0x1fa407c88550906 0xc9605b88450256 0x189424bc6db10b1)))))) (q (q (q (q (q (w 0xc9607c8855064a 0x20941cb897904e1 0x22140e3844084e3 0x1b8c47988590ece) (w 0x13b41b98b870496 0x213c02e864918da 0x120c42487af104a 0x2dc422833b0cce)) (q (w 0xdd4693450790aa 0x31442b8885d08f2 0x262c0a386d3040a 0xcec33388490f5e) (w 0x14fe05b8845023a 0x1ae442e8aaf0aed 0x165c369861f0d6a 0xcec3d782050b0a))) (q (q (w 0x26522b1c0b7108a 0x2174693855313d2 0x1b9c23c83750da6 0x47429f81370ac6) (w 0x199c24188490f5e 0xdd605b88450676 0x29e429e89e90d31 0x4fc3fe453f8d46)) (q (w 0x158e19d866700b2 0x392c35d862f0eed 0x1a8c69a825a8b1f 0xbc405488f10e62) (w 0x23d41e28aa510da 0x2407a8b0f023a 0x14fa2d8c33b0a26 0x28e229fc5370d72)))) (q (q (q (w 0x1b8c1ba8bd304aa 0x1bc438085630f36 0x15dc6938a451822 0x216455784b50aea) (w 0x1aec02386250c5e 0x199c351853f1c96 0x9dc2d8833b0a26 0x2dc422858d0a0e)) (q (w 0xdd63d78849047a 0x1b9c4a6805308a9 0x2c3c1b48441068a 0x1dc4179865f0ed2) (w 0x2b941f085530d8a 0xa1a1b4c513009e 0x7ec076805d06c2 0x211c234892d104a))) (q (q (w 0x211419d83431086 0x1c021b0c807016e 0x20945a0824f1c9e 0x210c496846903f6) (w 0x70c05b88450f5e 0x14fe0df88070376 0x158e33f82eb1235 0x216431284c914a6)) (q (w 0x141c42e82770da6 0x16343d7853f06ea 0x25a29fc1bb0386 0x348c4be4025804a) (w 0x34141e2884704e6 0xcac4d88071012e 0x41c0ea8523146e 0x159a195c3991086))))) (q (w 0x178c17d86cf0d16 0x244c42e83ef0f9a 0x8f442487af009e 0x214441280b7108a) (w 0x210c1e288470acf 0x2d8c3a10732 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(6,1338767792904755849467804898082820),(7,102816619536537),(8,8191345279406278180960),(9,1327236),(10,12282306713),(12,22542538678277),(18,918828891648401545),(22,55617339998828973620756616),(24,125357748953229),(26,76775644883490027472691228),(27,9408920444319059640423),(28,60755754297986471634763909),(29,508967238280519721),(34,1121524964639948902),(35,4686022487209253994527),(36,100063074762780),(37,6715348961458999623708),(39,572023679639806007),(42,5755956174676348559388),(45,7969853730187033911444),(47,9740205143287027277828),(48,9740205152083120300036),(50,62870636635070970534658181),(58,70126147119322284827148440),(59,900803498022609028),(60,900812294115631236),(61,102815948365981),(62,125907571646566),(69,7248552027),(76,12148121765),(77,3006729),(78,11879653534),(79,1416251144519527059783342894216677929391276036),(82,9187509983534218674279),(83,4169401058205624729608),(84,1823983139865886726),(85,66800715541046731430125701),(88,104465886945382),(89,140208299562163932339147103056662091579396),(90,1121522214451314790),(91,12282331180),(92,5608382222087343497271),(93,855779048298881177),(94,11678236816),(107,900812295256481924),(110,6494033130149181694050),(112,136901748514982),(116,54406347900641922152587316),(118,56523960563048452928815148),(124,8634107671768560377900),(126,828761847707828252),(132,8855252395983849562224),(135,125906229371013),(139,810731505810702365),(149,990886486289752108),(150,10256777031044749778962),(151,60755533040646976223477856),(152,95668317380752),(153,12215107735),(164,136351723749416),(166,130855306838118),(171,279807698323239254125569097734),(175,1825580282690812405835944039596036),(176,9150666052577034305639),(177,10404391531424638001170),(179,855786744947392668),(182,4686017983609290809396),(193,131957301051450),(198,828761847707951132),(202,69822679621663),(204,571991241227755547),(205,21103969159436033373218885482261381126),(206,572019278774394921),(211,65134747822905251294979353393133305860),(212,101167351996575),(214,102815411495068),(217,67102393593621030745907350),(219,15905841244),(222,3246811620502199779345),(224,1085471975143637145),(226,13903864545800483934175238),(227,132502694584364),(231,1031418883741155348),(232,11678261344),(235,88521223381088),(237,10805813344),(239,490940743062986822),(240,10805780576),(241,614090803816402613209521766496),(242,5940563246247708852321),(249,418883145803440150),(251,7010605021756537356391),(254,2150158270166174178968100162125830),(265,9150400305012231389304),(270,136351589531688),(271,6789226074624685441077),(276,99516875636776),(279,76775940211557889054474414),(286,11543707692),(287,15369412765),(290,12550856858),(299,22542538801169),(300,10846928735012546469922),(301,10847144907794660253730),(302,10847144912193109418018),(303,391847256133115929),(304,136902688047206),(305,92919941062758),(307,1967626492090138367890085722128390),(308,100616656707686),(310,100616522457190),(311,100617059360870),(312,99517345398824),(313,6899798442230055862412),(314,100067035111527),(316,4169459615993749102629),(317,99517413433476),(320,98966247530520),(322,5963280979563874981633266538528776),(326,12148048034),(327,8892393618947567968358),(329,508967234253758473),(330,6345959214772908294169),(331,98967589584925),(335,574464631308560197744541761668),(336,11601929375907787650525269995229302785080771682310),(341,49515893028487522547644576202355933219),(342,94566456492076),(351,24741763399688),(352,8560181032754627788894),(357,62129789313061),(358,990910678767517844),(359,47152792874865003577180185),(361,1067455927903690909),(362,132506789388390),(364,60755311598650549368684640),(368,8671001141774105477276),(379,69826438324274),(380,572019281996030039),(381,100067035119783),(382,15906676909),(383,1148548759615135841),(384,8449383497814689202220),(386,9150485880551171358823),(387,18777292665686763771134193786526310406),(397,8892362078356879122528),(398,30239120072723),(399,842270448708567197),(400,1771072099553774870551),(402,8634067112978534703148),(404,97318390276254),(405,60755348505647846402474028),(408,140203706007647),(412,1121524407165583400),(415,14647012061241271173124),(432,6346008752169383329817),(433,3468384250457588424755),(434,463909248217538583),(436,95043827765128660506175959378509330815428954809303046),(441,2292162378419718993724410754703366),(442,425889760635622771230511562777),(443,12819292177),(446,4888516331729359854560098967035924),(447,2292162378419829674188853012013062),(450,70125003020325910846644311),(451,1031424932129742981),(452,88859848212345678522023970),(456,77076031605448318909653089),(457,16711630906),(463,16711590041),(467,217894071489105704831718440980),(474,8707723493135684427916),(478,8523374642),(479,774702702482784279),(480,77077027792686940815663261),(481,8117540274417870086292),(495,4685869343927108313108),(502,12819325072),(516,6612793470667000166072746921754658),(528,1459208065542299652),(529,1459221259950268420),(531,8892375604549394178212),(536,118761014403205),(537,1044961021390069893),(539,67627213692964),(542,179226167279687),(543,179227241021511),(544,179227241136199),(545,1638599),(546,128106528039079),(547,855783446815154329),(552,508962289672888361),(557,842268249416818790),(559,4685981960860659916873),(562,936841641494454412),(564,12148088989),(565,9187509983536232071320),(566,118759403888793),(567,8892303535410215682184),(568,3800421132487614685207),(570,62129185767460),(571,21762362033678585266511876),(572,163424709612943488351884935172),(574,1824016129241743426),(575,2292174759029960170996252662710278),(577,94563973275692),(578,1917132),(583,109963645616181),(585,125907571646627),(586,8855337975371818467431),(587,94565516967980),(589,594277717746996138682736648340),(592,1080978822956974221),(598,614088383972280810421504376876),(599,2292174757820739162940200003551238),(600,31133492715769044853112836),(601,1062975417752035430),(602,436900847076179985),(603,1144017121300422782),(604,17046683701),(605,12819292304),(606,842273747243368601),(611,131953475846173),(616,12396644407632368042000),(617,12396716465226405969936),(618,114912724066400),(619,1058471819668267181),(621,132505178579040),(622,110621361574204083337199662),(623,71637304312773573274812496),(625,1080978823225868385),(626,486438793441370134),(627,1328587180855132166),(629,508967238280945737),(630,3800358072196287201305),(631,136904768544952),(632,102266124541996),(633,17115859147380751025003334500870045700),(638,72543666541468893273489436),(641,5608481266640972120088),(643,564552647922919732474508836889),(645,38387896215216005874655252),(653,14564270176),(654,16711884896),(655,14563876960),(659,1031434278112927846),(661,1117012018022514785),(663,9150666052578913615975),(664,1144045712696524903),(668,4685909893919765954589),(671,425881902470113228913201389593),(674,125356808634421),(675,14832738400),(676,14832345184),(678,121509726355553),(680,1764747920343815086853295607848976),(682,12147957908),(688,12913153249393756520478),(689,2292179704441448771437600486588422),(690,7099155351487940967603626408411166),(691,39050088756324991499082053058401214508),(692,17047478430),(693,139654621692001),(702,130857454583910),(703,120959769190533),(709,15053020601789300105250),(711,15053092658833045274690),(712,549499084701319205),(713,486444288650280980),(717,125351573872676),(720,12148088995),(721,1801471740275425308),(724,1085493417432424617),(728,39050088751373230936094147938685100076),(731,127556637737062),(737,3246955748884884955141),(738,130857454321766),(740,130855172620390),(742,486444288650321940),(743,128108474212454),(745,136904835899494),(746,9150634524630863642727),(747,128108473950310),(749,128106594902118),(750,132506788896870),(751,136904835407974),(753,140203773485158),(756,572010484828921881),(763,132507191599206),(764,6899861499772402901132),(765,828761848513101852),(766,125907571605606),(767,71938096822548198619160678),(769,1085471976150343840),(774,1416236172095240544292564135804757067549581318),(777,1080966725845778485),(785,3246987285079943028753),(793,8781695070277611102244),(798,596758434119136651311957622878),(803,131952334995509),(804,454892702174330888),(809,508966138701799465),(816,13503521126143666995246),(817,13503584176538450182190),(818,70124486763715967778242662),(819,454892702778204165),(820,1121526064956604518),(821,100615582777446),(822,8560181062994285052006),(823,131953475846189),(824,1144046262788374702),(825,436897547534540832),(835,10872717379),(836,1121522215793655910),(839,11879686302),(847,842273747444670617),(857,76775645027645354099114086),(870,1085497267937640550),(874,2089056),(876,2039904),(877,1974368),(878,12080873531),(879,14351864145614343290884),(880,1751958535203815490),(881,14499438098204019703812),(882,1058441031329284259),(883,14647012050793696116740),(884,1783450743219552262),(885,1806001730732261442),(886,1751925545827958790),(887,1085496718383169638),(888,1841997538375368710),(891,3252489),(892,3350793),(894,3219725),(896,1765436344710070278),(897,3187007),(898,1805968741356404742),(900,2231320101671632279791634856673286),(901,163418362088262686699541282820),(902,3219773),(903,3252501),(906,3252503),(908,3350807),(909,3219739),(911,29015916919841163728519174),(914,3252517),(915,3285285),(916,15369347237),(917,3350821),(921,3350823),(922,3219755),(923,55531511586857),(924,3285291),(925,10884146518071693852718),(926,3350827),(929,14905473641656705450000),(931,38387564191818936610004998),(935,3350845),(938,855784545454309478),(940,11678261405),(941,8032096675654088038385333802631174),(942,1085493416425791590),(943,69822948237350),(944,1769972933713297474),(945,3252549),(946,4649088469414571253801),(948,3252551),(950,12148088997),(951,277332120402588647808542720046),(952,1783483732595408962),(953,32040076413534073833144348),(954,13355991172),(955,1837526928123854914),(958,7969822197841742954632),(960,1031434826929193062),(961,216197523877076997),(966,1031433177661751398),(967,1085496715363328102),(969,4686022466316049661978),(971,109962035494984),(974,92369849450536),(975,139648849444990),(976,125355198283876),(978,89070643478552),(980,89070911914012),(982,1085493417767968870),(984,94568872706092),(990,2576145827663652890332513010057222),(992,1044943977483362406),(993,1031432078418583654),(995,8006742712535265517670),(996,8707642418445713186928),(998,1148547110884655206),(999,972870438513442961),(1001,1085493415888887910),(1002,21103786612794213684265169410458779654),(1007,12148031637),(1009,842273747377504358),(1018,1085464278830760076),(1033,386269332112014665571836854288),(1034,15705350341),(1036,4464472393944773500953),(1038,104465886863513),(1048,436900846807261205),(1049,1031432627436093468),(1051,311995044378870931555342336006),(1053,8560194570494699405465),(1063,1026915284315185189),(1065,100617461989524),(1067,8560181062994285076582),(1075,463904850170945558),(1076,11678261401),(1078,436889297707253777),(1088,118753497489429),(1090,436889300727177233),(1092,59848469349190228232175640),(1098,572019281995980887),(1099,396351403905458184),(1101,163424407381515613989675089924),(1103,7010605022307299950695),(1105,12483231802),(1108,990910678767403141),(1110,3800484182882397790244),(1112,486445391383642117),(1116,680118866185289753),(1119,72542928577138602074185756),(1123,314456719431473752424658894852),(1124,1117023015084687404),(1125,14622846728855224093293410681459212292),(1126,1482905),(1127,11601918232341001958264058928453664007402966614022),(1129,163424709428498565612926271492),(1130,99516809453721),(1131,262470491963644309505084358662),(1132,128658431582372),(1133,14462819345579271913478),(1134,57430765657765662059315344),(1135,163426825565241273669977767940),(1137,14610105065593773359110),(1141,21103786612795120378584834491535310854),(1143,18777434771307309832073100795773583364),(1144,38083487868848175575072774),(1145,163424709428498568361369796612),(1146,3579064697305511960596),(1150,21103786620222760614342162031935954950),(1151,508966138030661649),(1152,74960300731655474724012184),(1156,83571004678233),(1157,3579078226250094084125),(1158,508963389318815791),(1159,436896997308817433),(1160,101167217844372),(1161,2089328376143321511229624991162374),(1162,495452588020785193),(1163,70124191570778093102628966),(1164,15369412756),(1165,14811038588914364519153670),(1166,262470491963644302907209203716),(1168,21103786600415719469222205375257903110),(1169,125907571744870),(1170,109963242963003),(1171,436900846807285789),(1172,1062944630822379665),(1173,495452587550883862),(1174,12148048029),(1175,4649088468861728432169),(1176,617041529609068566),(1177,972881985667440797),(1178,109961364316249),(1179,15369412773),(1180,495452590436704297),(1181,4685909894469454659609),(1182,572010484896292886),(1183,1031433178601300070),(1184,12349513881),(1186,125905692557461),(1187,136904768422041),(1188,127558718529700),(1189,49516217569339215357416406451875053602),(1190,262473817026188621641226010630),(1191,2292179711394543328832672076382214),(1192,69825297080375),(1195,7416419879478747119752),(1197,102265454100538),(1200,1071984266005733478),(1201,125907571646628),(1202,13221798050),(1203,1121522214787023001),(1204,98966919217204),(1206,574464024742419781414476505113),(1207,136350314561656),(1208,90716957876316),(1209,217896489525243902224048005128),(1210,12482953269),(1211,17114292378),(1212,101167217844387),(1213,1085496718383431782),(1218,1058471818326024355),(1220,56631627382820),(1221,30240126828564),(1222,102815948316813),(1223,7969822190145161535621),(1224,127554489729095),(1225,12148121769),(1226,119688342056245257128394802),(1229,101167217877155),(1230,99517413482644),(1231,631424381848976173607341572198),(1233,8892362069009352695944),(1234,8707705475438841536675),(1236,102816686727318),(1239,1031445275444060308),(1240,7416311779893550694536),(1241,572024229395619902),(1242,44532972683281),(1244,810717758425391156),(1245,6789181034780524044424),(1246,69825498636350),(1247,102816619552941),(1248,3579091737044815364113),(1249,572019282331623504),(1250,12148048025),(1251,69822948237334),(1252,7416419872882147139732),(1253,60480052568102),(1254,396356904081195025),(1255,12147990565),(1256,10872717398),(1257,508966138030718993),(1258,59380540940324),(1259,69826371133527),(1260,1085496718383685828),(1261,8707921651519288746124),(1263,1117025214644813868),(1264,8855504637150501380208),(1265,127558718136453),(1266,131949449314366),(1267,19042721724462630468452358),(1268,30529029805961730265759748),(1269,131953878499357),(1270,3691397127),(1271,1143983578275848215),(1272,463904850171019305),(1273,4169401049959085973529),(1274,4464440851152175808532),(1275,12483518615),(1276,32439284391977),(1277,125907840114851),(1279,104465953980465),(1280,314473947251642101741538902022),(1281,90713266470932),(1282,3246955742287815188500),(1283,3578997135614385790996),(1284,4464621025928092917792),(1285,14832058476),(1287,125906229502100),(1288,15369412777),(1289,12550774947),(1290,2292179709278148300181285718179856),(1291,14966800539),(1292,12349513885),(1294,4685981958111746515017),(1295,4169401060404647690265),(1296,3579082729849251667993),(1297,65289410679057909309145233),(1298,1482921),(1299,572004985391734809),(1300,391847256133091353),(1301,828762948092846232),(1302,454893802491289620),(1303,147018932215537896041547062362339440705576),(1304,250091091570799508456984330244),(1305,1947329213301228443954511389818886),(1308,30240126844950),(1309,8892375604548790034605),(1311,99517145055380),(1312,277330608654923735874344075280),(1313,3247018800378709966856),(1314,8523595838),(1316,129757741424773),(1317,842268249550995600),(1320,7010605022306360361117),(1321,508966138030923824),(1322,131956697047085),(1323,62870636635070971071570060),(1324,572019281995718711),(1325,12483231797),(1327,455617247499249268558494621769),(1328,508935897971236902),(1329,2292174755704602402217194485432326),(1330,463904850171043881),(1331,973040820441976523113250209796),(1333,14794797680813739851782),(1334,1416249785052263779421932486363519653716893702),(1335,454892702644117542),(1336,131399223705680),(1338,12550619280),(1339,12483526709),(1340,8523710556),(1341,129205368479917),(1344,995408229403304106),(1346,247727119315181573),(1347,104466155413667),(1348,38387564227870826527678552),(1349,6789181034780523896965),(1351,125907571646617),(1352,2576168111189560950858515803873286),(1354,6789217063576870912028),(1355,572019281996062758),(1357,100066430844982),(1358,131952268050544),(1359,311979932621604255961203154950),(1360,72846562344937560743223433),(1361,34088551882790),(1362,34088551882774),(1363,8412471988114417819676),(1364,65288783422205408773849233),(1365,3772983800808176619215243734106156),(1366,1080989266169667624),(1367,172883715272957970601425144716768766377988),(1368,67077390770226),(1370,129757741654118),(1371,69826572419117),(1372,1053963821054165046),(1373,454900949048467492),(1376,855779048298905753),(1377,1769956439830863876),(1378,132506520723620),(1379,12215083159),(1381,2576168110887181895000464695066690),(1382,255037713424214244062587461655),(1383,508966136889843753),(1384,22972247214594934089785348),(1385,1463728159052103746),(1386,32039854976034099578814468),(1387,2576128492272047016320048250077190),(1388,277332120402588623616199491590),(1389,454886104903131141),(1391,328789163828871193),(1392,3579064680812099280904),(1393,3579064689608527872017),(1394,2576128492272046993798200480104454),(1395,56631627399206),(1396,463926291654434857),(1398,572024230469492798),(1399,896264709727658052),(1400,125906430894233),(1401,1031434826123780192),(1402,127558718529717),(1403,17114292394),(1405,1121523865061089461),(1407,128656552149046),(1408,101167352037528),(1409,56631627194404),(1410,14966546529),(1411,128656552132660),(1412,62129185718308),(1414,48380189507591),(1415,30239120105491),(1416,57430728336364073327468552),(1417,8523726910),(1418,572019282331623472),(1419,132506722279625),(1420,46196027622608640075604737008626434057),(1421,12282282134),(1422,59380809375780),(1423,62129588445220),(1424,572024230469492830),(1425,128656552034344),(1426,172883715414947215111058485853499808677894),(1427,69826572148783),(1428,69825498406943),(1429,62129185521700),(1430,8187830322),(1431,4686017986908497043529),(1432,69827175915551),(1433,97309530832932),(1434,12550750352),(1435,38387305919409498479984711),(1436,12282405012),(1437,48380659310599),(1438,1121515067961442406),(1439,100063745957947),(1440,328785315336847385),(1441,495452590436966473),(1442,153826074712310752356334116195437035700228),(1443,26391030841349),(1444,396351403905458196),(1445,2150175607069896720337866078683142),(1446,12282405028),(1447,59380406231075),(1448,62129185718340),(1449,131957100478576),(1450,3246811620502199762961),(1451,202684525636100104),(1453,140200014946470),(1454,32439284260889),(1455,88859811120687052333850632),(1456,1085496715094859878),(1457,454889953395154949),(1458,2028404384168011847711556643110916),(1459,139650124816510),(1460,247724370804678691),(1461,8052280037359399938320097612021766),(1462,508929300431577105),(1463,12214222855),(1464,4501271293853754974231),(1465,1512804170622910521365),(1468,125906229436460),(1469,125906430894124),(1470,125906363785260),(1471,508966134272499729),(1472,67077793349709),(1473,572024230469525566),(1474,3246955758233149841433),(1475,3579064697305511960584),(1476,628911625031406149845175746576),(1477,3246847647099859902472),(1478,69826370822199),(1479,102816619503718),(1480,423386749323436063),(1481,828762390618603548),(1482,22972247214591635689095172),(1484,59380809375812),(1485,100616119722086),(1486,61026049794084),(1489,436899747295649815),(1490,58830650449961),(1492,9187527986383426224180),(1493,67077659254834),(1494,4685936919916181127255),(1495,6577152055),(1500,391847256132993049),(1502,14499438109751106387972),(1504,1058448727910678691),(1505,3542139693309100163076),(1506,3246811622151735681029),(1507,3579064689608527888401),(1510,72846488485888830138253452),(1511,215510050996295),(1512,212947450041573385342862540804),(1514,4685981954812607651913),(1517,3579060193705750372372),(1518,761192459732680849),(1520,463901001746030614),(1521,837726160439271482),(1522,59380406648900),(1523,463919145969852438),(1524,4169292948172920094745),(1525,101167217672229),(1526,508967237542551600),(1527,101716972601368),(1529,129757943210201),(1530,1085467027341336678),(1531,69826371108955),(1532,65289263105101471140708485),(1537,4685936918816065511497),(1538,495452589698654246),(1540,4169401061505166286880),(1542,62870636617056572025176197),(1544,8523726942),(1545,455615131879105472055818780759),(1546,508963388110790697),(1547,16711590052),(1548,1031425481885720729),(1549,7248568412),(1550,508963389520125993),(1553,3800425643785501351944),(1554,34155954829757059216777233),(1556,436900846807261209),(1558,4685981960860659884105),(1559,75264081708555525170733222),(1560,572019281996038182),(1561,118760410349661),(1563,972878685119127702),(1564,8117387135535851692180),(1565,26599578012716136682168328),(1566,900816142943199364),(1568,436900846807162889),(1569,1459221259950268425),(1570,62129654865929),(1575,486444289657053225),(1576,119989614136321549866778630),(1577,56631425900591),(1579,7969822202239789465736),(1582,8560081976655388672039),(1586,436897547735506965),(1587,977366891315003420),(1589,59380406312996),(1590,454892702174224403),(1592,21103746035596512866925192324785225734),(1593,125906430894243),(1594,139650460254334),(1595,4685981958111478079561),(1597,128656551936028),(1599,8560190070743765426328),(1601,10403119255),(1604,69826572492892),(1608,62129320009764),(1609,16711024726),(1610,1031437027764445348),(1612,1080963427713982576),(1615,125907571744937),(1616,69826572509246),(1617,4686022496006085288023),(1619,12081004603),(1620,855786745887121560),(1621,8560118009301034123397),(1622,127558718095469),(1625,815240603197677592),(1626,684603773108674584),(1628,8412530538214551486492),(1636,508963389520060457),(1637,508963389520125997),(1639,60452932380617276169920564),(1640,38387564173822682861215776),(1641,810737003905851444),(1642,842274297670394025),(1643,102816686727334),(1644,756674562896945192),(1645,67077793423452),(1646,50779570405772536815624232),(1648,508967237810774061),(1649,72542928685224993131077684),(1650,74961518225767689847283832),(1651,74958086829595815662329929),(1654,62127776047145),(1655,21103786568222931218296436754846187526),(1657,454917443333562373),(1658,900782054391349315),(1659,4685972942665214844950),(1660,828761848581136517),(1664,136355146989688),(1665,128656552181818),(1666,128656552067116),(1667,486445391383207977),(1668,119988322805682997972582406),(1669,436900846807425041),(1670,21103786607843360405955800021114101766),(1672,99517413482653),(1674,990878239617589381),(1678,1085496718383685796),(1679,3726467505962992566307),(1680,102266795638837),(1681,15772115119),(1682,69825565515829),(1683,69827176415279),(1685,7379517314305567694857),(1688,129205166956698),(1689,12550856874),(1690,67077122334770),(1691,12282405017),(1692,12282405021),(1694,16175112393),(1702,29319845722903629657219089),(1703,14832099436),(1706,8449581673792694198408),(1708,572019281996005414),(1710,125906229297192),(1713,4161200135),(1715,12148121733),(1717,653654103178505948025053118473),(1718,544755279365331172319833596052),(1719,828761847170957352),(1720,572013781484757033),(1721,495452590638030889),(1723,15301369892),(1725,7527113816783312306220),(1728,6899870508621260685452),(1731,72542928694232192385818678),(1732,1630311),(1737,55531578957860),(1738,69825498669118),(1740,2760969),(1742,495452590436769839),(1743,56523960545025250742829084),(1747,1062977070777671843),(1749,6913015815),(1750,7382818883),(1751,1080989816798355568),(1752,1116992225001382008),(1755,67076786446355),(1756,101167216820264),(1758,15052975561944064507934),(1759,328789163828887577),(1761,7248584771),(1762,774649375430483991),(1764,1067479017849200692),(1765,3246771087006041800723),(1766,118779397026608461018873860),(1769,564567156213797136540489695380),(1771,1031445275443667077),(1773,132506722279588),(1775,1080963427244089456),(1776,815240603466113052),(1778,990887036516016261),(1779,752170964343382117),(1780,396364600662482969),(1781,62129588461638),(1783,1085496168627871949),(1784,1116992224263053432),(1788,26598175997108993214586902),(1790,586845542563540610300838510725),(1792,508962286250303526),(1795,102266795630643),(1796,59380406648868),(1797,125907236135076),(1799,1116958684795838489),(1800,129758077427876),(1801,1058473471150235812),(1805,436887651258654745),(1808,427876053152079903),(1809,855785096552423587),(1811,100617461006376),(1813,4685981958108659130390),(1816,34156250072246625629446180),(1817,4685909892270431592473),(1818,810738653106208917),(1819,129205368479907),(1829,7181475932),(1834,77077802506344009185148950),(1837,1031445275443699845),(1840,508946892819054609),(1841,508963387439702057),(1843,1026875694313054231),(1844,84023517550922875531362322),(1847,62129185767492),(1852,3246874671996763054100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2443309 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34142d88a191085 0x212c221812b0a96 0x16ce282851f0a46 0x211c2b383ef14a1) (w 0x2144027885d078a 0x159e11e80b7108a 0x152c68285b10b66 0x147c42584430256)) (q (w 0x16ce0ea85050a46 0x104c2a580d30049 0x2a941ea8189030a 0x210a012c0b7108a) (w 0x2dc563802506b2 0x16cc0a9811902b2 0x16c2012c1d5020e 0x1424195884b0886))) (q (q (w 0x9411e814b10a2 0x34e2a58d050a92 0x1f342f184391ca9 0x28e41ea824704a6) (w 0x1424027885d154a 0x52e11e80b7108a 0x34c0a8811910a2 0x7542a4854b1a0a)) (q (w 0xe8441285b3020e 0x9601283991086 0x63a069c0b71871 0x34c0a88071012e) (w 0x13d442584250856 0x41c0ea80250256 0x2fc46f40258b66 0x76c20983d507da)))) (q (q (q (w 0x2a1456f85070612 0x212401287e90752 0x211c19d834b0d36 0x8f405b8845078a) (w 0x4ba069c277109e 0xd746b680ed07aa 0x44c2a484f5084a 0x4ae42181db0a36)) (q (w 0x8a45e38551121d 0x4941a18b5d1086 0x1124097c0b7108a 0x943f4850510a2) (w 0xcae421892d0a36 0xcac42383c11259 0x146c42880b910ba 0x211411e80251086))) (q (q (w 0x1384237432b816e 0x1ec44b280bd0052 0x21640b281f50576 0x341458483b9076e) (w 0x21541e185350a96 0x7ec076891907aa 0xa64218113125a 0x4ac3f48909025d)) (q (w 0x211c224823d004a 0x97a014c8510052 0x2dc42283b707aa 0x13d44b281f509e2) (w 0x3b601287e910a2 0x27a2097c2210601 0x139470485970922 0x4bc42a86251656))))) (q (q (q (q (w 0x217215dc1fb0f5e 0x3b428d80b90722 0xf14423825f07aa 0x2dc422823d0fd2) (w 0x52c15d882481db 0x3b42a4854b1a0a 0x49428881c710b2 0x2dc422823d0fd2)) (q (w 0x3c407d80f510a2 0xcac01440ed8fd2 0x2722076c02501da 0x51a0a5c10d073a) (w 0xaee2108021003a 0x4840cc855b0349 0xf066b582888603 0x1cd43718c510555))) (q (q (w 0x2a8c0cf87010dd2 0x2eaa155c33b1472 0x1b8c0d3446f8c16 0x139629584f4834f) (w 0xe6408680710ef9 0x210c014892c89e3 0x141e5e288ca8053 0x8041b682570165)) (q (w 0x299c3718bbd05ea 0x2ba4587843d0ece 0xdb2059c2531ae6 0x28821b1cbb906c6) (w 0x6fc50445518a82 0x6ec1f183008b63 0x16ce2b6867e8603 0xaaa2e3c7bd0faa)))) (q (q (q (w 0x29bc18e8019062e 0x284471588248b97 0x49431288551246 0x211442888cd0fd2) (w 0x29e424b85d1816e 0x201c1e788430a6a 0x26ba156c2ad0a92 0xa84519885501e2)) (q (w 0x97c09283e307c2 0x201c42c80250fd2 0x21243d783cf038e 0x1b5442e851b10a2) (w 0xa8605b8845055a 0x1744156c1f314f1 0x23343f48125092e 0xa84421812b100e))) (q (q (w 0x217442880b7108a 0x233414b412b8daa 0x14443f48025100e 0x4ae428823d0256) (w 0x73a14bc12f12c5 0x20945f085fd01da 0x943f48125052e 0x214442183cf100e)) (q (w 0x27a2076c0b7108a 0x3d470485970a7a 0x2a7c0a141cf869e 0x22c0e788f50282) (w 0x3b442a86670c4a 0x97c0928a3905e2 0x201c42c80250fd2 0x329c19d83cf038e)))))) (q (q (q (q (q (w 0x211402787af1086 0x4ac4288509016e 0xcac01440ed847a 0x1fa45ed88070053) (w 0x2dc422812b119a 0x71e076834b10a2 0xa5e13b8229147d 0xa6076834b0051)) (q (w 0x14043b38939087d 0x23c434b8bbd05ea 0x1564479836f06da 0xf2461480f301ee) (w 0x20945e38029100e 0x23343f48125052e 0x142407681c701e2 0x1124428812b009e))) (q (q (w 0x2dc42288490f5e 0x234c5a04029847a 0x5c41ae814503f6 0x3b602e80f101ee) (w 0x1740768dc50285 0xf3c42188cd0fd2 0x2114014884b0906 0x6f2076c849016e)) (q (w 0x2dc42280ed1b8a 0x1fa4014884b0906 0x9c41e78843119a 0x3b640383cf1086) (w 0x21140768025077d 0x273c5a0412b816e 0x212c05b8845049e 0x209401287e90052)))) (q (q (q (w 0x6f60768113052e 0x235a0e3c23f01d9 0x22c33f831708de 0x2154312841d14a6) (w 0x1ebc2648459038e 0x6f40b583611092 0x943f4805d170e 0x3b40898297104a)) (q (w 0x212c24180b7108a 0x1b4c42e41c78052 0xdac1e983db04e3 0x1ebc380812b0e1a) (w 0x212c1b080b7108a 0x943f4816b0052 0x216442181bd01da 0x4ac6e28bc68257))) (q (q (w 0x1fa402e8b87038e 0x44c14b8825004a 0x2dc422884301da 0x4ae014884b0906) (w 0x30ec0a280c70e3d 0x7ec56f8851024a 0xd840de812b125a 0x44c14b882500ba)) (q (w 0x2dc42287af1086 0x943f4848302d6 0x4ae07680291096 0x34540b28d230179) (w 0x15240ed81110312 0x9414a87e8837b 0x2114095833b01da 0x38dc3d841c7816e))))) (q (q (q (q (w 0xa541ea81c6852b 0xf144238325037a 0xa442585490256 0x16448d41bd81da) (w 0x73c17588f5028e 0x14fc529808b0cfe 0x215406986670c4a 0x3b401287e90f5e)) (q (w 0x211409583c50676 0x6f42648483016e 0x396a069c0291096 0x1a6c07c82950a56) (w 0xa44258025047a 0x4ac1e2884701da 0x9c442c40f9837a 0x1fa442a80d306ea))) (q (q (w 0x3b4014884b004a 0x2092069c1bd0256 0x179c16a81fb09da 0x1fa431b89d90b5a) (w 0x10d405b8845004a 0x3e42a58d05052a 0x4ac1e2884701da 0x71e06980291096)) (q (w 0x27cc1d484390acd 0x4ac1a5869b04ee 0x287c0da854b1a0a 0x216407680250fd2) (w 0x6f411e80b7038e 0x120c06980f90a6a 0x246a11ec0291096 0x18645298c1b18a6)))) (q (q (q (w 0x4bc4f185ad0bae 0x6ec0e1823d104a 0x10d40e38859143e 0x14d42a58d05052a) (w 0x943f487af01f2 0x4ac1e2884701da 0xa442580d3037a 0x16d40f7858a8053)) (q (w 0xbcc378869905ee 0x2fc09086a30d8a 0xfb4551836b10ba 0x163401483d507de) (w 0xcec1e2884701a6 0x1ebc01287e90256 0x9607680b7108a 0x21aa014c4cd0d09))) (q (q (w 0x144c40040b781d2 0x2dc42f40d38a2a 0x2c52076c01501d3 0x2e43fb40f98626) (w 0x4ae18a89d28173 0x552097c747125d 0x367206bc15301ae 0x14b42bc415585ea)) (q (w 0x71e2a98bf6837b 0x1d820dec1bd0af5 0x2b4c21141ef88de 0x15440b423d882a) (w 0x63214ac80b04e3 0x2a520c6c6dd072e 0xe3c35042a184ee 0x1a8c651886a85ef))))))) (q (q (q (q (q (q (w 0xc9636886d910ee 0xbde43982f71752 0x2194130832510e5 0x21ac2f486d8864b) (w 0xe943f582f710be 0x1b4443b42f7864a 0x18b401d42f785ee 0x1da437443258caa)) (q (w 0x12d469388ce8657 0xbde36b82f686c3 0x1a021b7ccd31011 0x1124671437589ba) (w 0x374c27a43bf85ee 0x75461b8107158e 0x1aec29a85411012 0x112443b86a3074a))) (q (q (w 0x21bc36b88730c4a 0x862211c6d105ee 0x108c36c443f83d6 0x18c13689688847) (w 0x41c0ac85c90cd6 0x1504326880903aa 0x110c2ab86bb0d86 0x21dc35183bf10d6)) (q (w 0x1b6431283950892 0x1b4417b86d710e6 0x3022031c86f0846 0x23f436143958a2a) (w 0x218c3d989b9072a 0x322429e853705ee 0x1fac36888770d46 0x21bc36b887300c6)))) (q (q (q (w 0x148417b40638db2 0xcbc01242f790ca 0xefe21d886a872b 0x2f9a211c62514a5) (w 0x162423c4483824a 0x125e12989391256 0x21aa0b8c1710289 0x137636888770bd2)) (q (w 0x1b4443b86a30581 0x159e308857c8a7f 0x14fa031c68900c5 0x110c1c780630d3a) (w 0x155c17b8449199e 0x217c368887710d6 0x149403144dd89ba 0x338c26e87eb074a))) (q (q (w 0xbdc22486d110ee 0x21ca031c6d90cea 0x30c2031c0630dae 0x1c02126c589049a) (w 0x21aa17bcd27096a 0x137603188750a22 0x30c00e84230479 0x1d9c22089cd08ae)) (q (w 0x14fe264876111ae 0x22a2c5c53d1701 0x209a2dac5371512 0x324311407d80fa) (w 0x17462ac8b908193 0x20a22ecc62d0d01 0x6cc05e45e19a56 0x17be11680248367))))) (q (q (q (q (w 0x17c603d8d670025 0x1a422f9c2250049 0x1eb40124337866e 0x36bc08483548beb) (w 0x60a084c39918e6 0x6540d24605878a 0x156c1f18ba30332 0x115c62184528333)) (q (w 0x1d641588b3488a7 0x2cdc731445783b2 0x156c384858715ca 0x132426784c50aae) (w 0x17445e7455b8caa 0x1aac50085bb0ec2 0x1b2436182510d26 0x13140e3855b1ab2))) (q (q (w 0x156e32a84c9099e 0x8b62f6822d1075 0xbae34282eb0cfd 0x110a2ddc63f0049) (w 0x17b6134893f0f02 0x92303c4d70049 0x17c43f546099336 0x17c601287ef0fca)) (q (w 0x18643168b790b59 0x283c54387de8c17 0x7de64181f68c2b 0x279a311c629159d) (w 0x13e43fb463582aa 0x13e6129892b0b82 0x150411fc23f0fc9 0x16b430c8c1a8c6f)))) (q (q (q (w 0x246465982270c6e 0x1fdc48987f30852 0x35cc3fd87a30fe2 0x1dfa27cc4f91272) (w 0x32c17484d10de2 0x306c33f86810916 0x1d42f287ff0c16 0x1e8c224851b0852)) (q (w 0x32c65a87f28197 0x17040cf843909f2 0x24e434b89f106da 0x94c13b8d730ff6) (w 0x1d62f280748197 0x18fc03d8a490f49 0xf3c3f780250fca 0x13e63f58281079a))) (q (q (w 0xc7600c831d0e15 0x1e9420982d31491 0xf143f7845700f6 0x298401283cf0fca) (w 0x29941ea84f90ffe 0x1a6c13b83a904a6 0x32e06587eb06be 0x32e0658d730ff5)) (q (w 0x644b982e908f1 0x2f4209bc139026e 0x24aa09ccdbf168e 0x2b8a169cd731cce) (w 0x1dac37186f10032 0x94c16944f98ece 0xc3c19542d38196 0x10c09c843d0242)))))) (q (q (q (q (q (w 0x24e42e0892b0b12 0x94c5b68b0f1b5a 0x235c29d86ba8657 0x8c22c84c30cfa) (w 0x51c187871f092e 0x1746df84ed026e 0x1a4c2c485870a32 0x2db4195803f0242)) (q (w 0x24ac6d68939122a 0x2a43a1413784a6 0x1c8c1a7821a8657 0x31c50280190dbe) (w 0x13b4566832b0c17 0xba4090803f04a6 0x14400c8b8a8c6f 0x1d9c3b586e30de2))) (q (q (w 0xba40908637087a 0x18de129803f0272 0x10a403a84d716a5 0x9449a8429192a) (w 0x1b8c542820909ba 0x10f4143876703f6 0x18dc2828519027a 0x245401f85890872)) (q (w 0x24ac6d689390b82 0x16341298277161e 0x1d6065813705a6 0x4de12981251255) (w 0x182c0538023092d 0x174169858d0c6e 0x13e421e8acd09da 0x162448a813905d2)))) (q (q (q (w 0x2c3c01f81211272 0x4dc03a85170b82 0x94c49580cb1b5a 0x111c0fd8b3280eb) (w 0x233443740a791aa 0x10f433988d68197 0xf9c0e2804f038e 0x1d5c06583c5079e)) (q (w 0x4d437887050ed6 0xfc2e08dad00ea 0x2454129892b033e 0x4de6b989390b0e) (w 0x23dc2918bed1179 0x206c08386d302a2 0xa2402680cb079e 0xf84174886911f6))) (q (q (w 0x292c2fc40cb85ca 0x41c3d0808d04e6 0x213c44e881b00f6 0x271443783c5079e) (w 0x4dc05f825703f6 0x46403a82770196 0x35cc48a82531256 0x226415881b28197)) (q (w 0x12e40278c110a9e 0x1d40ea89290da6 0xf54129892b0232 0xcbc16e83c5122a) (w 0x1ea209bc0cb0c7e 0x4dc53b82b31492 0x18fc1e7832f05ba 0x2dc43b41378196))))) (q (q (q (q (w 0x4dc03a89c50da6 0xba41954137804a 0x4da09cc28304ae 0xfc33a813903f6) (w 0x2454129892b033e 0x60c5248a9c826f 0xeac4e288730c26 0x207c0538872827b)) (q (w 0x4f445083c9078a 0x4f601283d504a6 0x12c40ae85370a65 0xf142c583cf09f6) (w 0x1b8c38e87131cd2 0x36b403a81351a12 0x24ac0cf803f0b82 0x1a4c34b891504a6))) (q (q (w 0x57610689390b12 0x133c3b586f90781 0x6ce5f68683087a 0x162c41b81c714c5) (w 0x57409481b3078a 0x17046d68075026a 0x94c495819f007e 0x24e42c38693122a)) (q (w 0x584656867e82bb 0x1dac21e84490992 0x6cc17483170de2 0x7120d9c2770d36) (w 0x9ce2ba857902e6 0x9cc33e808b095d 0x2d92139c2e9062e 0x9cc1418b4702ba)))) (q (q (q (w 0x4f40d9812909f6 0x35cc6d68075026a 0x24ac0cf803f0b82 0x161c2c4891504a6) (w 0x4de09b80cb1272 0x67c01f84fb04e5 0x3944c58968827b 0x29ac38b813d1cd2)) (q (w 0x89411c82830272 0x9409b81fb046e 0x17046d68075026a 0x94c495819f007e) (w 0x24e42c38697122a 0x81c43540cb8196 0x7ec03a89c50196 0x1bd4620805e826f))) (q (q (w 0x244c09484fb0dc6 0x1d409a8209026e 0x24ac01f85c11b5a 0x32c15f89390b12) (w 0xf1c478413784a6 0x32c495819f007e 0x4dc14182e904ae 0x126209ec91504a6)) (q (w 0x1ddc56b844d0a7a 0x13c0e386c3087a 0xb1c378876b027a 0xa0c12b82e90592) (w 0x36b406582bf026e 0x24ac0cf803f0b82 0x161c349891504a6 0x15942bc40cb9272)))))))) (q (q (q (q (q (q (q (w 0x4f61cc8af0826f 0x7ec56281b311c9 0x22ec09e886b1316 0x67c0218d7311c2) (w 0x1c6473480e5122a 0x144c2e0843d0ed6 0x24e434b8075026a 0x94c49580cb0a12)) (q (w 0x57670580248197 0x6ce107801909e5 0x81e4358c0510c9 0x207a104c63b13c1) (w 0x23045798225879e 0x30146b988f70196 0x1b6a11bc07504a6 0x1b6c11b42578196))) (q (q (w 0x95c47242378196 0x35cc47b4237846e 0x424439425784ae 0x4f403a410980ea) (w 0xc6c103427384ae 0x94c12b810904e6 0x8dc6c480cb00ea 0x16b409e8dc88213)) (q (w 0x1b5447d413d8852 0x4f436a88c4840f 0x13ec68486c3040e 0x32c03a8c050252) (w 0x24e43498dad1ae6 0xc4c012828703f6 0x24ac0cf83170dd2 0x10c144830f122a)))) (q (q (q (w 0x4a612981090b82 0xf3c40b851f1265 0x39a4001821b12ea 0x1ba438b87250252) (w 0xc5c535830f004a 0x35cc14382890626 0x24e42c4869707aa 0x1704495819f0086)) (q (w 0x94c09a8109122a 0x3062001c0750196 0x944c5886b0732 0x113c3418ced04fe) (w 0x81e18b82928253 0x113c2688d990781 0x81c34086830c56 0x1b541cc88768437))) (q (q (w 0x13ec4c58d590826 0xf5402f843d0032 0x1dac13f830903c2 0xc3c37686f30de2) (w 0x1d409a80cb0436 0x67c10385c10086 0x6648a82531256 0x238473480e50251)) (q (w 0x29ac38b80190876 0x10c0cf80030436 0x24e42e0892b0d2e 0x4d412989151ae6) (w 0xe08480cb00ea 0x663f28125102d 0x1d7c36a89ef1005 0x17e1a1825306da))))) (q (q (q (q (w 0x208c05383c510ed 0x1d61ea875f0792 0x94c4f8805f0daa 0x379413d405f8686) (w 0x22c29e881281cb 0x105c20c85be8213 0x19e419081368253 0x1d843c4808b0cee)) (q (w 0x1aa438087050b16 0x1b4c472864f16da 0x1d7c4fc80030a2e 0x27c41ec835f16de) (w 0xd0c1b681250252 0xa22103c05f04a6 0x3060e280c1018e 0x7ec1e2892d0fd5))) (q (q (w 0x94c14380c78fca 0x15e20e2c3c9040e 0x19ec2c581371696 0x86e38287890c9e) (w 0x1aa410d83c70655 0x34c2848b18846f 0x238c37b8715046e 0x1d7c001869b0186)) (q (w 0x81c060812900be 0x2dbc4f883d90792 0x94c4fc834306be 0x31c14140c3838a) (w 0xf2412982070186 0xd0c4f7836c8187 0x94c3af80c31006 0x1e1429e81ee8187)))) (q (q (q (w 0x49409b857b037a 0x30c1298074818f 0x21aa03ac34313e2 0x27c41ea80a7078a) (w 0x205c09bc2530686 0x2fac14341bd8a12 0x244c4088957009a 0x20241cc810d102e)) (q (w 0x4641af8b6f078a 0x94c094834306da 0xc5c10d41c5837a 0xf1435486d310e6) (w 0x1d7c4d8804d0512 0x4d406081290232 0x27e41af8b6f07b2 0x27c41ea80a703aa))) (q (q (w 0x7be129834306da 0x7bc4928913026d 0x2dbc00181c5014e 0xd0c4f883d506be) (w 0xf240de82530252 0x17e02f80c300ea 0x2a7203ac4dd0fd5 0x2fe406b40a78c8e)) (q (w 0x4cc0568a748187 0x1aac5c140d7958e 0x6f632a8002826f 0x220a0e2c2db0049) (w 0x6cc51641ef8a12 0x6ce19d89ed04a6 0x2a8a103c1a31c41 0x9210dc2f305ea)))))) (q (q (q (q (q (w 0x326451f42378562 0x2a7212bc5a11bbe 0x11a4439427392f2 0x1ec3e48a9c84f7) (w 0x2282149c3ab0306 0x9414982b1878a 0x9ca13dc27b079a 0x92139c39d19f2)) (q (w 0x131c40f4293934a 0x9ec11242c784f6 0x95e12b82c6844b 0x896112827310e5) (w 0x227a139c05d057d 0x15c5ab427b87d2 0xb1e1968024857f 0x9211cc2390049))) (q (q (w 0x88c0124235846a 0x8ae11580248447 0x92169c6410049 0xb8c01242db8c72) (w 0xb7616e802485c7 0x92172c6430049 0x24c01240918122 0xb7e16f80248127)) (q (w 0x90204bc2c3012d 0xc9c01242418586 0xace15980248637 0x92046c08d0049) (w 0x18ec01242d785ae 0xad615a80248643 0x9215bc2b70049 0xabc01242d185a2)))) (q (q (q (w 0x2160428024855f 0x92043c0870049 0x267401243279346 0xcbe4dd8024865b) (w 0x921cec9bf0049 0x12f401243c194f6 0x111e540802487b3 0x921dac3b50049)) (q (w 0x1a3c012431f863e 0x11a65608024889f 0x9224bca3b0049 0x30bc01244998e52) (w 0x12f64fd80248963 0x92263ca8b0049 0x37401244d1950e 0x135e4c2802481bb))) (q (q (w 0x92279c7f50049 0xbf401244f99a22 0x10ce219802485fb 0x9203dc07b0049) (w 0x36c401244fb8fa6 0x15962d480248a67 0x922d0ce130049 0x1b9401245a99b02)) (q (w 0x2ee05d80248bf3 0x92305c98d0049 0x2ac012461393b6 0x18de6f280248157) (w 0x9231cc75d0049 0x3c012463b8f1e 0x116e22d8024801f 0x9231fc9170049))))) (q (q (q (q (w 0x1f0c0124641928a 0x12ce25980248c87 0x92194c3290049 0x359c012464b9426) (w 0x19e652480248ce7 0x92170c2e10049 0x12dc012467b9326 0xb60168024896f)) (q (w 0x92161c2c30721 0x26401243919b92 0x19f667280248133 0x9222bc4570049) (w 0x1854012422d845a 0x82610480248c2b 0x9209ec13d0049 0x8d41ae402581ca))) (q (q (w 0x4a072c32d0026 0x228a345c6730c96 0x264146468d8792 0x4c3ef88a8851b) (w 0x1a760868cb28d1f 0x4a352c4f90519 0x6fc49d432d865a 0x1aae04c8c168d4f)) (q (w 0x3472356c1c311b5 0xad430b46af8bce 0x1afe12b883c856b 0x18a362c39f00c5) (w 0x1b2e1e283c70d56 0xcec02446df9146 0x1ba634d8a5a8dcb 0xd5a376c3c10909)))) (q (q (q (w 0x88c3cf46f38132 0x223c59c8b4d022a 0xaec224852a8deb 0x106c3b884f50ec6) (w 0x22c08985350a7a 0x208c35d8ba50b3a 0x22dc09a83d1086e 0x210410589070a2e)) (q (w 0x21dc36b86db16ce 0x22a37bc6310972 0x89c3cf42c98592 0x208c087c92d021e) (w 0x1bdc47d83d10df3 0x2b6a37bc4b910ee 0x392059c0b304a6 0x21dc0a086ff81e2))) (q (q (w 0x23a409286f48e0f 0x1b6c28b86f70e0e 0x12e436b890710ee 0xcd41c5837c8deb) (w 0x1bde25c887686fb 0x572383c84116ce 0x14d4012415d8be6 0x223c4fc86f10b1e)) (q (w 0x1aa445b87e11a72 0x347a012c4b7114a 0x93c14142498492 0x2e2469c830b111e) (w 0x2e942ce8e090922 0x21dc012820b0c62 0x3bc47940258972 0xa2c141813b027e))))))) (q (q (q (q (q (q (w 0x1e7a09dc1c30376 0x4ec0fd82e3011a 0x1c045b18a670762 0x223c4fc83430656) (w 0x22dc3f08d3909f2 0x12dc45281c30376 0x18c41ca81bf1046 0x6d4012808b0c32)) (q (w 0x208c33a84b910ee 0x1bd40dd81c3037e 0x23ea012c7070db6 0x6fc4118025021e) (w 0x1b6c37a84b910ee 0x1f42087c6d3004b 0x237a09dc04315d2 0x4fe406880f0686))) (q (q (w 0x63a145cd0b0655 0x18c435d43b18126 0x2641ca82e2896f 0x202435d8625103e) (w 0x14d425b84a5094e 0x154c69389e68deb 0xcfc12447079b2a 0x1c1c3b8891d1026)) (q (w 0x83c3d3880f008e 0xdfe107837e8493 0xd7c36982490971 0x66447981388493) (w 0x124372810f11be 0x7d412180170492 0xa947258d4d05c6 0xe5441084470a2e)))) (q (q (q (w 0xf141bf881f0dae 0x1bd41a5820f18da 0x121c3d3880f096e 0x151c25284a70a6a) (w 0x204200bc2770b1a 0x307440f410f84c2 0x192c53b41398dae 0x7d608587a9079a)) (q (w 0xf6409c826f10d1 0xf3453b880b01c2 0x2e6c1ec4139879e 0x8dc1f581668493) (w 0x59e1e68869039a 0xf3c16d82d318f5 0x2abc17b41cd879a 0xcfc28b80470ec2))) (q (q (w 0x95433043eb8ee2 0x1b8c4f387990556 0xbd417b84b50152 0xfac6ca8553038e) (w 0xd42054c517008e 0x2a41a080f50b22 0x1e9c40783c5079a 0x187c35a86b90c4a)) (q (w 0xcaa155c3cf0c5e 0x132c5a08adf05ce 0x6d429b82ce87d7 0x59c3f242cf879e) (w 0x59e1e78a77059e 0x1a2402285670cd1 0x1b4417c8822859f 0x98436b881f102e))))) (q (q (q (q (w 0x110c2ef82c0888f 0x205c3518c770aae 0x1b5c40f84471022 0x111e36888228583) (w 0x1ea2160c6d90582 0xe8c16044a78566 0x1f942f488168583 0x208c1c7880b0db2)) (q (w 0x313c44086ba896f 0x1b4425b44b986a2 0x159e2218856896f 0x1aca25bc3a5096d) (w 0x1b5c36884ef09d2 0x13a62e984b70d12 0xb0405286d70069 0xd636886d909d2))) (q (q (w 0x1b5c4b388bf0db1 0x1b444118035096e 0x3074402403589d2 0x207c01a881b0582) (w 0xdcc40840a58dae 0x12dc3d386d904c2 0xd440d80a5154e 0x1b5c40f82c1100a)) (q (w 0x35c06144e98fca 0x319c644853509ea 0x208c53b81f50d36 0x12dc36b881f0582) (w 0x30e01a881b09d2 0x12dc06185291679 0x4e2052c4e9014a 0x201427480a506be)))) (q (q (q (w 0x1b4401a881b0582 0x1b5c5f4881e806b 0xd403186ab0416 0x12dc08782c1100a) (w 0x2941cf87e4814b 0x2014664803500c6 0xd403186ab0582 0x2012052c6d7103e)) (q (w 0x1aac31682c101f2 0x1b5c40f803500c6 0x2bd434440c3888e 0x29440d80c30ba6) (w 0xd625b803500c6 0x189c490889711ad 0x270c18b827d0c36 0x156c0e382510d06))) (q (q (w 0x2752052c655152e 0x235a061c0031c62 0x9c441040f98376 0x1ac4558410f806a) (w 0x7c417685ca8273 0xcec2c2824b1546 0x9c441141f1841e 0x9460f083d883eb)) (q (w 0x9c62fb82370bfd 0x202a116c31b0459 0x434072427d83ea 0xe7e2dd86cc8583) (w 0x8ee113823b0f51 0x111e172832118f5 0x12de264851308b1 0x13c2274cb790c81)))))) (q (q (q (q (q (w 0x644fa44f1815e 0x2b145a688111016 0x20840788de1044e 0x1f945088805006a) (w 0x8ec1ae4019919a 0x661e688090032 0x91c12985cf0b89 0x7f432785fc8477)) (q (w 0x8ec1418b0f03f6 0x1934189880f0f4e 0xe0c6398de083fb 0x20440fe880b1672) (w 0x22c3408a53098a 0x207c316831319da 0x233440287e50032 0x661e688091422))) (q (q (w 0x5743d484470cf1 0x8ee00c842903fb 0x6411c85f30f51 0x14a60d081448507) (w 0xb722adc6790f51 0x16161598b35058e 0x29dc14180190ab6 0x20241cb80fc8ab7)) (q (w 0x164600c880514ee 0x17420d84b7103d 0x17c3f285ad0c72 0x2df407e880b0732) (w 0x20842c8855b1012 0x8ec4088019006a 0x64223880d0506 0xb841728c7a8477)))) (q (q (q (w 0xb8614180190476 0x156c4048de106b9 0xa0c00c82e10b0a 0x20ca00cc6d50476) (w 0x29dc1e681fd0c96 0x2d3440541fd9012 0x7f440b893700aa 0x6441180351042)) (q (w 0x156087880a8033 0x43e20d8aef09bd 0x2aa20fec23715ed 0xa8211dc51f0742) (w 0xe0c07e4283872e 0x3f41c182948543 0xf1440483c705c3 0x1b4c41180351042))) (q (q (w 0x208436981f4888f 0xcc12044df806a 0xe0c5a68b391c46 0xa0c26f880b07d2) (w 0x203400c83cd1012 0x9061508033888e 0x6440d801718f5 0xf0436988230d46)) (q (w 0xcc223880d07d2 0x12ac29584da802f 0x240463d82d7179a 0x1ea44b2802f0786) (w 0xf0401a8e3509a2 0xcc223880d07d2 0xb8a017c38d0482 0x31ec3d482d30122))))) (q (q (q (q (w 0xfa41e0839509a2 0xbc0198447101a 0x9dc1c687e5002e 0xaac0b381ce802f) (w 0x1f9402885170282 0x4640da8869050e 0x26a4209824704de 0x1e9c00b86db19ae)) (q (w 0xcc1ca86d31046 0x20341f480351042 0x904404820f088e 0x9ea017c0191036) (w 0x111c406802f002e 0xd4410829504ee 0xa5200bc6d31046 0x208c223880d07d2))) (q (q (w 0xbe01a88210da6 0x73417182910d21 0x79429880d101be 0x180c66b81a904ca) (w 0x2e3c1c580150782 0xbc26f880b0db6 0x5c40282831012 0xe543698447101a)) (q (w 0xba455140178066 0xbe10d868105ce 0x1e9c0ab864d05fd 0x6440d862504ee) (w 0x23d2019c017103e 0x22c0178033039e 0x1544118625079a 0x208440d87a70a2e)))) (q (q (q (w 0x5c40f8019006a 0x1b540fa40339016 0x202c01980351042 0x1561f181568067) (w 0xc6c1328037045d 0x2e3c1c58ccb06f2 0x203440d80350066 0x5c40f8019031a)) (q (w 0xde328853e8067 0x2460c683b91019 0x3461f783e904f9 0x208406880330121) (w 0xce0c6880d006a 0x199c10b869708e9 0x207c00c881b0066 0x46411d4033802e))) (q (q (w 0xfb42058aa50ad6 0x15aa048c3d507de 0x11a40f0886903fa 0x5440583cd0122) (w 0x63440680330fca 0x267a019c017006a 0x147c291856b0886 0x2c2420d853509ea)) (q (w 0x207c55380c31656 0x206c51680f1002e 0x208401988050032 0xd2c36e4091806a) (w 0xc7412380908187 0x2a9c58f80c303e2 0x207c40787a7026a 0x6440d8a2d002e))))))))) (q (q (q (q (q (q (q (q (w 0x208a048c033100a 0xdfc5ca86d5013e 0x2cac58481f10922 0x1f946368a850dba) (w 0x203c3d38a2d0122 0x2a9c58f88050696 0x206c00b881f0066 0xc3c12e40918032)) (q (w 0x2e543968b4115be 0xf6204fcc6d0dc6 0x8404f87e50f8e 0x124434b84b906a2) (w 0x2d3c2cb83e90d6e 0x18945958a771612 0x207c40787a7183a 0x2a9c402881b002e))) (q (q (w 0x24440580190066 0x25045804033879a 0x1d1c123880b0706 0x1e9c14188051c02) (w 0x5c40f80331012 0x208417080191036 0xd60198809006a 0x2d6c1238e0101f9)) (q (w 0x207c00c881b0706 0x208c0198809002e 0x238c09f4091806a 0x1b9c3a483d30756) (w 0x203c5878adb16da 0xe643f28625169e 0x244405812f01fa 0x6440d8017103e)))) (q (q (q (w 0x27e01988090f4e 0x2d7435d81390211 0x93c31286a90686 0x3f41cc87e5013e) (w 0x207c048880b025e 0x1e9c00c881b002e 0x129a04fc0331012 0x27c4068af70ce6)) (q (w 0x4bc01a88231012 0x5c40f80911016 0xcc3d380191036 0x5c40f862511fe) (w 0x202200bc0191036 0x1b5200cc0330506 0x201401a8823002e 0xe6441340178032))) (q (q (w 0x1cec12e40198742 0x38045ce8ba5169e 0x275434086290416 0xce10586290626) (w 0x5a01ac3d10d55 0x1a2c63a40918d4a 0x5a04fc28d09f2 0x4bc48240c383b6)) (q (w 0xcc5b388410fc2 0x23344018025120a 0x23ec04f8b671082 0xce0898016804b) (w 0x1a2a012c6f90049 0x5ac63a802507a2 0xad40094025804a 0xc4c3168a52813f))))) (q (q (q (q (w 0x9601286f681a3 0x37e13582af03f1 0x5a07ec549002d 0x2dcc51c410980f6) (w 0x4be0ff824b1316 0x4fe0e18c45028d 0x5a0b3cc4508ed 0x150427a818d820e)) (q (w 0x128c04b41a98a6a 0x1a40d881870176 0x1f3c62b8133158e 0x5c08381d5186e) (w 0xe9429a85410352 0x41c02d4069802a 0xf1400b88a30176 0x18b43558063079e))) (q (q (w 0x1a6c112806914f2 0x27da02dc6d7004a 0x1a60c4818f0c16 0x1aac05dc6e900c5) (w 0x73603d80128363 0x184c4fb41b18362 0x6c40468485030a 0x75461b80690a96)) (q (w 0xe943168619020e 0x1aac03183cf002e 0x29e401240698c5a 0x61c34f89f68363) (w 0x2b406c80cf0266 0xac4a3846300f2 0x41c0ea8c3702b2 0x150400b402b874a)))) (q (q (q (w 0x36629a81a90056 0xae083802b09e9 0x16c06c80690361 0x87c1e6844e80d3) (w 0x2d4c15b831e81b3 0x754015854b0826 0xe941e683cf002e 0x1b7c02d86c50dae)) (q (w 0x1a6c03489e507aa 0x55a015c6d90dae 0xaa02dc1550346 0x3374417402b8a4a) (w 0x41e05f83ec80d3 0x3022099c1d7002d 0x17220c3c207032a 0x10a40ae419588ba))) (q (q (w 0x75e28688348363 0x1aaa0f2c4f10cd5 0x7c634d88a3078e 0xd5c08a81ad0f39) (w 0xe6c0f883591432 0xfbc161835c835b 0x5c08983c71056 0x2ac1d8411387a2)) (q (w 0x1d646cf8b230f3a 0xacc15b897702d6 0x25c2055caf7046e 0x1f7c1ae8839155a) (w 0x5c2a086d30c2a 0x2bdc1f782b30156 0x3941e480328157 0x44c055882b03e3)))))) (q (q (q (q (q (w 0x20a40b688348157 0xfb41dd41138706 0x7d6265836882db 0xd2c05581130049) (w 0x1afa055c1ad107e 0x6b641f81138dae 0xf3c415868b104d 0x16a20fec3c907a2)) (q (w 0x55436441ff8456 0x99c693865f0d26 0x1b04532415596de 0x32e0cc80cb02aa) (w 0x5561d083230825 0x165a0ccc06310e9 0x4c2103c5830c42 0x4c61bc837b04de))) (q (q (w 0x76c03d86370f2d 0xf141e680171126 0x4d449a41db879e 0x14241e68250843f) (w 0x123c10f87f31176 0xf042188484844b 0xf3c00b807b0f2e 0x22ea03dc3c51126)) (q (w 0xf545528a4509ee 0x89443e850500f6 0x219203dc865079a 0x263c3354225879a) (w 0x13c470422f871a 0x148c0f2423b910e 0x906270833683cb 0x228a12ec2fb0c2d)))) (q (q (q (w 0x99e00b83c50cfa 0xc8433c426b879e 0xa0e24c85fc84fb 0xf1413584571145) (w 0x1a9a135c0170332 0xf340cc428d8a82 0xa5669c80168523 0x25320c7c18f002d)) (q (w 0xa86006859d163e 0xaa155c6510bb1 0x104143402b8da2 0xcf45964287807a) (w 0x17bc2d342af8d52 0xb0e15b8616856b 0xb5e3278657095d 0xca4042822b05c5))) (q (q (w 0x28e43db40ad815a 0x37ba170c03f0082 0x1b5c45942e98902 0x1b5c3ff42ff916a) (w 0xcc4012431d9002 0x5c08881cc863f 0x14440928362839b 0x35606a84a08647)) (q (w 0x14ca104c5bb0411 0x179421343298d56 0xcde36b89de8663 0x37a19ec01518fd) (w 0x146450240df8be6 0xda61ca84fc86c7 0xb3a1bdc01d15a1 0x105456a42cf8ba6))))) (q (q (q (q (w 0x109e2f985848763 0x3732218c51711e9 0x143452f44479ac6 0x11762c088b088af) (w 0x28ca0f1c51d03c5 0x11c17b4463961a 0x120610784b885ef 0x92248c6d10049)) (q (w 0xff401244a18da6 0xfd61fa802487fb 0x921f7c3ef0049 0xfdc01244038806) (w 0xfe61fc802487ef 0x92200c4010049 0x178c01243ff87fe 0x129e36a80248947))) (q (q (w 0x15a2012c6cf0049 0x1af433844ab8d7a 0x12e635e8530895f 0x5a26dc6bd0ad5) (w 0x59400b417b82f6 0x6060c0801682cb 0x5a0bfc17f002d 0x152c00b417d82fa)) (q (w 0x23e047801689bf 0x5a049c093002d 0x41400b40898112 0x7560ea8016820b) (w 0x5a0e9c1d3002d 0x5e400b41d983b2 0x446088801682f3 0x5a081c103002d)))) (q (q (q (w 0x23400b40838106 0x21e0438016811b 0x5a0e5c1cb002d 0x62400b41c98392) (w 0x62e0c580168313 0x25200bc185002d 0x5ac2a6409582d6 0x6166e18a2e82d7)) (q (w 0xc0c25786111b4d 0x1b5c2db857d0cda 0x67428343038ba6 0x2a945a4846289c3) (w 0x128c0a644f188f2 0x1ac081815889ef 0x3060cb80c080d7 0x19341dc8b050049))) (q (q (w 0x14c0108ae0832f 0x9211ec23d11ae 0xcc1ac44f987fa 0xca28cc3d109fb) (w 0x143c521451d87a2 0x1cd44a587608a1f 0x272c18c82550e82 0x133c3408581005e)) (q (w 0x22c1e283cd0cfe 0x13d212ac6250b16 0xad218cc18d01fa 0x4a15ac6190c5a) (w 0x6340c745258222 0xb441dd45318a6a 0x21c0c742d18316 0x62e043818a8a67))))))) (q (q (q (q (q (q (w 0x8c1ae851d0019 0xd1c635859503f6 0x18945148697068a 0x147620e88d6801b) (w 0x2f20b4c169002d 0x5321fbc3f907ee 0x98c5e0414d848e 0xc6018818e87f3)) (q (w 0x152602e8b111681 0x2aea2a5c2b70909 0x12241d8454d858a 0xc601883188913) (w 0xeda2adc69719e5 0x40c0c74569846e 0xb1c209456b811a 0xfd41c6866b03ba))) (q (q (w 0x19c26c80e283bb 0x127460682e289b3 0x1722042c085094a 0x12da12ec4a304ba) (w 0x10a424b449d80ba 0x15c431e44978bca 0x11c1b044a5897e 0x1b6c576887286c3)) (q (w 0x1b6c43944b79366 0xe4433c89688ae3 0x4f609e85f30b0b 0x2f22c8c3c910c1) (w 0x5941dc45b7810e 0xadc04682de8773 0x1e822e5c4850f42 0x15a22f1c18f011a)))) (q (q (q (w 0x10041dc43ff87fe 0x8d411187a08773 0x8d620183788447 0xd61cd803509f9) (w 0xd5a1bcc1d90179 0x2f2111c3d10446 0x13f21abca7502ca 0x19542ec42238446)) (q (w 0x118c59881408803 0xafc1f18a148807 0x7ec522832317d2 0x1dcc1ae852d11c2) (w 0xaac24583d10066 0x295455b831319da 0xe0c44388f7115e 0xe5c41c803511f2))) (q (q (w 0x12a432242ab8446 0xa4c1598e37038a 0xafc1e4889c857f 0x3941a981150f42) (w 0x103425382ab0122 0x2407f42ab8446 0x24c0c740ff800a 0x19cc3d0409389be)) (q (w 0x7c60f8889d09a2 0x23e04784df031d 0xd5c033808301c5 0x1e8404784851a46) (w 0x6542e240679972 0x38c0268b87129e 0xae424283570112 0xedc17d80671c6e))))) (q (q (q (q (w 0x227425f864d117a 0x33b401d80d10116 0x29541e88313078e 0x103c155851703e2) (w 0x23dc45787d1081a 0xd447c8383110e 0xee11183971072 0x23e411183830475)) (q (w 0x3c42014035806a 0xec01a86da80cf 0x235a01ac03b0942 0x2f1a01dc3110592) (w 0x20e46b891d023a 0x1a8c29b855306c1 0x1e0c5b480828113 0x2daa01dc5170076))) (q (q (w 0xec185824f161e 0x101c01a403b8ee2 0x23343fd40358446 0x152c6994035806a) (w 0x44432587a08107 0x4a0cac18f011f 0x63c32581f1811a 0x65604381948447)) (q (w 0x3f428f818d0061 0x8ee0b282d08063 0x420cac19507d9 0x5640c48461142e) (w 0x147c0c683190062 0x6542a2424f81fa 0x3f4061803510de 0xaae08887a0832b)))) (q (q (q (w 0x30c26882b98bc6 0x104a0cac19501fa 0x151215fc31b0716 0x65601a886f032a) (w 0x72c164c3ff0179 0xfbc37642d183b2 0xfbc26882ab0126 0xaae01a886f0a8a)) (q (w 0x72c05e83ff0a89 0xd443782ab03b2 0x6542f488e08557 0x221c01587fb0556) (w 0x137c24282b71a66 0x172a15cc1090572 0xe5424282db0c96 0xae426d808f0126))) (q (q (w 0x22f2047c2ab032a 0x136c29088e119a2 0xf0c279850511ee 0x5f40bd8179038a) (w 0x72c05e82370776 0x6d4205841103b2 0x15141558195011e 0xf02047c03510de)) (q (w 0x724164417987fa 0xf34437417d83a6 0x104a047c08f006a 0x33541ab81d90666) (w 0xb6c1698484832b 0xafc66a81d08393 0x23a0e9c38b07d2 0xd601a886f079e)))))) (q (q (q (q (q (w 0x63a047c1330061 0x4ce1dc83ff0b6e 0x662155c10912d1 0x44415542b98122) (w 0xbee221825c85a7 0xc2e1a686b70d31 0x416082839906a9 0xb2211ac2650469)) (q (w 0x193401242658772 0x1aac16088008593 0x2e4c1cd888c8583 0x110c42b835c8623) (w 0x4e446b434d8c02 0xee61e7819886a7 0x21821fec3cf10c1 0xf344134461878e))) (q (q (w 0x122e40e844e88c7 0x37c2254c3c901f9 0x285c0c544bf84c6 0x152e1e287ee8a8b) (w 0x15a644686d71115 0x239a2dbc0931a01 0x2fc13245c59926 0x5f451182648b97)) (q (w 0xaea2f1c18d0a46 0x14f42c185f795a6 0x22c704859d0b2e 0x12245f245ff8a2e) (w 0x1226045857b1c96 0xb0a099c17d0265 0x23401c417d8946 0xb0e29a81328073)))) (q (q (q (w 0x392c0e181bb0a39 0x22c28b857b17ca 0x1a1228ec4c90c4a 0x70c0dd85638ac6) (w 0x8c1d88489098a 0x145c5f28e091c96 0x164a305c6250116 0x2344b74613839e)) (q (w 0x40e081896e8c2b 0x18230bc0331221 0x2722030c3750136 0xe840ea809b831a) (w 0x19ba310c3d10c37 0x332441346278942 0x188401a86271996 0x18de25088728c4f))) (q (q (w 0x1afa313c8cd0c4d 0xfbc209463d8942 0x19a61058b028cc3 0x754330466f8c7a) (w 0xf4418488610032 0x219452983c71992 0xd433786291996 0x189e4668627094e)) (q (w 0x227a337c491107d 0x14f41bd467187de 0x1c0233ec489028a 0x2b9a223c8f1088e) (w 0x1124226852f18ba 0x2e1c04e867d009a 0x23bc22381910376 0x1654253869b121a))))) (q (q (q (q (w 0x13635f80350b02 0x2761f7838b0329 0x4ac04e804d10bd 0x218441384a10d7e) (w 0x7ec1058203042a 0x18c458183d1078e 0x1ecc43180750fd6 0x129c01a8291079a)) (q (w 0xe5c30b404d8c4e 0xc461a58310832b 0x28fa226c0ab0bf5 0x2c0c0fd844d0066) (w 0xf442538035009a 0x20fa026c0350cd2 0xd5a297c3a1074a 0xfbc0aa84130666))) (q (q (w 0x640aac3c710c2 0xde2199c82703aa 0x15cc2ff43798396 0x19fc16586279c12) (w 0xbac38042cb8c62 0x189c2c587610376 0x22c21b82070bfe 0x18221bc6310256)) (q (w 0x11e42238b8706f6 0x2d12030c685098a 0x18405182f3161e 0x8541628685098a) (w 0xf1c16584370406 0x186318812b0116 0x153c10380f91811 0x1474012853d058a)))) (q (q (q (w 0x108c33f82eb0c9a 0x27442f80610992 0x22c095886107de 0xccc03a87eb078e) (w 0x209c31888630f66 0x3e60ea815480c3 0xd4250806110e5 0x1862538291079a)) (q (w 0x184250876510e5 0x1861e6804d006a 0x182095c12510d5 0xf440ca806187a2) (w 0x80e466806082ab 0x55405583d10bf5 0x240a0aac061094e 0xea103c4a10922))) (q (q (w 0x222c5d2808b0a7a 0x6ec0198b390e6e 0x80c3ff85ff037e 0x18c40aa820b0892) (w 0x1f6445984a7006a 0x80e03082070942 0x14f45c38ba50075 0x222c02e87370a6e)) (q (w 0xcc4668b390ffe 0x80c460851307a2 0x81c25088b30fb2 0xd40aa8061094e) (w 0x200456f88c280c3 0x5543b280608407 0x5a2026c035009a 0x8d405e4061810e)))))))) (q (q (q (q (q (q (w 0xe2c15f81cb03b2 0x91c4c8415587ea 0x11a41ff886882d3 0x27a2103c3fd07de) (w 0x8d6635859716de 0x14bc3f383a31001 0xfdc0438a568667 0x26c209809309c6)) (q (w 0xdee18d81d5031a 0x9921ffc3c51055 0x23406e44c5858e 0x306c59182b70f3a) (w 0x42420681330a6a 0x128455683c51056 0x640ea818d0126 0x6602680350742))) (q (q (w 0x1bb2099c3c50a05 0x1fbc1f782d10126 0x643f58133078a 0x21c2324019809a) (w 0x26c1fb809309c6 0x7544138469031a 0x20bc1848a528137 0x20ac1f785e30826)) (q (w 0xf140ea86bf06f6 0x26e35f86250136 0xdee1f782d10825 0x1fac3f3831b0a96) (w 0xd400c84a10136 0x1faa00cc04d094e 0xf24103409b879e 0x26c02683cf104e)))) (q (q (q (w 0x128448140198032 0x59430a80168137 0x83c7044207889e 0xb0c01a809b0c4a) (w 0xf1445181090206 0x641d283cf009a 0x1244400409b8332 0x81a04dc09b0587)) (q (w 0xfbc08484130206 0x12440ea83c51146 0xb0c0cc83b9009a 0x22b40d9409b8136) (w 0x5f45a94103841e 0x228404981830367 0xd4407881030942 0x75402686e50092))) (q (q (w 0x641c6820f078a 0x198c33f42c3806a 0x108452984c9061e 0xd443ca87630042) (w 0x14f434b87610ee2 0x2c7c6bb85970116 0x18945958b09183a 0x64253820f0586)) (q (w 0x198c27542c3806a 0xf4c29189f910ca 0x1ddc3ca874f0352 0x324429e841b0ec2) (w 0x218c7048b2b163e 0x21921d2c6250116 0x1bac20e89690072 0xf4c0c681090e96))))) (q (q (q (q (w 0x2d44354841b10c2 0x22c4318e4b0d76 0x2dc407740398c4a 0xdd408082a914c6) (w 0x1ddc3ca870f0e7a 0x2e644f487610ee2 0x92080cb4f0b2a 0x219458284c914e2)) (q (w 0x40420d81a90a46 0x2184354834313f2 0xfdc0c4815b0556 0x14c4043808d031a) (w 0x84401c85350a7a 0x189404583a503f6 0x218c42f84a110e6 0x1340ea82c30f66))) (q (q (w 0xd400c84a7071a 0x67c41b894e804b 0x40612989f106da 0x5aa085c10b12d1) (w 0x148c1d884f5090e 0x298a0b5c41b0892 0x294c504841d0372 0x5ae085816b10ca)) (q (w 0x2c245a8808b0422 0x218c25088730c4a 0xfbc26883cf0f66 0x15041e48e4b07fa) (w 0x26c253804d004a 0x63a012c019006a 0x76400980850a06 0x99437682c7010e)))) (q (q (q (w 0xfd41e287ef0212 0x943f583a9079e 0x26c34d8277009a 0x24c0d940258032) (w 0x1240c681830206 0x12840ea88a107b2 0x294c1fb89fe810b 0x840c783b1010e)) (q (w 0x14f434b835101e2 0x2c7c04585970a6a 0x2143128b091656 0x8610783c503aa) (w 0x1fbc042c4c506f5 0x861e783c50042 0x21cc58481fb0071 0x148c03c40398942))) (q (q (w 0x113c0d58153029e 0x6341fb81890826 0x14d42988087011a 0x122c209407983aa) (w 0x9dc03c8038829f 0x6ae1e483fc8073 0x22c725816b16a1 0x84431288630f66)) (q (w 0xfbc26885411612 0x21cc01c83c910c2 0x9401087eb0942 0x129c01a80190136) (w 0xfbc52d4019809a 0x961c781488043 0x25bc6808dfd0159 0x9941db8087056e)))))) (q (q (q (q (q (w 0x134084831b0746 0xf1445182d10cde 0x20fa010c04d0042 0xb4420984910636) (w 0x841e288a307de 0x4440494021809a 0x34040ec896f0073 0x4241d4817904ca)) (q (w 0x1341e288a30922 0x640108277026a 0x26e088896e8043 0xdec0848411040e) (w 0x8424883c51146 0xe2c1704021809a 0x99445040ad8f56 0x2a720b5c2c7072a))) (q (q (w 0x4240bc8b530072 0xf1420784a11142 0x4d431e82770752 0x11e422341b38d36) (w 0x31140638144840f 0x55c10381c3099e 0x81c1a78430840f 0xbc3338613040a)) (q (w 0x370c1e288791c0e 0xaa628b86250116 0x13401a84a704ca 0xdb607d86128587) (w 0xe96312808b0b26 0x191424f80650025 0x21c17181c5056e 0xc6c15481090586)))) (q (q (q (w 0x19d434d81350752 0x6cc05683a503f6 0x129c00c8021009a 0xe43ce4065806a) (w 0x20ac08481791646 0x1341e280650716 0x1960bd83ba8073 0xea415485a9046e)) (q (w 0xe940fd869b026a 0xe2c168882a8587 0x76420280bd0586 0xf1405680390396) (w 0x13400c80210366 0x2d0201cc4a7006a 0x3ec29e83b10082 0x17345848b1f074a))) (q (q (w 0x22c01c820f189e 0xd402681b30c4a 0xe625380190042 0x64410d833b040d) (w 0xc6c22786811052 0x8141bd82e10612 0xb8415483a5042e 0x1afc3128dc3078a)) (q (w 0xb207dc5170942 0x7ec05e88dd1172 0xe940da81cb03b2 0x145c41587bb057e) (w 0x3ec1fa8ca9078a 0x3ee25081350d7e 0x1284450816b06f5 0x44f983b082d7))))) (q (q (q (q (w 0xe94045853d0086 0x18945848b2b163e 0x3ec10783c502d6 0x13425380210072) (w 0x861e78019006a 0x2c7c0e182eb11ad 0x189404585ff0c4e 0x70c2b985628073)) (q (w 0xf5c00f81668087 0x4ac1b58141028a 0x162c1a188630072 0x2d7435486bb0086) (w 0x189409a807510be 0x246a07dc7b30332 0xbac33f80c710da 0x10c07d8a530992))) (q (q (w 0x1aa41a18b5d0d76 0x1d431288630f66 0x10a063c85f026a 0x23415540438376) (w 0x14d4168836f031e 0xbac28e40fb8212 0x218407d860b0992 0x189443187b3018e)) (q (w 0x209c0aa81990c6e 0x129c02680190042 0x2f1c1a940c7806a 0x27e45ae858b0256) (w 0x189404586a90686 0x4d403a87b310c6 0x21443040fb90be 0x9dc09a80630752)))) (q (q (w 0x2e62042c63701f6 0x3ee46b87011586 0x59e0e1857305d6 0xd241d980e71b95) (w 0x1a0448e82ef05ea 0x59c07d830f0ca6 0x22c5a780390422 0x1aa435d858b11fe)) (w 0x398c4a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,544996034964021289),(6,246383211044938700969406018674922331774982),(7,102816619372588),(8,8191345279406278180960),(9,1327236),(10,12282306713),(11,720660612707876892),(12,125356406194200),(16,125356406194229),(18,101717107474472),(20,508966136420106257),(21,2039961),(22,55617339998826774261727276),(23,508966135212187695),(24,8412616105508228300828),(25,12147925020),(26,1867876),(27,95043005558948490698004626994875299670106934348070918),(28,1349348908924422022663723522475416406825574406),(29,1349339380353392231914688312371568598682116102),(33,2292179709581006818278261121032198),(34,1121524964639948902),(35,4686022487209253994527),(36,100063074762780),(37,6715348961458999623708),(38,15301853229),(39,572023679639806007),(42,21103786617750204085556575145499623430),(45,18777576772944520329999840052802551814),(47,544992183720534057),(48,56220954281833958396493852),(49,16711581748),(50,7010605014609241939996),(51,3022393504589857049208364736913430),(52,60452489658759507140681768),(53,65289410679057909309022236),(58,98966247776308),(59,900803498022609028),(60,55616786497401726907547676),(61,7379508347243856601160),(62,8449514108246968139816),(65,112162736889900),(66,30243588049826912265001581460133740569),(67,79724055724060),(68,21103766325433756606765472178816696326),(69,7248552027),(70,77524495597596),(71,1026930676471693340),(72,12147064860),(73,923325894473646108),(74,918813498284212253),(75,918813498284212269),(76,12148056108),(77,1116981778029936668),(78,842273746974654492),(79,1071986469457920044),(82,21103786600416929169904152490723713030),(83,131950254620725),(84,52250896888053689051401753013658020929686327976173927030241411076),(85,833265448140939304),(86,101708382666759),(88,104465886945382),(89,2089338279058619450611052665053190),(90,1121522214451314790),(91,6641399890215078125620),(92,5608382222087343235096),(93,16711631028),(94,11678236816),(96,235222511623951989440187138054),(97,10805313564),(99,1026919679543017500),(100,396356904080908305),(101,16625997386672908756937888718232932214104287051800),(104,508960089106128937),(105,1116976276981882953),(106,131955422724237),(107,12550848663),(108,6789226065828458201141),(110,6494019602855007895596),(111,1031424931727171628),(112,136901748514982),(114,12147916844),(116,6715425560590312808500),(118,54407897571275796787241012),(124,455616342354591216405278203932),(125,147018765838897253756794887394828602097668),(126,14831845404),(127,1243022086805618709),(128,1405100773083944793575346990291027049610289158),(129,3800484172986658922520),(130,99516809420828),(131,12819324945),(132,102815276302364),(133,810737003637415988),(135,586852796892969315702892265545),(136,10000310300),(137,16711024680),(139,810731505810702365),(148,6912761894),(149,810678172986318871),(150,10256777031044749778962),(151,247727119315263513),(152,7010591510957185433702),(153,5608481263892193050648),(155,69826572542014),(156,58830650564658),(157,1026877343580626951),(158,8449514108250390691884),(159,34156139337730739493044241),(164,136351723749416),(165,905323042246492313),(166,130855306313767),(167,7010591510957118398508),(170,824251648997425180),(171,279807698323239254125569097734),(174,125907236053036),(175,1825580282690812405835944039596036),(176,9150666052577034305639),(177,10404391531424638001170),(178,102815008776220),(180,127550194507815),(182,102815746965648),(184,3246757575107446743048),(188,1058448729051217964),(189,88521089064988),(190,8707921651516134178860),(191,85222151528476),(192,121506437898268),(193,131957301051450),(194,17946646998967028325384160686534672424),(195,314470925711955410301290455071),(196,990879889287708700),(197,8117288053044708474908),(198,10268876828),(199,990879888884989980),(202,12148088860),(203,855786741994217569),(204,12080578612),(205,21103969159436033373218885482261381126),(206,572019278774394921),(211,172874409642458299592860310575022950367236),(212,972885281920000093),(213,12483723293),(214,92367030714408),(216,125907571597356),(219,15905841244),(222,4686017992406457573417),(224,1085471975143637145),(226,792727003912568876),(227,69826371133531),(228,16175177772),(229,10805829660),(230,102814336778268),(231,2190750330402087830894383523217412),(232,11678261344),(233,842273746974408748),(234,10805780508),(235,756671263825010728),(236,10805714972),(237,990901875627327541),(238,824242852904878124),(239,490940743062986822),(240,10805780576),(241,72544330853996859556151392),(242,905324142563369062),(247,819721659145199670),(248,89069904560156),(249,418883145803440150),(250,95043827765128660506175959380020598801942930253881350),(251,57430876338229554359500903),(254,11274616861),(255,6899870506420291018796),(257,74960780198349609931972644),(260,130307496738860),(265,9150400305012231389304),(269,61026586763311),(270,136351589531688),(271,109959283679257),(273,8117409653533383688220),(274,109963242962989),(276,99516875636776),(277,92919806599212),(278,1031434826929086508),(279,7969817686545534066790),(282,450642819023655683690648977412),(283,102816082649132),(284,125905155432492),(285,544751048161878524514430976028),(286,9683563516621672329573427002779053957413395963910),(287,1031423830670934040),(288,8892402629997261037713),(290,12550856858),(292,842273745900716076),(294,572019281995571235),(295,68915634735579585546289180),(296,842273745900666924),(298,20273019120383121909858889228486090792),(299,16107511920),(300,10846928735012546469922),(301,10847144907794660253730),(302,71335294218790557849731174),(303,391847256133115929),(304,136902688047206),(305,92919941062758),(306,842252303611559964),(307,74961518104141355668570140),(308,100616656707686),(309,9150575951442059034652),(310,100616522457190),(311,100617059360870),(312,596744529811860000707575595052),(313,328787514561445913),(314,100067035111527),(316,4169459615993749102629),(317,842274297670336615),(318,129207985283116),(320,98966247530520),(321,125907571097644),(322,5963280979563874981633266538528776),(323,2751758343),(325,2271870064389612059857854522441734),(326,572010484828708889),(327,8892393618947567968358),(328,12080578605),(329,8707705475438841454636),(330,12282404892),(331,99517144924204),(335,574464631308560197744541761668),(336,10323059691379254045254211472035740845483598331908),(341,6899893004071556448284),(342,4685959431862440108054),(343,4496777269),(344,131953878499381),(345,102815814148140),(346,1044961018973659245),(347,129205167022124),(348,65974187687964),(349,97926238358055094761816089),(351,855784545857044524),(352,99513855737880),(355,11879456812),(356,122058542399599),(357,2454451369739917335833686944620569),(358,990910678767517844),(359,9187509981886025072742),(360,842261649460396060),(361,6899893013417405284380),(362,132506789388390),(363,2292187139034779041122569016295430),(364,60755311598650549368684640),(365,132507057872940),(366,1062946280492531756),(367,1062946280492335148),(368,12214247431),(369,1062946280089681964),(370,130307497500716),(372,132506722279629),(373,62129655382063),(379,970583378695953354829417086982),(380,572019281996030039),(381,71335294227797757104472166),(382,15906676780),(383,8053981251),(384,572010482681241625),(385,616563357873022722258257305702),(386,9150485880551171358823),(387,18777292665686763771134193786526310406),(389,53882311319589),(392,819754646037250076),(396,972885281919991836),(397,11879653420),(398,83570937692184),(399,130854635421791),(400,130307900350508),(401,4464535452035131424793),(402,572019281995604009),(403,8892362069009083990060),(404,99516876259372),(405,33851730937318614556082182),(406,99515735506988),(407,6789163018732545572908),(408,1085493418036633764),(409,101712878960664),(411,132507056930860),(412,1121524407165583400),(414,1044945076995088553),(415,14647012061241271173124),(422,5030631861840622483088865936703590),(427,102816015319068),(432,1416263396513094104053278307561820143154118662),(433,4464440851152645595156),(434,463909248217538583),(436,8117364591142791118876),(438,2190750330402087830900431105728518),(439,810737003368185884),(441,2292162378419718993724410754703366),(442,906210194089666826993177853998),(443,12819292177),(444,11678261276),(445,6899911042664287797276),(446,72844532901276803496353812),(447,279804977834451864525006381062),(450,70125003020325910846644311),(451,1031424932129742981),(452,88859848212345678522023970),(456,1067479017848209452),(457,16711630906),(458,16174686252),(462,102816619552812),(463,1085493415284359212),(466,34155881083294466844073990),(467,217894071489105704831718440980),(472,3911115109379162546180),(474,8707723493134476345388),(476,12080578589),(478,8523374642),(479,810704562675048500),(480,129205368479788),(481,8117540274417870086292),(492,842273746370895916),(495,4685869343927108313108),(501,18611159535288727316622139107781582854),(502,12819325072),(503,12819325054),(506,12819292286),(507,12818972798),(508,8670811980693547278438),(511,102265856106536),(512,572019281995628589),(513,2576168106050814281517427073400852),(516,6612793470667000166072746921754658),(528,1459208065542299652),(529,508962289740226608),(531,1062975418691510316),(537,1044961021389742124),(539,20106865598625272259828867044254883846),(542,179226167279687),(543,88253503491433621335875588),(544,179227241136199),(545,1638599),(546,128106528039079),(547,20936679716263934992842329623252484100),(550,815243898040680476),(551,11879563308),(552,508962289672888361),(553,97926681133960457836109894),(555,455617247499285302854078357577),(557,842266049990410284),(558,59380540940293),(559,4685981960860659916873),(560,102266661404717),(561,98967321157672),(564,855776848671612972),(565,9187509983536232071320),(566,118759403888793),(567,7449960498),(568,3800421132487614685207),(570,62129185767460),(571,21762362033678585266511876),(572,163424709612943488351884935172),(574,1824016129241743426),(575,2292174759029960170996252662710278),(576,65286495751188249215123497),(577,3800425643785031442457),(578,1917132),(580,267425577441670138613586984964),(583,109963645616181),(584,2039934),(585,125907571646627),(586,8855337975371818467431),(587,1085493417768034348),(588,15369281580),(589,594277717746996138682736648340),(590,36574175444392491486617625),(592,1974398),(593,131407411134566),(594,4888645092302786635247707237261345),(595,1032288),(596,14831845435),(597,14966571135),(598,614088383972280810421504376876),(599,1080995317913337983),(600,75264081708555524902273068),(601,1062975417483051052),(602,436900847076179985),(603,54406347905148820314898484),(604,1076488965479981159),(605,12819292304),(606,125907840032812),(607,74960079298661847936204902),(611,6789163018731337588780),(616,104466155331628),(617,12396716465226405969936),(618,114912724066400),(619,1058471818325942316),(620,61964864639088881522802821),(621,136355549012065),(622,98962019614745),(623,14832738332),(624,172882219526292671206874540208886307299348),(625,1080978823225868385),(626,74961518284327128849875041),(627,1328587180855132166),(628,125906229305388),(630,3800358072196287201305),(631,136904768544952),(632,1070555559889872710122158443959251602700894212),(633,1085464278629187628),(635,1058455874735947878),(636,1071978769655718014),(637,1085493415619903532),(638,12349513756),(641,5608481266640972120088),(643,14622846728855224093293410681727688724),(645,38387896215216005874655252),(647,3210062261836507676680),(652,12349513773),(653,14564270176),(655,14563876960),(658,10872856604),(659,1031434278112927846),(660,3505277708366290034696),(661,1117012018022514785),(665,8117288049746173591580),(668,4685909893919765954589),(671,10323037391996348401666578492416918378672908648454),(674,67405731848665510044860444),(675,14832738400),(676,470472526531647616034493693977),(678,55529901006893),(680,436897547735506969),(682,12147957908),(685,454903698096021509),(688,12913153249393756520478),(690,1085493417432391724),(691,8560190070193539817574),(692,100063612108854),(693,8117288052494147354652),(696,98963563479092),(702,130857454583910),(703,120959769190533),(706,1031423281586405420),(709,67077793390669),(711,15053092658833045274690),(712,102266661404701),(717,125351573872676),(720,1058473471150161964),(721,1801471740275425308),(724,6899870506421901688876),(728,36574175444402937182527513),(729,4169459615997507657821),(730,572019281593327704),(731,74962034612990817195098140),(733,132507057823788),(737,3246955748884884955141),(738,8053981270),(739,172882219932017627048946898692951888756742),(740,130855172620390),(741,842242402503852049),(742,486444288650321940),(743,128108474212454),(744,436897548205547551),(745,136904835899494),(746,9150634524630863642727),(747,128108473950310),(748,62129789337645),(749,128106594902118),(750,132506788896870),(751,136904835407974),(752,7379517376978602893321),(756,572010484828921881),(758,125906363687014),(759,125905424130092),(760,5608071435776346521624),(761,125905155678252),(762,1085493417767387180),(763,2150158273793320694306046925340697),(764,1058437182904361004),(765,828761848513101852),(766,125907571605606),(767,2454438987619293701352141401358361),(769,1085471976150343840),(770,131957301051445),(771,1058471819668267052),(772,101167217795116),(773,20106865598625272997725651040913793030),(774,1416236172095240544292564135804757067549581318),(777,2190750330402087830900431105605636),(778,9150314721223194804252),(779,101167217844252),(781,110512261242908),(784,110512261242925),(785,508962288599146537),(793,8781695070277611102244),(794,255045269099919886798618230790),(795,98964503134260),(796,1085493416425209900),(797,1085496715362746412),(798,8456634408),(799,70124191552760394246045740),(800,125905088454700),(801,1031432078149599276),(803,131952334995509),(804,454892702174330888),(805,12550692908),(809,508966138701799465),(816,842274297200509054),(818,70124486763715967778242662),(819,454892702778204165),(821,100615582777446),(822,8560181062994285052006),(824,6899911046515397738599),(825,12147793964),(828,129757741097004),(829,12148088876),(835,10872717379),(837,12550840364),(838,12483231773),(839,990910678767673506),(846,99516675170328),(853,16711589932),(854,970583377773463007312172228614),(855,1085496718181867684),(863,16107044904),(869,2039867),(876,2039904),(877,1974368),(880,1751958535203815490),(881,14499438098204019703812),(882,819716708389773340),(883,14647012050793696116740),(884,16711630901),(885,1806001730732261442),(887,1085496718383169638),(888,1841997538375368710),(889,12349513772),(894,3219725),(895,12147064853),(896,1765436344710070278),(897,3187007),(898,1805968741356404742),(899,2576168106353156470943016139489286),(902,3219773),(909,3219739),(911,29015916919841163728519174),(914,3252517),(915,3285285),(917,3350821),(921,3350823),(923,55531511586857),(924,3285291),(931,38387564191818936610004998),(938,855784545454309478),(941,8032096675654088038385333802631174),(943,69822948237350),(944,1769972933713297474),(945,3252549),(948,3252551),(950,12148088997),(951,277332120402588647808542720046),(952,1783483732595408962),(953,32040076413534073833144348),(954,13355991172),(966,1031433177661751398),(969,4686022466316049661978),(971,109962035494984),(974,92369849450536),(978,89070643478552),(990,2576145827663652890332513010057222),(992,1044943977483362406),(999,972870438513442961),(1009,842273747377504358),(1034,15705350341),(1036,4464472393944773500953),(1048,436900846807261205),(1065,100617461989524),(1067,8560181062994285076582),(1075,463904850170945558),(1078,436889297707253777),(1090,436889300727177233),(1092,59848469349190228232175640),(1098,572019281995980887),(1099,396351403905458184),(1101,163424407381515613989675089924),(1103,7010605022307299950695),(1105,12483231802),(1123,314456719431473752424658894852),(1124,1117023015084687404),(1125,14622846728855224093293410681459212292),(1126,1482905),(1131,262470491963644309505084358662),(1132,128658431582372),(1133,14462819345579271913478),(1134,57430765657765662059315344),(1141,21103786612795120378584834491535310854),(1144,38083487868848175575072774),(1151,508966138030661649),(1156,83571004678233),(1157,3579078226250094084125),(1164,15369412756),(1165,14811038588914364519153670),(1166,262470491963644302907209203716),(1169,125907571744870),(1171,436900846807285789),(1176,617041529609068566),(1178,109961364316249),(1180,495452590436704297),(1181,4685909894469454659609),(1182,572010484896292886),(1188,127558718529700),(1191,2292179711394543328832672076382214),(1192,69825297080375),(1197,102265454100538),(1200,1071984266005733478),(1201,125907571646628),(1202,13221798050),(1204,98966919217204),(1206,574464024742419781414476505113),(1207,136350314561656),(1210,12482953269),(1213,1085496718383431782),(1220,56631627382820),(1221,30240126828564),(1223,7969822190145161535621),(1226,119688342056245257128394802),(1236,102816686727318),(1239,1031445275444060308),(1242,44532972683281),(1244,810717758425391156),(1246,69825498636350),(1248,3579091737044815364113),(1251,69822948237334),(1256,10872717398),(1258,59380540940324),(1259,69826371133527),(1265,127558718136453),(1267,19042721724462630468452358),(1268,30529029805961730265759748),(1269,131953878499357),(1272,463904850171019305),(1273,4169401049959085973529),(1274,4464440851152175808532),(1275,12483518615),(1276,32439284391977),(1279,104465953980465),(1281,90713266470932),(1283,3578997135614385790996),(1284,4464621025928092917792),(1285,14832058476),(1291,14966800539),(1294,4685981958111746515017),(1295,4169401060404647690265),(1298,1482921),(1299,572004985391734809),(1300,391847256133091353),(1301,828762948092846232),(1304,250091091570799508456984330244),(1312,277330608654923735874344075280),(1314,8523595838),(1321,508966138030923824),(1324,572019281995718711),(1325,12483231797),(1327,455617247499249268558494621769),(1329,2292174755704602402217194485432326),(1330,463904850171043881),(1334,1416249785052263779421932486363519653716893702),(1335,454892702644117542),(1340,8523710556),(1346,247727119315181573),(1351,125907571646617),(1352,2576168111189560950858515803873286),(1355,572019281996062758),(1357,100066430844982),(1358,131952268050544),(1360,72846562344937560743223433),(1361,34088551882790),(1362,34088551882774),(1365,3772983800808176619215243734106156),(1370,129757741654118),(1371,69826572419117),(1372,1053963821054165046),(1381,2576168110887181895000464695066690),(1388,277332120402588623616199491590),(1389,454886104903131141),(1391,328789163828871193),(1393,3579064689608527872017),(1394,2576128492272046993798200480104454),(1398,572024230469492798),(1402,127558718529717),(1405,1121523865061089461),(1407,128656552149046),(1410,14966546529),(1411,128656552132660),(1412,62129185718308),(1415,30239120105491),(1417,8523726910),(1419,132506722279625),(1421,12282282134),(1422,59380809375780),(1423,62129588445220),(1424,572024230469492830),(1425,128656552034344),(1426,172883715414947215111058485853499808677894),(1427,69826572148783),(1428,69825498406943),(1429,62129185521700),(1430,8187830322),(1431,4686017986908497043529),(1432,69827175915551),(1434,12550750352),(1435,38387305919409498479984711),(1436,12282405012),(1437,48380659310599),(1439,100063745957947),(1440,328785315336847385),(1441,495452590436966473),(1444,396351403905458196),(1446,12282405028),(1447,59380406231075),(1449,131957100478576),(1450,3246811620502199762961),(1455,88859811120687052333850632),(1456,1085496715094859878),(1457,454889953395154949),(1463,12214222855),(1469,125906430894124),(1471,508966134272499729),(1474,3246955758233149841433),(1478,69826370822199),(1479,102816619503718),(1481,828762390618603548),(1482,22972247214591635689095172),(1484,59380809375812),(1489,436899747295649815),(1490,58830650449961),(1494,4685936919916181127255),(1495,6577152055),(1505,3542139693309100163076),(1506,3246811622151735681029),(1507,3579064689608527888401),(1514,4685981954812607651913),(1518,761192459732680849),(1520,463901001746030614),(1521,837726160439271482),(1523,463919145969852438),(1526,508967237542551600),(1527,101716972601368),(1529,129757943210201),(1530,1085467027341336678),(1537,4685936918816065511497),(1540,4169401061505166286880),(1544,8523726942),(1545,455615131879105472055818780759),(1546,508963388110790697),(1550,508963389520125993),(1553,3800425643785501351944),(1554,34155954829757059216777233),(1556,436900846807261209),(1558,4685981960860659884105),(1561,118760410349661),(1566,900816142943199364),(1576,119989614136321549866778630),(1586,436897547735506965),(1589,59380406312996),(1590,454892702174224403),(1592,21103746035596512866925192324785225734),(1593,125906430894243),(1595,4685981958111478079561),(1601,10403119255),(1615,125907571744937),(1616,69826572509246),(1617,4686022496006085288023),(1621,8560118009301034123397),(1636,508963389520060457),(1642,842274297670394025),(1643,102816686727334),(1644,756674562896945192),(1645,67077793423452),(1648,508967237810774061),(1651,74958086829595815662329929),(1655,21103786568222931218296436754846187526),(1657,454917443333562373),(1658,900782054391349315),(1659,4685972942665214844950),(1664,136355146989688),(1665,128656552181818),(1667,486445391383207977),(1669,436900846807425041),(1670,21103786607843360405955800021114101766),(1678,1085496718383685796),(1680,102266795638837),(1681,15772115119),(1682,69825565515829),(1683,69827176415279),(1688,129205166956698),(1690,67077122334770),(1691,12282405017),(1694,16175112393),(1702,29319845722903629657219089),(1703,14832099436),(1706,8449581673792694198408),(1710,125906229297192),(1713,4161200135),(1719,828761847170957352),(1720,572013781484757033),(1721,495452590638030889),(1723,15301369892),(1725,7527113816783312306220),(1731,72542928694232192385818678),(1732,1630311),(1737,55531578957860),(1738,69825498669118),(1749,6913015815),(1750,7382818883),(1755,67076786446355),(1756,101167216820264),(1758,15052975561944064507934),(1759,328789163828887577),(1761,7248584771),(1771,1031445275443667077),(1773,132506722279588),(1775,1080963427244089456),(1779,752170964343382117),(1780,396364600662482969),(1781,62129588461638),(1784,1116992224263053432),(1788,26598175997108993214586902),(1795,102266795630643),(1796,59380406648868),(1799,1116958684795838489),(1800,129758077427876),(1805,436887651258654745),(1809,855785096552423587),(1811,100617461006376),(1813,4685981958108659130390),(1817,4685909892270431592473),(1829,7181475932),(1840,508946892819054609),(1841,508963387439702057),(1847,62129185767492),(1852,3246874671996763054100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2443309 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a142bc827f0a51 0x37e41ba40e78376 0x24741d887950236 0x8440518b4f0ec2) (w 0x2e646db8b948147 0x17fc10880a30b06 0x1aa42c580390376 0xe6312808b169e)) (q (w 0xb1c04381d909b1 0x5e41328b070556 0x218c432803910c2 0x18dc09a80750f66) (w 0x15f201cc0850332 0x218c3d98a630c9e 0x1522051c64d0872 0x132431281bb01ce))) (q (q (w 0x1074300867f0146 0x1274264842313e6 0x2141fa80390892 0x189406382770116) (w 0xd402686370cea 0x6409a807500c6 0xe625380210332 0x6fc2a08a090c15)) (q (w 0x13401a84a110e6 0x840cc80190f66 0x1222042c4a70072 0x128443986251412) (w 0x15040df8085178a 0x840cc80750072 0xd42538019026a 0x8611481048033)))) (q (q (q (w 0x1f9c01cc033052d 0x24400c40218042 0x1a741ae4085809a 0x1ffc3128e0903f6) (w 0x1fbc1f784d10942 0x2142a088cd0792 0x13400c8035094e 0x31e355821c8147)) (q (w 0x35ba055c3970155 0x2ac6dc40e78066 0x13400c84a7020b 0x5ae1f7868c82cf) (w 0x37c41e484d11145 0x2140b580e50d56 0x2d320b5c04d0032 0x3ac0b141798652))) (q (q (w 0x1bf438d807f02ee 0x122431784d30ef6 0x281c57181411746 0x249c2a083c9178a) (w 0x1fe28b8551037e 0x287c24440eb8dfe 0x6fc5e280eb0c4a 0x5ac28b80850a82)) (q (w 0x13400c80a302ce 0x2a7200cc035094e 0xf8423b404d8222 0x33541bc8602810b) (w 0x4bc54281a68147 0x3b441340eb8676 0x2e944dc8aca81db 0x275453c85370a7a))))) (q (q (q (q (w 0x18c443180ed0416 0xf3400c86a3006a 0x196c30740ed8522 0x96c43684e682c7) (w 0x3320b3cb0f023a 0x3360e180590996 0x640b5c3cd01d1 0x33541bc41778522)) (q (w 0xfa41c580a2834f 0x2184439882702ee 0x2062051c3cd078e 0x15b43b485ff0882) (w 0x2b2c3b885570ade 0x28c1058d07174a 0x218c53c85370a7a 0x6435180350c62))) (q (q (w 0xf3407687eb0522 0x3b61e685708147 0x2cbc43540a38146 0x28e1e880a282ef) (w 0x38cc47341b3919a 0x15a436b8e0f0032 0xc7405180331672 0x13f20d9c3d10366)) (q (w 0x6cc48182078736 0x1dba0d9c3d10146 0xf6c4fc8b8d1b2a 0x82c0558354842f) (w 0x2e43f6422983f6 0xcc59c88cd04b7 0x99605180190366 0xd6413fc0330145)))) (q (q (q (w 0xea154c0a3072e 0x18c45d28c6b16de 0x14f4180859b089a 0x2ce40248a790a6e) (w 0x994154827f0452 0x6cc01a80a30c62 0x4a4059403b8032 0x2ce2c08dab04a6)) (q (w 0xea0d9c1e51105 0x79636d803b87a2 0x79401d86d91205 0x13d420d859c8453) (w 0x82c31880fd0066 0x79428d80350d7e 0xee1e8803b0146 0xcc59c84950699))) (q (q (w 0x95c34d80a3119a 0xf4401d81e50452 0x23342f488008077 0xcc59c831111ce) (w 0x79610381988147 0x662103c5e911cd 0x28e00c83cd0146 0x28e05183cd03c9)) (q (w 0x13f41ae84070785 0xf3445181990066 0x28c28d80fd078e 0x85418a8bc28147) (w 0xf4405141e58b2a 0x85646d8a448147 0xa42101c8cd0405 0x80c0cc421d843a)))))) (q (q (q (q (q (w 0x8741058313079a 0x28e01d80350146 0xf340cc839b0a31 0x1d1c00c40a38146) (w 0x19fa101c0350076 0x16044ea868103ca 0xd401d86290caa 0x132431141e58032)) (q (w 0x8a6513886a843b 0xa22132c65919c1 0xc4c101803d0082 0x7840a542038076) (w 0xd4314845e8297 0xd213fc03b0032 0x99601d801904ca 0x894148c62108c5))) (q (q (w 0xc0442f42a9919a 0x196432a88eb171e 0x10dc1658537058a 0x218c3f5886114f2) (w 0x18a41e683c70f66 0xec00c80a3006a 0x25a40fd83f88557 0x10942158b2b160e)) (q (w 0x100c07884f50836 0x2e3c42f812b04ca 0x1fac03a80fd10c2 0x146c1e683d1078e) (w 0x64351803b006a 0x118c11282ab03ca 0xf4430b41e58552 0xaae0f28225872e)))) (q (q (q (w 0x146c00683d50785 0x2ac414883506ba 0xcc41585fb1672 0x29e429a83d1078e) (w 0x20bc41687ab0fce 0xaa40f2834b0556 0x6401d80350c52 0x11241e8808e801b)) (q (w 0x24d400680a30a26 0x79600684490146 0x19d40ea84db0061 0x64051869b0076) (w 0x11fa018c00d0892 0x14b434b8345068e 0xd409b86c71452 0xaa600c86a30076))) (q (q (w 0x1a0433f844b0a99 0x18a428084ff0d82 0xaa400c80350076 0x18a40068a79024a) (w 0xaa600c803b006a 0x217c01887eb10d6 0xf443d98861171e 0x7941e3827f079a)) (q (w 0x894018c463001a 0x20a4154883483cb 0xf442fd838317de 0xc40f287ab03ae) (w 0x263a006c0a3001a 0x19ac284896903a2 0x335c435826d04de 0x21843a3885f071a))))) (q (q (q (q (w 0xf343d98075078e 0x3401a80191992 0xc628280a30076 0xc466481b31175) (w 0xec006821d0406 0x24240518509006a 0x3401a84510146 0x1cb414240318076)) (q (w 0x16d41d88761003a 0x33241898203043a 0x2e943148b4f1b86 0x1cdc1058d931656) (w 0x3401d803104ca 0x342288019006a 0xcba006c0350076 0x8dc1dd401d84c6))) (q (q (w 0x34d401a4031817a 0xee19d80190d46 0xfb2051c6db0d7d 0x3434541b38a66) (w 0x6450e886a83a3 0x183a0ebc865006a 0x1ef459289e903d6 0x16402982a1046a)) (q (w 0x5040a38e79023a 0x5cc0ba85430a76 0x370c53c86a3001a 0x16601a86250032) (w 0x28ac25d836f0a65 0x30c42f838b057e 0x3400c83c9144e 0x25a20f2c86b0fd6)))) (q (q (q (w 0x7ae1b7818f011a 0x217c02c82038186 0x79443081d308b6 0x219403a87b303ae) (w 0x29e429a800d0fd6 0x28c01a80190c4a 0xd450e897480b3 0xcbc4ad420b8032)) (q (w 0x131c2a2801101b6 0xe2c15f82690976 0xfcc55540db8186 0xafc1348a2b07e2) (w 0x33dc0ab421d8716 0x28a4017812507c6 0x25d410e8e0710f2 0x224c3dd821f0416))) (q (q (w 0xf14312800d0fde 0x28c01a83cf0186 0x16c590420b8032 0x342c086551942) (w 0xd400c86250d46 0x8760888a9a80b7 0x63a112c3cf0a49 0x116c112826583e2)) (q (w 0x82c0e982e100b6 0x29e429a800d0186 0x28c01a83cf0c4a 0x320c1dd420b8032) (w 0x89611b87e307f6 0x79202cc20b00b1 0x74c53c88610a6a 0xd400c8625001a))))))) (q (q (q (q (q (q (w 0x164006867a83cb 0x26c30a818e80b3 0x30c45186d90212 0x6641e783c501fa) (w 0x3402c80c7001a 0x82e049848480b3 0xfb422d810b0f9d 0xf2423481d710c2)) (q (w 0x11b40f0800d079e 0x28c02c808f0a3e 0x1e1c6288d9280b3 0x48429685610ee6) (w 0x291409b825f023a 0x370c1e78a7906d6 0xcec01a86250032 0x4443ba857c8243))) (q (q (w 0xbc02a812084bf 0xd400c8625001a 0x97c326821d00ab 0x176c22d82650a06) (w 0x14d406182e100b6 0x6402c8a79079e 0xeac05180350c4a 0x80a090c00d03a6)) (q (w 0x16c095845b03e6 0x1fac03a87b310be 0x6453c867b0a6a 0x74c05180350c4a) (w 0x2582090c121001a 0x97c16641d38bb6 0x1542ed864d03a6 0x1eec43c853500b6)))) (q (q (q (w 0xf1453c83cf0fde 0x189400c80590a36 0x15609080a3006a 0x1fac430822910bd) (w 0x15400c800d0cf6 0x16c06d40558242 0x29e41e787bb0a6a 0x146c0068019078a)) (q (w 0x28c01a862500b2 0x48402a8e2703ca 0xcba02ac00d0146 0xf3c085801d1bce) (w 0x186c0068019006a 0xe8416c80730296 0x28c02c805503c2 0x994088879c803b))) (q (q (w 0x20ac07e80c30212 0x7400683c5079e 0x209c0fe809080ab 0x7600e800d00aa) (w 0x1204361864d03c5 0x165c3b986970a5a 0x30746bb8b1f1b26 0x19d45848625079e)) (q (w 0x64351820f04ee 0x2d4a02ac01d006a 0x44405340598126 0x30c36d864704ca) (w 0x154039c3cf01fa 0x3404840db801a 0x21f40ce88ca8243 0x52e10f8363178a))))) (q (q (q (q (w 0x74e3f7868b0fd5 0x5d45a78dc30296 0x3453c83c902e6 0xd43128019003a) (w 0x224c1c189a88297 0x5041b1811910ca 0x182434e41e3843e 0x7963f58b390706)) (q (w 0xf240b9817503c6 0x189400c800d14f2 0x36c00e814b006a 0x174287886a8297) (w 0x113a0f1c01d10ca 0xf54430841302ca 0x110c435896d144e 0x217c0f180f10312))) (q (q (w 0x3433a86010752 0x1a6c0eb80c301fa 0x52c09087eb04ee 0x78e00e801901b6) (w 0xe0432c8247060d 0xd7c1d583e91522 0xa618b802883fb 0x7f438f8b2710c1)) (q (w 0x50c1b181190326 0x64e014805d0f66 0x110c04687c112d1 0x78c0c980f1031e) (w 0x1fac03a886503ae 0x52c07e80c30242 0x1a6c13b800d0c02 0x6435180db003a)))) (q (q (q (w 0x52e01a86250cea 0x64e03a84e110bd 0x141c28881d11131 0x370c5a78019033a) (w 0x1a2c43c41d7806a 0xf24006819303ae 0x2d3c53c817502e6 0xd431280191b86)) (q (w 0x75e34587ee8327 0x341e4819303a5 0x247408d80fa8327 0x2f145aa86590ca2) (w 0x1ecc03a8a9103e6 0x2d3c0ba81730032 0x1bca07dc0351b86 0x3ec3f5411b8706))) (q (q (w 0xf242a1853b0236 0x64351800d14f2 0xd7c22480350c4a 0x3c411140fb8326) (w 0x4ac4e3840310c2 0x3f400c800d033a 0xb4c111411b803a 0x64e1368b1a82e7)) (q (w 0x19544ea8279152d 0x7aa0f1c0350032 0x64e06180fd0326 0x100c0788c830311) (w 0x2c9c0f181930232 0x46c42f817310c2 0x30c09087eb00ea 0x18940a580fb01fa)))))) (q (q (q (q (q (w 0x36c00e8035001a 0x15c207dc0190d46 0x75a08dc0fb01b6 0x4842b8414b8792) (w 0xa4c1638b3482e7 0xeac6ef81830566 0x1b6c4f541938db6 0x46c072800d0326)) (q (w 0x3406d80fb02e6 0x30c07e822281b7 0x46e0258a9a81f7 0x25ba0c9c00d0c95) (w 0x7440cc41d78c96 0x36c34680db079e 0x228c0e6822283c7 0x30c00680fd078a))) (q (q (w 0x36c0f181210332 0x4863b0821481b7 0x36c0e8864b0215 0x49c077410b801a) (w 0x84434b88d7123a 0x106c5958e6f1732 0x2d3c014810b09ea 0x150c29d8175033a)) (q (w 0x219442f8a7902de 0x147c0e888630f66 0xf3c3128019003a 0x3406d8251006a) (w 0xd431280191a9e 0xf3c4668590803b 0x25a200ec01d01b6 0xf3c2bf81d10326)))) (q (q (q (w 0xd431280191a9e 0xf3c2c8801d01b6 0x15c200ec0db119a 0x36c4668029879e) (w 0x23341dc401d803a 0xa940fc896881df 0x7ec3af8793048e 0x154595885f10c2)) (q (w 0xc6420d808f0afe 0x2334351818902b6 0x634111824f071a 0x36c0f080fd0a3e) (w 0xd400c800d003a 0x154158817280ab 0x3f40c682230db6 0x3400e80db03c2))) (q (q (w 0xf7432f8b12803b 0x183c011843e80ab 0x160c58f8b990ca2 0x1d243a587250dd6) (w 0xd46e1800d0032 0x183c32982a6811f 0x1ce437585830ca2 0x168c0068019006a)) (q (w 0x2340eb40db801a 0x8ec227410b831e 0x1a8c66d8034824f 0x26d4520416f8032) (w 0x644188c650aa6 0x154c17b4173803a 0x217c1cc8b9282eb 0x2d7a0e6c7ed0327))))) (q (q (q (q (w 0x1cb43808057062e 0x34015826a83a3 0x85447f801c83af 0x14dc29e86510ec2) (w 0x1a8c31286bb0d86 0x7400c80350aae 0x240c31d8d0083c7 0xc740eb802b09be)) (q (w 0x6641e288a303c6 0x1fb20ebc00d0582 0x136a0f1c88d0056 0x78a0f5cd010c76) (w 0xac47341d783ae 0x1e8a0ebc1d70fee 0x75e0eb87dd0056 0xf1429a856b0235))) (q (q (w 0x7340ea862514f2 0x3402787ed0092 0x46e01a801d0032 0x16d447f8ae50241) (w 0x18940ce8b1f0b16 0x64351801d006a 0x48428284808243 0x83c00c86a30c4a)) (q (w 0x1212090c33b006a 0x24c6bd41cd8c76 0x226400681d5031a 0x48609081f9878a) (w 0x36c59483db19dd 0x162c5a7808b11fe 0x643518625033a 0x1baa0fec035003a)))) (q (q (q (w 0x18bc3a5870d02ea 0xd453c8e4b07a6 0x64351801d001a 0x5d4317821682eb) (w 0x7400c8a791c96 0x21aa101c1fd006a 0x46c4418121119a 0x6cc209412183ae)) (q (w 0x46c09087f68367 0x13c3e5411b83ae 0x640eb811b0f6e 0x1774256411b803a) (w 0x2f741f68a5a8243 0x48412383710232 0xf5418d802b0676 0x340c681d508d2))) (q (q (w 0x64015883f09b6 0x840cc8333003a 0xe143fb4121801a 0x20043f385df09de) (w 0x78c19986a30242 0x48600c811b003a 0x7e20ebc67509b5 0x13c34d84db0cea)) (q (w 0x13c4358019003a 0x34010801d0032 0x7e60eb804883c7 0x6408d801d03c6) (w 0x19fa08dc1210d36 0xbc2c58187006e 0xd431284c90b6a 0xde00c86a3003a)))))))) (q (q (q (q (q (q (q (w 0x76405e83ed04e1 0x2e400e41878396 0x48408d87ed0032 0x12ec1f980608173) (w 0x18626d83950826 0xe340c682490056 0x3400e801903aa 0x48629a82648237)) (q (w 0x72c0ec839d0179 0x1fbc1f483c10416 0x3459c87eb078a 0xcc140850283c7) (w 0x46c0f1c00d03c6 0x23412140b98172 0xadc32582dd09e6 0x228c08dcd01066e))) (q (q (w 0x307448183c5072a 0x24c015803504ee 0x66400681d5031a 0xcdc1da8016842f) (w 0x6340ea83ed010e 0x20fc23484db14b6 0x641608199042e 0xac0ea800d003a)) (q (w 0x189402442178172 0xd410789d50206 0x13c2aa886a8207 0x640c681030326) (w 0x64e10b80b9003a 0x7e600e81f90031 0x7e4027803b10d5 0xac10b81930042)))) (q (q (q (w 0x2e400c800d003a 0xc7465187f68327 0x7e600e80190d46 0x34081805f0be1) (w 0x64c3f680b903f2 0xb7411587a48207 0xc6c16d82b70c96 0xeec0bd80dc83f3)) (q (w 0x76405e83ed046e 0x140c0fc820b0396 0x16c1e287ff0fde 0x843f387eb0636) (w 0x340c987a30206 0x8605c80350b02 0xf64015818d00c1 0x7400c81d5071a))) (q (q (w 0x840f18021001a 0x137c0f588a28043 0x64006826b078a 0x88a030c34b003a) (w 0x14f41bf40b9801a 0x37601a801d02de 0x37401e80410c91 0x6201ec021006a)) (q (w 0x2394020c01d0bd2 0x3402c40dd8dae 0x19416f40598dae 0x113c1f680bd046e) (w 0x122032c1cb03b2 0x84030803d01ba 0x46a01ec00d0572 0x9ac48184df072a))))) (q (q (q (q (w 0x372030c277001a 0x18401a8021183a 0xd2c60e83c51146 0x11d40244061806a) (w 0xd42c0820f00c2 0xf6006803d0572 0x62030c1ff0025 0x37600e867509b6)) (q (w 0x643518a0b0171 0x274205cc0350c4a 0x444020883508b6 0x106010800d0172) (w 0x20d2030c45b00c1 0xeec0bd80610bd2 0x7641f680bd046e 0x6400680410396))) (q (q (w 0x3743748021003a 0x3401e80c70332 0x26c0c385b68083 0x296c1ca863b08b6) (w 0x10408986bf035a 0x3401e80c70332 0x7435182548083 0x18600c8655006a)) (q (w 0xb7c043818102d9 0x42c2db82db056e 0xcdc03240dd872a 0x296c084809b01ba) (w 0x18408986bf01bb 0xf406381990082 0x7fc54d4041801a 0x2f411b83bb02f6)))) (q (q (q (w 0x2e40e581d90816 0x1241d5804b043a 0x1044148d21001a 0x3401e80c70332) (w 0x27a45ca8594807b 0x70c0424041806a 0x4740a08aa50286 0x7428b80190082)) (q (w 0x14f435c82348083 0x2a140758d4d0a6e 0x31b417083a50092 0xd400e8517041e) (w 0x36a025c0190042 0x2d3c47f8001118e 0x18940fe85b50b16 0xd400e86a30a2e))) (q (q (w 0xcb41d440018032 0x1860c781b3011a 0x18403281c90305 0x7343ec406186d2) (w 0x18429a84df0406 0x9dc28b869b001a 0x4d40258001003a 0x7402788990042)) (q (w 0x8442cb40618032 0x183430f858302be 0x358c125811d14da 0x271c4a889f91b2a) (w 0x341ed8b8d0ebe 0xd400e83010a2e 0xcc43540858032 0x74027808500c2)))))) (q (q (q (q (q (w 0x8402580010032 0x14dc29e891c8003 0x2d0432d81750402 0x2cc09d8adb161e) (w 0x46b882531ae6 0xd400e8517009e 0x602580190042 0x12c000809110bd)) (q (w 0x8140204001801a 0xdc1d2834f0083 0x145c31285b50b16 0x199c180804f0d46) (w 0xd400c801d0676 0x5043568aa4806f 0x22407a811d0ec2 0x29e4725862f0152))) (q (q (w 0xf143518517001a 0x6400e833b0cce 0x104309404b806a 0x14dc29e86b9039e) (w 0x7433383010096 0x10619d8019006a 0x4740b383e11549 0x2600e80190012)) (q (w 0x29e4725862f0151 0x741e286a3001a 0x2652025c0350032 0x1ae430989e918a2) (w 0x2402585370a7a 0xcec33383010082 0xdc01a8019003a 0x4fc2e340098076)))) (q (q (q (w 0x162c1d2834f0a16 0x124312816f0b6a 0x145c01a82e10012 0x643518021003a) (w 0x15bc29f85f68013 0x328409b8d63030a 0xf4c1ed8b2712a2 0x5bc2da858b011e)) (q (w 0x1a8c28b800d0c4a 0x7401a8301009e 0xbcc53640378032 0x145c5c6875f12a2) (w 0x5d401dc019003a 0x7401a85171c96 0x165c01184208083 0x1d8c37585831732))) (q (q (w 0x8e01a87490e96 0xd0c5c6846f0075 0x1974589403b8032 0x1104442870511b6) (w 0x1c3401187690dd6 0x341e987490e96 0x6400e8301009e 0x7e00f814680c3)) (q (w 0xec29e86b900c1 0xdc00e80410a6e 0x70c2b78214806f 0xda01dc01d0032) (w 0xde01080010012 0xd944c4801b0289 0x13c28b843d0576 0x6e01a8019003a))))) (q (q (q (q (w 0x107c029801f1311 0xd141a386e70036 0x1d8c3b4803b0d32 0x1a8c28b87710ec2) (w 0x14dc01a85810032 0x1d2a00dc01d0a7a 0x7b410c83d30e4e 0x275422e85bd171a)) (q (w 0x3430f865b02c6 0xd42c080190d46 0x6c5d78174803f 0x145c01b8581003e) (w 0xd401080010012 0xe43d9401b803a 0xe5c42f401f8f56 0x6c01bcb931052))) (q (q (w 0x340008009003e 0x32ac4b44001807a 0x6413485dd0cca 0x26006838b0636) (w 0xe2c1f481a7057d 0x3fc59b83888037 0x4640a0886d1382 0x12ec15f81cb11ba)) (q (w 0x2fc0e187110e62 0x3446b86eb08fa 0x7428b838b06be 0xd42c080190042) (w 0x58c1d78b128073 0x64351861f0cb6 0xe201dc0350b02 0x15459485370a7a)))) (q (q (q (w 0x3400d88610076 0xe600c801d104e 0x2401c8c1310d5 0x209c18d838b09b6) (w 0x7428b869b003e 0x389c00c86a30042 0x14ca004c001001a 0xdf425d840b01e2)) (q (w 0x1a6c00684db0162 0x7e00c801d0a2e 0xe600e8cd90031 0xd4312861f1596) (w 0x14f429b80190d46 0xd3c5a4403d803a 0x349c56583e5074a 0x1bac3ab8039148a))) (q (q (w 0x14dc1e286a30a2e 0x6400e80350a7a 0x160c18585968083 0x14d400f803d0082) (w 0x84004800106be 0x137c681403d806a 0x3400d801f16c2 0x6401c8360803f)) (q (w 0x156c3334039803a 0x234159879c8083 0x280a029c2e305ba 0x12c07a80530682) (w 0x7c41580390082 0x1afc30c862f072a 0xf40b786bb1c96 0xd4000800d078a))))))) (q (q (q (q (q (q (w 0x8400486a30a2e 0x1eea00fc019003a 0x7c3d5801b078a 0x7e0048001001a) (w 0x160435c830b13a9 0x33cc204403d806a 0x2262002c581000a 0x145c1c5801b1826)) (q (w 0x16c35f8395078a 0xf400685811b56 0x6400e80210d46 0x7ec0294041806a) (w 0x12c19f80f506a2 0x1da417b8557000a 0x163c3b887610e66 0x16c35f83950a2e))) (q (q (w 0x18bc30c8e4b001a 0x20ac351803d0d76 0x842c08dab078a 0x1601a8019003a) (w 0x142a984b50e0d 0xf1401e80470082 0x2400f85811b56 0x145c000835f006a)) (q (w 0x643518021003a 0x644dc801c800b 0x74459483d28013 0x1d2c0048d271596) (w 0x1a8c00686eb0ec2 0x14f429b87b30032 0x225c1f2401f803a 0x1d14011870300ba)))) (q (q (q (w 0x7428b800d07a6 0x8c1d681388047 0x187c0048a451a4e 0x1a8c29b853d003e) (w 0x7e00c8035003a 0x1b0c69384b515b1 0x5bc72580470012 0x743518517003e)) (q (w 0x7e3d98019006a 0x58c58982ed0045 0x1a8c30f865b0076 0x14dc01a85810032) (w 0xa2a011c01d0a7a 0x340288b63112e 0xee01a801d0a2e 0x25a41598db710c1))) (q (q (w 0x186417182dd011a 0x7ec100891d0b2a 0x64351800d1312 0x14dc01a85810f66) (w 0x33201ec01d0a7a 0x17444b88d71a16 0xec040803d0762 0x1bec0048a451a4e)) (q (w 0x14dc29e80230dc2 0x29443983950d46 0xd43d9835f003e 0x8400e85170032) (w 0x1292011c00d052a 0x15dc2ba84490baa 0x1864317800906c2 0xe5401186bb1c96))))) (q (q (q (q (w 0x1ecc00f80a510e6 0x1a8c28b869b06be 0x8401a801d04ee 0x2600682950032) (w 0x14dc35c836d0b99 0xd400e820f050e 0x2d8c1738ada803f 0x12c317870711ae)) (q (w 0x1aec72580471a9a 0xf1414383a5003e 0x14004820f18da 0x145c01a800106be) (w 0x643518021003a 0x6449e8834800b 0x2e3c4d48119003a 0x52401286cb1146))) (q (q (w 0x145419c86a08013 0x52401280090a0a 0x7401080050002 0xd431285b28013) (w 0x2c8400e81490226 0x52408986550d46 0x1400080090032 0x52408986250d76)) (q (w 0x1a8c01a80050002 0x155c2e240098032 0x64565801d0032 0x8e1c78260803f) (w 0x1a8c35c8b1d003d 0x7429e85370032 0x40bc8199041e 0xd40048005001a)))) (q (q (q (w 0x6401184da803f 0x343456f4023803a 0x7400c87dd1186 0xee0ec8130804b) (w 0x91c53783090826 0x83c012838f01c2 0x841e288a307d2 0x400280350012)) (q (w 0x72012c01d0a7a 0xf601a820f06e6 0x230c1c7803b01b1 0xf940508191007a) (w 0x8c0128a451a4e 0x1a8c1af86eb0eae 0xfa433a853d0a6e 0x6400f83c51146))) (q (q (w 0x6640048021003a 0x4002800d02f2 0x5e40cc820f163e 0x24002800d0002) (w 0xb7a00fc035003e 0x26c15983bb02fe 0x19448185b7072a 0x164136804c8043)) (q (w 0x19401086d701c2 0x8e00683e90782 0x3401183370305 0x6641e2816f1146) (w 0x14000800d02f2 0xf04010401f803e 0x240c19b802187d2 0xe3c44f4023801a)))))) (q (q (q (q (q (w 0x8a012c3e90042 0x3401281830dae 0xf1460e88a304ee 0x2400f81790332) (w 0x14000800d006a 0x64074801c8003 0x264f98892800b 0x6400e804f1155)) (q (w 0x8e000801f90f6 0x2e3c416820f1461 0x1efc00c8d251122 0x106420a800b000e) (w 0x218c01a847b08e6 0x1e0008023052a 0x218c00d82af1121 0x40068023052a))) (q (q (w 0x20b410789888017 0xa5443180070016 0x420a80350046 0x2e20b8e1a800f) (w 0xbfc3128dc30069 0x601a8001000e 0x24ec01c867b10d5 0x29e4246861f1676)) (q (w 0x340df85170af6 0x5bc00c86a3006a 0x1e000801d0a82 0x1fac14b8bf50d39) (w 0x19ec41440238fce 0x30a40fa802590be 0x29e4260861f1676 0x6fc28b80070af6)))) (q (q (q (w 0xd400686bf0046 0x15040b780190d46 0x5ca003c001003a 0x3cc48e820107d6) (w 0x15ec59d8539008e 0x6fc28b807f178a 0x15040b786a3001a 0xd400e80190002)) (q (w 0x187c317825b0047 0x6401a800714f2 0x1e000801d0a82 0x7a40a380f70431) (w 0xaec2df80c50b32 0x3400c8b371482 0x40df80350b02 0x1cac3b88763003a))) (q (q (w 0x249c29c81f50b1e 0x1a8c0df85170af6 0x36ac000854102de 0xd400c8581003a) (w 0x1f9c33d87ea8073 0x9600680250072 0x18bc012802303a5 0x1c1e48a790c3e)) (q (w 0x150400c8035001a 0x21aa003c001003a 0x3471385411276 0x6400e8001037e) (w 0x392c2468022804b 0x42a0855114f2 0xd400c801d0a2e 0x1c0f28007004a))))) (q (q (q (q (w 0xf3c0004007801a 0x12003c0070047 0x160118007119a 0x3469b82490355) (w 0x18bc1b040258002 0x2cbc53c82f90c3e 0x9443585090aae 0x6400086a30a82)) (q (w 0x34dc3d98035003a 0x600280070046 0x18243434005803e 0x1e1c18b39022a) (w 0x14003802310c5 0x72000c001001a 0x22341608019040e 0x16000800d0d56))) (q (q (w 0x4003c0230331 0x5e40034005800a 0x60028001001a 0x18e441340058b1a) (w 0x1e00085bb0966 0x21aa006c44d104d 0x66027800d032a 0xdc25086bf0db6)) (q (w 0x1afc00383d10d7e 0x8c45fa8212800f 0x1afc0038199107e 0x132408740078002) (w 0x209c43284b30c86 0x2ac073401d8002 0x2ad44918390803f 0xe4425940238002)))) (q (q (q (w 0x960488001104e 0xd6000892300f9 0x25a400882211291 0x63c0b280d50956) (w 0xf8420180f10312 0x110c435812512da 0x209c43085d713c6 0x3f401a821f0cea)) (q (w 0xcc6ae40358002 0x30c01283c7006a 0x6600086a30032 0x209c00e84290c85) (w 0x236200fc001003e 0xedc00982bd0442 0x278c0ca886107de 0x7c1e3800d0bae))) (q (q (w 0x6425380010a2e 0x29e2006c007006e 0x441385d7056a 0x6409581f28033) (w 0xab200cc85f09ba 0x19cc3ce84270c32 0x20d451381251056 0x20a40008923043e)) (q (w 0x6600c83d10cf6 0x219421483d10c85 0x42a088270b62 0x961e886f2803f) (w 0x64253801f0156 0xa7a003c007001a 0xe5c2fe835b097e 0x20fc2eb89e30462))))))))) (q (q (q (q (q (q (q (q (w 0x409a80070332 0x128405b86da800f 0x37a4435400d90be 0x17f42e788570872) (w 0x442f84dd04ee 0x7e0ae85848033 0x2194068849d0836 0x26ba00cc0010032)) (q (w 0x137428d812b00ce 0x2dfa01ac00101fa 0x2cc407d871f0c5a 0x143c430814501e2) (w 0x1744358a27024a 0x1a8c0ce803510ca 0x129c42f84dd0f66 0x3600688730032))) (q (q (w 0x143a00cc3d10045 0x174435812502e2 0x3426e801910ca 0x7ec319400d90be) (w 0x6600085fd0b9e 0xcc01ac9190001 0x19e42138012806f 0x39427480008073)) (q (w 0x3401dc03707a2 0xf440724007800e 0x37c41138640801b 0xdc00683d10002) (w 0x662003c0070332 0x126c008400d816e 0x3f40c48223142e 0xf60f0851f031a)))) (q (q (q (w 0xe442c880390001 0x8c36d803d0002 0x10624c80008073 0xe642f800d0071) (w 0x219443985130039 0x66413b822d09f6 0xe4455a401d8002 0x974242404b8002)) (q (w 0x24c22180010722 0x136025818d03aa 0x21841f784d10b09 0x74000804d0792) (w 0x97422284f6803b 0x42d685a7102a 0xe400e84a6809b 0x110c131878c803b))) (q (q (w 0x2a3c2eb89e30026 0x6bc69840398002 0xf1c00888610956 0x147c4d781e10936) (w 0xb544bd40118002 0x10bc58384430022 0xc644d78dd70026 0x428f818d01fa)) (q (w 0x7442f800d07a2 0xf441d080f8801b 0x7ec32686328023 0x21942fe85cf0bb2) (w 0x21cc316831314a6 0x400888270942 0x1fac00e800d094e 0x52c048400d800e))))) (q (q (q (q (w 0x8fc0004011919a 0x1c00888cd07a2 0x128c04f4007801a 0x464918000801b) (w 0x115200ec5ed0001 0x17420d8b4102d2 0xe7c43285a503f6 0x1d43f585f50b76)) (q (w 0x2c5a028c00105aa 0x2c1a029c00105aa 0x219413982470dde 0x1fac413805100a6) (w 0x7400082d505d2 0x14ac6198bd480a3 0x106c169886510d6 0x744138865093a))) (q (q (w 0x19fa029c1990fd6 0x2c9c11e86510c3a 0x154402988611652 0x12c432849d0992) (w 0x209c3d985b50b16 0x7403a805110e6 0x140cc86a30fd6 0x7ec1c88e1080a7)) (q (w 0x12bc2e482471682 0xfa41e08443044a 0x21943f5801d104e 0x4a02ac0010046) (w 0x23404384bb0eaa 0x30c0c4818f1906 0x4641bb838080b3 0x27d41ef826d0e3e)))) (q (q (q (w 0x164078836f06c6 0x218459384a90792 0x14c011886500aa 0x14443988270f66) (w 0x6643f5801d00ea 0x21940a6827280a7 0xc4c2ec864d0032 0x144439882700a6)) (q (w 0x200cc7eb003a 0x219424e841b003e 0x129c0cc87eb0096 0x740288873104e) (w 0x2c14122401f8032 0x218432684f9094e 0x7c18983c70bb2 0x209c02888730032))) (q (q (w 0x16ec1474019803a 0x172200fc0010bea 0x9b406f85f9095e 0x8bc22189690be6) (w 0x136c28f81e10046 0x2fb2011c001003e 0x15d4184854f0592 0xf240ea80790826)) (q (w 0x219428684a70992 0x21cc01183f50096 0x741248861003e 0x8e4358199071a) (w 0x15f406882d510e5 0x219422186c30c9a 0x443585570d46 0x148c0d481b68097)))))) (q (q (q (q (q (w 0x209c0258429156a 0x1182025c001003a 0x8bc4b4826d19ae 0xe34025851f03c2) (w 0x75411789688097 0x17f429183d11c46 0xc4c1c68a5310ca 0x4316801d104e)) (q (w 0xfd42508873094e 0x1c00c80230096 0x2dec1e882948033 0x200ec0010706) (w 0x17ac00040238852 0x1462f380008097 0x2029c5af0001 0x169c00040558b5a))) (q (q (w 0x16e2d2800080b3 0x2030c4350001 0x10b4000406785ca 0x1f62f2800080f3) (w 0x203fc2270001 0x167c00040818466 0x2262d58000810b 0x2047c3210001)) (q (w 0x278c0004091864e 0x27e63980008137 0x2050c4bd0001 0x10cc00040a589ae) (w 0x2ae40a80008153 0x2058cd550001 0x11ac00040b39a3a 0x2e664f8000816f)))) (q (q (q (w 0x205ec5650001 0x2fcc00040c58b42 0x2d605a8000818f 0x2066c5d30001) (w 0xb5400040d582ba 0x36e4d7800081b3 0x206fc5fd0001 0x175c00040e18b9e)) (q (w 0x39e1c3800081cb 0x2222079caf50001 0x258c00040f7800a 0x3ee6ed800081f3) (w 0x207fcd3d0001 0xe4400041038926 0x44e29380008217 0x208cc6430001))) (q (q (w 0x17cc000411b8c0e 0x4c617e80008257 0x209bc2090001 0x12cc00041398cf2) (w 0x1600284528277 0x20a0c8c90001 0x17bc00041438962 0x51e11c8000828b)) (q (w 0x20a5c1b10001 0xe7c000414d859e 0x57e357800082bb 0x2087c10f0001) (w 0xa0c0004163884e 0x59e181800082cb 0x20b4c27d0001 0x4f4000416d8662))))) (q (q (q (q (w 0x624b8000827b 0x1e003801d0031 0x121200cc3830049 0x1db40b3401d8bf2) (w 0xe6c2778491029a 0x3cc57d4025819a 0x18c012c0cd004a 0x259402d4007800e)) (q (w 0x57409580d90392 0x18fc61e84ae81e7 0x31400980e512c2 0x26e072809b0636) (w 0x22606280ab0111 0x1e744e88125074d 0x874088833b1316 0x24d413280f10a06))) (q (q (w 0x1aec29a84db0186 0x1a8c02a8619078a 0x4a0b3c1650136 0x3cc0b3816f80c2) (w 0x3d42784167800e 0x17422c84cd01d6 0x674542821f093a 0xf1441588930fde)) (q (w 0x58c20d82b11a42 0x4c417081e700aa 0x59404d83cf02ce 0x26e020800701e6) (w 0x26c0a0813912dd 0x1c0b18a5a81d7 0x26e04d80eb0282 0x26a075c0d901f5)))) (q (q (q (w 0x159a04dc007079a 0x36407f80eb0072 0x144c03d40398136 0x3661e6804080f7) (w 0x222075c03909b5 0xf3c01e40e581ca 0x3ac06c83cd01be 0xe601c809b000e)) (q (w 0x63407e80db0079 0x26e1e7803d8a3e 0x2a6a075c14501c9 0x14aa079c12b028e) (w 0x21417d40f581be 0x1fca07dc4f50156 0x2aa069c21f01a6 0x22840c1805502fa))) (q (q (w 0x23c242416582ba 0x20aa0b8c05502cf 0x5f421c87ef0012 0x5c4055808504ba) (w 0x22407a80fb09be 0x2606f816501ca 0x27d4542812f08f1 0x1e5c3ce802f027e)) (q (w 0x3d602a80d50c32 0x3d405580850019 0x44405380e50112 0xf1400480f10266) (w 0x37c069815d079e 0x260038039079a 0x4ac0a2877510ad 0x364004400d828e))))))) (q (q (q (q (q (q (w 0x33c0e24009800e 0x3940a0804c810b 0x1c01c83cd01be 0x2600380d90012) (w 0x13609d810f0231 0xf14184837b10f1 0x106c02a861914a6 0x1341d48829093a)) (q (w 0xf3c0ae888b0992 0x22340f7834b0fda 0xf3407980df10fa 0x2600380390012) (w 0x260048039094d 0x4a026c05104ad 0xf3400340518102 0x21ec00587f080ab))) (q (q (w 0x19ec416400b8012 0xcec22a886300ba 0x37c453821f077a 0x22d443d8415082e) (w 0x218c19d8b2c80bb 0x1fc443d805d0132 0x20b202ec6a30012 0x218c5128081970a)) (q (w 0x229c10f83bd0676 0x21ec20a841701be 0x20610f8080814f 0x105c008876d114e) (w 0xf3443140ab882a 0x22d402e80a70156 0x129a004c0090fe2 0x1392004c0090016)))) (q (q (q (w 0x72005c0610222 0x76050826d0256 0x4a010c02114b5 0x87c5c2405d8272) (w 0x29e20a8417114e 0x4c409c801d0025 0x19c242401d8012 0x15602a801c8157)) (q (w 0x20200ec3cd0039 0x105c00888a70226 0x744314011882a 0x15445a87f10022) (w 0x13bc0a640098012 0x4606681450746 0x7603081470169 0x33432587750cd9))) (q (q (w 0x2ea008c01d0022 0xf340048011004a 0x46004802500c6 0x15f40228611018d) (w 0x3341c784ef0d42 0x218a004c0090022 0x21ec1de833b119a 0x1a1a008c0390012)) (q (w 0x434073885300fe 0x76004800710c6 0x7c00e84db0135 0x741e680110012) (w 0x218c00340118022 0x22443548b3e803f 0x1e003801f0d16 0x37a012c1450111))))) (q (q (q (q (w 0x172006c0e1001a 0x754049810902ce 0x340a01cc009031a 0x75404980eb04ba) (w 0x340a022c009031a 0x110c0224055811e 0x754049803900aa 0x241e283cf031a)) (q (w 0x1e0038011001a 0xf3400488cd003d 0x3600e8007800e 0x1c00881dd0011) (w 0x1c1e6800c800f 0x5a40558138800f 0x240158006801b 0x209c4f98872800f))) (q (q (w 0xc2004c7eb10ca 0x460ec81cb07da 0x7616383ed024d 0x7e084856b12d1) (w 0xfb404383b50315 0x14a00ec01d0826 0x1212018c079028e 0x14407c40398152)) (q (w 0x3400940458206 0x14601180d5001b 0x219c2ac82f511e1 0xc0928323178e) (w 0x209c435805f04a6 0x1c42f87b30fd6 0x2182029c16b079a 0x1c42f882700be)))) (q (q (q (w 0x114029805080ab 0x14e1e6800c80a3 0x14c02ec3cd0295 0x242402840538332) (w 0x18d44de405180a6 0x692029c007175a 0x48c2e8855902b6 0x22c4a782450376)) (q (w 0x21cc316831308c2 0x1ecc431890901fe 0x209c003886b0fd6 0x7dc1224079801a) (w 0x2061f4807f800e 0x1e600683cd00f1 0x1740a5808108c1 0x20452d405d80f2))) (q (q (w 0x114028805d0332 0xf9a01bc03700a3 0x1d4c144875b0cb6 0x1b8c37380570386) (w 0x2c3c10d819f08f2 0x94c0018a6517c2 0x15e0038a85025e 0x23c202ec10b00c9)) (q (w 0x180c26d4079833e 0x2741c58cd506f2 0x15c415408187d2 0x1a5408040898fde) (w 0x1040b8408b8116 0x754011818d0126 0x54403883568137 0x137c24280d71a46)))))) (q (q (q (q (q (w 0x754291818d01b6 0x2741e68054813b 0x5a04ec29104ee 0x137c4fb8071012e) (w 0x1ac0a9815904f6 0x754291818d01b6 0x2741c6829104ee 0x5e01b809b000e)) (q (w 0x6641e6809b006d 0x5e01b88cd002e 0x13d201bc045104d 0x146c07e814b0a4a) (w 0xdc1e680458046 0x10042534037802e 0x21ca035c0070626 0xdc022806b01fe))) (q (q (w 0x5c02283cd002e 0x3f401980da806f 0x5e00b80370a36 0x2c4081806d0025) (w 0xce6c48521016e 0x25405784b90481 0x5b40e4803105c6 0x1c03e80b3072a)) (q (w 0x2e402840318132 0x6f401888e4806f 0x1aea018c00707a2 0x128447286770116) (w 0x220c41a80030062 0xc600385411156 0x111a000c3d10001 0x2f144338bc705ea)))) (q (q (q (w 0x1afc4598003024a 0x1c0df8b3b1116 0x94c09482d6808b 0x2a6a035c0070006) (w 0x21e41f7867309a2 0x1141e8810500d6 0x24ec48585590002 0x15ec59d8c290062)) (q (w 0x6fc48485410792 0x600b8019002e 0x96c00183ef032d 0x1c3f787e70fda) (w 0x2ce404f869c8033 0x41e480190706 0x13444b74001802e 0x1a341f783d10ce6))) (q (q (w 0x44738801051a 0x601b8051002e 0x4d422483cf01ed 0x400b80071b12) (w 0x4c08581388033 0x3a402a83ef09a2 0x6413b83cf07a2 0x3c4304019802e)) (q (w 0x641e783d10792 0x44668001002e 0x663388006801f 0x400b800f01dd) (w 0x401980068003 0x52a000c0010056 0xc680400f87a2 0x26408d8b4d1572))))) (q (q (q (q (w 0xf440b44031800e 0x9c23384d5090a 0x146c01180db022e 0xf541e08860804f) (w 0x2c1c5768ab70792 0xf3c00386a310e6 0x5c01385350a8e 0x1c6c4800101fe)) (q (w 0x9c00084a6804f 0x454007879c804f 0x9c05c8017006a 0x5c007868e8067) (w 0x3e000851b004e 0xd65a983d10235 0xd432a83d10061 0x8c00b800f0a8e))) (q (q (w 0xcc000802701fe 0x3e00084a7000e 0x5c1e883cf0279 0x209c0de885e802f) (w 0x233400b800e8047 0xbc0ab400f801e 0x436c800e802f 0x3e01180068003)) (q (w 0x21c13a80770539 0x514171806105ba 0xcd400081c9017a 0x3a40cc4023800e) (w 0x9c1e68022804f 0x162011c04d04ae 0x8c1e581c9028a 0x8e0138257009a)))) (q (q (q (w 0xde4008817b0b51 0x75c0114011828a 0xa6c1e681448047 0x7041ea8aa3048e) (w 0x1340ea83a10092 0x8c0138257066a 0xf3c013402383ae 0x104a011c023004f)) (q (w 0xe5402e832b020e 0xc0432f82731b7e 0x21cc02a800304a6 0x209c42f88650fd6) (w 0xbe00380010f66 0x196c2dc81df15c9 0x2fc53c882f0cbe 0x29945898aa3148a))) (q (q (w 0x741ea83ed0a6a 0x1c00080650826 0x136c1e281c90112 0x136a00ec00101a6) (w 0x1241e6801d072a 0xbc37283bd05c2 0x374481401d8752 0x75c00e8199079a)) (q (w 0x30a432f8c70803b 0x21943f580030aa2 0x218c3d9882710be 0x406983cf000e) (w 0x76011801d0772 0xbe59181690f39 0x58c01781210195 0x4dc44c80070126)))))))) (q (q (q (q (q (w 0x12403d804f078a 0x40c681d5026a 0x3a40eb83cd0dca 0x240a00ec01d0046) (w 0x230c1e680dd19ce 0x1c000801d0332 0x5dc432401d804e 0x9e00380010047)) (q (w 0x18403b84b91541 0x2f404881c902be 0xcf41e68007028a 0xe2c12b804d066a) (w 0x5240008015004e 0x9e0eb801d04ee 0x21aa018c12b00b1 0x443280751806))) (q (q (w 0x2942424033800e 0xe5400580130142 0x20c44940358002 0x221402940378002) (w 0x1c4ba87bb0876 0xf1402380370106 0x137c29a835f0d46 0xf1404187ee806f)) (q (w 0x34c01a84df006e 0xf3c00e80330002 0x2c00940358066 0xf3c0e48020808b) (w 0x8600e8033006a 0xf3c32380370089 0x8448187ff01a6 0xf3400e80330002)))) (q (q (q (w 0x8c0cc40218066 0x1041714023800e 0x72420984bb010e 0xe340ea84db072a) (w 0xf340008023079e 0x7400080210046 0x343430e8c2c803b 0x1a445d87cb17da)) (q (w 0x1a8c4eb8c110b16 0x1c32a80011b5a 0x15a00ec027003a 0x16a010c00700be) (w 0x584302803102de 0x18dc31e82770942 0x8e003801d0002 0x8c1e6801d0c6d))) (q (q (w 0x1fac241886a8047 0x4432851310be 0x9d40e24027800e 0xfdc03780870532) (w 0x5141d081d508d2 0x11a2018c0070636 0x15ec43081b507de 0xce01885410792)) (q (w 0x21840ea83090cc1 0x18b41e383d114a6 0x132428983a10066 0x15d2019c00110ca) (w 0x7c29a857b0182 0x7e09a87b303aa 0x219c1a384710259 0x1c14478871713e2))))) (q (q (q (q (w 0x7c2a0857b0372 0x34460a82531cc2 0xcc02a88270756 0x144c2648027026a) (w 0x43d9886510be 0x7e0038023003a 0x514171808d0f2d 0xc6c000813109a2)) (q (w 0x41e2889307de 0x5140f882e2804f 0x15d2019c4d10636 0xd62648c090086) (w 0x186433f864d063e 0x226426482770066 0xde00383c50906 0xcc033808f15fd))) (q (q (w 0xde17080371a42 0x38c0dd81a11261 0xbac01a84e31236 0xb8c30c80670d0a) (w 0xfdc05f81d9010e 0xb8433a8001006e 0x132418d814504ee 0xa0401987ee806b)) (q (w 0xb44099820a806f 0x10e04783c50fde 0xb8c01b808707ed 0x51401380350086) (w 0x9e1e783cd0636 0x1fcc43e8021105d 0x8441a40358002 0x1c0008cf50906)))) (q (q (w 0x178461188828043 0x132417080010042 0x33d40138035000e 0x1e2010c2e10002) (w 0x17c5f08a651cc2 0x1f9c60a803784a6 0x132401080070fda 0xb8467a8027006a)) (w 0x8c00e800101a6 0x21803e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,201),(1,544996034964021289),(2,11953886520516564033606),(3,102),(4,594271671789547818252545605684),(5,74961518284302938318577692),(6,1327148),(7,55012766377006727395418164),(8,842266049855717404),(9,1327236),(10,12282306713),(11,2292184664664308051724585161441286),(12,842274297670336638),(13,842273746973982748),(14,136351522480225),(15,9150404814656286498868),(16,9150404814658367070305),(17,136351522357345),(18,15570640940),(20,98963563479069),(21,2039961),(22,55617339998826774261727276),(23,918826693832310824),(24,6715376035288398004252),(25,8707718989535787712540),(27,20937795384980048262179639526517186566),(28,128658430795820),(29,181),(30,1080948029651255324),(32,1351724),(37,16712016041),(47,544992183720534057),(49,16711581748),(52,60452489658759507140681768),(57,61579094040620),(59,900803498022609028),(63,855786745819889816),(64,9150427334306912018460),(66,6494019616052100538412),(73,923325894473646108),(80,13758652460),(81,7516979240),(83,900786450424209433),(86,101708382666759),(97,10805313564),(98,129208186863660),(100,396356904080908305),(104,508960089106128937),(105,9150485864056416378969),(118,98963563479085),(126,14831845404),(161,9187307307807158878252),(162,11342749740),(164,136351723749416),(167,7010591510957118398508),(170,824251648997425180),(171,279807698323239254125569097734),(176,9150666052577034305639),(198,10268876828),(204,12080578612),(205,21103969159436033373218885482261381126),(222,4686017992406457573417),(227,69826371133531),(234,10805780508),(236,10805714972),(237,990901875627327541),(240,10805780576),(294,572019281995571235),(296,842273745900666924),(300,10846928735012546469922),(307,74961518104141355668570140),(314,100067035111527),(317,842274297670336615),(351,855784545857044524),(368,12214247431),(386,9150485880551171358823),(397,11879653420),(402,572019281995604009),(444,11678261276),(457,16711630906),(479,810704562675048500),(480,129205368479788),(502,12819325072),(503,12819325054),(506,12819292286),(511,102265856106536),(512,572019281995628589),(555,455617247499285302854078357577),(561,98967321157672),(564,855776848671612972),(578,1917132),(583,109963645616181),(584,2039934),(586,8855337975371818467431),(595,1032288),(603,54406347905148820314898484),(616,104466155331628),(630,3800358072196287201305),(680,436897547735506969),(696,98963563479092),(709,67077793390669),(731,74962034612990817195098140),(737,3246955748884884955141),(741,842242402503852049),(756,572010484828921881),(863,16107044904),(869,2039867),(876,2039904),(877,1974368),(884,16711630901),(888,1841997538375368710),(896,1765436344710070278),(944,1769972933713297474),(945,3252549),(952,1783483732595408962),(1036,4464472393944773500953),(1098,572019281995980887),(1101,163424407381515613989675089924),(1144,38083487868848175575072774),(1166,262470491963644302907209203716),(1178,109961364316249),(1180,495452590436704297),(1210,12482953269),(1267,19042721724462630468452358),(1273,4169401049959085973529),(1279,104465953980465),(1295,4169401060404647690265),(1324,572019281995718711),(1325,12483231797),(1327,455617247499249268558494621769),(1330,463904850171043881),(1340,8523710556),(1398,572024230469492798),(1417,8523726910),(1424,572024230469492830),(1441,495452590436966473),(1520,463901001746030614),(1521,837726160439271482),(1523,463919145969852438),(1546,508963388110790697),(1554,34155954829757059216777233),(1595,4685981958111478079561),(1616,69826572509246),(1680,102266795638837),(1731,72542928694232192385818678),(1750,7382818883),(1758,15052975561944064507934),(1781,62129588461638),(1813,4685981958108659130390),(1841,508963387439702057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2443309 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xf3c013c3cd0061 0x67c2e588f08063 0x2f8453286571126 0xf341e7800300be) (w 0x1c000887d105e 0x634049802e8007 0xffc0ea83ef09a2 0xfbc268800c805f)) (q (w 0x348401b8006801b 0xb840178c15001a 0xf3c1e680070992 0x8401882e10006) (w 0xe011801d003e 0xb429a800b00ed 0x6d40ec8379143e 0xf1c0a2831b0826))) (q (q (w 0x13242a8808110c2 0x741fa88650fd6 0xc00a80d30716 0x552005c0230002) (w 0x2c001801d079a 0x22005c00b079e 0x2c33a8865077e 0x2600380230002)) (q (w 0x123c006c3f500fd 0x2f8c4f940158002 0xf14003882b0fde 0x740048015001a) (w 0x26011800b0006 0x21841e481d5029d 0x219441380d10032 0x561c683f50002)))) (q (q (q (w 0xf340ea838d029d 0x541e7801987ea 0x8c00e800b0012 0x418240038006) (w 0x296a004c0070006 0x240a48277001a 0x260018199003a 0x312005c027107d)) (q (w 0x7540c685b70082 0x19d4005827702c2 0x641e680070002 0xc0cc801d079e) (w 0x36f2001c0090046 0xc540d1852d0de2 0x2bb45908a79061a 0x1c31686a30802))) (q (q (w 0x2e1ea84688013 0x3635f80030db5 0x5c44c86190065 0x30c15f888314b2) (w 0xf5441a87cb0caa 0x68c1e780071942 0x19543518ca10d86 0xc3e58009000e)) (q (w 0x115a004c00d10d6 0x2f9c092885f0716 0x24d443288270fd6 0x1200ac0070002) (w 0x1d8c0ed843b099a 0x1874315819b0ee2 0x3f43518001002e 0xf5418d8413015a))))) (q (q (q (q (w 0x1c06186551626 0x279c06485c2800b 0x16241e282f11136 0x2f9c5a185c1023e) (w 0x143f6887d0876 0x30c20982bf015a 0x2c4c1ea831b1b5a 0x2c842af855d0caa)) (q (w 0x1c00089350d46 0x340018015079e 0x18ac3b040058012 0xbc412c81570e5a) (w 0x170409281230b12 0x22545f38b431bd6 0x1eac3f38b130876 0x19546d68005105e))) (q (q (w 0x40048935001a 0xf3400a4005800e 0x1600680050012 0x2e003800b1941) (w 0xd9c414838d14bd 0x10ec5768be70b82 0x1a8c005882f0a1a 0x28c00386550002)) (q (w 0xf544ff400b83c2 0x1c35184b70802 0x2c0f083a1079a 0x1400584630146) (w 0x2392002c0030012 0x1fc2004c0030db6 0x284009400b814e 0x25d41e084850072)))) (q (q (q (w 0x5841ea886b079a 0x9dc00486751942 0x260038001000a 0x1ca006c0030ae1) (w 0x341e6800d0006 0x1c042618760801b 0x309440c8deb1cc6 0x1ecc43287eb0876)) (q (w 0x279a009c007126a 0x30945f38e63007e 0x3f41e281db0876 0x32840de89350006) (w 0x2c842ae855f0026 0x2c004800d0d46 0xf3c0038001000a 0x2c842ae855f0026))) (q (q (w 0x1a8c0058009001a 0x2600380050002 0x3b401486db0079 0x3633a803c8017) (w 0x3c12888610792 0x32007c00b04ee 0xc94005800f079e 0x2400280030016)) (q (w 0x1600184a7000e 0xf3c1e680fd04cd 0x2600280030332 0xc00483cf0185) (w 0x22ea001c0050332 0x1600087f30bd2 0x195412681c71239 0x12c0124009800e)))))) (q (q (q (w 0x2c27680688017 0x436b8d87069e 0x2e003800300c6 0xa8c13a808507d9) (w 0x51400881430826 0x1c02583a30636 0x241068350801b 0x3e351858a8013)) (q (w 0xcec00485871271 0x47400780070caa 0x2c00680691c56 0x1fdc45587cb12ea) (w 0x18c6c3800518ee 0x400186d7092a 0xc03183cf000e 0xc1e680628003))) (q (q (w 0x6c37440018002 0xe4a002c00300c6 0xf3c00286cb04f6 0xc0318001071e) (w 0xc03183cd000e 0xc01580030db2 0x1d80030922 0x0)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h52 h58 h59 h62 h64 h73 h96 h105 h107 h109 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u126 := (R u62 Z3158 62)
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
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2443309 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3957,(R u1 Z3 1),(R u1 Z3 1)⟩,Z868,Z1595,Z2699⟩,⟨⟨(R Z272 u5 5),Z4040,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1892 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z466 u42 42),Z4161,(R Z466 u42 42),(R Z466 u42 42)⟩,(R u71 Z1172 71),(R (R (R Z2194 u41 41) u59 59) u171 171),Z3384⟩,⟨Z687,(R (R Z1393 u89 89) u123 123),(R u57 Z2490 57),Z3743⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3977,(R u1 Z44 1),(R u1 Z44 1)⟩,Z894,(R Z1734 u42 42),Z2760⟩,⟨⟨(R u7 Z311 7),Z4061,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1021,(R u101 Z1935 101),(R (R Z3102 u122 122) u123 123)⟩,⟨Z499,Z1212,(R u106 Z2263 106),Z3473⟩,⟨(R u7 Z723 7),(R u96 Z1437 96),Z2580,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3998,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z913,Z1791,Z2795⟩,⟨⟨(R u7 Z339 7),Z4110,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1075 u69 69),Z2022,Z3231⟩,⟨(R (R Z569 u28 28) u140 140),(R u57 Z1245 57),(R u62 Z2345 62),Z3546⟩,⟨Z773,(R u30 Z1505 30),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3913⟩⟩,⟨⟨⟨Z164,Z4018,Z164,Z164⟩,Z945,Z1857,Z2829⟩,⟨⟨(R u71 Z370 71),(R Z4141 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1127 u94 94),Z2056,Z3318⟩,⟨(R Z623 u5 5),Z1352,Z2404,Z3633⟩,⟨(R u96 Z803 96),Z1571,Z2682,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3962,(R u1 Z15 1),(R u1 Z15 1)⟩,Z876,(R u128 (R u96 Z1641 96) 128),(R u37 Z2712 37)⟩,⟨⟨Z288,Z4045,Z288,Z288⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u37 Z1906 37),(R u128 Z2893 128)⟩,⟨Z480,Z1182,Z2229,Z3390⟩,⟨(R Z701 u94 94),Z1424,(R u57 Z2503 57),Z3754⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3982,(R u65 Z64 65),(R u65 Z64 65)⟩,Z901,(R u106 Z1752 106),Z2766⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4082,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1046 u5 5),(R u101 Z1941 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z509,Z1220,Z2269,Z3495⟩,⟨(R u71 Z739 71),Z1444,(R Z2590 u113 113),Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4003,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z918,Z1818,(R Z2804 u126 126)⟩,⟨⟨(R u7 Z343 7),(R Z4117 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u30 Z1091 30),Z2028,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z579,(R u57 Z1254 57),(R u106 Z2368 106),Z3601⟩,⟨Z785,(R u62 (R u30 Z1510 30) 62),(R Z2643 u113 113),Z3920⟩⟩,⟨⟨⟨Z181,Z4024,Z181,Z181⟩,Z952,Z1867,Z2839⟩,⟨⟨(R u1 Z395 1),(R Z4146 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1137 7),(R u106 (R u105 Z2145 105) 106),Z3323⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2434 u107 107) u109 109),Z3645⟩,⟨(R u1 Z814 1),(R u96 Z1580 96),Z2687,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3968,(R u65 Z22 65),(R u65 Z22 65)⟩,Z880,(R u128 (R u96 Z1652 96) 128),(R u101 Z2729 101)⟩,⟨⟨Z292,Z4051,Z292,Z292⟩,Z1000,(R u37 Z1910 37),Z2908⟩,⟨(R u106 Z484 106),Z1194,Z2233,Z3417⟩,⟨Z705,Z1428,Z2548,Z3774⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3988,(R u65 Z68 65),(R u65 Z68 65)⟩,Z905,(R u106 Z1756 106),(R u62 Z2771 62)⟩,⟨⟨(R u71 Z322 71),Z4093,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1051,(R u37 (R u7 Z1971 7) 37),(R u57 Z3123 57)⟩,⟨(R (R Z541 u73 73) u107 107),Z1224,(R u37 Z2291 37),Z3505⟩,⟨(R u71 Z748 71),(R u30 Z1450 30),Z2594,Z3902⟩⟩,⟨⟨⟨Z155,(R Z4009 u107 107),Z155,Z155⟩,Z924,Z1831,Z2808⟩,⟨⟨(R u71 Z362 71),Z4122,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1105,Z2033,(R u128 (R u96 Z3297 96) 128)⟩,⟨Z594,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2383,Z3606⟩,⟨(R u96 Z794 96),(R u62 (R u30 Z1520 30) 62),Z2674,Z3927⟩⟩,⟨⟨⟨Z185,Z4029,Z185,Z185⟩,Z964,(R u37 Z1873 37),Z2856⟩,⟨⟨Z440,Z4150,Z440,Z440⟩,(R u7 Z1146 7),(R u106 Z2154 106),Z3328⟩,⟨(R u30 Z664 30),(R (R Z1367 u59 59) u155 155),Z2444,Z3665⟩,⟨(R Z833 u145 145),(R u96 Z1584 96),Z2691,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3973,(R u1 Z37 1),(R u1 Z37 1)⟩,Z885,(R u37 (R u1 Z1678 1) 37),Z2753⟩,⟨⟨(R Z298 u69 69),(R Z4057 u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1017,(R Z1931 u166 166),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨Z493,(R Z1203 u32 32),Z2243,Z3430⟩,⟨(R u7 Z716 7),(R u96 Z1432 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3824⟩⟩,⟨⟨⟨Z87,Z3993,Z87,Z87⟩,Z909,Z1765,Z2783⟩,⟨⟨(R u71 Z331 71),Z4104,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1060,(R u101 (R u71 Z1997 71) 101),(R u62 (R u30 Z3178 30) 62)⟩,⟨Z548,Z1231,Z2333,Z3522⟩,⟨Z762,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2613,Z3906⟩⟩,⟨⟨⟨Z159,Z4013,Z159,Z159⟩,Z938,(R (R Z1844 u52 52) u164 164),Z2815⟩,⟨⟨(R u71 Z366 71),Z4127,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1112,Z2050,(R u128 (R u96 Z3309 96) 128)⟩,⟨Z598,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2389,Z3611⟩,⟨(R u96 Z798 96),Z1565,Z2678,Z3931⟩⟩,⟨⟨⟨Z190,Z4034,Z190,Z190⟩,Z971,(R u37 Z1880 37),Z2863⟩,⟨⟨Z452,Z4155,Z452,Z452⟩,(R u71 Z1163 71),Z2179,Z3359⟩,⟨Z679,(R (R Z1389 u89 89) u123 123),(R (R Z2460 u64 64) u176 176),Z3689⟩,⟨(R (R Z859 u89 89) u113 113),(R u96 Z1589 96),Z2695,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3959,(R u1 Z5 1),(R u1 Z5 1)⟩,Z871,Z1597,Z2700⟩,⟨⟨Z284,(R Z4042 u107 107),Z284,Z284⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1896 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z477,Z4162,Z477,Z477⟩,(R u71 Z1174 71),(R (R Z2195 u59 59) u171 171),Z3385⟩,⟨Z696,(R u96 Z1421 96),(R u57 Z2493 57),Z3746⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3979,(R u1 Z45 1),(R u1 Z45 1)⟩,Z895,(R Z1737 u42 42),(R u62 Z2762 62)⟩,⟨⟨(R u7 Z314 7),Z4062,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1022,(R u101 Z1938 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z500,(R u96 Z1213 96),(R u106 Z2264 106),Z3488⟩,⟨(R u7 Z725 7),(R u96 Z1438 96),Z2583,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3999,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z914,(R (R Z1813 u97 97) u107 107),Z2798⟩,⟨⟨(R u7 Z340 7),Z4111,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1076,Z2023,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z570 u28 28) u140 140),(R u57 Z1248 57),(R u62 Z2349 62),Z3550⟩,⟨Z776,(R u30 Z1506 30),Z2630,Z3916⟩⟩,⟨⟨⟨Z178,Z4020,Z178,Z178⟩,Z947,Z1860,Z2832⟩,⟨⟨Z386,(R Z4142 u107 107),Z386,Z386⟩,(R Z1128 u94 94),Z2058,Z3319⟩,⟨(R Z625 u5 5),Z1353,Z2406,Z3635⟩,⟨(R u96 Z804 96),Z1572,Z2683,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3963,(R u1 Z16 1),(R u1 Z16 1)⟩,Z877,(R u128 (R u96 Z1642 96) 128),(R u37 Z2714 37)⟩,⟨⟨Z289,Z4046,Z289,Z289⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u37 Z1907 37),(R u128 Z2896 128)⟩,⟨(R u106 Z481 106),Z1183,Z2230,Z3412⟩,⟨(R Z702 u94 94),(R u96 Z1425 96),Z2511,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3983,(R u65 Z65 65),(R u65 Z65 65)⟩,Z902,(R u106 Z1753 106),(R u62 Z2767 62)⟩,⟨⟨(R u71 Z319 71),(R Z4087 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1047 u5 5),Z1957,(R u57 Z3116 57)⟩,⟨Z512,Z1221,(R Z2274 u107 107),Z3496⟩,⟨(R u71 Z742 71),Z1447,(R (R Z2591 u113 113) u122 122),Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4005,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z919,Z1819,(R Z2805 u126 126)⟩,⟨⟨(R u7 Z344 7),Z4118,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u30 Z1094 30),Z2029,(R u128 Z3245 128)⟩,⟨Z580,Z1288,(R u106 Z2373 106),Z3602⟩,⟨(R u96 Z787 96),(R u30 Z1517 30),(R (R Z2644 u113 113) u123 123),(R Z3923 u107 107)⟩⟩,⟨⟨⟨Z182,(R Z4026 u107 107),Z182,Z182⟩,Z954,Z1868,Z2843⟩,⟨⟨(R u1 Z398 1),Z4147,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1139 7),(R u106 (R u105 Z2147 105) 106),Z3324⟩,⟨Z652,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2435,Z3651⟩,⟨(R u1 Z817 1),(R u96 Z1581 96),Z2688,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3969,(R u65 Z26 65),(R u65 Z26 65)⟩,Z882,(R u96 (R Z1653 u94 94) 96),(R u101 Z2736 101)⟩,⟨⟨Z293,Z4053,Z293,Z293⟩,Z1001,(R u37 Z1911 37),(R u57 Z2923 57)⟩,⟨(R u106 Z485 106),Z1195,Z2240,Z3424⟩,⟨(R u7 Z710 7),Z1429,Z2560,Z3816⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3989,(R u65 Z69 65),(R u65 Z69 65)⟩,Z906,Z1757,(R u62 Z2773 62)⟩,⟨⟨(R u71 Z327 71),Z4095,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1054,(R u37 (R u7 Z1973 7) 37),(R u62 Z3166 62)⟩,⟨(R (R Z545 u73 73) u107 107),(R u96 Z1225 96),(R (R Z2299 u41 41) u173 173),Z3506⟩,⟨Z754,(R Z1473 u157 157),Z2606,Z3903⟩⟩,⟨⟨⟨Z156,Z4010,Z156,Z156⟩,Z926,(R (R Z1839 u52 52) u164 164),Z2810⟩,⟨⟨(R u71 Z363 71),Z4123,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1106,Z2034,(R u128 (R u96 Z3299 96) 128)⟩,⟨Z595,Z1328,Z2385,Z3608⟩,⟨Z795,(R (R u30 Z1521 30) u32 32),Z2675,Z3928⟩⟩,⟨⟨⟨Z187,Z4030,Z187,Z187⟩,Z966,(R u37 Z1874 37),Z2858⟩,⟨⟨Z441,Z4152,Z441,Z441⟩,(R u7 Z1148 7),(R u106 Z2161 106),Z3351⟩,⟨(R u30 Z668 30),Z1373,Z2450,Z3666⟩,⟨(R u65 Z840 65),(R u96 Z1585 96),Z2692,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3974,(R u1 Z38 1),(R u1 Z38 1)⟩,Z889,Z1712,Z2754⟩,⟨⟨(R u7 Z304 7),Z4058,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1018,(R u101 Z1932 101),Z3052⟩,⟨Z494,(R Z1206 u32 32),(R u106 Z2260 106),Z3443⟩,⟨(R u7 Z719 7),(R u96 Z1433 96),(R (R Z2566 u58 58) u178 178),Z3825⟩⟩,⟨⟨⟨Z88,Z3994,Z88,Z88⟩,Z910,Z1773,Z2786⟩,⟨⟨(R u71 Z332 71),(R Z4106 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1064,(R u101 (R u71 Z1999 71) 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z551,(R u57 Z1239 57),(R u62 Z2339 62),Z3524⟩,⟨Z765,(R (R Z1497 u94 94) u125 125),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3907⟩⟩,⟨⟨⟨Z160,Z4014,Z160,Z160⟩,Z940,Z1850,Z2817⟩,⟨⟨(R u71 Z367 71),Z4130,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1123 u94 94),Z2051,(R u128 (R u96 Z3310 96) 128)⟩,⟨Z599,(R (R Z1338 u89 89) u122 122),Z2392,Z3612⟩,⟨(R u96 Z800 96),Z1566,Z2679,Z3932⟩⟩,⟨⟨⟨Z191,Z4036,Z191,Z191⟩,Z973,(R u37 Z1882 37),Z2869⟩,⟨⟨Z454,Z4157,Z454,Z454⟩,(R u71 Z1167 71),Z2188,Z3372⟩,⟨Z680,(R (R Z1390 u89 89) u123 123),(R (R Z2461 u64 64) u176 176),Z3690⟩,⟨Z864,Z1590,Z2696,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3960,(R u1 Z6 1),(R u1 Z6 1)⟩,Z873,(R u96 Z1638 96),(R u37 Z2703 37)⟩,⟨⟨Z285,Z4043,Z285,Z285⟩,(R (R Z993 u52 52) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z478,Z4164,Z478,Z478⟩,(R u71 Z1175 71),Z2223,Z3386⟩,⟨(R Z699 u94 94),Z1422,(R u57 Z2497 57),Z3752⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3980,(R u65 Z62 65),(R u65 Z62 65)⟩,Z897,(R u106 Z1749 106),(R u62 Z2764 62)⟩,⟨⟨(R u7 Z315 7),Z4064,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1023,(R u101 Z1939 101),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z503,(R u96 Z1217 96),(R u106 Z2265 106),Z3491⟩,⟨(R Z728 u143 143),(R u96 Z1439 96),(R (R Z2588 u113 113) u122 122),Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4000,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z916,(R Z1814 u97 97),(R Z2800 u126 126)⟩,⟨⟨(R u7 Z341 7),Z4113,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u30 Z1087 30),Z2025,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z571 u28 28) u140 140),(R u57 Z1250 57),(R Z2351 u42 42),Z3598⟩,⟨(R Z779 u32 32),(R u62 (R u30 Z1507 30) 62),(R (R Z2641 u113 113) u123 123),Z3918⟩⟩,⟨⟨⟨Z179,Z4022,Z179,Z179⟩,Z948,Z1865,Z2833⟩,⟨⟨(R u1 Z389 1),(R Z4143 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1129,Z2060,Z3321⟩,⟨Z628,Z1355,Z2408,Z3639⟩,⟨Z806,(R Z1574 u32 32),Z2685,Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3964,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z878,(R u128 (R u96 Z1650 96) 128),(R u37 Z2716 37)⟩,⟨⟨Z290,Z4047,Z290,Z290⟩,Z997,(R u37 Z1908 37),(R u128 Z2902 128)⟩,⟨(R u106 Z482 106),Z1186,Z2231,Z3413⟩,⟨(R Z703 u94 94),(R u96 Z1426 96),Z2541,Z3757⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3985,(R u65 Z66 65),(R u65 Z66 65)⟩,Z903,Z1754,(R u62 Z2768 62)⟩,⟨⟨(R u71 Z320 71),Z4089,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1049 u5 5),Z1958,(R u57 Z3117 57)⟩,⟨Z515,(R u96 Z1222 96),(R u37 Z2278 37),Z3500⟩,⟨(R u71 Z745 71),(R u30 Z1448 30),(R (R Z2592 u113 113) u122 122),Z3900⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,Z921,Z1822,Z2806⟩,⟨⟨(R Z360 u136 136),Z4119,(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z1099 u150 150),Z2030,(R u128 Z3246 128)⟩,⟨Z581,(R u30 Z1293 30),(R (R Z2379 u109 109) u126 126),Z3603⟩,⟨(R u96 Z790 96),(R u62 (R u30 Z1518 30) 62),(R Z2645 u123 123),(R Z3924 u107 107)⟩⟩,⟨⟨⟨Z183,Z4027,Z183,Z183⟩,Z958,Z1869,Z2850⟩,⟨⟨(R u1 Z401 1),Z4148,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1143 7),(R u106 (R u105 Z2148 105) 106),Z3325⟩,⟨(R u30 Z655 30),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2437,Z3661⟩,⟨(R u1 Z823 1),(R u96 Z1582 96),Z2689,Z3943⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3970,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z883,(R u37 (R u1 Z1666 1) 37),(R u101 Z2742 101)⟩,⟨⟨(R Z295 u69 69),Z4054,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1004,(R u37 Z1912 37),(R u57 Z2925 57)⟩,⟨(R u106 Z486 106),Z1198,Z2241,Z3425⟩,⟨(R u7 Z713 7),Z1430,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3991 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,Z907,(R u106 Z1758 106),Z2776⟩,⟨⟨(R u71 Z328 71),Z4097,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1056,(R u37 (R u7 Z1974 7) 37),(R u62 (R u30 Z3167 30) 62)⟩,⟨Z546,(R u96 Z1226 96),Z2329,Z3519⟩,⟨Z758,Z1487,Z2607,Z3904⟩⟩,⟨⟨⟨Z157,Z4011,Z157,Z157⟩,Z932,(R (R Z1842 u52 52) u164 164),Z2811⟩,⟨⟨(R u71 Z364 71),Z4125,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1108,Z2048,(R u128 (R u96 Z3300 96) 128)⟩,⟨Z596,(R (R Z1335 u89 89) u94 94),Z2386,Z3609⟩,⟨(R u96 Z796 96),Z1553,Z2676,Z3929⟩⟩,⟨⟨⟨Z188,Z4031,Z188,Z188⟩,Z969,(R u37 Z1876 37),Z2859⟩,⟨⟨Z443,Z4153,Z443,Z443⟩,(R u7 Z1149 7),(R (R u106 Z2169 106) u122 122),Z3352⟩,⟨(R u30 Z671 30),Z1384,(R (R Z2456 u64 64) u176 176),Z3668⟩,⟨(R u65 Z843 65),(R u96 Z1586 96),Z2693,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3975,(R u1 Z39 1),(R u1 Z39 1)⟩,Z891,Z1724,(R u62 Z2755 62)⟩,⟨⟨(R u7 Z305 7),Z4059,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1019,(R u101 Z1933 101),(R u128 Z3095 128)⟩,⟨Z496,Z1209,(R u106 Z2261 106),Z3445⟩,⟨(R u7 Z720 7),Z1434,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3995,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z911,Z1787,Z2791⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4108,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1067,(R u101 (R u71 Z2000 71) 101),Z3211⟩,⟨Z555,(R u57 Z1242 57),(R u62 Z2343 62),Z3525⟩,⟨Z769,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3908⟩⟩,⟨⟨⟨Z161,Z4016,Z161,Z161⟩,Z943,Z1854,Z2821⟩,⟨⟨(R u71 Z368 71),Z4131,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1124 u94 94),Z2054,(R u128 (R Z3311 u126 126) 128)⟩,⟨(R Z620 u5 5),(R (R (R Z1339 u89 89) u94 94) u122 122),Z2394,Z3613⟩,⟨(R u96 Z801 96),Z1568,Z2680,Z3933⟩⟩,⟨⟨⟨Z247,Z4038,Z247,Z247⟩,Z976,(R u37 (R Z1888 u5 5) 37),Z2875⟩,⟨⟨(R Z462 u42 42),Z4158,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u71 Z1169 71),(R (R (R Z2191 u41 41) u59 59) u171 171),Z3373⟩,⟨Z682,(R (R Z1391 u89 89) u123 123),(R u128 Z2473 128),Z3691⟩,⟨Z865,Z1592,Z2697,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3961,(R u1 Z7 1),(R u1 Z7 1)⟩,Z875,(R u128 (R u96 Z1639 96) 128),(R u37 Z2706 37)⟩,⟨⟨Z287,Z4044,Z287,Z287⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z1905,(R u128 Z2887 128)⟩,⟨⟨(R u106 Z479 106),Z4166,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1177,Z2228,Z3388⟩,⟨Z700,Z1423,(R u57 Z2499 57),Z3753⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3981,(R u65 Z63 65),(R u65 Z63 65)⟩,Z899,Z1750,Z2765⟩,⟨⟨(R u7 Z316 7),Z4079,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1044 u5 5),(R u101 Z1940 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z505,(R u96 Z1219 96),Z2267,Z3493⟩,⟨(R u71 Z736 71),Z1440,(R (R Z2589 u113 113) u122 122),Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4001,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z917,(R (R Z1817 u97 97) u107 107),(R Z2801 u126 126)⟩,⟨⟨(R u7 Z342 7),(R Z4116 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u30 Z1090 30),Z2026,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z572 u28 28) u140 140),(R u57 Z1251 57),(R u106 Z2366 106),Z3599⟩,⟨(R Z782 u32 32),(R u62 (R u30 Z1509 30) 62),(R (R Z2642 u113 113) u123 123),Z3919⟩⟩,⟨⟨⟨Z180,Z4023,Z180,Z180⟩,Z950,Z1866,Z2837⟩,⟨⟨(R u1 Z392 1),(R Z4144 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1135 7),Z2061,Z3322⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1358,(R (R Z2430 u107 107) u109 109),Z3644⟩,⟨Z811,(R Z1577 u32 32),Z2686,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3966,(R u65 Z19 65),(R u65 Z19 65)⟩,Z879,(R u128 (R u96 Z1651 96) 128),(R Z2722 u181 181)⟩,⟨⟨Z291,Z4049,Z291,Z291⟩,Z999,(R u37 Z1909 37),(R u128 Z2903 128)⟩,⟨Z483,Z1189,Z2232,Z3415⟩,⟨(R Z704 u94 94),(R u96 Z1427 96),Z2547,Z3767⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3987,(R u65 Z67 65),(R u65 Z67 65)⟩,Z904,(R u106 Z1755 106),(R u62 Z2770 62)⟩,⟨⟨(R u71 Z321 71),Z4091,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1050,(R u37 (R u7 Z1962 7) 37),(R u57 Z3118 57)⟩,⟨Z525,(R u96 Z1223 96),(R u37 Z2290 37),Z3501⟩,⟨(R u71 Z746 71),(R u30 Z1449 30),(R Z2593 u122 122),Z3901⟩⟩,⟨⟨⟨Z153,Z4007,Z153,Z153⟩,Z922,Z1825,Z2807⟩,⟨⟨(R u71 Z361 71),Z4121,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1103,Z2031,(R (R Z3263 u123 123) u125 125)⟩,⟨Z593,(R u30 Z1305 30),Z2382,Z3604⟩,⟨Z791,(R u62 (R u30 Z1519 30) 62),(R (R Z2646 u113 113) u123 123),Z3926⟩⟩,⟨⟨⟨Z184,Z4028,Z184,Z184⟩,Z961,Z1870,Z2855⟩,⟨⟨(R (R Z410 u41 41) u137 137),Z4149,(R (R Z410 u41 41) u137 137),(R (R Z410 u41 41) u137 137)⟩,(R u7 Z1145 7),(R u106 (R u105 Z2152 105) 106),Z3327⟩,⟨(R u30 Z662 30),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2439,Z3663⟩,⟨(R u1 Z827 1),(R u96 Z1583 96),Z2690,Z3944⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3972 u107 107),Z35,Z35⟩,Z884,(R u37 (R u1 Z1672 1) 37),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z296 u69 69),Z4055,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1009,(R u37 Z1913 37),(R u57 Z2927 57)⟩,⟨(R Z487 u73 73),Z1201,Z2242,Z3427⟩,⟨(R u7 Z714 7),(R u96 Z1431 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3992,(R u65 Z71 65),(R u65 Z71 65)⟩,Z908,(R Z1761 u97 97),Z2780⟩,⟨⟨(R u71 Z330 71),Z4101,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1058,(R u101 (R u71 Z1988 71) 101),(R u62 (R u30 Z3168 30) 62)⟩,⟨Z547,(R u96 Z1228 96),(R u62 Z2332 62),Z3521⟩,⟨Z759,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2610,Z3905⟩⟩,⟨⟨⟨Z158,Z4012,Z158,Z158⟩,Z935,(R (R Z1843 u52 52) u164 164),Z2813⟩,⟨⟨(R u71 Z365 71),Z4126,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1109,Z2049,(R u128 (R u96 Z3308 96) 128)⟩,⟨Z597,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2388,Z3610⟩,⟨Z797,Z1564,Z2677,Z3930⟩⟩,⟨⟨⟨Z189,Z4033,Z189,Z189⟩,Z970,(R u37 Z1879 37),Z2862⟩,⟨⟨Z451,Z4154,Z451,Z451⟩,(R u71 Z1161 71),Z2177,Z3353⟩,⟨(R Z674 u142 142),(R Z1388 u89 89),(R (R Z2458 u64 64) u176 176),Z3670⟩,⟨(R u65 Z849 65),(R u96 Z1588 96),Z2694,(R Z3952 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3976,(R u1 Z43 1),(R u1 Z43 1)⟩,Z892,Z1728,(R u62 Z2758 62)⟩,⟨⟨(R u7 Z306 7),Z4060,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1020,(R u101 Z1934 101),(R u128 Z3096 128)⟩,⟨Z497,(R u96 Z1210 96),(R u106 Z2262 106),Z3469⟩,⟨(R u7 Z722 7),Z1436,Z2579,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3996,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z912,Z1788,Z2792⟩,⟨⟨Z334,Z4109,Z334,Z334⟩,(R Z1072 u69 69),Z2011,Z3226⟩,⟨Z557,(R u57 Z1244 57),Z2344,Z3545⟩,⟨Z771,(R (R Z1499 u89 89) u125 125),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3911⟩⟩,⟨⟨⟨Z163,Z4017,Z163,Z163⟩,Z944,Z1856,Z2824⟩,⟨⟨(R u71 Z369 71),(R Z4140 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1126 u94 94),Z2055,Z3317⟩,⟨(R Z621 u5 5),Z1341,Z2401,Z3632⟩,⟨Z802,Z1569,Z2681,Z3934⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4039,(R Z270 u5 5),(R Z270 u5 5)⟩,Z982,(R u101 Z1889 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z465 u42 42),Z4159,(R Z465 u42 42),(R Z465 u42 42)⟩,(R u71 Z1171 71),(R (R (R Z2193 u41 41) u59 59) u171 171),Z3382⟩,⟨Z683,(R Z1392 u123 123),Z2483,Z3696⟩,⟨Z866,Z1594,Z2698,Z3956⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
