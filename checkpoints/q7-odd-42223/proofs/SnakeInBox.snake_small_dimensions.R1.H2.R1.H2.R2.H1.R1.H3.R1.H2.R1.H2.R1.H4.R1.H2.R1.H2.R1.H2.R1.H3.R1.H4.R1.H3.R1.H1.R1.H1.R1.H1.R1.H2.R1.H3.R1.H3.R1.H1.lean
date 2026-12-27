import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s1662441 : Store4 := (node (node (node (node (node (lf 286725) (lf 35737416622125) (lf 13134550210374361710628) (lf 286725)) (node (lf 99516071190675) (lf 105016045559979) (lf 1666398938913718322) (lf 99516071190675)) (node (lf 12819112095) (lf 106115691372703) (lf 3416479) (lf 12819112095)) (node (lf 15369412773) (lf 15101206673) (lf 3424633) (lf 15369412773))) (node (node (lf 11074183301) (lf 3959873587) (lf 9076843046387410583718) (lf 11074183301)) (node (lf 47832447049751) (lf 68723570860085) (lf 16577650871) (lf 47832447049751)) (node (lf 106113677910173) (lf 1441187619047702560) (lf 3326247) (lf 106113677910173)) (node (lf 15637815461) (lf 1108003719927611542) (lf 94568469331996) (lf 15637815461))) (node (node (lf 112711552966797) (lf 103915996995733) (lf 16040943787) (lf 112711552966797)) (node (lf 10330320810210796666888) (lf 139101174472891) (lf 1711436586065690716) (lf 10330320810210796666888)) (node (lf 2617548835) (lf 9445602263833815416992) (lf 3391803) (lf 2617548835)) (node (lf 1053944579064422562) (lf 68725987057693) (lf 1884262) (lf 1053944579064422562))) (node (node (lf 1204243) (lf 9076626847213796245654) (lf 139104127393965) (lf 1204243)) (node (lf 981871590655615122) (lf 9298023808194401632412) (lf 9408965512754617893054) (lf 981871590655615122)) (node (lf 55528894275619) (lf 127556637982856) (lf 3342667) (lf 55528894275619)) (node (lf 3288719399) (lf 6913040483) (lf 3288719399) (lf 3288719399)))) (node (node (node (lf 1335443) (lf 106114751783085) (lf 1062977070778040484) (lf 1335443)) (node (lf 12147925139) (lf 9224227824150620029098) (lf 2023603) (lf 12147925139)) (node (lf 12819095703) (lf 105015911309487) (lf 3383707) (lf 12819095703)) (node (lf 1368103) (lf 1728659) (lf 3187075) (lf 1368103))) (node (node (lf 84122371432581) (lf 12148170899) (lf 15638257893) (lf 84122371432581)) (node (lf 100615985504407) (lf 35738221977629) (lf 8389615707) (lf 100615985504407)) (node (lf 123708011454623) (lf 106115691389089) (lf 3522861) (lf 123708011454623)) (node (lf 1044936279761125512) (lf 794649) (lf 1409068) (lf 1044936279761125512))) (node (node (lf 148437157003280) (lf 846777897163571348) (lf 68726792478821) (lf 148437157003280)) (node (lf 720660063086346376) (lf 103916399599773) (lf 140754468946156) (lf 720660063086346376)) (node (lf 11208532131) (lf 1876165) (lf 3375425) (lf 11208532131)) (node (lf 90673421238059478307602444) (lf 123710025195735) (lf 90673421238059478307602444) (lf 90673421238059478307602444))) (node (node (lf 1812127763) (lf 12416639157) (lf 1135037413930401964) (lf 1812127763)) (node (lf 88521223397525) (lf 35738356244511) (lf 141304224555201) (lf 88521223397525)) (node (lf 55528894275589) (lf 1794253) (lf 3424613) (lf 55528894275589)) (node (lf 7449468971) (lf 15772459235) (lf 7449468971) (lf 7449468971)))) (node (node (node (lf 2483200005) (lf 106114751766673) (lf 1892455) (lf 2483200005)) (node (lf 12147957909) (lf 9224227823600260169882) (lf 1859763) (lf 12147957909)) (node (lf 35736342749213) (lf 140200551866527) (lf 3293455) (lf 35736342749213)) (node (lf 15503515811) (lf 1720468) (lf 3416479) (lf 15503515811))) (node (node (lf 1122437) (lf 12550824099) (lf 7449976939) (lf 1122437)) (node (lf 118209782210711) (lf 68723839311901) (lf 17114833147) (lf 118209782210711)) (node (lf 123705863938193) (lf 141300197728441) (lf 3424565) (lf 123705863938193)) (node (lf 10994736881380318601250) (lf 6241869851) (lf 1490998) (lf 10994736881380318601250))) (node (node (lf 11678236816) (lf 1499191) (lf 68726792233005) (lf 11678236816)) (node (lf 828750302635262088) (lf 106115557138589) (lf 2089087) (lf 828750302635262088)) (node (lf 11476983971) (lf 15369543813) (lf 3547567) (lf 11476983971)) (node (lf 130303739125925) (lf 1144036915530088606) (lf 130303739125925) (lf 130303739125925))) (node (node (lf 12013723795) (lf 12953526453) (lf 140203773485287) (lf 12013723795)) (node (lf 846764701413228684) (lf 69823350956087) (lf 3162371) (lf 846764701413228684)) (node (lf 15369281699) (lf 1679437) (lf 3309935) (lf 15369281699)) (node (lf 11745452199) (lf 15772442787) (lf 11745452199) (lf 11745452199)))) (node (node (node (lf 11074084997) (lf 3691421747) (lf 127008828350631) (lf 11074084997)) (node (lf 12147925125) (lf 35738222026781) (lf 17114783959) (lf 12147925125)) (node (lf 53330676293661) (lf 9371810785588483047582) (lf 3178789) (lf 53330676293661)) (node (lf 11208532105) (lf 1761367) (lf 3359103) (lf 11208532105))) (node (node (lf 86321394720901) (lf 33538661720085) (lf 15906726115) (lf 86321394720901)) (node (lf 1253401) (lf 68723570745373) (lf 17114816699) (lf 1253401)) (node (lf 123708011454617) (lf 9445602264933595545776) (lf 3408183) (lf 123708011454617)) (node (lf 129204361715875) (lf 1126021967331868826) (lf 1572928) (lf 129204361715875))) (node (node (lf 11879456905) (lf 105015642742935) (lf 139104127639725) (lf 11879456905)) (node (lf 120409073885339) (lf 139101174472861) (lf 9445881521099734106302) (lf 120409073885339)) (node (lf 8338730055520019054755) (lf 15638077637) (lf 3162443) (lf 8338730055520019054755)) (node (lf 6936768500368374268044) (lf 123709957996704) (lf 6936768500368374268044) (lf 6936768500368374268044))) (node (node (lf 29139004465171) (lf 864792845495992472) (lf 139654017663150) (lf 29139004465171)) (node (lf 2214846487) (lf 106115691405487) (lf 3285391) (lf 2214846487)) (node (lf 12148121765) (lf 15906513101) (lf 3391859) (lf 12148121765)) (node (lf 16040452263) (lf 59930162520101) (lf 16040452263) (lf 16040452263))))) (node (node (node (node (lf 141839281831940) (lf 35737416605713) (lf 13134568224772871192612) (lf 141839281831940)) (node (lf 10268876947) (lf 138001528627387) (lf 2056439) (lf 10268876947)) (node (lf 10671579287) (lf 140200686117047) (lf 3449251) (lf 10671579287)) (node (lf 15369281669) (lf 1728595) (lf 3449251) (lf 15369281669))) (node (node (lf 13221666949) (lf 12282405043) (lf 9076870067985174806694) (lf 13221666949)) (node (lf 87421443301523) (lf 33539064438813) (lf 3080296) (lf 87421443301523)) (node (lf 123705863954589) (lf 11806208975238779502624) (lf 3309867) (lf 123705863954589)) (node (lf 828759099600830600) (lf 1108007568553853078) (lf 1277980) (lf 828759099600830600))) (node (node (lf 774704907479523460) (lf 103916265447573) (lf 15772442795) (lf 774704907479523460)) (node (lf 88520954929289) (lf 103916399665325) (lf 1711436586065690684) (lf 88520954929289)) (node (lf 2885984291) (lf 1613893) (lf 3440955) (lf 2885984291)) (node (lf 1417261) (lf 68725718491165) (lf 2064508) (lf 1417261))) (node (node (lf 1543675923) (lf 9076653869361651826838) (lf 1135037413930598604) (lf 1543675923)) (node (lf 1286173) (lf 9298023808193998979228) (lf 141304359002337) (lf 1286173)) (node (lf 29140078338053) (lf 127557309087880) (lf 3277149) (lf 29140078338053)) (node (lf 4228259887) (lf 7181492323) (lf 4228259887) (lf 4228259887)))) (node (node (node (lf 10872832132) (lf 12953460911) (lf 1044961022799544484) (lf 10872832132)) (node (lf 10537345173) (lf 9224227824150620029082) (lf 2056403) (lf 10537345173)) (node (lf 14966579351) (lf 105015911309471) (lf 3162383) (lf 14966579351)) (node (lf 1324114368627269666) (lf 14430134419) (lf 3219847) (lf 1324114368627269666))) (node (node (lf 9731907717) (lf 12550856883) (lf 15638257893) (lf 9731907717)) (node (lf 118208171548823) (lf 68723839311925) (lf 8389615675) (lf 118208171548823)) (node (lf 106113677893785) (lf 141300197744825) (lf 3178801) (lf 106113677893785)) (node (lf 1044936280432230536) (lf 1794139) (lf 138550008840236) (lf 1044936280432230536))) (node (node (lf 1302673) (lf 828761849185206420) (lf 68726792478765) (lf 1302673)) (node (lf 828750302635278484) (lf 139100906021037) (lf 140754468946108) (lf 828750302635278484)) (node (lf 11476967587) (lf 1613957) (lf 3408193) (lf 11476967587)) (node (lf 103915728511147) (lf 140202833862875) (lf 103915728511147) (lf 103915728511147))) (node (node (lf 10134659219) (lf 12953526455) (lf 1135037413527748780) (lf 10134659219)) (node (lf 88521223397517) (lf 69823350956091) (lf 141304291885280) (lf 88521223397517)) (node (lf 10773348923200854310916) (lf 1925325) (lf 3457381) (lf 10773348923200854310916)) (node (lf 7449468967) (lf 15369789603) (lf 7449468967) (lf 7449468967)))) (node (node (node (lf 4630683653) (lf 12953460881) (lf 61029942616103) (lf 4630683653)) (node (lf 99516339626117) (lf 1548349) (lf 1728691) (lf 99516339626117)) (node (lf 53330676293663) (lf 140200551833775) (lf 3522841) (lf 53330676293663)) (node (lf 12282355879) (lf 14094467220) (lf 3441021) (lf 12282355879))) (node (node (lf 10268844169) (lf 12550824083) (lf 7315742763) (lf 10268844169)) (node (lf 819742003801809042) (lf 33538661785629) (lf 16980599019) (lf 819742003801809042)) (node (lf 123708011454621) (lf 106115557105825) (lf 3473717) (lf 123708011454621)) (node (lf 102816082665643) (lf 14967070875) (lf 1523770) (lf 102816082665643))) (node (node (lf 1187857) (lf 1396149973036711974) (lf 13429720636300764741676) (lf 1187857)) (node (lf 10404368998033204142098) (lf 139101174472885) (lf 1720444884832075838) (lf 10404368998033204142098)) (node (lf 12013854883) (lf 15503909063) (lf 3178821) (lf 12013854883)) (node (lf 130303739125901) (lf 1843297) (lf 130303739125901) (lf 130303739125901))) (node (node (lf 7748434236364146507923) (lf 106115288703129) (lf 140203773452463) (lf 7748434236364146507923)) (node (lf 846763051944411276) (lf 69823216705591) (lf 3195139) (lf 846763051944411276)) (node (lf 99517413499043) (lf 6241755205) (lf 3342703) (lf 99517413499043)) (node (lf 12819226795) (lf 1053968771944571042) (lf 12819226795) (lf 12819226795)))) (node (node (node (lf 13221568645) (lf 3959857203) (lf 135805189808295) (lf 13221568645)) (node (lf 6641530511650192507012) (lf 68723839311931) (lf 17114783927) (lf 6641530511650192507012)) (node (lf 35736342700049) (lf 1581121) (lf 3211559) (lf 35736342700049)) (node (lf 15637733541) (lf 6376054807) (lf 3383707) (lf 15637733541))) (node (node (lf 95118293082253) (lf 1387141674136125476) (lf 16846266603) (lf 95118293082253)) (node (lf 1677910037) (lf 106115557187765) (lf 16846250171) (lf 1677910037)) (node (lf 123708011454609) (lf 9445602264933595545760) (lf 3424567) (lf 123708011454609)) (node (lf 129205167055019) (lf 68725987057755) (lf 1753174) (lf 129205167055019))) (node (node (lf 11879587985) (lf 7010591510958326464662) (lf 139104127590605) (lf 11879587985)) (node (lf 102815008776339) (lf 139100905971885) (lf 9445881521099733975230) (lf 102815008776339)) (node (lf 1351717) (lf 15637979273) (lf 3195211) (lf 1351717)) (node (lf 8707709976289488486540) (lf 140752589668512) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 29139004497941) (lf 1531963) (lf 1007715) (lf 29139004497941)) (node (lf 2080595991) (lf 106115691405471) (lf 3293443) (lf 2080595991)) (node (lf 11611185285) (lf 15906480325) (lf 3252619) (lf 11611185285)) (node (lf 16040583343) (lf 59930430971941) (lf 16040583343) (lf 16040583343))))) (node (node (node (node (lf 1204357) (lf 1369121227842879504) (lf 13134568226422339960868) (lf 1204357)) (node (lf 99516339626131) (lf 103916399583387) (lf 2023651) (lf 99516339626131)) (node (lf 12819095707) (lf 140200686117039) (lf 3482023) (lf 12819095707)) (node (lf 99517413499013) (lf 1761491) (lf 3473785) (lf 99517413499013))) (node (node (lf 13221798021) (lf 12550840499) (lf 1908841) (lf 13221798021)) (node (lf 100615582834835) (lf 68723570860061) (lf 8523849851) (lf 100615582834835)) (node (lf 106113677910169) (lf 1441187618913386528) (lf 3326251) (lf 106113677910169)) (node (lf 1044936280432230564) (lf 794711) (lf 98967589650476) (lf 1044936280432230564))) (node (node (lf 918828891648401540) (lf 103915996881045) (lf 9224444023324234498218) (lf 918828891648401540)) (node (lf 101715094446217) (lf 103916399665309) (lf 1711436586065559612) (lf 101715094446217)) (node (lf 3422855203) (lf 178125984538628) (lf 3522875) (lf 3422855203)) (node (lf 59926672416805) (lf 12839366271999406604316) (lf 2080894) (lf 59926672416805))) (node (node (lf 1812111379) (lf 9076653868811560468630) (lf 1135037413930598572) (lf 1812111379)) (node (lf 51129505521691) (lf 1564735) (lf 141304359002305) (lf 51129505521691)) (node (lf 55528894341157) (lf 127557309071496) (lf 3318163) (lf 55528894341157)) (node (lf 7449485359) (lf 6913024035) (lf 7449485359) (lf 7449485359)))) (node (node (node (lf 2483101701) (lf 12953460909) (lf 1062975421309026468) (lf 2483101701)) (node (lf 99516071190661) (lf 9224227824150619963546) (lf 2056371) (lf 99516071190661)) (node (lf 14966841503) (lf 140200551866551) (lf 3211535) (lf 14966841503)) (node (lf 11745419427) (lf 14161584277) (lf 3375485) (lf 11745419427))) (node (node (lf 10268778629) (lf 12282388643) (lf 1908967) (lf 10268778629)) (node (lf 118209782161559) (lf 35738221912093) (lf 8523833451) (lf 118209782161559)) (node (lf 123705863938201) (lf 141300197744817) (lf 3375413) (lf 123705863938201)) (node (lf 1044936280432214152) (lf 6376104027) (lf 1474612) (lf 1044936280432214152))) (node (node (lf 1433745) (lf 846776247694688404) (lf 68726792429645) (lf 1433745)) (node (lf 828746454143238280) (lf 139100906021021) (lf 139105000063164) (lf 828746454143238280)) (node (lf 12013838499) (lf 15369609413) (lf 3440961) (lf 12013838499)) (node (lf 130304007577771) (lf 140202833862871) (lf 130304007577771) (lf 130304007577771))) (node (node (lf 10403094675) (lf 106115288719513) (lf 1957999) (lf 10403094675)) (node (lf 6936696433977169445004) (lf 35738356211759) (lf 141304291655872) (lf 6936696433977169445004)) (node (lf 11611185315) (lf 1925339) (lf 3178861) (lf 11611185315)) (node (lf 12819243183) (lf 15772475619) (lf 12819243183) (lf 12819243183)))) (node (node (node (lf 4630814725) (lf 864788446912544912) (lf 131407277777123) (lf 4630814725)) (node (lf 10537312389) (lf 35738222026805) (lf 1126035161941164210) (lf 10537312389)) (node (lf 35736342732825) (lf 140200551833759) (lf 3326235) (lf 35736342732825)) (node (lf 15503581351) (lf 14094467220) (lf 3473789) (lf 15503581351))) (node (node (lf 1187977) (lf 6863008549520194945170) (lf 7449960491) (lf 1187977)) (node (lf 963857191877664914) (lf 68723570810925) (lf 16980599003) (lf 963857191877664914)) (node (lf 106113677861009) (lf 141300197630113) (lf 3522869) (lf 106113677861009)) (node (lf 102815948431523) (lf 14698569883) (lf 138550948364346) (lf 102815948431523))) (node (node (lf 3288604689) (lf 1396149973036711958) (lf 139104127639781) (lf 3288604689)) (node (lf 102815008792731) (lf 106115557073053) (lf 1720444884831944766) (lf 102815008792731)) (node (lf 15235080355) (lf 15436792007) (lf 3227973) (lf 15235080355)) (node (lf 130304812916909) (lf 6510321697) (lf 130304812916909) (lf 130304812916909))) (node (node (lf 1220629) (lf 12416622745) (lf 139654017663206) (lf 1220629)) (node (lf 846764701413179532) (lf 69823216705583) (lf 3227907) (lf 846764701413179532)) (node (lf 125905692565667) (lf 7315497029) (lf 3482023) (lf 125905692565667)) (node (lf 16040452267) (lf 1876069) (lf 16040452267) (lf 16040452267)))) (node (node (node (lf 10000375941) (lf 3557187619) (lf 9076870068535266394310) (lf 10000375941)) (node (lf 1237015) (lf 33539064504365) (lf 16577781975) (lf 1237015)) (node (lf 53330676293649) (lf 35738356162593) (lf 3227943) (lf 53330676293649)) (node (lf 11879637129) (lf 1108007568553951430) (lf 3441023) (lf 11879637129))) (node (node (lf 95118293049477) (lf 1387141674136125460) (lf 15906726059) (lf 95118293049477)) (node (lf 2214797335) (lf 106115557187757) (lf 16846119099) (lf 2214797335)) (node (lf 7084274890716363292816) (lf 9445602264933595480224) (lf 3522871) (lf 7084274890716363292816)) (node (lf 129205167022243) (lf 68725718605853) (lf 1835104) (lf 129205167022243))) (node (node (lf 14027071633) (lf 9076653869361651925158) (lf 139104127590573) (lf 14027071633)) (node (lf 120409073901723) (lf 139100905971869) (lf 9445881521099197104318) (lf 120409073901723)) (node (lf 29140078338083) (lf 15638077577) (lf 3244363) (lf 29140078338083)) (node (lf 8707709976289488437388) (lf 1153045214564843680) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 29138736029701) (lf 94905178124558541550665770) (lf 1007667) (lf 29138736029701)) (node (lf 10805829787) (lf 140200686117051) (lf 3326211) (lf 10805829787)) (node (lf 15369347237) (lf 1062963875027648652) (lf 3375481) (lf 15369347237)) (node (lf 8781505959783715651750) (lf 13134568226422340206660) (lf 8781505959783715651750) (lf 8781505959783715651750))))) (node (node (node (node (lf 1335429) (lf 11879702701) (lf 1062977070778040516) (lf 1335429)) (node (lf 10537312403) (lf 7010609527555859234970) (lf 2023635) (lf 10537312403)) (node (lf 14966579355) (lf 140200686117023) (lf 3547567) (lf 14966579355)) (node (lf 125906229436549) (lf 1794259) (lf 3539321) (lf 125906229436549))) (node (node (lf 7231862348606289805445) (lf 12148170915) (lf 7047274597) (lf 7231862348606289805445)) (node (lf 118207768879251) (lf 35738221977645) (lf 8389615723) (lf 118207768879251)) (node (lf 123705863954585) (lf 106115691421873) (lf 3457325) (lf 123705863954585)) (node (lf 1044931881714614408) (lf 712729) (lf 102266124582956) (lf 1044931881714614408))) (node (node (lf 918828892453707908) (lf 846777897163571364) (lf 1941613) (lf 918828892453707908)) (node (lf 6789122479188201341064) (lf 139100906021045) (lf 1711436585126035516) (lf 6789122479188201341064)) (node (lf 2886000675) (lf 1679557) (lf 3350935) (lf 2886000675)) (node (lf 90673421238057828838834188) (lf 1826911) (lf 90673421238057828838834188) (lf 90673421238057828838834188))) (node (node (lf 5570207763) (lf 106115288719541) (lf 1067481769849749676) (lf 5570207763)) (node (lf 18143888187405) (lf 35738356244535) (lf 141304358772929) (lf 18143888187405)) (node (lf 55528357404677) (lf 181426532859980) (lf 3391845) (lf 55528357404677)) (node (lf 3154468903) (lf 15504023779) (lf 3154468903) (lf 3154468903)))) (node (node (node (lf 4630618117) (lf 11879686289) (lf 1062977070777794724) (lf 4630618117)) (node (lf 10268876933) (lf 9224218816401005428890) (lf 1859795) (lf 10268876933)) (node (lf 1318945) (lf 140200551866543) (lf 3244303) (lf 1318945)) (node (lf 12282290339) (lf 1720516) (lf 3391869) (lf 12282290339))) (node (node (lf 10268778629) (lf 12282388627) (lf 1908965) (lf 10268778629)) (node (lf 118209782145171) (lf 68723839311917) (lf 8523833403) (lf 118209782145171)) (node (lf 106113677893777) (lf 141300197744801) (lf 3391797) (lf 106113677893777)) (node (lf 10994736874783114616866) (lf 6241869907) (lf 138550545711156) (lf 10994736874783114616866))) (node (node (lf 1433759) (lf 846777897163456660) (lf 68726792429613) (lf 1433759)) (node (lf 828750302635278472) (lf 106115557138605) (lf 140754468831420) (lf 828750302635278472)) (node (lf 15235063971) (lf 13758931077) (lf 3522881) (lf 15235063971)) (node (lf 103915460059301) (lf 140202833862815) (lf 103915460059301) (lf 103915460059301))) (node (node (lf 10403111059) (lf 12416639129) (lf 1648378493627318318) (lf 10403111059)) (node (lf 846764701413228692) (lf 35738356211743) (lf 141304157438144) (lf 846764701413228692)) (node (lf 12148056227) (lf 15705260236) (lf 3211631) (lf 12148056227)) (node (lf 16040468655) (lf 15504007331) (lf 16040468655) (lf 16040468655)))) (node (node (node (lf 10000343173) (lf 1466419) (lf 131407143526567) (lf 10000343173)) (node (lf 12147990677) (lf 35738222026797) (lf 17114783975) (lf 12147990677)) (node (lf 35736342732817) (lf 9371810785588751483038) (lf 3178785) (lf 35736342732817)) (node (lf 15503646887) (lf 1605780) (lf 3539325) (lf 15503646887))) (node (node (lf 1253513) (lf 1482805) (lf 16040960235) (lf 1253513)) (node (lf 963870386419851410) (lf 68723570810909) (lf 16980598971) (lf 963870386419851410)) (node (lf 123705863905425) (lf 7121298999747529801888) (lf 3359031) (lf 123705863905425)) (node (lf 129205167038635) (lf 16846119067) (lf 117660629778496) (lf 129205167038635))) (node (node (lf 10805715085) (lf 1396146124410372118) (lf 130307900350637) (lf 10805715085)) (node (lf 102814874558611) (lf 139101174472877) (lf 1720444884026638398) (lf 102814874558611)) (node (lf 15235113123) (lf 14027382981) (lf 3342661) (lf 15235113123)) (node (lf 130303739076749) (lf 140752589668560) (lf 130303739076749) (lf 130303739076749))) (node (node (lf 29138736029715) (lf 12953526425) (lf 131407344877742) (lf 29138736029715)) (node (lf 2214846491) (lf 106115691405495) (lf 3252619) (lf 2214846491)) (node (lf 125906229436579) (lf 7315628109) (lf 3359091) (lf 125906229436579)) (node (lf 12819226791) (lf 59930430972003) (lf 12819226791) (lf 12819226791)))) (node (node (node (lf 13221601413) (lf 3557187603) (lf 9076870068535266394278) (lf 13221601413)) (node (lf 47832447000599) (lf 33539064504349) (lf 16577781943) (lf 47832447000599)) (node (lf 87046200935750735069642768) (lf 1441187619047702576) (lf 3309863) (lf 87046200935750735069642768)) (node (lf 12416508041) (lf 1108007568553951382) (lf 1245208) (lf 12416508041))) (node (node (lf 112710479093893) (lf 1387141674136010772) (lf 16846282987) (lf 112710479093893)) (node (lf 2214797333) (lf 106115557187741) (lf 2072701) (lf 2214797333)) (node (lf 1335331) (lf 9445602264933327044768) (lf 3359035) (lf 1335331)) (node (lf 1053937981860438178) (lf 68725987057741) (lf 1867876) (lf 1053937981860438178))) (node (node (lf 7674638256168252833928) (lf 9076653869361651925142) (lf 130307497500845) (lf 7674638256168252833928)) (node (lf 120409073868947) (lf 139100905906333) (lf 9445881518900173848766) (lf 120409073868947)) (node (lf 55528357404707) (lf 114362498449544) (lf 3260747) (lf 55528357404707)) (node (lf 3288719403) (lf 140752589553824) (lf 3288719403) (lf 3288719403))) (node (node (lf 29139004465157) (lf 94905178124558541550665754) (lf 811059) (lf 29139004465157)) (node (lf 10805829783) (lf 106115691372719) (lf 3350935) (lf 10805829783)) (node (lf 12148056197) (lf 15101206733) (lf 3408249) (lf 12148056197)) (node (lf 1450033) (lf 13134568226422340206628) (lf 1450033) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x171e2df84270b81 0x2a2e4c349071d 0x162429545cb8296 0x81602482050a16) (w 0x15fc295c5910a5d 0x173e2c8857e8b9b 0x130c2e8c4a30b1e 0xc27f84fc8ba7)) (q (w 0x13fe25584c289fb 0x1572281c5030a61 0xc1b384f50af6 0x153e283854e8bab) (w 0x15aa2ebc2190479 0x176e29985d98aea 0x13d600184f709e9 0x124279858b0a19))) (q (q (w 0x160c2a644f78006 0x14da2eec3210b02 0x177e2a485378b36 0x163a2f0c1810495) (w 0xc842a5858f8b22 0x179610d823c8bc7 0x1422f3c5030b25 0x8ea2f4c1290276)) (q (w 0x17b615a85eb82ca 0x14bc280857f0945 0x17be04b824c8a5f 0xe0c2bbc5770901) (w 0xe241c843838a12 0xe141ce45098106 0x14d628385348be3 0x2ca29dc5830a75)))) (q (q (q (w 0x107a059c10300de 0x16022f9c3e70856 0x166c2cc45818b06 0x14f6283853c8b33) (w 0x9222fac3510729 0x2d22fbc2290112 0x17e612e82610212 0xd9c286858b0ab5)) (q (w 0xbcc26a45fb8092 0x17fe08380e08bfb 0x1ca2b4c5830ad1 0x20c00546018712) (w 0x101c247838e8c07 0x1002303c3490c0b 0x128a304c3e1084e 0x894123460b884e))) (q (q (w 0x183e04180cc8c1b 0x16e2308c52b0a95 0x68a309c5a9041a 0x1856106817904e2) (w 0x185e11480810491 0x182a30cc499073d 0x14062b385010afe 0x123c1f586030725)) (q (w 0x18761c383908c37 0x159a30fc16f048d 0x82c02846218b22 0x159e2e785668c47) (w 0x6aa293c5750a4d 0x96a2e7c20b0326 0x404028462585fe 0x8b412d462783da))))) (q (q (q (q (w 0x12241314629831e 0x64c31282ff0c57 0x18b617d80508c4b 0x1002317c21904a5) (w 0x184c0d646318bb6 0x63c11682608c67 0x18de1a4840a8c6b 0xa2a2bac5750b29)) (q (w 0x12ac26245958906 0x140628086088c73 0x1826252844f0985 0x18ee1a9849d0741) (w 0x73e14881cf0515 0x161231ec4b90521 0x14162b584a30a0a 0x1714258845d0991))) (q (q (w 0x12c426445858b86 0x190616d82468c7f 0x1322321c1970351 0x1174204464586f6) (w 0x19261f384068c8f 0x16aa325c1f300a1 0x142326c2a70556 0xbdc12f464f8326)) (q (w 0x6ac0a481ac8ca3 0xc1418380508293 0x12cc25a836e8ca7 0x195e24783908cab) (w 0x14232cc30d04bd 0x404325465b840e 0x3f4080c28b051e 0x18b617c862c81fb)))) (q (q (q (w 0xa3a325c3850721 0x126426d465d836a 0xc44028465f879a 0xa5c2da4311861e) (w 0x16d61848288852f 0x103a330c55b06cd 0xd2420346638692 0x16d60d985b4880f)) (q (w 0x14406a830b0515 0x11f4262430b8b6a 0x199e17982548ccb 0x9f22edc5db0475) (w 0x123c2104669895e 0xa22335c3530c76 0x10dc23c81fb03ea 0x160e2c1859288f3))) (q (q (w 0x1382336c4a50985 0xd52337c28b0766 0xf841ff4671885a 0x86c14a823a8ce7) (w 0x19de13b833e8ceb 0xd8233cc347071d 0xe4a017c02f0696 0x19f61a4867b811e)) (q (w 0x163233fc3850b91 0x5c420446818a6e 0x1a161c3838e8d07 0x102a343c5e70cd9) (w 0x102a344c18306a2 0x1a2e1f383490852 0x19da306c2bb0c19 0x8ea33bc1350426)))))) (q (q (q (q (q (w 0xbdc145468d856a 0x173411d468f8456 0x1a4e2ef831e8d23 0xffc34ac47b0985) (w 0x1a6621581a48d2f 0x1a6e1f3842b0d05 0x7060f881510381 0x157a33cc48b0cf1)) (q (w 0x13e62b1836709f2 0x19522afc18f04b9 0x30c0d145638cf2 0x195621584088187) (w 0xd9a33cc1150641 0xa6433c455d8aba 0x60413882468d3b 0x1a860cb825c8d3f))) (q (q (w 0x922351c0a700e5 0x22c1c846a5812e 0x1aa604882488d4f 0x122c1c846ab85a6) (w 0x143628680488d5b 0x8f2283c5070a25 0x15d42b545138a5e 0x84410480508ad7)) (q (w 0x15d604f82548413 0x17922fcc18f0bf1 0x86434645e58542 0xf8c1f285d48d5f) (w 0xf962b583fe87c7 0x92c2b5c4930725 0x18e615086388d63 0x8f2359c4bb0d1d)))) (q (q (q (w 0xe3a35ac07b053e 0x86412b46b7890e 0x86c14a823c8d73 0x894161824c8d77) (w 0x15d42ef83208d7b 0x15862b083668d7f 0x1312360c271049d 0x1892361c4ab0782)) (q (w 0xfbc24a462584d6 0xdc0d546c5892e 0x1552364c1970d8f 0x13c400145558af6) (w 0x129426a46cb8b12 0x1b3e01a81aa8d9b 0x762368c1b502b1 0x6fa369c16d036a))) (q (q (w 0x160c26246d58882 0x113c2df45318a62 0x1b5e01980d08b07 0x137626f848309b9) (w 0x14202fc03300bd 0x11da18ac313062a 0x123421f825d032e 0x10fe24d84dd09b6)) (q (w 0x14226fc2130c45 0x33a17fc30105fe 0x12942984623806e 0x1b660c9825c8a63) (w 0x97c12e80a90c9d 0xaf417e833c8c9f 0x3b601d80ec8db7 0xa1e146848d050d))))) (q (q (q (q (w 0xe8a146c277066d 0x13121d1c49d06a6 0x162428b448d894a 0xa22285c0490a16) (w 0xcc06345178912 0x10f428b84d88dbb 0x34228bc4bb086e 0x2c412f46df806e)) (q (w 0x162c2b740b18942 0x156e1b3846f0ab6 0xa222b7c20f00a1 0x6d414446e18976) (w 0x15de2cd85768dc7 0x15642c4856d08a5 0x162428c436786ce 0x114e001816b09e2))) (q (q (w 0x196a278c0af04bd 0x16c3134559841e 0x14fe2cd853e80b7 0xa2a2c5510a89) (w 0x6540fe44f389e6 0x12741a9841c8adb 0x16261e683da883b 0x1b522cdc4e70db5)) (q (w 0x9ac2e7462783ea 0x196e11086668b9f 0x19ca2dac22b0b69 0x12743354667884e) (w 0x19be25e866e8cd7 0x193a185c22b0615 0x13ec001464f84de 0x13ee28780488007)))) (q (q (q (w 0x1202024c5110091 0x16442a044818af2 0x12062c884808a1f 0x13ca288c5510a51) (w 0x162c33044f38b16 0x14762bd851c8a53 0x122001c5650005 0x151c28a40498aca)) (q (w 0x14862a385208a2b 0xc2a292c5470a49 0x11340b5430b8592 0x1b2c27a85190aba) (w 0x37e06f800a82d7 0xa3a28cc21904a9 0x129c2ae45418462 0x131c26183bd0786))) (q (q (w 0x14406a82868a8f 0x36c03945518c5a 0x1ce11983890146 0x1652051c2330c01) (w 0x12e414440db8912 0x15e6115830d0acb 0x13d22bdc37b0729 0x1a8a2c5c21d043e)) (q (w 0x8c400545918106 0xc3431e45958466 0xfa424a46018456 0xee625e83b88c7b) (w 0x146411e852b0a71 0xe241c746618432 0x6d4370836e8ce7 0x9423181dc8d47))))))) (q (q (q (q (q (q (w 0x83414646d586a2 0x68a146c2f7057a 0xc240288033041e 0x1214130825d0152) (w 0x6d40b6818f02b2 0x67c065420f8456 0x62412b809d0192 0x69c06281a4833f)) (q (w 0xb2401d81d8818b 0x40c03780b68613 0x12d4230836e816f 0x133e26584cf0966) (w 0x6ba36dc48f0739 0x922001c0030a46 0xe7a042c229010a 0x15c423741af891e))) (q (q (w 0x11641b745238092 0x1844190457188c2 0x1a72372c6bb05d6 0xa54372469d85d6) (w 0x1b9e22e84cc8dcb 0x1ba62dc84e50b89 0x16fa274c4e90b79 0x138c2de445d88ba)) (q (w 0xc82375c5c509c7 0x24c00546ed8232 0x116e22d836e8127 0x1032377c3c709a9) (w 0x13e41e246f187d6 0x13e617984d2878b 0x93c11482270125 0x7942ad4093848e)))) (q (q (q (w 0xc8407b827e8ab7 0xe2c31d40f785d2 0x14542b046f3815e 0x9f413f843301a6) (w 0x14562f3823a81a7 0xe4a37ac2d50681 0xf342f846f7891e 0xd2437b840a8df3)) (q (w 0x1bf604886bc8df7 0x1bfe116822f0015 0x134a0dec1bd02b1 0x8ac328470188fa) (w 0x89416182468ca3 0xbc412a470382f2 0x5440df47058432 0x8cc06b828a82a3))) (q (q (w 0x1b8e11886e28e0f 0x3820a8c1f102a1 0x1c261488289057e 0x1082385c3510015) (w 0x89c385470d87ce 0x1ac612586b10452 0x1c2e04480990015 0xd02301c08f0c05)) (q (w 0x169a387c12f0426 0xd2c33d44cf899e 0xe4c00d80cc8cf7 0xe141c74711811e) (w 0x19060bc86408e27 0x178a38ac2af063d 0x6a238bc66d05e2 0x157238cc0170042))))) (q (q (q (q (w 0x1dc11e471b8892 0x143427d84f30b16 0x8ec03e858a89e7 0xeec2ae450d847e) (w 0xeee26284c306ee 0xe5a254c4a90989 0x25c1c8471d8116 0x129c22584c28e3f)) (q (w 0x1c8e10c823a8e43 0x486097812100a1 0x1002392c16109e9 0x13ea200c23b08fe) (w 0x18c411f451d8a3a 0xe441c780750686 0xffc1ba83448c63 0x9bc05480ce86eb))) (q (q (w 0x1ca6047800a8e4f 0x2b4066860f0c52 0x190a314c03704de 0xc1426c464384de) (w 0x154c1a2472b88e6 0x11f426145538d96 0x1b2e0b2844f0d1a 0x130c1de83c30e35)) (q (w 0x11f410e866509ea 0x8fc11d807900fe 0xef4254471b856e 0x1cae24b872a8953) (w 0x18a4067813505fd 0x183a314c037015a 0x2a4131472d814a 0x84c10582ff00a2)))) (q (q (q (w 0xd0c1cb426384ee 0x129c22484c28e5f 0x7cc0fb81588e63 0x1cce25e836e83ef) (w 0x2a12dc62b04b5 0x15ba315c18302e2 0x1640d441ed83da 0x40c05a4059834a)) (q (w 0x50c0ef84f68353 0x47608e831d04fa 0x2a18ec0350359 0xcda2b7c3910112) (w 0x182239ac2bf0242 0x89c30f4737855e 0x5bc0bf800a8c3f 0x6fa39dc5f70e73))) (q (q (w 0x1442a881030d66 0x63c39a820d0426 0xafc12f825d0326 0x6a212fc22b05ee) (w 0x1ac1ca41a980de 0x1a2404a86f68aa3 0x157e116855e8d67 0x6aa2fcc22d0bf1)) (q (w 0x97200cc1a50032 0x852189c1930626 0x1aca02cc1a500b2 0x124c125421586a2) (w 0x972359c3890e72 0xeea084c2610212 0x35c07943bb8e62 0x242fc47358592)))))) (q (q (q (q (q (w 0xfbc0c8841e8bf3 0xcec10581208e7b 0xac0d6473f8672 0x1ac00547418426) (w 0x1d0e1c783910046 0x2c617f80b100a1 0x6a2386c42b0e19 0x8ac12e41a98942)) (q (w 0x84c18e474585ee 0x1d1e2428408863b 0x1c2614881030e11 0xe4a2f3c5e7098d) (w 0x6dc14747498692 0x2340bf824a8e97 0xf406b800a8e9b 0x1d3e16480f501de))) (q (q (w 0x1ca399c4bb0e65 0x11742d440738106 0x115622a845a88bb 0x16a2025c04b01f9) (w 0xe2c2c840fd8ae2 0x6f611881bc88b7 0x1ad2189c49b0625 0xa9436145718436)) (q (w 0x1a8e11886a28b23 0x97a107c26f041d 0x123c3a1425f84d6 0x1b0e00f86d48d6b) (w 0xdae232836b08d5 0x1b0a0dec3f10379 0x9dc36e4465869e 0x12ec21e829088d7)))) (q (q (q (w 0x1b5606c80f28d87 0x8c41f7816d0da1 0x47e285811e8da3 0x9740ac81f3062d) (w 0xaac28643178212 0x4bc01c80f48a17 0x4be21e86e08073 0x143625e80d90515)) (q (w 0x150236ec1b303b1 0x6ec14445418976 0xf40ee41bb85f2 0x1d0e06c80f08dc3) (w 0x1d4628185930c11 0x19b23a9c5d90ccd 0xbe414345158a2a 0x159617e856485f3))) (q (q (w 0x36425e85950cb9 0x199411e465d8592 0x94a3aac52b0b1e 0x414028475785e6) (w 0xdbc1f8854103ee 0x5b436983090082 0x1c32e82c90462 0x75c2224309836a)) (q (w 0xc2c18c81f703f6 0xfc42a084bb020a 0xec1b7862d0622 0x197416482310082) (w 0x15d20ebc1b5000e 0xb2407841f78432 0xc6625b84ca83f7 0x1b4a184c05b0611))))) (q (q (q (q (w 0xc240fd810503da 0x8fa0ebc1d70592 0x156436941ed8b9a 0x1a8c143804101aa) (w 0x1c32e82c903ae 0x86434841d7836a 0x64436841fb8946 0x17642c986968613)) (q (w 0x175a222c5330a06 0x18b439f45418c22 0x187a2bac2bf0e1e 0x141433345cd84e2) (w 0x1d4c2994505884e 0xffe2ed83fe8c23 0x94a2edc5350ce9 0x1ac232ec21905e2))) (q (q (w 0x80c2fd46918122 0x1a06340866c8bf7 0x1d5a34bc2ab0cd9 0x5e436046a38442) (w 0x5ec00e81dc8da3 0x1b4e0bd86e083bb 0x1bb2370c44f0ba5 0x5e435e46ed8552)) (q (w 0x1d5e2cc86cc8ea7 0x2a046c08d049d 0x4ac19b47598712 0x6a412d475b84da) (w 0x9cc35441a984ba 0x5060a084f68ebb 0xc7a046c17f0119 0xb2c266417f85ce)))) (q (q (q (w 0xbac14a832089ef 0x1d861a483968ebf 0x8ea3b1c45d0b85 0x8c1c845318a62) (w 0xb3418c4765871e 0x1a6631586988ecf 0xe5a397c72f0805 0x1dae04a8769869e)) (q (w 0x1b1625c82310d89 0x132a3b6c2e50cbd 0xb7c373476f8ac6 0x12e411584948ee3) (w 0x1dd61a583968ee7 0x8ea035c06b0135 0x8ac32c4445888a 0xd3422f840e8cb3))) (q (q (w 0x117e1f58494881f 0x9923bbc34d06dd 0x12523bcc30d0456 0x10ac1f386890dfe) (w 0x65c00c86fe8ef7 0x108c338841e8efb 0x10c6218855a8847 0x31a2adc42b0d11)) (q (w 0x9843be871900b6 0xb4137819704b6 0x44e089811c805b 0x1dda014c02901a1) (w 0xc54327411d8c7a 0x18f60be8646862b 0x191e09a812500a1 0x130a327c4b90e0d)))))))) (q (q (q (q (q (q (q (w 0x98c0d543e587ca 0x1bfc1304263832e 0xb61378197005a 0x1bfa089c0650225) (w 0x2a130c4910ab6 0xc5a2adc0ad0e22 0x65c11183ef02de 0xabc2d2467184d2)) (q (w 0x1b9a2d2c64d0b5e 0x3b402845af8596 0x44c18f40ed81ae 0x14fc2a7827f0ebe) (w 0xbac257857d0b0e 0x44e00882950436 0x1252326c7330201 0xb1c12346e7896e))) (q (q (w 0x1aec08986748e0f 0xffa089c5870a6a 0x16ea1ffc47d08f6 0x183c2ad4711874a) (w 0xdc31a80ad070a 0x10bc1b0455b815a 0x1c6601b86358692 0x1cce215862b0c85)) (q (w 0x156e13784a10ab5 0x182a2dbc3a50b6d 0x294066460b8b02 0xa040ac475f8102) (w 0x63c2af83eb062e 0x1d340b7800a8503 0xdc3af80910496 0x8fa18bc22304de)))) (q (q (q (w 0x1504190475f82ca 0x79438082528efb 0x3641b741e583c2 0x35c3a5836e8e03) (w 0x414070474b8466 0x16ac14d85a68eff 0x16ae11886e68b4f 0x1dfc147478187de)) (q (w 0xfc42d5477f8512 0x81e10386dc8b57 0xdba36ec17b034d 0x24436f47838af6) (w 0x1acc1c8478584ea 0x9d43c4c0910f0f 0x1a0e1f586828f17 0x1aa23a8c7510bd9))) (q (q (w 0x92a354c2c7044a 0x1aa2040c2290102 0x23c3ba46a984ea 0x1e360c8800a8eeb) (w 0x1e3e0b68191034d 0x18bc02a81e10281 0x186a0a0c31f0642 0x18c0a04791811e)) (q (w 0x179a031c0110a32 0x13320a0c5ed089e 0xfa420445e788c2 0x17b62aa834487d3) (w 0x133a2fdc7210bf5 0x6fa267c4cb096e 0x2bc1cf47938886 0x89438340af8716))))) (q (q (q (q (w 0x1a8624f86a08e0f 0x61e0bb81870015 0xab408b82030645 0x1d2c25d836e8647) (w 0x1e560a3818a8e97 0x146c0c5479784fa 0x127c12e451b8a52 0x1e6610f823c8a53)) (q (w 0x171a3cdc0330345 0x1b2613784250d92 0x1732368c2cf0da1 0xfd43b145cd85a6) (w 0x196624d86588ec7 0x2ba3bcc49b0ef1 0x4d423540af8942 0x1dce24d877288d7))) (q (q (w 0x1d2a3a6c2750e99 0x75c3a7474b8592 0xb6215802c8e9f 0x19c2215c49f0ef5) (w 0xb240764671893e 0x50615a814081db 0xa02131c26b04c5 0xabc2fd4281845a)) (q (w 0xc5624d83148bf7 0x1b2a016c49f0059 0x127c13146cb856a 0xa060b8828084c7) (w 0x18a2fdc2010bf5 0x11fc1fe40638472 0x12bc3cb86a28ef7 0x55c1f947978442)))) (q (q (q (w 0x65c13243f38886 0x14842b94265893e 0x7ac21a879708de 0x1664351866909a6) (w 0x110e11085370a7e 0x2a237c37b071d 0xe3a290c087012a 0x12ec25e85738eee)) (q (w 0x9400547978916 0xd4404783968f3b 0x1e860de87768f3f 0x13da2d7c4b70b5d) (w 0x1e4437d44f7896e 0xd2421787918c6e 0x16b438f85a28f47 0x89416286a48f4b))) (q (q (w 0x1d94043800a8d4b 0x1d942b747a78722 0x1ea604a80f48adf 0x45403d82a90ef9) (w 0x1eae03d86608efb 0x1b9608a807b0dc9 0x17ba3bbc4bd0eed 0x10c2162c225058a)) (q (w 0x19b42468377075a 0x1b9c119800a875b 0x12cc25a85728863 0x10f414744b38916) (w 0x10c63c08430896b 0x15ba2b9c0750bad 0x16a2373c48f07de 0xdba0b9c00b02e6)))))) (q (q (q (q (q (w 0x1eb61c78781868e 0x102c37d83eb0e15 0x1ebe1a4842f0302 0x45c08881e50409) (w 0x16642a6831f0642 0x175c29685030a6e 0x7961fd866c822f 0x13d42c5815d0d19)) (q (w 0x169c15782968b17 0x2c2ac86d2852f 0x1cd4020874a8b4f 0x10401d864c8d1b) (w 0x12d2020c0f301de 0x189c26c44b58976 0x17fe1d985fe8c9b 0x110622081f508ed))) (q (q (w 0x130a23bc3530b8d 0xc3412e45e38bc6 0x1cd622a85be8da7 0x1d2e015817b004d) (w 0x15e079805701dd 0x1462392c1690e49 0x13ca2efc3210bbe 0x1abc0ae86af02c6)) (q (w 0x13ce0b2872282bb 0x175a02ec05d0279 0xc24385413d80f6 0x177a3d8c1790d7a) (w 0x8bc27847b385ce 0x1ed610a800a89e3 0x7621f4c45707d1 0xf40138465036e)))) (q (q (q (w 0x12c02840278592 0xd3c3a5856b01ea 0xb240bd803d040e 0x81e16584ca8097) (w 0x18021a7c4b90ed9 0x115e24d84b90c9a 0x16241eb80ff00b9 0x1c7c1e683850c32)) (q (w 0xd3c2ef405d870a 0x2742d885b30b5a 0x1741e683850c32 0x43c2c440ff8636) (w 0x16c43d985ac869f 0x186404e834f01fe 0xc6c02e83cd070a 0x2e402e85a50172))) (q (q (w 0x80438a405d8636 0xe9c2dd40ff85da 0x1e4a02ec05d0403 0x35c327828f061e) (w 0x1254162816f0e72 0x16f2162c2250b42 0x150202ec05d0752 0xc3e2ef83210176)) (q (w 0xc3c05e80bf0cc1 0x5760ae85ac861f 0x125414881570c4d 0x16cc25c822509c2) (w 0xd3e19082e505ce 0x160425187af08ed 0x126437c834f0a9a 0x1e921a7c385079a))))) (q (q (q (q (w 0xe1411b834f022a 0xd242a8800a869f 0x171c00c81a502e2 0x95c2518189084a) (w 0x14ac1a985370afe 0x16b40ae82190a5a 0x2741c281ff0406 0x1bea00cc2ef05da)) (q (w 0x175c2df815b00ea 0x10942d684f30e46 0x153429585810946 0x128a101c3250a96) (w 0xd4c33f857f0b8e 0x80c08d815d0a56 0x1be417682ef0032 0x2cc1a782790932))) (q (q (w 0x2e41c283cd0c32 0xc3c2d640198636 0x1864059834f0032 0x13bc1c280b9079a) (w 0x662d4805d0636 0xabc15884b90589 0x6414982970b4a 0x16c41008499070a)) (q (w 0x25c13487868033 0x2ce04486bc80bb 0x128a08dc4bb0efd 0x7a4269415d83da) (w 0x17820f4c2f504fa 0x10320f6c22304d2 0x6cc17c42038dee 0x4ba12bc2c90242)))) (q (q (q (w 0xa7411d42798c5a 0x1b4a14bc21b02ca 0x8ac294429d8936 0xaa41788116855f) (w 0x16340f2823a822f 0xd2c00541e58a5a 0x89c2b742c58712 0xbbe24e8385092a)) (q (w 0x1b3426983ad063d 0x15fc2cc854f0b1e 0xbd6252857d0b0e 0x8ec03a847f0e5d) (w 0xd0c34242f9847e 0x13021a7c3fd06de 0x1dda1d6c4a70892 0x72c14844658976))) (q (q (w 0x59431942918516 0xad43a8447782b6 0x130625784f8894f 0x11141ff847f07c9) (w 0xffe30e836e87cb 0x1d7a222c56707f9 0x56c0ae44ef854e 0xd24203840d084a)) (q (w 0x103622284a282bb 0x10942e3878d083d 0x27e04f87aa888b 0x10d40a180650005) (w 0x44334827f09a6 0xf42ca400383d2 0x4606c80f30082 0xd0419c81350c59))))))) (q (q (q (q (q (q (w 0xe2c05383a08083 0x3ce0c1874080cb 0x15da0a1c3e70ca9 0xf141fc81e9875e) (w 0x18e439884c306ee 0x163c2be84ab0436 0x1e621c5c2a10afe 0x5bc2f7407780ee)) (q (w 0x1c9428543a1844e 0xebe1d78480886b 0x1206164825701e1 0x11341fb81e90789) (w 0x1cc4261848d0946 0x140c29585930afe 0x129410c85d70a5a 0xfde01e87a883d3))) (q (q (w 0x78402a851d0f29 0xc84129827d01ee 0x153c29e854502fe 0x17ea27cc2e70442) (w 0xf54102811f0952 0x78402a80bd01f2 0x13141bb817f0642 0x954255829b0986)) (q (w 0x2f6173822104a6 0x79c0a384330a35 0x14fc13f827d0762 0x88412980bd0a92) (w 0x130c262837705ce 0x12ac14d84f90b2e 0xf5407283c4823f 0x9f419083b10866)))) (q (q (q (w 0x14dc287854904fe 0x130c1bb811f0a72 0x88427c8597098a 0x396255829b05ce) (w 0x8b40c7879b0629 0xaa4192414784de 0xc0426f41e78232 0x93a1eac3410676)) (q (w 0x82c19c424f8132 0x110c2c686088673 0x197a27cc4ab05e6 0x146e17e84b909ce) (w 0x1e4228ec4af0bf9 0x9dc36f45298692 0x6cc07581da8a7b 0x3b2075c12104ae))) (q (q (w 0x79425140ed810e 0xbcc22141db8afa 0x86c150823a83cb 0x110e135865084af) (w 0xd0419d82110c59 0x1506392855c8423 0x6b601b82770359 0xa222a2c2df0999)) (q (w 0xa2a8c2f70456 0x191c1464003895e 0x159e1758002851b 0x128c1de87550afd) (w 0x8740b483fb0baa 0x113403b823d047e 0xa5a2c4c07b0892 0x23c3b445a18a5e))))) (q (q (q (q (w 0x177e0ad85288b4b 0x144a015c02b0db9 0x3e419045e18432 0xd56208835481f3) (w 0x17021f3c3e70b81 0x105c2e043ed87da 0x105620a85c0882f 0x171a20cc4190b81)) (q (w 0x104423a45c78822 0x108621085c088eb 0x170220fc41f0b81 0x127c2e044298852) (w 0x10b621685c0893f 0x170224ec49d0b81 0x106c2e04497892e 0x65e0cb85c08837))) (q (q (w 0x17021f7c3ef0b81 0x11cc2e0447188e2 0xd4e1a985c088e7 0x17020c8c1910b81) (w 0x18ec2e04195832a 0x17f633585c08bf7 0x1702319c68b0b81 0x15b42e046398d36)) (q (w 0x18ee37985c08adb 0x1702321c6430b81 0x1cac2e0441d883a 0x194638685c08c9b) (w 0x1702184c3090b81 0x1a642e046558d8a 0xe8e1d185c08cbf 0x1702211c4230b81)))) (q (q (q (w 0x98c2e0402d805a 0x10ae21585c084c7 0x1702324c6490b81 0x17cc2e0426184c2) (w 0x19a633885c08be7 0x1702335c7330b81 0x1a842e046718f1e 0x1a2e39e85c08d0b)) (q (w 0x1702132c2650b81 0x10c42e046998dce 0x1a6e3d885c08863 0x1702177c2ef0b81) (w 0xabc2e041438286 0x11062088440855f 0xcf21f9c41107e5 0x171c2d0441189be))) (q (q (w 0x5440f8828c8b43 0x9b414e812f0af2 0x9ac3a2428d8456 0x8ac097849b02a2) (w 0xea42cf429d8af2 0xa362dc828d0b83 0x16f22cdc5e90b35 0x12e42da859b051a)) (q (w 0x16e42bc829d039a 0x1bc1358658851b 0x136c1988658853b 0xa1414e85ff0e12) (w 0xafc24d822b0972 0x16f428d80b4850b 0x167c1d4810b0012 0xcc413684db08ae)))))) (q (q (q (q (q (w 0x18040a887450ef2 0x12e42348369050a 0x2d616082bd0936 0x2d41b682850d85) (w 0x2d62dc822b051a 0x54627383a50b79 0x151c0b180790b15 0x14d42c786af0bae)) (q (w 0xdaa142c5870afe 0xb0424382bd0b92 0xf7a146c5b90b66 0x10dc09c846906f2) (w 0xe942cf84d90b7a 0x12e42dd83a702a2 0xbf414682c1057a 0x1aba0a8c5b90b66))) (q (q (w 0x128c29a84250bbe 0x131c142859f0b2e 0x146c2de83c10752 0x2d42d8844702a2) (w 0xdac2d4829305fa 0x16b415f85a3057a 0x16cc16085c30576 0x6cc2cd40b58b72)) (q (w 0x191c2e04151839a 0x5440e685bd067a 0x136411881f50c4e 0xbf425c80db0516) (w 0x17fc074841081b7 0xdbc1bd8673072e 0x36c28b83b3020e 0x125a06dc5b905fa)))) (q (q (q (w 0x36c26e84db0882 0x36e2dc82fd0972 0x17fc1d980950f05 0x8c411984db0016) (w 0x159414384890926 0xbf425c851701b6 0x82401340db8b72 0xd44012801b06d6)) (q (w 0x41c2ff838f012a 0x2c24982fd050e 0x6e2b282330462 0x19f4047857b08c5) (w 0x138421b83a90b3e 0x8c4119800b0036 0x12e42b284890926 0x139427385bd05fa))) (q (q (w 0x15ec2fa84628037 0xdbc1bd8396804f 0x10f401380e9870e 0x54604785c0820f) (w 0x1c4c2dd41f5820e 0x11a41bd83a5051b 0x19ca14ec43d036a 0x37c1b7833186f6)) (q (w 0x10f414e81f50016 0x19ec2cf41f58b7a 0x8c4119800b0752 0x6c0fa828b0926) (w 0x36c27284e70b7a 0x16cc25c82fd016a 0xe1c33e401b8b72 0x167c2d2836f08c6))))) (q (q (q (q (w 0x165c29a823d00f6 0x111c10c82b70cda 0x7441b540b58b86 0x894385824d030e) (w 0x142e280b50b5a 0x168c2d8843d000e 0xd941bc846281b7 0x10941d385bb0cfe)) (q (w 0x23c00b859f0ba6 0x170c252843d088e 0x9220fac3970b8a 0x118a118c2670e16) (w 0xfda124c35106f6 0x168c2d481b30242 0x16b40fa82b7056a 0x170c003822b0462))) (q (q (w 0x41a0fac43d0492 0x16e40fa80db012a 0xdbc1c3876481b7 0x124c3b24107887a) (w 0x1dac070828b03eb 0x11840df804f03e6 0x1c002810706d2 0x13e06d843d096e)) (q (w 0xa2206dc20903b1 0x167a083c4b703ea 0xcbc0a883a90052 0x13a4083832b0c5a) (w 0x2d42e240298632 0x6141b540b58b62 0x894385824d030e 0xe2083c007000a)))) (q (q (q (w 0xbdc05a85a3012a 0x54608385ad0c5a 0x15ac144848b004d 0x2d42d140278492) (w 0x120c22140b5812a 0x38408180b50aa2 0x16b40138095000a 0xa40a88287020e)) (q (w 0x11a205ac04f0b72 0x2d41b480dd01b6 0xa1c013801d0042 0x13c2dc802902a2) (w 0xadc34385728043 0x9e2e280950b46 0xa61b6856b0235 0x2d62b5803904f1))) (q (q (w 0x16b401380050052 0x15442d885c3020e 0x762013c4470876 0x9400f836b041a) (w 0x2d2012c02706a2 0x13a418c4027812a 0x167c05ac3a90053 0x9c08d856b011e)) (q (w 0xdb400280250696 0x162dc804f0042 0x175a010c34b0725 0x14dc29a85190176) (w 0xad4336858d0b2e 0x16b40bb85ee804b 0x75c2d4836b004a 0x1654223800b0efe))))))))) (q (q (q (q (q (q (q (q (w 0x9c42fb40258b86 0xadc34385d6804f 0x168c01385ad00f6 0xdb4223802501ae) (w 0x10f421d85510b62 0x165409782e5096a 0x1bc23540258b86 0x274235402780da)) (q (w 0x19b42c685370a32 0x75c04585a9056a 0x16b4013800b0efe 0x15442d8836d088e) (w 0x12d413c843d0876 0x1d742ca812f05ca 0x16542e280250b3e 0x127424a40258b86))) (q (q (w 0x14143888027870a 0x9cc355404f82ca 0x2d42cf804f0b5a 0x9439a80fd0052) (w 0x111c1b6843b0872 0xd0c20640258b2a 0x127435b85c707c2 0x13e1c2849507ea)) (q (w 0x16a407e86e301bd 0x1be2ca84b70516 0x1654223804f0e21 0x16fa027c029096e) (w 0x1cd41c3808f8b92 0x16e4002804f016b 0x68a027c01b0b66 0xcb419580bb806a)))) (q (q (q (w 0x5540ab82890c5a 0x1b43c140d7829e 0x1702036c00b01be 0x1b41d285bb08b6) (w 0x12dc2ca80d70016 0x13c24783190052 0x16e400d8005004a 0x70c1b5404f8b66)) (q (w 0x91c2fb818702e6 0x175c3ab852c81af 0xf1c2d182b700f6 0x167a06dc3b90902) (w 0xa3c0e980db0a12 0x170c1b78469097a 0x16c417285c50712 0x36e1c4846f05ee))) (q (q (w 0xa2c25e846f06dd 0x241c4806d01b6 0x165406b85ad004a 0xad421285d281b7) (w 0x52c2d4836b0816 0x170c22381b502ae 0x168c0eb85a881bf 0x167a070c2b7056a)) (q (w 0xb942d8853703ee 0xa242a8858d0116 0x16ec06f866d0efe 0xe3c38983970916) (w 0x3842e284a5088e 0x16b42dc80db0016 0x170c002859501ae 0x18ba06fc37b06d2))))) (q (q (q (q (w 0xb942d881890d02 0x6d4371855102b2 0x11a425e83eb02ea 0x38406f836f08c6) (w 0x35c2d680db0016 0x942ca85c5088e 0x35e2dc80050b86 0x175c04e80750145)) (q (w 0x165c29b85350a32 0x168a051c66d0b1a 0x16b405182b701da 0xb9417d83290166) (w 0xa2c2d881b303a2 0x11a425e868f051e 0xe24036833106de 0x16542e284470016))) (q (q (w 0xe42036c5c3004a 0x9ac2d840a381d2 0x14d405180750bae 0x94223866d0b2e) (w 0x170c03680e10b8a 0x9413885ac804b 0x13c2dc800501ae 0x17a002c01b0b66)) (q (w 0x494104401b8426 0x1d3a012c2110082 0x75c075800b010e 0x17e07c80628083) (w 0x1a12031c0a900a1 0x35426f406d84de 0x96a051c3370516 0xcb426f80b38152)))) (q (q (q (w 0xacc3af40d784ee 0x37e17f833e81b7 0x194c3238033019d 0xb94330809d060a) (w 0x18b414540e184ee 0x15e41f9877281d3 0xba4088832081d7 0x734015805081db)) (q (w 0xa2420b847301ba 0x125c24a866f0516 0x14d431082f88057 0x109c29784ee81bb) (w 0x40e25b84cc81f3 0x1252083c2cd0999 0x4461f7849f045a 0x65c21583890cbd))) (q (q (w 0x12140aa825c8237 0x11640e081d8829f 0x153430581e482a3 0x556257869d0a92) (w 0x13fa032c35300c9 0x56c3d141578542 0x5de13b86c682e7 0x2c1c280830725)) (q (w 0x1c640b8818306aa 0xf920c2c3490f46 0xad42278165084e 0x6d61368628830f) (w 0x6fe216803704c5 0x1b5a0e0c0370c1d 0x9c412541cd826a 0x1b820e8c22702de)))))) (q (q (q (q (q (w 0x12942e941d3884e 0x7ce24f874483cb 0x7d611182690495 0x620e9c4a503a5) (w 0x174a0fbc4bf00ba 0x161c23e85350b12 0xac421384a30a26 0xe2c2ed420980f6)) (q (w 0x17c12a42118b0e 0x15f42c385370a9e 0x86425181fb0a26 0x7ee0be87a280bf) (w 0x3ba118c1790df9 0x189202bc0570202 0x30e32381930186 0x1e00480070135))) (q (q (w 0x92004c3490c35 0x15041b34025857a 0x91e00484068203 0x1082124c2b30bd5) (w 0x19c2126c49d06a6 0x4cc2de41d583aa 0x96e27385bc8267 0x16f2098c1310b79)) (q (w 0xdfc2de412d825a 0x98e1e685bc84bb 0x16f2133c3cb0b79 0xe042de426d879e) (w 0x4e609c85bc84e7 0x16f213cc3c90b79 0x49c2de41298252 0x48e09185bc824f)))) (q (q (q (w 0x16f209dc13b0b79 0xf7c2de4137826e 0xa3e1eb85bc8513 0x16f214ec3db0b79) (w 0xf642de42b387ba 0xba61e984ec857b 0x13ca17cc3d309d5 0x9ac1ea42fb854e)) (q (w 0x6e09a801a8653 0x3b209ac2770399 0x9dc06140ed8532 0xfbc0c8824c8187) (w 0x7361a9839c8323 0x2ea040c1810101 0x157c08482ff09be 0x9a4111816f031e))) (q (q (w 0xed41db84948177 0xcb60cb85f28657 0x1b02177c69905dd 0xe140e6432f85a6) (w 0x2120e6c3c7093a 0xe1c2e4408585a2 0x12f406c80568663 0x36624f832c80af)) (q (w 0x87c2bb80670479 0x14c2033c72507f2 0x100a196c2b70782 0x140c2ec85930d2a) (w 0xc2a19ec7230a66 0x98c26d43798972 0x17442c8437f8932 0xe2e22785048703))))) (q (q (q (q (w 0x132a0e9c1d309f1 0x4ec02843b389c6 0xac433c41298252 0xed615284a88277) (w 0x10cc1bb842706cd 0x9f41da84c50946 0x153429f858f0b02 0x88425585490a96)) (q (w 0xc1c26f436785ce 0xed6173805e860f 0xb601680a50cd5 0xede0b282a70801) (w 0x8fa040c2750101 0x2a009c0150026 0x35407440158cf6 0x1c1a074c4df0426))) (q (q (w 0x1e1a109c2c70e76 0x93c00543b9812e 0x93e2fb861f0e72 0xf2617382210d7d) (w 0x128417f86d90161 0x156431580588163 0x984084838903de 0x10ac06c84290236)) (q (w 0x18da02cc49f032e 0x1d6c0d440d9885e 0x144a084c2f70d1e 0x12a4080821f00f2) (w 0xfec251857f0b1e 0x46e2268449056e 0x15fc29a858f0e35 0xdcc2a941a98b0e)))) (q (q (q (w 0x144c1fe84c700f2 0x11f423d86210b1e 0xadc25185d30afe 0x9861f3841e83df) (w 0x7ce135819703e5 0x17a1e5c6210801 0x197426982f50826 0x166429b84a505e2)) (q (w 0xb742d642f58afa 0xf9c20442dd8b86 0x33604e80cc879b 0xf3e077801d01e1) (w 0x1a7a1e9c20b0c8d 0x10bc37d43d58576 0x1cd417d80fc87af 0x1d408b85a287b3))) (q (q (w 0x3f41c3861d0d4e 0x148a08bc3a70b3e 0xc8c256841303d6 0x153431784d509ae) (w 0x14b428185370b32 0x198411e80a10736 0x7ae153821905e2 0x27408780370191)) (q (w 0x14dc2a685190642 0xe9c2cf852d0a06 0x5cc2df43db854e 0xf6c0b9c2fb0476) (w 0xe9c2cf81eb00ea 0xbc410c82a700be 0xa9c10c817283d7 0x5cc04583da82e7))))))) (q (q (q (q (q (q (w 0xe9c2cf81eb0b46 0x45c27b41eb85e2 0x1b3428e85c30b66 0x16a417887050736) (w 0x45e29685990a6e 0x1dd400585c703a9 0x158c2c284cb0992 0xdc25f86eb0a12)) (q (w 0x15410241d5884a 0x28418f832103c2 0x14b429b85190c5e 0x171a1cdc5030a9a) (w 0x6cc2b643dd830a 0x49c028855908e6 0x16540e741b3826e 0x19ec2ca41cf82f6))) (q (q (w 0xf7418443df8926 0xdc1f2c0c90c06 0xb940878291016e 0x12e40ff831f064a) (w 0xf740d9410f87be 0x2dc1f281370622 0x67c0d340b7806e 0xb9430181cf0366)) (q (w 0x8641ee839b0612 0x43c25c8037084a 0x2f42d980b70556 0x164c2a6852d0a6e) (w 0x167c08b85c50a06 0x15fc1d284a3074e 0x9442d483990a56 0x167c08b81d50b86)))) (q (q (q (w 0xe942d484a3074e 0x17f205bc52b0afe 0x1ae2087c4250b8e 0xe8c08bc189013a) (w 0x19fc2dd4137849a 0x4da0d9c0b7033f 0x10942e383530db6 0x171424c82630366)) (q (w 0x2dc2dd852d0a6e 0x4de295857f0946 0x5f431e8747035d 0x9820d7c4250b76) (w 0x10942368413093a 0x1d8c0d741b38312 0x135c25283c70b86 0x62408781b309a6))) (q (q (w 0xbc4382865d013a 0x166429b85a9026e 0x128c05b85bb0a5a 0xe4a087c52b0afe) (w 0x14a41a481750c06 0x2c2ac8670826f 0x19401b802f0156 0x171c24e83530bf6)) (q (w 0xea42cf8385026e 0x16ec2518425021e 0x16a4295857f016e 0xea4053859e816f) (w 0xd8c1a582730016 0x7e4028803506c2 0x42c35a824d083a 0xd4c24e85fb073a))))) (q (q (q (q (w 0xd621285c70322 0xaa409e40a7870a 0x1a9c162871c8217 0x151c2e1410f8b3e) (w 0xd8c20d84190862 0x14e42c783a504e6 0x28417684fa826f 0x14c09b86b90c5e)) (q (w 0x69c0c4819500a2 0x2c1c480730ab2 0x56c1fd87250eea 0xaa42eb823b00f2) (w 0x167c01b810f0b46 0x16a410c8309074e 0x171c21285bf016e 0x49a039c0a70b76))) (q (q (w 0x1a4c28c40a1874a 0x156405080c9013a 0xc0ea40a183fe 0x143c2ce83a50b52) (w 0x62412985390a76 0x86401b80a1034e 0xa542dd84250b52 0x1d407285c305ce)) (q (w 0x2dc33a815b0d76 0x2861d3859e8007 0x16ec03985b30006 0xed2001c5c7014e) (w 0x81c2d44073852a 0x192c38840c9896e 0x17c03a82f10dd6 0x16cc06482a90bae)))) (q (q (q (w 0x32605b800300e6 0x15141ec85210021 0x460eb84b70596 0x2dc2d480c90b46) (w 0x32600180730b66 0x76414380d50ab1 0x12c36a836f036e 0xb24327800b007a)) (q (w 0x7ba01ec4b903ae 0xf42d1804b8236 0x56c0b0816905ca 0x8ec02f85c500ea) (w 0x170c15582f50bae 0x128c03985b30192 0x16a410c85bf0006 0x1e8c2cf4003816e))) (q (q (w 0xc0ad80b70216 0x8cc02b40c98b46 0xfa420787b506de 0x1712087c2c903ae) (w 0x17c17a82e5007a 0xc08784250946 0x16a405b80110b86 0x8e40ad80750192)) (q (w 0x1cc21286fa8193 0xc0ad80c90b66 0x442e1400380ea 0xaa415585b30b46) (w 0x86411d86750023 0x42064c0b70b52 0x324001823d0d76 0xe05b85a90432)))))) (q (q (q (q (q (w 0x13bc2d982cb0b51 0xd2c22240118d76 0x1014333836f08e2 0xd0c32284870712) (w 0xe5c32b8391088e 0x2de2df861d0992 0x1432064c27300a1 0x61c047410f861a)) (q (w 0xe142f88353011f 0x49c047849c824f 0x1c642df408f870a 0x49e001818706aa) (w 0xe243bf87750b95 0xcc431983e7092a 0x3c0d881c6826f 0xd1429280ff0002))) (q (q (w 0x15542b085270a9a 0xf0c2998503067a 0x50412481650a8e 0x4dc000c5bf0b06) (w 0x125c2d983df0972 0x7ac2e2812701ca 0xb8c10c808f0b76 0xc6c25f82370386)) (q (w 0xaac39085a30952 0x864000400f8006 0x4dc15587210952 0x16cc24b83df0972) (w 0x49c0f580e50b8a 0x70c17185a30b76 0xc6c25f82370006 0x182433f85be8003)))) (q (q (q (w 0x3c00082630b8a 0x5ca000c0030556 0xc00085970a6a 0x72407383248003) (w 0x160c0ad81ff09de 0xb432181ab0b7e 0xf7401b826f032e 0x144429a854f0556)) (q (w 0x160425184250b2e 0x5b4005400f8b26 0x9bc321872d02f6 0x23e21283dd006e) (w 0x1604251800f0b52 0x42d885a30b26 0x5a40b0804a801f 0x128c2c385350e36))) (q (q (w 0x12c0fd85be8097 0x16c42d185a9011e 0xb2025c00f0002 0xdc2ad871906aa) (w 0x16cc18682ae805b 0x61c0ab85c5032e 0xb42df85830e6e 0x16c4007804b04de)) (q (w 0x59419e40018002 0x9bc2d880030b06 0x1d841a185bf0dbe 0x4096808b0e3a) (w 0x58c2ea40018556 0x16fc1d3819e801f 0x42cf82090097 0x19440cc863281cb))))) (q (q (q (q (w 0x12741a980350c6a 0x128c1d385bb070a 0x3040068452806b 0x130c04e8589038a) (w 0x51410b847d04ca 0x8fc11e82e50b62 0x4ec192810b00ee 0x153c29a85070b1e)) (q (w 0x39401a85870afe 0x167c155807b022a 0x1194215400d8002 0x95c39185b30b62) (w 0x1924005815b0712 0x10a415586390286 0x8ec0ad86328183 0x30422384c308fa))) (q (q (w 0x168c1558429042a 0x4c403a874e8183 0x171423e8379047a 0x39615586970986) (w 0x1d3c34681230b4d 0xeac29080e78592 0x394223844d0aba 0xc18485b101cb)) (q (w 0x1cc436585b30b52 0x3042df8211086a 0x15fc29a858f00ee 0x167c15580350b0e) (w 0xd600685a30002 0x392060c7590f4d 0x1dc21a873103ae 0x16c429a858f0b66)))) (q (q (q (w 0xc2c3857f0422 0x171c0c384a30b52 0x42cf82ab0b7e 0xd601a800d0b46) (w 0x58c22583ab0ba9 0x6f42d4834d06de 0x56c0c781d70de2 0x254043823f0016)) (q (w 0x39622382ab00ea 0x75c164805701cd 0x60c1a8820280af 0x63c3d086f081cf) (w 0xeac07380c102e2 0x15c2d4844b078a 0x16c42d9837701ca 0x86410d821d0cca))) (q (q (w 0x111c2d182ab042e 0x71405f832480af 0x8ec2a783f508a6 0x1dc02b851300fa) (w 0x161c29a857f0b1e 0xaac00680350946 0x30203ec0010b3e 0x1d4073807d027e)) (q (w 0x163c03b80570a26 0x128c2c3857f0a6a 0x168c000859f0556 0x62238035001a) (w 0x111c00084250c0d 0x5c406c4001806a 0x8542e480c1091e 0x56c1eb4057884a)))))))) (q (q (q (q (q (q (q (w 0x14d4289823b00ea 0x128c2e9858708fa 0x168c155800100ae 0x67a000c035001a) (w 0xd12006c001074a 0x19c1e540358026 0x1de251857d0afe 0xfec047850b0b3d)) (q (w 0xefc2d8803500ee 0x130c2d480030aaa 0x16fc36583bb098a 0xd61558001001a) (w 0xe9403bc0a70b75 0x34000807d8946 0xf0408d84c6817f 0x1d4186803d0b46))) (q (q (w 0x17142d985b102b6 0x16a4001823b047a 0x1b2c23e84a50956 0x15fc29a858f006a) (w 0x342df80bf0b0e 0x3f2000c2ab0002 0xba2006c4cd0c3a 0x41c11580fd021e)) (q (w 0x16c43b38035896e 0xa542d180030b66 0xc6c14982a9054e 0x133a01ec0010b86) (w 0x16a416f85b3006a 0x1d4258800c806b 0xd408986bb0b8a 0x170c18d85a305be)))) (q (q (q (w 0x16a42c385350002 0x52006c0030b62 0x14c18a8493045e 0x1714102815b028e) (w 0x44c07686750b3e 0xc2d885350ae2 0x1bb40f381e303fe 0x562c3854f001a)) (q (w 0x19bc07584150055 0x3f403783870656 0x81c174849b099a 0x12dc165822b0516) (w 0x1bb417280150b66 0x16a400185b1001a 0x153c00085c30636 0xdd41db400d8b0e))) (q (q (w 0x13f42cf85570d92 0x79c03f807b03fe 0x5942bf86210a9e 0x87c10e847f09de) (w 0xbec2d8803d0bd6 0x16fc2c38535001a 0x119c1b88552802b 0xc34201812f0026)) (q (w 0x1d9c08382e9088e 0x12dc00a85a3059a 0x11fc10e821f0b62 0x17ac17d85b3042e) (w 0x340e18165052e 0x161c2bf85350c42 0xf400085c30636 0xe940cf807d0b7e))))) (q (q (q (q (w 0x14d42298674801b 0x144c2c3807f00f2 0x5d420484250946 0x1e7c005813f07d6) (w 0x86c372859f0a12 0x13242d185b30dd6 0x12cc3b187710b5e 0x42e1800d07ea)) (q (w 0x159c37540138b52 0x187435680fd0992 0x86c33a86bb00ea 0x14fc00085c3001a) (w 0x161c29a857d0b32 0xffc1078602802b 0xb2c27b85e708b2 0x128c00a85b3096e))) (q (q (w 0x16c42d480010b86 0x16c42d4808f0006 0xe9c03b402b8006 0xae015859f0026) (w 0xe3c28983430ef5 0x11641ff838700ea 0x13dc2f3844701fa 0x158c00a85b30596)) (q (w 0x16fc2d480010b86 0x128c2bf86210026 0xec3a140138056 0x13dc18580fd0262) (w 0xa542d185b3096e 0x16c400982930552 0x170c00685a90006 0xcc423340038002)))) (q (q (q (w 0xc0e1836906da 0x170c25b82cd099a 0x3742bf40138002 0x123c20f40158b0e) (w 0x109434581970f4e 0x127c15380150946 0x11e400181650a0a 0x4c39a83b30456)) (q (w 0x12dc16684cd088e 0xae00680010b86 0x16c405381eb0b75 0x59400a84a30056) (w 0x111c009873508aa 0xb343b384cd0dd6 0x12dc00182a7001a 0x119a009c0010b86))) (q (q (w 0xe3421b836504ba 0x2dc00586550d16 0x14243ba8037092e 0x7ac2cf85c50dd6) (w 0x14cc2dd85d9074e 0x12dc0e182fb014e 0x5425184250a0a 0xc153844702ca)) (q (w 0xfd400085c3001a 0x10dc01384228057 0xdc04d402787da 0xe5c1b283890062) (w 0xda412e83470f5a 0x127c0cb802708ce 0x109401585b10456 0x59428280150946)))))) (q (q (q (q (q (w 0x70c006823707ea 0x170c25b8003054e 0x2d422380130002 0x16fa00ac0010b86) (w 0x4629a8011005a 0x7fc172854d063d 0x13bc364806d0a06 0xc15385bf0b8e)) (q (w 0x128c2128247004f 0x167c3ba80110b0e 0x12dc00a84cd074e 0x16c411580010b86) (w 0x16c06840118b66 0xdc13786c900da 0xae25187610b8e 0x1b24036805b0dbd))) (q (q (w 0x16fc0b283b70a02 0x2a016c26f0006 0x9bc016879f0502 0x161c2bf85350c42) (w 0x121c1c483430056 0x1ec1c883970b3e 0x168c18d801100ea 0x132427184cd0026)) (q (w 0x170c00684b7002a 0x16cc2d8822b0002 0x16ac13c87808023 0x1c4c0568603073e) (w 0xb61c283910942 0x47431d80f90b7d 0xb404d80af04f2 0x12841c8876500ea)))) (q (q (q (w 0x442dd83850e26 0xc11b85b10456 0x170c2d984b70026 0x180a008c00d0002) (w 0x1094053864b0d06 0x1df402f85bb0b3e 0x1bac00882f103d6 0x4c2d180150992)) (q (w 0x170c00685b3096e 0x4600182a70002 0x3140c581710b8d 0x78402481ff0a3e) (w 0x3b418f83230312 0x140c29b854d04a6 0x1aec2d1813f0a5a 0xa9c03a808b0c06))) (q (q (w 0xc1738073084a 0x18fa009c0110436 0xf6c2e286eb07b2 0x192c30e85bb03d6) (w 0x42e1800d0026 0x3600882e70006 0xb9c006830f0b3d 0x360088003054e)) (q (w 0x1d94088863b0015 0x158c1c285bf0b42 0x170c1d385bb0cfe 0x16c400880030002) (w 0x1d40ae4013801a 0x1d8419880090e6a 0x9a004c77507ea 0x15fc251802b00ea))))) (q (q (q (q (w 0x242df82970a56 0xa9c3ba800b045a 0x342d880110006 0x170c009859f0a12) (w 0xb0401440018002 0x429e85b88007 0xe940da85ba8013 0x30c01980de801b)) (q (w 0x1bfa008c26f0346 0xdc0d140138046 0x32a00ac26f01ae 0x191c137813500c6) (w 0x191c13786228047 0x1ca2013c0150326 0x9c01180a5031e 0x30a00ac0150326))) (q (q (w 0x19dc028402387a6 0x2ca013c0a904b2 0x9bc00884df064e 0x4600a80230652) (w 0x440c98015004d 0xcc0ce80de804f 0x44011801504de 0x8c013826f019e)) (q (w 0x189432380c68023 0x56052808304de 0x7f2011c13901a1 0xdb417f805108ea) (w 0x11c12d83d10036 0x1c9c0458289057a 0x6fc13781390046 0xd1c0a5816d001a)))) (q (q (q (w 0x66c0d0879d06b2 0x9bc39681b50022 0x1adc2af800a8023 0x9bc396827305fe) (w 0x6fc0da835506be 0x363ba8011001a 0x1c9c00584df0291 0x173c323826f005e)) (q (w 0x6fc2ad8355002a 0x128a006c037001a 0x137c36740118bba 0x56135830105fe) (w 0x6e3b2806b0721 0x103c1f4833106dd 0x4a419f4027885e 0xfac06c402984b6))) (q (q (w 0xb621681908057 0x92c04885f90e15 0x121c11182690e72 0xf32018c3850712) (w 0x137c014403382b6 0xee116845e806b 0x560cb842d0029 0xcd409081f10211)) (q (w 0x5aa01ec5510456 0x2143ce404780f2 0x25c1d082710d82 0xec41bb80d28093) (w 0x131407d806906ce 0xa6c08f827f0986 0x152c2c7853f0956 0x8842a4853704aa))))))) (q (q (q (q (q (q (w 0xebc2ae405385ce 0x8ec246806707f2 0x112422685350b1e 0x128c0f285870afe) (w 0x145202dc1db094a 0x18cc203815b088e 0x9b4064405f87ce 0x18e094829d0512)) (q (w 0x19e1a580990725 0x1b7a034c4e90edd 0x6540bb406b8272 0x1442b581ba80db) (w 0x3d401c80d5003e 0x12ec099809501de 0xe2439c85ee803f 0x12404b83950ad6))) (q (q (w 0xbdc11580a28073 0x16da01ec26b007a 0xe601c80970c96 0x22024c08b0b81) (w 0x1242d685c10256 0x16e2004c5b90072 0x16e2004c00900d2 0xd02004c00905b2)) (q (w 0xce201cc33b060e 0x9dc01c8647060a 0x12613684de8073 0xaf201ac26d0069) (w 0x1862028c13104e6 0x6e1c282630036 0x138c2f88357051d 0x1a6389849904c6)))) (q (q (q (w 0x1be09c825b067d 0x96c014804909b5 0x12613b806e8053 0x2a039c1170841) (w 0x5f40d6407787de 0x139418c407d885e 0x11641a740838582 0x21626685e7088e)) (q (w 0x14fc29d858d0179 0x77c102408f8a86 0x154047827d01ee 0x12ac029832102fe) (w 0x14e11082e70536 0x17dc3858739065d 0xb4017800a80ab 0x12740328353085a))) (q (q (w 0x109c0d484a2805f 0x5840b4804680cb 0xeb43aa84c70952 0x61c1e082b700ca) (w 0x109c251857f0b1e 0xe62728038808f 0xfc40c681b902b1 0x17341698054811f)) (q (w 0x604112824a80ab 0x187c30b800a8147 0x16e409586de814b 0x1cec04940a78002) (w 0x2a63c385ac8127 0x60435840a7814e 0x22e04580a6815b 0x9dc2d680010b71))))) (q (q (q (q (w 0x802045c08b04ea 0x167c04b80a78c96 0x25e00085ad0116 0x192c2dd808b0141) (w 0x2be04b85b88143 0x167a059c08b0b81 0x98c14e40b5814e 0x19fc2e340b78402)) (q (w 0x144c1d385bb005a 0x16c410c808b0b3e 0x2bc13885ad04d6 0x21c04a800b017b) (w 0x170c15080a100ea 0x16cc05782710b5a 0x26057831b0012 0x1c0404a803f01e9))) (q (q (w 0xea4099801f079e 0x14020401f857e 0xfe18d82bf04f6 0x30432580750179) (w 0x16a415a83a70b76 0x7c2ca80e9007e 0x9ec00281030b86 0x9c42d6831b057e)) (q (w 0x24045859f015e 0x129c3cb85be810f 0x10204ac4b90b8a 0x21c04a85a90c26) (w 0x864045859f003e 0x9c42d6826b0b62 0x9ec00281030b86 0x2405782bf0636)))) (q (q (q (w 0xb64182873e800b 0x142dc86e90242 0x16c2004c09709a2 0x1740e185b300a6) (w 0x22c2cf81f70d4a 0x14049401f800a 0x16e41d481328083 0x22c2cf801f00bb)) (q (w 0x172004c0090b86 0x167c00485ad0002 0x96c05b40098116 0x24045859f0752) (w 0x7c16e80408013 0x242dc80010b5a 0xf4241825e8013 0xf602b85be803f))) (q (q (w 0x38c2d881e90bc2 0x7a02bc0090b8a 0xf4289401f857e 0x7c2d9821b094e) (w 0xbe42e282b500ae 0x14200fc009097e 0x14b417f85990dde 0x16cc15085e500ae)) (q (w 0xcdc1fb82e5007e 0x7c2d4861305aa 0x1714252831b000a 0x2425f82f90266) (w 0x86c253804a803f 0x7c03a80a6807b 0x1bd200fc08b0b3e 0x4cc01e85a90c26)))))) (q (q (q (q (w 0xc6c2e2808b0b3e 0x7c2ba85b30012 0x22c2cf83a9000a 0xacc12e80448013) (w 0x41408680f1079e 0x1c3c1a0820d09be 0x2cc09984e90e7e 0x1400485c305b2)) (q (w 0x16b416880408013 0xee42d640098012 0x1400485b90002 0x2600080a8800b) (w 0xac00fc5c70021 0x2438582450cd2 0x16cc14c84d105d6 0x168c08a80010b5a))) (q (q (w 0x1c2a004c5b9000a 0xee01881ed0076 0xdec38587130bf1 0x10e401d84670af6) (w 0x126c31f8031092a 0x88c2e286eb0962 0x16e400085ad0012 0x2600282e10172)) (q (w 0x5542df83c9033d 0x142d181150532 0xe9c03485ba8063 0x242d880310b8a) (w 0x16e400285b305c2 0xc60e180528013 0x16e400087890b59 0x1dc172801e8077)))) (q (q (w 0x16b4111814f07d6 0xa64008403d8002 0x126c2e2403f822a 0xfc17282eb0abe) (w 0x5640e581a5084a 0x224385818f007a 0x16c411181f50132 0xb6c0bc85c300a6)) (w 0x167c08a80090386 0x168c2d982990076 0x16e400085ad000a 0x13)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,532533),(1,139101174456416),(2,157),(3,810737553594581141),(4,864795044787716192),(6,12953510041),(7,262470491963585762160642637842),(8,468410099535675424),(9,108314177724565),(10,106115691372646),(12,77078318979195458072092697),(13,9408807850478272708704),(15,8412179204111463841824),(16,14094073989),(17,7121271958905895845984),(18,9445602263284059578521),(19,15369347236),(20,631424986975937237981108486240),(21,15369273507),(22,14429741158),(23,14429659238),(24,779191459374391351),(25,1062977070777024549),(26,77077249117588678384140384),(28,1148557006153941145),(35,4612149944720854261789),(36,9408708776785370882144),(39,1139541010469617722),(42,139101174431925),(44,9224403466734909448294),(45,38388006927212794295525426),(47,574473393917625385828212973618),(49,1153061705292824672),(50,4612149944717901332509),(51,14094344325),(53,869295893421129824),(54,8560158541698083004518),(55,77076142299430157857005664),(57,6288156113757382596284453310881845),(62,1031430429352501401),(64,125906229338259),(65,140204712665275),(66,881489781753500189722934026338),(70,846777897163366533),(71,1058443780712333475),(79,26296424243129542303260697),(81,1031427131354554516),(82,846777897163366532),(86,125906430894228),(88,7932969247590541836432),(90,1245332),(93,1107991623487627427),(102,828746454008922135),(109,11363649242107526488084),(112,631407757753685665945309585428),(121,8560320680631121092741),(128,269902968419188923580549472274),(156,106113677860960),(157,11806479192865823236121),(168,5132036470128870390920601306169484),(170,314467297753778837210207068185),(194,15369183335),(224,101165338640531),(230,14429241439),(232,106115020120212),(233,38388006913679455357952045),(238,8707709976289488314501),(242,572025879401398332),(246,125906363785364),(249,106115422937190),(256,1753113),(265,139100771778741),(280,102816485318809),(295,12617973941),(301,141304358510688),(307,140202699612256),(310,140202699120736),(322,933444572537806650574681514013),(326,1605718),(327,140752388227168),(334,140752387833952),(375,137453383360614),(388,102815948365926),(393,1148519072331612335),(395,12282405017),(398,1044941228771410065),(406,38388006895661207953637405),(408,1876187),(425,14430036070),(437,138554371768492),(447,9445881521097653338208),(448,563007134535999517),(449,1860102652768829490),(453,563006585048506404),(473,1148557009979146336),(490,1031430430090764466),(494,10268516455),(497,3800475185030400983044),(532,15638241382),(534,1908838),(543,77380661294717442282938542),(554,139104127590618),(558,139104126533676),(571,70124486552012696202944549),(582,1711437685778513980),(587,17114783846),(590,16577650790),(596,1711436583984922653),(608,1720444884026351671),(623,12953460894),(632,9076766462650938220691),(634,218255339962372),(641,3449141),(649,468407350152544276),(666,3547445),(667,3383607),(675,14611532742963090653213),(692,3449189),(695,14094344354),(705,125352715067437),(711,3416445),(712,1711436584387567645),(714,12550824068),(716,3383679),(736,1245281),(739,15301681255),(740,1876178),(745,563017030879215676),(747,1387141674270367764),(752,468407350286786580),(753,37783433354935644885319712),(758,218258158952452),(765,118211594076262),(769,10872889493),(770,129757943210180),(774,869297544769216676),(776,1391671665398423588),(777,11878793260),(778,869294245496012936),(784,3416421),(785,101165808427158),(789,15369281682),(792,63472442907452805719957540),(800,1139511872942653613),(803,106114550341785),(806,9445881521096176820326),(813,1396185707433091094),(817,129757943210148),(819,1603340847884836900),(822,1711437685778645052),(834,855785096552530022),(836,127558718603397),(840,1031425481885647001),(845,102816485318758),(849,1396185707433091110),(852,139100771754137),(857,116010826244244),(858,15235039383),(870,1720444885033271358),(872,106115020202132),(881,9224227824150619988131),(893,127558718095508),(897,102816686710957),(901,12148031637),(904,1753185),(907,38388006945207401595723808),(925,103366442524837),(932,15369650324),(934,99517748945029),(937,102816485318804),(938,15385147558008749203476),(940,14161297540),(945,130307496837164),(962,12148015257),(963,12349513876),(965,1482905),(983,1876149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1662441,get4 s1662441 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1662441 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x2413a82430169 0x262dc80010b5a 0xee13a808d0149 0x6201ec4b10765) (w 0x93c13485b10062 0x42d6803b0b3e 0x16fa018c03d0b86 0x9a42d881550f5e)) (q (w 0x171401d859f049e 0x16cc14c80090062 0x42d680050b46 0x9d434840098b72) (w 0x60400483a90b3e 0xc62dc80010b5a 0x170400083170b59 0x167c01785ba8077))) (q (q (w 0xb9c00f83a9074a 0xa64018803b0b62 0x168c00481190b66 0x1a12004c5b9000a) (w 0x5613585c7002a 0x16a42d686410b85 0x168c151829f054a 0xd421f4031800a)) (q (w 0x96c13583030626 0x7740a88614806b 0x5e40058017003a 0x170c11482270da2) (w 0xa9401885a90c26 0x142d182930546 0x24138831b0b66 0x144c20984c0802f)))) (q (q (q (w 0x2742dd83850bf6 0xbcc351865b013e 0x8f429685990a6e 0x88400285a3053e) (w 0x6c2dd401d8b66 0x171405c8005074e 0xa7200dc237003a 0x96c09c84df04da)) (q (w 0x740708048803b 0x196c04e8622803b 0x9dc09c801d0b8a 0x14b429b801b0b3e) (w 0xa7c1108009047a 0x6e2d980050b46 0x1ec2cf827700d5 0x142d1801b00ea))) (q (q (w 0x9c4056401b8012 0xac385401d8012 0x16fc0c0801d0077 0x5c12d85c503a6) (w 0x16a42d980550b86 0x16b4138824f059e 0xea00ec0090036 0x2b400d85ad0302)) (q (w 0x2400d85ad04e2 0x744359856e8077 0x6c2d6800904e2 0xdf4133836e807f) (w 0x6941ae835b051e 0x63404780430346 0x14031804d0416 0x90412281d30b8a))))) (q (q (q (q (w 0xdac01f80990e16 0x16a400e803b0b7e 0x15412785c3059e 0x6c2d68271002e) (w 0x80200dc0090b66 0x1400380bb0942 0x1e004800d0b3e 0x762d9821b0a25)) (q (w 0x172424786890eb1 0x16b400e8425002a 0x16cc01880070e16 0x2400d85b104d6) (w 0x4c1c7400780ea 0x6c2d880070926 0x16c41358787000f 0x18aa009c0090036))) (q (q (w 0x543a486fb0712 0x16b403d801d084a 0x167c00285a30026 0x9ac0188007001a) (w 0x16cc004801b0b62 0x8bc010800a8027 0x1c0098493045a 0x1702003c01b0b62)) (q (w 0x1c0048013801a 0x2c0338234802b 0x16ea00ac0150926 0x4941d280cf0156) (w 0x167c01b81a309be 0x54c00380090752 0x9dc2e0401b829a 0x1c004801b003b)))) (q (q (q (w 0x861d480068037 0x842cf82770381 0x2400d801500e2 0xa7c00b85ac802b) (w 0x5e2d980050b46 0x10b4323833300d9 0x16fc2c186670f0a 0x244125815b0302)) (q (w 0x164c2b480210b3e 0xb3c2e185a90b22 0x168c138824f00aa 0x1c00485b3000a) (w 0xbc3884015802a 0x1c2e080070037 0x5941f086308043 0x6142dd85bf070a))) (q (q (w 0x16b400b8007074a 0xe416b85a9002a 0xbe2cf83dd0012 0x14dc01b80cd0cb5) (w 0x128c289857d00ea 0x86c00b802f0b8a 0xf7400a85ad0b66 0x170a00ac0210b3e)) (q (w 0x167c1ee80150702 0x1c2d980050b46 0x7400383a90042 0x16c200ac0070012) (w 0x2400380150026 0x410985ac800f 0xea40014009800e 0x2600380090b72)))))) (q (q (q (q (q (w 0x16e41d48003000d 0x7c19884548027 0x9a42d882f1099a 0x2400285a3022a) (w 0x4c00085ad058e 0x212004c007096e 0xf84251857f0c42 0x16a43b1845d0b8e)) (q (w 0xb1c2668009055a 0x168c00980010b5a 0x1c25b84bf000a 0x1c04185b88013) (w 0xea401e40138b8a 0x4c00085ad058e 0x2600485c5000e 0x198a009c1810055))) (q (q (w 0xbc42238011084a 0x16c400c85c50e2e 0x4c385875303da 0x1c00285a30562) (w 0x4e0c080090b86 0x4c00ac3d50b71 0xa32009c007044a 0x168c15b85b1013e)) (q (w 0x111c3024017800a 0x16ea00ec3490cda 0x56c1d3831d0162 0x742cb8535047e) (w 0x10941a4801704d6 0x142d182b700f6 0x42dc80090b86 0x8fc254800e802f)))) (q (q (q (w 0x114422585350b1e 0x161c2bf821f043a 0x5c251851303ca 0x142d182b700f6) (w 0x16ea007c0090b86 0xbf42d8837f013e 0x171425c803504b6 0xadc1d48007001e)) (q (w 0x242e180050b46 0x802007c0010b72 0x12e412d801786fe 0x7e00085b9000e) (w 0x109428185930039 0x762d885e10bae 0x13c4079809b0e91 0x10bc25080b1070a))) (q (q (w 0x2e400283a70b76 0x16b400085b904d6 0xb9400f85c5003a 0xadc03d83a9001e) (w 0x170c00285a30b5a 0x1094344400f8012 0x124410b85950a26 0xadc03d8007001e)) (q (w 0x170c00285a30b5a 0x5f4013400f8012 0x52007c00f0b52 0x3c1128013022a) (w 0x3e00380050b46 0x1c15d82710e75 0x4e00382710c1a 0x64371870b0ea5))))) (q (q (q (q (w 0x16c417885c50972 0x170c003824f04d2 0xdcc2f6401585ca 0x59c1fe8547098e) (w 0xb0c2d4838b0b06 0x15fc310858f002a 0x45415884a30022 0x142d180130b72)) (q (w 0x171c00485c3000e 0x4600785bf07c2 0x59406d85830c21 0x96c17e8016802b) (w 0x16e41d485c50972 0x1c00885ad0002 0x4041de8754802f 0x87c22684490afe))) (q (q (w 0x16c0f284a300ca 0x1ec15b8015002e 0x16fc2e380110b5a 0x168c00485c3001e) (w 0xf8c1c14009800a 0x12a424683c30722 0x1d403c807f0b1e 0x128c2f0857d0afe)) (q (w 0x142d182b7094a 0x16e400685b10432 0x3e004859f0002 0x242cf81850b7d) (w 0x11c309806e8023 0x171417e8011089e 0x1c00285a3001e 0x167c00085b904ee)))) (q (q (q (w 0x242cf83dd0012 0x5611880068023 0x16a42c180910145 0x442d68275002a) (w 0x46004859f000e 0x92c00480910b3d 0x242cf827502de 0x151a00ac007044a)) (q (w 0x59c0af858f09ea 0x44251838b0afe 0x171c00285a30572 0x167c03080810b7e) (w 0x1d342cf40178012 0x7600382250012 0x5c00e80150015 0x2c38185a88017))) (q (q (w 0x242cf800704ea 0x3c12d85c48017 0x168c2df85c7008e 0x16b400085b9000a) (w 0x184c012807d0016 0x16e413b80070b52 0x167c00585ad0002 0xa14251400f8012)) (q (w 0x142d1800f056e 0x16e400685b10022 0x167c00585ad0002 0x242cf83dd0012) (w 0x9ec02784cc8017 0x16e400382c1096e 0x2c2e1800f8002 0x4435485ac8023))))))) (q (q (q (q (w 0x167c003800b0b86 0xcc11d40098012 0x111c2df85350852 0x128c2e9805b0b0e) (w 0x168c25282b70012 0x180c011400b800a 0x16a401b832d0612 0x168c2df858307f6)) (q (w 0x9dc0048007000a 0x16e400685b10432 0xadc004805f0002 0x2c21280050b46) (w 0x16e400685b10432 0x2402f40118002 0x109400285a3056e 0xdc23b40158016))) (q (q (w 0x42dc82770b7e 0x14d411d8015084a 0xadc008866d0b2e 0x86400580050b46) (w 0x42dc800d0b62 0x1934014400b8b8a 0x6a006c49704b6 0x12e417e800d0012)) (q (w 0x9dc00785c30016 0x2400380010b72 0x2c3c585ac8017 0x3618686848017) (w 0x42d682ef0401 0x12dc005859f0012 0xc2dc400f800e 0x167c1d48007001e)))) (q (q (q (w 0x1a6c00c40038016 0x16ec0e686cc801f 0x4ec2a483a70b32 0x94400785c505e2) (w 0x142d18009000e 0x42d680030b86 0x178a007c00b0b3e 0x16a402c84a50b06)) (q (w 0x93c17282830b8a 0x9a4342800d0e06 0x16b4112800f0b62 0xc6c00081150562) (w 0x2400380050b46 0xc2e1800b0b3e 0x400985b88003 0x17ec35a8072801b))) (q (q (w 0xd4c016849d070a 0x109429685bb0a6e 0xadc2f085d7074e 0x168c00685ad00f6) (w 0x16c400185c3000a 0x2400085b903e6 0x5859f000e 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h44 h56 h58 h59 h60 h64 h84 h100 h106 h110 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have good : Claims4 f s1662441 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1184,(R Z2565 u58 58),(R u1 Z6 1)⟩,⟨Z469,Z1475,(R (R (R u57 Z2929 57) u58 58) u59 59),Z469⟩,⟨(R u71 Z739 71),Z1585,Z3331,(R u71 Z739 71)⟩,⟨(R u84 Z905 84),(R u100 Z2055 100),Z3860,(R u84 Z905 84)⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1248 57),Z2644,(R u65 Z69 65)⟩,⟨Z512,Z1507,(R u121 Z3041 121),Z512⟩,⟨Z787,(R (R Z1629 u28 28) u64 64),Z3506,Z787⟩,⟨(R u84 Z1009 84),(R Z2220 u108 108),Z3961,(R u84 Z1009 84)⟩⟩,⟨⟨Z293,Z1320,(R u101 Z2742 101),Z293⟩,⟨(R Z567 u28 28),Z1530,(R (R Z3179 u58 58) u64 64),(R Z567 u28 28)⟩,⟨(R u1 Z814 1),Z1658,Z3591,(R u1 Z814 1)⟩,⟨(R Z1075 u69 69),Z2345,(R (R Z4158 u56 56) u120 120),(R Z1075 u69 69)⟩⟩,⟨⟨Z387,Z1391,Z2799,Z387⟩,⟨(R Z647 u69 69),Z1550,Z3263,(R Z647 u69 69)⟩,⟨Z873,(R (R u100 Z1868 100) u108 108),Z3670,Z873⟩,⟨(R u7 Z1135 7),(R u57 Z2490 57),(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1210,(R Z2589 u122 122),(R u65 Z31 65)⟩,⟨(R u106 Z476 106),Z1495,(R u121 Z2938 121),(R u106 Z476 106)⟩,⟨(R u71 Z748 71),Z1590,Z3341,(R u71 Z748 71)⟩,⟨Z917,(R u121 (R u106 Z2100 106) 121),Z3866,Z917⟩⟩,⟨⟨Z178,(R u121 Z1271 121),(R u100 Z2676 100),Z178⟩,⟨Z525,Z1512,(R u57 Z3111 57),Z525⟩,⟨Z794,Z1638,Z3534,Z794⟩,⟨(R u84 Z1020 84),(R u60 (R u44 Z2242 44) 60),(R (R Z4013 u56 56) u120 120),(R u84 Z1020 84)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1337 u122 122),Z2758,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z594 u108 108),Z1534,(R (R Z3205 u110 110) u122 122),(R Z594 u108 108)⟩,⟨(R u65 Z840 65),(R u106 (R u100 Z1752 100) 106),Z3614,(R u65 Z840 65)⟩,⟨Z1102,Z2409,Z1102,Z1102⟩⟩,⟨⟨(R u1 Z398 1),(R u84 Z1422 84),(R Z2803 u120 120),(R u1 Z398 1)⟩,⟨Z679,Z1556,Z3306,Z679⟩,⟨Z884,(R u101 Z1891 101),Z3778,Z884⟩,⟨(R u7 Z1145 7),(R u121 Z2519 121),(R u7 Z1145 7),(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1222,Z2594,(R u1 Z43 1)⟩,⟨(R u106 Z482 106),Z1499,(R u121 Z2943 121),(R u106 Z482 106)⟩,⟨Z761,Z1595,Z3388,Z761⟩,⟨(R u84 Z947 84),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3875,(R u84 Z947 84)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R u121 Z1279 121),(R u37 Z2703 37),(R u100 (R u84 Z183 84) 100)⟩,⟨Z538,Z1516,(R u121 Z3132 121),Z538⟩,⟨Z799,Z1645,Z3566,Z799⟩,⟨(R Z1049 u5 5),(R u37 Z2285 37),(R (R Z4046 u56 56) u120 120),(R Z1049 u5 5)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1341,Z2773,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z598 u108 108),Z1538,Z3211,(R Z598 u108 108)⟩,⟨(R u65 Z849 65),(R u106 Z1758 106),Z3620,(R u65 Z849 65)⟩,⟨Z1109,(R Z2434 u103 103),Z1109,Z1109⟩⟩,⟨⟨(R u65 Z427 65),(R u84 Z1431 84),Z2843,(R u65 Z427 65)⟩,⟨(R Z702 u110 110),Z1560,Z3317,(R Z702 u110 110)⟩,⟨(R u84 Z894 84),Z1905,Z3824,(R u84 Z894 84)⟩,⟨(R u71 Z1167 71),(R u121 Z2532 121),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z1239 57),Z2636,(R u65 Z64 65)⟩,⟨(R u106 Z486 106),Z1503,(R u121 Z3037 121),(R u106 Z486 106)⟩,⟨Z774,Z1604,Z3488,Z774⟩,⟨(R u84 Z999 84),Z2170,Z3880,(R u84 Z999 84)⟩⟩,⟨⟨Z284,Z1305,(R u101 Z2732 101),Z284⟩,⟨Z546,Z1520,(R u121 Z3144 121),Z546⟩,⟨Z803,Z1654,Z3574,Z803⟩,⟨Z1062,(R Z2325 u110 110),(R (R Z4075 u56 56) u120 120),Z1062⟩⟩,⟨⟨(R u71 Z366 71),Z1384,Z2788,(R u71 Z366 71)⟩,⟨Z635,Z1542,Z3259,Z635⟩,⟨Z859,(R u100 Z1856 100),Z3661,Z859⟩,⟨Z1123,(R (R Z2483 u108 108) u110 110),Z1123,Z1123⟩⟩,⟨⟨Z446,(R Z1443 u124 124),(R (R Z2856 u103 103) u120 120),Z446⟩,⟨(R u7 Z710 7),Z1581,Z3324,(R u7 Z710 7)⟩,⟨(R u84 Z901 84),(R u101 Z1934 101),Z3835,(R u84 Z901 84)⟩,⟨(R u71 Z1174 71),Z2548,(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1196,(R Z2566 u58 58),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u106 Z470 106),Z1477,(R u121 Z2935 121),(R u106 Z470 106)⟩,⟨(R u71 Z742 71),Z1586,Z3333,(R u71 Z742 71)⟩,⟨(R u84 Z906 84),Z2064,Z3861,(R u84 Z906 84)⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1265 121),Z2646,(R u65 Z70 65)⟩,⟨Z520,Z1508,(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),Z520⟩,⟨Z788,(R Z1630 u64 64),Z3524,Z788⟩,⟨(R u84 Z1017 84),(R Z2221 u108 108),(R (R Z3976 u56 56) u120 120),(R u84 Z1017 84)⟩⟩,⟨⟨(R Z294 u69 69),Z1326,(R u101 Z2745 101),(R Z294 u69 69)⟩,⟨Z577,Z1531,(R (R Z3180 u58 58) u64 64),Z577⟩,⟨(R u1 Z817 1),Z1712,Z3593,(R u1 Z817 1)⟩,⟨Z1076,Z2349,(R (R Z4163 u56 56) u120 120),Z1076⟩⟩,⟨⟨(R u1 Z389 1),Z1392,(R Z2800 u120 120),(R u1 Z389 1)⟩,⟨Z652,Z1552,Z3293,Z652⟩,⟨Z881,(R (R u100 Z1869 100) u108 108),Z3746,Z881⟩,⟨(R u7 Z1137 7),(R u57 Z2499 57),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u84 Z1213 84),(R Z2591 u122 122),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u106 Z479 106),Z1496,(R u121 Z2940 121),(R u106 Z479 106)⟩,⟨(R u71 Z749 71),Z1591,Z3382,(R u71 Z749 71)⟩,⟨(R (R Z940 u3 3) u20 20),(R u121 Z2106 121),Z3868,(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨(R u84 Z179 84),(R u121 Z1274 121),(R u84 Z2677 84),(R u84 Z179 84)⟩,⟨Z526,Z1513,(R u57 Z3112 57),Z526⟩,⟨Z796,Z1639,Z3545,Z796⟩,⟨(R u84 Z1021 84),Z2276,Z4015,(R u84 Z1021 84)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1338 u122 122),Z2762,(R u71 Z320 71)⟩,⟨(R Z595 u108 108),Z1535,(R (R Z3207 u110 110) u122 122),(R Z595 u108 108)⟩,⟨(R u65 Z843 65),(R u106 (R u100 Z1753 100) 106),Z3615,(R u65 Z843 65)⟩,⟨Z1104,Z2411,Z1104,Z1104⟩⟩,⟨⟨(R u65 Z415 65),(R u84 Z1425 84),(R Z2805 u120 120),(R u65 Z415 65)⟩,⟨Z680,Z1557,(R (R Z3311 u120 120) u124 124),Z680⟩,⟨(R Z887 u20 20),(R u101 Z1892 101),Z3780,(R Z887 u20 20)⟩,⟨(R u7 Z1148 7),(R u121 Z2523 121),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u84 Z1225 84),Z2601,(R u1 Z44 1)⟩,⟨Z483,Z1500,(R u121 Z2944 121),Z483⟩,⟨Z768,Z1597,Z3439,Z768⟩,⟨(R u84 Z948 84),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3876,(R u84 Z948 84)⟩⟩,⟨⟨(R u84 Z184 84),(R u121 Z1280 121),(R u37 Z2710 37),(R u84 Z184 84)⟩,⟨(R Z540 u67 67),Z1517,(R u121 Z3136 121),(R Z540 u67 67)⟩,⟨Z800,Z1646,Z3568,Z800⟩,⟨Z1051,(R u101 Z2317 101),(R (R Z4061 u56 56) u120 120),Z1051⟩⟩,⟨⟨Z334,(R (R Z1363 u28 28) u59 59),(R Z2776 u56 56),Z334⟩,⟨(R Z621 u5 5),Z1539,(R (R Z3233 u59 59) u64 64),(R Z621 u5 5)⟩,⟨(R u65 Z851 65),(R u100 Z1799 100),Z3632,(R u65 Z851 65)⟩,⟨Z1112,Z2435,Z1112,Z1112⟩⟩,⟨⟨Z436,Z1432,Z2850,Z436⟩,⟨(R Z703 u110 110),Z1566,Z3319,(R Z703 u110 110)⟩,⟨Z895,(R u37 Z1910 37),Z3825,Z895⟩,⟨(R u71 Z1169 71),(R Z2537 u97 97),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1242 57),Z2640,(R u65 Z65 65)⟩,⟨Z487,Z1504,(R u121 Z3038 121),Z487⟩,⟨Z775,Z1606,Z3500,Z775⟩,⟨(R u84 Z1000 84),(R u44 Z2177 44),Z3881,(R u84 Z1000 84)⟩⟩,⟨⟨Z287,(R (R Z1310 u28 28) u58 58),(R u101 Z2734 101),Z287⟩,⟨(R u44 Z550 44),Z1527,(R u121 Z3149 121),(R u44 Z550 44)⟩,⟨Z804,Z1655,Z3575,Z804⟩,⟨Z1064,Z2332,(R (R Z4143 u56 56) u120 120),Z1064⟩⟩,⟨⟨(R u71 Z368 71),Z1388,Z2796,(R u71 Z368 71)⟩,⟨Z637,Z1544,Z3260,Z637⟩,⟨Z864,(R u100 Z1860 100),Z3663,Z864⟩,⟨Z1126,(R (R Z2484 u108 108) u110 110),Z1126,Z1126⟩⟩,⟨⟨Z452,Z1447,(R u57 Z2923 57),Z452⟩,⟨(R u7 Z716 7),Z1582,Z3325,(R u7 Z716 7)⟩,⟨(R u84 Z902 84),(R u101 Z1937 101),Z3854,(R u84 Z902 84)⟩,⟨(R u71 Z1175 71),Z2554,(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1205 u20 20) u56 56),(R Z2567 u58 58),(R u65 Z21 65)⟩,⟨Z472,Z1481,(R u121 Z2936 121),Z472⟩,⟨(R u71 Z745 71),Z1588,Z3335,(R u71 Z745 71)⟩,⟨Z907,(R u121 (R u106 Z2093 106) 121),Z3862,Z907⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1268 121),Z2647,(R u65 Z71 65)⟩,⟨Z522,Z1510,(R u57 Z3106 57),Z522⟩,⟨Z790,(R (R Z1632 u28 28) u64 64),Z3525,Z790⟩,⟨(R u84 Z1018 84),(R u60 (R u44 Z2229 44) 60),Z3999,(R u84 Z1018 84)⟩⟩,⟨⟨(R Z296 u69 69),Z1331,Z2748,(R Z296 u69 69)⟩,⟨Z586,Z1532,(R (R Z3181 u58 58) u64 64),Z586⟩,⟨(R u1 Z819 1),(R (R (R Z1734 u33 33) u36 36) u42 42),Z3596,(R u1 Z819 1)⟩,⟨Z1089,(R Z2351 u42 42),(R (R Z4164 u56 56) u120 120),Z1089⟩⟩,⟨⟨(R u1 Z392 1),Z1393,(R Z2801 u120 120),(R u1 Z392 1)⟩,⟨Z656,Z1553,Z3294,Z656⟩,⟨Z882,(R (R u100 Z1870 100) u108 108),Z3756,Z882⟩,⟨(R u7 Z1139 7),(R u57 Z2503 57),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u84 Z1219 84),(R Z2592 u122 122),(R u1 Z38 1)⟩,⟨Z480,Z1497,(R u121 Z2941 121),Z480⟩,⟨(R u71 Z751 71),Z1592,Z3384,(R u71 Z751 71)⟩,⟨(R u84 Z944 84),(R u106 Z2152 106),Z3873,(R u84 Z944 84)⟩⟩,⟨⟨(R u84 Z181 84),(R u121 Z1276 121),(R u100 (R u84 Z2683 84) 100),(R u84 Z181 84)⟩,⟨Z529,Z1514,(R u57 Z3116 57),Z529⟩,⟨Z797,Z1641,Z3563,Z797⟩,⟨(R u84 Z1022 84),(R u37 Z2278 37),(R (R Z4030 u56 56) u120 120),(R u84 Z1022 84)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1339 u122 122),Z2770,(R u71 Z321 71)⟩,⟨(R Z596 u108 108),Z1536,(R (R Z3209 u110 110) u122 122),(R Z596 u108 108)⟩,⟨(R u65 Z845 65),(R u106 Z1755 106),Z3616,(R u65 Z845 65)⟩,⟨Z1106,Z2414,Z1106,Z1106⟩⟩,⟨⟨(R u65 Z418 65),Z1426,Z2806,(R u65 Z418 65)⟩,⟨Z699,Z1558,(R (R Z3315 u120 120) u124 124),Z699⟩,⟨(R u84 Z891 84),(R u101 Z1901 101),Z3810,(R u84 Z891 84)⟩,⟨(R u71 Z1163 71),(R u121 Z2525 121),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1232 u120 120),Z2621,(R u1 Z45 1)⟩,⟨(R u106 Z484 106),Z1501,(R (R u121 Z2945 121) u122 122),(R u106 Z484 106)⟩,⟨Z770,Z1598,Z3449,Z770⟩,⟨(R u84 Z950 84),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3877,(R u84 Z950 84)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z1282,(R u37 Z2716 37),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z541 u67 67),Z1518,(R u121 Z3137 121),(R Z541 u67 67)⟩,⟨Z801,Z1652,Z3570,Z801⟩,⟨Z1054,(R u101 Z2320 101),Z4063,Z1054⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1364 u28 28) u59 59),Z2784,(R u7 Z342 7)⟩,⟨Z628,Z1540,(R (R Z3234 u59 59) u64 64),Z628⟩,⟨(R u65 Z853 65),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3635,(R u65 Z853 65)⟩,⟨Z1117,(R u44 Z2448 44),Z1117,Z1117⟩⟩,⟨⟨Z440,(R u84 Z1434 84),(R (R Z2853 u103 103) u120 120),Z440⟩,⟨(R Z704 u110 110),Z1568,Z3321,(R Z704 u110 110)⟩,⟨Z897,(R u37 Z1911 37),Z3830,Z897⟩,⟨(R u71 Z1171 71),Z2541,(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 Z1244 57),Z2641,(R u65 Z66 65)⟩,⟨Z493,Z1505,(R u121 Z3039 121),Z493⟩,⟨Z778,Z1614,Z3501,Z778⟩,⟨(R u84 Z1002 84),(R Z2217 u108 108),Z3883,(R u84 Z1002 84)⟩⟩,⟨⟨Z290,(R (R Z1311 u28 28) u58 58),(R u101 Z2736 101),Z290⟩,⟨(R u44 Z553 44),Z1528,(R u121 Z3150 121),(R u44 Z553 44)⟩,⟨Z805,Z1656,Z3579,Z805⟩,⟨Z1067,Z2339,(R (R Z4149 u56 56) u120 120),Z1067⟩⟩,⟨⟨(R u71 Z369 71),Z1389,Z2797,(R u71 Z369 71)⟩,⟨Z641,Z1545,Z3261,Z641⟩,⟨Z869,(R u100 Z1863 100),Z3665,Z869⟩,⟨Z1128,(R Z2485 u110 110),Z1128,Z1128⟩⟩,⟨⟨Z454,Z1469,(R u57 Z2925 57),Z454⟩,⟨(R u71 Z733 71),Z1583,Z3327,(R u71 Z733 71)⟩,⟨(R u84 Z903 84),(R Z1957 u110 110),Z3858,(R u84 Z903 84)⟩,⟨Z1177,(R Z2562 u58 58),Z1177,Z1177⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u84 Z1209 84),(R Z2588 u122 122),(R u65 Z22 65)⟩,⟨(R u106 Z473 106),Z1494,(R u121 Z2937 121),(R u106 Z473 106)⟩,⟨(R u71 Z746 71),Z1589,Z3339,(R u71 Z746 71)⟩,⟨Z910,(R u121 (R u106 Z2096 106) 121),Z3864,Z910⟩⟩,⟨⟨Z87,(R u121 Z1270 121),(R u60 Z2649 60),Z87⟩,⟨Z523,Z1511,(R u57 Z3110 57),Z523⟩,⟨Z791,Z1634,Z3531,Z791⟩,⟨(R u84 Z1019 84),(R u60 (R u44 Z2233 44) 60),Z4001,(R u84 Z1019 84)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1336 u122 122),Z2753,(R Z298 u69 69)⟩,⟨Z593,Z1533,(R (R Z3184 u58 58) u64 64),Z593⟩,⟨(R u1 Z823 1),(R u106 (R u100 Z1749 100) 106),Z3613,(R u1 Z823 1)⟩,⟨Z1101,Z2382,Z1101,Z1101⟩⟩,⟨⟨(R u1 Z396 1),Z1421,(R Z2802 u120 120),(R u1 Z396 1)⟩,⟨Z663,Z1554,Z3300,Z663⟩,⟨Z883,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3776,Z883⟩,⟨(R u7 Z1141 7),(R u121 Z2516 121),(R u7 Z1141 7),(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u84 Z1220 84),(R Z2593 u122 122),(R u1 Z42 1)⟩,⟨(R u106 Z481 106),Z1498,(R u121 Z2942 121),(R u106 Z481 106)⟩,⟨Z758,Z1594,Z3385,Z758⟩,⟨(R u84 Z945 84),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3874,(R u84 Z945 84)⟩⟩,⟨⟨(R u100 Z182 100),(R u121 Z1277 121),(R u100 (R u84 Z2689 84) 100),(R u100 Z182 100)⟩,⟨Z535,Z1515,(R u57 Z3118 57),Z535⟩,⟨Z798,Z1642,Z3564,Z798⟩,⟨(R Z1046 u5 5),(R u37 Z2281 37),Z4032,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1340 u122 122),Z2771,(R u71 Z330 71)⟩,⟨(R Z597 u108 108),Z1537,(R (R Z3210 u110 110) u122 122),(R Z597 u108 108)⟩,⟨(R u65 Z847 65),(R u106 Z1756 106),Z3619,(R u65 Z847 65)⟩,⟨Z1107,Z2418,Z1107,Z1107⟩⟩,⟨⟨(R u65 Z424 65),(R u84 Z1428 84),(R (R Z2829 u39 39) u56 56),(R u65 Z424 65)⟩,⟨(R Z701 u110 110),Z1559,(R (R Z3316 u120 120) u124 124),(R Z701 u110 110)⟩,⟨(R u84 Z892 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3820,(R u84 Z892 84)⟩,⟨(R u71 Z1165 71),(R u121 Z2529 121),(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1235,Z2633,(R u65 Z63 65)⟩,⟨(R u106 Z485 106),Z1502,(R u121 Z3036 121),(R u106 Z485 106)⟩,⟨Z772,Z1603,Z3469,Z772⟩,⟨(R u84 Z952 84),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3879,(R u84 Z952 84)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z1288,(R u101 Z2729 101),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z545 u67 67),Z1519,(R u121 Z3138 121),(R Z545 u67 67)⟩,⟨Z802,Z1653,Z3572,Z802⟩,⟨Z1058,(R u101 Z2322 101),Z4071,Z1058⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1365 u28 28) u59 59),Z2786,(R u71 Z362 71)⟩,⟨Z631,Z1541,(R (R Z3236 u59 59) u64 64),Z631⟩,⟨(R u65 Z856 65),(R u100 Z1845 100),Z3641,(R u65 Z856 65)⟩,⟨Z1121,(R (R Z2482 u108 108) u110 110),Z1121,Z1121⟩⟩,⟨⟨Z443,(R u84 Z1437 84),(R (R Z2855 u103 103) u120 120),Z443⟩,⟨(R u7 Z707 7),Z1580,Z3322,(R u7 Z707 7)⟩,⟨Z899,(R u37 Z1913 37),Z3833,Z899⟩,⟨(R u71 Z1172 71),Z2542,(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 Z1245 57),Z2642,(R u65 Z68 65)⟩,⟨Z503,Z1506,(R u121 Z3040 121),Z503⟩,⟨Z780,(R (R Z1628 u28 28) u64 64),Z3505,Z780⟩,⟨(R u84 Z1004 84),(R Z2219 u108 108),(R (R Z3956 u56 56) u120 120),(R u84 Z1004 84)⟩⟩,⟨⟨Z291,(R (R Z1314 u28 28) u58 58),(R u101 Z2740 101),Z291⟩,⟨(R u44 Z559 44),Z1529,Z3158,(R u44 Z559 44)⟩,⟨Z811,Z1657,Z3589,Z811⟩,⟨(R Z1072 u69 69),Z2343,(R (R Z4154 u56 56) u120 120),(R Z1072 u69 69)⟩⟩,⟨⟨Z386,Z1390,Z2798,Z386⟩,⟨Z644,Z1546,Z3262,Z644⟩,⟨Z871,(R (R u100 Z1866 100) u108 108),Z3666,Z871⟩,⟨(R u7 Z1132 7),(R (R Z2487 u108 108) u110 110),(R u7 Z1132 7),(R u7 Z1132 7)⟩⟩,⟨⟨Z457,Z1470,(R u57 Z2927 57),Z457⟩,⟨(R u71 Z736 71),Z1584,Z3328,(R u71 Z736 71)⟩,⟨(R u84 Z904 84),(R u100 Z2048 100),Z3859,(R u84 Z904 84)⟩,⟨Z1182,(R Z2563 u58 58),Z1182,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
