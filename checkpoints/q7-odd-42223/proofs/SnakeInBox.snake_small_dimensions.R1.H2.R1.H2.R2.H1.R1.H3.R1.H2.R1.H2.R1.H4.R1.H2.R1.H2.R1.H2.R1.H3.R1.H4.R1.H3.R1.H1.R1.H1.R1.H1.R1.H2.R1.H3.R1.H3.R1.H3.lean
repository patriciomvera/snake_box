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
private def s2391772 : Store4 := (node (node (node (node (node (lf 1106053) (lf 9076653869361651826838) (lf 8523833403) (lf 1106053)) (node (lf 1220629) (lf 1153027620231053472) (lf 3539321) (lf 1220629)) (node (lf 106113677910173) (lf 1720516) (lf 123156845821996) (lf 106113677910173)) (node (lf 7315267629) (lf 1108016365720846502) (lf 138552827412566) (lf 7315267629))) (node (node (lf 13221601413) (lf 1126004372998013082) (lf 16980590828) (lf 13221601413)) (node (lf 1237015) (lf 15369543813) (lf 1597575) (lf 1237015)) (node (lf 8265006124671624773776) (lf 14967070875) (lf 139650057355316) (lf 8265006124671624773776)) (node (lf 12819226791) (lf 15906726061) (lf 12819226791) (lf 12819226791))) (node (node (lf 1253513) (lf 8389140509) (lf 17249050849) (lf 1253513)) (node (lf 828750302635278472) (lf 1925325) (lf 13087473688) (lf 828750302635278472)) (node (lf 15369347237) (lf 9371954918371161129118) (lf 139650460008506) (lf 15369347237)) (node (lf 1581233) (lf 9372022478413690945710) (lf 1581233) (lf 1581233))) (node (node (lf 1695919) (lf 140200686117047) (lf 3227975) (lf 1695919)) (node (lf 86321998758028) (lf 1712335) (lf 10469629980) (lf 86321998758028)) (node (lf 828759099600830600) (lf 8634112179769926238370) (lf 16913031292) (lf 828759099600830600)) (node (lf 1387137825643986964) (lf 1859763) (lf 1387137825643986964) (lf 1387137825643986964)))) (node (node (node (lf 1204359) (lf 12416639129) (lf 16980598971) (lf 1204359)) (node (lf 10537312403) (lf 680003) (lf 3441021) (lf 10537312403)) (node (lf 123708011454623) (lf 1605780) (lf 139649520484396) (lf 123708011454623)) (node (lf 130303739125901) (lf 7047274597) (lf 138553498501216) (lf 130303739125901))) (node (node (lf 7231862348606289805445) (lf 4362559517) (lf 1720444884832075838) (lf 7231862348606289805445)) (node (lf 100615985504407) (lf 8486466157489704943750) (lf 14362402902) (lf 100615985504407)) (node (lf 11476983971) (lf 68725987057693) (lf 12214460470) (lf 11476983971)) (node (lf 11879702701) (lf 15906676909) (lf 11879702701) (lf 11879702701))) (node (node (lf 112711552966797) (lf 8388976669) (lf 3350935) (lf 112711552966797)) (node (lf 120409073885339) (lf 1925315) (lf 123155503644696) (lf 120409073885339)) (node (lf 99517413499013) (lf 123709957996704) (lf 117660629778496) (lf 99517413499013)) (node (lf 3691421747) (lf 1153052362329948336) (lf 3691421747) (lf 3691421747))) (node (node (lf 10805715085) (lf 105015911309471) (lf 3227987) (lf 10805715085)) (node (lf 10805829787) (lf 1712333) (lf 125354795368476) (lf 10805829787)) (node (lf 101166882275464) (lf 13134550210374361710628) (lf 15033172047) (lf 101166882275464)) (node (lf 101167217918100) (lf 17114783959) (lf 101167217918100) (lf 101167217918100)))) (node (node (node (lf 1597603) (lf 12953526425) (lf 16846250171) (lf 1597603)) (node (lf 99516071190661) (lf 1859779) (lf 10201653272) (lf 99516071190661)) (node (lf 106113677893777) (lf 1108007568553951382) (lf 13087703092) (lf 106113677893777)) (node (lf 1062946280693907596) (lf 16040943787) (lf 139654889193596) (lf 1062946280693907596))) (node (node (lf 1368199) (lf 8389091381) (lf 9445881521099734106302) (lf 1368199)) (node (lf 6715326495144419672198) (lf 13960265864) (lf 16912539772) (lf 6715326495144419672198)) (node (lf 1351717) (lf 123710025195735) (lf 105565599039546) (lf 1351717)) (node (lf 12953460911) (lf 139104127393965) (lf 12953460911) (lf 12953460911))) (node (node (lf 647199) (lf 69823350956087) (lf 3211535) (lf 647199)) (node (lf 1286173) (lf 15906513101) (lf 139648178307096) (lf 1286173)) (node (lf 12282290339) (lf 1859683) (lf 138551351017536) (lf 12282290339)) (node (lf 12148170915) (lf 2056439) (lf 12148170915) (lf 12148170915))) (node (node (lf 14027071633) (lf 9371810785588483047582) (lf 3359079) (lf 14027071633)) (node (lf 10671579287) (lf 15101206673) (lf 98967589650476) (lf 10671579287)) (node (lf 129205167038635) (lf 129757741613220) (lf 15436734566) (lf 129205167038635)) (node (lf 1499191) (lf 16577650871) (lf 1499191) (lf 1499191)))) (node (node (node (lf 11074084997) (lf 138001260044443) (lf 1711436586065690716) (lf 11074084997)) (node (lf 10537312389) (lf 1876165) (lf 12080701492) (lf 10537312389)) (node (lf 123705863905425) (lf 712729) (lf 123157382692916) (lf 123705863905425)) (node (lf 12819243183) (lf 68726792478821) (lf 12819243183) (lf 12819243183))) (node (node (lf 10268778629) (lf 4362510365) (lf 17249067261) (lf 10268778629)) (node (lf 6789122479188201341064) (lf 876623) (lf 98966247473176) (lf 6789122479188201341064)) (node (lf 15369281699) (lf 140202833862815) (lf 117660227125306) (lf 15369281699)) (node (lf 106114751766673) (lf 17114718443) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1433745) (lf 106115691405471) (lf 3522869) (lf 1433745)) (node (lf 720662262378037388) (lf 1062963875027648652) (lf 102265050841116) (lf 720662262378037388)) (node (lf 15503646887) (lf 15369789603) (lf 14362001475) (lf 15503646887)) (node (lf 12282388627) (lf 2056419) (lf 12282388627) (lf 12282388627))) (node (node (lf 10403094675) (lf 1441187619047604256) (lf 3408249) (lf 10403094675)) (node (lf 14966841503) (lf 1794259) (lf 13087637548) (lf 14966841503)) (node (lf 1053944579064430763) (lf 131407143526599) (lf 17047347326) (lf 1053944579064430763)) (node (lf 7010591510958326464662) (lf 8389615723) (lf 7010591510958326464662) (lf 7010591510958326464662))))) (node (node (node (node (lf 1204357) (lf 12416639157) (lf 17114833147) (lf 1204357)) (node (lf 99516071190675) (lf 9445602264933327044768) (lf 3219847) (lf 99516071190675)) (node (lf 123705863954589) (lf 1720468) (lf 125355869110316) (lf 123705863954589)) (node (lf 97318390292621) (lf 1071983720075411622) (lf 139652339056726) (lf 97318390292621))) (node (node (lf 11074183301) (lf 1126002723126591642) (lf 17181941996) (lf 11074183301)) (node (lf 47832447000599) (lf 1630279) (lf 1105999) (lf 47832447000599)) (node (lf 8265006124671624741008) (lf 1126021967331868826) (lf 102266795671606) (lf 8265006124671624741008)) (node (lf 16040452263) (lf 139104127639725) (lf 16040452263) (lf 16040452263))) (node (node (lf 95117487743109) (lf 3557138461) (lf 17249050817) (lf 95117487743109)) (node (lf 828750302635262088) (lf 1794255) (lf 10201194520) (lf 828750302635262088)) (node (lf 12148056197) (lf 9371950412022486253726) (lf 13087801408) (lf 12148056197)) (node (lf 1450129) (lf 140753462198480) (lf 1450129) (lf 1450129))) (node (node (lf 927837191354318982) (lf 140200686117039) (lf 3195211) (lf 927837191354318982)) (node (lf 87971467526284) (lf 1695943) (lf 13892812828) (lf 87971467526284)) (node (lf 101166882275492) (lf 1876069) (lf 17047249022) (lf 101166882275492)) (node (lf 101716973740181) (lf 1728691) (lf 101716973740181) (lf 101716973740181)))) (node (node (node (lf 1335431) (lf 12953526453) (lf 17114816747) (lf 1335431)) (node (lf 12147925139) (lf 1614019) (lf 3359103) (lf 12147925139)) (node (lf 88521223381137) (lf 1761367) (lf 100067638165556) (lf 88521223381137)) (node (lf 130303739076749) (lf 7449960547) (lf 139653010145376) (lf 130303739076749))) (node (node (lf 581639) (lf 8389140539) (lf 1720444884831944766) (lf 581639)) (node (lf 118208171548823) (lf 14027382981) (lf 15033491552) (lf 118208171548823)) (node (lf 12013887651) (lf 1826911) (lf 13893025846) (lf 12013887651)) (node (lf 106114751783085) (lf 16980484301) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 918820095555379332) (lf 1564735) (lf 3416479) (lf 918820095555379332)) (node (lf 120409073868947) (lf 1925339) (lf 125354526933016) (lf 120409073868947)) (node (lf 8412526040113556504708) (lf 140752589668512) (lf 123158187999296) (lf 8412526040113556504708)) (node (lf 3959873587) (lf 140753461969072) (lf 3959873587) (lf 3959873587))) (node (node (lf 14026940557) (lf 140200551866543) (lf 3391845) (lf 14026940557)) (node (lf 10805829783) (lf 15101206733) (lf 126454307012636) (lf 10805829783)) (node (lf 101166882259080) (lf 129757741859012) (lf 15034081376) (lf 101166882259080)) (node (lf 828761849185206420) (lf 17114783927) (lf 828761849185206420) (lf 828761849185206420)))) (node (node (node (lf 873787397950718084) (lf 1531963) (lf 16846119099) (lf 873787397950718084)) (node (lf 10268876933) (lf 1613893) (lf 10469212167) (lf 10268876933)) (node (lf 123705863938193) (lf 1108003719927611542) (lf 12080242740) (lf 123705863938193)) (node (lf 1062946280693858444) (lf 15772442795) (lf 1062946280693858444) (lf 1062946280693858444))) (node (node (lf 1630343) (lf 8389091373) (lf 9445881521099733975230) (lf 1630343)) (node (lf 7895918115861830975622) (lf 13960249480) (lf 17046757502) (lf 7895918115861830975622)) (node (lf 55528894341157) (lf 140202833862875) (lf 13087752250) (lf 55528894341157)) (node (lf 12953460909) (lf 9298226494919463764140) (lf 12953460909) (lf 12953460909))) (node (node (lf 647215) (lf 69823216705591) (lf 3244303) (lf 647215)) (node (lf 88521223397525) (lf 15906480325) (lf 94568469331996) (lf 88521223397525)) (node (lf 15503515811) (lf 6913040483) (lf 139650862661696) (lf 15503515811)) (node (lf 12148170899) (lf 2023651) (lf 12148170899) (lf 12148170899))) (node (node (lf 7674638256168252833928) (lf 9371806279240076607646) (lf 3391859) (lf 7674638256168252833928)) (node (lf 12819095707) (lf 1712273) (lf 100067101294636) (lf 12819095707)) (node (lf 129204361715875) (lf 1892455) (lf 16912449615) (lf 129204361715875)) (node (lf 1396149973036711974) (lf 3080296) (lf 1396149973036711974) (lf 1396149973036711974)))) (node (node (node (lf 13221568645) (lf 855786745484361882) (lf 140754468946156) (lf 13221568645)) (node (lf 12147990677) (lf 1613957) (lf 12214919222) (lf 12147990677)) (node (lf 123708011454617) (lf 794649) (lf 125356405981236) (lf 123708011454617)) (node (lf 11745452199) (lf 68726792429645) (lf 11745452199) (lf 11745452199))) (node (node (lf 10268844169) (lf 8389140533) (lf 17249067233) (lf 10268844169)) (node (lf 720660063086346376) (lf 12175328519692063703106) (lf 100065759117336) (lf 720660063086346376)) (node (lf 99517413499043) (lf 140202699612375) (lf 123157785346106) (lf 99517413499043)) (node (lf 12953460909) (lf 17114718439) (lf 12953460909) (lf 12953460909))) (node (node (lf 1695889) (lf 140200686117051) (lf 3359031) (lf 1695889)) (node (lf 720662262378037388) (lf 647239) (lf 105563585773596) (lf 720662262378037388)) (node (lf 127005875298467) (lf 15772475619) (lf 15033983072) (lf 127005875298467)) (node (lf 12550824099) (lf 2056403) (lf 12550824099) (lf 12550824099))) (node (node (lf 12013707411) (lf 869299194036617376) (lf 3424633) (lf 12013707411)) (node (lf 1318945) (lf 1728659) (lf 11543371820) (lf 1318945)) (node (lf 1053944579064422562) (lf 135805726941383) (lf 123159664394326) (lf 1053944579064422562)) (node (lf 9076653869361651925158) (lf 8389615707) (lf 9076653869361651925158) (lf 9076653869361651925158))))) (node (node (node (node (lf 1335429) (lf 101717107974297) (lf 16980599019) (lf 1335429)) (node (lf 10268876947) (lf 1153027619828400288) (lf 3391869) (lf 10268876947)) (node (lf 106113677910169) (lf 14094467220) (lf 126455380754476) (lf 106113677910169)) (node (lf 130304007577771) (lf 1108012517094375590) (lf 125359358771296) (lf 130304007577771))) (node (node (lf 13221666949) (lf 4362559541) (lf 2089087) (lf 13221666949)) (node (lf 100615582834835) (lf 12027664488512300269574) (lf 1695879) (lf 100615582834835)) (node (lf 11208532131) (lf 68725987057755) (lf 105565330604086) (lf 11208532131)) (node (lf 16040583343) (lf 16980484325) (lf 16040583343) (lf 16040583343))) (node (node (lf 95118293082253) (lf 8389042221) (lf 17248821441) (lf 95118293082253)) (node (lf 102815008792731) (lf 1925327) (lf 13892780056) (lf 102815008792731)) (node (lf 15369412773) (lf 1843297) (lf 12885549120) (lf 15369412773)) (node (lf 12953460881) (lf 140753462198448) (lf 12953460881) (lf 12953460881))) (node (node (lf 1187857) (lf 140200686117023) (lf 3244363) (lf 1187857)) (node (lf 6375596055) (lf 1827023) (lf 117658213859356) (lf 6375596055)) (node (lf 96768164659336) (lf 13134568226422340206660) (lf 14362001487) (lf 96768164659336)) (node (lf 101716973625493) (lf 1126035161941164210) (lf 101716973625493) (lf 101716973625493)))) (node (node (node (lf 1335443) (lf 106115288703129) (lf 17114816731) (lf 1335443)) (node (lf 99516339658901) (lf 1630403) (lf 3383707) (lf 99516339658901)) (node (lf 106113677893785) (lf 6376054807) (lf 102266661453876) (lf 106113677893785)) (node (lf 792728653582860428) (lf 16040960235) (lf 138553766936676) (lf 792728653582860428))) (node (node (lf 1122439) (lf 3959857197) (lf 140203773386943) (lf 1122439)) (node (lf 118209782161559) (lf 13960265924) (lf 15301927012) (lf 118209782161559)) (node (lf 15235113123) (lf 69825498701915) (lf 123157516910646) (lf 15235113123)) (node (lf 12953460911) (lf 16980484269) (lf 12953460911) (lf 12953460911))) (node (node (lf 918828891648401540) (lf 35738356244535) (lf 3482023) (lf 918828891648401540)) (node (lf 981871590655615122) (lf 1053962173398220994) (lf 126454038577176) (lf 981871590655615122)) (node (lf 1368103) (lf 1153045214564843680) (lf 125357211287616) (lf 1368103)) (node (lf 12282405043) (lf 140753327751344) (lf 12282405043) (lf 12282405043))) (node (node (lf 10805715081) (lf 140200551866527) (lf 3424613) (lf 10805715081)) (node (lf 12819112095) (lf 14027432081) (lf 138548935098396) (lf 12819112095)) (node (lf 102816082665643) (lf 129757741858980) (lf 15301640271) (lf 102816082665643)) (node (lf 99517749035156) (lf 16577781975) (lf 99517749035156) (lf 99517749035156)))) (node (node (node (lf 9463472261) (lf 105015911211163) (lf 2072701) (lf 9463472261)) (node (lf 12147957909) (lf 1679557) (lf 10470088732) (lf 12147957909)) (node (lf 123708011454621) (lf 9076798001593970114710) (lf 13893009460) (lf 123708011454621)) (node (lf 7449468967) (lf 9224444023324234498218) (lf 7449468967) (lf 7449468967))) (node (node (lf 9731907717) (lf 8389091357) (lf 9445881521099197104318) (lf 9731907717)) (node (lf 7896026205551422750854) (lf 647245) (lf 85772107743256) (lf 7896026205551422750854)) (node (lf 11611185315) (lf 123710025195679) (lf 12482895930) (lf 11611185315)) (node (lf 11879686289) (lf 1957999) (lf 11879686289) (lf 11879686289))) (node (node (lf 9961593105864873607174) (lf 106115691405495) (lf 3326223) (lf 9961593105864873607174)) (node (lf 88521223397517) (lf 13758931085) (lf 98966515908636) (lf 88521223397517)) (node (lf 12282355879) (lf 15504023779) (lf 1597519) (lf 12282355879)) (node (lf 12550856883) (lf 2023635) (lf 12550856883) (lf 12550856883))) (node (node (lf 5570224147) (lf 1581121) (lf 3252619) (lf 5570224147)) (node (lf 14966579355) (lf 12470404365078690807826) (lf 102266124582956) (lf 14966579355)) (node (lf 129205167022243) (lf 13208364209916567371846) (lf 16913129596) (lf 129205167022243)) (node (lf 1396149973036711958) (lf 2056315) (lf 1396149973036711958) (lf 1396149973036711958)))) (node (node (node (lf 10000375941) (lf 1126004372998078634) (lf 140754468946156) (lf 10000375941)) (node (lf 12147925125) (lf 15369609413) (lf 12483354682) (lf 12147925125)) (node (lf 123708011454609) (lf 14967070931) (lf 126455917625396) (lf 123708011454609)) (node (lf 12819226795) (lf 15906726117) (lf 12819226795) (lf 12819226795))) (node (node (lf 10268844169) (lf 4362444829) (lf 17249067201) (lf 10268844169)) (node (lf 828750302635278484) (lf 1695949) (lf 102264782405656) (lf 828750302635278484)) (node (lf 12148121765) (lf 140202699579551) (lf 126456320278586) (lf 12148121765)) (node (lf 11879686289) (lf 16040911023) (lf 11879686289) (lf 11879686289))) (node (node (lf 1433759) (lf 106115691372719) (lf 3424567) (lf 1433759)) (node (lf 87971467575444) (lf 778319) (lf 10469531676) (lf 87971467575444)) (node (lf 8486322024707295297670) (lf 15504007331) (lf 15302418532) (lf 8486322024707295297670)) (node (lf 12550824083) (lf 2056371) (lf 12550824083) (lf 12550824083))) (node (node (lf 10403111059) (lf 1153027620231119024) (lf 3449251) (lf 10403111059)) (node (lf 35736342732825) (lf 14698602707) (lf 13892943916) (lf 35736342732825)) (node (lf 1417261) (lf 131407143297191) (lf 125358687682646) (lf 1417261)) (node (lf 9076653869361651925142) (lf 8523833451) (lf 9076653869361651925142) (lf 9076653869361651925142))))) (node (node (node (node (lf 1597573) (lf 12953526455) (lf 16980599003) (lf 1597573)) (node (lf 99516339626131) (lf 581699) (lf 3416479) (lf 99516339626131)) (node (lf 123705863954585) (lf 14094467220) (lf 138550008840236) (lf 123705863954585)) (node (lf 130303739125925) (lf 1108016365720617126) (lf 126458870415456) (lf 130303739125925))) (node (node (lf 13221798021) (lf 4362559533) (lf 1720444884832075870) (lf 13221798021)) (node (lf 118207768879251) (lf 15503909063) (lf 14362001415) (lf 118207768879251)) (node (lf 11476967587) (lf 68725987057741) (lf 13087719478) (lf 11476967587)) (node (lf 1450033) (lf 15906676941) (lf 1450033) (lf 1450033))) (node (node (lf 95118293049477) (lf 8389042205) (lf 1157564759124213952) (lf 95118293049477)) (node (lf 102814874558611) (lf 1794243) (lf 117657945423896) (lf 102814874558611)) (node (lf 15369281669) (lf 140752589668560) (lf 13893107776) (lf 15369281669)) (node (lf 1466419) (lf 130857723101360) (lf 1466419) (lf 1466419))) (node (node (lf 9731940489) (lf 105015911309487) (lf 3342667) (lf 9731940489)) (node (lf 6375858207) (lf 1958095) (lf 123155772080156) (lf 6375858207)) (node (lf 101166211170440) (lf 13134568226422340206628) (lf 14362992726) (lf 101166211170440)) (node (lf 101167217918116) (lf 17114783975) (lf 101167217918116) (lf 101167217918116)))) (node (node (node (lf 1597587) (lf 12416622745) (lf 17114816699) (lf 1597587)) (node (lf 10537345173) (lf 1728707) (lf 3441023) (lf 10537345173)) (node (lf 123705863938201) (lf 1108007568553951430) (lf 105565196386356) (lf 123705863938201)) (node (lf 1062946280693907620) (lf 15906726059) (lf 138553901154406) (lf 1062946280693907620))) (node (node (lf 1237127) (lf 3959857181) (lf 9445881521099734106334) (lf 1237127)) (node (lf 118209782145171) (lf 13289160840) (lf 15436144742) (lf 118209782145171)) (node (lf 8338730055520019054755) (lf 69825498701911) (lf 138550679928886) (lf 8338730055520019054755)) (node (lf 1450159) (lf 15906480301) (lf 1450159) (lf 1450159))) (node (node (lf 647185) (lf 69823350956091) (lf 3547567) (lf 647185)) (node (lf 981886983952621714) (lf 14027432133) (lf 138548666662936) (lf 981886983952621714)) (node (lf 11745419427) (lf 140752589553824) (lf 126456722931776) (lf 11745419427)) (node (lf 12550840499) (lf 1666398938913718322) (lf 12550840499) (lf 12550840499))) (node (node (lf 11879587985) (lf 140200551833775) (lf 3457381) (lf 11879587985)) (node (lf 14966595743) (lf 1843409) (lf 139648446742556) (lf 14966595743)) (node (lf 102815948431523) (lf 125909249589412) (lf 15302516836) (lf 102815948431523)) (node (lf 101167217803412) (lf 16577781943) (lf 101167217803412) (lf 101167217803412)))) (node (node (node (lf 10000343173) (lf 102816351084699) (lf 8389501021) (lf 10000343173)) (node (lf 99516339626117) (lf 15369609413) (lf 11543830572) (lf 99516339626117)) (node (lf 106113677861009) (lf 794711) (lf 117659824472116) (lf 106113677861009)) (node (lf 7449600047) (lf 1941613) (lf 7449600047) (lf 7449600047))) (node (node (lf 10268778629) (lf 4362510381) (lf 9445881518900173848766) (lf 10268778629)) (node (lf 1253401) (lf 745551) (lf 94568200896536) (lf 1253401)) (node (lf 12148056227) (lf 140202833862871) (lf 13893058618) (lf 12148056227)) (node (lf 1450157) (lf 16040943847) (lf 1450157) (lf 1450157))) (node (node (lf 1302673) (lf 106115691405487) (lf 3375413) (lf 1302673)) (node (lf 86322065875085) (lf 15906480269) (lf 100066027552796) (lf 86322065875085)) (node (lf 15503581351) (lf 15772459235) (lf 1695939) (lf 15503581351)) (node (lf 12282388643) (lf 2023603) (lf 12282388643) (lf 12282388643))) (node (node (lf 10134659219) (lf 4362592305) (lf 3375481) (lf 10134659219)) (node (lf 14966579351) (lf 1761491) (lf 105564659515436) (lf 14966579351)) (node (lf 1053937981860438178) (lf 13208337187768711561254) (lf 17046683727) (lf 1053937981860438178)) (node (lf 1396146124410372118) (lf 8523849851) (lf 1396146124410372118) (lf 1396146124410372118)))) (node (node (node (lf 11074117765) (lf 1126004372998078618) (lf 17181942010) (lf 11074117765)) (node (lf 6641530511650192507012) (lf 13758931077) (lf 12886007872) (lf 6641530511650192507012)) (node (lf 7084274890716363292816) (lf 16846151899) (lf 138550545711156) (lf 7084274890716363292816)) (node (lf 16040452267) (lf 16980484331) (lf 16040452267) (lf 16040452267))) (node (node (lf 1187977) (lf 8389140525) (lf 141304358772929) (lf 1187977)) (node (lf 828746454143238280) (lf 1794253) (lf 105563317338136) (lf 828746454143238280)) (node (lf 11611185285) (lf 8265145767599913156766) (lf 138550948364346) (lf 11611185285)) (node (lf 12953460881) (lf 17114718383) (lf 12953460881) (lf 12953460881))) (node (node (lf 1695903) (lf 106115691372703) (lf 3522881) (lf 1695903)) (node (lf 87971467575436) (lf 909391) (lf 13087506460) (lf 87971467575436)) (node (lf 11879637129) (lf 15772442787) (lf 15436636262) (lf 11879637129)) (node (lf 1482805) (lf 1859795) (lf 1482805) (lf 1482805))) (node (node (lf 7748434236364146507923) (lf 1153027620231119008) (lf 3473785) (lf 7748434236364146507923)) (node (lf 53330676293657) (lf 14430134419) (lf 117659287601196) (lf 53330676293657)) (node (lf 3288703013) (lf 1108016365720846534) (lf 126458199326806) (lf 3288703013)) (node (lf 9076626847213796245654) (lf 8523833435) (lf 9076626847213796245654) (lf 9076626847213796245654))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x131a2c9c2990601 0x4a2cac3170636 0x50c00942c98592 0x10341664597826e) (w 0x8540c845998816 0x121424384788b37 0x117e227845e8b3b 0x11c22cfc48d08b5)) (q (w 0x82c13e4471891a 0x121624384848b43 0x11522d1c47707e5 0x7b2224c0550892) (w 0xbec18144558136 0xbdc18745a5810a 0x113e22784588b4f 0x6f40c9806b0799))) (q (q (w 0x11f422e44598752 0xbdc188445d891e 0x16ae0ec80128b53 0x16b6078807d0161) (w 0x122a23dc47d08f5 0x22c0f445af891a 0xbdc18945b183a6 0x16d614983048b67)) (q (w 0xaec228848308c5 0x7041e5445180aa 0x120e04a80be88c7 0x1276299849d0025) (w 0x4a236c47d08d9 0xf7c180447d810a 0xd4c1c483688a67 0x16de17782b086d3)))) (q (q (q (w 0x143a2dcc38907e5 0x2fa2ddc20f0422 0x70427b45bd810a 0x21418145bf836e) (w 0x4f410581608b83 0x20c0f441618366 0xe122e2c1d30b87 0xfa418845c7854e)) (q (w 0x112c23c85b88b93 0x11f4182444b88d6 0x108a23ec3df06b2 0x11141a745cb875a) (w 0xc0a2e7c2ef0b9b 0xa3415745d185f2 0x4dc0f345d38516 0x5a4092814a8bab))) (q (q (w 0x121c235414b82d6 0x175e0d6806288d7 0x176614c847d06dd 0x176e17082e30561) (w 0x17760d6815502d1 0x18a2efc25d03f1 0x8022f0c19901da 0x177c12e85e387ae)) (q (w 0x96403145df82aa 0x63c16b804a8bcb 0x7240f942d7831a 0x174e2e980128bcf) (w 0x7fa0f0c1c903c1 0xdba2f4c15103ae 0x4f40b545eb8532 0x112c1b445ed8366))))) (q (q (q (q (w 0x21417d830486d3 0xa642ec81390026 0xa9c1f683128897 0xfcc226847e8bb3) (w 0xeec218444d88de 0x4f40db816a88df 0x17be1d2836c88ff 0x172a2f8c13b03d9)) (q (w 0x67403145f38886 0x8dc11d85068beb 0x17e60d781688bef 0x133a2fdc16f031d) (w 0x55403145fd8476 0x5a4092816a8bff 0x98c1328062824b 0x180e11284f48c03))) (q (q (w 0x101c1664605846e 0xc0a304c4050c0f 0x6a4031460b87be 0x88c07685f48c1b) (w 0x95c2f245f5843e 0x183e17b83028bcb 0x5bc1114611811e 0x185621c841e8c27)) (q (w 0x18a2d5c1d70b55 0x140230bc26b04da 0x87230cc589047e 0xfc40fe426784ce) (w 0x18762f984b68c37 0x17b230fc29906d5 0x6840b445ed8416 0x99e0b682668c43)))) (q (q (q (w 0x18c0628269043d 0x6bc1e5426784ce 0xf7c1c24269877e 0x181a311c2a70bb2) (w 0x108c20f839f0756 0x13b41fb84ee8c0f 0xd9a312c4410876 0xbcc031462786a6)) (q (w 0x175e0e285d68c53 0x1664315c2950601 0x100c237459987b6 0xe414d82ae88df) (w 0xd740a983848073 0x176405380390026 0x137c24a82a707da 0x24c182462d85ee))) (q (q (w 0x13a422582990c5f 0xbdc31684eb0712 0xc6c18b84b509ca 0x112e1f984df092a) (w 0x18b61ce835706d5 0x18a318c2f70b25 0x18c42744633835e 0xa6415646358712)) (q (w 0xbbc31a82a90c6f 0x1254275838909d2 0x18d627384e309be 0xe7416682f90601) (w 0xd5414c836b074e 0x54c1db8380873b 0xbec17c8013059a 0x13521eac3d507be)))))) (q (q (q (q (q (w 0x13b42698597048a 0xe3c1cf83a1025e 0x134a2cbc4df092a 0x6dc27684db047e) (w 0xf0c1e38441088a 0x54c1c083d70b2e 0xedc26f84950026 0x170400945978b82)) (q (w 0x137c24a81530b83 0xc0c04a84d48c73 0x10ac18681f50392 0x134a186c45b0916) (w 0x4c40998165036e 0x20404a84d503c2 0x13b222bc4570606 0x137c31283f70c0e))) (q (q (w 0xd3a22dc4e709c6 0xc32245c4450236 0x116c1288457091a 0x122c26d863909d2) (w 0xa6c24a829507aa 0x137c1ce80410566 0xc6425a82ef09c6 0xccc217430d89ce)) (q (w 0xf9c1dd85990876 0x70c0548062873b 0xe040b481ff077a 0x135c1f782090b56) (w 0x18e41ce84ef061a 0xa6c1ea8597059a 0x12d402082b3052a 0x138c27382ef0632)))) (q (q (q (w 0x17020ffc49509be 0xa6c1ea81ff06ba 0xbbc02082b3052a 0x139c27184df092a) (w 0x7fe18c84b50c6a 0xbf619882fd061d 0xb341db835b06fd 0xbbc15682fd052a)) (q (w 0x7fc27282a707da 0x139c27184df0c6a 0xdba0ffc3f30896 0x5ea186c1470542) (w 0x18aa1cec19b0252 0x1240c943d587b6 0x115e220858a8897 0x158c2bc83d50c11))) (q (q (w 0x7041e6445b8806 0x119623282ba8917 0x12360a2820b03cd 0x33a2cbc15903f5) (w 0xf6c180459981ea 0x170604d81e88b57 0x7a2303c08f0605 0x2541814609812a)) (q (w 0x18d61ed83028c4b 0x18a31cc35306e9 0x7d231dc1b90356 0x104157463d8146) (w 0x19061f183048c7f 0xc14321c3e303d9 0x7de0e481f68c8b 0x7b2323c3970841))))) (q (q (q (q (w 0xe341e54649839e 0xaee23382ba8c97 0x7ba233c23b0aa5 0x81c2ef464d8416) (w 0x193e1d5841a8bbf 0x38a328c04102d1 0x10aa329c0450216 0xfc0b4465587ee)) (q (w 0x31c06e46578386 0x4d40b7818c8cb3 0xe461c881768cb7 0xd561aa83570781) (w 0xf2a1abc0a10621 0x30a32ec2e705c2 0xf4421a465f8076 0xf6c2174435886e))) (q (q (w 0x97c12e8062886f 0x7ec05485fe84bb 0x29c18841fd83fa 0x19861dd83ca8bff) (w 0xf22331c25b0501 0x11406c4665875e 0x8841ee821a81b3 0x886108827a8437)) (q (w 0x9ce02c805704e5 0xdc61d4814106e1 0x10c2333c14d02d1 0x87c1eb81db0722) (w 0x10f42eb80c50436 0x6c6207825b0362 0xe46123823109b1 0x10620d8c1b10cc5)))) (q (q (q (w 0xee4218459d8b3a 0x10440b8821c8cd3 0x19b602080c28cd7 0x872337c1b500c5) (w 0x5bc10e46718822 0x18360de860c8ce7 0x178233ac2ef068d 0x10f4331406f80de)) (q (w 0x18fe153863e8bc3 0x198e1f682a706fd 0xf022d6c02f0b59 0xa3415443c185ce) (w 0xcfe172833e8553 0xd821a1c2e50685 0xb941a043618522 0x576018815c8683))) (q (q (w 0x2d2058c02f0161 0xbc05940b5805e 0xd5617383548167 0xbd2015c02b0549) (w 0x81c2ee42898512 0xbd60e885f0854b 0x173a2eec3890c4d 0x6ec2f045f18236)) (q (w 0x188e1f686228bc3 0x99a23ec29108f9 0x8240fe426783aa 0x6c62f081b083fb) (w 0xa2202ac45300a9 0x11cc1e7428988d2 0x11d423043cf890e 0xa2623a828888a7))))))) (q (q (q (q (q (q (w 0x4a148c2910025 0xa3c009428b8516 0xa361468012851f 0x4a163c2c70025) (w 0x155c00944618aaa 0x11ce27c801288d3 0x4a23ac5630025 0x137c00944878aba)) (q (w 0x13e62af801289bf 0x4a288c5110025 0x149c00945438a86 0x130626080128a4f) (w 0x4a2aac5610025 0x3c16640138ab6 0x1e00382cc801f 0xb32008c0110599))) (q (q (w 0xa1c01542cd8942 0x1294234402b85b6 0xaa617182a888d3 0x1182146c0330519) (w 0x129416644618946 0x11ce24b8472859b 0x121a23ac4b308e9 0x125426f4487895a)) (q (w 0x125e25784f8892b 0x150a250c4990a21 0x126c293449f893e 0x124624884c08947) (w 0x4a252c4b10aa9 0x10f40d840138956 0x12ae007849e8363 0xc1a259c0210095)))) (q (q (q (w 0xf8c0ed84c18516 0x32e06582c689bf 0xe0e1c183d3070d 0x88a1c3c1c903e9) (w 0x31410d44f983b6 0x6ac0dc85e500c6 0x1446207821c8357 0xb1e0ee81db058d)) (q (w 0x16542bd83190991 0x4c18d84908a4f 0x12ee18d84ba8a87 0xc6c26245558a5a) (w 0x19c400845578ad6 0x6cc110455b82de 0x6322aec2550443 0x1f405a455f808a))) (q (q (w 0x8f427a456181e2 0x89c26c45638452 0x12522b1c56309a6 0x12722bdc011001e) (w 0x101c1d88011001e 0x178620f8423080a 0x189e008800f0921 0x19c6007801108e5)) (q (w 0x101420383b1000d 0x7a233bc41f0846 0x178233cc1d3010e 0x4ec0f345e18cee) (w 0x14dc2f0467b83a2 0x19dc00884aa8bc3 0x108c1d883a30a8e 0x127a255c41f080e))))) (q (q (q (q (w 0x19de008800f000e 0x4400780070941 0xe7c1d584070cfb 0x19fe28a8423083e) (w 0x19c2340c00f090d 0x13f41d58671800e 0x1c00784a28d07 0x139a342c52b0022)) (q (w 0x19f207fc0ff01fa 0x1c2bd467d8a2a 0x19de2a386768af7 0x10aa14bc29706d5) (w 0x5240f7424f849e 0xb7c16e84268d0f 0x15a622085688d13 0x1a2e147829107c9))) (q (q (w 0x189a22bc43908ad 0x189e2628405080e 0x21c346c0970939 0x12ae25584f6810f) (w 0x140a347c3a509d1 0x1c3404691874a 0x1a062b783ab0022 0x1a02349c3ab0ced)) (q (w 0x1c3134681874a 0x189e2038405098a 0x44003800f0949 0x72c0fa46958aea) (w 0x1a660e984a28d2f 0x1a6e11582310a1d 0x7bc0e981d10d19 0x1374228468d83ce)))) (q (q (q (w 0x6ec142469d8926 0x1a860dd82808d3f 0x127404381d303d1 0x136434681490276) (w 0x8fc120850d09ea 0xf7c18240878476 0x19221b7c29906de 0xbb4332468d812a)) (q (w 0x2b42d941bd837a 0x114c232466587e2 0x73c0f3402b8056 0x70c3194453827a) (w 0x18ce094817688cb 0x1a8e0ee80c7043d 0x18ca339c1db0ce5 0x8ac043419b8336))) (q (q (w 0x8ec115850c810f 0x1a961f183028c67 0x107a1bbc47106ed 0x178427a46a7880e) (w 0x18be14d862e8bc3 0x24c182801b017d 0x1aa617b83008037 0x79a312c2f70c49)) (q (w 0x1dc05846ab827a 0x1ab6189830f01ee 0x5ea357c29306c9 0x11c0c9818d071e) (w 0x11ac35746b1827e 0x26c32183028d5f 0x7440e9849c8c87 0x10bc07c8430893b)))))) (q (q (q (q (q (w 0x18a407cc3bb07ce 0x40403146298cc2 0x70410581628d67 0xedc1ad86628d6b) (w 0x1ace08886b28d6f 0x108a35cc3ab0841 0x11ec1f946bb8756 0x30c07580be88f7)) (q (w 0x1af61f685a681d7 0x1afe10480a90181 0x11bc2eb82630c51 0x3e620180f907ce) (w 0x97403180a90401 0x6fe10881bf035a 0x8060e9820d0b85 0xb9c1f484370629))) (q (q (w 0x4ba18ac2e305ca 0x1a520d0c19d0342 0x118a21bc4090826 0x178c0fc446f8886) (w 0x138e271857a83f3 0x15ee12382390aa1 0xa322e1c1990cdd 0x3c405941d783ae)) (q (w 0x5ae020816a8167 0x127a2f1c38d0781 0xefc218462983a6 0x22c145466f84c6) (w 0x87a360c3030602 0x1752361c409039e 0x50c23a45d583a2 0x1f405946c5826e)))) (q (q (q (w 0x8c411984f080fb 0x147c11685068167 0x640b440b38166 0x9bc0fd401982c6) (w 0x50c147416382aa 0xf8c0f541fb826e 0x109a363c2fb03f6 0x31c070442787ee)) (q (w 0xd740a983808d93 0x9403b82908d97 0x128203bc3010606 0xaa148c0990112) (w 0xb62015c32f065a 0xcbe0218027030e 0x15e4008800f08e9 0x1b3e0db83c68d9b))) (q (q (w 0x2d2368c1710445 0x50c0f540b581d6 0x1c36646d38122 0x31c23a46cd8af2) (w 0x1b5607180dd008e 0x12ca154c0330551 0x73c24e44b385aa 0x10de2088436893b)) (q (w 0x1a42338c4fd0ce1 0xeb43414691875a 0xa5e1d382968daf 0x19ba0b1c3eb02c5) (w 0x77426f466f887a 0x156e0ed855a89bf 0x3e2270c4e10d39 0x1435840f98872))))) (q (q (q (q (w 0x1de1ef80768d3b 0xe0a015c2dd0055 0xaa358c2e305ce 0xedc1ca402b850e) (w 0x1a52143c1710742 0x17fa34ac3af0742 0x110c20f45ff85fe 0x87a36dc4090db3)) (q (w 0x63236ec4130192 0x104427c46df82da 0x1b86047855489f3 0x1a8c10e81750945) (w 0x14b408684ba8dc7 0x102c33446e5822a 0x1a660e886988cd3 0x108a373c0470325))) (q (q (w 0x70414046e9873e 0x1bb610885548dd7 0x38c02680210611 0x1bbc16a83088ddf) (w 0x70413d46ef81c6 0x1b8622286e084f7 0x1bbc0e086f1850a 0x914105850a8de7)) (q (w 0x1bcc27986db0a5e 0x148c11984f28db7 0x101c36c46db8db6 0x1ba41d586850de7) (w 0x1b8436d852f0846 0x1a9c34246db8dde 0x110c21186e90756 0x14bc12284f28dc3)))) (q (q (q (w 0x1bc4105850b0dc2 0x12ea370c6db038a 0x104437144bb8186 0x12ea371c0c90d0a) (w 0x38c29680670dda 0x1ac2e686db0dc2 0x12ee36d86e101c6 0x38c023869903d1)) (q (w 0x173404685548b9b 0x12ec105869f088a 0x1554118850a8aab 0x148c25d85f30a5e) (w 0xebc1d086848a47 0x11406f859b0192 0x6ec24d852b0bca 0x128a295c5230976))) (q (q (w 0x38c04c80890cb6 0x128c0b7821a8aab 0x35e023808901ae 0x35c06e84df0dc5) (w 0x126c2aa8049008e 0x12ec0dd85230a56 0xb441e240d78dca 0xf74337449b8796)) (q (w 0x12ee12b821a8947 0x184a288c25b0a21 0x148e0648413058e 0x7ca295c1cf03d1) (w 0x26418241f384a6 0x4ec22a45558536 0xec41d180108b37 0x68407980628747)))))))) (q (q (q (q (q (q (q (w 0x124008835f09f2 0x76c09a865b0abe 0x5bc00580050a46 0x6940c583948763) (w 0x3cc13382710342 0x185c1af84f90822 0x12402280110bca 0x2c002852303b6)) (q (w 0x102420f418b82de 0x2c03783b08343 0x3cc2e1865a872b 0x62c005839501be) (w 0xe5c09883668317 0x196a1cac191031a 0x124062800b0c1a 0x148c0c5855b0436))) (q (q (w 0x62e0b7800b000a 0x14da1d8c20b0ba9 0x8c42ba44f98456 0x148c35a85148a47) (w 0x156e35885708a47 0x4a427c85230a8d 0xb1429b817b024e 0x138a094c57500c2)) (q (w 0x46c086856b0652 0x5ee16182c5057a 0x90428a845509c5 0xb0c16282bd0476) (w 0x13e611d8515039e 0x38c063809908d1 0x5ec2ab452381be 0x159a0bdc4e30a46)))) (q (q (q (w 0x10426283190d7a 0x15c417182e50bb6 0x22c04e846885cb 0x151a234c1cf03da) (w 0x15d40c3812909f2 0xd9414982ac89f3 0x11b617182e108da 0x122420c824702f5)) (q (w 0xe24234851508da 0x10f4222857907ee 0x15bc1a9865d09f2 0x61c0c281890752) (w 0xb0c16282bd02de 0xb940948575072e 0x49c09685ea8253 0xaf409481770766))) (q (q (w 0x332094c061058a 0x5ee161805f0136 0x10e418a83190acd 0x2c40bd821f04e2) (w 0x7b4101820f098a 0x1774099851503ce 0xe241f9847908d6 0x10241cb806100be)) (q (w 0xb84173846f001a 0x66c09581270ab6 0x1b5c340817902ee 0x1841628129075a) (w 0x109413840b18586 0x4a62268366824f 0x10e4138412b8266 0x17c0f38203083e))))) (q (q (q (q (w 0x4c4094417780c2 0x14540e7821d02ee 0x10241a983890256 0x4a61cb84090db2) (w 0x4ae17082e708dd 0x4ac29b82270a8d 0xb0c16286810252 0x4a635885710162)) (q (w 0xecc17182e10c6d 0x4a416282bd0257 0x57c2ed412989fa 0x4aa094c1290cba) (w 0x4ae16282bd082a 0x155c0bbc0410bb5 0x15d40bdc44102f3 0x151a094c1290256))) (q (q (w 0x80c229412b8476 0x88c10d840f04e2 0x1860e7806100be 0x6160e7813d08a9) (w 0x5406685ed00c1 0x6340c282d70006 0x4f4161805f00b6 0x151c04d864c802b)) (q (w 0x14dc11a822b09c6 0xb1415e813d002a 0x4aa00ac1b70586 0xeb434a8179088a) (w 0x145202dc1290586 0x1a54058805b002a 0x5609482c3075a 0x4a400a81b70cb9)))) (q (q (q (w 0x16e0e581f2802b 0x1b9a02fc13d0c99 0x4f43244061827e 0x540bd83c28163) (w 0x7a2094c2e705c2 0x1b3a095c1cd040a 0x5e600a82e105ce 0x151c0bc823f09f9)) (q (w 0xb8400a83c3088a 0x155c094857505ce 0x5142f7401582ee 0xbdc04a83048253) (w 0x4ae046812a828b 0x3820bbc20d0c11 0x1da0bcc097008e 0xf7c2ec8077805e))) (q (q (w 0x1044143417b86ba 0x191c1b2418586b6 0xc0401283028313 0x9c6233859083e7) (w 0x15ec276823b09b5 0x26414f8308850f 0x154412284f6857b 0x8c07142c38bee)) (q (w 0x1642162c049031a 0x153a170c509048a 0x18a171c58f0476 0x542f24063802a) (w 0x99e00a826685cb 0x175a173c0150be9 0x543064315802a 0x7f600a81fc86b7)))))) (q (q (q (q (q (w 0x18020d8c0150361 0x540374367802a 0x97600a825c80df 0x6aa008c0150021) (w 0x5431d41ab802a 0x3e00a800e889b 0x1192003c015000d 0x5407c4465802a)) (q (w 0x119e00a86b281f3 0x62a0dfc015037d 0x541d1418b802a 0xe061dd8380802b) (w 0x7e21d1c45b083d 0x1a4a234c02f0062 0xa6c184446d873e 0x44003849688df))) (q (q (w 0x441454489801e 0x13e616684c5801e 0x4a14ec2a1053a 0xa8600780070022) (w 0x18aa0ebc1d903ad 0x5ec2e341d985ee 0x13f606482a082f7 0x5641c2801903ad)) (q (w 0x8bc26d401987c2 0x89429f41d78a62 0x35e06b84d687c3 0x145611c822509b1) (w 0xf842a841d783ae 0x1a6c11d853087c3 0x10ca1f0c1df07c2 0xf403145238676)))) (q (q (q (w 0x56e0ad8384807b 0x1c0078011090d 0x151e00784908a6f 0x18a2abc0a7017d) (w 0x5a22adc117020a 0x18a0dfc159037e 0x1034291455f867a 0x1c00885468a47)) (q (w 0x199400d828c8a8f 0x157c219401b815a 0x1fe063807e8abf 0x56a2b3c09b0c1d) (w 0x102420e415b86ba 0x18cc1f0851e8ad7 0x143411384f08adf 0x8fc27845718c0a))) (q (q (w 0x10822bac5f70a3e 0x5240094579875a 0x170e0eb850c8af7 0x2406380d900c5) (w 0xf6016803c81b3 0x93a1bbc14d06ed 0xa3c260424f8802 0x17361d684d28b8f)) (q (w 0x175e09b8143093d 0x176e09b81430025 0xf922f2c29b0051 0xeb427845ef8812) (w 0x170a2fac23d0842 0xbcc15845c38452 0xbdc2de801a8bef 0x2b402085e9015a))))) (q (q (q (q (w 0x2b618b85168037 0x16f60208299055d 0x6e10483f10035 0x15222f4c093093d) (w 0x89429c4601862e 0x20c05280be8c13 0x4dc0fd84c08c1b 0x2fc0f586d3005e)) (q (w 0x10430684c1812a 0x1fa306c1cd0412 0xfd4214407f85fe 0x774053807e8c27) (w 0x185e204857880ff 0x7d2315c14903d9 0xf5c0e383e306ae 0xd5e02b804c838f))) (q (q (w 0x3a09dc13b0bf5 0x17ee0ee80c70da2 0x10aa31dc39f0cf9 0x16e200805b08ba) (w 0x332200c0910d0d 0x117610e822301e6 0x1a16ac2d50099 0xa3c10e82bd02e2)) (q (w 0xf8c1ed82f905f6 0x185c27b42bd8316 0x191e26d824303ae 0xa1a2f4c0850bd1) (w 0xe7c150465d811e 0x7bc2d8857a8ccb 0x6a436f457b85ea 0x18e61c486388353)))) (q (q (q (w 0x14e2342c13d03dd 0x75a343c4ff0c2e 0x1a1a349c4d30c2e 0x8943498611062e) (w 0x18ea343c239046e 0xf6c17c84210d72 0x10242fa463b8c0e 0x17d631d84d50b86)) (q (w 0xf8c0e786070ac5 0x83c0f781e9027a 0x146a2fac5f5012a 0x1a1c2fa46078b26) (w 0x83c04a866c8beb 0x83c02084c08c77 0x4fc02385e48983 0x1fc2528037806e))) (q (q (w 0xb0c1f0808f0316 0x17962fa823b050e 0x1fc0c580370941 0x135404786330aea) (w 0x17d42f2851f0482 0x8ec18b8580806f 0xde2fa8037015a 0x129203fc52b010d)) (q (w 0x7bc2d885d50286 0x1b1c181407f80fe 0x2540208483005e 0xdc2f2c20f015b) (w 0xdc3088646806f 0xc0a2fac0370c02 0xc5c2a482f70cba 0x17d601b850f0bea))))))) (q (q (q (q (q (q (w 0xdc308c6250c01 0x1b4c00940378bea 0x17d60e785d50b8a 0x7aa319c5c50025) (w 0x17d2041c1d30106 0x176c0f745f5841e 0x83c04685c50c8f 0x8dc2bc85008cbb)) (q (w 0x18c415446878a96 0x24c237469386e6 0xdc204868688df 0x4d40a981648d0f) (w 0x1a1c112853a8d33 0x158a343c0370a96 0x152c10780950af6 0x1a1c28c85f50cba))) (q (q (w 0x1a1430c457b806e 0x17d404684e68beb 0x17d610785890482 0x15ec2c4823b0a95) (w 0x17d428c4619806e 0xdc2a5857b0c32 0x11f6049847c806f 0x10aa2bdc08d03dd)) (q (w 0x1242196c3ff065a 0x1aaa1ffc1370286 0x7a22fac1cd0406 0x11ca30cc1cd0406) (w 0x80c297465d83a6 0x1a1e11e84e68d0b 0x4f409b814308e5 0x165e1f785968d37)))) (q (q (q (w 0x15ea34fc1430929 0x140e2748503027a 0xf22bdc1370949 0x2f605e80c30152) (w 0x17ee2fd8411001d 0x37402380c70941 0x138a358c18b01c6 0x15aa359c405080e)) (q (w 0x11ec247456b875a 0x123e0e8859a88f7 0x56a2cdc3ad0d29 0x9d42b7415b87de) (w 0x100e20186148adf 0x17da2e1c0d10b85 0x8142e245f7807e 0x661eb80188c2b))) (q (q (w 0x1b52281c20f0a05 0x94c02d46958316 0x94e22085ca80b7 0x6fa35ac4410341) (w 0x9d42e141bf840e 0x6fe1f781be8b87 0x1aac0f780910939 0x12f427a820f027a)) (q (w 0x1276114823d0b86 0x12522e1c1d709a9 0x1a6c0f746ab8baa 0x80c0cd81f88d73) (w 0x80c30d419b8bea 0x8c03c82c88c37 0x79c0f485d508d2 0x87436182030336))))) (q (q (q (q (w 0xd820cdc409039e 0x1a2a096c393025a 0x175423480af0046 0x186c1f881e703d2) (w 0x1042db40af8406 0xb260a1857a83d3 0xd8604e808b0921 0xf6c31382d30601)) (q (w 0x10821c9c41f0846 0x2642484015802a 0xa7418043f18112 0x186e013828a8af7) (w 0x1082345c4650249 0x11f41b746bd8812 0x17021b7c2990bd6 0x224145447d839e))) (q (q (w 0x1706181830103e6 0x4a2f5c1f30d81 0x1aa2360c0890132 0x26407146cf8526) (w 0x27404580128da3 0xdae1d3836a8da7 0x18f21d3c1cf08a9 0x101c2bd46d58396)) (q (w 0x71a2bdc3db080a 0xa5427c41c78656 0x11fa27cc1f30602 0x2a4066447f8082) (w 0x175404880cb0336 0x4ac29586c30c2a 0x147a095c20508d2 0x83c23f42058472)))) (q (q (q (w 0x816120820488d3 0x11fe36480490bf5 0x15ca295c13703d9 0x114230ac68907ee) (w 0x7b2228c559094e 0x25c31544a7827a 0x11462b28450812f 0xcfa2acc6dd000d)) (q (w 0x112a19fc0f50642 0x166c1ad82ed065e 0x8740b680630dba 0x79a176c21f018a) (w 0xe7c34041e78d36 0x112e17983cc865f 0xa601a813f0051 0xd6070806901b9))) (q (q (w 0x18ae11e823709a9 0x87c057807d0335 0xa741b5407d83aa 0x1640da869c815f) (w 0x372091c0e90246 0xc64272419b8192 0x72c126863c836b 0x93618c84fe83ab)) (q (w 0xb9a14ec3190b01 0x156c01b436b806a 0x3941c3463d8232 0xbec17c80ce81cb) (w 0x1a0618d84cc819f 0x1a2624b8389090d 0x38c067801f06ad 0x2d405f435781ba)))))) (q (q (q (q (q (w 0x1a760458648816b 0x11b22ebc08b0bad 0x1104211841f080e 0xafc16583b28d87) (w 0x88c0c384208767 0x22414381d70812 0x4d424f807900f6 0x1e62eb850f0046)) (q (w 0xe020c3c3190a91 0x90c27b41d787ce 0x23c24f84db026a 0x175c2878023010a) (w 0x1b0c18d854a8703 0x12fc2eb850f0586 0x12fa03cc0790702 0x48c07143818636))) (q (q (w 0x25c0238179039e 0x119c0b684ba812f 0x5e604d80e28247 0x149a0bdc3ef02f5) (w 0x5ec29343ef854e 0x17441a0417b82b2 0x16cc35685a701ee 0x5ec29383ed05ee)) (q (w 0xe4a0bdc42507de 0xfbe0bd85fd0882 0x1ad425b82270979 0x190a0bdc17b04a6) (w 0x90425b84b5027a 0x133c129c23f044f 0x5ee1f784b902f6 0xf2a1f7c18b096d)))) (q (q (q (w 0xe6420c44bb85e6 0xa3c18043f987f2 0x1c00785d78516 0xa32166c2cd0022) (w 0xdbc2de830d0272 0xa6c14a84c4861b 0x5ee0bd84cc898b 0xb922fec1170509)) (q (w 0x45e142827d022e 0xbfe17f80a70625 0x166200cc0190b2d 0xbf401b43138642) (w 0x59e020816685fb 0xdae0ee80c706d5 0x165e0e8813708a9 0x122620984110911))) (q (q (w 0x634233821901bd 0x86602481b30352 0x4fc24b80890d91 0x62c24480490432) (w 0xb8c28284eb0a7a 0x12bc12282470462 0x48c06f4219882a 0x161c01b86808913)) (q (w 0x190e18c857e8b33 0x19d419886e90989 0x15fc35486758882 0x1ad62c784af0632) (w 0xb8c27581150b9d 0x11c36845cf848e 0x173e2e7858e8d87 0xa1413f825f0629))))) (q (q (q (q (w 0x4ac204807c84bf 0x4ae04e81ee80fb 0x16c42ea84970286 0x1b461f484308d93) (w 0x18da246c1cf0919 0xc9420c46d785de 0x82c364432587f6 0xfec1a2859887f7)) (q (w 0xc0c1f184c08b33 0xc6426646c98b4a 0x1b6e307857f0d92 0x1b6c04a86b50999) (w 0x161c1fd854f0456 0x120a35ac53d0b32 0x9042a740a7814e 0x155c15443fb87f6))) (q (q (w 0x25410780410982 0x159c32141e983d2 0xfee1fd84eb099a 0x161c35a81cf03d1) (w 0x161a0f4c3fb0b32 0x163c0d085990882 0x14120f4c6b503d2 0x89411b853d0c2e)) (q (w 0x9d40f4851d05c6 0x5b406a819085c7 0x112a1fdc4670246 0xbcc02c83cb0bc6) (w 0x96404480d885e7 0x31c351812304ae 0x14f410c854f095e 0x141412384eb0462)))) (q (q (q (w 0x3660f4851d048a 0x11c0d484670d85 0x62c06c8497027e 0x91429e84eb0a0a) (w 0x14742578231048e 0x153c221858f03d2 0x4c40b540d985c6 0xfa41b3855e8433)) (q (w 0x120e108811684b3 0x8b42c785cb0a09 0x3640f4851d0462 0x14f42418680892f) (w 0x153c06c81c1092e 0xb9206cc4af05c6 0x6e6142827f0372 0xc02069c0d30245))) (q (q (w 0x3642c384af0cea 0x133418c857f05ee 0x3642e78586892f 0x7a624b81e90a3a) (w 0x161c17185f10a9d 0x16da06cc1e901b2 0x1a220f4c033005a 0x12a431182af0532)) (q (w 0xfcc0f48013062e 0x2c000802f0012 0xb60198031005a 0x12b434483530311) (w 0x36435486310526 0xbdc2d985d907a2 0x2400983170952 0xcc0058001005e))))))))) (q (q (q (q (q (q (q (q (w 0xb40f4847908d6 0x12541238498805b 0x12a4307808f012a 0x7a40098543062e) (w 0x4004802d0962 0x103c36840018016 0xdcc1e0400984b6 0xb61b982a88017)) (q (w 0x362017c37b01b1 0xdfc06c40318776 0x7a61c280d88067 0x572154c38301b1) (w 0xfb406c415d86e6 0xdee1f380d885c7 0x3620acc15901b1 0xde406c435d86ba))) (q (q (w 0xdfe1db80d886f3 0x3621c1c3bd01b1 0x54c06c42a7854e 0xdf61be80d882a7) (w 0x3620abc15701b1 0x198406c43858bb2 0x3e607c80d8876f 0x3621ddc6b701b1)) (q (w 0x61406c43bd8cc6 0x6fe0df80d8830b 0x3621e0c63f01b1 0x1a6406c415b82b6) (w 0xfb636580d887cf 0x3620ebc1d701b1 0xdcc09640198032 0x4b61b982f281b3)))) (q (q (q (w 0xbce1df82630869 0x14921b9c0010bad 0x418a40d781ae 0x18e0008062862b) (w 0x99a172c00105c9 0x417342678002 0xd6e000835a85cf 0x6c20fec00103f9)) (q (w 0x41b341b18002 0x1be000806e86cf 0x6aa12ec00104b9 0x414741ab8002) (w 0x10d600085d2851f 0x137a145c0010515 0x422644978002 0xb1e00082c6889b))) (q (q (w 0x1192065c0010195 0x407c44658002 0x119e000846681f3 0x6fa0fdc00103f5) (w 0x42ad41bf8002 0x12a600085c68933 0xaf2256c0010d8d 0x42f542bd8002)) (q (w 0x12c6000868a895f 0x17021b7c00106dd 0x417644cd8002 0x45e000811685db) (w 0x186a186c0010619 0x426244df8002 0x48e0008122898b 0x18f21b5c00106d5))))) (q (q (q (q (w 0x424444eb8002 0xfee00083fa8913 0x120a12cc00104b1 0x40dc44838002) (w 0x34e00080d28373 0xf92000c00104bd 0x117212fc2f705c6 0x1416006816f0316)) (q (w 0x113228ec1b30cb5 0x45e0dc8117020a 0x3020dcc15700c5 0xb9410f453d8076) (w 0x89435e853a8a87 0x8dc280454f875a 0x193a2a7c5890a9e 0x155e2a585ab0886))) (q (q (w 0x156e22186650835 0x155e2a585ab0aae 0x1014160855b0a95 0xb3c221848a8ab7) (w 0x155c2ad82a105a6 0xb4e2a785890a96 0x153c16986f30a95 0x176c09542d38b12)) (q (w 0x18ca245c5b10026 0x153e16985190122 0x146410583b10915 0x12bc28c455785a6) (w 0x146436984ad05a6 0xd64094455b85a6 0x14642ea855a8253 0x8a42a5435985a6)))) (q (q (q (w 0x16a22adc4e70aae 0x88c22e85ad0642 0xf4c1ec835d01b2 0x36609481d1001a) (w 0x14040d383ad0275 0x120422f868704f2 0xe242c5825107e6 0x10242f7825f07d2)) (q (w 0x3fc2ad853b01b2 0xbdc1ac82030a5a 0x7442ab854b0992 0xb4c28c81290b0a) (w 0x74409b84550b12 0x183a06cc2d30a32 0xb4c28c80d90da6 0x153c32340d98a4e))) (q (q (w 0x146410785d50b8a 0xbfa06cc0d905a6 0x41418a40ff854e 0x7440e980128253) (w 0x60c062848885a7 0x19420c1c1ab089a 0x21418242ff8422 0x51c016843505ee)) (q (w 0x1041b785bd0272 0x97400c41398532 0x56410381c10cae 0x51e02081be8033) (w 0x566280824501b1 0x74409b820b03d5 0xd740a981d6837f 0x140412480d883af)))))) (q (q (q (q (q (w 0x82c0df848a86b3 0x14641ac84e70136 0x80c0f5415982b2 0x8fc2a541bf839a) (w 0x56606c850102b2 0x73606c824109cd 0x26c22a809705a5 0x8ec06c409782b2)) (q (w 0x73404b82d38a32 0xb4a04bc275016e 0x25e0ac8097027a 0x9d404b80370991) (w 0xd417380dc812f 0x73611880d8806b 0x73428c809b00bd 0x7360ac80970a96))) (q (q (w 0xea40c7819f0789 0xe8427e419f8282 0x5641fd8123075e 0xe840cd82a085a7) (w 0x5640c586c1075e 0x18432c80128337 0x6cc16986c10336 0x14ec0ac818b0a96)) (q (w 0x1ab2009c097039a 0x139a030c2e3054e 0x66e06c8013048e 0x66c28c820b0915) (w 0x14620cdc0970a96 0xb5c03382470bda 0x1428e813502de 0x152c0d980d90336)))) (q (q (q (w 0x4c2738159012e 0x139c11a80d8800b 0x16002853b0026 0x1b7a009c1b30b41) (w 0x19e0808467089a 0x12d204bc1ab0319 0xe0400240d98636 0xc6c0024159806e)) (q (w 0x6ae11d81588337 0x189c11b8579096d 0x16540d584cf03b2 0xc1a01bc037000a) (w 0x2641ed8437053e 0x1418d80368357 0x76c24f403782b2 0x62c15e84cc82b3))) (q (q (w 0xb6c16f8374839b 0x66c34986d6853f 0xa8409c84c28543 0xaf60e082fe8543) (w 0x168a169c31b0985 0x15b41c4829f08e2 0x91427d42a18542 0x187c1d283a90ae6)) (q (w 0xa841a9856d06a2 0xb8c15381e88543 0x101420384f883d3 0x15a420f42db87b6) (w 0xb9e1a282df85b6 0x661508019006e 0xc6c0a682ff0985 0x3e40e0857700b6))))) (q (q (q (q (w 0xb9c00282a105ba 0x120a00cc0190a52 0x66a02dc4430382 0x14d402d84c305ce) (w 0x6617380370032 0x44007800708c1 0xde220803680b7 0x150c1df8009067d)) (q (w 0x103c33783d70222 0x45421e846705e6 0x45400240098362 0x45621f800481f3) (w 0x120cdc4410009 0x44c00241b1888a 0x43e08780048227 0x1216ec43b0009))) (q (q (w 0xcdc00242e785d6 0xcce199800485d7 0x1219ac3350009 0xbbc00243378672) (w 0xbc6178800485df 0x1208dc11b0009 0x42400243318662 0x41e08380048213)) (q (w 0x12081c1030009 0x464002411d823a 0xce61a780048233 0x1219fc3470009) (w 0xd3400243478696 0x161a480048697 0x4821a0c3450681 0xd142234121868a)))) (q (q (q (w 0xde2218036868b 0xbca1a4c05909d5 0x81c00042f3887a 0x2be15f80ae8003) (w 0x18c18a83830795 0xd3e16d841e869b 0x1a1a8c4c50609 0xb3e15882af059e)) (q (w 0xd661ae815303d1 0x22c030815b06e5 0xbdc3128303013a 0xc64261415b854e) (w 0xdbe0ad8565012a 0xdbc18c86c90985 0x144a0adc15b0aca 0xf3200cc15b0032))) (q (q (w 0x1794261415b85de 0x6415085130632 0xbbc19f436f8aca 0xe9618b856486eb) (w 0x144c18d86250985 0x661b780190542 0xdbe0a180910c99 0xb7a1e9c6e909f1)) (q (w 0x1c419f40198032 0xa9c1874071868e 0xfee173833e85bf 0x10de00c847b0c29) (w 0xa5a180c31d0601 0x18b4180805b0a66 0xa7a14bc3750532 0x11941db429f86a6))))))) (q (q (q (q (q (q (w 0x15dc2388337053e 0xbbc1f9843708ee 0xa7e1ba82970ada 0xa9c1dd84c50559) (w 0xaa2180c2ef0662 0x16a0afc3cb02be 0xe0c1bf8063066a 0xab4158829502be)) (q (w 0x16e17783750bee 0xfc03180ef0671 0x78c258415f86ea 0xcd42e883e5095e) (w 0xacc262831f063a 0xbc1c1837902be 0xbe02d82ef06ea 0xcd40af84c50565))) (q (q (w 0xbc1e58465035e 0x13ea017c2ef06ea 0x7040db8545047e 0xbbc017837f0796) (w 0x642b9829f0712 0xb0a017c2970ada 0x16e00c81c1036e 0x151418c84830985)) (q (w 0x16c118823b0a6a 0x144c15083010aca 0x642b98375005e 0x26c12084e0805f) (w 0xc6422882f70606 0x642b985e50986 0x14c02882b5056e 0x144a02dc2b9009e)))) (q (q (q (w 0x642b9805b0476 0x6601781b10a8a 0xbe0e981d108c1 0xc6c22881450985) (w 0x14c028804f062e 0x6415c82b7056a 0xabc055803c80b7 0xef415383850346)) (q (w 0xc6c00c403d83d2 0xa8402d85128157 0xc5c22882f7007a 0xad40298051009e) (w 0x130c00c82b9056e 0x29c260403d8156 0xbe020802f041e 0x7a407f815308c1))) (q (q (w 0xbc28982a105c6 0xc6c22884c30536 0x14c028804f062e 0x6415c82b7056a) (w 0xa6c017403d807a 0xe12017c01905a6 0x144c150835d00ee 0x14cc01e83df005e)) (q (w 0x6600c83a5007a 0xd2a017c2ef0559 0x15201ec2f1023a 0x64224404f8032) (w 0x6600c82ba80a3 0x14e30785a50169 0x15617182f705bd 0x16e08e81c50501))))) (q (q (q (q (w 0xbdc1cf833109f1 0xbbc2c1841b067e 0x1de22d831b0632 0xb8c1538301061d) (w 0xbe42c940a785ee 0x474084834c8157 0xc841a040b58362 0x104c0648034828b)) (q (w 0x54e0ce8062806b 0xcfa0afc2ef0561 0x47403141a38662 0xd6c1e441af8212) (w 0x1a40768152838b 0xf32076c193031e 0x4740004153836e 0x70c096400184ba))) (q (q (w 0x4b6172821c823b 0x11d20f1c11300c5 0x12b404181d10c5e 0x976107809503d6) (w 0x97612e85a50d89 0xaca14bc1570bf1 0x8f4284429f85de 0x21c23e845309de)) (q (w 0x97403b84d0810f 0x1de2a980870b22 0xc6418182f70b05 0x1642150c09b010f) (w 0xb5a154c22b0746 0x14240db811d02de 0x1842778373047a 0x26c045809d05ee)))) (q (q (q (w 0xc64043858303ca 0x154c03b82a90a82 0x11d2030c25d09a2 0x16c42ea86c50256) (w 0x186030820b00ef 0x1344030831b08ad 0x13ba043c59104ba 0x1342043c0870482)) (q (w 0x21e043825d0542 0x134408ec31b0361 0x97403080870aa6 0x184101807680c3) (w 0x1de00684ae80c3 0x1312043c2ef0671 0x14820f2c3090ba2 0xe8c01b806180c2))) (q (q (w 0x19c09f847484bb 0x1a5409180d5018e 0x1cc03140678316 0x5c0c9816d05a2) (w 0x31423a8023058a 0x62c02480df018e 0x11c1638542802f 0x104c0648489008a)) (q (w 0x19c06980170d9a 0x4fc04b40178306 0x5c42fd8475008e 0x62c00b82c10596) (w 0x91c170854109de 0x4aa00bc4150462 0x8e2d884950292 0x9f2000c1b10001)))))) (q (q (q (q (q (w 0x81c0e080010362 0x19e01b856a8003 0x12fa011c67b0045 0xfc2039c20b041e) (w 0x25e25e84b507de 0xf3a069c21104f5 0x107a091c3fd0716 0x9ee2048183806e)) (q (w 0xa12150c1df0b86 0xaa608d82110382 0xa8618b80370542 0xb942f3803b0ccd) (w 0x134c0d982210496 0x167c08d8211048a 0xa1c0ff84770722 0xee18b82a109da))) (q (q (w 0x20c1b9809103dd 0x2442d2869e8123 0xec26a820f0baa 0x2460d886ea8077) (w 0xee01d83190969 0xb940d9c2f10671 0x2460d880f90122 0x372150c3190979)) (q (w 0x23c2d283470626 0x6c407c82a1055b 0x1152150c3170122 0x26c00f80210c82) (w 0xd5c173834a803f 0x190417d84550626 0x26c06e81b1060e 0x9cc02d42af81f2)))) (q (q (q (w 0xb54157405b8362 0x9ce07c8179003e 0x3cc25480cf00ed 0x7c13986a1091e) (w 0x3e404d817901ba 0x8c4267401f8362 0x7c2e583190972 0x109404882ad00b6)) (q (w 0xc5c07c81b103e2 0x101c34140778542 0x19fc374841f045a 0x7c03b80b30846) (w 0x24402d82a10362 0x7e0f88425062e 0x172202dc32b068d 0xa6c147407785ee))) (q (q (w 0xbec147409185f6 0x4640838062819f 0x41e1ef859281e7 0x8242ef84990171) (w 0x492052c0a5010a 0xe435f8435062a 0x29415284990412 0x1040a3801b005a)) (q (w 0x29411c8548814b 0x2e430685168173 0x102432982668173 0x89427f85810a72) (w 0x152404782370476 0x145c05c84e5014a 0x182428b40b98c1a 0x6e00d80b8828f))))) (q (q (q (q (w 0x70c0b440b9862e 0x824232816882f3 0x1040af415582aa 0x5560aa806282bf) (w 0x82407580c30232 0x5a205cc0410172 0x82406081f900de 0x24c04284a102a2)) (q (w 0x552060c0410172 0x2a602080c10152 0x214250815102f1 0x10410480b90126) (w 0xd2409040a98152 0x30607883228173 0x30e0d881af0505 0x1d603a80a30511))) (q (q (w 0x3c62d8809d08e5 0x26c18182fb0d35 0x55618d84b68233 0x80c2ea80f10c31) (w 0x24418440f189e2 0x101420383508123 0x4641d3417987b6 0x3c430184f68233)) (q (w 0x3c413d82c283f3 0xc5c27f40f183f2 0x2940aa800083f3 0x3e4043400181e2) (w 0x6c40ad40f18362 0x99e34d84f0845b 0xb0c059800909e9 0x77c12384d309e2)))) (q (q (q (w 0x6c427b4009882a 0x134c00f850884e7 0x13cc12380090586 0x1972000c5070002) (w 0x19e426f400983a2 0x26c2cb820b0c9a 0x10641cd8018803f 0x3d40a2401987f2)) (q (w 0x434047866c81eb 0xa6c23941458422 0xa2632281d103a6 0x133208cc11909e1) (w 0x36133800d05f6 0x26c006828903d9 0x15c43028563001b 0x66c20f42138426))) (q (q (w 0x34278426785b6 0x84c0d084f4801b 0xa240aa819a8513 0x13c418b84ff0c4a) (w 0xa26144819b006e 0x164c2d283df0619 0xa241208506851f 0x46427a42a189a6)) (q (w 0x9d416182a10426 0x2d404341198512 0xf1205ac1b105de 0x27418242138b7e) (w 0xf8c00482898536 0xa86221834e8013 0xec410585b108e5 0x79a152c11909ee)))))))) (q (q (q (q (q (q (q (w 0x2610580090b62 0x9ca0abc15705fd 0x2427841e78232 0x9ce08c84f7048e) (w 0x9cc269814502a9 0x46427b84430a0e 0x1554239415583ce 0x11ca0f3c1db03ba)) (q (w 0x1044351821d02ea 0x1b742aa81d90ce2 0x13da0bac2f703ce 0x141a004c1190012) (w 0x6860aa82470342 0x134c0d0800909e1 0x13c414482a48013 0xbdc00484f5045e))) (q (q (w 0xc6c0d9400989a6 0x13d40aa82e50222 0x12dc00681df0166 0x2408c84f7028a) (w 0x77c05984f502ea 0x19c2004c009001a 0x107c202840703b2 0x134a004c1550012)) (q (w 0x46427b823501e2 0x46415084f6801b 0x2400084fe8167 0x93425b40018166) (w 0x427881cf02ee 0x13d4004811909ee 0x60598507001a 0x6000800903f1)))) (q (q (q (w 0x190417d81fb08a9 0x2600f809b060e 0x3615f846d0845 0x3200fc0370a1d) (w 0xa842a483170336 0x183c300400d83b2 0x26004809b0167 0x66c0048443003d)) (q (w 0x101420382cc8013 0x260068009083e 0x25425f831b0335 0x66a006c0370a1e) (w 0x78a006c00d0166 0x5fc2ee401f8206 0x4ac24a40b38302 0x4662ea85b10d3e))) (q (q (w 0xdca095c1bb0001 0x18d41b583090536 0x15d40c582910d62 0x29a0aac20509aa) (w 0x5542b741758712 0xe5c367836482ab 0x11ac1a9815302ef 0x92400083f308f2)) (q (w 0xbbc05380f109aa 0x145c18d81750362 0x147c0aa850f0632 0xc6428b82f70c0e) (w 0xbbc0d183d281e3 0xc6428b80f105ee 0xc6c078819b0636 0x54e11f850e81e3))))) (q (q (q (q (w 0x84408d81150505 0x496092815c822b 0xa320a0c1410001 0x1e0088007001e) (w 0x2007c0a90a15 0xea4000401188b2 0xb42ca802e8153 0x8ec12984b8805f)) (q (w 0xbe354802e82bb 0x20aec15d099d 0x66c1c941758b96 0x11ac0c4417f82ba) (w 0xd4c1c483f308f2 0xa6414a84cb0c4e 0x5ec0bf85950d52 0xa4c017415d82ba))) (q (q (w 0x189a017c17b02ba 0xeac166415d87aa 0x6f4000417b873e 0x60601784be82ff) (w 0x16c41b083ff0c99 0x1b620c4c20b0762 0x28c27241a182ba 0xbac18840a3896a)) (q (w 0x13820d1c2f707d2 0x6ce2768325064e 0x20ddc0f10971 0x5c13841bd839a) (w 0x6c2924017882a 0xd6401c84348037 0xb8c07f82a70082 0x6360c680008073)))) (q (q (q (w 0x179a072c0e701c9 0xa2a073c195032e 0xbdc35485a503e6 0x5b60b68000832b) (w 0xd7c0a78173025d 0x4ee09d8000825f 0x209ec13d0001 0x524000414f836e)) (q (w 0x4d609a80008293 0x209fc13f0001 0xebc0004173875a 0x6de1d08000832f) (w 0x20c9c1930001 0x124000418f831e 0x6460c880008093 0x2026c17d0099))) (q (q (w 0x11c000416f82de 0x5c60b88000808f 0x2021c0430001 0x5f40a54045808a) (w 0x5860b080008297 0x158a0e6c65b0001 0x157400041d982fa 0x79e2f9800083c7)) (q (w 0x20f9c2210001 0xe5400041f98ce6 0x8862cd8000840b 0x202fc05f0001) (w 0x5f4161418b8316 0x94e2348000849b 0x2138c3710001 0x6a400042738bea)))))) (q (q (q (q (q (w 0xa601480008353 0x2141c2ed0001 0xbd4000428d894e 0x5600a80008523) (w 0x20bec17d0765 0x1a8400042a18d86 0x6160c28000854b 0x2156c3e70001)) (q (w 0x4c00042af8cd6 0x67e0cf80008027 0x2158c35b0001 0x100400042b58a0a) (w 0x45e08b8000856f 0x2076c0ed0001 0x11fc000406780ce 0x8e01180008573))) (q (q (w 0x20e2c1c50001 0xd415c40018162 0x6740cc818c806b 0x5260a480ce8163) (w 0xd82048c0910605 0x5240f64199812a 0x4940b441498522 0x6761aa83c6824b)) (q (w 0x72613a81c901ad 0x164200ec01d013d 0x5e030801704ba 0x7e418b819509c9) (w 0x95c08d82470826 0x1861c882450932 0xf4418b85ff09c9 0x774288821d01ea)))) (q (q (q (w 0x95c10d8061019a 0x46c24c810502da 0x1861238391048a 0x53415e409f81a6) (w 0x167c12585e7019b 0x78c06b81ff08ee 0x9d41c8824500c2 0x12d2030c09f048e)) (q (w 0x4ac1408061023a 0x36204fc247048a 0x1902069c24700c2 0x6a410e801d0042) (w 0x4fc06981af02da 0x138c209806103be 0xe4412281b7032e 0xe0018247013e))) (q (q (w 0xc06582c7043d 0x65c271841303f2 0xe441228247036e 0x760d882a88007) (w 0x1aaa010c14f02b5 0x4f41078083056e 0xb8c01d84e4813f 0x34e03082868197)) (q (w 0x1041ac80ff0869 0x3d617b838481af 0x22e045809d06e5 0x7b40a180cf0605) (w 0x183c27240ff8116 0x3fc0e784d903aa 0x22c0ff84770b3e 0x80c26b820f096a))))) (q (q (q (q (w 0x1af207fc4db0232 0x184c12f410582e6 0xec1f684e5076a 0x135c27780cb04a2) (w 0xd740e8820303ae 0x7fc23b85af01fe 0x1452065c4db0232 0x3fe26a828700ce)) (q (w 0x136a08dc4db0196 0x32e065811b0c56 0x32c17786930c6d 0x32c09c80d88237) (w 0xc5c272411b8236 0x3fe07f84da823b 0x4e604a813d037d 0x27e06c809f01fd))) (q (q (w 0x173404f819b0845 0xec13984d6813f 0xd9414986a909ca 0x11e41a9838908d6) (w 0x46c27480cb03fe 0x4ec045403b81fe 0x136409e814f0c92 0xe5c07f84db0456)) (q (w 0xee04f84ed0076 0x136c11f840309d9 0x3ac05c409f8076 0x254107863b0082) (w 0x136c01d823709aa 0x2cc06540b981b2 0xec0ff847908d6 0x18aa065c11b09d2)))) (q (q (q (w 0x8fc27681d900fa 0x94426b824b0076 0x1f604f84ef09b6 0x120422f80cb04f2) (w 0x16a065c4db03fe 0xec11f84ed0336 0x2e406580fb09b6 0x10ac1fa841e80b7)) (q (w 0x1f423b85af00b6 0x8fc27680b90336 0x27c277803b03fe 0x123426c403b89b6) (w 0xec12284d50466 0xc5c31884e480b7 0x8e105802280fb 0xdb4035843d0339))) (q (q (w 0x64c13884b30022 0x8cc01140118256 0x96c32a84ee8047 0x11dc2d7803b0496) (w 0x67c008409f83fe 0x6c409580a90282 0x4601d807d00b6 0x108202dc4430835)) (q (w 0x13b42bd83630d1e 0x70401d40118022 0x30c251816280fb 0x1f41f58261040e) (w 0x6bc1a3407d8076 0x2a601d843d05e6 0x12d405482eb0369 0x2a601d81c1022a))))))) (q (q (q (q (q (q (w 0x28a05cc2110a79 0x7d405080b90346 0xd9c26c81af0396 0x2a4125825b04c6) (w 0x167c01d807d09ae 0x46203ec1ff08ee 0x10b425d40a38416 0x70421e836700ee)) (q (w 0xfc03140778076 0x131417482690566 0xcec19e84e3007f 0xfa405080770cd2) (w 0x284188803b087a 0x135a03bc3e905ee 0x96c13084d90d2e 0x11dc2cf803b0496))) (q (q (w 0xfa429140a983fe 0x15c1ea82588173 0x2e4271803f00ba 0x10f403b80a90cd2) (w 0x1f408e83e90076 0x1354011803a807f 0x28c01d40238462 0x110c35d86b280bb)) (q (w 0x110c20f803b09da 0x8c03bc03b09da 0x91402e84d48047 0x1d4091407d80ee) (w 0x34c20b84b50366 0x121426e832d0032 0x105400884e908f2 0x13c02883870392)))) (q (q (q (w 0x16bc125842901ce 0x27c072849307ee 0x135c01f84ef00ee 0x7fc23b859f04aa) (w 0x136401d82e500ca 0x6c401e40118046 0xb9404f832b0022 0x1dc01184d90076)) (q (w 0x6c4001815a8023 0xec03e812b00ee 0xe02e84d50022 0x135403b80610075) (w 0xe00180d900ba 0x133c2c086d50a7d 0x6607c80028023 0xa011c0f30179))) (q (q (w 0x35a004c2430012 0x8dc004403b85c6 0x7c01380b08013 0x26402382a10612) (w 0x62c0de84cd019e 0xf60478002804f 0x13e194803f8612 0x9e1f08027050d)) (q (w 0xb3a028c10f0005 0xb8c153803b05fa 0xa02ec0410776 0x54c28f40618136) (w 0xac409f818c80cb 0xf2c1be816880eb 0x1de177815f0082 0x584095839d0319))))) (q (q (q (q (w 0x23e071800280fb 0x26e18186a50291 0x178204fc12b0319 0x2401b827b044a) (w 0x2a6197841c8147 0x51400182470a35 0x2e617580168163 0x18b40038107015d)) (q (w 0x2ac14c82ef0c6e 0x2be16e80168157 0x1562017c31b005d 0x129205ec283055e) (w 0xd2044c0990112 0x85405e403583ba 0xd425281ab042e 0x3a403a818b0112))) (q (q (w 0x129402382a101c2 0x62c11d8089006a 0x8e4001827507c2 0x5a01ac0a3046e) (w 0x7c00140758666 0x2261338550803f 0xa2051c1c30895 0x1bc07640298086)) (q (w 0x1be0e0822c8087 0x27a05ec1db0569 0xfdc214409f827a 0x8e10480228187) (w 0x5a013c24d004d 0xfac00b40cb881e 0x35e1f4801681a7 0x5a06cc40b002d)))) (q (q (q (w 0xdec00b40e3881a 0x39e21c801681cb 0x5a074c43d002d 0xee400b40318062) (w 0x3e61df801681db 0x5a07fc25b002d 0x98c00b410784de 0x4561328016821f)) (q (w 0x5a08cc26d002d 0x10c400b411b84d6 0x48e2198016823b 0xd0a00bc42f002d) (w 0x10940054141884a 0x51621283408017 0xa0a4c4250689 0x35400140c7818e))) (q (q (w 0x316062800281ab 0xa064c0c90005 0x23400140498092 0x4360868002811b) (w 0xa085c10b0005 0x26400141118222 0x11e02380028133 0xa022c0450005)) (q (w 0x44c00141018202 0x40e08180028227 0xa06ec0dd0005 0x36c00140e181c2) (w 0xe06f800281b7 0x47a025c0d10095 0x34409040df81a2 0x2bc01883c281a3)))))) (q (q (q (q (q (w 0x119432584c4823f 0x21c19f80ef00ea 0x3e408e412185de 0x56e0db81c4829b) (w 0x88a0a2c0f70289 0x5860b780bd0192 0xc0a0b1c03d0c1d 0x1ec0ac4169807a)) (q (w 0x114001407b892e 0x35c05c85a88007 0x82403c816682b3 0x15203cc5e902a2) (w 0x30207ac0f5028a 0x1c01940c181ee 0x3941ec80e301b2 0xbbc0d884628067))) (q (q (w 0x454087806281ef 0xfdc2ce83f2821f 0x2e406b85a6828b 0x2e406b801682a3) (w 0x18ec14b80f2802f 0x133a06bc041041e 0x35e06b80a7053a 0xc6c2c08039099d)) (q (w 0x133a06bc0d7062e 0x3ce07d80fd0c76 0x3ee2c6838901ad 0xf8c17d82c903d9) (w 0x175404540fd80c2 0x71c127407f80fe 0x4146853f0022 0x7e2000c2730a5e)))) (q (q (q (w 0x104c02c8057024e 0x73411081970096 0x184114853f0276 0x9cc000809d0116) (w 0x9d4059827704a6 0x18407e83028003 0x406b401181e6 0x9440088279034e)) (q (w 0x167c2c6807f0d0a 0x120422f84770b5e 0x3ec1f9847908d6 0x46030809a8003) (w 0x602025c1d10a55 0x99c13a831b0bca 0x183c2be40018002 0x1fe030830280af))) (q (q (w 0x51a045c0b70939 0xc5c045803d0c1e 0xd428d408b8002 0x17440bd84208137) (w 0x412059c409007a 0xbc04580b3047a 0xf42e880148117 0x22e0458266802b)) (q (w 0x22c059c0350a3d 0x3340fb40018002 0x84402080bf0142 0x29429781e10102) (w 0x11dc2cf8481089e 0xc6c267408187e6 0x2860ab84988117 0x47205fc16d0439))))) (q (q (q (q (w 0x3c2066c03101d2 0x85c07040d7806a 0x26409f814f031a 0xa241b940e1808e) (w 0xf8c06b81d303a2 0x23604681ee81af 0xc408780330199 0x53c1e3403381ca)) (q (w 0x15441778245036e 0xeec2a4831704ce 0x18a066c03506fe 0x31410f40e5808a) (w 0x40738174818b 0x46c05f40f18b1a 0x46406240bf8196 0x90407840c58196))) (q (q (w 0x7b406b84ca81e3 0x4f407880610a06 0x50c09b848681e3 0x83c256816881e7) (w 0xc6402b40fb80c2 0x15e07d84cb00c2 0x15a07ec31b0995 0x193202bc0f1047a)) (q (w 0x17540798487013a 0x27602b854d0b62 0x1532078c11100c5 0x12404740f38362) (w 0x1534105809c8093 0xc542fe405780ae 0x416203841a813b 0x41429b83d50835)))) (q (q (q (w 0x18bc020814a820b 0x414202805a8233 0x70408c405b8d22 0xc5c2be82f700b6) (w 0x99c18d84cb0422 0x76c0b0405b80ae 0x16e221805a820b 0x422d86a70151)) (q (w 0xdc02d854d082a 0x21a02dc0570a36 0x146c01a854d0032 0x146c01a80f300ae) (w 0x2c42a640a980ae 0x3f402d858d00ae 0x15c04d40a98152 0x197c087409b8152))) (q (q (w 0x1615580048153 0x2c6108803d0cd9 0x6600c81b1010d 0x47a058c10d0161) (w 0xcfa079c2ef0242 0xa7c079802d0172 0xb6020815f05de 0x15c28d82470135)) (q (w 0xca02bc05b0b1a 0xce07484bb0936 0x16e065811b0299 0x23a04dc0af010d) (w 0x39606280bf01ca 0x32c08280c70941 0x3ce0658104818f 0x56c0e281970ced)))))))))) (q (q (q (q (q (w 0xcfc031807501f2 0x21c17781030226 0x26406340fd815e 0x1140898003011e) (w 0x143405f80c500c6 0x56c0bf82cc8007 0x3640768016811f 0xd1c03880de802f)) (q (w 0x5c16680e30182 0x2e40ac82f707f6 0x13140cb82d8802f 0x1a404780ed059a) (w 0xbbc07780df00ea 0x1c6177833f010e 0x1d6287824701f9 0x83c04a86a503d5))) (q (q (w 0x26600b8186811f 0x4f404784bf015e 0x1d604480fd00ea 0x2b4047c2430a1d) (w 0x144002803e815b 0x2b4107808e800b 0x152405c8151000a 0x2bc19c400580ea)) (q (w 0x158406d804d00d6 0xfc23780bb052a 0x90c0208051007a 0x16ec03a80050616) (w 0xfe1228550800b 0x254029404d84ce 0x14020804d0a1e 0x1a940fe400580ea)))) (q (q (q (w 0x1e40118059020e 0x61a002c00501a6 0xfc28780610c1e 0x99c00284bf00ea) (w 0x1404c84be8047 0x232002c0af0046 0x18a011c13d041e 0xa3201fc0c5017e)) (q (w 0x2bc016404d80c2 0x840908308805b 0x133c057822b012e 0x133c1238005005a) (w 0x89c25c4021805a 0xb4267802100a3 0x133c002823f000a 0x2bc0384021805a))) (q (q (w 0x1341158002805b 0x2dc01680d7006a 0x4bc00f809a8007 0xbec0fd829b0952) (w 0x1840f2807f0612 0x8fc001401f81ae 0x147a001c0050042 0x8401a8003003e)) (q (w 0x5c14e4005800a 0x2dc0018005015e 0x3da001c2670042 0xc04d81af01f2) (w 0x394085803e8007 0xfc14d8028800b 0xf418183e3019e 0x38403d401781e6))))) (q (q (q (q (w 0x1522002c03d000a 0x141f0401f80ba 0x143c123850f097e 0x18bc24f40058aa2) (w 0x7ac04184ad03a2 0x1409e820f012a 0x18a40f64005897e 0xc6c00140218096)) (q (w 0x1432002c0050053 0x904011822b002e 0x1401a8051006a 0xb609e868c802f) (w 0x14626780230165 0x14fc01a802d0a3d 0x5c26780510452 0xe8a002c029000a))) (q (q (w 0x16002801781ce 0x143a014c317003d 0xe0407d8005049a 0x8dc032402d8006) (w 0xb6002802d01f6 0x1652028c24502a5 0x22c02880610c1e 0xb60028003005a)) (q (w 0xb2028c1630c01 0x1884092402d802e 0x16605180d080a7 0x176016823d0009) (w 0x174016808f0009 0xc02e8610800b 0x3ac2368058805b 0x10404a863b0ba2)))) (q (q (q (w 0xb40024059841e 0x1602e80030702 0x704074805304f9 0x140208211014a) (w 0x45404e810e805b 0x9f4094827e80a7 0x3bc078405380a6 0x3fc02d82810246)) (q (w 0x6ea02dc0e90196 0x22a02ec02d0012 0xc02e81bb048a 0x444087405d805a) (w 0xb418d818880cb 0xb6002805d0006 0x17613e80650509 0x1401881c10065))) (w 0x6b4050402d805a 0x7ca018c66d0932 0xf408682110152 0x19c02d000a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,125352849408065),(1,1032288),(2,1572990),(3,128657491853511),(4,16978976813),(5,1076488965479981159),(6,141304224284736),(7,98966314598452),(8,12147064860),(9,1153027620231094316),(10,9335178490824341422108),(11,2072702),(12,12952797212),(13,864775246866546742),(14,12953264224),(15,864775247940468800),(16,7084364966006908551232),(17,99516070330396),(19,138551350788149),(20,864775247940558912),(21,4685950429615417294919),(22,1032237),(23,83571407331393),(24,869295893421129830),(25,10268688412),(26,532533),(27,17249050677),(28,14429659238),(29,118207768723558),(30,10268876828),(31,6899884003474337529884),(33,1062954526427062316),(34,79724055724060),(35,77524495597596),(36,923325894473646108),(37,12148039828),(38,99517748051996),(39,882789647993544797),(40,864775247604744220),(41,1153027619828211838),(42,14899929190),(43,1867876),(44,633901771756570285999823257629),(45,9076667381809331290140),(46,9445602261634254880796),(47,106115019997228),(48,12147925020),(49,11678236816),(51,139100770705452),(55,15839273056),(57,101716972797976),(59,9445561724838018334816),(62,579414275919358411632326803500),(64,76169447768053009581776932),(67,17181180000),(68,105561438552128),(69,138548666663009),(72,1327252),(75,5608481266640972120088),(79,869294245294473260),(83,14429241440),(85,1876064),(88,12953264156),(90,12952846432),(94,1126019766160744492),(97,1720444885033402430),(100,120409073868828),(102,129205502001205),(106,88521089064988),(110,87971266199580),(116,17248559230),(122,981902924790415457),(123,15973490784),(125,12147957788),(127,106115691405438),(128,106113677910044),(132,106113677910112),(135,106115691053182),(136,106113677795356),(139,9445602263284059414572),(149,12953460780),(150,9224241334399142281360),(154,11074297900),(156,100617461899308),(157,8707705475438841454636),(158,12148056108),(159,11074052140),(160,1004422578033639551),(162,572025879401398364),(164,1157563655585259617),(167,1450028),(169,864790092890669101),(170,138550545227828),(174,139105066483736),(175,13288808544),(181,101166882259097),(182,102816082649132),(184,129205167022124),(185,16980484140),(187,13135149251797367693410),(188,16980598932),(190,1135037413527871533),(192,105563317854232),(193,16980590645),(194,129205166456876),(195,117660629598233),(196,106115020029976),(199,1062946280492531756),(200,1062946280492335148),(201,1062946280089681964),(204,99516675170328),(208,139101174169624),(216,17248559200),(219,15906725932),(220,91819825299558),(221,12080840756),(223,100617461989524),(243,16980123692),(244,124259243704422),(256,106115020038291),(258,881466506979777345602326380588),(265,1153052362328768556),(268,101166882168869),(269,104466155389082),(272,130306758639660),(297,12147957804),(307,2072672),(324,14094344325),(325,108312768168068),(327,1876121),(334,138552827412505),(335,13154451552),(338,1153027620230922284),(342,792723153742512172),(370,106115691405456),(375,1712224),(408,122610245099616),(415,140752388227168),(436,56631627382820),(439,106115020038277),(443,15237762763203378167878),(472,12953493667),(480,118210654576742),(531,1720444885033402462),(565,3416421),(568,3383655),(584,729666712316706840),(591,864780198695960640),(592,810737003167514676),(596,89070375157892),(597,1153060605713186860),(598,116010826244244),(610,15705260229),(623,108312969625746),(675,1053962173263577112),(714,14362542177),(727,3383679),(728,12349513875),(730,14094073925),(732,25233776741),(733,101715093749812),(735,11878793260),(744,1794196),(773,1859732),(782,1139516818797723672),(792,1876183),(796,1612349146651205702),(806,106115020128404),(830,1053962173263806516),(831,140754468372532),(846,102816485245075),(852,1761476),(855,15385471825980966084706),(860,828761847171792940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2391772,get4 s2391772 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2391772 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x5c019808b0005 0x45c117853e8067 0xcc01680e90422 0x133c00b851f000a) (w 0x5e001831b002e 0x1b404f838f00f9 0x3fc087804300d2 0x4ac1058013050a)) (q (w 0xce00280e9027a 0x17200bc02d002e 0x12021c0e90256 0x8c404b405d8422) (w 0xf5c088803e80cb 0x3fc074805b054a 0x12e40958231097a 0x5c002802d00ba))) (q (q (w 0xfe01680050086 0x844021c2470971 0x16e00b803f000a 0x10c00280e900a5) (w 0x1600b803f00b6 0x5e04280930941 0xe001831b0009 0xa002c06100bd)) (q (w 0x372001c02d0066 0x144133402d8642 0xce00180010aa2 0xe2409980090101) (w 0xa2019c03300ae 0xcc05880030002 0x70410880768053 0xa413385510362)))) (q (q (q (w 0xa600180010066 0x22a019c31b0301 0x1542004c0290012 0x400482670032) (w 0xb402a40098006 0x914004402981ea 0x147c221867e8013 0xb600180010a1e)) (q (w 0x2c40a9403f8012 0x240dd8009007e 0x92401682430013 0x137c18240098012) (w 0xc07d8032805b 0x16c4016403f8012 0x82c3268137095a 0xb6004803f00c2))) (q (q (w 0x15440c0800d00b1 0xc0008009005a 0x16c40cc84a8801b 0x341d8818906de) (w 0x24001800100e6 0x3601682490636 0x131408486a90281 0x5f41c68087067e)) (q (w 0xc17780f700de 0x22400681b104ce 0x3600680030002 0x24030804b0121) (w 0xc2004c00d0492 0x16ec1e0803b004a 0x9601c8516801b 0x88419f83310539))))) (q (q (q (q (w 0x240d882ef00de 0x7413384cf04ce 0xb600180010112 0x69400982470375) (w 0x3dc0db80b50016 0xc016801900de 0x2e00e81b10012 0x4ea009c03502a9)) (q (w 0x14c434e849f02ee 0x4f41448011046a 0x53c13380270a1e 0x11ac1a982f70012) (w 0x29c1c483f308f2 0x904008401980ae 0x99c00c80118026 0x440c340138012))) (q (q (w 0x2413381810026 0x4601680030016 0x94c13380270a1d 0xddc0b240138012) (w 0xda41f9813108ee 0x19f200cc3530712 0x8ac28681850ba2 0xab41458085052a)) (q (w 0xa4c00982530032 0xb4005815f0546 0xa6c004814f00ae 0x4e0088041053e) (w 0x4c06685d1000d 0x64156828b010a 0xa8c14982950536 0x44020815f053e)))) (q (q (q (w 0x2402b814f0016 0x2e20880bc800f 0x25410682010d71 0x3600685168023) (w 0x7a2009c0c90a8d 0x404088860b0372 0x6600380030052 0x4e024801301b9)) (q (w 0x1c18b8019098d 0x2c426784b900ca 0x24200cc009000a 0x2401e8179002a) (w 0x4b200ac0190342 0x4fc022849103ba 0x5c4005818f0322 0x4ac16581b70822))) (q (q (w 0x86c06a82048017 0x44403182e502da 0x11ac00580130202 0x8c423c84bd012e) (w 0x1425c812b07e6 0x2405884cf0712 0x1600a805706a6 0x2400280b10c39)) (q (w 0x2e18d8006800b 0x42a84005800a 0xc5c01240138006 0x5600380090046) (w 0x1c18b8035003d 0x140058181002a 0x11c0c940158006 0x16fc030813d0042)))))) (q (q (q (q (w 0x141cb80090a1e 0x30c1da83c48033 0x142c23b82510b5e 0x64011814f0b72) (w 0x5400381490012 0x6040098057072e 0x6600180050016 0xed431c802b084d)) (q (w 0xc00380090426 0x15c1cd8399072e 0x11dc23885af006a 0x1c0a4801907e6) (w 0x15c00a83890006 0x11e200cc0050026 0xfcc0a2804f0d5e 0x4c003800b0302))) (q (q (w 0xe241a98003000a 0x4e00c8057002a 0x143c21083dd0099 0x4255803702e6) (w 0x240018013082a 0x4e40074013800a 0xc5c00d8032801f 0x1400381f10006)) (q (w 0x6fa00ac0350026 0x24287813d00c2 0x1c009802f000a 0x7c400740058006) (w 0x540098009000a 0x2c0c484b8800b 0x3e00180070066 0x140058247099d)))) (q (q (q (w 0x2c0ae81828027 0x16d2005c00f0026 0x4c409a8369002e 0x15c108800d02d6) (w 0x44095851705ee 0x2c00383170012 0x143c0048252801b 0x1602006c00b001a)) (q (w 0xc5c0028039048e 0x8640404007800e 0xe24123812b0422 0x15c0028009000e) (w 0x3e1178004800f 0x2c00481e7000d 0x91c0024007801a 0x2600480668017))) (q (q (w 0x1544004800f0a61 0x1e00680070016 0xc00082410009 0xe1478001800e) (w 0x2002c6310001 0x142ca40018156 0x10006 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h59 h60 h64 h84 h100 h106 h110 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u116 := (R u120 (R u100 (R u84 Z2692 84) 100) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2391772 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z1392,(R u57 Z3118 57),(R u65 Z19 65)⟩,⟨Z440,(R Z1656 u94 94),Z3864,Z440⟩,⟨Z787,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z4010,Z787⟩,⟨(R u30 Z1091 30),(R Z2642 u116 116),Z4145,(R u30 Z1091 30)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1497 u94 94),(R (R (R Z3209 u94 94) u110 110) u122 122),(R u65 Z68 65)⟩,⟨Z493,(R u106 Z1758 106),Z3914,Z493⟩,⟨Z808,(R u101 Z2317 101),Z4033,Z808⟩,⟨(R u71 Z1172 71),(R u120 Z2783 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R u30 Z1516 30),(R u120 Z3304 120),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z597 u108 108),(R u101 Z1892 101),Z3947,(R Z597 u108 108)⟩,⟨(R u84 Z903 84),Z2432,Z4064,(R u84 Z903 84)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z2858,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩⟩,⟨⟨(R u71 Z332 71),Z1586,Z3645,(R u71 Z332 71)⟩,⟨(R (R Z703 u94 94) u110 110),(R u101 (R u71 Z1988 71) 101),Z3969,(R (R Z703 u94 94) u110 110)⟩,⟨(R u84 Z1017 84),Z2537,Z4100,(R u84 Z1017 84)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u121 Z2943 121),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u84 Z1428 84),(R u121 Z3138 121),(R u65 Z25 65)⟩,⟨(R u106 Z473 106),(R u37 (R u1 Z1677 1) 37),Z3876,(R u106 Z473 106)⟩,⟨Z794,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z4016,Z794⟩,⟨Z1112,(R u60 Z2649 60),Z4151,Z1112⟩⟩,⟨⟨Z87,(R u30 Z1503 30),(R (R Z3233 u59 59) u64 64),Z87⟩,⟨Z525,Z1817,Z3924,Z525⟩,⟨(R u65 Z849 65),Z2345,Z4039,(R u65 Z849 65)⟩,⟨(R u84 Z1209 84),(R u120 Z2792 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩⟩,⟨⟨Z293,(R u30 Z1520 30),Z3328,Z293⟩,⟨Z635,(R u101 Z1899 101),Z3953,Z635⟩,⟨Z907,(R (R Z2483 u108 108) u110 110),Z4071,Z907⟩,⟨(R u57 Z1239 57),(R u120 Z2909 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u71 Z362 71),Z1591,Z3701,(R u71 Z362 71)⟩,⟨(R u71 Z733 71),(R u120 (R u100 Z2049 100) 120),Z3974,(R u71 Z733 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z2565 u58 58),Z4118,(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1337 u94 94) u122 122),(R u121 Z3037 121),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u84 Z1437 84),(R u121 Z3149 121),(R u65 Z33 65)⟩,⟨Z480,(R u101 (R u65 Z1704 65) 101),Z3896,Z480⟩,⟨Z798,(R Z2219 u108 108),Z4021,Z798⟩,⟨(R Z1126 u94 94),(R u101 Z2742 101),Z4167,(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u30 Z1507 30),Z3259,(R u71 (R u65 Z126 65) 71)⟩,⟨Z540,(R (R (R u100 Z1869 100) u108 108) u116 116),Z3936,Z540⟩,⟨Z864,Z2409,Z4050,Z864⟩,⟨(R u120 Z1217 120),Z2799,(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨(R u7 Z315 7),Z1560,Z3384,(R u7 Z315 7)⟩,⟨Z652,(R u101 Z1934 101),Z3959,Z652⟩,⟨(R u84 Z945 84),Z2488,Z4077,(R u84 Z945 84)⟩,⟨(R u121 Z1270 121),(R u121 Z2935 121),(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 Z369 71),Z1604,Z3784,(R u71 Z369 71)⟩,⟨(R u71 Z742 71),(R u100 Z2055 100),Z3999,(R u71 Z742 71)⟩,⟨Z1058,(R (R Z2593 u116 116) u122 122),Z4123,Z1058⟩,⟨Z1341,(R u121 Z3041 121),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1493,(R (R Z3179 u58 58) u64 64),(R u65 Z64 65)⟩,⟨(R u106 Z484 106),(R u106 (R u100 Z1752 100) 106),Z3904,(R u106 Z484 106)⟩,⟨Z802,(R u60 (R u44 Z2233 44) 60),Z4027,Z802⟩,⟨(R u71 Z1163 71),Z2758,(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨(R u100 Z182 100),(R u30 Z1512 30),(R u120 Z3292 120),(R u100 Z182 100)⟩,⟨Z593,(R u37 Z1880 37),Z3942,Z593⟩,⟨(R u84 Z894 84),Z2418,Z4057,(R u84 Z894 84)⟩,⟨Z1222,(R u120 Z2834 120),Z1222,Z1222⟩⟩,⟨⟨(R u71 Z321 71),Z1582,Z3570,(R u71 Z321 71)⟩,⟨(R Z699 u94 94),(R Z1957 u110 110),Z3964,(R Z699 u94 94)⟩,⟨(R u84 Z952 84),(R u121 Z2523 121),Z4087,(R u84 Z952 84)⟩,⟨(R u121 Z1277 121),(R u121 Z2939 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z1631 u28 28) u64 64),Z3859,(R u65 Z418 65)⟩,⟨(R u71 Z751 71),(R u121 (R u106 Z2096 106) 121),Z4004,(R u71 Z751 71)⟩,⟨(R Z1073 u69 69),Z2632,Z4131,(R Z1073 u69 69)⟩,⟨Z1388,(R u57 Z3110 57),Z1388,Z1388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u84 Z1422 84),(R u121 Z3132 121),(R u65 Z21 65)⟩,⟨Z469,Z1657,Z3868,Z469⟩,⟨Z788,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z4011,Z788⟩,⟨Z1105,(R Z2643 u116 116),Z4146,Z1105⟩⟩,⟨⟨(R u65 Z69 65),(R Z1498 u94 94),(R (R (R Z3210 u94 94) u110 110) u122 122),(R u65 Z69 65)⟩,⟨Z503,Z1765,Z3919,Z503⟩,⟨Z809,(R Z2325 u110 110),Z4034,Z809⟩,⟨(R u71 Z1174 71),Z2788,(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨Z285,(R u30 Z1517 30),(R u120 Z3305 120),Z285⟩,⟨(R Z598 u108 108),(R u101 Z1895 101),Z3949,(R Z598 u108 108)⟩,⟨(R u84 Z904 84),Z2434,Z4066,(R u84 Z904 84)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R u120 (R Z2906 u116 116) 120),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1588,Z3663,(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z704 u94 94) u110 110),(R u101 (R u71 Z1997 71) 101),Z3970,(R (R Z704 u94 94) u110 110)⟩,⟨(R (R u84 Z1018 84) u116 116),Z2541,Z4102,(R (R u84 Z1018 84) u116 116)⟩,⟨Z1317,(R u121 Z2944 121),Z1317,Z1317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u84 Z1431 84),(R u121 Z3142 121),(R u65 Z26 65)⟩,⟨(R u106 Z476 106),(R u101 (R u65 Z1692 65) 101),Z3880,(R u106 Z476 106)⟩,⟨Z795,Z2170,Z4017,Z795⟩,⟨Z1121,(R u37 Z2712 37),Z4152,Z1121⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u30 Z1504 30),(R (R Z3234 u59 59) u64 64),(R u7 (R u1 Z101 1) 7)⟩,⟨Z526,(R u100 Z1845 100),Z3926,Z526⟩,⟨(R u65 Z854 65),Z2382,Z4040,(R u65 Z854 65)⟩,⟨Z1210,(R u120 Z2793 120),Z1210,Z1210⟩⟩,⟨⟨(R Z295 u69 69),Z1553,Z3331,(R Z295 u69 69)⟩,⟨Z644,(R u101 Z1901 101),Z3954,Z644⟩,⟨Z915,(R (R Z2484 u108 108) u110 110),Z4072,Z915⟩,⟨(R u57 Z1248 57),(R u120 (R Z2910 u116 116) 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z364 71),Z1594,Z3776,(R u71 Z364 71)⟩,⟨(R u71 Z736 71),(R u120 Z2051 120),Z3975,(R u71 Z736 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z2588 u116 116) u122 122),Z4119,(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1338 u122 122),(R u121 Z3038 121),(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1447,(R u121 Z3150 121),(R (R u65 Z34 65) u69 69)⟩,⟨(R u106 Z481 106),Z1712,Z3897,(R u106 Z481 106)⟩,⟨Z799,(R Z2220 u108 108),Z4023,Z799⟩,⟨(R Z1128 u94 94),(R u101 Z2745 101),(R Z1128 u94 94),(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u30 Z1509 30),Z3260,(R u71 (R u65 Z127 65) 71)⟩,⟨Z541,(R (R (R u100 Z1870 100) u108 108) u116 116),Z3938,Z541⟩,⟨Z882,Z2411,Z4052,Z882⟩,⟨(R u84 Z1219 84),Z2804,(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨(R u7 Z316 7),Z1566,Z3385,(R u7 Z316 7)⟩,⟨Z679,(R u101 Z1937 101),Z3961,Z679⟩,⟨(R u84 Z947 84),(R u57 Z2490 57),Z4078,(R u84 Z947 84)⟩,⟨(R u121 Z1271 121),(R u121 Z2936 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z386,Z1605,Z3835,Z386⟩,⟨(R u71 Z745 71),(R u120 (R u100 Z2056 100) 120),Z4000,(R u71 Z745 71)⟩,⟨Z1062,Z2594,Z4128,Z1062⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1494 u94 94),(R (R Z3205 u110 110) u122 122),(R u65 Z65 65)⟩,⟨(R u106 Z485 106),(R u106 (R u100 Z1753 100) 106),Z3906,(R u106 Z485 106)⟩,⟨Z803,(R u60 (R u44 Z2242 44) 60),Z4028,Z803⟩,⟨(R u71 Z1167 71),Z2770,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R u84 Z184 84),(R u30 Z1513 30),(R u120 Z3298 120),(R u84 Z184 84)⟩,⟨(R Z594 u108 108),(R u37 (R Z1888 u5 5) 37),Z3943,(R Z594 u108 108)⟩,⟨Z895,Z2420,Z4058,Z895⟩,⟨(R u120 Z1223 120),(R u120 Z2837 120),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨(R u71 Z322 71),Z1583,Z3572,(R u71 Z322 71)⟩,⟨(R Z700 u110 110),(R u37 (R u7 Z1971 7) 37),Z3965,(R Z700 u110 110)⟩,⟨Z958,(R u121 Z2525 121),Z4090,Z958⟩,⟨(R u121 Z1279 121),(R u121 Z2940 121),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z1653 u94 94),Z3860,(R u65 Z421 65)⟩,⟨Z758,(R u121 (R u106 Z2100 106) 121),Z4006,Z758⟩,⟨(R Z1075 u69 69),Z2637,Z4140,(R Z1075 u69 69)⟩,⟨Z1389,(R u57 Z3111 57),Z1389,Z1389⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1423,(R u121 Z3136 121),(R u65 Z22 65)⟩,⟨(R u106 Z470 106),(R Z1658 u94 94),Z3874,(R u106 Z470 106)⟩,⟨Z790,(R (R (R u106 Z2167 106) u108 108) u122 122),Z4012,Z790⟩,⟨Z1106,(R Z2644 u116 116),Z4147,Z1106⟩⟩,⟨⟨(R u65 Z70 65),(R u30 Z1501 30),Z3211,(R u65 Z70 65)⟩,⟨Z522,(R Z1787 u36 36),Z3920,Z522⟩,⟨(R u65 Z840 65),Z2332,Z4035,(R u65 Z840 65)⟩,⟨(R u71 Z1175 71),(R u120 Z2790 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨Z287,(R u30 Z1518 30),(R u120 Z3310 120),Z287⟩,⟨Z628,(R u101 Z1896 101),Z3950,Z628⟩,⟨(R u84 Z905 84),Z2435,Z4068,(R u84 Z905 84)⟩,⟨(R u120 Z1228 120),(R u120 (R Z2907 u116 116) 120),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨Z334,Z1589,Z3665,Z334⟩,⟨(R u7 Z723 7),(R u101 (R u71 Z1999 71) 101),Z3972,(R u7 Z723 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z2562 u58 58),Z4116,(R (R u84 Z1019 84) u116 116)⟩,⟨Z1328,(R (R u121 Z2945 121) u122 122),Z1328,Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1432,(R u121 Z3143 121),(R u65 Z31 65)⟩,⟨Z478,(R u101 (R u65 Z1698 65) 101),Z3881,Z478⟩,⟨Z796,(R u44 Z2177 44),Z4018,Z796⟩,⟨(R Z1123 u94 94),(R u101 Z2729 101),Z4156,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u30 Z1505 30),Z3257,(R u71 (R u65 Z115 65) 71)⟩,⟨Z529,(R (R (R u100 Z1865 100) u108 108) u116 116),Z3928,Z529⟩,⟨(R u65 Z856 65),Z2385,Z4043,(R u65 Z856 65)⟩,⟨(R u84 Z1213 84),(R u120 Z2794 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨(R Z296 u69 69),Z1554,Z3335,(R Z296 u69 69)⟩,⟨(R Z647 u69 69),(R u101 (R Z1904 u69 69) 101),Z3955,(R Z647 u69 69)⟩,⟨Z917,(R Z2485 u110 110),Z4073,Z917⟩,⟨(R u121 Z1265 121),(R u120 (R Z2911 u116 116) 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u71 Z365 71),Z1595,Z3778,(R u71 Z365 71)⟩,⟨(R u71 Z739 71),(R u120 Z2053 120),Z3978,(R u71 Z739 71)⟩,⟨Z1051,(R (R Z2589 u116 116) u122 122),Z4120,Z1051⟩,⟨(R (R Z1339 u94 94) u122 122),(R u121 Z3039 121),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1487,Z3158,(R u65 Z62 65)⟩,⟨(R u106 Z482 106),(R u106 (R u100 Z1749 100) 106),Z3898,(R u106 Z482 106)⟩,⟨Z800,Z2222,Z4024,Z800⟩,⟨(R u7 Z1148 7),Z2748,(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨(R u84 Z179 84),(R u30 Z1510 30),Z3261,(R u84 Z179 84)⟩,⟨Z545,(R u37 Z1873 37),Z3939,Z545⟩,⟨(R u84 Z891 84),Z2412,Z4054,(R u84 Z891 84)⟩,⟨(R u84 Z1220 84),Z2806,(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1580,Z3390,(R u7 (R Z317 u5 5) 7)⟩,⟨Z680,(R u101 Z1938 101),Z3962,Z680⟩,⟨(R u84 Z948 84),(R u121 Z2516 121),Z4083,(R u84 Z948 84)⟩,⟨(R u121 Z1274 121),(R u121 Z2937 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u1 Z402 1),Z1606,Z3854,(R u1 Z402 1)⟩,⟨(R u71 Z746 71),(R Z2086 u42 42),Z4001,(R u71 Z746 71)⟩,⟨Z1067,(R Z2615 u59 59),Z4129,Z1067⟩,⟨(R (R Z1364 u28 28) u59 59),Z3105,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1495 u94 94),(R (R Z3206 u94 94) u122 122),(R u65 Z66 65)⟩,⟨(R u106 Z486 106),(R u106 Z1755 106),Z3908,(R u106 Z486 106)⟩,⟨Z804,(R u101 Z2313 101),Z4029,Z804⟩,⟨(R u71 Z1169 71),(R u120 Z2780 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R u100 Z185 100),(R u30 Z1514 30),(R u120 Z3299 120),(R u100 Z185 100)⟩,⟨(R Z595 u108 108),(R u101 Z1889 101),Z3944,(R Z595 u108 108)⟩,⟨(R u84 Z901 84),Z2427,Z4060,(R u84 Z901 84)⟩,⟨(R u120 Z1224 120),(R u120 Z2839 120),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨(R u71 Z330 71),Z1584,Z3575,(R u71 Z330 71)⟩,⟨(R (R Z701 u94 94) u110 110),(R u37 (R u7 Z1973 7) 37),Z3966,(R (R Z701 u94 94) u110 110)⟩,⟨Z969,(R u121 Z2529 121),Z4092,Z969⟩,⟨(R u121 Z1280 121),(R u121 Z2941 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z1654 u94 94),Z3861,(R u65 Z424 65)⟩,⟨Z770,(R u121 Z2102 121),Z4007,Z770⟩,⟨Z1076,Z2639,Z4141,Z1076⟩,⟨Z1390,(R u57 Z3116 57),Z1390,Z1390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u84 Z1425 84),(R u121 Z3137 121),(R u65 Z23 65)⟩,⟨Z472,(R u37 (R u1 Z1672 1) 37),Z3875,Z472⟩,⟨Z791,(R (R (R u106 Z2168 106) u110 110) u122 122),Z4015,Z791⟩,⟨Z1109,(R Z2645 u116 116),Z4148,Z1109⟩⟩,⟨⟨(R u65 Z71 65),(R u30 Z1502 30),(R (R Z3232 u59 59) u64 64),(R u65 Z71 65)⟩,⟨Z523,(R u100 Z1799 100),Z3923,Z523⟩,⟨(R u65 Z843 65),Z2343,Z4037,(R u65 Z843 65)⟩,⟨Z1182,(R u120 Z2791 120),Z1182,Z1182⟩⟩,⟨⟨Z290,(R u30 Z1519 30),(R Z3313 u124 124),Z290⟩,⟨Z631,(R u101 Z1898 101),Z3952,Z631⟩,⟨(R u84 Z906 84),(R (R Z2482 u108 108) u110 110),Z4069,(R u84 Z906 84)⟩,⟨Z1235,(R u120 (R Z2908 u116 116) 120),Z1235,Z1235⟩⟩,⟨⟨(R u71 Z361 71),Z1590,Z3670,(R u71 Z361 71)⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z2000 71) 101),Z3973,(R u7 Z725 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z2563 u58 58),Z4117,(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1336 u94 94) u122 122),(R u121 Z3036 121),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z1434 84),(R u121 Z3144 121),(R u65 Z32 65)⟩,⟨(R u106 Z479 106),(R u101 (R u65 Z1703 65) 101),Z3883,(R u106 Z479 106)⟩,⟨Z797,(R Z2217 u108 108),Z4019,Z797⟩,⟨(R Z1124 u94 94),(R u101 Z2736 101),Z4160,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u30 Z1506 30),Z3258,(R u71 (R u65 Z125 65) 71)⟩,⟨Z535,(R (R (R u100 Z1868 100) u108 108) u116 116),Z3930,Z535⟩,⟨Z859,Z2388,Z4048,Z859⟩,⟨(R u120 (R u84 Z1215 84) 120),(R u120 Z2795 120),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨(R u7 Z306 7),Z1557,Z3339,(R u7 Z306 7)⟩,⟨(R Z651 u69 69),(R u101 Z1932 101),Z3958,(R Z651 u69 69)⟩,⟨(R u84 Z944 84),(R (R Z2487 u108 108) u110 110),Z4074,(R u84 Z944 84)⟩,⟨(R u121 Z1268 121),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u71 Z368 71),Z1597,Z3780,(R u71 Z368 71)⟩,⟨(R u71 Z740 71),(R u120 (R u100 Z2054 100) 120),Z3979,(R u71 Z740 71)⟩,⟨Z1054,(R (R Z2591 u116 116) u122 122),Z4121,Z1054⟩,⟨(R (R Z1340 u94 94) u122 122),(R u121 Z3040 121),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1490,(R u30 Z3178 30),(R u65 Z63 65)⟩,⟨Z483,(R u100 Z1750 100),Z3902,Z483⟩,⟨Z801,(R u60 (R u44 Z2229 44) 60),Z4026,Z801⟩,⟨(R u7 Z1149 7),Z2753,(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨(R u84 Z181 84),(R u30 Z1511 30),Z3262,(R u84 Z181 84)⟩,⟨Z546,(R u37 Z1879 37),Z3941,Z546⟩,⟨(R u84 Z892 84),Z2414,Z4055,(R u84 Z892 84)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R u120 Z2833 120),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩⟩,⟨⟨(R u71 Z320 71),Z1581,Z3563,(R u71 Z320 71)⟩,⟨Z683,(R u101 Z1941 101),Z3963,Z683⟩,⟨(R u84 Z950 84),(R u121 Z2519 121),Z4084,(R u84 Z950 84)⟩,⟨(R u121 Z1276 121),(R u121 Z2938 121),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R u65 Z415 65),(R u30 Z1608 30),Z3858,(R u65 Z415 65)⟩,⟨(R u71 Z749 71),(R u121 (R u106 Z2093 106) 121),Z4002,(R u71 Z749 71)⟩,⟨(R Z1072 u69 69),(R Z2618 u59 59),Z4130,(R Z1072 u69 69)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u57 Z3106 57),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1496 u94 94),(R (R (R Z3207 u94 94) u110 110) u122 122),(R u65 Z67 65)⟩,⟨Z487,(R u106 Z1756 106),Z3910,Z487⟩,⟨Z805,(R u101 Z2316 101),Z4032,Z805⟩,⟨(R u71 Z1171 71),(R u120 Z2781 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R u30 Z1515 30),Z3300,(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z596 u108 108),(R u101 Z1891 101),Z3945,(R Z596 u108 108)⟩,⟨(R u84 Z902 84),Z2430,Z4063,(R u84 Z902 84)⟩,⟨(R u84 Z1225 84),(R u120 Z2841 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨(R u71 Z331 71),Z1585,Z3619,(R u71 Z331 71)⟩,⟨(R (R Z702 u94 94) u110 110),(R u37 (R u7 Z1974 7) 37),Z3967,(R (R Z702 u94 94) u110 110)⟩,⟨(R u84 Z1002 84),(R u121 Z2532 121),Z4094,(R u84 Z1002 84)⟩,⟨Z1288,(R u121 Z2942 121),Z1288,Z1288⟩⟩,⟨⟨Z436,(R Z1655 u94 94),Z3862,Z436⟩,⟨Z777,(R u121 Z2106 121),Z4009,Z777⟩,⟨(R u30 Z1087 30),(R Z2641 u116 116),Z4142,(R u30 Z1087 30)⟩,⟨Z1391,(R u57 Z3117 57),Z1391,Z1391⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
