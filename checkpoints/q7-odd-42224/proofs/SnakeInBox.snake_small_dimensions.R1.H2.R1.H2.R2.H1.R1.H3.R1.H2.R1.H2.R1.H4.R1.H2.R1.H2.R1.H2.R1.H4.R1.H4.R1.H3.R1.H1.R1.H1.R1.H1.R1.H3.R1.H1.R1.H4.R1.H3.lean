import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105563585773596) (lf 155653) (lf 155653)) (lf 3288719403) (lf 121510330785989) (lf 16577650871)) (node (node (lf 14026940557) (lf 1597622) (lf 14026940557) (lf 14026940557)) (lf 16711688375) (lf 51133398294557) (lf 3293443)) (node (node (lf 102815008792731) (lf 14228774996) (lf 102815008792731) (lf 102815008792731)) (lf 12953575601) (lf 1859683) (lf 3473729)) (node (lf 123705863938193) (lf 1679437) (lf 15906726061) (lf 3408241))) (node (node (node (lf 106501) (lf 102265856147496) (lf 106501) (lf 106501)) (lf 62125695688745) (lf 8191327264458147414166) (lf 16846250171)) (node (node (lf 7748434236364146507923) (lf 13893058618) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 138001260044443) (lf 123709890977949) (lf 3162391)) (node (node (lf 86322065875085) (lf 131955623329876) (lf 86322065875085) (lf 86322065875085)) (lf 46734412161093) (lf 13208400242012121219142) (lf 3244363)) (node (lf 3557138473) (lf 15906480269) (lf 7584211047) (lf 3473789))) (node (node (node (lf 2751537157) (lf 102266124582956) (lf 2751537157) (lf 2751537157)) (lf 97318390276241) (lf 123709622509781) (lf 139104127525053)) (node (node (lf 117110136283283) (lf 126456722931776) (lf 117110136283283) (lf 117110136283283)) (lf 106115557073053) (lf 1826911) (lf 3391773)) (node (node (lf 6375596059) (lf 138554572243056) (lf 6375596059) (lf 6375596059)) (lf 98530627489893313900199942) (lf 2040049) (lf 3424599)) (node (lf 3288670247) (lf 62127843418129) (lf 1657386792661942320) (lf 12080021511))) (node (node (node (lf 1187975) (lf 105565196386356) (lf 1187975) (lf 1187975)) (lf 12282388627) (lf 6376087579) (lf 141304224751857)) (node (node (lf 2214780949) (lf 16107044931) (lf 2214780949) (lf 2214780949)) (lf 11732417495893935505438) (lf 12986944728738600517712) (lf 3391789)) (node (lf 53330676293663) (lf 12101460469257547055112) (lf 16846282987) (lf 3539297)) (node (lf 129205167038635) (lf 6107619411) (lf 2023635) (lf 14362402902)))) (node (node (node (node (lf 1106053) (lf 10469629980) (lf 1106053) (lf 1106053)) (lf 4228243495) (lf 990910679573217428) (lf 2040025)) (node (node (lf 7674638256168252833928) (lf 14228570196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16711590057) (lf 53332555767837) (lf 3482023)) (node (node (lf 981871590655615122) (lf 15034081376) (lf 981871590655615122) (lf 981871590655615122)) (lf 17248559265) (lf 1892579) (lf 3178821)) (node (lf 1008911880453079196) (lf 5436448781) (lf 16175177901) (lf 3506545))) (node (node (node (lf 565253) (lf 109962437656616) (lf 565253) (lf 565253)) (lf 35737416605713) (lf 9076798001593970114710) (lf 1711436586065690716)) (node (node (lf 5704425491) (lf 126456320278586) (lf 5704425491) (lf 5704425491)) (lf 9224227824150619963546) (lf 123709890928845) (lf 3326231)) (node (node (lf 103914386137229) (lf 126458199326806) (lf 103914386137229) (lf 103914386137229)) (lf 117111747322053) (lf 108203214782563297027211302) (lf 3490125)) (node (lf 1368103) (lf 647239) (lf 7449960495) (lf 3383707))) (node (node (node (lf 40134926016521) (lf 109962706092076) (lf 40134926016521) (lf 40134926016521)) (lf 132503030833297) (lf 136904298930391) (lf 1139548160517701820)) (node (node (lf 117110136283269) (lf 13422362691) (lf 117110136283269) (lf 117110136283269)) (lf 139100905971885) (lf 53332690001951) (lf 3178785)) (node (lf 14966595743) (lf 7896134315035445444742) (lf 2039977) (lf 3359067)) (node (lf 1400875) (lf 62128917192721) (lf 9445818464107209818288) (lf 12482723847))) (node (node (node (lf 1695903) (lf 12080242740) (lf 1695903) (lf 1695903)) (lf 169328347856916) (lf 16846135515) (lf 141304224686273)) (node (node (lf 1261025489326342152) (lf 16912449603) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 106115691372719) (lf 12986944727638820388896) (lf 3391797)) (node (lf 35736342732817) (lf 7969930299079227113608) (lf 9224444023324234498218) (lf 3424615)) (node (lf 1417261) (lf 14295916691) (lf 1859795) (lf 15436144742)))) (node (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (lf 11745452199) (lf 1761367) (lf 8389615707)) (node (node (lf 1812127763) (lf 16107618416) (lf 1812127763) (lf 1812127763)) (lf 136352328237224) (lf 68725718556749) (lf 3195149)) (node (node (lf 51129505521685) (lf 16107823216) (lf 51129505521685) (lf 51129505521685)) (lf 581699) (lf 15504007331) (lf 3342663)) (node (lf 319523) (lf 7315628109) (lf 16980484301) (lf 3252619))) (node (node (node (lf 13221666949) (lf 117659019165736) (lf 13221666949) (lf 13221666949)) (lf 62125695639569) (lf 5973401685) (lf 1711436586065690716)) (node (node (lf 3557007381) (lf 12885450816) (lf 3557007381) (lf 3557007381)) (lf 139101174472891) (lf 123709890863261) (lf 3473689)) (node (node (lf 8117414155484147122316) (lf 126458870415456) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 13490495621) (lf 1974503) (lf 3375445)) (node (lf 10847144907794593103878) (lf 1695943) (lf 1080995317645164718) (lf 3506559))) (node (node (node (lf 1155085) (lf 117659287601196) (lf 1155085) (lf 1155085)) (lf 3959857203) (lf 136903762026697) (lf 7986733119)) (node (node (lf 1237015) (lf 14227767363) (lf 1237015) (lf 1237015)) (lf 9298010295745849426076) (lf 105784551419033653416149022) (lf 3309863)) (node (lf 14966579351) (lf 44535120453701) (lf 1925227) (lf 3318163)) (node (lf 32438747488291) (lf 123709085556937) (lf 1007715) (lf 1597575))) (node (node (node (lf 2214731785) (lf 123157382692916) (lf 2214731785) (lf 2214731785)) (lf 12819292311) (lf 14967070875) (lf 1157563658807279808)) (node (node (lf 1261056276323008520) (lf 116561655005256) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 864796144030826654) (lf 141302345474265) (lf 3522869)) (node (lf 6509830161) (lf 1695949) (lf 68727060930637) (lf 3359083)) (node (lf 130303739125901) (lf 8043744303020015894674) (lf 2023543) (lf 2031751)))) (node (node (node (node (lf 873787397950718084) (lf 138548935098396) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040583343) (lf 103367511432038939215151126) (lf 1007675)) (node (node (lf 12013707411) (lf 12482797626) (lf 12013707411) (lf 12013707411)) (lf 11585104751532957909018) (lf 105180088500219139439820828) (lf 3260687)) (node (node (lf 10478164982626875818004) (lf 16913129596) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1630403) (lf 1941701) (lf 3457353)) (node (lf 1017911383730471075) (lf 14027432077) (lf 1957999) (lf 3375485))) (node (node (node (lf 581639) (lf 16644374568) (lf 581639) (lf 581639)) (lf 106114751783085) (lf 53332287332425) (lf 141304224768189)) (node (node (lf 5704687637) (lf 13893107776) (lf 5704687637) (lf 5704687637)) (lf 103916399599773) (lf 139103053717661) (lf 3195163)) (node (node (lf 4228128799) (lf 131956831289446) (lf 4228128799) (lf 4228128799)) (lf 14295801989) (lf 16712081639) (lf 3490133)) (node (lf 127005875298467) (lf 53331750395977) (lf 62129722499121) (lf 11274616839))) (node (node (node (lf 95118293082253) (lf 16644407340) (lf 95118293082253) (lf 95118293082253)) (lf 12282405043) (lf 1117015867454554312) (lf 1720442135784439870)) (node (node (lf 118209782145171) (lf 15033172035) (lf 118209782145171) (lf 118209782145171)) (lf 4362592303) (lf 1843297) (lf 3457321)) (node (lf 2214846493) (lf 48933703852041) (lf 7449960491) (lf 3440993)) (node (lf 96218878664867) (lf 1728595) (lf 811059) (lf 1695879))) (node (node (node (lf 5436088337) (lf 138550545711156) (lf 5436088337) (lf 5436088337)) (lf 12953510069) (lf 1810525) (lf 3227907)) (node (node (lf 10404224882845128286226) (lf 131954818023496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 175926223028256) (lf 9445746397716005191840) (lf 3350935)) (node (lf 106113677910173) (lf 1794243) (lf 13429788191944845393964) (lf 3342701)) (node (lf 8707709976289488486540) (lf 12544200349672429731860) (lf 16712130775) (lf 94568469331996))))) (node (node (node (node (node (lf 286739) (lf 10469531676) (lf 286739) (lf 286739)) (lf 3288719399) (lf 117112149942421) (lf 2040055)) (node (node (lf 11879587985) (lf 13423263816) (lf 11879587985) (lf 11879587985)) (lf 16711606441) (lf 68725718605853) (lf 3326211)) (node (node (lf 102814874558611) (lf 14362001487) (lf 102814874558611) (lf 102814874558611)) (lf 12953559201) (lf 7181492323) (lf 3506497)) (node (lf 123708011454621) (lf 5436448837) (lf 139104127639725) (lf 3441009))) (node (node (node (lf 4630618117) (lf 105564391079976) (lf 4630618117) (lf 4630618117)) (lf 62126769446959) (lf 9076798002144061571222) (lf 16846119099)) (node (node (lf 1220629) (lf 116560715481146) (lf 1220629) (lf 1220629)) (lf 7010609527555859234970) (lf 139103053766869) (lf 3211543)) (node (node (lf 121506572230805) (lf 16644735060) (lf 121506572230805) (lf 121506572230805)) (lf 46734143692805) (lf 13208400242012121219110) (lf 3260747)) (node (lf 3020234757) (lf 8707854109071898083468) (lf 62129856897071) (lf 3506557))) (node (node (node (lf 4899020805) (lf 105564659515436) (lf 4899020805) (lf 4899020805)) (lf 132503030833321) (lf 119311441764553) (lf 1153060609606910172)) (node (node (lf 99516339626117) (lf 131954281152576) (lf 99516339626117) (lf 99516339626117)) (lf 139101174472877) (lf 53332690034775) (lf 3440925)) (node (node (lf 4228112407) (lf 16913465468) (lf 4228112407) (lf 4228112407)) (lf 98531217785703672605851654) (lf 1974473) (lf 3473751)) (node (lf 2751782921) (lf 62128917192777) (lf 1657386792527724592) (lf 12080701492))) (node (node (node (lf 1302673) (lf 12080144436) (lf 1302673) (lf 1302673)) (lf 12550824099) (lf 104576584825608357357961242) (lf 141304224751841)) (node (node (lf 2214764553) (lf 16107724912) (lf 2214764553) (lf 2214764553)) (lf 106115691405495) (lf 12986944728738600517664) (lf 3457327)) (node (lf 2214830097) (lf 12101460473106039095304) (lf 16040943787) (lf 3309923)) (node (lf 129205167022243) (lf 5839151123) (lf 2056419) (lf 15033171975)))) (node (node (node (node (lf 1335429) (lf 13892812828) (lf 1335429) (lf 1335429)) (lf 7449600047) (lf 972894631594852500) (lf 2056315)) (node (node (lf 1543675923) (lf 14362787926) (lf 1543675923) (lf 1543675923)) (lf 16711688361) (lf 68725987057741) (lf 3514795)) (node (node (lf 981886983952621714) (lf 15435874383) (lf 981886983952621714) (lf 981886983952621714)) (lf 141300197630113) (lf 1925347) (lf 3227973)) (node (lf 1008911880453079184) (lf 6241755205) (lf 139104396091597) (lf 3539313))) (node (node (node (lf 10000343173) (lf 11274936360) (lf 10000343173) (lf 10000343173)) (lf 62126769446957) (lf 1777753) (lf 208915598884972)) (node (node (lf 29139004465171) (lf 131953878499386) (lf 29139004465171) (lf 29139004465171)) (lf 9224218816401005428890) (lf 139103322218709) (lf 3375385)) (node (node (lf 121508719730837) (lf 131955757547606) (lf 121508719730837) (lf 121508719730837)) (lf 13758963909) (lf 16577847527) (lf 3178833)) (node (lf 56627600613411) (lf 778319) (lf 7449927727) (lf 3408255))) (node (node (node (lf 4899282953) (lf 11543371820) (lf 4899282953) (lf 4899282953)) (lf 132504104607889) (lf 136903762043081) (lf 1153060608667254972)) (node (node (lf 810733704834072708) (lf 13423370312) (lf 810733704834072708) (lf 810733704834072708)) (lf 139100905971869) (lf 6510338079) (lf 3326241)) (node (lf 10671579287) (lf 8486430125394151096454) (lf 1646761) (lf 3277149)) (node (lf 32438747504683) (lf 101553310987325458780586000) (lf 1007735) (lf 12483354682))) (node (node (node (lf 1695919) (lf 13893009460) (lf 1695919) (lf 1695919)) (lf 12685058197) (lf 14832853147) (lf 141304224555201)) (node (node (lf 1261056276323024916) (lf 16913031292) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 106115691372703) (lf 123710025212113) (lf 3424565)) (node (lf 53328528777233) (lf 745549) (lf 1941613) (lf 3457383)) (node (lf 7315267629) (lf 14698602707) (lf 1859763) (lf 16107044871)))) (node (node (node (node (lf 1335443) (lf 126454307012636) (lf 1335443) (lf 1335443)) (lf 12819226795) (lf 52232641470487) (lf 8389615675)) (node (node (lf 3422773267) (lf 2031798) (lf 3422773267) (lf 3422773267)) (lf 136352328220840) (lf 51132995575837) (lf 3162383)) (node (node (lf 51129237020685) (lf 2031695) (lf 51129237020685) (lf 51129237020685)) (lf 680003) (lf 15772442787) (lf 3375433)) (node (lf 352291) (lf 6241755149) (lf 16980484269) (lf 3449251))) (node (node (node (lf 73735) (lf 123156577386536) (lf 73735) (lf 73735)) (lf 62126769446929) (lf 53332287348809) (lf 208915598770268)) (node (node (lf 5704491029) (lf 13087801408) (lf 5704491029) (lf 5704491029)) (lf 103916399665325) (lf 139103322218653) (lf 3490073)) (node (node (lf 8117414157133615890572) (lf 131956428636256) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 14295867589) (lf 2040039) (lf 3391829)) (node (lf 100616656707747) (lf 1827023) (lf 1974385) (lf 3539327))) (node (node (node (lf 24740957921293) (lf 123156845821996) (lf 24740957921293) (lf 24740957921293)) (lf 3557187619) (lf 136904298930377) (lf 7449862207)) (node (node (lf 5838659603) (lf 14228676692) (lf 5838659603) (lf 5838659603)) (lf 1564735) (lf 123710025195735) (lf 3375401)) (node (lf 14966841503) (lf 40136939708425) (lf 7449976939) (lf 3342687)) (node (lf 10994520702001000833058) (lf 114912724066449) (lf 1007699) (lf 13422362631))) (node (node (node (lf 3288473609) (lf 126455917625396) (lf 3288473609) (lf 3288473609)) (lf 12282290327) (lf 14698569883) (lf 1157561459784024256)) (node (node (lf 1269787) (lf 117661166649416) (lf 1269787) (lf 1269787)) (lf 1581121) (lf 141302345441489) (lf 3359035)) (node (lf 6510092321) (lf 1679555) (lf 68727060930605) (lf 3391851)) (node (lf 846773498580123788) (lf 1744981) (lf 974951) (lf 16912449543)))) (node (node (node (node (lf 1089541) (lf 94569274638376) (lf 1089541) (lf 1089541)) (lf 1450033) (lf 103367511405016791359471638) (lf 16980599019)) (node (node (lf 10403111059) (lf 13087752250) (lf 10403111059) (lf 10403111059)) (lf 11585104751532957843482) (lf 105181121531399715726917660) (lf 3326223)) (node (node (lf 10478164980977407000588) (lf 117661971955796) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1728707) (lf 15839543492) (lf 3490121)) (node (lf 3020234787) (lf 14832738501) (lf 62129856929895) (lf 3391869))) (node (node (node (lf 1237127) (lf 138549740404776) (lf 1237127) (lf 1237127)) (lf 132503030849709) (lf 6510288981) (lf 139105067180253)) (node (node (lf 46732801187861) (lf 116561118134336) (lf 46732801187861) (lf 46732801187861)) (lf 139100906021037) (lf 139103053652125) (lf 3244315)) (node (node (lf 6375612447) (lf 16644882534) (lf 6375612447) (lf 6375612447)) (lf 7822338331541218279556) (lf 16175128777) (lf 3539285)) (node (lf 127005875364007) (lf 62127843418185) (lf 1657386792662171728) (lf 11275395112))) (node (node (node (lf 95118293049477) (lf 138550008840236) (lf 95118293049477) (lf 95118293049477)) (lf 12550840499) (lf 1794139) (lf 1720442135247568958)) (node (node (lf 118209782210711) (lf 15033983072) (lf 118209782210711) (lf 118209782210711)) (lf 4362592287) (lf 53332690051153) (lf 3522857)) (node (lf 35736342749213) (lf 12101460473106039095364) (lf 109412288176133265261609002) (lf 3473761)) (node (lf 102816082665643) (lf 5839167571) (lf 679987) (lf 14227767303))) (node (node (node (lf 5436219409) (lf 12483739706) (lf 5436219409) (lf 5436219409)) (lf 12282405033) (lf 53332555817045) (lf 3252619)) (node (node (lf 10404368998033204142098) (lf 16644636744) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1441187619047604256) (lf 9445746397716005126304) (lf 3375425)) (node (lf 123705863954589) (lf 1925315) (lf 16175177963) (lf 3211631)) (node (lf 1062952877763674252) (lf 12544182333624451366932) (lf 16712130743) (lf 98966515908636))))) (node (node (node (node (node (lf 548883) (lf 13087506460) (lf 548883) (lf 548883)) (lf 4228259887) (lf 119311307415701) (lf 2105593)) (node (node (lf 14027071633) (lf 1491023) (lf 14027071633) (lf 14027071633)) (lf 12953493673) (lf 53332555767885) (lf 3350935)) (node (node (lf 120409073885339) (lf 14362992726) (lf 120409073885339) (lf 120409073885339)) (lf 12953460897) (lf 6913024035) (lf 3522881)) (node (lf 123708011454609) (lf 6241787981) (lf 16980517101) (lf 3457393))) (node (node (node (lf 172037) (lf 11274838056) (lf 172037) (lf 172037)) (lf 35737416605737) (lf 9076770979996205891734) (lf 1135045110511911098)) (node (node (lf 1946329107) (lf 117660227125306) (lf 1946329107) (lf 1946329107)) (lf 9224227824150620029098) (lf 121510733455517) (lf 3227927)) (node (node (lf 121506840682637) (lf 138552693194836) (lf 121506840682637) (lf 121506840682637)) (lf 11953832472922519257092) (lf 13208400238163494748198) (lf 3293515)) (node (lf 3557105669) (lf 1695823) (lf 7584210991) (lf 3539325))) (node (node (node (lf 2751602697) (lf 11543273516) (lf 2751602697) (lf 2751602697)) (lf 106114751766673) (lf 136903762043093) (lf 1153060609606910140)) (node (node (lf 117108525670533) (lf 16644571200) (lf 117108525670533) (lf 117108525670533)) (lf 139101174472861) (lf 6510338139) (lf 3490077)) (node (lf 6375596055) (lf 98531217821735768159698950) (lf 1974441) (lf 3490135)) (node (lf 3288670217) (lf 53331750363153) (lf 17248952529) (lf 1490951))) (node (node (node (lf 1695889) (lf 13087703092) (lf 1695889) (lf 1695889)) (lf 12550824083) (lf 14967087323) (lf 141304224751809)) (node (node (lf 5972959253) (lf 2031683) (lf 5972959253) (lf 5972959253)) (lf 106115691405487) (lf 12986944728738600452128) (lf 3178801)) (node (lf 4362346525) (lf 12101460473106039078920) (lf 15772442795) (lf 3359079)) (node (lf 1053937981860438178) (lf 14430150867) (lf 2056403) (lf 15033491552)))) (node (node (node (node (lf 1597573) (lf 116558702215196) (lf 1597573) (lf 1597573)) (lf 91277957943850287122169894) (lf 990909030104334484) (lf 1024123)) (node (node (lf 1812111379) (lf 15033876576) (lf 1812111379) (lf 1812111379)) (lf 105565331554472) (lf 53332555702301) (lf 3547567)) (node (node (lf 1286173) (lf 15436734566) (lf 1286173) (lf 1286173)) (lf 9445602264933595480224) (lf 1859747) (lf 3211591)) (node (lf 1008911880453062800) (lf 7315497029) (lf 139104396091565) (lf 3359091))) (node (node (node (lf 10000375941) (lf 13892911144) (lf 10000375941) (lf 10000375941)) (lf 35737416572945) (lf 53332287348821) (lf 208915598884956)) (node (node (lf 46732801122323) (lf 16644522042) (lf 46732801122323) (lf 46732801122323)) (lf 106115557187757) (lf 123709890928797) (lf 3408153)) (node (node (lf 8117414157133615939732) (lf 16644751446) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 14295834821) (lf 15503777959) (lf 3211601)) (node (lf 56628003282983) (lf 909391) (lf 110620845065368920025317422) (lf 3441023))) (node (node (node (lf 79791760605864921497911300) (lf 13892943916) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8855301943827497287824) (lf 123709622493385) (lf 7986864223)) (node (node (lf 954848892909928580) (lf 1695811) (lf 954848892909928580) (lf 954848892909928580)) (lf 139100905906333) (lf 6376087639) (lf 3211559)) (node (lf 12819095707) (lf 8486466157489704943750) (lf 16712081609) (lf 3211615)) (node (lf 32438613270563) (lf 101553901283135817486237712) (lf 974931) (lf 12885426183))) (node (node (node (lf 927837191354318982) (lf 116560312827956) (lf 927837191354318982) (lf 927837191354318982)) (lf 103366241173652) (lf 14967070931) (lf 141303956119745)) (node (node (lf 1261056275651919880) (lf 13422420040) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 105015911309487) (lf 141302345490653) (lf 3473717)) (node (lf 53330676293661) (lf 876621) (lf 68727060930667) (lf 3506535)) (node (lf 11068532859376786292748) (lf 14430134419) (lf 1728691) (lf 16107233392)))) (node (node (node (node (lf 1597587) (lf 131951865233436) (lf 1597587) (lf 1597587)) (lf 16040452267) (lf 52232641372183) (lf 1007723)) (node (node (lf 10134659219) (lf 16912924796) (lf 10134659219) (lf 10134659219)) (lf 1531963) (lf 68725718556701) (lf 3211535)) (node (node (lf 10477894764999764770828) (lf 2031823) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 811075) (lf 1941731) (lf 3408201)) (node (lf 3422904355) (lf 100344827939109294114897932) (lf 15906480301) (lf 3187075))) (node (node (node (lf 188423) (lf 126455112319016) (lf 188423) (lf 188423)) (lf 91882494582086001678942224) (lf 6510288983) (lf 141304224768237)) (node (node (lf 3556941829) (lf 109964048269376) (lf 3556941829) (lf 3556941829)) (lf 103916399665309) (lf 139103053717709) (lf 3522841)) (node (node (lf 2214846491) (lf 16644833376) (lf 2214846491) (lf 2214846491)) (lf 117111747289221) (lf 1892553) (lf 3424597)) (node (lf 127005875314855) (lf 1958095) (lf 62129856946257) (lf 10469212167))) (node (node (node (lf 42334217805837) (lf 126455380754476) (lf 42334217805837) (lf 42334217805837)) (lf 3557187603) (lf 1117012018962530504) (lf 1720442135784570974)) (node (node (lf 5838725143) (lf 14362001475) (lf 5838725143) (lf 5838725143)) (lf 35738356244511) (lf 123710025162911) (lf 3408169)) (node (lf 8191210140627843104918) (lf 44535120453641) (lf 7315742819) (lf 3375457)) (node (lf 10994736874783114616866) (lf 132506252353741) (lf 1007667) (lf 13422878792))) (node (node (node (lf 5435957257) (lf 131953475846196) (lf 5435957257) (lf 5435957257)) (lf 105015642742935) (lf 16846119067) (lf 3162371)) (node (node (lf 32437673631771) (lf 123158724870216) (lf 32437673631771) (lf 32437673631771)) (lf 1441187619047604256) (lf 9445746397716005191888) (lf 3244351)) (node (lf 53330676293649) (lf 1794255) (lf 68726792233005) (lf 3195245)) (node (lf 1062952877965025450) (lf 51132995510293) (lf 974935) (lf 16912539772)))) (node (node (node (node (lf 73733) (lf 98967321215016) (lf 73733) (lf 73733)) (lf 35737416622125) (lf 103367511432038939215052822) (lf 16980599003)) (node (node (lf 12013723795) (lf 109963645616186) (lf 12013723795) (lf 12013723795)) (lf 94905178124557991190806554) (lf 123709890978005) (lf 3457297)) (node (node (lf 10478164982626875768844) (lf 123159530176596) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1859779) (lf 1892455) (lf 3539273)) (node (lf 3557105699) (lf 13758931085) (lf 7584211051) (lf 3416479))) (node (node (node (lf 1368199) (lf 98967589650476) (lf 1368199) (lf 1368199)) (lf 132504104607919) (lf 5973385289) (lf 139105067180221)) (node (node (lf 99516339626131) (lf 117660629778496) (lf 99516339626131) (lf 99516339626131)) (lf 139100906021021) (lf 8265136760400524181660) (lf 3277083)) (node (node (lf 2080595991) (lf 138553901154406) (lf 2080595991) (lf 2080595991)) (lf 1630279) (lf 16711999689) (lf 3359063)) (node (lf 8486285992611741450374) (lf 44535388905489) (lf 1657386792662171696) (lf 11543085063))) (node (node (node (lf 112711552966797) (lf 12215287860) (lf 112711552966797) (lf 112711552966797)) (lf 12550856883) (lf 6376104027) (lf 1720439936224313406)) (node (node (lf 819742003734659206) (lf 15435874371) (lf 819742003734659206) (lf 819742003734659206)) (lf 4228341807) (lf 53332690051105) (lf 3195179)) (node (lf 4362346527) (lf 99135164195684672269221896) (lf 16040960235) (lf 3490145)) (node (lf 102815948431523) (lf 6107603027) (lf 13651140118577370775602) (lf 14228185172))) (node (node (node (lf 82209907429036952849055752) (lf 12886392896) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16711606453) (lf 68725987057755) (lf 3260675)) (node (node (lf 10404369013426501148690) (lf 138551887888456) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1441187619047604256) (lf 9445746397715736690848) (lf 3408193)) (node (lf 123708011454623) (lf 1925339) (lf 139104396091627) (lf 3285391)) (node (lf 1062952877965025420) (lf 12544200348022960848916) (lf 16577781975) (lf 12215091228))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109961632350236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468971) (lf 990910679573217476) (lf 17249018073)) (node (node (lf 14027202705) (lf 1695926) (lf 14027202705) (lf 14027202705)) (lf 16711688373) (lf 68725987057749) (lf 3449251)) (node (node (lf 120409073868947) (lf 15033172047) (lf 120409073868947) (lf 120409073868947)) (lf 17248559281) (lf 13060772241828601151522) (lf 3547567)) (node (lf 864779649745649808) (lf 7315529805) (lf 16175177933) (lf 3482023))) (node (node (node (lf 4630683653) (lf 13087604776) (lf 4630683653) (lf 4630683653)) (lf 62125695672361) (lf 9076798002144061472918) (lf 2072701)) (node (node (lf 3556941843) (lf 123157785346106) (lf 3556941843) (lf 3556941843)) (lf 9224227824150620029082) (lf 139103053766813) (lf 3277079)) (node (node (lf 121508719763613) (lf 123159664394326) (lf 121508719763613) (lf 121508719763613)) (lf 11953868503918561476612) (lf 13208400242012120989734) (lf 3342667)) (node (lf 3557138437) (lf 663631) (lf 7449960551) (lf 3359103))) (node (node (node (lf 4899086345) (lf 13087637548) (lf 4899086345) (lf 4899086345)) (lf 132504104607917) (lf 123709622509769) (lf 1153060609606779068)) (node (node (lf 117110136348821) (lf 138551351017536) (lf 117110136348821) (lf 117110136348821)) (lf 103915996946589) (lf 6510338135) (lf 3522845)) (node (lf 6375858207) (lf 127008023060679) (lf 2040009) (lf 3539287)) (node (lf 1333091880732508168) (lf 62127843385361) (lf 17248952497) (lf 1491079))) (node (node (node (lf 1433759) (lf 109963242962996) (lf 1433759) (lf 1433759)) (lf 1482805) (lf 14832853203) (lf 141304224686305)) (node (node (lf 5972959241) (lf 2031811) (lf 5972959241) (lf 5972959241)) (lf 106115691405471) (lf 12986944728738332016672) (lf 3375413)) (node (lf 6509830173) (lf 14564270279) (lf 16846250155) (lf 3408231)) (node (lf 1053944579064422562) (lf 14698586323) (lf 2056371) (lf 15435874311)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (lf 11879702699) (lf 990910679573102740) (lf 8389615723)) (node (node (lf 5570207763) (lf 15436529766) (lf 5570207763) (lf 5570207763)) (lf 136351657132200) (lf 68725987057693) (lf 3227913)) (node (node (lf 51129237069845) (lf 16107044943) (lf 51129237069845) (lf 51129237069845)) (lf 565315) (lf 15772475619) (lf 3227975)) (node (lf 1335331) (lf 5167947789) (lf 132507057627309) (lf 3391859))) (node (node (node (lf 13221601413) (lf 116559507521576) (lf 13221601413) (lf 13221601413)) (lf 62126769446953) (lf 48934106603593) (lf 1711436586065690716)) (node (node (lf 1946329093) (lf 138550948364346) (lf 1946329093) (lf 1946329093)) (lf 106115557187741) (lf 139103322218701) (lf 3424537)) (node (node (lf 8117414157133615939724) (lf 138552827412566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 117111478853765) (lf 9076870067985174806694) (lf 3342673)) (node (lf 10846892702916925472774) (lf 1712335) (lf 1080995317913600174) (lf 3473791))) (node (node (node (lf 110510650499205) (lf 116559775957036) (lf 110510650499205) (lf 110510650499205)) (lf 1466419) (lf 136904298930389) (lf 7986864191)) (node (node (lf 954862087049461892) (lf 1695939) (lf 954862087049461892) (lf 954862087049461892)) (lf 7084401006900703232156) (lf 6376054815) (lf 3227943)) (node (lf 14966579355) (lf 1646665) (lf 1117024664419893416) (lf 3244383)) (node (lf 58827831877675) (lf 101553901350691461298487312) (lf 974899) (lf 12886007872))) (node (node (node (lf 1187857) (lf 117659824472116) (lf 1187857) (lf 1187857)) (lf 12282388631) (lf 16846151899) (lf 141303419248833)) (node (node (lf 1261056276323024904) (lf 13893173320) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 105015911309471) (lf 141302345490649) (lf 3506485)) (node (lf 4362346513) (lf 12175328519692063703106) (lf 68726792478765) (lf 3539303)) (node (lf 97318390292621) (lf 14698569875) (lf 1126035161941164210) (lf 2031623)))) (node (node (node (node (lf 1597603) (lf 16644276252) (lf 1597603) (lf 1597603)) (lf 12819226791) (lf 103367511432038939215151174) (lf 1007707)) (node (node (lf 10403094675) (lf 105565599039546) (lf 10403094675) (lf 10403094675)) (lf 11585104751532957909034) (lf 68725718491165) (lf 3244303)) (node (node (lf 85837127537679366701088780) (lf 16912449615) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1614019) (lf 1859781) (lf 3424585)) (node (lf 11476983971) (lf 14027432133) (lf 139104127393965) (lf 3219847))) (node (node (node (lf 319495) (lf 131952670539816) (lf 319495) (lf 319495)) (lf 97318524526761) (lf 5973401673) (lf 141304224768221)) (node (node (lf 5704425477) (lf 12885549120) (lf 5704425477) (lf 5704425477)) (lf 139100906021045) (lf 121510330736797) (lf 3162395)) (node (node (lf 2214846487) (lf 138553498501216) (lf 2214846487) (lf 2214846487)) (lf 13758931077) (lf 1892521) (lf 3473749)) (node (lf 100617059360931) (lf 1712209) (lf 62129856716849) (lf 10470088732))) (node (node (node (lf 9887797121270329483268) (lf 131952938975276) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3959840803) (lf 1117015867454570696) (lf 1720442135784570942)) (node (node (lf 10256777031044682629126) (lf 14362894422) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 4362592315) (lf 1008928926708908190) (lf 3424553)) (node (lf 1318945) (lf 44535120437257) (lf 7315742763) (lf 3408225)) (node (lf 10994736881380184383522) (lf 8855378520966094717072) (lf 811091) (lf 1695751))) (node (node (node (lf 3288604689) (lf 16644472884) (lf 3288604689) (lf 3288604689)) (lf 9076653868811560468630) (lf 9224371956933029675162) (lf 3195139)) (node (node (lf 32437539397651) (lf 126457259802696) (lf 32437539397651) (lf 32437539397651)) (lf 175926223028272) (lf 8302034753247350751392) (lf 3277119)) (node (lf 87046201075363972919820304) (lf 1925327) (lf 13429734148749316948012) (lf 3309933)) (node (lf 1062946280693907596) (lf 12544200349672429731908) (lf 7986798679) (lf 92369446043676)))) (node (node (node (node (lf 4630585349) (lf 12215189544) (lf 4630585349) (lf 4630585349)) (lf 35737416622121) (lf 9076798002144061571270) (lf 16980598971)) (node (node (lf 14161240211) (lf 12482895930) (lf 14161240211) (lf 14161240211)) (lf 105015911211163) (lf 139103322218715) (lf 3490065)) (node (node (lf 88521223397517) (lf 126458065109076) (lf 88521223397517) (lf 88521223397517)) (lf 1613893) (lf 61029808136231) (lf 3195211)) (node (lf 3557138467) (lf 15906611405) (lf 62129856929839) (lf 3441021))) (node (node (node (lf 1630343) (lf 12215222316) (lf 1630343) (lf 1630343)) (lf 106114751766697) (lf 6510288969) (lf 139105067049149)) (node (node (lf 117108525670547) (lf 123158187999296) (lf 117108525670547) (lf 117108525670547)) (lf 139101174472885) (lf 9298167940976811278492) (lf 3326235)) (node (node (lf 4228112411) (lf 16644964464) (lf 4228112411) (lf 4228112411)) (lf 56630687899719) (lf 16711999657) (lf 3408215)) (node (lf 1384489) (lf 62128917192781) (lf 13577312605488510795824) (lf 11543830572))) (node (node (node (lf 9961593105864873607174) (lf 102266661453876) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282388643) (lf 6241869851) (lf 14093861976347205419070)) (node (node (lf 963857191810515078) (lf 15436636262) (lf 963857191810515078) (lf 963857191810515078)) (lf 4228341791) (lf 53332555735073) (lf 3309867)) (node (lf 6509830175) (lf 12101424440460528091144) (lf 15906726059) (lf 3514795)) (node (lf 129204227498147) (lf 5704933395) (lf 2056439) (lf 14362001415))) (node (node (node (lf 11879456909) (lf 1491011) (lf 11879456909) (lf 11879456909)) (lf 12953510057) (lf 68725718605909) (lf 3285391)) (node (node (lf 87421711769747) (lf 14227767375) (lf 87421711769747) (lf 87421711769747)) (lf 175926222913568) (lf 9445746396616225063072) (lf 3440961)) (node (lf 106113677893777) (lf 1053962173398220994) (lf 16980484331) (lf 3375473)) (node (lf 1433647) (lf 12544200349672429617172) (lf 16577781943) (lf 102265050841116))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd46219835093e309744f845ad875a16b251ac31514910ed621c8a34831b0ed40c64959863a2562527c2e314e1285e1f38a4e8d8b160c50b450784ba1b120d8c037036106be01b81ae89a30c5428343cd874e0f32192c30f06490f5e1d584d0864f0c3c193404d806601321a2c03906890d0e01c8342868300e41a043cb874e0f2a1e7c3a7079d035e01a80d686770c5c19d41bd875e0f5a06fc03b01bd037601d80dc807b00f40de44d78766135a1f8c31b07e116be1da85ae8b630ed42d8434d86320d321a4c31906910d2e18c834a9417048c50549ff876627fa4c6c03b13190aa6154805e9403001c50086a2842b125410a4a8384aa094c0d2867a9503195c2de82210caa16f40a382310bcf179c17046778cee001a53fc1df03e91bce3d486f28f1b14340cc42498f521e3211dc249047601b253ec1dd05491dee31082a48e3f077c0cc467981f6001c33c86ba8b5b0dbc2d6871f0f2e1dea36ec4c1083d1ae63cb86b90dba03ec00181d49483290413449f593ea18b253dc25d0572133a53cc25d099f18840f082a4884f133c26689b686a313841a88416842b02ec10a44218842178421346f78c1a18b234cc5fd068e109a2f3c6f700bd0aa63be869885470aa42f382a288d311a423582a6931f1ea44c74a77868e107a53ac3db07f1119e2338465083d0bae17582e900d929ce051826894e3097415782a694df0f6c20d46eb8b9e1734533421584d21bac10a862c94db0f84261841694d7183432c46758f2a19d4003470b8f221c2a3a0c4c709c11a3e3c8868e8d0f138c343874094d3258c3694a6784d229964bc83f894c7257417c4a61881a103c1f2845694bf02c452a47278e4e0dba374c2690dd203a252ec43b0172295252dc25b056609b252cc0ef14af286c17f4a5581e2294e374826894a315ac3244a4f894611da526c3c506c5292e3ac84e89493140c2828954948f121c1fc4a458ba60fe2399c73306c21e7438a4a4380960f0c1b24a418bb60fe24fac9f507f128fe3158a3d9342170a11cc245047201b2372c6e500bd28a60b384e893af10fc51846b5887e28a2359c9d70d651abe3c986ae8d1b1a3435a46958d2a017a51dc14f02151b6602e81fa8d131a2436c4a3980be1cac3ca86928daf1e4c36b4a37873a146a51ac0b3145128ce1e1817306ca0bf44b0c9610e2d28c61e184e88e431c841b74a2f82ca0be2516c43b02e603aa50fc09b143d28a60b38a28945710f4514c04b01e1289e16186650c95289605c83fa94470ccc28d47238e9619fe1b7867f0e45288602e81fc943f052c0854a1d8ebe1aca4acc5e30a1625643214a1b92c21aba50cc5c106b6166419e852e942f0aec0f081fa942b0f0c1b14a1392ce0bda4dfc5d50b9e26fa508c173135618aa507c4ab089e103a39ec7a90e79283612e82e3054d282e04b846b02111bde34c877d0ded28261998406940f0afc3234a0589a60fac20f47a787ce101a125c7a70f521b9a11ec24b047a01b2501c5a1098e196a500c7970ced1576306862a842b1e4c3cf418d8aba16bc10c8215054906260c48063031927fe0a7847109ad27f61ed841893f70d8403a835a8cbb02e421e82690bb60fea32dc65d0b96196a4fcc619052d27de2e785d50cb127d63cf87358f261cd24f9c5d50c5927c6362806d13df040417782a68d8b076c36249ed87ba11fc1fe49eb8b4216ea4f4c5e30c91279e38f836e8d8b0bb4152468b8d161b124f2c1dd05551b0e25c83e508110b9e361811485cb0b9417349e3898e19624f0c2bd0c8d1b0e4a786c293bf0cb420749b989720b14323476593721d924eec9c905fd1b063ce86c093b70d1c2fe842493b3184c31642e785ce01b24ebc75f0f451b1e34686c693ab163432249d387ce1022343c6870eb127461ed83fa939f1a8c4e6c7970d711b863ce86e0934b269439949cb8b2619124e4c94b0df9271e3cb86dc938b179c324496b92d61b02469c8d30031270e3ee890100d9226e44d87cb0031270643088790cca21da4dfc99b05ed1a863ca86a0937b19544ddc9950ea926e63d4877e936f017c1b786950f2e1c7a4dac27d110526ce4ae82fe936312b420449af8c3e12e432349ad895610224d5c96705fd26a6381875d8ebe1d724d3c4e30f371e6c4d2c79d0ead268e1f28424934325943c0499f8b7a19544cec9950efd266e4be865693330bf44bec97d0f4d1da63c98768932f12240b684e2932b1ea43d349938ed21e4c3d649918c3e17ba4c7c7650a4526360a5809b01b9262e2d085bc9313131c271498782ca0bfa4c2c4c10ca91c1638286550d1a1eca4c1c7ad0f261d024c0c3e70bdd25fe0b982fc92fb1ea437d46f18d1a1bc24bdc3e5083d1ba6374879d0d5925e639c86ee92ef1254316478d8f1a17724bac0c704d91a6e388868580be1a1434d497382fa0614036463184a218c41348971929e1e7a39cc68b0e7125be128826892d305cc4b4496d92ce0be24b5c79d0df925a617c862d12cf1bf44b2c79d0f35258e3d4876492c31e4c37f495f800e017c33b87970d2919ee00386798cf619e24aec68d0e09256e3ce873292b3127c257837e92af028c1364955800e0dbc33c87910e41254e255864292a30afc322494f8d0e1baa4a6c6130c55252e3ce86e88dcb1a4c3ca86e4929306040bd806c86f70dec00c4947865a101a4a2c22b05ed) (ReplayFast.packedGroup 6 0x15044904af385ae27c23c7c00d0f1d2bc616b8a2e91bf21b411788df15bb068442748df9202237c166880d0162059456e4ae78cca198445d892111d708bc55386058a66247a1fac3f511d618145734aef850221ea573cae70a82164c51388c28c0b23ac3024aed8502223a302c60515cf06845734aeb83522ba6068827695cf210c140883e95cb22d41408882952322e454846058c0a02e42a385330b26192c3218a27059a17942ef87cd116e1f3c44b8801116a23041a58251009610f44658a89117e1bbc3788a1d158603b445e80d108921092475c60511d62b942a081a110ad2b9605c85410a8e164c45588f90c960944025843d059a29540b2881495c702e4570c96f12961bf456fc2d705f11d46006875091d7181411780b90a8e2b7c44e8acb11d61ffc0b28a57145523ae16688ea95bf08bc05c88da95bb27744b74adb85ae25bc0b989c905f12ade55b842495b306844214ad78df6265432d4ad582e608bc2a38533113a22a42d08788959706844204ab98996035a555c2d905b61a0246dcaab12dd0fd61fa88db1572150443a4ac58df626545684ab9959609f44488ab905920b2c41f87fd044a2b1255cc64b0c8e15f42c5861d157d236e1fa8ab911b62b54140886095ab2ae4565c27d11b52b0e2d0833f0bee0f6c38e87470ede0d8c1b08417083614841dd8323099a034c51a48db91b6217255ccab9045e2b0c13e8aca95a716442bf8a9295a3186416b89e2959f08bc5544a9390d62a4a566c22f15972a9c564c53310e52b1e0b9816510212b0e42e822f15860b2c3fe8ac582ca02cc17f86ff0d5e151c51588829587192c323861b0c3a2b062c88abf910e005c00680150ee52af6117817314920bf21fac66107ea2aee448827d10e90fd61fa8ab990f6292e13e885e93831cf43554789878617043c587830f121a3452543f58cca0fd443e827d13812ade06d84d7083d2ad63ae8788933310ec059848907f125f616b899915650fd61fa853304fa25f2559c619154125f611788730be6168430c82d70cae25f45594a498e061d7437f87170d5e2922559c66305fa05cc558c27d10e10fd61178663111a05cc30c82d705fa1bec37f8703132a1abc38b875d15420fd4557c88f0a7a220a556c6551307260c20b4aab92961bf4554c2d705ed2a9e30c82d7154b0bdc4be8aa095470f141dc8a9a93c717d44f14aa18be6168432b4a9f8e2e1e0a44dc00d11352a7648a864b0afa162c46b861d0c8d293e161858d0c95235e00688d693cf245452789e69537131426589b6953301140b880f091bf293c46f4745801a1d1254bc3df07f12a56435864b0c8e15f42c5861d1527005c00a800d0ed52a4600b8015001a1dc2547c48509d12a3606180bd0ee923ae45088ea9517099c1464a89817209a2519c04b045e28ca475ca4f11d52a1e34e8360950b0efc4db4a71800e1b7c0ea4a4f8c8e192c30d861d0b2e0032525c7170eba0fd2524c17307e91d1600a80170e89285e2f4841e87eb10ec02583c314560d941fa84e893e3089417b48cb82ce122421d88cb0769279e323864b0c3618742cb88d691d7191c325861b0c3a165c44dc017002a226a473c04b14291d4600b80150ea1238e025843f1429237e323864b0c3618742cb878f802e1e3a46dc28710f9235e00b80150ee9234e1438838919f0c8c1ff48cb87861abc52548b387521a6c1a248818a7a204a432ca1b01e1211e02983c50d25209e15c805903e520162f284088fdb088c2b689b68fc31a143a947dd83ba1dec00b44cf84ca133c00a47d58c4611da083c623020e134c23b47d18842108c2fe834a8f7f142c2f747bb84ca098c1bc47b7820a188c52747a984a6095433d479d84c60aaa3cbc5e508151e562f6840c8f1f00543c74793862e103237cc1db03ba1be40364791857227c200cc7ed00311e163f287848efb1fd43be47758fe21dd23b9c7c70ee51dc63e787708ed71f0c3b5478f8fba234a3b1c7e10ec51d7e3f4875e8ea31edc3a847498f761d223a2c7bf0e891ca63ea87288f0f187450b437f8fb20dfa18cc03f06310d361d8834c86930ec41a4434b87620d2a37cc7d90df10d161d4834486870ea41a1434187520d021a2c31106890d0e188834286830c441a0437f8fa20dfa00bc01706fd0036006837e802b00541bf401991c600623c2c8db00311df647580188eeb239c00c4773910200623b8c8b300311dae43280188ec7235c00c475f91be00623a8c80500311d2641380188e8b211c00c47299196006237cc8cf00310de61bc801886330c6400c431b863600621b9c37300310c5e18b8018863b0c7400c46838df21a0a365c6f90d951afe37c86be8d531be4354436f8ea20dba003c751000d19f63be867c8d9f1e4436746a58f221a92387c7910e1d1c963cb89e68cef1e5c33b47078f2e1dd2348c7970d21017e3ca805e8d6f1e5435b46db8e0e1b6a38bc7930e2d17763ce85dc8d2f1e7434b43958ebe0e52349c75f0d251c6e3af87448e331d7c38d420d8f0e083203ec78700f91b8e3c387848d3f1e1c3b5469d8f0e1c622adc7a90ab5118e3d484628bbb1e3c2ee455b8ee2156a34bc7730ab513463b184d088c71d2423143958e520e521b7c72506dd0836371820c80fb1a7403e46938d3e01f202fc69300bd1a0634b805e800f1a04003467d8cfa001a341c683000d)) (q (ReplayFast.packedGroup 6 0x217c2a38533113a22a4306804b114e08bc44f88990f922b0c4ae86f10e460bdc58ecb1d15112b0e2f985a1087a227c3e48ac316a211244524b7d8aba2dee4d085bc8b3f0cfc21e804b0e3a1d1c3b7836106c629bc292852106460c841e380d301aa06ac2cf4b518f161ecc2e08655076e2d425bcc6af0eb12b5656a88a296ef09f443d4b758a8e22725b9c5f5098e19522ddc62b134216ea5b8c43907fe267c19089b696df2bf44b889d88d7f0a640488557852e0a642ab80fb0d7e1c9a5b6c0b302ca28aa5aec3dd08fe2d743164b6b8ae6089c51f49bd937a13825b4c7fd01861dca5b3c0d907da276a4e8c43113a10ea61d383a9161a2a7c1b14b65887a0c44189830f10c61ccc5124b638d3a1cda4c3c22f130d2d862188a7488bf0f0c314879f0f421e8c38b86e30eba28542e185bb09c2088411885a108bd2d7e433853d10e5291e21d8a4692d3121c4b44b5d8f3e1cd41fb4b5b87be0fea5a9c72316a52d660518b0e828b04dc0a284e296af04dc0764b558bae14925a9c21f136e057416d82f8843f087c16c82f696a3130427b4b4f8d2a067433b47778aee0dbc3bb45a98b52195a391c22d02de0bfa24cc72309312d3609e8298969712445a4c5710c512d1e0148324968b28ac07883ff00820c925a1c84b0f7a21144db4b418456206a59fc04701e12cf639e841a967705bc3404b3995d603ba59bc50d0a352cd62a1833a966706440e34b318362071a575caeb038d28e651c83ca8efb246400b800d002a1df2597c4c10cb12cb60b982f8965708bc17b478f92021e3a594c61b0c3a2c92593c04502c603c2592c5850b22244400b800d002a0062591c58510ad2c8630d861d15252c7e3d48720963b094c12a81a50cf62aaa58dc045163305bc0784b1782d613a258ac16d05f1126e3a5849a8b3f19dc33d86950b3e1c82589c47b09c52c4601a803301dd2c3e136825905212c361d383ad0b812c2e1c2838307fd2c2618d831d0bdd2c1e1d383ab09cd1d2e1fc838b07f5126e33f874b09352bfe57f83d6960b0c4c18783fa85ab057416a82f89607164c3244b018c3204e446d80ea95ff0f7422e83f895fb02e44b74af987b60f7c500ca0101ad236e30c814511b504ee02f86950e1219dc1ef83f907f60e2c1924139827204ec32c4af7875a0eac32a4adb86260c541244aa98c32132c46d49e98c320b742d2865683cf27a428d405180a220ec0f3883887eb20b41fa41e783ce207a527c7af0d3e14820f3c82103ce22ce13e881c8e9310ac1fd83ff07b620c422484891065117e26588b283cf20bc0f38541106d0fd60068017002a1d220f3c0b90502208c0f388250f7220ac527882907ea20cc30484f9098210f405c896f12961bf437787390dce265437982510c320b5c57082f70cb2196c14c815d02de088c2e686eb0b3a117c34a83fb06421c92527c0b90502208c4b786e7132a14f441a8a4985ae2aca0f3c66315b620ca028c0511286079c2efc54112810fd605c8ada83cf225413e892510f202e4457830703ce231a183c281112901461fa88ad00a2177c49f830710ee094449180b9149e2a74134894b0dfa292446282d7044a28bc42c82cd102d293e2ef830710ee094449180b904d2252c37e8a4915522312524c93f149e11622efc92310ee02e42ef81e71189287e26088df8b4217cc32a45df90ee18d418385df0c950c1e491887701720c1c49f86690cce231456d8934860f21dc49180b903ce2314183863585861162183c92310ee02e40f388c5122a237c2f1861b0c3a18d446b81a10a3621641ce830703f916de27385b70cb5267e1ee847b07f1237e2ef864891b70b7c32c45df90ee164c22cc1a110b1079e11788da80a3248c02881e7127e2a7415f82c90596231442c8817044a059405982ff0dfe1abc515854311f50cae2c2864283cf22b449181e7124622b4028832b0c36245430e88d70b22192a195c64703cf0afc1658817118a08bc0b280b311be231411782ff0dfe1abc515810b8a6a23ea028c89300a209e446240558b42267a028c893115a248c0f3893f0cce24d416b805110b22bcc37d86fd0dfe1c0c4ca86c10d5e1d74568892d00aa205c165810b0bca187430087f10a62150c1a58459156d042e2c2864880ab10ec0b980b309120ed45168a990232047427480f501ee01541e680d70d521cba028c43b02e62454164858d0c92186c30e88d70216205c0598489145e1bf438186c112b61d7408e83ff09d2014418f83b70745042e16486490c36245430e88d70bbe096402e8133025e2a3405e8a1f02161b640a6819704ed079e0f3889280cf17d4496406380ce018c1264219933a16f20f3c22f0b660bcc12c88ad1246079c42c8af30dfe1abc10c82cb102e05940598a2b15f223ea10cc22f15ee1bfc38b86d70d5e16cc12c8915124609b40518afb149219242f1861d0a36235c553831f065624ec47d804b087a0d840e380ed067a06a406882770a5e08642d74a498e021b8c11789150ad618d42c885150b8617bc46b83b707d611b457c892311f6115452484f712692bee30d857f0c912be629a88de95ef17fc46f4ae7845e2a9a46fcaa71275079e48a82c90b2609b432485e30c36187428d88d700620e740fd81fd041e079c126801300c6042c09780cc87eb0fd4451888904fa2b9c46f82811175237e45188df15eb) (q (ReplayFast.packedGroup 6 0x30462d0876c981f0fb406c8428981b0f142734c0b8572040c0984c09898e278c2e98416980f0b3442140df8ae6157204dc09b01bd30162f982d90b56195a44dc16d0912226a601c0b3092a27d2600c61f04b60adc1534bff88f2191a5fec25f04c21dc25fdc409080e030418b489b9136138a451c8a30e612fe62d0891e87fb0c4c18783fc915b0adc15f88ad05ae23120a5c17317e1037e0a580de86cf0d9c2974bf7816a010c07849ad888226b2556c49516c1202e24789a68ea3202c3a8476d867e17d421984c70eda17442eb8aac97eb24542bf859111ad2fce48a858b0afa235a5f8c04b087e03c251bc61f0c461df210bc213042e06621d0c3a1146d0fbe1f7809708ed2fbe00a800d01952fb60d0881e97d70b1c4ba489d8e42120e241889c840b081427484e300f6051c3404be98d9e1a02055c0ab04d12f9e25d858b0c912f9628f88ac97c7090c5104b5596aa105a5f0c19f177d2f7e1f2844508112f76307856f0c552f560b982fe9773121c21d8a6496a7169c4db47ed846615c43f640dd82a20372525c26917ba18b251ec4ad128d27ae0b989e301de1a343d949bb8cb226ec27149a187ca11142fc8b8713462eb40a88409115f119426b48ab818e26c2454c0ed114b02a405b867684332a842d082188a3f147c43d48a3932a2dca36ec61114da1b74316489f88fa2276308862c913318b4315839108fa1c823e5c60d0c5226844f547c9845a05d417f46dd92ca1cfa261c4c9098626da28fc51f1495167e1138a3c8a3f2f542cf88af0502225c30687cb114617ec3e48899113e1504455851f0a8e08bc453889d089e012c29988a90b422df42b8856d0e0a22941f286dd0da61b9c37d8b33043e0bdc39181a505b62efa382c5f30b4208bc21b833f17462a7c5dc8b53084e1c125eec0a308f210225dfc6950d0219dc410c7a9014e09a228fc281112e0a0c410822f02e6147c17f4a3d947a18ca5ddc48714cb02e453287a50f3e1bc439a8a4094cb02e44f9862d1512174c5324ac388f21bda3e5c0b90b3e22bc1408897050620841f987c91132227c2a08547115622740ce81a5177e28ac3e581570e761cd456186f10f3e11e45dd4bbf8d5a1abc4b286ff177d1f2e025843d0b3e22bc1f987c9113228ac076815702ba2b0c57c847907f11b764ca88a90be6167c457860d0b4219543e586dc97b725745a94ba387c213342fa85a117452f6616c82db136d2f5e0ce867a97ab0a0c4104bd18ada2f425e9c2230fda26dc5e8c60f0c552f3e2d2859d136d269e4d3862c979b26545354bcb85f2286c077479b8f3618b25e4c3c313d52f1e196840a978b11e44a34bc387fe2d8e5b183649137226c3ab4bc1950609a25dfc60d177b15743168b4b0ada11fc5a94bbb93e62a2254fc049078e2edc54f85c09773168416c81ad1542264e4c98526976f0cfc1b141398c521e6c27040e58f321e944ca895d0de21c8c10f81a5033a039413485cf0f521a04555813905f1039605380e50cf62aac17c451f8e021b8c37f87170dae1524410822f0a3d2ed624786f6976716845be4bb184be17fc0dc8276975f0f0c2734bad884a107c0a8809501b92eae4e48b2c97532a842e88520936726cc3b049a5934a138a2dfc2fd171216fa5cac61517292e9e1ed8416974b0b6411182fc97370f942034b958c2e26da5c9c5d70a412dd6251840895df185c32a47cb8f96151c1a54a8587922a122cfc59f16e9294e05886b49353294c07547658eca1702450c9a905f9167e2cf88a095970f0c2e049c9939209a250ac61d0946191a44dc95b07f1167e5778897045e167c4538173172a2bbc44b859f114e05cc11782ff0dfe1b5c38b851f8a8e14cc44e88a9078610fc02585c1038e147c50a47658eca14823b6c5210eda1da438d87ad082e174c5b948418c361912361c4450d85167e577859e8fff2724544459f9136225c33187cb0c12180c2c28b9b1726164c29985470a3215244558641108222a41a5889d10422814452859f0f4e228a2cfc7c91132227c0d0885f05961ffc2cf8b6c92b30924373489b9136228c56588a190420a0c43d489b8cc622844ac84ab1136190a565cacb16eb15044554acb912e2dd43318b9b14ae1ffc16582cd1596217a52bc22f02ca295a5d0c43f17412e8e19f8aac9707012c5c14ba182e608bc02583c301e21ac435786e30dfe1d642e082fd0ca6139a44dc8a10c3a186c5c98a2311352e7e0b380ea94af295c5b64b9d8dfe0bd25cdc8a11736187430d8b93113612bc3254b9b8c8e191424f8b92973312ac3318646946710fc5194b978d3a1d6a5cacb8905fd2e4e450857f0b22226a5c8c0d1171f13043e84b8d8bda1022317c62f134216fa5c5c16105f125e64bc826894bb05cc52e4b898dc61c025c3c5f9088a25ea1a0c70d06812e1605a82ff003a21925c1c6af01e12d3e1088b4e94fb098c53e4b8184ca040c1534b4f832e0792537c28311290d5637d86ff0e02258c35786e30a4203c41aa85c08cbb252c4ad865c946b06945a7459f8d5a256c355873d0d1a10f405985f707b60cfc5b089d10e9629bc240832301a628d42cf4b7f8b42148209fc119023a04fc02b86910d292dde1a0870f0e411a6e2918521035a1a6c1a040af808202bc0784b5184be098418b495f81aa034c4af4ad58bd2102a4d5c9ab0c652b0e4518ad516ee) (ReplayFast.packedGroup 6 0x8ac26f4187867e105a032c88700ca316441641278ae218ca032c06512290496061805b026101ae2b884970c6501a65f481b080cb221c1b88125037e24442d987d9076201ac03480650766049c60781871212198c3368919117209341178533121a16845538b7d17ca15ac2b9884d05721be20c3c187024e0ec41d98b87120210ec26c812518a621ac05c8371122216cc1ba82f3045e05cc5d0867115c623bc5f2844b057a187c2108ab701a20f64516853d0d5a1ac4486895b0dc616846258a50824f241444e81268c53174c46f445382e60e9611789b3175d049e3148125122223343eb83a51212198c336891911721834117812708a6113c4778901092214cc48685a10e0a0ebe2b68b7c824f04944848663123219b445c8911045e11e446687d7074a0ebc1d984f702ae0bfc37e896517a215741c88533024e2432314cc5310d60dc40928911119a1f5c1d283af07662d7444e89090cc619b448c88b90c1a18a411789ab01ca29940ab8901089e31325aecb5d113a24225aec533121a049448888cd0fae0e94331866d123222e4306856d0ae2049e3828126913b24442998547121a3044477437186e231521bbc9fd0e410dc65ed894f18a621ac0d289110a662434117837106ea0ddc3a88b5d123223343eb83a50b422df42b68571130e02c437e826912ca1ea444e4bdb92220dc41ba83770ea21bfc4c34b5d98ca049433288b906e20dd41bb87510cc624240b68911045e0bfc38086e30df6265446687d707620ecc2d08aa70b7a17045f2856b0c3e2d7442682bb0c9212f45c3890514062dcc16c82db0c2a185c5424b5d98a6317a27ec5a1044e137e2b98b7c824b221c0928c5686b3226405389fc824b221c0928187850222e2092cc65024a244411785a1034221342f9899b12320dc45538be5146e061a092c2d717ca049448c8371146e068442681878576272a092cc650be624442d0822f119a1f5c1d28b7d0ae215b409285c10f1631a45ed4125922204941e381278a8e23ba092c911045e31941ac85a116fa15cc426856d0ae215ac30682db05b217cc03281bf0b6601ac179824d119a1f5c1d28069075e0ecc4db84df0caa13142138909120a112427e84f5030e049c09281fc89bf1f5c1d28911045e23343d986f10db62ccc0d28bbe86b324442d08b7d0ada15c430682db05b217cc46687d7074a0ebc1d98c67136e1a143978c690b820d6446f87b30f5625744b282ff0c5a055c26f847909f624221acc8cd0fae0ec41d984c5084e0f2c482835706b22e1c5ae890098d318343bf8781132a259432a845d0c59319e038807505fe2e265c485c098cb14cc48649119222150448a4c638b4e1dda37cc1f503fa016c37c4a17942e14ba630c02d03f909d613a852e98bf06844354c5d8c0225ea62dc229136d3166141891498ab315445c4c5784fa21aa62ac281110d314e13e8886989711e425c8c3712011eee33184b30c8d033e25d85910c91002e0058013019d085e15c801100161eec0ee82171895266e306899b165531462fa886e8fbb1bec17b42178022002c3dd82b900ba085c3ee4c4f837e0a3a626c4ad09ed312e3ce81fa989321d4117881c988b0ae4008800b0f7631143ee8a7d0bc6288e2ca8a22988f20cc1178932988b077415c821703f6004400587bb0f39310630689e28f3b1604620421783ba004400587bb0572098c02e8059002e0b94289879d0c4205343c8821705e1310e2638a9e9883165400b4c3b906620a44188c3b106930fe19484b7080d30f6322839f0c8d27164e2826c949b172c31540498092293261dcc11106d27ce4a5896513e609a24f2c2cd0b26187432447bb8572041431187bb13c930e62288946986f02e41fc4a9781522a5a61ac23104422a6a560c61f15f62b043244c3381ae2f5a618c1a70f51078e0f1879c8b17162c55f4c2f820a04ba616c659041619525ebc171008a03ba59ac51b07362cd23cec6210f392f4e3118105054d1dee2af877a979b0a1c4494b778c8a2f9c253857d157d2dc62be864485530aa457cc6a701ad2a7e5968bcd0df527f60d28bd68fab04143ea49ad84622a7a387c31116ed0fde1898af886a30f944d64343890e18343168799132a2dcc216873d07b617d426384170f3e1cd41fb87a30eba0d444f1820b13fa050c1d6803509c6138403c86810e1e0d0c1c1805f0e5616841e64a8195ee2a02582c23317a504ee582813a87fb0ff45b84205960e0812551c3ab154530262fa8c08979f0eb45e74a85874e2a12261c3ab0985257e01a895e80ab17cc02a44278756109a54dc3ab15352dde1d58b76982717a46094ba38c2e2e8a57cc03515f12f8e0df8050956f180455b484782d6211a3eec2630fb90a7612b829c8b1f163c5f14b5d8c222d7253fc58114fd041e1f68106981f18046074c2b8afe2c92591c59316451d16426874491af245446b4a378c4228da1a6c03f06990d2e01f834a853b184c0e6829c9853065c01e49d58cc22752613c1e1055530962c1864486b70f0c1ad4c23943603aa610c9710c6526a621b89a8983f219c608886e983b248c1f2892c9727054c23684d688370cfc39e89631726106a60dc2610ee930662c981fc982f03143ba4a5194a216f25bbc4c7098a2dda60ac61b0afe19121a4c03f069104e626381389827101c2048031012a0c725b1cb6307ed)))) (q (q (ReplayFast.packedGroup 6 0x25ba22fc3c3087e012c2fa85cb08be16ec2ae8a3f091611f4326864f0b3a16943cc87a3046226dc4ca875d02be16da35ac443128d17362fa8137125a002c1f985f30b9e17c44a185cd095620b449a80b104d21bbc50e86b511f6110c361467d8c36187446b45cd826e002c07288c508b20b0c2c98b0315f6187446b833303cd0e9e2f98137127614242fa800b07e6307444985f104ba17bc310862311ae14245118458826f03942f981370be60e9a2bbc6f112ca292a1d3c281061714cc447400b8be6002c18583a715d915360d0885489cb0a0444443a78a66002a1d0c28111190c2e00580e50be604da158c3eb0fa904de29988c0801711640058923026e250c2f9893b01ca231416185090b26146c29a81fd005e0e8419d400b924604dc4a180e5118a002c49a84590cd60b0c03fc9e7095e127c46b861b1849002e4918137128617cc49d80e5118a06fc2e6843b0016068442c8247127e01fc28485930a3614d418f88fb00960f0c5b1407f92860b0c23c80510616279a005c923026e250c44980e5118a0ac4171800b14f21162005c89301ca23144918137128602e42f982670b9a002c40b89990e761a3435a88868017019417182b104ba187c152820f141a1edc5c0810111ae12ec1d381e50022002c182806d00fe04ca1d3c065042e1dd400482388713024407d89cf01ad04de2f988870be6173c544894f0f3e1bdc23f855d0722172c10a85cd01721bbc39c8a470e3228742fa80e5009610f451580ed026e24ec47289130a6224fc5e887270e4a1b2c3868177068a01e41b140e5837e099c17980e50525070e2e7826901461022072c0650712070c2fa85f30b9e17c41d3834f009613941f9853312161f9c494888f12620d2c22483e5140a268c068803b01b203943eb867d173609a4374803106660c5c4a7816f02ba2d4428680170dfe1e7c2f785510c42087c2ae86f717ca1a141c88acf15e61de42bb40e58be6070c29989310fce237448584e5074e012c1c485cb0b9e11e4256862d102603940b28a5e89cb14cc2f9890b11ba1f9c48f84e50a8224e21d3c1c30bea17cc299890b11ba1f9c494893111ee0e9c48f84e50df10e9e22483e50a9a24e41d38a3d102513961c485cb0b9e2a244a786ff0f3e2ef21c4c5f30dd60e240e185f309ca14cc49886630a8224e41d381a11026215416685930c951f5e05180b90cf9139617981bf04ce0a4a1c4c5f307121394375c86b1285139623c84ab09661392345c43d11f513962f984e51276248c40b80b9074e1bac49f843d0a7623ea272c4e50d160e9c44088068d171a2c47b86f98a9a24e2345c5390a7a23e2272c533123e02e421e86ea874f173c05889c9130d0e260e189350be6075e2998930838717d42f985f109b2070c215843f08761b0c30281d7038610ec21f842b09b217d42f986f908f20e2427283a707ca24bc25c880e89cb0df425187d6874f233445c84b9125e24f444e88fc871305cc2e780b11756194413482d903420694377894f143a1a2c3ae86ff023a139417f872307120e9c0e2813f006a03a245cc8cd1026203c403889d868e2ada37cc5f10be617d426c81c3085610fc21d81d70d8605cc37c84091872028c44188f711fa2b845f2825d0c3e216e28485ee8df317c42f985f509b2070c215843f08761b0c1f2853312511b0e49d892d1126307449188fb13b60d1c37c803b12f62adc23784650bde101c1b6c40900622d420ebc1c3087610fc21585f50b96075c48988e50fde307449188fb01ca2f1437b41d7838610ec21f85f50be6172c299890b11ba1f9c494891f11ee03941f286f708f230e20e1c1730bea17cc2e781c303ae0db442d82ff0dfa252c13480a30d85216e1b681730be624ec35e853511f6114c1e186510c9a19c236fcb2310b616244a0436d83ae070c2fa85f3045e07141b680a30d7a1b0e299867c8d7b24ec353c531127d19f64948bdf123d0db60b985cf14a9075e2e781d7038a29720ebc5cf0ffe2f520e1c1730b9a11e40eb81c3017230dc39d873512ba1a343ac80f109c6071444e41d782e6173c05881d6838705cc23c820d033a06940e1822f02e611e445c820d105a17d42f985cf05fe09a437f87030146029c357875d0d862c4458384e909c61a0c1df84c510d6181439385510e2108362e589a70c5a19444b641c388f205cc2e781c303af295413481c51171070e0d2819d0d7a05cc2fa80a3014e1b0c0e18b2d05fe0b6c32881c509c61d843468b11140203ba0e1c19d034a06842fa86fd0dfe1c04381894b0d5e1d745888b0709d2138c33a80070cfa194432684cb0e561b7c35380d717ae03bc5df804b038607141e6820d06da075a35ec1730bea172c2e78ae105ae2b7c05180a70df61bfc38186c30de61abc3ae82991622138c230867d09961af407d4901964612e432288ef8cc22052466c895111212e43fe48b98dde253c3ae86ff09c6227632882fc910f042c49d486b8a6624f2426cb03109d20b649188170972250a1c2c4e3070a139a3ecc61f0c911b0e47288d51006234436188e88faf249440c84b7094a1df2388c4b9094612d43a845798af216f2382c723043e0b6c0d2819d177d1be628885e9068e110c4ed897b156e00ec2328c128ce32e2417e435b867e0d6a26fc17504660bfa1d9c3c9162d0ec6341871086eb0f0c24387ca86e3) (q (ReplayFast.packedGroup 6 0x223c63fc891111630444414bd789962f5a636c0ad18d92d6e0568b5a87570eb41d5865a97df0af45f7489b898e10b444d4b558f621ebc38d869f16a922be2fc8bdf08160cb41a58b87084a05444574b5588660cfc5aa45cd8b9a0ae42f685e507ce0fa418d82a5066a0784006414d854a05341554c7d962a1fea0b6c16d091e25b2314c5a10c5131ee5e78b950cad2ad632d86590c2e2f3a0a6c14d021128c6117843915962ad45184b218b4208bc26384cb05fa19c437d83c307920efc4b189950d3617445a64ad7845e168456b82fc8afb191c61e8645094e15f43c74a9596422a5263cc8730a7221d263bc2cb059a20f263ac66117ce191c32284a70afa2a4a639c2650206309c00a4c718c3e0af458184a70976016c362800c98df068441f4b778cc22ddc3234c6d87be299a4cbc4c7132d2e4e30c8be493b71a644ed89ff0bda2e4a03ac07509d1228611788a1175d31ae2a0893290171834405496d92da1bda633c19715f61794632c61d0f6e103262fc6610c8931663068b4b179d2c8e1328b22964312ec5904bef820a2fba62bc25b132101ee2c989ce80ef01dc03d4c5585ae21ea591c3ed1645314e21689228c53258c4ca85230ba2237a20cc6290831243615e86470c8a1dec48646cb900a1b2a60bcc1710e530b6616885498a3003419d4c4b892a05a43d286f694d329a42934997885a265a622c92915ce24aa61fc813102a30444034c3993e61eaa481c6f112ba240c4074c2d90a2212460888568287050c20c43f188e60fc2614cbb5184b1e940b4c95d0de205a2481c9030fbe23540b44b9397260a9a0b4c15b015727f412a80aa82b7087c0ad82f902d20bfa60fc48f13e5306e4b7889680f701ec273403d84ba00f2589c4c51625116622c8838982f307c43a4529840614a23c9c31b0f252d3632b8c050b4e2a6a2c6c495169908ee166866113aa163430d861d0c9612ec3c241758b1208ec0fe41618c1a131c37b89a70dba1e8c0b081750eba26dc1dc84e0939f187c4e74a419296256c5204211842230a22c2c311062623542638416832f192432385850ce500f60cb803c982700d401c841c981b08a417f419784ee065c1524bef894e04b201ec277054a084401e480b898e05b44054a75891202ec53a416b82d630320b4c22d1555056e0ad81690d012fa615d8b02870b138c1c2847b0e492e2e16d8b8a974f131c5d34a35845a28d25edc6470c9216343394bd782c2138a2d6cc2d0b5a19525e2c2d7158a2c525dec60d1015226e1ed889a97130aec22c4b4d8176183410a85db13e91e262f283eb17e6192235fcb4d0d7d19460b985cb0876121c4b48651134d193e0b9800b103a21d46248abd0c9e1e2248dc5f512352d8e06080c916112d760058c509647040c050489b8176226a58bc2c313952bb6018851a94bf14442974a5d8b22005a267c37f099d2206130888094a3028c4fa4a4b8672146a523c5f5125528fe2f9893c8b0f17d4497457b8b0e15ec46b4a3d921a205a4eec5950b02235a4e7c2bb0c89272625488d69367146c2ca858111ae12743d349af8f7e1eda315cb7b0c5526ae2f9888e933317d4445497b8de627e229fc4af0a7d25ce16b8be4929305b457049198be617d4494491582ba2efa488c0bf182d0e2625384bb157d04f609e8388921b129c25d88d69213165c46b49058afe146a473c4a511ad23361c887768ec716443b148b9857a0a9a44ec3e5088630fa440c3ed0bdd1f5e22087b717351d8e0068015002e1d8a1b6c4ab07ca11042f7836d17351e1600a800d002e1e123dbc33906660dfc00a8017062d1e7628685ee866b12dc19a47918c8e30f425188d68ef3097c60d470d896e0ccc206403f807600fc21246f9894e1e3a375c22b17a90e861d088be8dd323dc21b8928880317a4200851a8d97103c35ac5190c85037606e841e8d4f069c5f0464d8ace066210bc3e50d69019603282168be301943ce45cd80ca31122dcc06517dd0036032800c802b019400a423980ca08e200bc065002d0bae03282ea8477019411d423d80ca08f22dbc0650f210b9603282e480db019403643b180ca25221a2c3b106890cd60628335081d14fe0328469002a00341bf8b08899f019453c84cf001a2c22296c0b9145904de28483330bde188431188d6801704dc00588390be6117e29b893a874f0af44d74359880e00c420442e9894612d446b41c38456277454441378be6002c09b888f0a7e207a09bc5f3001614cc141883481cb11bc2f74069911e0a04460400b8be604dc49d86a700d211e41d38be50b9a17cc09b893b0fde239400585f513b21e943cf86f10e2e25bc05a80b1014e067440b85350cee12b447d870d126a10fc1a288e680d304dc2f9893b0d4e019409b800b0bea0fcc60e83a717ca17344968359126a11040e1894f0f3e1bb434486ef0e321b9c4ca840901462e6c1998339063e1ad447d804b0be624ec284889301ca23143f789130b96173c2f8862b0ae6216422f833d007e14b41af8b5100d2055c4b986e905d22ba222fc4411346281401d80d911ae2d443ba81b90e3d01a61db83c70b6a16e427b8b33038e130432d82df05ba01a21acc137001617d449683f3183a1ad447d804b074e2f942e685f3127614243f788e51226172c21f8531127e0f0c22f856b0ada146c18f83650e3a1c54378896506b2) (ReplayFast.packedGroup 6 0x1ce5ee8c5a800b03dc5c58005123a2494444860d11fe23443ed8073104308bc0d28bd514221bf42b6894b12ca226441089fc86a706843bb40f7971603dc1a98c6a8fcb25945ee857c8f0b183437d86fd132a25944f986570aba11fc2488c628df312544b646e58c1a1b9c4a789950dfe1e7c32b82f9043e1c8c2ae86f702ba1a541c8855308fe1c921a9cb8b000a03dc5dc85de8083010407840038006035a07bc005171603dc16d82d906a624dc44682830fc6236448388330d8b06740d286970aba1e944ae86f10e462efa34bc0b90ae215b42be86fd0e462efc4db894f08fe1e7c37b457d929627cc134847f163d0d4e5c5800501ee0b6c16c80b9177210ec47487f3122e22541a9828310750d4e0b9822f17aa2e1437e86ff033a252c357823b95322efa07bc0051716280449b8353133616840eb40059716001407b8af48403187c15e857c81ef001448e8b8b01ee080428f823b1292203211dc2cd0475080615d823a81ef001448e8b8b0402203407b89490a3d03de406891d02e6187c34b82d31112097415380f301ee07a403980b1130e1bf4360811908f2213234bc1730bda23fc46887db0a66247c26fcb2115ad08ee11d884e840300145c5820109be147a2f6c2f5105d137e48e817315be1bec4ca8a490c090806100800517160bd6141888884030014100861f190e2a2c12e850713de270c02c861f03d21b1437c884c8477222414181a1105d08060028889000a2e2c07bcadd00e70a0c41740059716001403984df126617b411d82bb10222b1c4538afd0c320b5c12886e7129e1bcc37f89f905320bd407a80f706a608043f188d9120e28d226fc5ed05760b3445382d709bd159657e82d7129e1bfc4a24073800a2e2c0398c6a8627191c61e856480e700145c5831305a60b5c446851f04ba187c15382a501e607242f684cf10222b1c039843d0a8e23d2039c5b30fc62364483813b0dfa01cc17f413b81721b044a58a41022a2a2423c8481092600842ea85d904a60954324867b0ad604ea2f6c88d10a60a0c0d088328b7f30c45444313800a2e2c26f8313114e2bf437389951566075a26fcac705f21bec37e899512962a242ea8aa103ad0c4e26f88530c3e321c189852d894e279226fc1a106a720cc141888c8627187c03287e50f0a31cc0c542058b0607840fa418b98e20dea0a4c4a7185d01ce1418c46800b2e2c05c843b02e62b8c28f861f14020b6c00282bb057a05240c586fd0d5a1d5c17f852d145a03c4583807315561a941a987fd0ff20684372418b887602e4520847909122054330832a82930b6416d8173087602e40a486fd0d5a1d5c26f86eb0a5a28b45838aab0ff21a941a94149887602e44a5895b14822a24189848904a61ed440487fd0ff21bac0d386ff177e1abc0a4400594020b6c1698b8b02e62b8c28f861f087602e4002818b0b7e290437e86ad0eae0bfc29682048b7f11e424488ef0c8d062e30f843b017217b40f481a103161ab451680d1151e187c2fd825d04ee0a945a782830ef6317c41b418b8c3e02e44a58a41151211e4127864911721dec0828b24800b280416d82d3171605cc571851f087602e4002818b0dfa1ab43ab8bd509be14b45168b07045e2aac35283530dca1ff21a9c89b09122ae20c5c61f087602e44a5895b14822a24189899f08f21224242824f0baa17642ed86490f6a20241528a250ad6072401487a902771a5c390400594020b6416d82d3171605cc571851f0c3e10ec05c8b8102761bf439f86ad0eae137c375852d145a03c45898b071556034435280050b7e062a09dc173087602e44a5895b148204ec5448313090a1bac37d86ff0e061cf4357875d0a5a28b41a980f08bdb187c2f68a8f96ee22422f6c61f04ba133c45c8857020a19845f38b710e89159623484bc800b0c440028ba701ad062e21d883f0bf6097413b82a505062d3c40d8551008a2d0c5428a8e829310ec646413b94020b4c5c5817315c6147c09d87c5099e1ef209dcb8b02e62b8c28f8a0105a6187c5c0813b00de0f242b28065190e133c3b9805b0d8a0e2455f8105117204bc2f6818b02921f5234bc59d0d2d15964ad861f017220fc2fd825d11720a94082856508f219243bd85910e8915960b9843b07f213a41ec87610bde1a342b28a2d169e2ba209dc17315c6147c169861f17020b6416d813b0b7f01942678c710ee5133e30f8c8700ca17ec12e8a7b11720414267413b92b6212c41f85bf087602e45d081a5027528060b9843b01720be45d586fb0dfa1bfc2ea85db04a609544ca895b0d5e278c32c8a25062614b451684cb00522802646ca990dcb0a0c3fb42358dca08d255ac485077e13a226dcbcf18f6136c55a45bf8506206a26dc22309b616fa645c4cb179d32265208756929302c44a44c878976165c3244b8b92462e2c49a8bb9128531b600e80b9008a012c09dc19d02752e2e49a892302e62b8c5f2861f171611e42448817057a065a5c5c935124610ec05c81730fde290437e86ad0eae2e2c59682ff040b28b42718205098e1a9455cc0d70ceb095463643538bb6094c12a8a25003e19dc33a86a30e120c941ab835309ce2e9c55c4c85899627da189c313061e2894468452d806a14b43ed4c838d7603f25adc0ad12f22d6a5d4c5a112c626545d449058a1624125bac3e716e930fe61f880e9903))) (q (ReplayFast.packedGroup 6 0xc54290418787b610bc0c3409788fe18b203ac33f0b422e8c2e085bd0a420e1c1e38503136d018e0b78694805b0bcc1f98005003621c4446827d1269006e17983f3000a00b443b82f307e60014016837705e60fcc002802d038a21e400d843b02e621a443187c100c61fec03a8c77057a068c0cd8b2d0a3e1bec37f87030c321bcc4ca86af0eba278c32b8aa91626025c5f881178a8e219a04bc43b0152229433c86a30536081c4614075805a0bcc1f98005038a21e400d80630ff605cc43488630f82083c43a8abd09be2d7a031c43b021a02cc2448c7d0d3a0d5a00dc85d00360a0c40e401b85ae217c16d82d9087605cc43488630f82006c15e82bb0ff620f405984890046068c112819b0a762a64075809112be00d200dc85d05ae217c12e861f05a605cc15380f313fe006c112854110ea018c3fd810515a6151c3ec84791239018e0b980b3091214ea00dc2d305ae217c30f885d04ba0a9c079843b02e621a43e0883d099e29f44ea87fb10ea02cc2448ba100361d843ab868d0d8e256c54c811707fe2aac1c7870b168d006e0598ba110ce122442e85fb05b60b6421d817310d21f044cb8ab509d221bc1e4844b15561a54453870b0d221dac23b801b0e760c941ff402d80c60f34031802d038a250c03a82cb0b16205a03ac2f307e607140168063128605cc3f781bf08762c3c051869d00ea11e423d8485012e2f8c0c48b2d0df61bfc38186f3132a1abc3ae8bf111ca073c5f2893f0c32213204bc02d00c60bcc0e28943037e2c3c0518075090a122423c843b0d3a05cc3f7861f0c8e19cc59686fb0dfe1c0c37989950d5e1d745f881cf102d01d621d869d06ae2cb2031c63704fa00b40e280970642147c03a806286430adc15a858b1031025e13e802d012e0c8428f807502e622143e2887f07122af426f8aae864310ec016825b04da028c34e809704fa2cb41ab848906420e2204bc27d038a2252031c5a5112900b616b8be5038a0d0c1e681c505a60bcc1a18943056e187c0168479032d00b612d82b704da028c60080f30c3e05cc179802d10b2089429d88170246065a016c25b056e09b460080970c3e06fc1f98bdb14fa1f842348775097a00b41cf8c3d00c6171c0fe49498eba2c1a1a1c2d705a6147c12d828904fa225415b8c0104da15044a487fd09120d0a4a4c25b056e09b41698c01020a048c5604343903e224411780a301e605cc29d87fc838b18344b482f307e600141a1887706860bcc1f9800510ba0b6c16c88690506071440e491d90ce28c42d08ac8805f00bc19d43438c1a0d0c4b448ef84f620e2461cc330d290d0e16d82d90686224c489827b038a20e21a1c60d051209f44b482d905b6221440f81c5887605cc24383430dee1e943cf895d0d1a1cd43918bd5152e071401a80ee855321643f08816806b00d41544041816e0102453c3ed01b2108a3f0c06515191e2661182fc8e6f09f4446472d8fc20f5a24dc49b148901d624480b305ae01d22d2c2cb0e59162e24480b300eb05cc21d8b1500ea0d5a1c4c7371122187430d858b0711136e13e881e864305cc21d80a30dfe1abc07587030eba2ad45898b110df626541ab82890c3e11e4324856b01a20eac0b9827d10fe207c26f84db157a223c06a88830642222a1abc7030eba05cc21d85a506ad1cde4488b770ff9018e2348a0b097a018c1cf81fc8e5b09f43fe469d82e62a6411686af173918de13e85a98512207a190c44b13b501d637f87030d5e1d7403a80f0809b0c3c00f822f179e0c8402643898ffa22441c486610c9516962658bd713761d5c4ad8a4486af10ec2748b130df61bf437f899512b61abc21d8b11075603c41ff8a4516160c3c1ab453b85fe25ac08c44778d1a1b1c0578057022d0d5e1ab884d0b490f3641c838584f6224a0e7c8fb11ca16cc1c284c1098e24b43c483cd0c922f6c5f98859027e11dc5f280f30c320a6c32b81cf040e2a6a1e6c8e50c162d3429d893a870b2c1c2738659079a18541c2872c8b4b0f34396872b0e4a017c30a85a886ef2074158c28310b904fe25382b0804702cc35686af0d82256c37f811d07fe0bfc17c821f0e46008c1c78225027d083e3308a9518e903de31b8be2800b001445f88bb087603dc5dd88c6841310ec05c899f152e0dda07bc00501ee16920c5c2090a4503de07b8005117e229c0c5889710fa0b7416f820f0506208a107c89704a222ec21d80b90f9a22dc10788011836059c52a86ef0e7231b2107c5b3117610ec05c820f08f223bc482831f07fe151c39b88b50d3a290a0c5c18b02e2200445d88bf11961f3e2a388b48317187c2d982d3057a2e040b887cf0342083c42188ef00ca062a07bc00501ee1696453823b8a82230a07bc005117e22ec2d988a701ee11e4244880102e2083e0d08c07041d03de21d80b90f9a22c445b8a410d5a1d5c3d580f70e761bc454485d504a627dc43e865709960a0c2d28823034a08ea107c627037e06844218b030b262bec4f2861f15222f8c36c8a21041e020c12648ef8976129c54848a7800a23121fec61f13c105c644d882281ef10ec4cf87cd116222dc1fc8b610ba622f432c86570bf2132c2d2859d01ee2a1445a84e902e20ff244dc28310f9213632b8c8b0cb103de1fc8b6107b2174c45e86591542112c2608a77118100165c580f7000a2bd201ec03b0079) (q (ReplayFast.packedGroup 6 0x250a00ec74b17290006028893f00a21fbc489800103a6239400e893b0a6e038a000c1d301c6014401684d911ca1fbc489800108bd0c8603287f117a60a945c081db03c21dd41d888d700b60c82154c22b1426037a0e9c0e300a20e1443b40e380a2038c4a141b18c2a185c2e9849a81c7038c028893f00a206c441c860d00a22cac4cd86fd075a16744a589650dee2d2c23f88e50fde074c39041b180a220e402888e50fde244c1ab40e380a2250c028893f00a220e4154860d064a08bc028802d09b20bcc43b893b102e142401982f70df61bf437f8701132a259438b86e30cae037c42c82c7161e1574546856b0b6a14d428d829111f60c7c2ff81b9087a2862019c60d064a244c3f7822f05ae0b6416d828901be1e944ae872305fe2aac367879f0e6a1e9436d857316d6038c0198b3303610aa6028894300a224fc02888390b421834028832506e22b9c144c87710b22f94125c2a914b501462a4805083870b2c3dd40f985120ac200ec60d003a2a841258afc812703ec35b86c8803b02e430685a115421ecc3d5895d12ca27cc17b801d05f1018e0ae806280a3150407c80930c4e00b41f984db103a070c28f8ae302ae059402841c381f200b404984db103a02e441b866306ee01ec3fb881b02ca08ac0e182ff0bb2151c4148533087a20d41aac5a106a9014602887f681f3151c07c447b91222b9c44743af90ae2b9c42a40f98126189c1d7847b11da23243e985410a6623e447b822f154e220c28f85fb01f111ee0168093075e1504025843d0172198c31383f30a6611ec28f825114aa055c0b2846300a312cc028447b86ee01ec23d84bd83421fe223dcb6d0d5e068437f898710ad0ebe016809308d6219c2a0853310ea31244398663154e295c1d7851e88d715044da86630a6611ac23d851f0896118c25987bb15f6192c30e8591185600540068017045e2a9c3af447b8c3e0ddc3228647187a15fc24f8c2b14ae1d42235c2cb056e147c2258463902a2b9c409444b96da286c57843fd8b2e2afa1efc2d318aa187c12d8c01054a191c3228c3d08d6157c55f43c18e320d821d7c7fb06ef12cc1fe40938a82024a0d1c2250346257434686db0e462ccc34a895f1151008e21e8022838f057459d40e796662cc2011c165092a008c5b640e38f4a1e7c3d086db0e6a1b8c0e380330b85024e2998092806700cc07380e316160dda116c10308f604b2049c09310761fcc4748917128224f411788950bf609f455388790a3e03e612e80f88447012c0e340f98b4208bc07c82f7137e1ffa07cc0b90b4208bc16982d905b6045c55581d30dda1b8c2de85c1070e2e5407c41d395062a2208bc16f0e46011437f86af0dae2bac07440f9845e168416c82db033a06940d08aab0d2a1c1c4fe87a9177e0f7c37386ed04921b8c2818578812700b426c860d01261ee4412882b106e20d42d084db103a02e40008aa10f661eac4ae86f112ca27cc17b82f915fa00765a5847f0446057400e40018b42183416b82d905b600041198aab0d0a1d4c07c87ed003a1574248879914ca265421883d711bd00763f682330d2a271c1158b050e4a1e643d285030ab61bc40e982531511000616d82d901721684306800106d612442b88a6513e618bc21887ab07821cb446f400185b602e408b816f05fe1bf437f8965089627cc3578bd100022e1400e847f0cfe10c457c80e8822f16843068aab01f20ebc5ec40f9817211fc31687a50f3e1bc439a8a8913da02f601487a8812702f43f5890f11c224e408b88750172024c37281a11512094c0d2878505f2087c39189148127183416c82db01f2124423f8093045a12f2049c0f908fe124416d82d90c1a024c231816f097b2aac5ec8503034a06744fe87a9177e0f7c4ac446381f211fc16d82d90172183401684d905fe1bec37e86ff034a06744ca894b0d5e2efc32a8a8916361ea4218874f07ad024e07c84910b4e194c04940f98172183431689f30f4a1bf437887231639024e16d82d905ae02e4625860d097a05bc5ec869508fe0f744e6862d0f321e9423186f101f2024c54444bd85fe1bf40d2857c822f09f444840bd8c1a02f408b87e71216237443980b906ae266c595859d0dfa06944b28b4b0af90d5e16c82db0d89045e05e8357045e2a9c08b851e890b175c2914377808a012c51c41178c1a08bc08b831595ee26745864117845e16845be85710c1a083c16d82d9068600b426c811706220c3c18a886303121d943b7876712ba19743918a38868700e4019803714d2071a08bc60d041e0b6c16c822f0b422df41a1822f0b422df4306820f05b20b6c1bb82d306e2121453d82b90ae215b425e86fd0e022594371862d0b8211fc5ec83c7022d12f62d08371045e2df4306820f05b20b6c24283770ae215b401684d905fe1c8c0ab8bd90d0a116c23f8c6907ba1cbc54985c1079612c402e843d14a204ca242c83d108a1ef44258342817b09f405e888e88f712842588c730c42005205ec60d0b420dc4192883f0ffa2b9c28f806514b602f45b44357911e08bc2d087c5110a21fc1ab885c88ef1acc075444b92ca2f442be438982ca1be21bbc60d064a08bc3fd87b51012200c1abc99b16fa0b6416d8343834a067434b4325930e259c4bb4321896204ca107c22f1549073e54e84af093e235c5f98840838b0eec21341898622) (ReplayFast.packedGroup 6 0x4263f8826502062e04155821303c20ec4178812f045a054c02e83ef11ad038e15e87f100b608140f981fd03b6165c1d8814911ad013625982bd0fe2187c2db804d03020164120812f053e209a05ec0510211015e00e80330c3e00c42d98057001617cc43b87fb10ba21cc15e87bb10e20a0c327853d10cd015e169801d006600b4028881711260af412e80ce809b0af412e8bd30c3e2e043f885b700ca0c8453c82410eea2424630401d81c602cc018801f0016014400e86fb0dfa26544a582690baa0f2c01880e3003e02cc00e86fd129609a412786c10016014448988e50fde0594019861f052a0b4c026885905760a9c079811908f22c0a026c2db015a02cc0b285bf0d762aac0298115023a120407e401d82ca0be40718031003a002c00fc2b110ed00760b28ba505fe01443f78913006221dc47281650066187c449825d05a608ac42c82bb054e03cc15281c9005a007c09d86ad0039007e15d861f14fa29e412e8431125a180429f8b02803b08cc55580b302ca00843d9873b05b61a143a986950d221a3c115802d09b2007407880eb003e2bfc01a86550cea0954240804c803f02cc1ed89d10e9602f400f805705cd042e15d809e81c7038c01886ff0d5e0424028800b0be620745b68b5e821300c4179829281c700c40b285b301c601440058c4905fd038e4c38838819b116443b409f82ca261c5a082fe8063027c44980310b51027e018827d11dd00c60188125006206fc1798051052100c613e80310be624ec04f80cd126a2af408540cd813e09f401888e50fe21fbc2f9893b00ce173c11780330c4e0fcc0668be501c612cc5f1815707620bf40ff86fb0dfe1bcc35786d7021221644fc8887039a012c0c68a2a82131fc41d881bb059609641368a8d0a2207640cc40e3806200cc13e80670be624ec04f80cd17ca205c225810a819b096411785b30c3e0adc071409f806209f42f9893b00ce096401985b307e60bcc16982d7115a2f9430f80cd0ce61694189403187d600b413e822f037e00cc31383f305e61fc401885ff013e2f9430c81090362205c16584b317c6055c1d882fd03761bec37f89950d5e196432b84c10b32079447d821996b228aa0f2c347088e285a0d8c27d07d600c404f810917ca18642ff802d145e112c37d88fb132a0d1c22386590cae13042cc8699083e17a4139852e82132f9430c85ff11ca1fc43f7802d045e00cc31383f3125a042440b84b317c6055c1d882fd03761bec4ca86570b3214241a4852e831b229436680e6821310c430c822f02ca28bc05987890df61bf437f80d5132a1b044ad86af13d2196432b8b27099a0eac5e783ff071e047204fc03104fa0fac0168259045e00cc2d9861f056e027c071c0cd01c60bb430f85ff021a059417e86ff0d5e2db447d8347088e2d9c502814d0212191432484af09da235c34c850f0ac609d2084c61f031a157c46b8597169e297c0f2409f80660adc30f80310bfe09f43f883eb005a09642d983f3013e0bbc176806d0212205c25983b10c9206342848bf518ae2fbc0a4846d151a020427b81b906ce1152084c22f02ca0bf437f86af16da042a04fc0330c3e00c42ff825907e6027a018c27d045e24ec0188aa717c900c613e893b07d600b4019861f056e06c419282ef0062038e40b84b30c922fd4269813e80630adc30f85a10fe20964086816501c62b5c3228649098212bc24f84f109be235c08481e306f62414018826c836300cc15b861f04fa24ec2d0891311ca1fc41f5802d09b208bc49684310b960bb41f6881709660ec4324856b043216f43c08bf512b62fbc05181b087db10c4117816501660bf43c48ad70df610542be43eb85ae2f9433f82d3005a09f401983f1019b0adc2ff825907e614240678c5704da0fb41f580cd17ea2bb21f8c67f0bfe00cc30f825907e60b4c04fcc0110b6027c1f8467f85ae2f9416985cb805a0c9613e825900660adc60080f3064914ee006801716110c96019861f045e24ec2d080cf102e059407180b30c9211e429d40e3845e15ac2de878b12ba261a067c61f09662f4c0678afb11ad00ce2d980e3001600cc125c5f310e614cc43b40338b66038c0198125912614cc4d5403384fa23bc2d980e30be609f449d89430b96173c1f9822f064a205c0198be505ae0aa417b88590df61bf416386f312ca0a644fc8a4d0c5a03cc0e4856b08f2142409285350a361b6419d403384fa16cc07185cb12860c9414a80330552092c42c4637876204ca249c0d9164500ce2d980e30b96250c192822f0be6002c14480330ae628421d5c48109260eaa0b0c43302c101ce10e807286db18041b64453887e114a317c42d14e905862fa816087570eac63d41b18c1a06c2314c43513d502f618780bc86430ae4190461788fa1b722d2c61f1219162e2f986288afb17cc5d444cf8bee2d5220dc5f7083508b615c822c839f199c0e743a7857a133a12ac25516b508061d3820082930af40a44205857608120c3c5f7030d15e630f88b8824b0b1c092455b8a1a288a26fc601114d0d2629a83488937251437d86fd132a252c13485d507972a8422f43ad8bfe24ea1c3c83906af068443b40ad815a074e12a826880eb017c39585a100ea16f42e08387079500ee01d80db00d902f605e826880431bc43638269022a00843d4401d8ba60072071c0510002))))) (q (q (q (ReplayFast.packedGroup 6 0x21cc02584c7067e1db417782ed0b4e0ee41d540198a9203e4133806105e600645f2828d0bf614cc010403382ca02c45704021889e150416b834b004220dc49c88f9121e23843f581a1075e04540b48463006e0bdc10d8033188a0f945028bdf007e0b9c3eb85f103be29fc09481f680670cfc019403784a20b5c005860d0df61bf437989951296259414c8a6b12de15744ec814108c2029c01b4033886e012c16b800b043e0be416a815700c627340198a6b0f661ec4378871b12de038420e4033886e094430684c1099a31341db83630e261c7437986f1053225bc05380fa8043094416b800b0c1a00cc0868021106a23743f38b2b0df61bf40ce81a50de626544a5829914d625bc0a08461014e19e2010c25105ae1834524803d0f661eac1f28576803303e4133806105e60a34299844f0bf6150412e834b004220dc47c890f11c21fac08a804b02c203f449584370106068400c4021869609742fd844f00420aa401984ad02c203f401e87e910aa019415c85b705ce01640c083e90266031418d403d8c1a083c550882b0f72209441488310f661eac21b895d12ca2e8c17c82f70aba05743f64033806620d448588dd0fce05a440940338c1a083c55087f70f6605945314021869609742fd8295089e136401084ad02c200f407e80330a9a20d207ec3e5140a1efc3eb403d85a60fac15c803c80670b6416d800b0b420dc440d8849108a1ef44258851045e038c09284370f1626b403a402185a60d2c2fd8021106a242c46e87e7102608bc0588987022e1bf4555894b0155008616c800b07e618342d080210df61bf44b18995129625940c48af711be157437b8bd10ae2117439084990d9e02c413485d904a6148c01980ab035d008616c82db0c1a056c41587b9104a20a43fb816501620bfc1198aab0d2a27340108831170e130446f87ab12ca27cc24184971609008605881650b4210dc5d187ed0aba1e643d2841b0042034c07e415b8b42002c306822f130e1c8c1a1831516fa200c2b8856d01c62f643d287b30dee117446f40f981f2056c5f28211103e14cc2a0847a8423056c5f2854104fa2074566887482b7018410882f3051a1504299881f112218340ad888f041e20fc16982b314b60324060877314fa156c3108623157d056e0ad888e842301842a0827d103a21d462485330c1a21cc10882d3041d0846433804b0f8609742fd844f0c1a0d2c439815b107a0c943fd8165130e1bec37f89950d5e1b5c46f8b39098210dc5c3886e82b716841b8406185e601840ad81b5801600120adc061045a014412080510ca22ac2030c06117ca08dc00580510bda002c02882d702b5018611b800b00a20bd40058051105e06d40308888836b002c028815b95ea002c028860d041e1812030c00b00a223c42a0806081c725743788704810f27f40538bc0810705940588a5501e206940ad406185a609742fd800b00a220bc17989210342213c071880d14f6019415c8bd30f1e1654258805d0db214cc51081db04220934043808304ee01841d18133012a06d2071c00b00a2234447f87db0a662fe407143ef80a222221f6c01d11210ac6158840887d70b4c16b832517c90f860538034877b0b6c16c8bbe80ef01dc11a43b18c1a2bdc48387b102e625221d6c72117b21ea433d8047014e29521d5c3c517b106c600580f114aa1aac2ed873d12c606c420b437385b2257c55587a91351006642b8815095a00621b3c00b18850d265b985ad0aa615721a3c60d041e0cfc0ce81a5086e012c00582f917961bec37e86ff01aa26544a589650e2e195c32c8c05177e15741b185a7099a0ef41a9415b8d5e1ea437f815a864b173419243379622270460940198572019419b85e507d2141c00c8009018a016c31b433788120d6405f8018864b0194173431386b22fea178c22f11c625844bf42ef94da11f434342ed89ce2e5c1b142e7895a26c4158c40706b202fc18b428382e62a7c5c88bca84eb235440588d8817b17cc05e8c4284e710fc21b892684ab09f4437424b88ba0f8420b42418ca2223211bc241046e17cc125853910e5092e13e853913550906116801d157508de028822d90da09f44444213923600745234205893a27220ffc61f17d107ae333832a82d3183400581690f4a1ecc2ae862d0906195c1c885530e4202ac4a786ff165627c43bb4137826e0d2a0f2c00b034e2f740f5872105ee1ea42ee86fc836b0cdc1b941b18ca6148208ac7eb11c2243c3068114831b101c28b85ee82c31794310862302a71edc20341498c46005a09dc9930cad04962d0860d12c61da43bf87ad0b7a170446f856d0ae20f1c213411588f212b43168c25102904262be86fa817b10cc05e40e3845e2df42b6857102d21e2c3d285c109060f1c5ec40bd85b20cfc3b680bd0b4e122c0b040bd867e1db430b85a717b201244b087c880af15cc31940398bf60eb201bc3910aad00ce01c80370a490076019800b00a2015c00e8be50fde244c57e8ae30c32159412886e702ca0574379899513f20a644f486570cb21184031859d0d7100ce01888770066014202bc01d12e501362ff81b504ed007600e800b0062092a019c5f31591007602b801d006200cc179802d00a221dc40b80b9017a013424d8858809b12cc15e87f10c3e019402681090eea016c0718241046e01b41d88101025d) (ReplayFast.packedGroup 6 0x2a43414023803220e4179802303020a4c12e801911f606ac3008077126a018459688590dfe296c35780a30295018600c88fb04ba06ac3008077126a10fc030804d82ca00644a189f10dfe1abc37e896511f6012c48987ef11ca02bc5e580f1011601320d5c01911f624b421b8267052a012c0d588590512296c0b280a310ca0be20d5c01911f624b421b806704ba012c4a1860d12261fbc47289f10df61bf437f89950dc225943578a6b0cae13340cd8061022708940b280af14b203c40698683034618cc24b81130e4e15640f641a38aea15bc39341818046097400c8839128623ec179892305260e2440b801d127e0a5430689130fde2394133828913e21bec37e86ff132a2594357855d0dee2f741c8847f0e4a06040318c0501f5060615a8957145503ee298893a8047006441c82f300460a4c16c82db05a6097400c88fb0096250c0a48859044a060449a8173087e2f5437f87030d5e1b5c3ae80fb0c022ce207dc8fb12261fbc472892d00ce131c07d8baf0d79060600c82d30292216412e805f102e0604300807787ca01dc10281378c421efa03bc44107ca2e6c09b80768293296c15980c9018229e43ba855b029229f20c0c225003223ec49684370096250c48987ef11ca059452c82ff01a61bf437f89650d5e02bc026c55d17ba120c2ba872703361a0a011c01905e60a4c00c88fb124610f44a182d304ba0a5441c804b0c1a244c3f788e505e6099c011881705120894026816f0346028c0c0892d0c0206ac0d787a517ba15742ba8bd8835f1a3436d8aeb01d906ae23f83dd13e9068e15a8b0e8303006449183db122623ec3f78943087a0b6416d804b0c1a239405189f508fe12445ec81a30f4a2f72026c2b510720bcc17f86ff0d5e0862010c601177a008426080d1085201341a5407580ea0382092c6bf190a035a03ac065096e017419a8074822b163c070c2b904ba29ec5e988d680eb1dd405f8c0a80c3205c02fc2b512e900fe02f872b079d006600c8a6f003200fc41d806100ea2f9444a861905ae23f40258937087e05cc3fa82f305f22f2c37d80d1132a09f443c800b000a196422283e5171d01d644a8533147e014449284450179018600c803f126e21ac49788fd1822177a01fc01914de006441d8895003200fc492844f0bf615044a0807517ca0974030812507ca281403b84a90efa28dc3df407782c203f2030c8fd0b0e0184497407595ce21aa030c5411282136413e887900c221ac117833f0afa1f72030c437128208bc02587f311d2245c16d82d90a6624f42d089ad1556018459981a513fa257c053841b0d5603b2030c6d30dae258c3c18074807f00742ef40198a920062013c60d02e6131c4d3847d09160cfc60880e10b4e01dc5b94021816211dc5da401980320184010802717ca0b5c08a818107ca17e401f888d02e62cb437f86af103e220c0a5804b0146102423c843f041a0a0a08ac115031304940ad403780660944005860d0df62b6c01b415b8bf60f9401f89a3170e2adc06c846508de2e6c1ac831716a21e7208ac04902b5009e013811502d32684092c533069504560138533022a22344cc8168822b01244cc83b105b60b6440f888310fe1f14445888d111e012c0b980fa804f009c29980bd8bf60f9401f825d069622bc4d18b87156e0254232862317360d642f7850d062d009e1f980490a66009c13e881d017a0492013c04907e6009c05e8114809309cc0d788f4804f24643068ab102e606bc1d8818904aa09f426389e310c6219c43987b30f62012c19f84cf0d1a1c643148361009206b40d58bf1004e257a0d7c273086a23ca0c4c2d905b62ac40b9891907620954263833704fa218c4338873009603ea010c019004201820c0c99905ae22340b4ca9f098e222a0adc2d702b60494459415b8a660b5c48c811502b62a7c263825482b70b5c08a8ab08277188c2f74021804204ec2228999111a310c2228021111504ee215844513320ec416d82d9103e220c43f87c511162234025817301f60c2a094c6230f6d03ee263833f05de0bb43b683b9078a2d4a010c4450856008407d81250a660452092c83306ce20c208ac00b0762183408a8367165a24a446a87df0df61bf44ca894b12ca195c04385a71131045600583b10c1a1f8c46c88f5124e24c4107833f068e04542d581ad027504560b7815d0096071c02f872b010e1bbc4a787190f3e0d841b1855d071a0f3a07dc42b088a0fcc29980bd85b20b6c00583b10c1a02f43dc8825105220cc4188c3b106a05cc26385b3067e269c30b848b01c2169c32a80778f661eac3d8895d12ca1d745ea8bdd00ed038639089b70e16011c1e284e70ec21d64346871717ee0c9c1ae40bd801603841d8860d01f605cc08a84c7066e269c245847d017a232447b80e30f4a1ecc2ae8b7311be169c1a940bd8c1a05cc26389a708fa122c0058337009602f4188830f0b0a2a1c3a140bd898e114c005860d01c602f43d287b30691045630688d50fbe20842a0892a81f7002c1d887e311b223d4493893101c6012c19f871d0e8e1dbc3d283610aba1bdc1c6824b0932154c07cc5030a41038600583b1021a09d4070880b176a20c448187a481c31f8c47a8833007b012c04140218a66111448c802104fa2ac4621886e804310ac222891907622ac40b9827d0f82218c433881d10de)) (q (ReplayFast.packedGroup 6 0x198c22784ab12a62b4c1f3818c80670144179882f10da0014331807b15b9008e616885280430b4c13e8c0100421f1c4c686630cc2181c4ff83ed0fa20f94444402184fa0adc1ef401f8bf60e9c12e861f09720af42bc8649054a026c3bd8b4f04ed006613e82b7103e220c44583df086e198c3308737112205cc26383a48003006400088928007096c02f40018032250c3f889130046000c00f8411011621dc0008923183a008440b803317ca00dc1288b2d126a110417389b10366097c28680a3033209a40e4897b0dcd00ce00c89430046000c04588770066216400089230042205c00f860104ba019403b8911126a124c59687750dfa0ce44b28ac314c100060058000806700644a1800300460aa4013c545127d008600c8943011621dc00f8601000600cc0b68be5126a097403b401f803224b447d80230a6e24ec19f843700ce000c0df89430c1a244c3f788e5003e022c43b83670042009c02082f905ee05740b780430f561ec43d789650e361a7c2ae86f70722092c24c8b050aaa154c294823480872a8460282348083183437d86fd132a259453586571542157437b84cd0b4e2332013c60d02ca02c417c86fb0dfa26544b289f30cae2a842ae8483092e318a010c367004201844ae86f105f20bdc0ae816f043a1a9a010c60d02ca02c417c86fb0dfa1bfc4ca894b12ca27cc3578a6b04d21574241849701d6104c2ec81e4803f250c000c5450001000e0118019128623ec48987ef11ca0b4c16b8be504ba009c2088601003e248c60e8077126a05cc21f827b10ee008440b800310b2019407089110e19000e21f817305b20b6c021804d0f4a157437b8bdd00820e4423e86a900e62e1452c8003075901360b9895d0d1a2f5407880ef04520f82021c2d905b6010c023868500821e943788be08083157437b847d0345007e16982d717ca244c3f788e5003a10f449f801f102e09ec43b8087087a2994248847f017201343568041008e2c62020c2d905b6018c555401f8b1a09ec00f40278032008c29b893b11f624b421b806705ae2f9412e82d905b60b4c0df894312261fbc47280411246022c43b8027126a030c42c80e9102e12b415c806501c224442ca805d0db20c84150813081d30cfc21b8165016203a452a85d9036103a60588165067e0b6416d8043008e0dcc129850504d21b9c4a789630dfe2dfc11a82fe81870cfc21b80c301d20184378810f02de069c0cf83bc821f1a3421b8bf7021d01863a387a50dee092c030410f85b2257434682ff01de08a40cf895e81d30cfc21b82d90086011c555819f12be0ef433d86e707c62cf2061c43702ca02c406180f114aa1abc12981a70dfe30341b940c38162059402180470153067c1b9408b84f6008a020c43705ae2f9416989430c1a244c3f788e507b60004601881704f621dc020808790b20ae408a404194ca124423f80b905b20b6c3068041009a1ab4078816f038e018e4db85bf12e22f72026c0b90cba0c8c3f2404185b20b6c0218047155626dc2df87a90a062562011c019128618343f889130fde239441c802317ca0b5c02080a90c020f9402688590116205c0878877001600dc1288b2b165a2b7c10f893f126a018c0e3844105ce271c043818f0dce14c43798995127627e432b85a703a9022e00c82d711f6012c51786fb0dfa1bfc4ca89650d5e1c5c0b283e50032250c47d87f102da157437b893508f211045cd8409063e028c07480d113461f4419e834b09820d7c298865b0b6a24fa026c041015200644a1802317ca23ec41c804d12262bcc01b8877102e031c37f86af0dfa259437d89950de60f9420882d7009618344728bdd0aba1bdc1c88479081210ac220893502e6052c44c847d1796022c3528124809b00640118be510722bcc37f86af0dfa259402080a90c020b5c47d804b02ca013421583e50032250c15486f7127e11e420480a301d214c4068834b134502a602083f30032250c0118be505ae23ec41c804b0c1a244c3f788e5125a019c21b80a910b2030c40b810f10ee00dc1288adf0e46087c0e380870dce253c37989950f3e27e4535865713b215742ac8391084d043e12c8bea818710dc16b804b0c1a244c3f788e502ca28bc5e586fb0dfa1bfc06986f3132a25943578a6b0cae02bc07884cd0c1a157437b83910aa6043c393829b0532065434140a985ae183457986fb0dfa1bfc4ca86e112ca1abc5688a6b0cae13340cd811300c3157437b8bdd07221262020c0191286008c5f282d71072183447d89130fde23941798923003a112c4b4893f102e24d4030841100822164054887700160602054c5890fe20b1c5878a8d0186143459a851b06760e741cb8a2102ea171c26a817b09f5010630682d712d2112c57986fb0dfa1bfc379899512ca1abc2ae86f717ba0e4423f87270e4a1d34020815d00c60f5c0e589f7052d010621e804b1796010409e829c80c300640118be5107223ec4a189230896205c00e893f087a0b5c02589130fde2394179892d00ce11540308859015221dc0c0c6e515f902a62c483db11f60b1c2988b0f1276028c546833f0a1a146c18f873307f5018600c89430c1a008c5f282d7107225a449a801d127e23ec48987ef11ca2bcc37d86fd0dfe26544b286af14d6157437b84c1099a068c23c819b0082055c27c85c509ed010621e8a2b0082) (q (ReplayFast.packedGroup 6 0x4003841100321fc400d81cf127e00744918c1d09561104189840715f6010c28687b706da134c3c3898d0fa1006e00c8001000e10443f8801b1246307425584410626010c286836d1125006e00c80010596205c15b8be511f60074225893f0a8a20e2003c01911f6244c4728001125a019c00f8be5000e21dc02489350036073c49f801d0082248c02388590956205c2c9807f0a5a2bec58188d70f6e010c02e84f30745012616b804c803700640038877003e2f940008067125a23ec48988e5003621641668817008f02c40b282510c320b5c21b8a2f0df61bfc37989950d5e0a5c32b8bf701e203ac1038193008e257a00dc0190036009c020c01b003e2f9400c822b154e117a018c923003a009a00dc019070e001e00f8be50032019c49680010c4e0bcc003893500362f144918817105a0b2c011c0c718cd001e00080190046073c49f8031124612ac00388590b262c0c4e281e7080a010a003c0190002008c0e7893f0062248c0038817018e0e141798b0e800f006400383cc8047006400082cb102e05941648859003e2f9430c82d705f21bec4ca8007107215141e5893e800f007c5f282d70032019c0b282f90df6265437f86d70d5e000447d892d086e1fbc472804b044a2db4057819b179603c449180d3014612ac00386d1004624fc0f585e50c363192011c619154227a4073401f803223ec496843700ce000431382f30c3e008c49a801b02e6131c491801f032e11e4174882d09c61d844ae8b1502e6131c27187610d8e2574169889304ba29e4153885901e6046417f80b1044a0f3443b401f8032008c49a88fb125a10dc48987ef11ca000415b82bb057a21dc42c8817019a14dc49d833f0082007c58a4041886e131c02080b102e6069c054404182e6011c11483c500a605ac03e875a80470064000861f004621dc02481cf127e007449184ab03fe191c324885917ea0f9c0208051128a205c37d86fd0faa26544a584c109de27dc5398b74808300640008049039e24fc00e8923095607fc42c802310ee24b447d89130fde2394169889304ba033c020881680930064011800105760af440b804900a3006443b80b110b203342a2849b127d012600c802310ee000415e88170576216449688fb12261fbc47280cd004e01060588165086e08ac17f8b85033e1c0c1b98047078e014c34940238032000447d892d086e096c15b81cf127e00c449184ab03fe2164115800304da205c051816505fe008437f8b831071008600c8384803f1bec39e8995181100662a4800105e6006400f8021105e11140118041003e136a010c05109b6002c40e401f80320004179801f088a0084011804183120a32019c995165e1f42011c4450cc612ac5cd80430d69008600c8001003e008413e8168804311143318351095609ac0218646803f0004011801f17ca1504299802100c22482010c01d00420142011c27d0a6626ac1f74021801617cc63c4019803200040118be50a82008441885f500a220bc41b80630cc6113c2558533008620d44a98aa70b262d02010c041006615040248073004223cc47a8ac5159d01ce495804d1265008630c8021159e030c57386fb132a278c0eb4033808215043318033089e12ac299804312a615ac2c980870cc6113c255804312a615fc59283e70a32101a021c5e50c3618740a9403396ba014401940418a8202142a0846b006609f402185331106266430c804b11221ff4117816512fa1ba4020403391d600ca030cae7123d008e011883100c21504031c533187501862fa8051105e20a430f866306ee2e6425587f70a660cac41a8837067e0424085402380c6007c045802310ce23cc47a84c700c223e4330807b017901860b98ad70a6623da011c08b00920fcc30f804b00461984195820108f22b1c17c86ff0e061abc3ae80f100c202c4407898910210186437898910e1008e025808b0092187c011887511c21fac48781a110ae07fc15d80831201008e04580490042008c0b98ac7097207fc0304023845e012c024861f05fa068437f86af01e214cc05880730bf60974011859303fe10043df8710818708bc46a87df124e05cc1e182f114662e843388029014e06742d083448117187c33184ab12a601ec299832b011502f60d08848811715ac313808710ea068436f4087845e0bdc38086e30b7a16842a6887280c7187c15b854100c6021613e853300e7320444640638cc62e642358647187a191424f857f0f1d01860d08852809b05cc5688a630f65010e22781c30bca22aa020c4ab089e198c17e86fb0dfe2654357865901e2130405184f909ea283c1cb8085037900ce1098051124100864378871098e05cc45040198a92000416b8be505e60064010801f051a0f9422285f90c3e09744c88509069602f425580fc803f00cc00585f310da21cc00e853110e9006600082d717ca0bcc00c828d05a600645ae80330082187c2fd825d003e010c2a0804904ba17ec2998c3b009a23e447087eb102a243c01e404d98762b1c02482d905a608bc02688ed119223cc40380b1130e2e1408b819d0dfe257c35780ea809b08bc024804b0752013461f80b1174101361178ac7124e1f8c46c8811126202c42d089ad170a06741b940438cc6113c25589530b2215fc28a86cb130216e2020c61f10ba17ec12e804110e215042998c168083) (ReplayFast.packedGroup 6 0x1fe2cd80f880fb198c0da4077817202c445d84b9100101d632b81470ca901ce16e8297040e195a033c6470c8a30f4251857f1521018e2fd887c80c311145cd405f9136014e0d0882280a3023c124404d93b225c44b7404996e21e42023c7210c222262020c5f10a3500f60598aac800f184c003403784a2299a018c37f006100ce1ee83f88063005429d402f93ba2162016c491024d009e3088096803f1884613401d873a00ba003c25112b225ba001c065107d00060028893003a000c002800105e6009c00f8859005a001c25a867d1396150c339402d800a00740018001065a007c42c8027126a0aec5f28049125a085c48282e8803f001400f800103d2152c066401f800a0004001801d004e24d40b983f304b2007c13d8839044a0bfc381875d000e11e425a82e9004219f44968c1d0c021efa003c00505e60004001801d004e24d410b8197125a187c003401f80020014001801d004e0b2c40b8543003d009e19684ab089a00b44a383e700472fd428d4021886a262200fc005126a24fc17986730046000c00f8165003a0fcc000834f056e00845f2892d12fa18043614023800600740028001088624b401188590592279c5e282e917ca160c4e74023800a00740008443125a131c2158003003e05940f4802104f6027c024870317ca1d7430f8bff09c500860018005115a0adc17d8ac517c9007e11788ee8007001444980051286008449a8173003a244c000800310ee007c1b382f902da00dc40b803317c9007e0018027000a007400082d305ae2f94018881700ea2164011801e806709741f9892d183a180410b889d026e239a018c005000621dc0108001128624d448987ef11ca30a400f4027800a21dc4a18021126a05cc00e860d12261fbc47280010856110c49684c706ce269c245847d0a9620e407180230ec21e943d984e70aba2dcc2da85530eed008e002835680070074000832d000a250c010893507e6000c0118b2d0df61bf44ca8965188224b460e8217081611e406480c10c661dd42b58b3680470014000801d0a9620e44a18021126a0b4c16b8be502922164112802717a9000e00e80051286008449a8001088624b403384c7153e007400282d717ca008c0018816804700140108935003a0004221892d128610d44054021800a008c43b80211125008e0008005003a00b4196844d0062008c002800112860aa400d40238002001400e802d065a1134011803193662162010c00512860004306854b004220e42a1893f041e14d449d402d889a17a42858205128d008e002800112261fbc47280230f4a038c00f402185ae2f9412e80051286000400e802100be216440b81650a9620e411282ff004f1c04371801b0ae614d44c5893a80470004002894301be006a010c2590002113400282d305ae2f941598a79040a008453e85e50c46101c19488d680431fc418985e10bca2d8c52d401d800a0074491401f8a9620e200ec0050002007400dc543127d006623c8c38800f01245f240058a8e000600c88e50fde244c47d801b10ee002c0108be505ae18641288001126a05cc21f8b2d0df61bfc38186f3132a1abc3ae829913f22aa432b865917ee009c2ac8207098a2a8c27481930cf219ec246872080030004002801f000e00642558441004621640218b0280470064000801f039e24fc00d88770042008c5f24021800200141f9801f0032006c43b800711f6244c3f788e50c4e0bcc30f8021126a10fc016885917b620b401e801905e60004003801b003e0014010802d10b2187c5ed82e90b06273c33981e11072090c0fa402d80320004003801b003e0014010861f05e607a40cb84a317ea191406685450ce5008630f83e5095611041a8864906b22fd42698107027e032a002c01f0032006c43b800b00020bcc4918005003a073c49f401f8032006c43b800b11f61fbc47282f300422f9416b861904a2007c49a8173087e2cb437d86ff0de62654357829913f22aa432b865917ee156410384c5004e00b40c98a70805b07a40e682cf021a19e2013c0a7012203aa00fc02117ca186416b8007003e0f940008019003621dc00587f1095611041a88359004e2164166881701962bc404a80330df5009e00c8001003e12ac0038441008607ac49f802117ca006c43b802384560684553845f1071008600c8023126a008400d887700020af440b80b102ca0aec42c8007003e0f9400588fb1126180412e8537132224ec2808027087e1bac11583548047006400082bd000e007c1f2801b095611041a883590196099403b86011125008600c801b00020aec066401f8032007c0188838803f006400d8877124602e447d843d000e1044489800100962e245f282d70c32094457e8a550dce1bbc0b2815d02de1bcc50e8817052e0a6407682cd012221640e580348037008400c801f003624d40b9800711f600041798839005a011c5f282d700460104517402387e6189c40b882d0045011e1f2861f04b6065c17481370c020a42020c6ff0d5e2d645f8402d8032006c491801d005a24fc2f980fa803f006447d801b126a0004003841112261fbc47282b7115a0b241658be510b2205c1e68b150df61bcc4ca80410dfe1abc3818619087e05cc025822517e202bc4238a59014a007a020c61901ea132c4fb8298803f00d406b81cb0d460a5c12b86768037)))) (q (q (ReplayFast.packedGroup 6 0x19342f74109821215a2115c839000209fc4624229800222f2107c4c70b1506ce0d9893e82a70fa40a9420787d20cbc0a941c793fa071a0ddc141054906160be818500d905c600088ba813f184c3184051841e0884268805080fb0f9c0e7894680f7160c1fe406780ce164c04f407790c2019c2c9817115b22182033c02300ce01f432180771136208c033807d00461914103806700fa182408c80230c8611e445d889b104601ec3778a1d0e72151c30188b501f608a445e8467076a06ec548850b045610f41fc422b87b210942f7826f10f908a61ed842f07f101ee0d0807b1835019e3048066829f036460780a1029e079a002c00510c20a0442e42258502207a0cdc0011189011e0cd8046810b066c04242218336255201fc19b007d08260cd8208806b066c01a421f83362e5210ec19b0bcd086e0cd8bbe8433066c34d4213833626da108c19b0931083e0cd836e841b066c392420583361a52100c19b0e41071e0cd8680826302e449140d380c221da065c1c703c9018613c88928047187430d80610196008c2c8859307ea06843a2402380460184069807d0262187430d85e30a36192c2a3839b18a101f6332807c8263032c0308001004604c410288ba8263034c2a3800115ca018406985e30c7a150428d831f0c7e18e4065861f17ca0944000861d0c3604c41fa8823106e0e5c16287f7027e080418181e4840302ec4bc87488263018406985e30c7a146c31f86390c3e2f94000861d0c3604c4100820790020b3456c4201858a0b0c25e41318c1202ec12882690dde287409882c3050231ba098c0bb15220e5c5298a2b02ae0792069c5e30c3a2fd428d80cb0046018433e839b1072000446280d30c6a192a069c8390c3e034a065c0cb051604c209fc43d01760f0c24480df9912037a098c27f1125032e000813080c3000403080cb050a04c62a488c481972184145887680c3018442e80230c3a187c2f180cb057e0a1c5fa867d1072146c1cd864b01a70c2406940cb800221f2030c00100c209e410040618002218414088768047187430d85e30f6e146c2c880011522008c569828717e9010e08680ca8047186c30e87b70bc6008c09f834f0c3618743db85410a9204640218131106e0fd460884b500c220c209fc5e30c3618743db8267027e043428d861b0c3a1edc2f285910c76005400680cb081904fe30e813f17ea178c30d861d0f6e146a09fc61b0c3a1edc2f28711081a19942a38807018a02fc162872914ba192a098c0430cca186c30e87b70bc6081c106871100c204c409f82c518221d8c325420d94a61ac40d086e30a36215c2b58bc8808706c40d38042840f186c30e87b70bc6164c28d42058c3a186c2f1878f105e164449181a1109e289c1cd851a840309f446240e588da03920ffc47308ea17ba0fbc001108501962fb806480e7186403940838c32020a003c00b000d056e334815a83db136425f41eb89b2115a0f3c4d909ad031e27c80c683cb13fc0634185830a031a0bec17d018d075e26980c683ab128406341d3893e031a0e7c49d018d073622080c6839713ac06341c989aa031a0e3c3d5018d070e25480c6837b12c406341bb895e031a0dcc3d1018d06d625680c6836719bc06341b18956031a0d7c66d018d06ae22480c6834f113c06341838306031a0d1c66b018d067e22680c682b7199c0ad419b9226000445b82811109066612782510bde188c5f2415b800223140b888c5036a099c0df8547051a046445a823b018e03ec60888bd088a056a0cbc437176d065619e83c08327049c0cc418d8176125453341898a1a05a20c0c2271765031e0638934829b050415340c780020e82032c61905ba16ac063401380260774032814c812f131c04b4117807209da020c3e5022e17ba004c009008105ee00482b082eb00243c9417380122fea0b7c00916a105b6004823882d7002418b416980120c720b2c00906f10576004837a82a7002418d414b80120baa0a4c0090479050600482e480db0024036413f858a12e44dc8b290c95000e43d80030ff904f60588b9e81bb111406e84248263147461f4069976201a2094c1bb00d1049e0dc8068824b144403441198a6601a208bc5fd00d1045629a8068822714bc034410f8a5601a2085c51d0b6104262878068820f142403440fd8a3a0d3207dc51d069503e62988068806714742a7401188fe00ca007c399037900260088009001e03e43e382810fe103e6000877081ef125452040f5887a2992046c619011901c6038836281e70f2411885c281d7275c5bc8a5281d30b0c58140e38ae6167a070c6f112dd01a649d800100d1037e2448a2881a7189c07b404187ce100c02040cf8be22cda020c5e907d2010418d40a7814e074a066c4711475012654e80490c360ba2063c0c70cbe175c4c140c7949e197a046c073004a27e414c86570ab2064c0468a7081870dfc00b800d002a0c5c18d8406817b17d439e8995083102de2d18087835a149a033c0870956198c021864300ce16442bf85190c821e9c54840878a66151c05b8533116a22fc11d88c10696304404340b7917e22d411d88c1069630440ad88bc815f16542c08a908153304445a407b80f6210a052c0b7119d027e02f8842812f059c5de408f8c4204a2045c27d10f9021e4d088bc810b08c411089b681070b7c14c81410cb1) (q (ReplayFast.packedGroup 6 0x34603388c7091e208c068823a80bf022c02f8860801301c40b882c70011027e15d89d28053046c03388c7047615c401483930f9500a611d811b0052019c4638571023a08ec091811b013e019c4638571070202a4038817108f2125c2078409100a274c5c6833902a62a44057818703be225c2cc86130b75048e44d882300ce231c27e823a823b0e543d1812a823708ec1dd87ce813f08ec051889b1046019c46385710116218400587cd02561e643d287a1132a1bc4371826912de17542d08a8080530e3c1c58067118e08ec2b8836b0116218445887cd024602c404f80290f4a04e2014c0b10de21b1c053802904d2046c08e87a9026a320a09cc067118e08ec095c5710ab9048e1c58067118e08ec2b88c2107060e2c18f8067118e08ec2b880a900e205c400481b5024604ac319840b0f460f943ae88bd086a1d02004c08b10c202a40388171081e101c062854900a60022091c31f00ce231c1c080a900e205c40da82bb1522048c20583e5117a10d43068067118e08ec2b88383071604e2091c08b10c201c40b880a3017e0314091896f0ee2078c44b418784e607740098105055502a6054811882a3168c389871712c61e0c29382030b8102a60388171034e111445e823b08a202a2068c167053902de0a8842480ef256c1044071811601dc44d882301162184463823b11621f340ec82cb1136208c2a388b5009610f4045886101721ab407680d114561eac38a873f0ece231c08c80fb0476002c45887cd056222f419f8197030e01fc05b807103890ac60d584210b420ac2165c8c70a8e22d40458861090e10e4532407584f61aac4ca807484f710f40258b571455088e11182370b8206b41e3821283db27441eb401f8206007a028cadb00a1043608681ec8377043413d412f825e06ea096c12d037509fe13f81ba837b06f40dd41d583aa06ea0bcc1790375016602c81ba80b7016c0dd4123824606ea062c0c5037504ae09581ba82ff05fc0dd42c9897206ea157c2af03750b1616281ba817f02fc0dd405d80ba06ea163c4b7037509ae25d81ba820b04140dd4121824206ea080c101037503fe07f81ba823f047c0dd4103820606ea03cc5f300f107fe13081fe846f15b411b41e9885a09aa06ec5f901b903de00081e8817702ec07b41098c420422009c2630025029621e80a482e7054c0b942bf8a160afa0e9c1d3058d03a62a0857a8103008c074400f8102003a0ecc94b03b107262f484030a35036e30080db0392108a163c1a30c3a281a046c9950de60944005808d12dd09ce13981ba85871374108410983c20422136cbd3037504ce09981ba802b00544b7406780ce09b4002415b82b60a9a09ec43b02790b060d08252857f0a0c52541ff81b20f940ff80e50142101426f42bd894e06ea09dc25d02750aee25281ba816b070c50440ad92ca2f44053862d13e618cc2e88611016a15c4056852485730cc428d42b7814602c40da823c816702cc058886c856b06fc12642b387ca110c5e342a9865a01f4067427591a6000441140278dce1e64013410b8216077a0bdc1bb02a605ea122c275037508660118218836b06d40dd41d992ca009a0dbc1b703b21e320fac43306b501ae4a5806a8307060c0ddc2a9102d064612a8b3703ba098c04781bb048a07d2056c191044100b65258152804f02b4013802d17a227f410042a980020aa440042b18c1a2612024c5410091005e1718016855b076c0fa42a985021ff2153c1a103cd08961458224854b022c00242a18162307a0efc51303be15a214ec9d716f22fc20fbc1f70811022e0008287011509b6000808a83cf09b40f34017802e079a0a1c14303cd08be11781e680f701ec0f340138026079a004c00903cd02be05781e683d307a456c426f84de079a00fc01f03cd0a6e53f81e68527156c0f3416d82da079a148c9e703cd0a3653c81e68513289c0f342858a0e079a02cc05903cd07c60f881e683b307640f341ef83de079a0f0c1e103cd077e0ef81e6850716040f3405b80b6079a0eec1dd03cd09fe16681e6847f08fc0f341fb83f6079a0fcc1f903cd017602e81e684fb16540f341f583ea079a0fec1fd03cd09ee0f482d084ef164c0f34245848a079a13ac2c103cd09ce15c81e684df144c38f426d80462c5a0edc1db03cd09ae24484c704d507ce0f981e6819f033c0f3406b92ca01aa074c0e903cd091e2b5851a843f067c4a3421188ba084210ccb0303cd05a62c481e680f316841e183c9077e1cf44b18995041605a42c5865b0caa06b42e885d30c2a087c290820d00f20d020b4c5a107860f241df84c7099608642818a9b0e1e02da00bc247055a0c3200ac9711299003600b800d002a0c62092c12502d108a62fc822884d72694317414387ce02bc2004129825201b203cc4c9028501c603c807084cf001443b425b89162d2212cc79b09c1095e12381e684ab0ab40f342538586079a105c4c515dd062e105818a84871034121840e8473180411c424f83420936115889284930f1c2e1424387ca07aa120c32f0192102a11ec3e5039a102203ec19f00f908e612f879c80d701ac24180ab17a20802103c32d07ca085c2058479014601320fbc207081d079e0fb883e82a305440f341f790b20a040fb42378c1e166c3154235850a20e2119c1cd134508be1618c18812f10d404b422d8a26) (ReplayFast.packedGroup 6 0xb45f2825115fa1b9c37786ed129e1bcc4ca8a1d0e721a243cf827b00222dbc07c8073129a124449f856d041a0112016c183048a0254146802f11ae06f402e802d03f9027613389430072026e5dc8922812b097417182af04d9023e0d1802303a62fd44a8408b8346079a038c105013a05fc0bc8141024501a6164827f0431018e1458bec807304644728893007209340cd811504f203e447d8267127e0684028c62704ee020408b804108f2018a020c02305920b14324403981a609340d08893049a034c3f789430072041c02880f9127e01042b5802f07ce01f4047819911f62f944a687990f4a1e8437989950de21b8c09581a5033a01c2020c94301a6224c0288107022a292c47d877900d210ac21b892d056e01040cd80f9127e09343f7800b020e146c0458be504a225bc02686e70dda253c23c86f3132a1a243cf880513d2020c4a68bd1008a15c4106845b09061edc2b3811c80d3224c126811511f6012c0838a4b0ef2250c069819b00a203e449f87ef0016022c5f28069016201ac4b786ad0daa1eac4a7879f012901a6083851b063e292c07c81b500d2028c05f896f013606543774051849a1fbc0058039020e01442b5802f02d2023c49f8be5129a1e643d287a1132a1bc437189e91552029c07981c680a30934306819b022a23ec21f804b01f224fc08a88fb078609343f7800b020e146c18f83650e261c7438a86f112ca096c0458be504a225bc5e8889f034a0674028408b820e146c1998a4b0ef200e4047808b11ad039e13083e501ce053a075c339018a090a04dc039020e146c0b581b7024e026a073c165057602fc0ff824281a70a940698000813709bc2d78112812b27a437b894d0906125c2b68129041a044402288db01dd01a611e8245030604b4099809b00b601640a5806902ea098407f408f87ce04ea045c10714960644084808f02a6043c2f7406382ce03aa009c24505c60a340318245127e004c12b80e303ba0a8c09081f88027004c04a82bb11ad018e122817902fe05b40a0806d03b603d40fc40458d9a0814022823101cd013e129861f026a02a4506825d05c6018c081810101160a343ba816d00b205fc02788d680bf060c12281390602050402c805f053e07ca09cc18301a200b6122802d02d9004e099812d00ba016c081810511ae004c3ba41358c3e0a12064c173019207da094cb271602084a092c1af0365045e4a182530346049203dc89504a606c44498895035e0a2450a807a8027188400940ff822e03fc094412b84620922092c1b10521038e05f80e2816f119c05b841e824701b40ed82a2823f0d5c126411d818a02fc3bc812503261dd208dc279179903de145882e809324fc024892281eb047c15140e3818a1dd2044c1790111007e132801e81bb150444840d18306091418640cb83961722057c1c30195002618389428003000400488c4815b125407a402d820200b2054c263030d0276082805f025e05040f882a281331b8c5e44095858e0174099408b829a0404036408982fe01b2027c04f07a60222038c00b00e6020c10d40678a821a2a024c6690091018e0828a0c80bf0164097402d825e07bc1514029818a054a004c11900ce231c0458861001602a40388171047622c43e68029001200b42a880630bca182c31088050f2e2f1c44b8479063e1bdc45a80fb04a21e643cf86f3132a1c5c03988df09822e1c45e833f084e10dc4fd402d801202a403388c700e205c411d805f081e102c56a847907ce2a440e1839f0a8e22d42a483c31046038c149802c80bf0024014808b10c2002c054807102e208ec45887cd063e0cb43db88b501f6274c04f805f08f211941e18b87117a0cfc0fa84330e261c5c0a889630eb201fc1d984c309c1018e014808b10c2019c463807102e208ec45887cd1136208c031809d065a22d407d8095117a21f42fd8098813b00240548067118e01c40b8823b081e102c23c80570285026621b833f00961544005831f067205bc04287bf0e261c7438a83d902a61cf44b186f10d1a01ac20b818f015a029c161824b17ee088204ac009015201c40b885f907ca109420587bf013a0ce45fe80dc80c71e7c38b808b10c2226c41180630a160df403881710a8e22d402580f7015e0afc28d831f10fa2ff43df83e5117a021619f843706c1017e0e789d28013226c411823b0a8e22d4004845b014600a403388c70116218445887cd008e1b9c376894f132a1a24371879f17a2014e30685a111be2a840a380850445011e0058269178217641008bd1046e166c3cc81c1131d00260388171014600a4045886100ce231c11d88b10f9a00242a88095017e03143b8805f00a60c7c19688b507861524411843f00960d9438e87150de225945e0804680a7022c430854900a6033a02fc07102e2025406280bf0ee2019c463823b0132152402f80ce813308ec0388171012a031405f87710012154405180290116218403388c71162100c43e85fb17fa08b409b81a9112e25bc373858b0422013204ac0090a1601c40b8811b063e0ce420185491046151c45a80fb0146022c430804301a2012c04c8095023a0cfc21b887d06c217ec38e81370de2306a08ec07102e222f41148232823708ec03388c70a361524057805f89fa208a004c07102e2028c0548a910f6e00242a388b500be02bc0e48549016a))) (q (ReplayFast.packedGroup 6 0x2dc5d684088027099c00988930456005c4a181a10115005e44980170022003411581bf0049005e00688fb112608ac13387ef002624fc014801b1246019c0d08011009602c405d86ad01e2055c00e80ed04f61d9c24a8675024a002c00b802d17ca00d401b85ab035a121200dc267005224fc0098125045600840d08011002605f40a4815704ce02c400688fb0456012c07d8169005624b421b8a5504a22f9412a801a805718040e683e518ba08cc05a81d701b2235c018802a8043099c014893f00260494313800d11f608ac3f78021125a0684016c011086e0cfc05881250096002c0b48257002e2f94128896f14aa1b9c377815902c6258c38c808506c60edc1c185c9007e166404340218022004c00680fb0c0207341f28c5d046602bc06d81d701b2052446b8031005600840dd8271061900ae0eb80e907ca180415f87790086146c4d7823d0ac2032a014c22b04ce068449f8013024a05a412b82450052052c02c81fc8053095c068401d82c62cfa009c02b0026099c014824f001a23ec2d983f3003a232c126401d802202040068a3d006608fc482801d045d00ae1338029127e19a412781e68053004c00688fb0872250c2438a6504cd004e4918013001a099c47d824d037e0b04024838700a1004e4918011001a0ad400980258b6600ca009c267049e004a010c25d026d004e49f889304ce00344a188fb049a004c15086ad14a5004e008824d001a23ec025843f1286183447287ef02d2095c009824517ca00840f5892d067e131c0328029005611e44ec804d04b2269c3d28025033a0f140af86f1043500ae075817a8053004428682930536146c46b831f013e021405180e10e3900860088245001a03ec300802b01c6008416382bb0052235a015c60107ca05a412b850d04be064411c829b036e07f4312808900b211d4072814b00da00ec0aa402980620afc073815c8043004430083e501f603ac1218175066605bc07380d9181e00c423880a0802b15cc2dd400d801a0a1c00680050502008440f800d002a199415340218516003600a800d011e003400a811f01150036030800d004200a44968267008a248a014c021001a224c49682670456248c62981a1002200542a1893f0b420f6c027808117ca11e430c88a3186d008600684111126099c115892302620084014893f005600442448167087623943f78079077e1aac3988755168a04f454b8709028a1a8406b402b891210ec06f402982b60052010c2670456068400880150a861804011827701020af41358a3d00620ae4010877902ba06dc08540218c02008c440400d802a0bcc2a18893001a24fc3f7892d04ce08ac263802902ce02c4015802108f20684040402b802210d426385a10eaa1d844ca820f017a1a345018b73035a03545938619043900a6008822b00d20104113856b17ea015404a8b92801b0cb41f282170c02110c25184b5016e241400640158a8e00544a1401b830a0c14156401580c200440158029002a0d3c17985f30c1a00b400d87ef11ca099c49180b30dee1e643d28963132a1bc455088df049a051c02e82150156176437a818b05c100b60158015092a248a015c011005a00a42a1807d065a00ac23c81c3127e1684017857300ad00ae0088029005a067c015832d043e03242f482a90036091c0c0402d846a00ae008804701fa00a4126807d002a00ac23c81c304ce02c4016402b8022067c2a1807d065a087c4ef83e9008600ac1b481b9018601cc15f4047802200a40cf807d065a0f9410b82b3016a11e40238241018206242a5827500361684123802f00af015c1138b7a808f0acc051821708f20934133802d809a068446b8be51126095403840298a8e250c0148015012e24b2014c94300c200a404d82668053099c12681a1002a0acc051889304ce093447287ef0886085c2a1893f040e2f9412e82e304aa11a408683810022123c4f987ab00162ed42d087a504161bc402340158a8e046c00a8943023e099c47287ef069e00a42a18923026224fc1268c4f005a2f9402ec01112de253c3cf86ef0e720944005860d16de009c23f84910de6265404188df17a20804106870b0e9a2d1c0f6402d85c600b2014c32d033e06d4154840f0052101a00ac11b002a250c5dc8266802b248c030806f1286099c115805d0342005202ec22b03420172039c4fd127d0176071832d00ba0b1c15d802f805e235c285851a80e30b8c146406f856a0a3a00ac50d065a0914067851b07ce0aec2b58071081a2f9405180148063178c2f5850b0061017620685e1081a1e542f485e507ce054c52582bf04fa00c2022c16703d100e60d080f6802304640cd8061023e004401c808b033500e60cd80f9127e224c11580391246011408a88cb11f5011601c82670262004408a8081147a00e4491843b08f203e449f8893045623ec1e1804b120a0c7c5e1401184ce093c008819a807b184c128800b004e1bcc4ca808d01060a6432b8a6b129e11843cf8c588023224c115811511f6012c01c8923087a099c09882f3013a250c306804505a60b8c0a58be500de094457e8a550dce1bbc3798a1d0e720a5c14c827b01da0044048805d092a063401e80a5006a07441fb405d812605da022c11511f600e4491843d04ce250c2c689430072248c08a88fb087a099c449822b0262027400588e50fde) (q (ReplayFast.packedGroup 4 0x340018025015a1392001c015011600240088013000a0054140800d00421684012800b0c1a005c00787c510fe22244458003087a02e403a83db135a2e8c28f8007007a2dbc28182dd0922084a007c011002e00843068013000a00540d78281030600340d587c510fe2224001851f16de009c23c8995143e031a001c013035e0a04122829500be000c0de81d5157e0a0c00f81e1001e1dca00bc2250025003e02d81fa801b00440098541002a06bc0d3800f05160a040108025000a003407d807b002202c40d385a10016207c02580170f8a21fc445806b067e10dc3b386d50e2a1e043d5807f17462edc1dd8052802f183400585f9170e0f942608bad0caa00645ef400f801a060c12281b5018e07940078133025e02fc06280cd02f6058405440158036008401280170026001400a813f0071005600983c3002a0c1c0098005004619941628647182a30f415e828b03420fd200ac0110b42183400a401b8026008401280170502006c009801d1129006e008843f002600141e185a10016183400d828b103e012c4448b65090e0dd44de856d0f8a00442d08c3500ee1e04565402580260a0400688828043004c14080dd0025005e00982810022004c2a0800d01f6005c63f401d8cca079a00dc0110c1a096c2b880990f41005e2fc83e5088a) (ReplayFast.packedGroup 0 0x2046c0098281002600140318013002a022c1838013000a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h18 h27 h30 h58 h60 h63 h64 h92 h114 h116 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u82 := (R u18 Z864 18)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3965,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1132 7),Z2148,(R u121 Z3041 121)⟩,⟨⟨(R u71 Z364 71),(R Z4037 u27 27),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u92 Z1427 92),Z2336,Z3325⟩,⟨⟨Z628,Z4115,Z628,Z628⟩,(R u92 Z1637 92),Z2488,Z3617⟩,⟨Z799,Z1905,(R u114 Z2786 114),Z3827⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3983,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,Z1189,Z2218,(R u121 Z3149 121)⟩,⟨⟨Z436,Z4055,Z436,Z436⟩,Z1493,Z2359,Z3422⟩,⟨⟨Z683,Z4136,Z683,Z683⟩,Z1723,(R Z2615 u52 52),Z3665⟩,⟨(R u18 Z875 18),(R u101 Z1941 101),(R u63 Z2811 63),Z3877⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4001,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1220,Z2250,Z3204⟩,⟨⟨Z476,Z4074,Z476,Z476⟩,Z1540,Z2382,Z3452⟩,⟨⟨(R u7 Z720 7),Z4163,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1787,(R u116 (R u114 Z2684 114) 116),Z3719⟩,⟨(R u18 Z971 18),Z2027,(R (R Z2884 u52 52) u64 64),Z3903⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4019,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1277 121),(R u37 Z2291 37),Z3301⟩,⟨⟨(R u12 Z547 12),Z4095,(R u12 Z547 12),(R u12 Z547 12)⟩,(R Z1574 u27 27),(R Z2456 u64 64),Z3528⟩,⟨Z768,(R Z1842 u52 52),(R u101 Z2740 101),Z3764⟩,⟨Z1058,(R u57 Z2076 57),(R u121 Z2937 121),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3969,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1146 7),(R Z2166 u122 122),(R u116 (R u92 Z3098 92) 116)⟩,⟨⟨Z386,(R Z4041 u27 27),Z386,Z386⟩,(R u92 Z1435 92),Z2342,Z3335⟩,⟨⟨(R Z647 u69 69),Z4119,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u92 Z1651 92),(R u121 (R u114 Z2516 114) 121),Z3632⟩,⟨(R Z807 u76 76),(R u37 Z1909 37),(R u114 Z2792 114),Z3831⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3987,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,Z1196,Z2222,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u12 Z444 12),Z4060,(R u12 Z444 12),(R u12 Z444 12)⟩,Z1497,Z2366,Z3430⟩,⟨⟨Z695,Z4142,Z695,Z695⟩,Z1749,Z2620,Z3677⟩,⟨Z917,(R u37 (R u7 Z1971 7) 37),(R u63 Z2821 63),Z3881⟩⟩,⟨⟨⟨Z160,Z4005,Z160,Z160⟩,Z1224,Z2255,(R Z3209 u122 122)⟩,⟨⟨Z486,Z4079,Z486,Z486⟩,Z1544,Z2389,Z3469⟩,⟨(R u71 Z740 71),Z1813,(R u116 (R u114 Z2688 114) 116),Z3733⟩,⟨Z1023,Z2031,Z2909,Z3907⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4023,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u101 Z2310 101),Z3305⟩,⟨⟨(R (R u12 Z567 12) u28 28),Z4099,(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,Z1584,(R Z2461 u64 64),Z3564⟩,⟨Z772,Z1866,Z2748,Z3787⟩,⟨Z1076,(R u121 Z2100 121),(R u121 Z2942 121),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3973,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1167 71),Z2170,(R u57 Z3111 57)⟩,⟨⟨(R u1 Z398 1),(R Z4046 u27 27),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 (R Z1445 u76 76) 92),Z2346,Z3373⟩,⟨⟨Z665,Z4125,Z665,Z665⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2529 121),Z3651⟩,⟨(R u18 (R u1 Z814 1) 18),(R u37 Z1913 37),(R u114 Z2796 114),Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3991,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1201,(R u12 Z2227 12),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u12 Z452 12),Z4065,(R u12 Z452 12),(R u12 Z452 12)⟩,Z1530,Z2370,Z3436⟩,⟨⟨Z703,Z4148,Z703,Z703⟩,(R u114 Z1754 114),(R u116 (R u114 Z2674 114) 116),Z3707⟩,⟨(R Z943 u27 27),(R u101 (R u71 Z1997 71) 101),(R Z2857 u127 127),Z3885⟩⟩,⟨⟨⟨Z247,Z4009,Z247,Z247⟩,(R u57 Z1242 57),Z2263,(R u63 Z3230 63)⟩,⟨⟨Z493,Z4085,Z493,Z493⟩,Z1551,Z2404,Z3505⟩,⟨(R u71 Z749 71),Z1819,Z2700,Z3756⟩,⟨Z1034,Z2048,(R u57 Z2923 57),Z3914⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4027,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u92 Z1373 92),(R u101 Z2317 101),(R Z3314 u127 127)⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4105,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,(R Z1604 u127 127),Z2473,Z3570⟩,⟨(R u12 Z776 12),(R u101 Z1889 101),Z2767,Z3801⟩,⟨Z1112,Z2112,Z2999,(R Z3934 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3978,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1175 71),Z2193,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u65 Z421 65),Z4051,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1470 u30 30),Z2351,Z3386⟩,⟨⟨(R Z675 u30 30),Z4129,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u101 (R u65 Z1698 65) 101),(R u116 (R u114 Z2579 114) 116),Z3656⟩,⟨(R Z859 u82 82),(R u101 Z1935 101),Z2806,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3996 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1210,Z2234,Z3188⟩,⟨⟨(R u12 Z456 12),Z4069,(R u12 Z456 12),(R u12 Z456 12)⟩,Z1534,Z2374,Z3443⟩,⟨⟨(R u7 Z713 7),Z4158,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u114 Z1758 114),(R u116 Z2678 116),Z3713⟩,⟨Z958,Z2022,Z2875,Z3899⟩⟩,⟨⟨⟨Z287,(R Z4014 u60 60),Z287,Z287⟩,(R u121 Z1265 121),(R Z2275 u76 76),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z535,Z4089,Z535,Z535⟩,(R u63 Z1562 63),Z2435,Z3512⟩,⟨(R u12 Z759 12),Z1836,(R u37 Z2716 37),Z3760⟩,⟨Z1050,Z2064,(R u57 Z2927 57),Z3920⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4032,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u92 Z1421 92),Z2329,Z3321⟩,⟨⟨(R Z620 u5 5),Z4110,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2484,Z3613⟩,⟨Z787,(R u101 Z1898 101),(R Z2778 u50 50),Z3817⟩,⟨Z1126,(R Z2140 u58 58),(R u121 Z3028 121),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3966,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1135 7),Z2152,(R u116 (R u92 Z3087 92) 116)⟩,⟨⟨(R u71 Z368 71),(R Z4038 u27 27),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u92 Z1429 92),Z2339,Z3327⟩,⟨⟨Z631,Z4116,Z631,Z631⟩,(R u92 Z1644 92),(R u57 Z2499 57),Z3618⟩,⟨Z800,(R u37 Z1906 37),Z2788,Z3828⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3984,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1191,Z2219,(R u121 Z3150 121)⟩,⟨⟨Z440,Z4056,Z440,Z440⟩,Z1494,Z2361,Z3424⟩,⟨⟨Z685,(R Z4137 u60 60),Z685,Z685⟩,Z1727,(R Z2616 u52 52),Z3666⟩,⟨(R u18 Z876 18),Z1957,Z2813,Z3878⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4002,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1221,Z2251,(R Z3205 u122 122)⟩,⟨⟨Z483,Z4075,Z483,Z483⟩,Z1541,Z2383,Z3454⟩,⟨⟨(R u7 Z722 7),(R Z4165 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1788,(R u116 (R u114 Z2685 114) 116),Z3721⟩,⟨(R u18 Z973 18),Z2028,(R (R Z2885 u52 52) u64 64),Z3904⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4020,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1279 121),Z2299,Z3302⟩,⟨⟨(R u12 Z557 12),Z4096,(R u12 Z557 12),(R u12 Z557 12)⟩,Z1580,(R Z2458 u64 64),Z3540⟩,⟨(R u12 Z769 12),(R Z1843 u52 52),(R u101 Z2742 101),Z3773⟩,⟨Z1067,(R u57 Z2080 57),(R u121 Z2939 121),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3970,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1149 7),(R Z2167 u122 122),Z3105⟩,⟨⟨(R u1 Z389 1),(R Z4042 u27 27),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u92 Z1438 92),Z2343,Z3337⟩,⟨⟨(R Z651 u69 69),Z4122,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1652,(R u121 (R u114 Z2519 114) 121),Z3635⟩,⟨(R Z809 u76 76),(R u37 Z1910 37),Z2793,Z3832⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3988,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1197,Z2223,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z446,Z4061,Z446,Z446⟩,Z1498,Z2367,Z3432⟩,⟨⟨Z697,Z4143,Z697,Z697⟩,(R u114 Z1750 114),(R u116 Z2625 116),Z3689⟩,⟨Z921,(R u37 (R u7 Z1973 7) 37),(R u63 Z2824 63),Z3882⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4006,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1228,Z2257,(R Z3210 u122 122)⟩,⟨⟨(R Z487 u76 76),Z4080,(R Z487 u76 76),(R Z487 u76 76)⟩,Z1545,(R u63 Z2392 63),Z3475⟩,⟨(R u71 Z742 71),Z1814,(R u116 (R u114 Z2689 114) 116),Z3746⟩,⟨Z1025,Z2033,(R u57 Z2919 57),Z3908⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4024,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u92 Z1326 92),(R u101 Z2311 101),Z3306⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4100,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,Z1585,Z2463,Z3566⟩,⟨Z773,(R u37 Z1875 37),Z2753,Z3789⟩,⟨(R u18 Z1089 18),(R u121 Z2102 121),(R u121 Z2943 121),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3975,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1169 71),Z2183,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z404 1),(R (R Z4047 u27 27) u60 60),(R u1 Z404 1),(R u1 Z404 1)⟩,(R u92 (R Z1446 u76 76) 92),Z2347,Z3382⟩,⟨⟨Z670,(R Z4126 u60 60),Z670,Z670⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2532 121),Z3652⟩,⟨(R u18 (R u1 Z817 1) 18),(R u37 Z1914 37),(R u114 Z2797 114),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3992,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1202,Z2228,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u12 Z453 12),Z4066,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1531,Z2371,Z3437⟩,⟨⟨Z704,Z4149,Z704,Z704⟩,(R u114 Z1755 114),(R u116 (R u114 Z2675 114) 116),Z3708⟩,⟨Z945,(R u101 (R u71 Z1999 71) 101),Z2859,Z3886⟩⟩,⟨⟨⟨Z261,Z4010,Z261,Z261⟩,(R u57 Z1244 57),Z2266,(R u63 Z3231 63)⟩,⟨⟨(R u12 Z497 12),Z4086,(R u12 Z497 12),(R u12 Z497 12)⟩,Z1553,Z2409,Z3508⟩,⟨(R u71 Z751 71),Z1822,(R u37 Z2703 37),Z3757⟩,⟨(R Z1044 u5 5),Z2050,(R u57 Z2924 57),Z3915⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4029,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u92 Z1375 92),(R u101 Z2320 101),(R Z3315 u127 127)⟩,⟨⟨Z599,Z4106,Z599,Z599⟩,Z1606,Z2478,Z3589⟩,⟨(R u12 Z777 12),(R u101 Z1890 101),Z2768,Z3803⟩,⟨(R Z1123 u82 82),Z2117,(R u63 (R u57 Z3010 57) 63),Z3935⟩⟩⟩,⟨⟨⟨⟨Z35,Z3980,Z35,Z35⟩,Z1182,Z2194,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z424 65),Z4052,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1471 u30 30),Z2353,Z3390⟩,⟨⟨(R Z677 u30 30),Z4132,(R Z677 u30 30),(R Z677 u30 30)⟩,(R u101 (R u65 Z1703 65) 101),(R (R u114 (R Z2592 u82 82) 114) u122 122),Z3658⟩,⟨(R u18 Z865 18),(R u101 Z1936 101),Z2807,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3997,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1212,(R u12 Z2236 12),Z3192⟩,⟨⟨Z459,Z4070,Z459,Z459⟩,Z1535,Z2375,Z3445⟩,⟨⟨(R u7 Z714 7),(R Z4159 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1760,(R u116 Z2679 116),Z3715⟩,⟨Z961,Z2023,(R (R Z2880 u52 52) u64 64),Z3900⟩⟩,⟨⟨⟨Z290,Z4015,Z290,Z290⟩,(R u121 Z1268 121),Z2276,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z538,Z4090,Z538,Z538⟩,(R u63 Z1563 63),Z2437,Z3515⟩,⟨Z761,(R Z1839 u52 52),Z2722,Z3761⟩,⟨Z1051,(R u57 Z2067 57),(R u57 Z2928 57),Z3921⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4034 u27 27),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u92 Z1422 92),Z2330,Z3322⟩,⟨⟨(R Z621 u5 5),(R Z4111 u60 60),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1630 u30 30) u64 64),Z2485,Z3614⟩,⟨Z788,(R u101 Z1899 101),(R u114 Z2780 114),Z3820⟩,⟨(R Z1127 u82 82),(R Z2141 u58 58),(R u121 Z3029 121),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3967,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1137 7),Z2158,(R u116 (R u92 Z3096 92) 116)⟩,⟨⟨(R u71 Z369 71),(R Z4039 u27 27),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u92 Z1431 92),Z2340,Z3328⟩,⟨⟨Z635,Z4117,Z635,Z635⟩,(R u92 Z1649 92),(R u57 Z2503 57),Z3619⟩,⟨Z804,(R u37 Z1907 37),(R u114 Z2790 114),Z3829⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3985,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,Z1193,Z2220,(R Z3155 u127 127)⟩,⟨⟨(R u12 Z441 12),Z4057,(R u12 Z441 12),(R u12 Z441 12)⟩,Z1495,Z2362,Z3425⟩,⟨⟨Z693,Z4138,Z693,Z693⟩,(R Z1735 u50 50),(R Z2618 u52 52),Z3668⟩,⟨(R u18 Z878 18),Z1958,(R u63 Z2815 63),Z3879⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4003,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1222,Z2252,(R Z3206 u122 122)⟩,⟨⟨Z484,(R Z4076 u60 60),Z484,Z484⟩,Z1542,(R u63 Z2385 63),Z3456⟩,⟨(R u7 Z723 7),Z1791,(R u116 (R u114 Z2686 114) 116),Z3722⟩,⟨(R u18 Z982 18),Z2029,(R u116 Z2902 116),(R Z3905 u27 27)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4021,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z1280 121),(R u101 Z2304 101),Z3303⟩,⟨⟨(R u12 Z559 12),(R Z4097 u60 60),(R u12 Z559 12),(R u12 Z559 12)⟩,Z1581,(R Z2459 u64 64),Z3545⟩,⟨(R u12 Z770 12),(R Z1844 u52 52),(R u101 Z2745 101),Z3784⟩,⟨(R Z1072 u69 69),(R u121 Z2093 121),(R u121 Z2940 121),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3971,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1151,(R Z2168 u122 122),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u1 Z392 1),(R Z4043 u27 27),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u92 (R Z1441 u76 76) 92),Z2344,Z3339⟩,⟨⟨Z652,Z4123,Z652,Z652⟩,Z1656,(R u121 (R u114 Z2523 114) 121),Z3644⟩,⟨(R Z810 u76 76),(R u37 Z1911 37),Z2794,Z3833⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3989,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1199,Z2224,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z450,(R Z4062 u60 60),Z450,Z450⟩,Z1528,Z2368,Z3433⟩,⟨⟨Z701,(R Z4144 u60 60),Z701,Z701⟩,(R u114 Z1752 114),(R u116 Z2630 116),Z3690⟩,⟨Z924,(R u37 (R u7 Z1974 7) 37),Z2829,Z3883⟩⟩,⟨⟨⟨Z164,Z4007,Z164,Z164⟩,Z1233,Z2260,(R u63 Z3228 63)⟩,⟨⟨(R Z488 u76 76),Z4082,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1546,(R u63 Z2394 63),Z3500⟩,⟨(R u71 Z745 71),Z1817,(R u116 Z2690 116),Z3752⟩,⟨Z1028,Z2034,(R u57 Z2921 57),Z3909⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4025,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1339 u82 82) u122 122),(R u101 Z2313 101),Z3309⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4103,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,Z1590,Z2464,Z3568⟩,⟨Z774,(R u37 Z1876 37),Z2755,Z3791⟩,⟨(R Z1100 u30 30),(R u121 Z2106 121),(R u121 Z2944 121),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3976,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1171 71),Z2188,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u65 Z415 65),(R Z4048 u27 27),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1447,Z2348,Z3384⟩,⟨⟨(R Z673 u30 30),(R Z4127 u60 60),(R Z673 u30 30),(R Z673 u30 30)⟩,(R u37 (R u1 Z1678 1) 37),(R u116 (R u114 Z2568 114) 116),Z3653⟩,⟨(R u1 Z828 1),Z1931,(R u114 Z2798 114),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3994,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1205,(R u12 Z2230 12),Z3186⟩,⟨⟨(R u12 Z454 12),Z4067,(R u12 Z454 12),(R u12 Z454 12)⟩,Z1532,Z2372,Z3439⟩,⟨⟨(R u7 Z707 7),(R Z4150 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1756,(R u116 (R u114 Z2676 114) 116),Z3710⟩,⟨Z952,(R u101 (R u71 Z2000 71) 101),Z2862,Z3897⟩⟩,⟨⟨⟨Z267,Z4012,Z267,Z267⟩,(R u57 Z1245 57),(R Z2273 u76 76),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R u12 Z500 12),Z4087,(R u12 Z500 12),(R u12 Z500 12)⟩,Z1556,Z2415,Z3509⟩,⟨Z754,Z1825,(R u37 Z2706 37),Z3758⟩,⟨(R Z1046 u5 5),Z2051,(R u57 Z2925 57),Z3916⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4030,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1384,(R u101 Z2322 101),Z3317⟩,⟨⟨Z602,Z4107,Z602,Z602⟩,(R (R Z1627 u28 28) u30 30),Z2482,Z3609⟩,⟨Z778,(R u101 Z1895 101),Z2773,Z3811⟩,⟨(R Z1124 u82 82),Z2135,(R u63 (R u57 Z3011 57) 63),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3981,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,Z1184,Z2195,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z427 65),Z4053,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1473,Z2356,Z3395⟩,⟨⟨(R Z678 u30 30),Z4133,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u101 (R u65 Z1704 65) 101),Z2594,Z3660⟩,⟨(R u18 Z866 18),(R u101 Z1938 101),(R u63 Z2808 63),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3999,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1217,(R u12 Z2238 12),Z3193⟩,⟨⟨Z472,Z4071,Z472,Z472⟩,Z1536,Z2377,Z3446⟩,⟨⟨(R u7 Z716 7),Z4160,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1765,(R u116 Z2681 116),Z3716⟩,⟨Z966,Z2024,(R (R Z2881 u52 52) u64 64),Z3901⟩⟩,⟨⟨⟨Z293,(R Z4017 u27 27),Z293,Z293⟩,(R u121 Z1274 121),(R u37 Z2278 37),(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R Z540 u76 76),Z4093,(R Z540 u76 76),(R Z540 u76 76)⟩,(R u63 Z1568 63),Z2439,Z3519⟩,⟨(R u12 Z764 12),Z1840,(R u101 Z2729 101),Z3762⟩,⟨Z1054,(R u57 Z2070 57),(R (R u57 Z2929 57) u58 58),Z3922⟩⟩,⟨⟨⟨Z360,(R Z4035 u27 27),Z360,Z360⟩,(R u92 Z1424 92),Z2332,Z3323⟩,⟨⟨(R Z625 u5 5),Z4112,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1631 u28 28) u64 64),Z2486,Z3615⟩,⟨Z794,(R u101 Z1901 101),Z2781,Z3823⟩,⟨(R Z1128 u82 82),(R Z2142 u58 58),(R u121 Z3039 121),(R Z3963 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3968,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1145 7),(R Z2164 u122 122),(R u92 Z3097 92)⟩,⟨⟨(R u71 Z370 71),(R Z4040 u27 27),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u92 Z1433 92),Z2341,Z3333⟩,⟨⟨Z644,Z4118,Z644,Z644⟩,(R u92 Z1650 92),(R Z2511 u50 50),Z3620⟩,⟨(R Z805 u76 76),(R u37 Z1908 37),(R u114 Z2791 114),Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3986,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1195,Z2221,Z3158⟩,⟨⟨(R u12 Z443 12),Z4058,(R u12 Z443 12),(R u12 Z443 12)⟩,Z1496,Z2365,Z3427⟩,⟨⟨Z694,Z4140,Z694,Z694⟩,(R Z1737 u50 50),(R Z2619 u52 52),Z3670⟩,⟨(R u18 Z881 18),(R u37 (R u7 Z1962 7) 37),(R u63 Z2817 63),Z3880⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4004,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1223,Z2254,(R Z3207 u122 122)⟩,⟨⟨Z485,Z4077,Z485,Z485⟩,Z1543,(R u63 Z2388 63),Z3458⟩,⟨(R u7 Z725 7),Z1799,(R u116 (R u114 Z2687 114) 116),Z3724⟩,⟨(R (R Z995 u28 28) u52 52),Z2030,(R u116 Z2903 116),(R Z3906 u27 27)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4022,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1288,(R u101 Z2307 101),Z3304⟩,⟨⟨(R u12 Z564 12),(R Z4098 u60 60),(R u12 Z564 12),(R u12 Z564 12)⟩,Z1582,(R Z2460 u64 64),Z3563⟩,⟨(R u12 Z771 12),(R u116 Z1852 116),(R u101 Z2746 101),Z3786⟩,⟨(R Z1075 u69 69),(R u121 Z2096 121),(R u121 Z2941 121),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3972,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1158 71),(R Z2169 u122 122),(R u57 Z3110 57)⟩,⟨⟨(R u1 Z396 1),(R Z4045 u27 27),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u92 (R Z1444 u76 76) 92),Z2345,Z3353⟩,⟨⟨Z659,Z4124,Z659,Z659⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2525 121),Z3645⟩,⟨Z811,(R u37 Z1912 37),Z2795,Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3990,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1200,Z2225,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u12 Z451 12),Z4063,(R u12 Z451 12),(R u12 Z451 12)⟩,Z1529,Z2369,Z3434⟩,⟨⟨Z702,Z4145,Z702,Z702⟩,Z1753,Z2646,Z3696⟩,⟨(R Z938 u27 27),(R u101 (R u71 Z1988 71) 101),(R Z2856 u127 127),Z3884⟩⟩,⟨⟨⟨Z180,Z4008,Z180,Z180⟩,Z1235,Z2261,(R u63 Z3229 63)⟩,⟨⟨(R Z490 u76 76),Z4084,(R Z490 u76 76),(R Z490 u76 76)⟩,Z1547,(R u63 Z2401 63),Z3501⟩,⟨(R u71 Z746 71),Z1818,(R u116 Z2698 116),Z3753⟩,⟨Z1032,Z2035,(R u57 Z2922 57),Z3910⟩⟩,⟨⟨⟨Z334,Z4026,Z334,Z334⟩,(R u92 Z1370 92),(R u101 Z2316 101),Z3310⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4104,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,Z1591,Z2467,Z3569⟩,⟨(R u12 Z775 12),(R u37 (R Z1888 u5 5) 37),Z2762,Z3792⟩,⟨Z1105,(R u121 Z2109 121),(R (R u121 Z2945 121) u122 122),(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3977 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1172 71),Z2191,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u65 Z418 65),Z4050,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1469 u30 30),Z2349,Z3385⟩,⟨⟨Z674,Z4128,Z674,Z674⟩,(R u101 (R u65 Z1692 65) 101),(R u116 (R u114 Z2570 114) 116),Z3654⟩,⟨(R u65 Z849 65),(R u101 Z1932 101),Z2799,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3995,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1209,(R u12 Z2232 12),Z3187⟩,⟨⟨(R u12 Z455 12),Z4068,(R u12 Z455 12),(R u12 Z455 12)⟩,Z1533,Z2373,Z3441⟩,⟨⟨(R u7 Z710 7),Z4151,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u114 Z1757 114),(R u116 (R u114 Z2677 114) 116),Z3712⟩,⟨Z954,Z2011,Z2869,Z3898⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4013,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1253 57),(R Z2274 u76 76),(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R Z519 u27 27),Z4088,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u63 Z1557 63),(R Z2432 u127 127),Z3510⟩,⟨Z758,Z1831,(R u37 Z2710 37),Z3759⟩,⟨(R Z1048 u5 5),Z2060,(R u57 Z2926 57),Z3918⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4031 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1393,Z2325,Z3319⟩,⟨⟨Z605,Z4109,Z605,Z605⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2483,Z3610⟩,⟨Z782,(R u101 Z1896 101),(R Z2776 u50 50),Z3816⟩,⟨(R Z1125 u82 82),(R Z2138 u58 58),(R u57 Z3013 57),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3982 u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1187,Z2217,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z431 65),Z4054,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1487,Z2358,Z3397⟩,⟨⟨Z680,Z4135,Z680,Z680⟩,Z1712,Z2613,Z3663⟩,⟨(R u18 Z869 18),(R u101 Z1939 101),Z2810,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4000 u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1219,(R u12 Z2241 12),Z3194⟩,⟨⟨Z473,Z4072,Z473,Z473⟩,Z1539,Z2379,Z3449⟩,⟨⟨(R u7 Z719 7),(R Z4162 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1773,(R u116 Z2682 116),Z3718⟩,⟨Z970,Z2025,(R Z2883 u64 64),Z3902⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4018,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1276 121),(R u37 Z2285 37),(R u63 Z3237 63)⟩,⟨⟨(R Z541 u76 76),Z4094,(R Z541 u76 76),(R Z541 u76 76)⟩,(R u63 Z1569 63),Z2450,Z3524⟩,⟨(R u12 Z765 12),(R Z1841 u52 52),(R u101 Z2736 101),Z3763⟩,⟨Z1056,(R u57 Z2074 57),(R u121 Z2935 121),Z3923⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z4036 u27 27),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u92 Z1425 92),Z2335,Z3324⟩,⟨⟨Z626,Z4114,Z626,Z626⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2487,Z3616⟩,⟨Z798,(R u101 (R Z1904 u69 69) 101),(R u114 Z2784 114),Z3826⟩,⟨Z1129,(R Z2143 u58 58),(R u121 Z3040 121),Z3964⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
