import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2444573 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (lf 8265006124671490523280) (lf 125907840344261) (lf 66528037642313)) (node (node (lf 95118293049477) (lf 16912539772) (lf 95118293049477) (lf 95118293049477)) (lf 837765199746654370) (lf 778319) (lf 132507192090855)) (node (node (lf 6641530511650192507012) (lf 131953475846196) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1499317) (lf 977398781112287384) (lf 140203706269886)) (node (node (lf 103914386186389) (lf 17047249022) (lf 103914386186389) (lf 103914386186389)) (lf 139100905906333) (lf 140202833862815) (lf 3424565))) (node (node (node (lf 4630618117) (lf 3342711) (lf 4630618117) (lf 4630618117)) (lf 55528894275589) (lf 8486466157489704943750) (lf 15906726059)) (node (node (lf 10805715085) (lf 123155503644696) (lf 10805715085) (lf 10805715085)) (lf 8707709976289488486564) (lf 132506252353741) (lf 111225344864161882050265136)) (node (node (lf 118209782145171) (lf 131953610063926) (lf 118209782145171) (lf 118209782145171)) (lf 1387139475112755220) (lf 68725718605909) (lf 3522821)) (node (node (lf 6375612447) (lf 15302516836) (lf 6375612447) (lf 6375612447)) (lf 96114251522628260181950494) (lf 123710025179297) (lf 3440961))) (node (node (node (lf 73735) (lf 3539325) (lf 73735) (lf 73735)) (lf 125906229436549) (lf 8560262138234951729288) (lf 59930162339885)) (node (node (lf 1269907) (lf 131951865233436) (lf 1269907) (lf 1269907)) (lf 16040452267) (lf 1531274456545656852) (lf 991335)) (node (node (lf 84122774184073) (lf 12885450816) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023607) (lf 123709890978005) (lf 3227927)) (node (node (lf 1318945) (lf 139652204838996) (lf 1318945) (lf 1318945)) (lf 1581121) (lf 1603338648727093284) (lf 3490121))) (node (node (node (lf 10268778629) (lf 13422878792) (lf 10268778629) (lf 10268778629)) (lf 96768164659336) (lf 6241755205) (lf 130307497500845)) (node (node (lf 86321931657363) (lf 131952938975276) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783085) (lf 122060287959238) (lf 208915598770268)) (node (node (lf 87421711769747) (lf 1695939) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472891) (lf 9298167940976811344076) (lf 3178789)) (node (node (lf 106113677910169) (lf 15301804132) (lf 106113677910169) (lf 106113677910169)) (lf 106115489988768) (lf 131407143297191) (lf 3178845)))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 1335429) (lf 1335429)) (lf 2886000675) (lf 125907571875973) (lf 132506789404873)) (node (node (lf 1433745) (lf 94568200896536) (lf 1433745) (lf 1433745)) (lf 1417261) (lf 1827023) (lf 140203907735727)) (node (node (lf 1237015) (lf 102266795671606) (lf 1237015) (lf 1237015)) (lf 1532087) (lf 6376104027) (lf 3195139)) (node (node (lf 121508719763613) (lf 123158724870216) (lf 121508719763613) (lf 121508719763613)) (lf 9298010295745849426076) (lf 9371954918371161129118) (lf 3359031))) (node (node (node (lf 78582687194285503361908741) (lf 3449251) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12148056227) (lf 57729259970569) (lf 62129722712165)) (node (node (lf 14026940553) (lf 10201530392) (lf 14026940553) (lf 14026940553)) (lf 3288719403) (lf 123709085524113) (lf 132507192107241)) (node (node (lf 7896026205551489900678) (lf 105565599039546) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4228325431) (lf 68725987057749) (lf 3227913)) (node (node (lf 6375596055) (lf 16107823216) (lf 6375596055) (lf 6375596055)) (lf 106115691372703) (lf 1013431976714764496) (lf 3547567))) (node (node (node (lf 1122439) (lf 10201653272) (lf 1122439) (lf 1122439)) (lf 10847144907794593103878) (lf 1695949) (lf 132507057873069)) (node (node (lf 46730922074131) (lf 98967589650476) (lf 46730922074131) (lf 46730922074131)) (lf 8781505959783715651750) (lf 120960776315076) (lf 1040471)) (node (node (lf 119307280507017) (lf 13893107776) (lf 119307280507017) (lf 119307280507017)) (lf 66524279119897) (lf 121510733455517) (lf 3473689)) (node (node (lf 53330676293663) (lf 131955757547606) (lf 53330676293663) (lf 53330676293663)) (lf 1441187619047669808) (lf 129757943210180) (lf 3244363))) (node (node (node (lf 110511187435657) (lf 14228185172) (lf 110511187435657) (lf 110511187435657)) (lf 127555161342088) (lf 7315496973) (lf 8855504637150434525356)) (node (node (lf 117108525670547) (lf 102266661453876) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607919) (lf 122060220711062) (lf 16980476124)) (node (node (lf 120407194820755) (lf 14362894422) (lf 120407194820755) (lf 120407194820755)) (lf 103916399599773) (lf 9298154428528259072156) (lf 3326251)) (node (node (lf 106113677893785) (lf 15436021862) (lf 106113677893785) (lf 106113677893785)) (lf 1614019) (lf 1071984270166769830) (lf 3244383)))) (node (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (lf 1368227) (lf 7822338331541218279556) (lf 16175145189)) (node (node (lf 1187857) (lf 105563317338136) (lf 1187857) (lf 1187857)) (lf 59926672416805) (lf 62128917192781) (lf 8855513644349823500462)) (node (node (lf 47830836387863) (lf 109963377180726) (lf 47830836387863) (lf 47830836387863)) (lf 1532051) (lf 14967087323) (lf 3285391)) (node (node (lf 8117288054694580748428) (lf 13422755912) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738356244511) (lf 12986944728738600452128) (lf 3440955))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (lf 11611185285) (lf 12101532526851584983048) (lf 68726792478765)) (node (node (lf 7674638256168252833928) (lf 98966515908636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468971) (lf 8265082710607389065360) (lf 132507057660081)) (node (node (lf 18143619751945) (lf 116560715481146) (lf 18143619751945) (lf 18143619751945)) (lf 12819292311) (lf 68725987057693) (lf 3244301)) (node (node (lf 14966595743) (lf 17047347326) (lf 14966595743) (lf 14966595743)) (lf 140200551866551) (lf 1013430876934635680) (lf 3342661))) (node (node (node (lf 1122313) (lf 12214255623) (lf 1122313) (lf 1122313)) (lf 15503581351) (lf 1794255) (lf 139104396091621)) (node (node (lf 29139004497941) (lf 13087637548) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446959) (lf 990910679573102740) (lf 712759)) (node (node (lf 972861642219094152) (lf 125357211287616) (lf 972861642219094152) (lf 972861642219094152)) (lf 172627486793770) (lf 123709890928797) (lf 3277083)) (node (node (lf 53330676293661) (lf 125359358771296) (lf 53330676293661) (lf 53330676293661)) (lf 1441187618644951072) (lf 129757741613220) (lf 3178833))) (node (node (node (lf 1155085) (lf 15301927012) (lf 1155085) (lf 1155085)) (lf 32438747504683) (lf 15906513101) (lf 1957999)) (node (node (lf 117108525703317) (lf 109963242962996) (lf 117108525703317) (lf 117108525703317)) (lf 106114751766673) (lf 123709622509769) (lf 2089087)) (node (node (lf 18143888236565) (lf 15436636262) (lf 18143888236565) (lf 18143888236565)) (lf 106115557138589) (lf 69825498701915) (lf 3457327)) (node (node (lf 123708011454621) (lf 138554572243056) (lf 123708011454621) (lf 123708011454621)) (lf 55530505183301) (lf 66527500755045) (lf 3408225)))) (node (node (node (node (lf 872488965) (lf 3506545) (lf 872488965) (lf 872488965)) (lf 55528357404707) (lf 98531217821735768159698950) (lf 1925227)) (node (node (lf 5435957257) (lf 10201194520) (lf 5435957257) (lf 5435957257)) (lf 130304812916909) (lf 101553901283135817486237712) (lf 62129722499121)) (node (node (lf 118207768879251) (lf 117659958689846) (lf 118207768879251) (lf 118207768879251)) (lf 169328549208100) (lf 1810525) (lf 3416479)) (node (node (lf 1302559) (lf 14228774996) (lf 1302559) (lf 1302559)) (lf 69823350956087) (lf 1585320401323032608) (lf 3326271))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (lf 15369281669) (lf 128107668906183) (lf 68727060930637)) (node (node (lf 10134659219) (lf 116558702215196) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 186923151433796) (lf 1085498367919390896)) (node (node (lf 10330428900450345598996) (lf 131953878499386) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35737953558581) (lf 68725718491165) (lf 3260687)) (node (node (lf 12819095703) (lf 126458065109076) (lf 12819095703) (lf 12819095703)) (lf 140200551833759) (lf 57731139018789) (lf 3342663))) (node (node (node (lf 9740205138888510980100) (lf 12886007872) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8486322024707295297670) (lf 1925339) (lf 139104396091565)) (node (node (lf 46732801155093) (lf 117659287601196) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446929) (lf 122610110881991) (lf 2072701)) (node (node (lf 32437673631771) (lf 138551351017536) (lf 32437673631771) (lf 32437673631771)) (lf 105016045559963) (lf 139103053717709) (lf 3440925)) (node (node (lf 53330676293649) (lf 138553498501216) (lf 53330676293649) (lf 53330676293649)) (lf 106115624304816) (lf 13208364209916567142438) (lf 3490133))) (node (node (node (lf 9887797121270329483268) (lf 16107233392) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 58827831894059) (lf 15906611405) (lf 69826572574823)) (node (node (lf 99516339626117) (lf 117659824472116) (lf 99516339626117) (lf 99516339626117)) (lf 16174817457) (lf 123709622493337) (lf 17114710238)) (node (node (lf 10478164982626875818004) (lf 1597560) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 139101174472861) (lf 105785658223678075989245982) (lf 3309873)) (node (node (lf 123708011454609) (lf 139654889193596) (lf 123708011454609) (lf 123708011454609)) (lf 55531042021381) (lf 66527500755017) (lf 3539297))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506533) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1335331) (lf 112713432342661) (lf 132506789404901)) (node (node (lf 253969) (lf 17046683655) (lf 253969) (lf 253969)) (lf 1053937981860438178) (lf 909391) (lf 140203907735787)) (node (node (lf 7822230220957885309074) (lf 12080578612) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1532085) (lf 1008925627905540248) (lf 140203706269886)) (node (node (lf 121506572230797) (lf 13422420040) (lf 121506572230797) (lf 121506572230797)) (lf 7084401006900703232156) (lf 140202699612375) (lf 3473717))) (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (lf 10773132750418740527108) (lf 1646665) (lf 16040943787)) (node (node (lf 11879456909) (lf 125354526933016) (lf 11879456909) (lf 11879456909)) (lf 8707655931444491223180) (lf 123709085556881) (lf 13577312605488510795824)) (node (node (lf 118209782210711) (lf 12214796342) (lf 118209782210711) (lf 118209782210711)) (lf 103915996881045) (lf 51133398294557) (lf 3547567)) (node (node (lf 2080595991) (lf 15435874383) (lf 2080595991) (lf 2080595991)) (lf 106115691405495) (lf 123709890961617) (lf 3473729))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (lf 8412526040113556504708) (lf 8560262142083443769480) (lf 68726792233005)) (node (node (lf 1220629) (lf 10469965852) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 121510599237829) (lf 991319)) (node (node (lf 119307280507029) (lf 13087801408) (lf 119307280507029) (lf 119307280507029)) (lf 66524279136281) (lf 139103322218715) (lf 3277079)) (node (node (lf 18144022470681) (lf 123159664394326) (lf 18144022470681) (lf 18144022470681)) (lf 35738356228145) (lf 1603340847750348836) (lf 3539273))) (node (node (node (lf 110511187370117) (lf 1105999) (lf 110511187370117) (lf 110511187370117)) (lf 127555161342116) (lf 7315497029) (lf 139104127393965)) (node (node (lf 99516071190675) (lf 11543707692) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849709) (lf 122060287959190) (lf 208915598770268)) (node (node (lf 102815008792731) (lf 14227767363) (lf 102815008792731) (lf 102815008792731)) (lf 103916399665325) (lf 8265136760400524181660) (lf 3195173)) (node (node (lf 123705863954585) (lf 138553766936676) (lf 123705863954585) (lf 123705863954585)) (lf 1597507) (lf 130857454854342) (lf 3244381)))) (node (node (node (node (lf 1597573) (lf 3260783) (lf 1597573) (lf 1597573)) (lf 11208532131) (lf 125908377247941) (lf 16175145191)) (node (node (lf 1433735) (lf 98966247473176) (lf 1433735) (lf 1433735)) (lf 26941055131661) (lf 1958095) (lf 140203773485287)) (node (node (lf 30238247673875) (lf 105565330604086) (lf 30238247673875) (lf 30238247673875)) (lf 1499299) (lf 6241869851) (lf 3227907)) (node (node (lf 121508719730837) (lf 125357748158536) (lf 121508719730837) (lf 121508719730837)) (lf 1564735) (lf 1843297) (lf 3227961))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (lf 15369281699) (lf 57729796874249) (lf 68727060930667)) (node (node (lf 11879587985) (lf 138548666662936) (lf 11879587985) (lf 11879587985)) (lf 4228259887) (lf 132505178546321) (lf 132507192107217)) (node (node (lf 7896026205551422750854) (lf 13087752250) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4228309015) (lf 53332555767837) (lf 3326217)) (node (node (lf 6375858207) (lf 983119) (lf 6375858207) (lf 6375858207)) (lf 140200686117047) (lf 1013431976714764448) (lf 3178821))) (node (node (node (lf 1237127) (lf 11543830572) (lf 1237127) (lf 1237127)) (lf 12282290339) (lf 1679555) (lf 139104127639781)) (node (node (lf 46731190509587) (lf 100067101294636) (lf 46731190509587) (lf 46731190509587)) (lf 1450033) (lf 120960776315028) (lf 1040439)) (node (node (lf 88520954912905) (lf 116561118134336) (lf 88520954912905) (lf 88520954912905)) (lf 66524816023577) (lf 139103053766813) (lf 3490073)) (node (node (lf 35736342732825) (lf 14362280022) (lf 35736342732825) (lf 35736342732825)) (lf 1441187619047669792) (lf 129757943210148) (lf 3260747))) (node (node (node (lf 13490069641) (lf 14362001415) (lf 13490069641) (lf 13490069641)) (lf 127555161325704) (lf 100344827939109294114897932) (lf 9298240007368015970476)) (node (node (lf 117110136283283) (lf 105565196386356) (lf 117110136283283) (lf 117110136283283)) (lf 12953460909) (lf 123709622509781) (lf 16980476092)) (node (node (lf 837756402579759250) (lf 15033983072) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021037) (lf 9298167940976408625308) (lf 3440941)) (node (node (lf 123705863938201) (lf 138553901154406) (lf 123705863938201) (lf 123705863938201)) (lf 1630403) (lf 130857387475110) (lf 3277151)))) (node (node (node (node (lf 1597603) (lf 3441009) (lf 1597603) (lf 1597603)) (lf 1400995) (lf 8412634141899923931268) (lf 15638241481)) (node (node (lf 1140957193) (lf 10201096216) (lf 1140957193) (lf 1140957193)) (lf 11068532859376786292772) (lf 62128917192777) (lf 9372026984762365821102)) (node (node (lf 47832447000599) (lf 12214460470) (lf 47832447000599) (lf 47832447000599)) (lf 837769598329962642) (lf 14832853147) (lf 3293443)) (node (node (lf 8117414157133615939732) (lf 138551887888456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823350956091) (lf 1585320401457348640) (lf 3473723))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (lf 15369347237) (lf 12101532530700077023240) (lf 68727060930661)) (node (node (lf 1204243) (lf 100066027552796) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 8855378520966094717072) (lf 1085498367919587536)) (node (node (lf 31338296188949) (lf 117660227125306) (lf 31338296188949) (lf 31338296188949)) (lf 12282290327) (lf 68725718556749) (lf 3162383)) (node (node (lf 10671579287) (lf 117661971955796) (lf 10671579287) (lf 10671579287)) (lf 140200551866543) (lf 1876069) (lf 3211591))) (node (node (node (lf 40133852209157) (lf 12214919222) (lf 40133852209157) (lf 40133852209157)) (lf 15503646887) (lf 1925327) (lf 132507057823949)) (node (node (lf 46731190542357) (lf 109962706092076) (lf 46731190542357) (lf 46731190542357)) (lf 35737416605713) (lf 1761367) (lf 13798732086665336766518)) (node (node (lf 972865490711134344) (lf 126456722931776) (lf 972865490711134344) (lf 972865490711134344)) (lf 172627486793754) (lf 139103322218701) (lf 3326235)) (node (node (lf 35736342700049) (lf 126458870415456) (lf 35736342700049) (lf 35736342700049)) (lf 106115691421873) (lf 1062977070777794724) (lf 3391829))) (node (node (node (lf 24740957888517) (lf 15435874311) (lf 24740957888517) (lf 24740957888517)) (lf 32438613270563) (lf 14832738501) (lf 62129856929895)) (node (node (lf 99516071190661) (lf 12080242740) (lf 99516071190661) (lf 99516071190661)) (lf 132504104607917) (lf 123709622509721) (lf 8523604031)) (node (node (lf 51129237069845) (lf 16107044931) (lf 51129237069845) (lf 51129237069845)) (lf 139101174472885) (lf 69825498701911) (lf 3178801)) (node (node (lf 106113677861009) (lf 139654083887216) (lf 106113677861009) (lf 106113677861009)) (lf 55531042054213) (lf 57731273498697) (lf 3440993)))) (node (node (node (node (lf 2483101701) (lf 3228023) (lf 2483101701) (lf 2483101701)) (lf 55528894275619) (lf 127008023060679) (lf 7315742763)) (node (node (lf 3288604689) (lf 13892780056) (lf 3288604689) (lf 3288604689)) (lf 130304812884133) (lf 123709085556937) (lf 62129454063665)) (node (node (lf 100615985504407) (lf 123157516910646) (lf 100615985504407) (lf 100615985504407)) (lf 169328549208084) (lf 53332555817045) (lf 3449251)) (node (node (lf 2214846491) (lf 14362001487) (lf 2214846491) (lf 2214846491)) (lf 69823350956079) (lf 123710025212121) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (lf 99517413499013) (lf 8560262142083443769540) (lf 68727060930605)) (node (node (lf 1220755) (lf 117658213859356) (lf 1220755) (lf 1220755)) (lf 16040468655) (lf 186923151433748) (lf 1085498367650955440)) (node (node (lf 10330428900450345598984) (lf 12483231802) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 31339772813337) (lf 105180088500219139439820828) (lf 3326223)) (node (node (lf 14966579351) (lf 131955623329876) (lf 14966579351) (lf 14966579351)) (lf 7084410014100092207262) (lf 59930162274341) (lf 3408201))) (node (node (node (lf 84122371432581) (lf 1597447) (lf 84122371432581) (lf 84122371432581)) (lf 11879637129) (lf 1053962173398220994) (lf 132507057627309)) (node (node (lf 46731190509573) (lf 123156845821996) (lf 46731190509573) (lf 46731190509573)) (lf 11215908654132681342992) (lf 122610110881943) (lf 208915598770268)) (node (node (lf 32437539397651) (lf 139650862661696) (lf 32437539397651) (lf 32437539397651)) (lf 855787295844155546) (lf 121510330736797) (lf 3473693)) (node (node (lf 88521357631641) (lf 139653010145376) (lf 88521357631641) (lf 88521357631641)) (lf 106115624304800) (lf 131407277777095) (lf 3539285))) (node (node (node (lf 95117487743109) (lf 983047) (lf 95117487743109) (lf 95117487743109)) (lf 10994736874783114616866) (lf 8707854109071898083468) (lf 62129856897071)) (node (node (lf 117108525670533) (lf 123157382692916) (lf 117108525670533) (lf 117108525670533)) (lf 16174686353) (lf 119311307448473) (lf 17114710206)) (node (node (lf 10478164982626875817996) (lf 16912449603) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 103915996946589) (lf 123710025195735) (lf 3326257)) (node (lf 7084274890716363292816) (lf 97926090784102505085681668) (lf 66528037642341) (lf 3375461))))) (node (node (node (node (node (lf 1106053) (lf 3539301) (lf 1106053) (lf 1106053)) (lf 2617548835) (lf 125908377215173) (lf 128108608659657)) (node (node (lf 9961593105864873607174) (lf 17046757502) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944578930204834) (lf 1712335) (lf 140203907735783)) (node (node (lf 7822230220957683957892) (lf 138550545711156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1482915) (lf 1008925627771322520) (lf 3162371)) (node (node (lf 121508719730843) (lf 116561655005256) (lf 121508719730843) (lf 121508719730843)) (lf 9298023808194401697948) (lf 140202699579551) (lf 3506485))) (node (node (node (lf 4630683653) (lf 3408249) (lf 4630683653) (lf 4630683653)) (lf 10773348923200854310916) (lf 44535120453641) (lf 130857723322538)) (node (node (lf 10805715081) (lf 126454038577176) (lf 10805715081) (lf 10805715081)) (lf 8707709976289488486540) (lf 132505178579089) (lf 13577312605488242360368)) (node (node (lf 6715326495144419672198) (lf 138550679928886) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366241058964) (lf 68725718605853) (lf 3178761)) (node (node (lf 4228112411) (lf 15436734566) (lf 4228112411) (lf 4228112411)) (lf 140200686117051) (lf 123709890896033) (lf 3506497))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (lf 1368103) (lf 8560262142083443753096) (lf 132507057873125)) (node (node (lf 15944596496403) (lf 138548935098396) (lf 15944596496403) (lf 15944596496403)) (lf 16040452263) (lf 121510599237781) (lf 991287)) (node (node (lf 88520954929289) (lf 109964048269376) (lf 88520954929289) (lf 88520954929289)) (lf 35737953542169) (lf 123709890977949) (lf 3408153)) (node (node (lf 35736342749213) (lf 125358687682646) (lf 35736342749213) (lf 35736342749213)) (lf 35738356162593) (lf 13134568226422339960868) (lf 3162443))) (node (node (node (lf 13490004101) (lf 1695879) (lf 13490004101) (lf 13490004101)) (lf 1044931881714614408) (lf 5167947789) (lf 9298240007368016167116)) (node (node (lf 117108257235091) (lf 139649520484396) (lf 117108257235091) (lf 117108257235091)) (lf 12953460911) (lf 118761685827734) (lf 208915598770268)) (node (node (lf 120407060603027) (lf 14228676692) (lf 120407060603027) (lf 120407060603027)) (lf 103916399665309) (lf 9298167940976811344028) (lf 3309861)) (node (node (lf 123708011454623) (lf 139653278580836) (lf 123708011454623) (lf 123708011454623)) (lf 565315) (lf 130857454854310) (lf 3277149)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (lf 11476967587) (lf 117111747289221) (lf 15638257865)) (node (node (lf 1433759) (lf 100065759117336) (lf 1433759) (lf 1433759)) (lf 24741897609229) (lf 1712209) (lf 140203773485231)) (node (node (lf 47830433718291) (lf 12214362166) (lf 47830433718291) (lf 47830433718291)) (lf 1499283) (lf 6376087579) (lf 3252619)) (node (node (lf 121508719730829) (lf 126457259802696) (lf 121508719730829) (lf 121508719730829)) (lf 35738356244535) (lf 53332690051105) (lf 3277113))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (lf 125905692565667) (lf 12101532530700077023300) (lf 68726792478821)) (node (node (lf 14027071633) (lf 139648178307096) (lf 14027071633) (lf 14027071633)) (lf 7449485359) (lf 132506252353681) (lf 132507192107185)) (node (node (lf 1253401) (lf 109963645616186) (lf 1253401) (lf 1253401)) (lf 11437260579666835849238) (lf 68725987057741) (lf 3178765)) (node (node (lf 10805829783) (lf 1695864) (lf 10805829783) (lf 10805829783)) (lf 140200686117039) (lf 1013431976714698912) (lf 3195205))) (node (node (node (lf 1368199) (lf 12080021511) (lf 1368199) (lf 1368199)) (lf 15503515811) (lf 1794253) (lf 130307900350637)) (node (node (lf 46732801122323) (lf 102266124582956) (lf 46732801122323) (lf 46732801122323)) (lf 35737416622125) (lf 118761551593620) (lf 843863)) (node (node (lf 720660063086346376) (lf 117660629778496) (lf 720660063086346376) (lf 720660063086346376)) (lf 11511308769138242387992) (lf 123709890928845) (lf 3522841)) (node (node (lf 53328528777241) (lf 138552827412566) (lf 53328528777241) (lf 53328528777241)) (lf 1441187619047604256) (lf 1062977070777794724) (lf 3342667))) (node (node (node (lf 13490135177) (lf 14362402902) (lf 13490135177) (lf 13490135177)) (lf 1400875) (lf 14027432133) (lf 9298226494919463764140)) (node (node (lf 86321931657349) (lf 12080144436) (lf 86321931657349) (lf 86321931657349)) (lf 11879686289) (lf 119311441764553) (lf 16980345020)) (node (node (lf 981886983952621714) (lf 15302418532) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100906021021) (lf 1826911) (lf 3457325)) (node (node (lf 106113677893777) (lf 139653412798566) (lf 106113677893777) (lf 106113677893777)) (lf 1613893) (lf 1908841) (lf 3318163)))) (node (node (node (node (lf 873787397950718084) (lf 3457393) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351717) (lf 8412670172895966150788) (lf 16175145161)) (node (node (lf 2214731785) (lf 13087473688) (lf 2214731785) (lf 2214731785)) (lf 11068532857727317475340) (lf 53331750363153) (lf 9372022478413690945710)) (node (node (lf 84023517546408279781031942) (lf 13893025846) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1482805) (lf 14967070875) (lf 3326211)) (node (node (lf 8117414155484147122316) (lf 139651399532616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738356211759) (lf 12986944728738600452128) (lf 3522875))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (lf 12148056197) (lf 12101532530700077006856) (lf 62129722662989)) (node (node (lf 1812111379) (lf 105563585773596) (lf 1812111379) (lf 1812111379)) (lf 91277957943850287122169894) (lf 1744981) (lf 1085498367919587504)) (node (node (lf 84626873552489231146975240) (lf 123157785346106) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 105015642742935) (lf 51132995575837) (lf 3211535)) (node (node (lf 12819095707) (lf 123159530176596) (lf 12819095707) (lf 12819095707)) (lf 140200551866527) (lf 59930430971973) (lf 3227975))) (node (node (node (lf 40133852274697) (lf 12483354682) (lf 40133852274697) (lf 40133852274697)) (lf 127005875298467) (lf 1794243) (lf 132507057823917)) (node (node (lf 29138736029701) (lf 13892943916) (lf 29138736029701) (lf 29138736029701)) (lf 62126769446957) (lf 6376054807) (lf 8121032761)) (node (node (lf 972865490711117960) (lf 131954281152576) (lf 972865490711117960) (lf 972865490711117960)) (lf 172627285327898) (lf 123709890863261) (lf 3375389)) (node (node (lf 53328528744465) (lf 131956428636256) (lf 53328528744465) (lf 53328528744465)) (lf 106115691421857) (lf 1892455) (lf 3424597))) (node (node (node (lf 42334217805837) (lf 15436144742) (lf 42334217805837) (lf 42334217805837)) (lf 58826892337187) (lf 15906480325) (lf 69826572574827)) (node (node (lf 117108257235077) (lf 13893009460) (lf 117108257235077) (lf 117108257235077)) (lf 132503030833297) (lf 119311441666201) (lf 1720444884026638398)) (node (node (lf 51129237020685) (lf 16107724912) (lf 51129237020685) (lf 51129237020685)) (lf 106115557073053) (lf 53332690001951) (lf 3211569)) (node (node (lf 123705863905425) (lf 16912449656) (lf 123705863905425) (lf 123705863905425)) (lf 55530236715013) (lf 66528037642343) (lf 3490145)))) (node (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (lf 55528894341157) (lf 7896134315035445444742) (lf 1630363545496281130)) (node (node (lf 5436088337) (lf 116558433779736) (lf 5436088337) (lf 5436088337)) (lf 130304812884109) (lf 132505178579145) (lf 13577312605488510992464)) (node (node (lf 118208171548823) (lf 125356540198966) (lf 118208171548823) (lf 118208171548823)) (lf 1387139475112755220) (lf 68725987057755) (lf 3482023)) (node (node (lf 2214846487) (lf 14362992726) (lf 2214846487) (lf 2214846487)) (lf 34638576148527) (lf 123710025212113) (lf 3375425))) (node (node (node (lf 7231862348606289805445) (lf 3473789) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229502117) (lf 7969930299079227113608) (lf 68726792429645)) (node (node (lf 10403111059) (lf 123155772080156) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 186922681532436) (lf 1085497268139327664)) (node (node (lf 10330428900450345582600) (lf 138550948364346) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279136309) (lf 105181121531399715726917660) (lf 3162391)) (node (node (lf 14966841503) (lf 14228062292) (lf 14966841503) (lf 14966841503)) (lf 9371810785588751483038) (lf 1603340847951945796) (lf 3424585))) (node (node (node (lf 9731907717) (lf 1105987) (lf 9731907717) (lf 9731907717)) (lf 11879620745) (lf 1679437) (lf 139104127590605)) (node (node (lf 46732801187861) (lf 125355869110316) (lf 46732801187861) (lf 46732801187861)) (lf 11216124826914795126800) (lf 119311441649815) (lf 25502392428)) (node (node (lf 50031738724379) (lf 13423370312) (lf 50031738724379) (lf 50031738724379)) (lf 106115557187757) (lf 139103053717661) (lf 3490077)) (node (node (lf 106113677910173) (lf 126459138850916) (lf 106113677910173) (lf 106113677910173)) (lf 869299194305052832) (lf 131407277777063) (lf 3359063))) (node (node (node (lf 112709673787525) (lf 1106040) (lf 112709673787525) (lf 112709673787525)) (lf 129204361732267) (lf 663631) (lf 69826572574767)) (node (node (lf 117110136348821) (lf 125356405981236) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607889) (lf 123709622395033) (lf 17114579134)) (node (node (lf 10478164982626875768844) (lf 16913031292) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 139100905971885) (lf 140202833862875) (lf 3375413)) (node (lf 8264866511433774596240) (lf 97926681079912863791333380) (lf 62129454227529) (lf 3391845))))) (node (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (lf 2885984291) (lf 117111478853765) (lf 15638257893)) (node (node (lf 1302673) (lf 85772107743256) (lf 1302673) (lf 1302673)) (lf 1053944579064422562) (lf 1695943) (lf 132507192058031)) (node (node (lf 7822230220957885309060) (lf 139650057355316) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1482899) (lf 1794139) (lf 3187075)) (node (node (lf 103914654638229) (lf 117661166649416) (lf 103914654638229) (lf 103914654638229)) (lf 9298023808194401632412) (lf 8265145767599913156766) (lf 3522869))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (lf 11611185315) (lf 44535120437257) (lf 1941613)) (node (node (lf 11879456905) (lf 131951596797976) (lf 11879456905) (lf 11879456905)) (lf 8707709976289488437388) (lf 132506252353737) (lf 13577312604388730732592)) (node (node (lf 7895918115861830975622) (lf 139650191573046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499191) (lf 53332555767885) (lf 3211529)) (node (node (lf 4228112407) (lf 16107044943) (lf 4228112407) (lf 4228112407)) (lf 106115691372719) (lf 123709622460577) (lf 3522881))) (node (node (node (lf 581639) (lf 10200743943) (lf 581639) (lf 581639)) (lf 30239724199971) (lf 12175328519692063703106) (lf 139104396091627)) (node (node (lf 29138736029715) (lf 139648446742556) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 121510330671253) (lf 1040487)) (node (node (lf 119307817394327) (lf 12885549120) (lf 119307817394327) (lf 119307817394327)) (lf 66524816023605) (lf 139103053766869) (lf 3424537)) (node (node (lf 35736342749209) (lf 126458199326806) (lf 35736342749209) (lf 35736342749209)) (lf 11806208975238511067168) (lf 130307766132933) (lf 3195211))) (node (node (node (lf 10268844169) (lf 14227767303) (lf 10268844169) (lf 10268844169)) (lf 127554490237064) (lf 7315628109) (lf 9298240007368016167084)) (node (node (lf 99516339626131) (lf 100067638165556) (lf 99516339626131) (lf 99516339626131)) (lf 16174686383) (lf 999917878962077846) (lf 139104127525053)) (node (node (lf 120409073885339) (lf 14362001475) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021045) (lf 9298167940976811278492) (lf 3227943)) (node (node (lf 88521223381137) (lf 131956831289446) (lf 88521223381137) (lf 88521223381137)) (lf 581699) (lf 127558852591782) (lf 3211615)))) (node (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (lf 11476983971) (lf 125908377182341) (lf 132506789388489)) (node (node (lf 927837191354318982) (lf 102264782405656) (lf 927837191354318982) (lf 927837191354318982)) (lf 59926403964965) (lf 53331750395977) (lf 140203773452463)) (node (node (lf 30238650343447) (lf 13087719478) (lf 30238650343447) (lf 30238650343447)) (lf 1532067) (lf 1558297154291458074) (lf 3260675)) (node (node (lf 6936696433977169445004) (lf 131954818023496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738356244527) (lf 1585320401457348688) (lf 3359035))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (lf 12148121765) (lf 12101424440460528091144) (lf 59930565189677)) (node (node (lf 14027202705) (lf 94568469331996) (lf 14027202705) (lf 14027202705)) (lf 3154468903) (lf 8855446076609906966728) (lf 132507057856721)) (node (node (lf 13745439023113) (lf 13893058618) (lf 13745439023113) (lf 13745439023113)) (lf 12819292327) (lf 53332555702301) (lf 3195149)) (node (node (lf 12819112095) (lf 17046683727) (lf 12819112095) (lf 12819112095)) (lf 140200686117023) (lf 1013431976446263456) (lf 3227973))) (node (node (node (lf 1630343) (lf 12080701492) (lf 1630343) (lf 1630343)) (lf 12282355879) (lf 1925325) (lf 139104127639725)) (node (node (lf 15944596496389) (lf 105564659515436) (lf 15944596496389) (lf 15944596496389)) (lf 62125695688749) (lf 120960574849172) (lf 843831)) (node (node (lf 972865490711134356) (lf 123158187999296) (lf 972865490711134356) (lf 972865490711134356)) (lf 1531963) (lf 139103322218709) (lf 3195163)) (node (node (lf 35736342732817) (lf 139652339056726) (lf 35736342732817) (lf 35736342732817)) (lf 11806208975238511067168) (lf 127558718357668) (lf 3457357))) (node (node (node (lf 7379382255801213173892) (lf 15033491552) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 25841543503907) (lf 14832771277) (lf 9298240007367613317292)) (node (node (lf 99516339658901) (lf 13087703092) (lf 99516339658901) (lf 99516339658901)) (lf 16174686381) (lf 119311441764505) (lf 139104060407996)) (node (node (lf 1286173) (lf 15435874371) (lf 1286173) (lf 1286173)) (lf 106115557138605) (lf 53332690034775) (lf 3522861)) (node (node (lf 123705863938193) (lf 16107110512) (lf 123705863938193) (lf 123705863938193)) (lf 46734412161093) (lf 62129454243941) (lf 3342687)))) (node (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (lf 29140078338083) (lf 1630279) (lf 1080992019110461640)) (node (node (lf 3288473609) (lf 109961363914776) (lf 3288473609) (lf 3288473609)) (lf 11068532859376786243596) (lf 62128917192721) (lf 1974385)) (node (node (lf 100615582834835) (lf 116560447045686) (lf 100615582834835) (lf 100615582834835)) (lf 31339638464533) (lf 122060556427418) (lf 3350935)) (node (node (lf 8117414157133615890572) (lf 14227767375) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738356211743) (lf 1585320401457250336) (lf 3277119))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (lf 15369412773) (lf 119311039013063) (lf 62129722662957)) (node (node (lf 1812127763) (lf 109961632350236) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 51132995510293) (lf 8892402629997261095088)) (node (node (lf 10330320810210796666888) (lf 126456320278586) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104465886920854) (lf 68725718556701) (lf 3244303)) (node (node (lf 14966579355) (lf 125358553464916) (lf 14966579355) (lf 14966579355)) (lf 140200551833775) (lf 59930430971941) (lf 3260743))) (node (node (node (lf 9739988966106397196292) (lf 12885426183) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 127005875364007) (lf 1925315) (lf 139104396091597)) (node (node (lf 46730922074117) (lf 116559775957036) (lf 46730922074117) (lf 46730922074117)) (lf 62125695672337) (lf 1540282755446259734) (lf 206716307046456)) (node (node (lf 1269787) (lf 12885884992) (lf 1269787) (lf 1269787)) (lf 105016045559979) (lf 139103322218653) (lf 3391773)) (node (node (lf 53330676293657) (lf 15033368672) (lf 53330676293657) (lf 53330676293657)) (lf 869299194305052832) (lf 7449927751) (lf 3473749))) (node (node (node (lf 9887797112474236461060) (lf 16107044871) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 58827831877675) (lf 13758931085) (lf 62129856929839)) (node (node (lf 117110136316053) (lf 116560312827956) (lf 117110136316053) (lf 117110136316053)) (lf 12953460881) (lf 123709622493385) (lf 140203773386943)) (node (node (lf 10477894764999764770828) (lf 983107) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 139101174472877) (lf 69825498701855) (lf 3244337)) (node (node (lf 123708011454617) (lf 17046683768) (lf 123708011454617) (lf 123708011454617)) (lf 55531042086981) (lf 62129454243913) (lf 3514795)))) (node (node (node (node (lf 2483134469) (lf 3277175) (lf 2483134469) (lf 2483134469)) (lf 55528357404677) (lf 8486430125394151096454) (lf 16040960235)) (node (node (lf 5436219409) (lf 117657945423896) (lf 5436219409) (lf 5436219409)) (lf 6936768500368374268044) (lf 114912724066449) (lf 13577312605488510992432)) (node (node (lf 118209782161559) (lf 126456051843126) (lf 118209782161559) (lf 118209782161559)) (lf 169328347742228) (lf 53332555816989) (lf 3514795)) (node (node (lf 4228128799) (lf 15034081376) (lf 4228128799) (lf 4228128799)) (lf 34638576148511) (lf 123710025212065) (lf 3408193))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (lf 125905692565637) (lf 8560226109437932765320) (lf 68726792429613)) (node (node (lf 1237139) (lf 126454307012636) (lf 1237139) (lf 1237139)) (lf 12819226795) (lf 1531274456545656852) (lf 1040505)) (node (node (lf 88520954929301) (lf 139650460008506) (lf 88520954929301) (lf 88520954929301)) (lf 35737953558553) (lf 105181121517887267174711324) (lf 3211543)) (node (node (lf 8191210140627843104918) (lf 138552693194836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9371806279240076607646) (lf 1603340847951945764) (lf 3457353))) (node (node (node (lf 110510650499205) (lf 1597575) (lf 110510650499205) (lf 110510650499205)) (lf 15637717129) (lf 6241787981) (lf 139104127590573)) (node (node (lf 46732801122309) (lf 126455380754476) (lf 46732801122309) (lf 46732801122309)) (lf 11879702701) (lf 122609976533143) (lf 25502392412)) (node (node (lf 10404368998033204142098) (lf 1597519) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557187741) (lf 139103053652125) (lf 3522845)) (node (node (lf 123705863954589) (lf 131956697071716) (lf 123705863954589) (lf 123705863954589)) (lf 106115624206496) (lf 128108608413863) (lf 3539291))) (node (node (node (lf 95118293082253) (lf 16912449543) (lf 95118293082253) (lf 95118293082253)) (lf 129205167038635) (lf 647239) (lf 110621361574202983892762670)) (node (node (lf 117110136283269) (lf 126455917625396) (lf 117110136283269) (lf 117110136283269)) (lf 8855301943827497320592) (lf 1008925627905638600) (lf 140203706269886)) (node (node (lf 103914654638235) (lf 17046683715) (lf 103914654638235) (lf 103914654638235)) (lf 139100905971869) (lf 140202833862871) (lf 3391797)) (node (lf 8265006124671624773784) (lf 117111747322053) (lf 66527500738633) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p2444573 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ece2f686d68f931f242234bb183960f2a5d7c6c5124d2eb608f84e497570fcc2fe85c49723075c09c40bd817a2e425d4c0dd17412e9e31b85be974b14ac25d4ba387e612f25d0c52b173f0fcc2604b9d83ae0f2a5cdc2330b952e662fd8b97843a1c625cac6c113d92e4e30385ca8eff036425e471986321dfc38c88250dad1f9610e8b350b791f2e51c86d68e23102c2e842bd8fca111c38887ca841f0af41078286972306cc0b64b8f8dae04e44168b8d8fee1d2a5c5c4090b9d2e263c0871b8e3620ec3714b5b8c0e2d6a5c3cb650472099c2e585cf08ea00c42084a6583c629925c2c11f029e054c0168a789707106c30285e697030b5431d8b7c96ff181c1314b7d871a1b745bdca4d07912de63fe85be96ef075c5baca910db92dce2fc8a1b94360c625b8c547099d1f7642287dc96df11e4310845a96db07cc17b83de8f2f02141d08739101a1e5a50eca1d0db92dae11c826696d30dcc3764b67880a18142e74b658472103c2e74b638d0a178c37c857f08392d86345864b0bca1bec31285cb049a09441d2823305012d7e2bd84e096bb07041e54a6f94de1e3a5adc22b0b952d66173808e8bf32d642fc88c096b31b5c2f685f50c0222fc45b86c30d8a22ec4598b558836094c2f345f98dae17e45aa88b696af03d4266406380c6101c2204b558bda1afc36086c30d8a231c45f88bb11661a1420d82530bd117e636b85ed0bf222fc35f86c5118e22cc5a9c68516a3094c2f24b4f85fa0ba40474b4d8956023a3e2c0ab0576023a383c7070f8a111a5a5c11f15e12d2624b86a6968f1084306841c968b20a441d4201836a05aa0ffc1ff010e08025a1c431013210b25a0c1db011d2cfe06c831a967b094c59dc6c713d12ce636b85ff0d7e279259bc5c1166b28f418c4b338d120b9c35d4b2f8a522cba598c38d0dbe29341e64b2f96520c7a596c83b165720a43ea4b298f0a1c7e38f87d9097d2c9e1758b1c8cf319e434e47c78f8e111a592c38d06a51d7638f875c96471b1448b47d387a21e7c38c87d309792c861d983b5011d2c7e2bf86fc94f30c2c53c4b1d844e098258dc0f1163315742654b178aba2c561bc86ec96270eb41d7808e841709a4105826a962314a42cc4b0f958e1dfa586ca6b09792c2e55a83ce96130b9c1344b07846609aa582ca6b063d2c0e188830f00292c0632f85ca8eaf20e43ab4aff8ca2172a57ec2ef0cb21af257dc22f05de09aa57cc47508e61ba257bc25304cd2bd632c86e895e71a1437d432186422a26544877e8f6f20343db4af188361392577c8270e361e841e84a898e322a22576c63f0db92bae3ea88290eb12b4614b8ad10db92ba640b883c95cf10142e7471d8e3a2002572c3ab0df52b8e00a8ae187d20fac2204adf863a28f42e04add9002205c3eb4adb849e2b661d3833695af0ae40d7808e95ab0b9412782688e3b0c7c38e878295a71c8c3af4ad1907a1db640b876c959f0b940474acd90222b2e41c87fc959309ac134820b04852b1e38c87f10b312b16221844108da1052561c5990e361fca560c53102f92afe2bf84e28e9f106c2f3473f8e7e20cc3a74abd957a0bac1778954957b233c17c88e095770bac11782609573197c3754ab78466184c1324ab594321e7a559ca2f1049237611788dc92cb259400a4ab189fa275a557c4fb13792ab620285c8955721a44cc808e8ed70a5c2e1876b155320a43ff492b9256215400a4aa7846e0c92552c4fd03ee054a551c0f709f60542550c4f513952a7e309823704cd1cf6418873c953b19ec3398a9b810a111c39a88330f8d2a661f684cc952f15442654a958aba1bb2549c54f09952a4652683d0951f164c546c7a50feb1fdc3fa4a8b8b2620dc41c87f095131e7c1e84a8794962042407c843101d2a1629581d10b252a0e0ab8352908721144214a819052209a53fc6070bc929f60d980bd024929ee0e583d094f30c3400a4a778aaa151422d4a75863629ce391878694e3189c36e4a6f908a20d2536c6df10761c6c3c087d5063216e425c4a6b94aa1e12534c0e50995299e29b86de94cb07d40474a6380a204ea530c08500b21ccc41887248e771ee438bc0850e2e1cea52fc5310b25297610e831894b707940fc808e94b30be41314a23875e0be40478067144528c651884ba94af288441d4a558e3e1f62106c2a7054a08341434a5383ae293a528ca4d0795293e1e586df149b1e7c525c839106d292625685ac948f08541314807908a201a3c4c8450f1129161e5882710521e82521c17d02f201cc0ad81591483000c042870910661cd2386c17d02f201e40ad87310e17000c386870a947f16fc51ec7831477205c4004a39904a28de38c877f063528d602882cb04c91e9e39187a694670eac1d8838294631e7c517c8390fa528b60438089077528ae00184470e1620743e44a298a9e1ba2513c3730dd5289622c8568944709a4135820b04b1288638d8780943f12b417d86ba8e2b000c38b8714943b20dc41c88249437209450cc8390efd285e17786b4942b021416e873310621dca509c1ef03be023a508c5f104a62632507c60b141b094c1344a0b87e612e222bc45700292826248852f0b31281e48f85f51241281620284c89407280c4ee85f513bd280e2fd85f113cd280648e85fb124127fe49d88e313de0e344fec2d5079127ee19c83411205) (q (ReplayFast.packedGroup 6 0xc6a12dc5a30b4a096c17b806716da0f840aa83a503160e2212dc46f0b4a121412d84b305ca01b4552804b023a023a229cc130daa022c144833503ee258417b82e51446166c5a0845305752d063628852944716bc2448581011e012c024815292c31b6418a81f707be0f841d28389031a289412d84538d8a245221bc08b18260a2436c8315066a0be451186d503ee0f7c1f083a5071215540c68a2504b6122c22989610d7210dc3364a2580ce02c2511c2f90db20c5424284ad0b4a167412d884905772c4c37e425b87be0f841d283ad075e0e24047818b144506162278a248117304c25a86d90aca2cbc04581850576224412d83358d8a242a12dc85912920cd417d82e71682096a19ac61110b225245a283b707720cd404780ed01c2019c1058014968b21644a48c190dff1b044a9425b85f60b9c04783b902360cdc12d8a7901da053215dc6d9096a2cbc2b282bb0dfe10de17c83e10316063421b8a23809601240a6443785f218443ff83df075e0eac1d6808f1446309c0338c0102aa02c421b841c8fff122c24286ba8dff0be41ef83ab0dab1b1444642bb8aca07b40ee81e91092226c17c808f18460eb434486530ac2144437f41858116146436c84b50aca304c0c282bb11460be410e8c25067a22341d583df03120f6215dc6d90a320a2418a82bb10e2268460f856b8d8a247215dc21d0c7e3094372883b10521ffc36a85be830b254410e863f184a1b9419e883b121620a43ff85bf0bda17c45a9895281171b6425a82890a3215ac04589550c761b9441d88290ffe06144a8821d1349061631d86e5107620a43ea86c10972254c1f686070b91022e36c84b5051215ac59785191826022c453863b0dca20ec41487d50ffe0614612833d111a269445182bb0c0e1b0445249a58bf616fa15dc84909720fb44d285d2830b20ec41487d5042a08744cf88a30bda174c1f684b881171b6425a82890ad62cbc28c808b042a06145a283ab16f2174c1f684730ac2116422885110e0630c443c8c190d220aec1628262968b2d145bcc5ed133e1b7a5a2c185042a174c1f686c5186517765a28826830b087410a85dd0dca267c0c286c51401267e41d88290faa20dc41c88250dae0c5c25d418593be17b4501860104a6262c0368266811714644cf84b5184a022c36a81848bbb18fc31d89de830b177428c86c30d821b7c420883b0f5220a43c387ff063e030c0c245dd8a32309419e89211402247431d8b890dca2de418f883b1072030c41488110ffe30aa045c519133e309419e86d9096a159459785dd10a6248431d86e5106e20ec41c882910221ffc045822b0472005407086d5185726742ea86c3185517764cf86d9096a15940f483ab01161b6425a8b2f0bba1592597c44b08aa15822eec5dd0096269611c8a788bbb0cdc0268a7901da00bc0a6408b8db212d4144856b011611cc2e8408b8a32309419e86d9096a15940f482890ad6158422c845508a214442e883ed165e030c2e589a507561c0c2ee869101160aec1628a79186b00c413045dd8c0a177420883370062047c27f815498672484618c63b185f1b94616c83b10521f5425c49a58c0e2676360891e8ad711e433584590ac106161d586d90aca07a40c2856b0096047c4b4899d1392271c31d8c190b7e27122b5cadb066e0534026825300ce26940474185875607a408d83370ad6053412d818507ad30ae36c856503d2243c48a88531242247c48c863b0b7e24743038c271852023c1d7811d0ad605340c2806d07ae244416584930d4d30a6128868f0bc9309e17b8067029a09ac105811904720052612c7810631267e609894f133e2282611c08f0d121ad435c860f08de12c24cfc6d9133e21bc1448315183e3086362891a8ad706fc0a7814d0b0a01b427f45658ad611342b24c1f87562db460e824f011e046c0f083df07b60c2412d83890316053260ec337023e046c37e85110b0d306e08f87cc9833181c12983370bce29e408f841d16d701945b54c1784a62e0a60ac6850df1215642a808e98270364608c3490636146406c8a6a981f0c6c3c0c781168b2d1436f4c0d821215b427142838c460a0a605c2390b95302617d806b04d10cd61dc83b7011e0bec0f38067029a0cd41344c0790621c1400147af903a1eba602c06d04d1300e413882910251ca640e872898031a142f14bf3868a2fca563cac7106d2ffe17583d882970294016814b00dd2ff618d8a6b94d612ea5fdc55d099d2fe629886de8f9b094c19b44478f9a111a5fbc0d117e12fd631386ee97e703645f8c13d0e971d2c3fb8bef8f0a0c6a5f6c0d106352fae2a3851697d3154427b84d097cf17ec3198a1d0dad2f9629487d917b52b0e24986d71586209a5f1c21504c12f861f984bd15ba16f25efc06d08812f763398a2a97b714a425d4bd9821e042c5204bd787e616f25eac49308692f4e25d87d98fb21fdc41f86de97a304242b684e8979f1b8c596cb2d09752f3636e82f1950e1a9a170c2f105c2023a5e5c8010b792f260e6859895d31b6c400cae910011d3631986dc8e8f20a43a347238e461d325e3c2d506962bba39ac73501091c7638e85be978b0d2c5e1c2d5177d06de0db816c97831e9c1e64bbf83a22bbe57786d6977b249c36289f693db27b436089f69777180c2e54bb9951a16625dbc4930b312ed62e08add0979) (ReplayFast.packedGroup 6 0xe221d1c8d510960bdc60c418580fe22bc06e8519096a1b6418a81850c4622220c2cc3707be0e8c1f0407f80fe304c44441458692312203fc07f096a1b6461b83df07b6062c468884b11aa1b6425a8c3705ee0b94047811b186101fe1d58c4280d30aec03f814505d601a203dc5810df901a635f8069030a1b6425a85650a320f7c2cf86fd00f506161d585190d7e01ee4568349154901a636c84b5186e0f7c18a84b50db230dc0c2807b00d230620c2c00d009600140248105029901a61d586d9096a30dc03d81850aca146418a8069074e114435f88410f521e1c4f988c7132a0374300899f063d0e9e03383a7075612b450783e1144a1a5414e86b8828b01fc28c88b501ba05143118890828b051415d807f10b21b6425a807b0aca0b7c5328436831b1a2435c4145857601fc0c6885912861b6425a807b0aca1d7c44883dd14ca093c19b8a79028a08c4130475f8a3222d406e86238692303a0c6c62300fe22d406e86d9096a01ec2b28519062a06341c28c1111220f7442c81c114ca0afc36f88410f521d7c3c3817d063e01c410a829e87bb1b6403f84b50aca10dc15d418d85760ec4613407f87ba01fc175818c8ac324bc42a418d86ea07c41f0407f87ba0aec2b0807f0116063455e462385da21644a482bb08a6309a03fc3dd057601fc2b0c349112207ac21bc6c3086e13cc4a6407f80fe25540c6c2bb0a321b7c41b8839104a2f9c36b86c10d8625443008953129a305c4a2407f8ac20f744a4894314ee0aec28c864900fe063436f88410f521e1c18c82150546188c35f86fb12b501fe28c878100fd060e34186fa80ff25244a18a770c92216418d831901b2085444882a7054207ac03f818304fa188c047811b037e167435c456187ba25244a18a77057614641c58a0d12aa15841b4818d12521b7c41a8841108a1ea43c7878706a20c64136821505461934581cbe712a115861c58949128621642a285190ac2189c5b786bf12b6114c03f829f042a2d8a506c38b1292250c53b85190c9215841b4818d0dbe24a441a8841108a1ea43c7878706a20c6413682150545158642c89491286146458189290dbe20d442088450f521e3c3c38351063209b410a82a087bb0f7417583dd06ea12d436c8561069228346268848941b0f741ba8a0d057515861ee82bb0ac2012c02686bf110a29b61d58336941b0f6436c84b506ea30e460c81ed07c11bfe34285e88ac30aec1ee85610dfd1f5623784790d711bfe1ba83d88ac30dd436c84b518722cbc28c8c1903da01fc6078c25018608540c782a7053e144c5b743dd8db212d461c8b2f0576146442c83dd0dbe20dc41c87f10dfe0d2444886c112a6158416f82ed011e076c08d8a7901da01840a6456184a61b6434b894f10b2309c61c8c1d165e30e45a28519076e114c03f81e7144a1234237858f0ac212bc2b684590df21a443068a0c8dff146436f88371072209425a86d9181e1b5c36186c101b217b4300894d12a62244615894487bb255442c86d9096a2cbc15d808b0a320f741a48891157a2d1450786fe87bb1b7c41d88290faa20dc41c8825184a1b5c10a85ed14da12e44a883ed0caa174a15dc08b057631021afc61f0df50d6e1af835b07b916e6033814c8577146415d8c4718a10aee15d8519096a1b6419a8c370d8a244436f884110761ea441487870faa316c45980dd063e130410a899f0b720fb42f6860118b2247262dc37505d60f823fec8390ffa1712581ca7704fe2c0c152435b874a0d7c1748b4f02c60d6c18782830df531662e986551241313e34286b485770cd46278c59188e146436282bb18aa07c44594c59896a1b6461b82ba98af1a2c37d42bb8d8a2d046258853122a0aea62ac0dd181d314e24484850b5d2a9636f8837108220e43d488250f0e17e43b1c0dd0635114628c86de889320cc3b1407b889211442b4406989fa30dc2548069016201fc03d8aa502aa02e40824c4f989e311c28c8c518d8a223406c8c0e989f022c6208c4f06691ce64068738989f0bac36c84b50aca0dd436c84b5189b30dc1f04c4b8d7e2eba61cc44908a2158212dc25b1871312628c8c0e988f0cf41a4888c988b08c4135441587d21052621c6bf11c9310636288ca987f0d741eec3a507b930ee30486850d750aee27882ba9607020458148278232138a38dc71b104d30ce11985ce8b9b08cc2e6408b9826022c6198c270d7e30ea61ec27706a130ee45686c5124e0be44428981172a2d145074c398d761af423c861f08b50e8e1d18388986f07a40fb85649867022c61986bf13e530ce0458c130a3230ca2fac5f50c022632619c6c30c761b9441d88290faa1afc36284bb12b6260444288ad139e249c06180dd023e231c0f48c31968a0532615c4f50836308c2b0851109c12e5635f8b94984f1afc4ad4c2388e611bc21d4c1f80da055260cc3a9074e023a15dc57f0b5e12a415d4b6397120c62511c04d009e17a244dc6850c061794600804d07d6121c5b1425b87d20fac21d408b8116304c12d8a231122212444d83ab0dfa167c2c083df170b0bdc5674a23970a07dc1d58b6d07be0b9437e859d0b36288a5c2c6c3129a2de6279857f023e138a5a2c06114f1114e1db83b9011d10de42c89430d862e144a6425b886e022c60984530daa0cd414486d9062a096c5a0c6c312c31b1448c45a58186))) (q (ReplayFast.packedGroup 6 0x12842d84c73817e04aa41cc5ab0b62160441c4c718a8215f42d54c6f86160c341f4410d822204345204c6d87f61ea43934c6b8afe13820c1c3b103052a4654886e4901f203c34e4c698dba2a1c34f4c67947620f436e4c658dba2a1c34e4a578dba295c18c4c6386a602dc3a9c35106a6186c0af8753088d08f61838305047a09043e34c61916603e44064c5f82422bc262ec7370fad316e18383051029070e0ac81c302f12a76353869f092e124454e4a5398320f6a1cfc52914a50e761cf839d0e2531660238432835300dc22b419d833a06a42c9419b8722066c1e54c5581f2039c3ff419b83360d4a628c6830df130ae2bf8c2a989b055c0c94c4984aa1792621c307102d14ee08a813a857b0af429d4c3f83460d4a61cc5330c721b6a61bc307101930c630285ca985713c42d54c2783962f1a612c15f06a52d8e2bf85ac93332d145b186350f5920c64cc8830983b194437447df93421f7a4d4c4a10b592686328865d002b26a4009800b002200523efc9df1342195c009800b0fbd305e25385ac9827028c1f04c1183a20f2a020c043008204ea241c47d09061a92604c7f50b2d2f7e20c859697b311f4240859688c312ec23084bc974b071c1c883ca970f197c3774b6f838e06a409c4b63968a17141fb87ac96c308ec192497d87e625f418f43a986ee0ea25a3c7710f052d1631485be965f146c25d4ae180e202c256bc6c913952b1655a83189063002c4184ac387262ec2552c37f0dd9252614b829300ee09dc383c7070e590ea61f083db07520b82440c9491101284618d839312e1260655a83c892fb1e1452a877e92f32a2418d497587260c6c0eb8971956a0f2a4aec95d09c925b656587ba91eb20142e0489591ea22524b5c1d7039622f24b4c9150026002c008880c92cb28bc497495f8b7e2b3434f495d8246162427049438fea2062497c0d31749149e28d8527088d243e39b87710d4e1a9431386710b92178c1f688ef882e10b2468c1b5037a145a39dc00b0e7515c62b8857715351f7e00887de912b004c008800b1011220600980110016202a43ac0f901ce2052438c63717551d2639b874890df124454d4831802620c2436c38b10d315b437e48658a36106239dc0130022205223fc47f0e76011a431c2d50d4d21862e785cb08ea104242fc68b0bc521762718b4090b70b443158a9a90b31c5c3f7484b8d161892424c3e3084229021ebc2eb07ad2116188830f08a920ce23c8475099d20c600887fe90530c3c1f484ce8ec3301c38587610f9218f41124821868e2cda40fc60716c1005643c8014903b21bc40f481b9102207240bc8491035205643e8816901b214c40a480b90b22032404c84f10151ffe43489648fef21b440447ed90ea1ffa3efc8710fed1f3e44287ec8f8f212c3ef479b90c21f3a243c487125d116e432845a8843218c3e3403f807e1e6a1f5c04f07d50f8e42e83e2883f121c210441d890e10721f3c487083d011e23f83e7008d116e42f845a8027004c22d400b8016116a008c01108b500564ba8014903f25ac00a481d92fa005240dc8950029205e4bc8014902b243c00a480d92860052405c8ef002920264b480148fff25c400a47f792da00523f6c98100291f7e46880148f9f257400a47c792be00523cdc85b0029115622a801487d70fac00a43e387c60052225c44b00290fa61f480148f331e6c3cc477b8f361dea3b4c79b0ed11d4e3cd87528e571e6c39540038fda000a387c80d0e1d1f06406880a8da72074369478b903a1e2a3b3c81d0ecd1d0640e87408f6b20743da47ad90661f1a384c8330e111ea641987ac8e5f20cc397408590620212014c7a900511dbe3d4876e8f7b20a43de47bf8fee1f02235c81708d50ad640b82b48ee3205c40a4737902e1efa30ec8450c391b4e40d86d28e6720843694721903e1b4a30ec8090c39143e3ef850e88d71f3c23542b58ee20ad2042c73301091c4e39b808480531c8401440038e26000a387c70f00050d6e508835a84b71ffc12d4a9f80862f6253ec00b170d29e63008ac294ef2b845624a618082298203dc3b900f528461798c3e941b185460445cd8c0e1732031c4fb00c5267e2f885be925f0fac5a348d5868e0c6233fc06d153d09262ff8a10808b0114124449988fa12621fec3e507f915e6241867e883312042bc43fb87ca0fea02cc04100b1015e0208056808f011c20c4115808604523e2c3b10e0512ce24587c488230fa4208406f809201ba242c485096512c624284b0895f121425741278096049a095c04b0255049602581248253012c094469189161a4212cc04d04b11626244858888270fa4209469389161a4a2c3c4890b0d10861f58420883b0fac20e441f87d6107a141c2c10505052e024814a90ab012c53e48398952023a41bc9110c0224823cac57f0b551e3e1d583de8f0f106c2f1478188362f7a39cc73901091d7e30385ce8593094416447098e12000a382c0d90d2b14a45fe462380ba09822b2c067164d10de2b6870287bb1ea43ca43a7908a1e3a1d1c0ab15ad0bd629b8c0e85c7000c112870510621d8215dc53718a906162bf84a709e216a2045c2f505c6023a03fcb83128901a6045806900fe0614444414580c2054a03fc08b057601a4467807f115e03740a2418581160aec03488cf00fe06141d186d9096a0c5461b83db0612) (q (ReplayFast.packedGroup 6 0x2b5a21cc4e90872138a6cacd4b04c6089c40a4d938d7e240a6c8c2531b1f18343a74b6b8c262daa6c6c30b061a20226c5c6070bcd362619984e895ab2b5412782e51b1200bc13146798c6e361c56686789aaf07342988d56883b013c20e4d89811201bc56a42679a2e01bc1334d87843a18dc6954d8586f2294a5ffc37717fd360e17b805d04d536066c0833b0692248a6c0c9030686239a6bfc2990c3e19aa6bec0390b9d2e860698ba09af72b745d54d79849a17926bbc5290dbe20ec5958a0a9aeb104c2674d73824213a2616c3f3185a2bb26b8c49503b216626b7c92d198135b624a84349ad70fc41fa8a2a9ad31ad435d8471015a12c26b3c3f315d131761f9849318ba2e7a6b2c50b06a5358e025804d066d358618681269abf22cc1ba88ca9abb087418f431787e62cac55483170979356e6008685083a136437c4d598a8a145a18bc3171755355e6548598958f14c40e88ac69aab133426583ed0a322ba657485bc9aa713342658473082535462498d4f839a14c45634d4d84c6345c17f4d4b84c600bc1344d498c4e17226a3c63b0db935160328d43847209aa567c1d10a562b3a621c325045208d46214d41959a16fa698c0d31a6125964b2879e98c322cc1bf8307060a20346308d3f846a0c9269ec83b1552170a69dc94d05aa236265ac95305aa237a3ecc5290fb232d269cc9070d9223e269bc41b088134d626584c901d60fa2699c83b15d934c629b8bce960b01240268268925f2c144974d2f875a1a2437d4d2d8c66319c3198d2b8bde16fa567cacf0b2534a62328a9a9a4f0dec192448b81862f92244c48b09121be2692c08f162606c41ef4d2394962bb2690c06b04d50f160ec83c506a2081c1548a40984b1ce43a88c249a3f179421c85ea84f31f2413c8712952713ac5494d1d8afa1bf268dc5df07cd346618583ea9a2f098c05382669a2b0374068889c9a2707442988a8a9a230d141e54d0f847208ac1f585e69a1b27944ca89c11752241a685ca190631342628c8bfc9a0f26b4325865d0e7534164d686570c8e1cea681c60d083617a2680c01100260fac3fb857f09d21384279812499f3004c008831294db0eac1ec492d8c5a1b72494c92d125224ec67c86c10d8a1afc49b8909127e29b41d5888f15e6034449c8cff8bf61f2a67ec2f705ca3064047811b066d33ee08f84ef09c933e6496892912760cf41a48909111e29b649d86c10d861afc49b8933127e094c08f8a6c99ef14c41a480d1181d149629286de99e702645798b4f075a2d32677cc070f560fea66ec68f075a1bea496c93b125a2b7e3608936925b24b4306893b0d861b144998b55121128e60aa81ad02a1118e2e085bf08c60fea50dc4cb0992030c1f68ade926b0aac2cc8593013e06ac389492d926a24ec49685ff068e286c66e4935926a1b0449d4935927624b42ff834719de337441787a7147203444478cf307960744678893499e724dc1c5888f12760b2c10a8cf319eb1b144844cf384a60cdc1308117061601844954a3992760d1c51c8cdc99df24ec1a385ff177e24d467781cb111e33c649d86c30d8a1afc499890916f224fa677c93b068e2bba676c60b180133ae10d870a99d3087416e4ce78c061722143c2a7053e19241434c3b83da30ea672c6810f0d338e34085e4987707740474b9b894e1aea32ac65517352d3661d8099169933861d583db07b206c42594cdf8c06300266ec6d71275336e2bf86f881331a1437c81bd0df5025604c80950b2d2b1e56386e499b3124c530497192e20c6a66bc3cb0ee70e541cb8717010a1dcc36f851d0a5a32dc22382dd0c621b7266ac1d707a1334e5178bda99a3031c384485b85b218e442d4ccf863632f436f4ccd842a173a4b6c96d0b79332e56585bc9993032406b8708998f16f44b6842c998b14a436f4cc38a3a1b7a660c6df0dba119c28e87c8997f0f241e88c83072a076454d456f8aea15bc54d42f18a620bc265ec0c30a32132a65dc7350e12031c18d41b183621bf2178c2f10dc932e631d86e498fb30c42e4821507da31f2315c62b0db932de42d86dc996b03645ed4a8b95161b7a659c02d006e099a658c0310076099a657c7db14e62cfa656c23101020a9c14f8621050d297e0e68a5e98bb317421a4acf959e1fc2655c6330bfa2f32654c7f114961b7a653ca4b0db9200636e880117ad329622884ca99470fb42de4ca189ca13840dd80b90249327e5468596993b021439680769937124c2cb4c9985b20f4264bc3cf19021a8a1cdc39b05a20f3a23fc5730ae211fc1f8842c992b105c649c0510865324607a84cd00620542647c40716ad21be24b886e8e9703443a5813897832f043fc4c8d8ada1be2645c1d101ba25e255acab50635322631b869e959f28bc25d41078ce21be2081c103000e041a529cc8914a630640ee8acf07b132260f68c8785ee0f82642c5bd15ba12e24a1c52b092607444a14aff839a04e24a1c59912861a9a543c61115fd1b863708a870d45320e1cb81c907952fce0eb8bf299031dc43d14b2d8a6e2cb45334a4d85aa18ec1e68a4d0db90b1616182c50df531fe06a801b027a1d1450c8a2f063a009c3bf401b8036007463e4b5985f62d6263ecb0d06391cbe0bc817d034a01e43978734981b2e343fa8139181a164a63dc1ad024931e6253844498ef00e42094c758a9a) (ReplayFast.packedGroup 6 0x90a23fc6bf0db2275c364853f1276057c4ab89cb0d96248c36389e9061a1bc44de8ddd025a0c5434b802b026627842fe831b0f0a1e0c5c687f5147611fc0e688c31baa0de418586ef102a189c07d85bd07da2fea23fc315005627a4129887b12ee26ac09c8c9b021211fc6cd88e282bf1afc43d8977068a075c1c9815f12e914fe35f86cb0612248a0afcccd01aa0344063879d0f3e1e941d38a190fea0d441a98319040e2844603870f0a161f843a8853f02be15dc22f4def86f20f826f6c4c90072132a4bac34512e937ae06180d11632230a6f4c5471bcf156439d4c778992132c57c8c769bbf32bc18b4cd999ce29f41334a8985aa2a2459f46f3815202bc134439b9b4e2cac3f987db0e461e9c18a802b01b2075c1cd8b910de631fc09e8599033a0b6466c4c0d97ea16f25f7cc0d17dd37764fa84b51246272c4f4899109da37742a78ddf099137962768a049bc707345f84de18dda154c2a18aff0e751cfe05b815f0e7e04525fbc1cb17ed35261f68d489bbf2a4c01c8c5f026d37764f489cb124626f44c88af10836012c270895d0a22376e26484cb007231ba379c1d71b4e1f6c59587a70fe61bca508c1d70d7e28441c98ccd018e1e743d087a512ee0e9c3a387f506a601042c9850d0e1e15dc3a8815e8de7164c37983ce958b2b141e84dd991ae2e1c4db4dd7938a197c46c4dd5937a230c2ae89f488bf164c22f8596999b0e4c1e5431d904a28bc4178a7301b21dfc18e89ad87da3332244c4891359374e566869c9ba30b541a0838d0791373e0eb8bc69b9b086c65d4ccf87da10fa64cc1d919311d965258cce8447000c3b2822296bb0e2c5ae4dcb8a3a216a13dc27b06a914e631c85390dc930be1f98633185d37260e68bf6950f08dc5434dc78a32064a6e2c38d182126c6117832489131afc24489b09b8704242744dc186960f226dfc7ad059a0b4c39a499f933e1e0a59ac3391b0e087459a4dbd86720c625d5cbab0bfa2aa44098dbb89261a726dcc9b701b2228a6dbc9e113de18cc4fa4711845a19843884db58c6617126d9c3ff0ab61322190c0d103960c826d8c6eb08f21bb26d7c6ed0dd2197c1c14dad8a8e15644b440e981d2365c2674da781b212ea6d0c0c909751c6e38d86d69b33155c3764915922a36840f688531b4e2c4c6cc4dab881e133a6d4c6bb08e21ad26d3cda110a624540ee8b4f07b1369615f829e933f28ec4cf4d33944234ca6d1c5290981368617c83e0986f0c1461b4d9f846a203217ec3e107b60bf45894d678c7e359a6ceca7314b9366649386bf1245364e31f821d1b25365e2ad854912d1364e5c4831e9aff191c4b44d6b809215fc2d780a9162535162bf88269a831ce43a181149a4b147454d4d1b8e561ee2687c57f09e616aa677c38b0df932de0b38516995b151c3744bed8c4e19642df821d11c9075602a81d48cdf0d245f64667868a2cfa227c667089e19ba63ec2d9196d2a763028c7c8907120c54e4679809e19e2629c4891a4924d65ec893490df0f946b5447d88fa21ba2b7c4810add0436021810c8037037c00d483998a620e2424c03f109115c6240857096d70f946774009801232b253ecb6b14f92d2e27a8b4a99cf181c68741b1877206c2414c311105133961768d988d5b1ab46bf4bd78be62f5a62ec6131a8931563048ce4967b19446734b3b81fa31524d0c64b13411cee4d6873a94d7013468d4487809e121a20fc04f083d0f9e02783e68cfb26c4005867c8e9303742958a6b063d125613582b704b1075624a81d508661d2409d412b947204aa57fc64f0dd52b5e0898afe901f14c437247fd87ea08842e047c38bde355233ec9b1002600443e746798d0a12b41f385af0b5202ac12d409d8be616fa04dc09d01361a8a015cd93069200ac56b467596d60c3440a458d84a6362a015cd930692360401589e1068a16344ab46238c260c345c588148c3b0bdc690458d825a1bc434b8133167515ce17b86228267094c6c8860706160c3456a85e5102a343c3498cb10c3e174a015c349135621ec4bb834512ae365c21184930bfa04cc2b68573139619e42ea8309127611fc47182eb005511fe31b821d0aee17f4249858d1a821a74353867d05ae11fc2b887bb07e21ff22c6c6370cea2d1413b861d0ff500ae2b989cb0846124c2fe856d0cf20c34015813786162052015c2531b36048c08485fd092626b443e82311b3209840478051006200b40158b3d0bd6105c26e8433099a1f0c4de872301b231742c681368cf316cc43e869713d20f9c30b86791ae6238c1758d891b291c7610e88e28267203c6cb8349068a255c09988e30d8e27a412982eb0bfa124c4d6887d06160c3440a823104c2014402e8031005a00ac36489cb0246023c38e85eb167b19c4160829f05460ddc3138c6513e91c7620b84dd086613343dd89bd145e0c5e06c8ba28267365c31b821d0bfa0c5c64d81330e390c5e31b821d0bfa0d243fc87f10fe629cc5658a4b062e0c7c2e28aed137a030c06883ed13ea2fec461480f9b2e17f42498349135a21f41a28957167a238c10e86370cf227a4129833707163064185830d05ee205402e8261006e00ec40786710bd6105c66385bf07e6200c4de87f5099e14642c7480f901e1bd259ecb3d1b370bac4d6887d061a0cdc60c830b102a366611886229b2f0d244c88b3b1b22)))) (q (q (ReplayFast.packedGroup 6 0x362c5b28d19861a3462721c4cf0f6a0fb4720c047085938fe2bf8b630946145c39d412589d615fc2718b1f07560ebc05f812496cf00ac4fb86c3139e312c275830d06161f3c2078b671bd938f627885ae98d7106c6354e3b818205aa716c5531c5938e6005801100261fda71bc54f09d6376a71ac9eb13a633dc45f445b8d862d0471889c88817103c205845b1c67004400983e89c631a145724e2f8ab238b632e86e89c571a2c572495d89da106c62f895d0616151c6f687ce8d2b1a544fa4dc997fa146429586ed06f2230a54ace2b152a3722715c3791b9337244614e298dda1bac2a38d069c4f1bb46d885470e75386e3428cda9a13129c70d4a939a1230720c3c57f09d6153c54984e31bda1bb42d580b9030e0402712c9bd13d20f9c3668e23939638862bf84eb09c1387e4de89cb09d6057a70ec5530a861cea70dc6850c121aca70cc7cb104a03540638d0b9496342c6758d6e9c2f101c2684e1580261e6a709c4cf1c23103c09b4e0f880a295c4f486cd139613b4607cde516cf133428c80c3181d295e3028b67155a08543138a5697eb0e045fa4bef83ae13b42028de5099a14640618bee835313b470684051bca383c26685590a8e27a439d8d070d9e248c2e8830b061a06a2707c605155a341c2a38a049c1b012c02784e49c17114c37e86fb0b0a3826344808e99c333845724e0792b21c144a54e05843a15da657c9b5195e26d418b89d09c0726d42ab88b893070d144c289831722263a688c1d70f0a28843fa87a1193621b46884d858a32361226ac31b0f0a2e343fa813909aa326a700c1a7027537fe3198a74997732ec6fec1ab193530ee3cf8a4b18761b726fdc49303ae1e1451087f50f4220ec2cc8c9b19aa3264315852d05a215ba6fcc215187537de338862718c937d61c584369be729c42e44df18b0637860b285169bbb075c66a8c9917b20f2c168832b034e1b4c3894d9b8182145a6c2c6270dd135ae16a8cd49acb1a142f24b91967e28843d08785171a03640eb8bf3172231fc1e58c9907a234de0d382ab14c12ae61c08ab89a03153c63b4c9f8d76123464f4a758dba355442080c314e91d9650c8764993f075c64f83ca99fb1b3c366891899f30e0454a4cf385b20b444208cbb0f4e320a66bc1d70f4220ec64c8cd719a93336249878514421fd43d08c8319320f4416887170fde326c2cc8509083130ee31385ca8ee7075c3c28a21171a1e8441d8cd507960cac3b98055027530be06c8b3f0f0a28845c687a10272306619583ca970b15446f24489891235aa5bfc48917090bf624482fc96b3122467e4b4f891236125a6c4891a012c862448cf894a712245294b1389122d32532c4891875296e2448cf2947f12245ac43a989120ea2005c48900150046244801085c3122417040138912004a509c48918310e8e24483a288a712242294a1189122c824bec48916250d6e244835a81171224045497589122d3a3f0c48914c91f662448a5a811f122404747518912284a2bbca3f0631144e16883c8893f14a4617440380ca100c69b416d831e065c289816c80bf017c201849f088914fe6738b7e857b24b410d8760851f03641a28b90826700b4268402b8d961afc49186c713d2094c36489cb025a04cc6c88991061a0e6c4f0802b01b20c5c1f987db0fae29cc51d8b3f1aba0d14471895705d636542f6860b1b6e16f2015c6bf0d96248c36389e904a604cc4fa812d0d92272c0158d91061a0e6c4f08315137a13ac0af82bd12ae0a3c420883b14e62aa418f8d5d042a238c1758d9504c217b43058db71aaa16f401683ed0202154426442bd8d7e00ac4de86c9139613ac0af86cb12461b1c4f48253026627d40968d91061a0e6c4f0858b12ee26ac1a2831b0efa288429f83a70f4220ec49d8ac30dbe1b74496839308ce359415e415f8186034454b88c280571afc09989f513ae1f6435f813313ea275c29f893b02be255c36489cb0d96248c36389e904a60c340968315137a0a3c4208a730ea20344461897511c61f8401589ef1b2215da3f0c31914ba08543f089e092eb12241298d9b06ea012c52947e196ce0e6a3a8c31506360c7c015821513de182c52c428f8d921afc4de89cb0d96248c36389e904a60c344fa86df0dba146414789e11b6e2bb430582f91b2a238a147cde50735057e35f887b12ee26ac1a281d712ea0e4c66680d5018e1e743cf83a71432292c1a8835306321b7c36e82070c360a3c285876082671b2c35f89230d8e27a412986c9139604b40af80d9026636444c8830d0736278418b87db14e61d444ab831f043a238c1bb8de08ea3057c35f86c713d21b244e586cb124636444c8812d04a60c341cd89e108ff0c5c3ed8a730ccd0e6e3038cd88267057c06c86cb0d7e248c36389e904a61b244e5812d13ae0c3409989ef0c1614fc49d897512ae0be46c882631322336410a897d13c104ce36486bf13961b2c49186c713d2057c4eb86f1025a0c5434b802b0736255c09989e11b22377c4c8439b8d7e275c18a802b02be03644d581d707362a244ba851911c624ec1b586ec82bf1b2c35f89230d92272c4de815f09d6153c6f68137861a04da0afc6f10d7e1b1c36586c90db226f46ee8423124627a4096831513ae14fc49d815f12ae15dc4f7847f01a22c5c461457784a60c3430582f919b2098c6ca8d4b0616) (q (ReplayFast.packedGroup 6 0xaac233851d0f2e2a6c39f861b06a90e8634b810d09a6075c43d89771356383c4f080010186035406880c7118609ec510831914ba086c001870b0ef235bc420883f0f4e1fd466a83cb07160aac16e809f074113562c284e2874313b45f684cb0a3215242ca873b0ada1a0c381427b89da20ec6524135849e023a000c1d700560c6c3be878514420e9c5c687a1107633541e586dd0dbe2fe46b7892d0556119c31f851d0e82111c3b4877b0f320b740418097074204d408a873f000209ea268c0c113d21b3c491831d12ae275c059810d0db2075c43d8977135627bc23e80c301aa031c2688991092617dc26a85190a5a147470989e11b6e34b410d8bdd18c913566548bb689a327bc08686d909da383c4f08db70f8511f64f786d90636288441d86dd1b6e383c4c883e70349030618e895713ae02cc08681d710f625dc4d5847d0c161a145a8892309a20c6c18c80d501a2031c10a88c30182278452e821b11c61c2c1778d6f04d6210402887a70e46306409d40c18d0a182c5b28bbb0b9e1794322840b049a15242c1851701822052268c92310f625dc4d587730f0e264223ec31d12ae275c059810d09a621ec4bb89ab13de099c4c8849308fa248c66b87731b7a0c6c3a3821501aa13444f08cab0e9a086c67944d18baa075c43d802b0c0e172c31386dd16ee20fc1658c3b0fea09ac6ee8a6288fb04344f782671322175426986d910f625dc01583270e6611f406a80c70e2a2acc4f08db70bfa086c2bb447d9a220c6a133c4ed1c1e106c30684e113c2217c2c1874d0e7621041ff8c2314e61694268410d93961b3436889e91246094c08681ff8c163592086c9cb0d9a27a4368892304a6075c43d8977135627bc0868991083a124c26a8dfb1b160354063831913c2086c655874d0e160b4416c883f0e261fd42ba8c9a821b27bc36689e90da2248c12986d903ae25dc4d58e0f0c1a27846db874d16ee210416582d105b229cc391831b0632035410a821b04ca043453140b390fa255c25a831d13ea099c4f486cf0d9a248c4e580b313de382c23e89910f6627842f981ff018603444618dd517f633e437483ed11c6189c3f241ff93ae27d418e826713d21b344e584b512ae02cc4f7887d0d9e248c705847d07ce0bec0eb812d06362fc43c28051171a1d743fa8139021213a42b685831a0a1ba428c8dd50aba16440be81ff091a2b823d9c6511c2218442e4447d85f606a4276861500d612ac4f08deb0d7a111457e831b0c4e0fb44718783043a28ec2e140b3896a27d44f486cd13961b3c49189d703ae02cc4c883e7092617dc0d280c301a2230c6ea8bfb07da38444f08a4711c62af41c085d70dde189c6e985bc834b0c6c3c28b8d0fea04e45e88c9a81671b344e586cf13ea075c43d8977135600ac0968315035213b44f08deb0bde291c18d88e30efa1e143c18a21074e1d743fa8a3b0f420f4464c83cb05a2069426484cb1bda286c1f6821b044216f431386ef07020dac080893b0166066c52041a593ea21ec4bb89ab096a14646ea85590a8e05e439d81a50c321e5c38b815d0fde106423e859484cf0c744fa887d04ce27bc305868515e6026437c8a3f0d6a34142c189cb0da2248c12983b70bd22c4c20e42678baa27d44eb895703ae21ec4bb89ab063a00ac096897f09a633fc4918ddb1322099c4f08b55199a011c6de831b0f66086c1108cd084cf04b44fa8ddb1322248c26981d710fa21ec4d584b500560c543038ccd16ca36f418d82150186034413385cb1baa093468388290626160c6cd4ddb89da106c3068db389c2328442f85831bce132a67fc4d30baa27d418e802b064e1c843db804714a62acc4f08b55932217f44eb849303ae21ec0158a4711c62af418d878514422e343fa87a11bba04e255ec99113ea12d406180d1118637541c08bfb0dde0fb43138cc69567181c3a74a5390fa13b420d860d09c2217c2c18de71bb525fe4eb895713ea075c4e586d11246094c4bf8991083a13546c580d113c2230c5238cf911c525fe4ab89cb0da2248c12989d703ae18344ae89e1148e238c4ab89f513961b4449189d710fa12d44bf80c301a2230c6ea83810dde198c327873b16e2101c6374a47843a0b54562497f83ae0c6c5f88a2100a21e841e88d6b0596238c1328231026d2576306874f96ca04da337c6010f950c7601589f718960c745ca82530d86273c6c88995061a0f04096866f13f20e6c4f28b390bfe2f9c4178b9713e62af4539860b148e0c62337c02b13ee1b0c4e78885172a312c18e8d91132a04b4129830d073627942ff8b39105e29cc723866f14a6231a18ec02b13ee276c18e89e50e9e27044ae899516722acc18b495d805627dc5ca89db063a27943a789c112ba27cc30586c3139e2d54625495d81b200ac67f89f68e9f00ac4ed89f7063a279436189cf172a312c129895d17ce27cc305897f0e9e26524bfc02b063a27944fb89af12fe220c59c85ff1c312fb62768db292bb00ac4fc802b13b627dc18e89e512b6075c36189cf172a312c4ae8995167217fc4178825105a29cc56587f51c8e1bb4375851917da2edc4f94e47805627dc3e5831901a20874463838111c90c7601589f70d86273c5ca8c4b04a622143038b83132a391c4e0870513f20c7436b860113e6194459e8c0b18dd391e01589f7172a312c722c2530c0e) (ReplayFast.packedGroup 6 0x124c2f18417085e04c40978c9b1bea0cb21b0c6270c76172c11988e2865713b420d8405194213320eac27b13ea134c2ea83c1005604b4193825307563644369872113220c3419b87770f6e0e6c084804713c238c44f78db7092617f45e686dd18ca075442082ad14e6297416d427b825a2c5c46180d1039a09ec4918ddb13222a54029805506c2278418d877d0f0a1e0c1d38b8d0fea28ec09c810f02160cac29d89ef05f2182c3428c4f0df216de2c18d048a772c5c461887b12ee26ac24985fd0a761a2c713837711c608745d3453b8df61be41d2856d127616441a885190a5e147c37482790c4e1c2c10d85be86c32c5c40f8e2f1c521cec1b0858317d60af637e81b51c7509ee12983ab14a638ac55986fd066e160c26d873b0ab231da059c001063a04b406080b3168103a65f389cc818304b44e586d1124602ce12983ab066e0c3409381bb0df9000605986c10d861b140608001128e250442b894f12a625344858d91128a39144a885ff0dae2e5c417882514e62b2c52587fd0f960c6436e86df125a031c10d851d0ec1000e5f389548003030405986c50d861b04074891f10e6274c4b789a303ae0af44f38001131a069c06a80c70e8627743088b65061a0c2c3f6400183ae0af436186c1138e268c4b788730d8a00ac14889dd0002030c06a80c704f6288454083190dae086c2db80030e1e1c2c36e8b770ef21fac420883f0f4e1fd41e582ab126a33a428e8083013e2f7a15ec6c30d82271c4d1896f10e62f9c4ee8291131a17d415e429189da101460740e9818202cc36286c3063a1ccc148860b0d0a14ec48d8851121a244c67b88b30f0e24440d380c301aa031c3a180e912391d0e2ff86d71a162092074c6850c16337c32a8b6518521794126880d0e82365c07484cb081613646f047418c8a212c18882808a770c742fb8291818202cc36282911236214448689131242075c5f3891d14ae244430082bd8dae29e4577882f104a20b4296851d0f4e292c3fa8c7d1bfa0f2a148c0b30e66030414889d517ce39144e842919b2200ac0eb8e4509a21f2c36b8aef01860354063882f104a20b43d38a730e46292c3fa83cb0632010436e86df17b20a4428c851d099e0fb429d89df12e60af2399c0c101661b0c18e8b4104a615dc4e28be703fe27222bbca57083a362a060c0b30d8a1b0c360831d062a03044a9894d121625641298e450e662554305868519c6288c62485768e67030405986c112a61b1448586c3129a25647228951129e215c4a085fb0f961b5c06180d501a2031c417882d116a29cc3df855d16320c6426784ed04360fb44a2871509261ee4720442b8d4e1a742df82cb0ce208542f48c9504c9030605986c50d861b0418e80c10e6627ac48f89d3138e1d044c6842b183a1ba44ee86590bfe2e5c46f442b83ae1b0428c855d117e03445fb87cb063610ac587474189da18545f78e0d13ba382c17d806b09562bf422286bd11be0fb4313821d063228f42e14733863a1b14305868514461ccc48d8af30df202641c5856d147e327a399c31d0bef182c5a945779c161be417d85830d761ad46d480a90cb2002c1218264834b182c3428a231682094c57985e901320edc20e8a3f1625030605986c1005603042bb89eb13a6279c0eb873307ce26342fa81a50dae29e457780c301aa0344063882f0a3232d445f87a70bee133a399c6c109da2fbc50187cb0186034458c88be8aef1b142bb891b13b227541298d8f1312180436b87cb105e209406180d114e62b2c45e83190aba2fec1f68e4513a208742de8bf511b515de362831d005604b40eb8577124a24842d289110c0229e436b87cb15de2f1c28c882f0186035406880c71196133c3d388b30bef0e045c383ed0a760f2a2d2c4ed0836183465084cb10be36b22bbc1d71c8a364426887cb15de1b5c06180d501a2031c417882d0f4e29cc39187f507960c6402085770556075c5ec897b13e2278c4c982d9043632ea2bbc4d10dae20b43fa81d70aee14642ae85991182124c45b457789a21b5c4128acb0056133c1f6853b13be230410e85bd17ea238229dc2ab03ae1b5c41687f517b220bc3918041104a2b2c36286c305b214ec0d587390fd61d0c20c81150a1204ec5db8a608a77326c2cb898b0d3216f2268c3a113be17fc4c743a18c0217ec4c542dd84a6043668c8d8a818302cc36186c11682270c4e389cd1392094c0eb80c1083a261c6c5860114f2271436b87cb15de146441280c301a234ec2678acb11760e041f68c0c8183075c36186c1138e183406080c301a222ec2ae810d138a17ec52386d711b220941c08acb0dde189c331864f0b7a38e41f68b70821b10145568b710c96197471c40c183ae1b0c36089c71682094c3e58ab517e217ec6b58cd500a2271446c82cb156d02ce18e89ab12ee21ec4ab89d703ae02cc08684d3018227a4367892309a21a5c1d08991034e0354063853b063215dc4f08a5d0436000c387870b0ef21d0c6b788410f4e1c8c66a83cb05560b722bbc6110e9d14ee4d5897710f6275c18e810d09a626440d380c70186248c0eb878514422e343d0883b19aa0f2c36e86df0556119c28c851d1c2627846b7892d0c7e1d04223877b05bb0b7404180550a75069e0eb802b06362fc43be8785144201541d38b8d0f4220ec09c8cd507961b7436f8bf9034e))) (q (q (ReplayFast.packedGroup 6 0x1efc649826488532e0c68189b70d0a2f9c4dd407f8522094c026807f167e0a3c3c2878314aa1dc421b8429128910de3bf83ed062e25443038b3d0b9217944aa86270ce218046dd44298522013403f86c3051e36444a6407f863a0a4403f838b04a60134000894b03ae0f2c3d08a810dae17b46b282bc85230134362800112160a3c48b407f863a2bcc02686c304a60a4406c828f129a25543e585fb0c0201fc4a8428f967e1e1452a877f14421e843fa8b8d01b2075c5f9828f0f960f4463f8bd9079610a404b8d368523094c18e8af3009a00044a58309084a235c15e87cb01a222e41c08290857b26ec36189b30bf60af2212c1d7009a00044dd86c313662f1c52382bd8c0226dc5c1898285230004498804d13761b0c4d982530522363c4c1429183ae0134000886712c6265c53c86010a321f2c36b8bc715de376406a8823105e0b6416883a70f4e29cc0cd8dcd063102ce2a5855f12d1013600089d710fa26f406c804d13d21b3c49180b312ae2ff4294852b13ea2d3c46140b3809a27a436789230176134c18e8001137a03644eb8b3f17fa1df43c2852b0a360e9c5c6828f01660e2c1d8893b06a6068c39f40b393ae00044de831d009a27a43678923167e1e145c6828f021202ec09680b307ce141427240b38e0a27d443e89ab08462e444f78e0b05f612ac30a86fd0b6e1af2026c001137a03644eb80b3063a275c00089bd12ae075c0268c2f124509262a5855f0e75013602689e110fa26ac59f878514aa0c5c4c88b9113de2bcc04c8a3f076e2c4a026c0d9009a255c059cdc90d29013630381d70e0a27d459f878514aa1dfc1f68b3d186627bc54488e280030c7400080b3057a1b04362891f13a60eac14889dd009a27ac71a8be713ce0be41ec837511be34cc52e404d8d8a1b0448f83ab061602ec58b8bff0dfa22fc46f856d0b0a03440e6821d06362fc43c28783171a1fd451d813902122b6c19b804d061a2dfc62987ed07be02440568425131a09242e085bf084e189c2c885190dd1109600b8051096a108c276840700b2111439385ed0f52118a148c2bd01661b0400086c5123e02ec18e812d084a27ac71a8291086e279c17c878f0c222c1456a8a64886f02cc15e86c1063a0004362891f13a610944f580bb052226344d1896f09a617d424986d70f96209441680c314961efc36f862b0a32390c660442587560c2c05d8e2f0dfa160c18687ed081e08e4005835b8c96174215ec0b30176000418e89d713d20af44fa835b13c210dc4c885f308fa0be436789230f1e07041d5887d15ca382c37e867103da15b446180d10a62378c18d877d0f0a201c5c687f5027216440848425066e14ee12285d888fb27a44f089910be627d44f78db70c2e124c69686dd1956319410a883b0596175c13587bd192510de367892310fa13b421b82f91c1629b430a8ae500d612ac35e861d0d06111414d83ff0cd910de27689e113ea27bc6db85ef14e90d6e00080b313d21b3c491831d075621f405d835b05f2382c3c7861115ca1bf405686bd0d06160c329873a86b7275c18e8001016602ec15e89f513d21b3c4918e0f075627bc16d88c301a2073423e42db9322275c2498e11026e08e407d8e130a3215242ad86df0e7620fc3fa85d10b1e187c21b42bd93d21b3c49183ab01762c5c5ff8ae50dfa230c471858301a20c6c3c18a3b025e2784156cd8713de34143418de70dd104be4f486cf1246341c70881370472174205dc0bb0d821b0c4e340bb93961b344f440b380020c740968315016602ec362812f1236094c6c8830d0736090c16d89d8825f02ec36280b300020c7409682ad19ee0b6c459812f123a2f9c490860b0d0a24543c38d5f122217fc5cb412f8d8a214c18a8607025e30a44888a6506561b5c300892105f21a146278da906b6191415e86f8865720bc4128a7314960c646fc86dc85b704b412983ab1b220cdc186804b02460e6c5bf8e3109a21b5c417882514e6292c3e583190dbe030c10a851904c2133c0188c6e855b02ec36280b300020c7409681d5055a249448e8b170b4a22cc48880d10bfe1f2a15ec58316410ab618e8001016602ec36281d509a61754096831504a60eac6c8833706160c34025812316fe38c4268824312f621fc40d899313c627c400b84930dae1f2c417882d018e29cc3df8319042a086c130871500a21ee462c424384a60eac19b804b02462dfc1858d91162e2ffc71586fd07be07f42c184db014a31dc13085590016090a13dc2530bce352c68c41d58c0e2d9416e892510a62c5c40f8e2f12d2160c5f58845057904be6c8832a817702cc000831d13ae04bc13d81d507820c54156860b0d0a1e1c305868505f236a443e86fb0df20e942c1873b19c6356c1268313000e02ec6a942ad93c227d443d897709a617544f78db70dba210441d8a730f7a0c6c52e83190186035406880c70436230c38a87090f721dd4023853b1322124c2fe8cab0866319402a82ad05b514ee276841b0c1a2fb4265885f0a921cea097c12d03aa0cac4c8860704f627d4491812f13de0be43428c4f1b521be4322842f8b061cea097c60709260d8436e8835108220ec41e883f0f1229cc3de87710fea0c6c18c82150b9e0fb40978d8b0bca105c338842f146a1a8a097c3ed0c0e2d94122824d102a02fc097868b0bc2102c2c184e8825f) (ReplayFast.packedGroup 6 0x17f43a68841107a29cc3b88dbd0d3e08541658262801b272c275857f09c2106c66c800f001901fe00189230da200ac5de800119b6272a006c9cb0afe13ac2718b65017e2052001c253001a01fc0af86c3000604c44a5894d01b22cfc3c28d8f14aa251418b895114fe1a1433789548263094c1478d8f063a1a14212813109a20a42098c2530c0e362c20b813113762cfc3c28a2114aa20ec3bf8d490db904c630384290c021b5c3e5882f104a20b43d38a7314961efc18c86dd042a189c2e983ed086210b4098869907a110a64c28b3f0f0a288452a883b0efe1b741f686270c7617344694425932626fc4f880d90cdd0c760008cdb051d0a4614887cb17ce03644dd4291825a36e43e5428f8d8627344d980d9167e1f2c3c28a2114aa20ec3bf86dd07da189c2da89c514fe173434288d90c7627220c9c5eb090e1792001c15f00fe00340c9895900061a144aa8e451605000e1298a7f0bca254430580028327094c000819309d636441478765104a0c743428e4505210c7600084eb0eca20941298bb30bc90a3e000857f09d6138c084828f06361e145c681390382072c46285510b550a3e27580c301a22a5c46241938d8627342bb89c5032610740d3cbe71392182c37f41938d8615dc4e284f7034e1a140c989c8834f18342f241938bf637fa0afc07f001a27d40af89bd167e1e1452a8253032636444c883170efe27841f682bc83272cfc510883b0f0a295406c8001034e0a3c4f0874d03250a3e5388a9c82bf27d40af84d3096a000470f831b144220ec55989e10e9a386c4f7415f84a627d40af8991083a362c4f080d50002179c30589ef1b6e1d34420883b14e62aa418d85bd018603441f688c30aa2133a0afc00102be0c6c510883b032625743a689e08327183443e89ef0d0a129c04c8a1f1666023a0afc4f702bd01fe006802b13ee27e403f89c101b22cfc3e58785144217b452a883b0efe1b741f686270b6a17244f2407f805627dc36189cf04a600042758d8f132a2d9c59c804d8eca2092006c25300020034026806b07160ee41d883b700fe0a3c2bf86f90d0a363c0c98b3f0f0a29543bf83ed1432209400082530afe363c37c868505220af630385cf04720b72148c4d10dad064e000858b155624c44a589bb130a180436b87cb104620bc06180d1074e1e9c70188b906a627f40f7815711ae0e040c9428f80d60e2c361894d034a26cc4e480d90f962ad42fd860113fa27144c38dd7153901fe035838b0d8600040968315030e153c4a681a50dda272403f89870c021b5c3e5882f01a21e9c45d89fd0702236203fca290c4e153c376894d071613dc30685e50ce21bdc2d585a9038212342548c9703f60e0469d406b8d8600045798b1f0df634744e486710d1638e471689c50bf601ac51489b301b21f2a035c6270cc6236469d821d0d3e2d1c18c404d8002003436c83270baa162c015812d062a26ac4bb887b10fa01342698187163e1b4c4de838b0762114c3f180d9167e24ec048877d0f0a2ff41d38a5506a20d4c230850b04f2056429e404d92ae00040068253062a01344de80d9167e2ff43c2851914aa1dfc03f806b034f264420e831702cb362c4f0406b8dda1ba443e845307da094c306806b0952111468f86f70b5a07bc1d18a3305360992088c68b1a3d01fe4e5800d12ae01344de8b3f0f0a29543bf83ed01b211843c1876d0efa1f745fe851910fa21ec4d58001062a1bf437d8d1d0ada1604345868f0e76023c71684a3012227841f983f913221834035843f088a105c2d084d702220c2409b893b0dd21bb403e86270cc602c44718383059608740b78297052609c464e404d90fa000412983150a9e28a4376804d076e01fc20e8d8b018e17ac34286f702ca230c5198bf705320a6c028826082cb0e043a8866908e216b206ac5ed0bfa17a434289ee818f1a2c2f5407f90fa114c1db854f0dda28a427b860d00d612a441c85a9088a07bc2be8af91466193c39d404d9452189c43e8af30dfa1bec68e89ef0b021a2c347873b1a0e023c2388af90cc62784471821d06321e0c51d85bf0bda17f44c884f700d61112025c02b13ee1b0c4e788851c6e0002006c02b13ee1b0c4e7888504a6000418a83091c6e270406c8b3f17fa1e1428c8a550efe0fb4374800d132a0c5c4f286070cba192c2e7867d19ce15ec28b81651b5d0036278860d0836340c21d8b5f0c3e126c33e40018002013436086c500fe012c4dc891f13a60364185800d17fa14a429589eb169e22fa006c00d000a1fb2025c04d0d8a1b0c000812d0096270c48d8253061a36444c4839b195d012e03f804d0d8a0004025891701b22ff428c85290a56249458a88b28097013403f86c300020c740968253061a38c402580c701b22ff429489cd1b220e6c26887ca818f1b0c4df89b3137610a45f3839b136d012e129831d00fe0eac19b804b0212013466e86fd19c206ec1bc8b7f011e0f7c0e080a504c2085418c8b730f0a03445c6813880ff013436286c30d82000418e807f13a6270c48d89b504a603640ff89d50f9617ec30089d11706262203fc04d0d82000403f89b9051e254a03fc291009a1b143618001063a094c03f8e0703ae0a3c4df89b3132e258c4338429130a069c06a80c70e8626dc3038d8b0bca105c34289bb084a0af424988d70dae2bbc119882d0596)) (q (ReplayFast.packedGroup 6 0xc2c09b82390c45000e0158001069227dc1a28957062a36041d5812d0006275c58f80c0800700041a4812d062a360401589f7068a255c1d5804b13c2094c71889ef026e0cdc2ea887d0676000c2698d9102461c844c88b7f0f6e124c2fe8047009a337462984db19ca15cc4718037007618dc2668cc707e626f2025c253061a0c2c33a839a800700041a4834512ae00ac4fb83151b020eac1298337025a0c3409381bb00990006000800300d61b04362804b00de02ec48f857f009901be0018001009601ac362812d00de15fc02681311222048448b8b3f0f0a286452a8825062e247444d89210c021b5a090c06b0006012c000812d024a01ba05fc60b0c4e313a037c0bf1681012e03586c300060004015812d110a312c5ca89cf04a6364408089e502422704275804b13f22f9c4f9860b19c62b543ec806f18ea15ec33e406f9b22182c56a87d904a6138c0918b7f141e352c03780a90b5d012e0158121138201ac0258c4a824300ac0358c4b172a04b436189cf1b2204044f28ddf13290406129830d1b220e6a035c003000200ac4fb806b017627a42bf86cf009a248a035c003000200ac4fb812d00d626f40608131132204046ef89e0820301ac4de812d000200ac4fb8003018215fc43e860718521f6459f877d0f0a0e9c52a8da70efe14641f68b630df21a2c080838b074a25f449d8a831c7d040668e873b08e21722060c9cb0da2248c05fc2530756013419b85811ac101ae0018001005627dc0968125018101361d586fc800700040158003017627b402686c112a601ac4ee80bf1372036459f8bfd0f0a288428c8a550f420c5c4c68b1f16ba30aa05fc003009a1b04362891f000200ac4f680bb0afe13ac2708e0d09c60f9c09180bf0c2a129c51f85a90a82096a05fc003000200ac4f680bb0afe13ac27083e7009a1b0418a812d030e27ac03589dd13ce280c3a68633108220ec5398aa9063616f406180d107da2fa445f406b8006013436086c5123e000401589ed017615fc096831500d627ac05f89b901b22cfc3e58785144217b452a883b0efe1b741f686270ba608e4119822b11be1fb431d8d7313ce09741f340bf89d6138427183e7024210145c28613099a2d94080406b8006013436086c5123e000401589ed017615fc0968315030e1be458f89b9076e03645fe8a930a321a4432586e8809b0004015800313da02ec2bf804d13c202fc4fa806b137a2cfc3c28a2114aa20ec18b874d132227bc2788615094e16a428c86e30c4e18fc35e82ef11c501ae03580bf009a000c4f486cf124621f4000802b13da02ec2bf84b509d6389427084e302be048c3448615094e023c33c85410b5101ae05f89f5009a278400189e90d9e248c43e8001005627b405d857f038626f459f87851442295441d83170e9a26444f7861500d5070e05f804d000627a4367892310fa000401589ed017615fc25a84eb1c4a138c091815f147e18545cd415f93ea278400089ef1b6e17bc3a68841107629cc554831b0b7a030c06883ed17d2230a05fc04d13c2000c4f486cf1246255c43e887b12ee26ac000802b13da02ec2bf812d062a061c58f89bd07160ec41db845301b22cfc49d80910efa1e1451083a70eba29543d0835306a20c5c4c884f1095216bc2d481c10ea214642a98543078e230c25f873b0552070c0ae83f70c322a6a026c00313d21b3c491887d000200ac4f680bb0afe01344fa828f017e26f406c8b3f0f0a29540af89ef0d061a246d382f50a32230c3a88a490b5a114c25082919a3a1cea12ec61109e2129c2d48519097e1b8c1f686270ba631e412e86bc82bf0004001802b13da255c02689f5017e26f459f8a2110761e843be83a701b227a4367892310f625dc4d58c390dbe14840af830912750a3e02689f5000627a4367892312ae21f443d89771356000401589ed017615fc3e2893b017e26f406c8b3f0efa1e1451083a714aa1e8441d8da708c214840af89ef0c2201aa0afc19b0dba18ac42d89790792074c1c78a9a817f12d47078e2480d71c0450f8452809b000c4f486cf1246000401589ed017615fc0968315030e38b437c8b1f137a0edc59f878514aa013432586e90a32369a026c6910e7600362a18c1c800700040158003177a003402686c51682245c59f878514aa1dfc1f6806b123a0c5c48884f10c1a106c5af885f0876126c4b4406b809a000c00686c5122e2cfc3c28a550efe0fb4510883b0c0e01ac6f9892480d7000c006804d0d8a245c485802b0c0e2cfc3c28a550efe0fb451087a1177a01ac59e838b186624844fe88ca809b00340158003177a04b40008923137a1b4459f89cb0f0a28842bf8a551076057c4f08607017e17946c7868b0d0a369c4f7877f0a320fb402689f51c5a1cec6cd8cd882bf248c36889cb00562ef418b8991026313c463540bf848a2cfc3be878900021b444e580bf0bc215fc6778dc3065902fe66d8000809b1b74313863b0b9a238a006c02b00062ef418a812d000200343628b410afe061c275885d124a138420d804d017e24745f38e1b124102fe3038cd9001e01fa026c6c5168215fc27584e10836244442e824d0bbe01fc48e85ff009a1b5a03fcb65017e2032006c02b00062ef418a812d0002255c49186d1139615fc0c384eb09c227d420d899100fe19c434285e10bb627bc00689e11b6e) (ReplayFast.packedGroup 6 0x2b7425f40a38efa1e14403875d14aa17640bc817d097e19ec339815d02b234a203dc0011152047c036815303ce230c05580ad012207040a880c3048a0c7c3be87850f06201c3ae8a3b026e030c036887b12ee26ac07a8037007231744de826b087a278429585ed0c2a105c0bc89ef0bb205740ac867b13321cd2001c11f09a621f419386f10baa094c390833707361edc09b83b908a613bc27a84f3008e018406080d919ca26f44c889d7022227842f688e3000627ba03bc001115221f405d825301aa01dc4eb80a313ea01ec08d81170666019c0fa83170222238c4f7863b0dba210441d8a7315520c7c061815509f213f44de8991083a21c40b240a380ee275c00088a901760354129887d00f6046c08b83330122019c0fa83170222238c4f782d5014613e427e8143137a264420e8d8b018e27842fe863707e62f843b580dd00e20d7446140a390fa000445480bb00f6046c1998067022227bc1298117062e238c0fa808901aa0c540aa80c3063e1e0c51d80a3132210746c580c713c20ef443889bc8147183441c8cb30aae153c082407b8176094c43e807b07360ccc09b830d09f213f403381f5062e030406c89bd132204440a688e313c217b44f780c30c6e2f8203bc001115202ec06a8253139621f443d89771356049405181090236045c4fa83330122019c18b88e3022227bc16a82f50c762b4430681490dba2bdc3798aaf106a210441d8ce70a522f943ee876f1656278406f80dd019a0a4c25c83ed07ee10fc03b84170e621cb426b870b0aea09bc042414984a6019c18b88e30c1a283457b86f313de339c222863b13c20fb469e86dc81ab094c43e80d5066e04dc22980c119ca1c744f040d5842a094c43e811b022e0ccc03383171a2e238c303821d13c1028e00088a90176094c43e80d5024a046c08b814906660c5c47180a305ea27bc088ca3f141d028e00088a904a6045c0a4831711c602440a381430c1a2abc0888a0d15ee09a44f78ce70596028a092c0bb04a621f419b813708a6064c06c8ce50d0a183447182f513dd035605d8253000222a443e839b02360ccc16d8067132210746c580c713c203541de89bd07e61704402880314e6295418f8ba90186049446143bd9bd231da16dc87d000222a405d82530736046c19981170c1a01b413486f3015611140aa83ed01860b6c18f8b0d13790b6e306825305b50e6e43e833700f204da051c0a313c218dc1ae874911850d7643d8977135605bc1248191032e055c1b6893b017a141c1ae831f01be03341cd835306aa0e3c1c8827314810e6e3c8879315521db42e183f712910d763be8783074e1db451d8353052e170c1c78391067711940108c9c85eb02ec4c8841d0926362c4f085fd0c6e0bd2199c253011e0c763478192862f33941768b1d10290bd605d85bf1552204c34e867103250b6e18588151966101c26642ad8d660a3e05786b484bb14a44de84ef00b9096e2a6873a84ab18ac61c87c883fb1744330864d0e76150426441c384aa179a0d8cd850b79057e54683d0825f07241e2412583ce0552090c841107629cc5958319135a12e202fc05f13ee040e36589228097247448b89251222012c490405f800227dc4bb887b10fa22a436386c913d2272c129811f06120cdc09b893b169601844c8807909de26f406089e101b217b430589ef00be13cc4eb405f87e60e2c249805f042a098415c83a3077a05340de80c309d212f420b87d70e6e10b202fc49307e6017c2e08671100617ac3df88ee81b30184129833704f632cc1d1814c8183181c53e407980c205140a883a300df00dc130404b8c66012a02fc4930bfa0fcc5d585c10c6a18a43fd880315520e9c42187bf10260d4437a84350d4a0aa404b857080bb146429884cb01e2230a025c3f30bfa00ae5e5874c8007124c1f98637198d000618a802b00020d241a28d8113ee255c1d5800301762c7c0008349062a360401589f7068a255c1d58137002e25dc4d5812d13ae012c4f0805d137a036402f89f50a522f6c5e787db1b6e18f4316863f15a60be43c788e307b207040d8837506ba230c0fe893b158205e4048807902ba1c1a02fc001069201744de80d9009627844eb83151b0200ac4fb834512ae0eac43e8ce117fe0de447188c3043a24ba02ec00106920d144ab83150006360401589f7017627a44eb804b00de017c23e82f90f1e27841f389f5075604dc43e86fd15ca34bc70585830d06299405080ad0e76230c068853100ba0854118831f11c601f631f8b8880bb103402e82f91b06098401e86a908f6131419984e480bf04dc2768407075604dc032887d0dfa2b942c185850ce22dfc03e8e0b0d06185402f873a80fb27d44f089ef1b6e17bc63286dd1a5a123441a8215087a201c13084170a7501be0008349062a360401589f7068a255c02589e1000627a405d83ab10fa33845ff83790dfa2b9447188c30b060874068831f0f0628ec156404b80020d244eb83151b0200ac4fb834512ae000c05d812d009626f406c806f17ca27d2037c3ab026e08e443e8ce106f21bf408185830b0a341c5bf86e907be158c23981fd00fa017401e404b800600041a483151b020d144ab802b13ee0eac05d806f13ea0eac0258137047221f406089ef0c22360c70540c193ae264424982db1aae230a037c0bb025e01ae2c186fc8097))))) (q (q (q (ReplayFast.packedGroup 6 0x19c5094213818605320d8c0011152049636589230d92306c4e5410780ce054a070c87d066e04dc12b814500bf07cc0f0808e80bb2474488849f122d007e10a861c80370004454801f12461b444e5805d09e6275c27a899109de26f436789e912ae0ce402f801b13de1a140e480e113c235dc4fa8d050dd214640928a0b11c636743ed40e1803627bc00088a9003e248c36889cb00ba13d436789e910fa017c3018d5a80370004454801f12461b444e5805d09e6275c27a899109de26f44ab83390d9e017c378849301c227842fe83f31aee006c4fa8a2f159606c450540e1800222a400f89230da2272c02e84f313ae255c27789bd0d9e27a419c887b12ee26ac08389f50a523314070883b042a2cac25c83ed0ebd041e4ab801f12461b3c4f4800111521b444e5805d09ea264427989d709261a5c27789bd0672017c08388e30c0e0b5464588c3036619c434582490dd21bb4313836d0d4632044ff41b38df213642f1405d80be0004454801f12461b3c4f486d1139601744eb809513ea15fc4ab833910fa06cc345868f0fc216bc687846f0e76151463888c3057626f20d9c05f003e248c36889cb00ba336c4eb40958afe21f437c868b0d1e1f8470e8d0e80bb017c00f89230d9e27a40d989ef0d0a255c04a89f506720004454821313c2085c02e884114e6297411088e280bb1b7c662805d137908863058a16842f017c00f89230da2272c36789e90d0a07244ab83390c4e1b744208a7314ba238c32d86490e75084e02f801f12461b444e586cf13d21a140e48957000222a412e86df108229cc6de82151776194c102c6450e7507262c186f88367255c43d89ab12ee02544fa801f12460ce407086970da2272c36789e900be06cc4f08db70e9a088410d884110761e9c5398aa919320594641831b0e6a030c3848317019a264413389bc8367255c43d89ab12ee02544fa801f12460ce407082150da2272c36789e9000222a402f825d0dbe21043d38a7319320594641831b0e6a07240d98b928393008c10a833910f625dc47189fd042e0e2c67787090df6160c30380cd0d16173c20589bc8367255c04a89f5003e248c19c800111521b444e5825d0dbe21043d3816510f626ac6418c990e6a11244bb80e114e60c6c01188350f1216cc02f82890526160c67784e302120894102832c812b017c2c5801f12461b444e586cf13d2255c19c809513de1a1457986f90b0634143748519015e27840d989bd024a238c10e83190f0a29545058991083631543048c230e75049604c868510fa049404587d50e7506ce37586e91bd2212c09282bf04260d5c14040af8c062cf43c386b30d6a2be405784b0812b007c49186d113961b3c4f48957067221ec4d5805f012a27840e488e3024a06a44de82db00421ba412488c2835337a463b84c908362be421784e0824b1a2c327884b024a1bec37c827d037a0eea04ac957003e248c36889cb0d9e27a419c80011152017c04a89bd020e238c16a8c8b118606a43038c290366341c37485c91816157c20841b38b06152c28b86fd196e138c0d983ba835321f420d8b830c0a217c126806d0f02092457c84090e7637c4571410792ae007c491833910f626ac1448ab90042230a04ac01f12461b3c4f4895700be1b444e58339000222a458d81a9118626440e884930c0e08cc47182d5158a0f4410a87a30b961dc43138d070d46160c083401b80021eec3f8842d086a011c00d87b90f6a1cac3f48057010635c44328094862f17f42de83ed07e613344de42f5823205420e4c339043a18dc52382d5063207240ec81d10f0628843b68a3b0f420a5c2e18165067500860e88c8b01ba14ac16c82d106361e14510875d14aa1e840be84bf07961194010872e85b7189c331864f0e76160c2708417083626442fe849307e6331a119c23316010a4e330864d0e7509fe008881682433314294812084f3053c0aa826f823a019c047424b99d61c4a122cb0d063505961ca85128293079c0474143911a1b4444f40e18632038451087a11076320c36e8dcb0dbd049613f884a81c30c645628a21039207643d0883b07921b7436f862b072a18e469240d58426212a03dc57f0df2150c2a9868b164101de0058b4c803f017c000887d1152255c03b811f061224ec00189e900f60cdc1cd830b08a613bc27a84f3137a264400f89d680f701ec125824f000222a403b800313d2047c184893b10fa13bc27a84f3137a26441f389d7003e023c2c28d88803f0004454887d10f625dc048808700ce028c46181d101ba14ac25d8a550fb62cac3c2880315a61fcc18f817d176e085400f89ef147e09ac30889e117ae087410d84690e19028e0f3814d01da038440a407b849e00044548077023e21f4051806702a601ec0fa89d680f721f400088a900ee093c051811f00ce054c0f388c302a2030c001807b07ce33ec27389bd0ada2b3a051c11f09aa023a03dc001115201dc08f806d02a607040a88245000627a4184893b012202b405581e7118601ec10a826b0bda184c30a89e113de04dc10d821d0442030c00088a910f625dc4d580f5007226f421e852b082e028c18d80d50c6a16ec3868aeb097d035629580d507ee1c343aa875b15a60e9c40387710bb219c4092838b07860e4438184830ada0574287412586a60d440ad815d02b21c2c13c40d58b7a) (q (ReplayFast.packedGroup 6 0x6c43e88a9000602ec4f486c70d9e27dc49183ab023e007e19b86fd058a16145b6808e80070004454887d003602544fa805b13ee000c0f981e903ee017c4be88c313ae1a3c380856d0a620704545400380b627dc04a89f5000222a443e801b024a134c00189e1003e2a8427784f3132226f44eb8529093e282c4f78b2b0d0a0bf441d80a70dc60f4c05f401f824a016c4fb8001115221f400d801f13de1a1417e80a7075a25f41e9806704f2182c0a9826b0416046416d40a7828e0f7a00fc12500b627dc00088a910fa006c18a80a712fa007c4eb857f1a8a1e5424485af02aa1be4251868b0e762d7c63885450bc2176c6598104803f02544fa801b00b627dc053887d12fa0eb400189e10c660004454812502821b744de8841093e09e4539899101860c7c306801e814f049402d89f718ae01ac39d80a713ae15fc3ca846f0b5d029e05389bd00b627dc62b812500d61cec00088a90006278404a89f5093e264420d860d00da100c53b40a780b627dc092809513ea000c4f086330281000e09284d300b627dc04a89f5000222a443e887b12ee26ac00d813707160ebc1d2897d1276024405389ef00062a8427784f3132226f44eb852909262f4c36f80dd019a20d441d883f074e2cac3fa835106a612e4588858f07de06842868c250ea60aa415886e0814f21f44ba80e08007006c02d89f7026e21f41d78b7f012a006c02d89f7026e21f44be8125000222a41f080b1137a000c08c80a713ae15fc3ca84890b5e055437c84a3031615a45af85e10a7d029e02d89f7024a025415d89f480070004454805b13ee049400d8137014e264404a89f502a6122400189d68163006c1f080011152016c4fb8125026e029c1d28095062a053c0a98155023203d40788815071208b40588795098e07f2058c71100360f8434b887d00b627dc09b897d095e02c414e8b5a829f21f400d805b13ee04dc4be800100ce22a209bc12500b627dc43e801b07be04dc4f78685028f25d42c28700826f006c1ef812509a6016c4fb809513ea0004454887d026e2a8427784f3132226f44eb8147000504de02d89f7024a006c1ef8001115221f409b8147823a2dfa09bc1530c0e30a4101412580b627dc00088a910fa006c4e586d10362248a083c25316b10386342860303921ad46d48204814f181420d87870dee138204dc60508361004220405b812a27d400088a910fa006c36586c91246272c08f8125028e13bc27989bd13ae14a45e980c3029a1f34509805b026d025600088a910fa006c18a809b19ba017c0df89e101c2248c36889cb014e0254550899107e6053c1d783a512fa041c06180dd02c2230c08c8379182605b2083c87d003612f43ed8a7316fe0f841bb871d063d025618a801b000222a404d887d19ba017c0df80e112461b4405384b5139602544eb89e1029e0ebc4be810702322dfc13c83e101860ddc1bc88e31186041410e8037063e360c3c2860d14aa2ea44c841078002041c454414f81c2248c36889cb003621f400088a90136337406ac05f042d029e4e5887d137a13bc0d4868b0df61be41d2897d014e046426f83130422031a053c4ef19ba017c0a98145029e2bc405380e518ee0f8422b86e701a9038600d887d000222a404d8cdd00be06fc4f083ab1c622b9467083a907be27bc338837911c60b2c31b88c3043a038410980dd063e1e143c18a55147612ec438852b15622642109c9bd155e13e44c889d70bfa124c2df8acd0d41038600d887d000222a404d8cdd00be03820dfc09b000222a400d8315037e248c36889cb04260464137831709b6137437e83a5062608446c5426f90fa026c00d8cdd000222a40df89230da2272c1378212862f06fc49186d11396000445482130232047443e801b02aa181c5bf820b04d60b6e01b8814842706fc00088a90136248c36889cb003621f410982db075e25f4303806716fe06cc13486f70bc213a216dc9230da2272c43e801b042f0f7c37e858516fd084e0df80011152026c49186d11396006c66e887d02a6080c033897c84070f7c37e80a70b0a023a0dfc01b01360004454887d03630eac0b1c3df02c61f32070c3ab07be03840b1c11b16fd026e00088a910fa006c4fb86cb0d92248c4e5811f024a0ea404d88e313c208740a384ef09ea26f44c883f30362284c0b08b0d063d051e00d800111521b2c49186c91396047c092887d042d049643e81f31426051c070409b8036000445489f70d96248c43e81251426181c033809a82c3030c06e814d1186029c6f74125800222a409289f68137094c5ac82688007000c2498529000222a436f8bd3106a20ec41e883f01be037406683a716561dc43fa88c309722c442c783ed0ada084c4918001115221f443d89771356006c30380611852019c4be808f037e055c0b08163102a24ec101824d04560d4c3858a7f0ba60e7433886270135000e000800311510aee2458001115221f411fc607185209e20a0c01b000222a4277823f1246278443e86dd106a21041d38a730576030c07a80e50636357440a832911c609341878b2705d636542b2893b028225f41a884e509c609b42ed85850592023a15dc4ef02aa0a4e030806d1aa509f62f584df0e05099e030815484bb102c266423f8756047c070414783e607840a3808f04ae0cda112c40f047e174210bc0e102a6) (ReplayFast.packedGroup 6 0x1b5c3008921012a1a1453f824d0c0e2d0436284ef00fe01bc2c1885c8137000c362802312160d1c01f891b00422d04000888d00d6244449285ff1aee1b5c48b882509de1d9204ac121122d01be3428a7f049a181c61484ef0036203432a80e50e820972019c003068e0caa011c033007e0084001800104a6008c1d58337023e04046c888a11156228c44b80b51c62229c319849318ca19c413e402384a600cc01f8021000601bc08f87cd061a0ee41858125169604bc05a8023129e25644058951128a252c0028061093e04444aa406f84a600cc01f8021000600044558891068e01bc4518be703fe229a037c003068e00fc00088ab114200845c18a7f112e1a1445386010dae20940588a4b198a2272019c03f0042000c3618001113e2734129806f07561f341858d63022e046c1998107024a1fdc0f9857304f6064c22d89c5006617b43388633144a1234632406f80061b0c129803f139a000444f8021129a0d1c027838b00b610746c581a71389013e00080030d86227c01080a70f9a358c4e4811b0666019c088403f80061b1401f802116820004446806b1222246c04d89210926180442986d9009e242c66e805f01aa0e2c1d783a512fa2dfc484806707c20ddc1bc88cb116601bc48e8637043a16fc3fd880510060e9c53987f506a60c7c0b981710b3101be00186c500422d0430381d504d6245c10a8748809f00fc00186c500422d0404d89210002223403589111236013c04a838b00de247204dc8530d0a182c04c8a3f1b5207246bf86b4812b000c2ff83470dae209456587fd105a1efc41787a700021b144468b410d861b04249809480df246c30382331196026c490868500dd026e1a3860109260b544fe890f0f45013e00183470d8a00845a08001111a01ac48886c30d822bcc0278921123a280424986d7105e209441687a715961efc3fe8095812a245c1f98c99008d02561a384ef163622cc0e887cb197a29e2035c4f5083601b4306878110be110c23689690b061382027caf31242181c11988cb05aa013c48886010926031a027c60709ea106c036809b10be01ac4b4403f8042025401f83ab19ba358c02f8162807f025401080030d861b04000804f021a0ee4129830d06162d2c092812f016a008c4a5894f101625144a88005002e01841f98453022202446728955119e124c31b896d008d008e1298021076e0ec41dc838b00060d1c09b8023028200fc00280610222269c4b98877020a24e201fc3e3007e1084082892a82831ffc4dd800500c2044209bc253004226d44c4881d13a200141f98453166e339410e88da816b17b46b284d08047000c1a383a10dae208c41783a70f4e29cc4fe813703360d4c18c831b06a20f2464c80b5042a008c1548207059621240308260826f23342b08ce5125504be08f84ef19f632441f5412584a6030416e410d812a306c027c0950042000c361894d10d6266c4b389c3068e06944e480a707160ec41db8933009e27142fd805b021a261a02dc253068e01b43068af704d20854165898111a9013e12986071b1608cc6a6804f19ce045c02d40a780061b0c12980210f9a358c185811702361fdc19981930182339433889c51a7623642fd8637043a257a04ac02100061b0c0008315113e228404a8891075638c457288a70ce22ffc0808d911112228c12188970c6e08745d5889c812b000412988a100061b0c44f8847112622640108347014e0e2c1d8888f024a227404a88a3020a17fc2fd8897114e1a14681410580060d1c36b87cb104620bc06f80cd074e1e9c53983c9079604bc18c409594fe041404a41258002008405383b1111e0e2c001834711421b0c44f8847112622646c88e45112e228c2ff810d8dae1f2c411882f104a0e9c3d38a7315960d4c1e483cb06321ff405a812e814f000c1a3800104a62284361889f108e224c0108af3114e029c44e8105114617ec36b87cb105e20b406f80cd0f4e29cc3df8c990632086c603872500ae364444b83f317a904163038b830466225c444860109260b54063c6d7121e20aa053c0010006008457988a7068e094c45086c3113e1b046c88e45112e134445186d70f96124c4178825105a030c3d38acb0f7e32643fe80c7008e0fb42678b710ab2029a023c42d086a011c68d8056818f1a2c0638703082e136454c842c81c3150c4b440bf8bba1b5a058c00100061b14446830d06161b5c3e58817104a030c2078a4b08a2133a057c3ab1ac63382053c00b002609fa04ac685114d01be32880ae8043000c36186bf0002312c4568885139e047c01081c100de256c1a382530f9a025418683a313e60c2c29f87cf13ca0184523826104622392037c05f04ae2b62010c0030d7e000445686c3139e312c08f88850042094c08387cd061a284c18580670b7201bc3e7402180061afc36189cf000222b4625802113e6025608f88850c160364053405b84a60364086402180061afc4ad83470d86273c00088ad062a02541c580b109de13d427989c1132a276c30086d7105e20943d38a2f1596292c4fe805b11ca00844f28d0d07e6282c46385bd0a322fd2010c0030d7e23941a389af11062ae401088c68163000c35f8001115a1b0c4e78c4b023e0514053c30d06161f3a04ac0030d7e000445686c3139e306c625405b80061afc66289f88037103c5ab40038002))) (q (q (ReplayFast.packedGroup 6 0x28fc0d0824f04c5068630a8a3f1a42023a0a7c5fd029d066e682873b030f154c3744173892a32c20b6c911068226420b1c06702a9058616a8c88829f0fcc3198c671b69052629a83f70971051e29086de828b22ac1a589f4828305044614043808635020a0c30f10e904de30889e080af015c35c413585b2125c5dc83ce825f0c141928235045e0c1c3e34121896e0fe4530813c822f14dc527402f983a00bc59e410d87ee1302082c6630ddd03b664180ec820303bc69340ed9b7e32fa03ec07d14b903a622e849881c729142fc40e18bfa18dc249886281bf0c14011832501ab0c1c01040cd85aa031e5e08bb681832a3454240b580420c92058c231044e2032053c2291b3d026e0e88531149d02562a3840a80ff03cc5b0407b823a139a037c37f07022322035c035082501a66a9803b0999017607a881480b70dac4644057891a1662027cd1917590136127826080970184076814d03b60522024cd63026a0cda023c657112900be239802e807f1624274403387d613a2017cb3d0ca2104401d8bba8047038c0798814804308a411a8814803f30fc631401b805e00ec21f40039a72000600080030d821b1400d80bb172a229448f801f16f2274a00fc003003602ec36086c5123e0004452811f172a00841d58d63003d0086001801b01761b04362891f000222944a98347004226e401189dd0066279c01f84f5131a0fcc6bb85ff048a2cdc4f580dd043a22fc46f865907021baa01fc01b00061b0401989e70046277405d8001114a1b1448f80211372254c5ca8347008e030c5fe87cb0a5617b42ff88bf131a03b40368d1914ed00ce00186c10036008c4ee80bb00022294362891f004226e44a98309126e0d1c4d1896f10e617ec08287cb0dae0e441c780df019a20bc3d38a731932092c18c402380061b0400d80bb00022294362891f004226e44a98b95068e008c4f386110066030c06e88bf007e04844f5403f823e19443758c1d031200fc0a64047823e054401fc04900ce382a019c01b00061b0401189e70176000445286c5123e00844dc8953068e2ff42948a9313d5008e00186c1003602ec00088a50d8a247c01089b912a6047c1848937068e268c4b788730d86008c27a85f507ce263408287cb0dae124c1c580df105e20b419b87a70f7e1fd46c48c990ada011c25b858e8047000c360801b0176000445286c5123e047c4a9834700460f9c5d6402392a601b4309815102a6030c0e0897905962c1c65a4021823e13bc67d83e700da054407a8d188037000c3628001062a008400d802316822234429857f09e601ac6a28e1b124200cc1e081f70f2a16bc237848501120bdc5b6827907c20e9401f891700d201ec492403f8316153c07a8389101a09342b2403380061b14011890b068e00845a08001111a01ac488801b0afe214c34b8601006600fc48b804b0df21f2c34780dd0fc222cc2ab8d0e807f008c00186c500662474485802116820004446806b068e006c2798d0117ce2492019c0030d8a008c485802116820004446806b122218041a3801b10a6181c61487e10066249419586d6806715fc37c8e2d1a1e1a2c070402380360084011857f0066047c27984e28067008400d80230afe013470d8001114e000c0008891068e094c0118d8f112e180401988a3007e2f9c455403f80060d1c00082530036008c0108d8f112e0c540c38b1f113a0e2c1d883f3111e1b5c4108823105e20943e5821d074e1e9c51780c31a2a22241a983cb0972221c1c081570382371a019c00300022244129801b004600846c788970c020d1c4498899062a362c20b80331156391444e87cb0dae037c412882d14961efc36f84b70a4210c45a182550e52015a019c2531b1e061c15e8e2d01821042011c02100061b0c000889f0066272401183ab0f9a2db46b1811b066500ce12986850325008e00186c3129a0d1c000889f04a6013c1c5805b083a362c4e280e900061b0c129894d0002227c027838b003600841d88cf100b610746c589c5130e18041a3802313660fcc3e586d7166e030c06e8823043a22ec1d388d903d6155c1a983811899008e00d80030d86094c4a68001113e013c1c5805b083a362c27c8d008037008400186c500020c540118b41111a214c0358033003600fc490868505f2182c6278da91ad21aec0e4896907be12c40548649075a09ac56481b3006e09e201fc0030d8a008c0108b41000222340358911003624742ff8033123600fc492805d0c66124c36e8c65179a20ec41e867105961ef45548771134a085410e88cb00de01fc04a85eb192a098204ac4ef10a609442ef805f09ca09e408c80f5101901fe1268b27192a17aa037c4ef10a610ac135824d04a2018402f880d01ca09e200dc03300061b140118b410042181c00d89210d0a0be46278da9039219144b4401b80061b1401080230002223401f89250066214c3038c2900be246c5a0806b1222124c300801b122e14a4303806b1222214c36f8bd31076030c3de8b2b047e12e41f6806f0bc619c463286270c761734465406f882e137421980510299006e00186c5004600845a08001111a01ac48886011236124c01988530c0e30a402f803f124a13bc00d827901ca20341268b5b1bee29fa019c0030d8a008c48d802116820004446806b122200fc492890b068e026c48e86070066) (ReplayFast.packedGroup 6 0x10561a78242873f2cfc481434f8d8a0e82098c00111f103263d08a810d8a04c200fc01f060203220d4c6530c1e1aca064c437019206a4152c6c5116506a63618365069e0dec0d482a512c10d3e2198c208353010c36288cb03522482158ca510db90a9658f857f0782336c36286830d12214c1dd8751036a10c46ac89688193230c491836506f6238c368804312760e7c4eb8923170227bc46183c113960a942bf887d01910a96021839f088a275a00fc301003d02d605a88c2803f007c36182a48553305c28085aa854b007c0e9c6d11245071e1e583c9038e10ba0ccc73b0d16051e36789e8803f10dc021839f082a10f41a780430782111400f891912462434428891310a622cc2bf86f9058e0eec3a88199037204c441788250f4e292c1e486df085e1464224892082631b5c360891f1c3604c441b40c999b61a0c16383bb0ea206d42188d590e75007e362834f0782272c2bf86f9058e0eec0cc81b9118621f43a8887b12ee26ac1a780430192074c00f82cb054a189c36e883510760e9c595835105521cd415888e30012316a00fc3c916fa1e743cf8789074e292c1a881470dbe186c2998a9b003e0abc19642a58afe21ec4bb89ab00860a9436f842f0a3227bc224cc2b1c36111e1f384e8854b0b2c461887b12ee26ac41a883b074e2cac1a8826d05521cd415888e3054a020462d40c980860f2c3ce879f0f420e9c5258747028e1b7436f84670ea6007c0648138888b2c7c5a089ca887b0c0c200443b88f216b221bc9f5086b1b14492443380860e7a218c555135110be61c814718f910b64fa8cd313ad10ae3a381b08853014466744218396034c0bc4043808608cc21083a8884b034c3918425027910861808420884b034c0e5872315a606c40bc817d0126068a210c0430466249c1c6893f06060ea2201c5530cc61ba21e1caf90cba17221aecbfd0a321bb216ccc9b00aa0b62021c00100860d2c481804306020cca16cc8590831010e02182d907a50d1632b855f0dd1025e04b8a6085b31b0c1ae42499b621bac30f873a84370dfc55286eb0c3e09220e7c38d02430c0c49d40b386fe3662021c0b3071a010c47c83011231035e35486e8808708cc1a280b3071a0e441c7838b163e086c479884d11da23ec47381d70806240c1e1882f104a20b43d38723145e2b2c3fa8c991ad61c5c46481cf0fde0b64458806f0086146428d8527170e106447e8c9b0c5204842de404394f2164c6d084190086035c59744038716100c480441791fe0d7e360890284370e2c1c6838f04360d7c180841681af04ec06b8a60882f1a5c58f891b1226075c1f788b301a6105c46582d9140e076450042d981a6075c5df86d7171e0b6441781a315a6104220bc69705aa2f1c3e98a0714020fb411b875e87df05bc630435f87160e3410d830112422bcc4ce4345868a2414059838d068a0c0449240c18d8227aa059c3ef11f202cc474838b068a241458f88fb0dfa15b42c1835f06da016c45880c11ad50d7e6d886eb06be22521f7c30307de0c04484441592361b144eb440b8d8a3182059c0b3081624041818938882314ac0bc440b87160c2449d8af315bd100e4818af30d8223fa059c0b306b7248436289ee816702cc47c8303126502ce1c5834506b602cc200c90907df1b1449d40b3868a0e2c25a83ef124a239c1b386fd0df61bb46d885830d0602cc2b143ef86060f8e362890286b72c7c4e688f9139224cc1b38db10dd61bb432385431c710d16119835b068a0ea60008906868b00041d4835b07160d121e9c6c312050ea600083a8878b1b0c1e1c6d70d8217ec30088ff11fa23c4195858c87530ea41ad838b163e0ef636188f887530d6c4814345868a23ea1d0c00111cd0e6e36189c886b70c0c119835b127e0e34180892686b70c041ad43698dfa1bec2c08e0886b70e2c1cd8369071a0d6a1b4c36906b90e6e1ae8b4107162c7a1b4c30319e90d76181893b071a086a1adc91b068b075c294886915150ac613b827319920ac219dcca710210cce1a5833f12450ac6158846115350c8630a8320865723fc20d88f8864301b457d431b86b637a218cc4f70c1e2ab4502864501c90c5e15483508627000447d42fd891a302216ec2dd11620da446442dd86ca0d8c45742db85aa087410442bd89d2215428b42bb8c8618c422342b18a422f4a13fc301048509f61a2826f8602240a134c345039603444b842639bda34d212dc37b064a0c1459d40e58a82096a02ec0e500b909763098ae684af185451f820a81eb03d470b425580760fa2125c6571afd0916000888a8487000448141a3834602dc021423f8fd21ca402c40b5860a0c1c43a80b4847335f443042338d7e08b636582278002086c48140c78a560744063421b8602248a10bcc6111cd073e0e788c884270c0c47342119152037c48141d98c0e08ca0e7c5ed0bf6073a014c0cf005104d60ec813484130d1419042038c1a080a014c3f5005101e6002807881b3001406c4205847235f2025c0050095080e27a878083ff13ec64741fd83e616e20f4c36f136101ae23b806a83ab0c0461b41cf846623f202dc36700b506fe16c81b3839e0f420d8c1cb01a604e20a0c8c306ca238c0a089b083530b545bd8d46834f00440058e14808b082402241a587ca16f2039caf9082900a6039821f00a600a447a41a18c2a)) (q (ReplayFast.packedGroup 6 0x26f418c889b13d2003449189bd0baa0f9c71083c4806709fc01980830485024e10e8dbc810700340b786d91baa2a92037c06f078901ce31d807280ef000447b407385aa2dda019c03311c6248c4fa824303ae0c0c49d838d07961e7c525807315da2782039c38d03ae0f2c006879f149626f40398d4713dd01ce3088b6518b5010e3058146806700344de892313ae1544000890301fa1b444e584eb0995007e4de81090226272c2758abe8013002400f86fa801302046d28008803f020400482c1053d0036006823307520c040068233175e08cc00689f680332a3c1e54015840e0d42006c1c7003e072c021800d002a00041e589650d8a23ec180891a802b005400f800d13ae14ac0698072802b007c00689d70a56034c0e58043046602cc269801513de04d41e5879f0f421e943ab87470fea10440be81b1027a2edc2c9819d0032143411f8418802b007c0068015016621f40b784b50782006c0198685013207242b18a3f0fa900ce0a3892280371bb43748d050392160c34485170dfa0d641008169077500564eb80d3008610b43cf8c10801b007c06981cb008601dc193800d002a0f2c3cf87a10d861d5c5178747150212f423081b1027a1b5c00e86010bf60ff43d587b10e7a1cac02c80830126045405b8176802b007c03b80d3022e010c00f816f039601dc00a803307821bb4374801b0dfa0ec406083c70f3e2864333890306fa0322060c0d3039605bc1e082cb0602240c1c18bf105360764129805113c2099423f860d1321006e00f8077001a005437480430396034c0198977135621f42be85811a0e03044f0809103061cec30c864f0036238c291853505aa1eb41e387270f3e1e845178747097a2e8c09e83f900b1060e00f8077002a1bb40b783c10806032208bc51900e72ff41374033817626ac43e801f00ee003400a8697064e034c0e5804309a615fc58f86f9076e114c348809108b2187c12486e90a3200cc481837d003500ce06981cb0086199c51b87850f3e1d143ae83c70362108416881a28037238c16a801a802b09f400083011209003603b800d00e600cc00a839a81930c2418083828183023c229868f0df5005600f80d302de15fc58f86f907720ec4060868b019200542a18517061a05aa064cb1f10f2114c2bf8e2d0aa6128c4ef85a90b5a13c41d180a5131e13441f98bb504a62f8a060c6c113cd00ce0398077003e034c0b783c1030e00cc0648af30d0a1be42be80c10c8e342420e832f0bd5032600f816f00ee01cc01980ba81830c04184889506ba2ff41c1851915e900ce0c3857f163e314406080110026002c198803281832c7c1d883b9030501ce00f800d04fa27c403986c3139901ce00f827d1c360302006c077003e05bc4f780c900e615f460a800c80e7007c03b80d30396010c682819b06d21ba434184ad0a321ae4165801b94620f1a006c117083e21f425a812d0a8600342be8d1d0dd20aa437c83b908a61aa435580a50b52140421f80730036068208bc187022e15fc58f8c510772066c0c1c54304190326021801f039627d429b80d313de12ec3ed87a7078e0b2c43e807701921a1437d8453095a1ae43138bce819327bc06480ba822f060c1d88290819321f403b8e0b095a2c7c1d883b71c3615fc628801f13ea24ec269853713560c9c0e5804301920f1c08b86270dc620d442083a7062e109208bc9f502de0f040cc853701a6072c16581170d7a01c409b817d021210ac3ac420d9c3615fc0c2851707ce35cc0b5419986020e1209bc4e908720f9a08bc2cb0d7a0c04106890311c6364c09b40c98a6e034c518407780ee2d040594077803e072c021807701920f2a03bc01f00ee045c58f857f0df2072c1e08923057a01bc2a9854303310af6021843104920dac1b388e3073e0b5458541178396010c1a281cb0086045c4fa4077857a2d0415e8077082d01be03786e880ef0f0420a8b1f0afe1be41638e1b00ee086c1dd842f0372111a03bc1870afe314458f84d3076a01dc218c5430a2e0d6437641878cae061a20bc2bd003e072c02183458d8a045c49242bd825a27bc15e834501650f1636889ca868b15fc70d8c510336150c0c283e701c50af64fa801f04fb072c021811683a71284342860b1b521c0435983a30875007e00f81c786660d2c13e401f8002007a037cb1f0afe01bc0d786f9058e0eea059c1d3139501be58f857f185628b437c85ad0d56071a00fc0b3008601bc47d81d7082e007c1e587a115020f14481401f882e02cc03788fb03ae22c400f804312020d1448183cb0f422a0436186d70d8223e42f688ff0d0a072444a825319c5038e2c182bc80df02cc458801f00863664037841701c6240416a890307921e8454083c481c7155c374884f01c5105e05983ef87c6239a0e3c4710909038e1a28647112a15f437c86890d561d442d640b38166071c021896b01c6230a0e3c1c70602007c36283ee882b1b1449041c78166071a10dc1af0775071e00f8aa50a32010c4eb821b03ae0f2c3d287f5191a164a059c01f0166230c180801f01660a9200fc01f038e0c4e0008904838f007c189801f082a105c00088f3109a23b44818901078a010c0e34417882e000448186c31c3623e2217c4a70afe38f20e3c82f104a1e9c52581c6882f000420b436990fa114c1b44415803e1052189c4330625) (ReplayFast.packedGroup 6 0x142254395800a284a1c2c00507450dae002845286d300145084361800a25f2045c00501150d7600284b286af00144ba408f800a023a1aac00516fd0d2600086c512020c04490434589da138219ec8150193032418c403f975a047c279803e863b0dcc1f0431b8d120eb43804319800220220cccced033103060608198862f2e4c0cc417b82f60662173c5f7033103462ea80d085c735e40cc41d983b2066216dc75f033100be0178198820f041c0cc40bb8baa02ea16cca7f03310496092819884f709ec0cc422184420662088c11103310b463e681988387070c0cc42038406066206cc0d90331064e0c98198859336440cc42c58f0e0662160caf303310af659e8198813302640cc42b594b60662158cc5f03310aae61881988553217c0cc429b85920662148caf1033109461288198849b09340cc428b8836066213ec687033109d6347819884df1a2c0cc42698d020662129c25303310996305819884bb181c0cc425b8c1a066212cc605033109263048198848f175412c423f8bd6066211cc5e9033108362f281988413179c0cc42018bc606620e9c5d51405073e3428198839317541f341c78c060662002c00510f9071619e8a5d043a267a0a0c6450d6500163628141000a07520dbc4c3098e05520afc15f176d06ce0308d42836313bc26541998332000447f41998602066448f41a38a6e359a0d0c2390649067e6bd8ba0833b05641a9419b846a03fc19241998d8a27a204dc52b179100662b6838b003101061a580410135061e1a98a6f0db9061632286530015060e28a81b682f7182c13d4119823213920bbc531197105ce0f983e0826b354c2668007026904fe31585250a722a6c63e81b2817304fc05c8c7a82d3101c1ff8e3282a300041de414785aa1b5c60186a682830004427413999962092004c00913ed04de29b86db107e034c38f41358062033a095c4ab0d75048629283c90796071463e411783a20f4208ac357057e0a02087c44d08b219a2085c44d08b219b2074c00111d5014e1a48718808314c42ee80e905120d2c0298cd5055614c40eb86d717f2344c420883f090206ac39187f50082166404f869b142903a61a5805319aa0aac29886bf03ae03a416986c30d8a2fe46898835108212040d583a70e462b4c02087390f2e1fac20c850d06aa0a2c0bd401f803e2092074ccf711921b1418088ca81cb0b9c162826081a300c40b940cf82560542064c6c503a90306128831c816f067c7004083872a0b341e44053803e1e7a019c03311e1007e5258bf88037081c171400984fe006c0048923001a26f400f836b12760e3467c88c306fa09a4481401f95fe389a004c923078a006c12189f51246003400f89ef010636dc00481cb016e014c4eb40b78afe33bc158400985120504004893b05962df2041c00d137a08bc04181cb016e275c060825d1321030629881cb176e1fe43d381cf182102de269800d137a03042bf8cef04ba0f9c30383610561020e117825b1185007e49182ef003e275c004805382420e3404d4009845e0a24461814106f6002462d404380022402019c6331aa1006e13f801a803f134c4de80c101ca04541f3401b810600cc378800d10f626ac4bb89bd11c6248c461801b05aa007c4eb8d6b0f421d1c021890301a2082416d8ad7042a27844e5805301d22642029cd6b0f421d1c56b87a50fea1e8c0e58bb71412147c029404392460f14491801f13ae010c6b587a30ee21e7c565800d137a04b406789e10c6e03844c884ed021e27a42f780c9021602da087c4ed083636ca05bcd6b0f421d1c05b410b801a26f46b587a30ee203844c884ed02122bc40a340cf801a26f411b80cf01d33794202831a819f00344de84d313ae35ac3d287f50f421d1c3d181cb124625dc4d5887b0de226445db8a090a32147c02980c3099e01be2078c5a80a7326c16a813d02722dbc16c8053021610641ca87e90fce1c2c3d6824704ea19dc15a4043878a17b46b587a50fea1e8c3b887a10e8e1e7c56582d5039600344de897710f6010c4f0863701c2264430684ed13d201bc05b80c98186328c26640b7839604e2037c5ed0212043c09b84830ada147c2c940438c0e051a00fc1cb001a26f4491801f0a9e1bb405b800d137a153c49183c100dd006e00689bd13de248c1e08043078a21f400d85471bd234143418c510d6a161451f40438086248a05bc3670e96240a04bc4790cd5020e01988e3118627d404189e1012e18fc0e580b6812f27d404189e111c618fc01988c313de032429886e5108220fc3d387f518220e2c04b89e90d0a1c0c2b68a5e812f248c01988e313ea020c4f080c9118618fc29886e510821e9c60881cb15220b34169887b1356320c04287d1071620fc3fa872312ee045c074811315ae04ec067809681d3272c4f786fd0df615b42c186830b2a03a439d41178c7e14c4372883b1552210439181cb15220b3416985f3013a00a456385bd0432109c54f813a819327bc491887d13ae032436789e90d0a287c08a8c01083a129c5998099011d0456342887d0afe072462881d30e7503962bf818518a20392064c04313dd030671189bc810700cc12188e3118627d449182370106189c31d89ef1776051a041c8e30396020c05bc2d516e9020e0e580830a621b94420883f0f4e1fd4608886d0b25020e4f789d7001a)))) (q (q (ReplayFast.packedGroup 6 0x10842128d74800b240c362800511ce23dc006832e800b14242f689030d7e241c36086c30d8a054447382e711e20d1419584ed0b060aa40e182b1112a00144048c23026611b2173c9030c020b9c480450989d21b5c48144e992060d2c445890306820af603c88e6812b1564374402f857a307404a802e89631194218873a894f004c005801107d5128e00688a28883227c00689b2882318ec34f43d388ae10841e943dd91fa17fc47843d391ee003444542f385e6064a1b5c36b0df9011e3238046877b14c41de40e9888629dc22080ad01d10ef60e88a90876f0f1c2e7437786ee064a1cac301116102be057800e86bf118427043318c5e1904258432f80f2222a18fc5990a12165a10bc2171249026604c81cf04ca0ab41aa86b4856f077c15b428f851e11f218dc307073d0b5e16b8b4886330c646c0888a86330c546c08c4711510b7e1288260851b0944602427b880e03fc266425f88c2132a012c3fb004a007409e405b8002016a11fc0f7075108263b384aa8327238c0c98c4083e7128c18b419380020c04464417d84ca1aea0bdc31b09aa11da0a9c25b041104c62128c76820f00ec61a40e980720552066c3010199036621f846508ed0336000807881471b0c00d407987a6006a027c70b01b6129a025c15d02b212ca00dc301046600044838107023e013c27a801b0392094c180830b061a0fac06c826501d204c41c5815309de000448088f111ee0dac1db8ce5009622c446481d10a56033200dc30d0616006c03c88148037041c08f84e9003601e600081070466047c27481310602241c37b86c104a608fa00dc061002e04c42b68107009e13bc27a8153071603a408f830b045a26444de89f706120dac49d80a31186074454287f1145e1fe418089bd10f625dc4818ba901ba14ac53983dd15a60c7c0be841102b60d44146801a809f04c4083811f065e01e40274153820e1174027810708ba04c408f832f00f104c6083811f05a21b0413f411b800223f2074c003060203a2015c5ef0c6600aa083c3010261013616f804c8183018462240879542264202ec06d08ae054a01fc05d1379000e180800300020d7a001c253020e000c130806106020c3418583188007041c001825f04f5000e00181f3010e0c3418580c1023e0b440a683ab006e34641de803e81830c2c186800303e60224083817b04a6064c06083ab06621a4c0a68037073d03065b68003872a0c04168811b023e023c06082d1023e000a0f1c1f503c6023a1c1c2890705142e37c86fd06d60da4163821a889f07d422784048a0b113c237450385a60b3425544ff88ee11cc225850089ef10ac2128a688827115c60f43a980da13ec0aa439b81d603fc1cd42638c7e3812007c4f70751001e003800f01d6098c2678421082513f631f86e489f3094458444f793ee0c0462544f3884a1ba2236c44308da1102278c3e70d7101de2648076856f07bc04740ab84ba08dc2e78031007206cc263815514720adc05544eb887e1052273c2530419139623284311061137e21886e889b3038464083cc86470c8c13544d782b6057425d44c3883a0802150c2a7054202840d784c2899313244de444d889a1164332408b81161ae226ac1e503f2023a264c3011645131e11b825d0cfe29f443044c588a21012261c2bf011d126630a849889830f9c35d417982b603140bc414184d2050225fc56d068901666368058892b18ec50e413f892a04fa090c49502410aee24a82ba8977125451540ed892a03b225bc49510dd0e7624a839c8967125454d44b1892a1eb2257c4950e2d12b624a8734810b125404244ab892a1c4a254c495153d129e24a8a42894708dc46e44a1889e07e4202449d88a20d821a2c28b0689126e23980ad08e1126622586bc8413093410444959356000447986c50602244a245c4250dd90ce619c8762823313d408c41a9893a06a207ac4fb01e912262128e02890f162c27f44838b16159a240c58b0ac511fe2c5850288fb162c258447b8b16161a202c5af080911de2d6840488e716ac20244718b521012237c5b1080907d60fa840483f307e420241df83be10120f1c1e3080907960f2840488d3151420244658a861012231c541080907de0fb840488c313ac202445d89e6101222dc4f10809115e27e840488ab168c20244538b4e1012228c4ad0809113e25484048897129c20244498b3e1012223c59d080911162c08404887f15f4202443d8afe101221dc4a1080910e62a684048867155420244318aa61012217c551080907ae0f5840483df07bc202442d8b361012215c4f9080910962a7840483e307c4202442189ee1012104c28b0411027e2cc8593013e15ba176c2ed05be023a20fc2eb06de0f62114c229049a099452c416383e6058a20dc2f902f510661038222880b10144eb441783c20d5a08cc28b023110560e786f88473099411c429189da0a42202cc2100020c0447d440384ca0be432382690d690ffe1a38b98855b073c13286fb0df21ad415681bd06d20ae41b583ba87fb094404743f981ee06c2055c0ab011d0fa6144844e82d304240fe4005800a05a212ac00504a9095e002825684c700141314107800a041a02fc00500bd09e600282788223001408842b5800a0ad21f3c005147d0b8600282e0878f00141f443bd800a11521d1c00515c50e7e00284568737) (q (ReplayFast.packedGroup 6 0x255c49d838d002a2784013806f137a299c072814913ea01fc1b1893b019a248c1b78957071a20d41d3835104da0d4c1bd82a5020227bc117831512ee21ec00a89e1004e01bc4de8537060a316c06880350b8e0a8c1658b3102e22cb2013c02b01ee009c4de402b862a25dc43d80e513de05244fa810100fe0dec152836f12ae0d8c49d80cd12460e3400a89e1045e316c2e88061053a00f2013c14913ea01fc1bd82a501862cb200ac633005634b43a68187004e20d40ad83a7002a088a0a4c37d00ff01fc62d4101860a008c0f48957045e0c1401180cd12460404183832506060a9440a893b071a05244de81ff1322005c07289ef10f625dc18a81750c661d342fe8187106a20ec0ae815b074e2aa41a8814f040e16fa0a7c5fd044617145a284b682930334491838d002e0394182802313de21ec4bb831514ce20d442083a70f4e2c941a8815b029226440ba8419029d05d64f0825d03e60a640d9414980c2096c06082cb05da0f3451c81d108ad0396182822d001e033462d823b05de0184130826b04ca03941234133832e0a92094c6d1019a248a071c5490549036e29e82eb041e0a7a06cc91104f62032065cbe7120902ee1f985c5100a200c3b78a55097a052425c80db019605d414a827304ee12ea05cc1ad0172097c0944007800e003c2a9822c8133078c22e8278812b07dc1f0408986e6090a029c62f0b7d012e1a8835304e2012a003c69709e2001c0448517012a2da405d8445087e0d5c68287df008e026402983d103ee1e3c362824a80a7087402940bb812a001c0bd849d01c5026632b86970fbe17fc2f882b5034d0256044865709e2119468284650026002c00880c88113001c27880bb000e02540fb84f101b20224218873b00061b144b44089800e022404a817b088a0d5c04786b90dee2db204ac00709e604cc04484d5013205ec04a844506ae126204cc133000e022426a80d909e210c439d86c1013104ce00384f1017710ec228836105821ba42328132812b05ec237843d0a010226174818c800f022426f8089055a13c405d8007087a1b3471c400782fe105427880bb0016004c00883eb000e138404a417f81121ba205dc08908ca1ba2044c0890d82001c682843f08ca11b2044c65709e2105421f8013001600441f58198800f13c4003843f0112195c009800b00220fac09981988113001c21686e8800f1054044845106d602ec00341338d821cea071c7010d561ba2003c4150112112c0e48455087613c425180e3011210ec27884a308aa3074228845309fe122c279854b17d61aac35886af0e020da40da808f0586001c1c181811a9604ca003c48b154a001a044c0890df9001e1b3800702d5022604489570d821052044c17f082a13c4044800d07a211740fa8477012b1b342aa408982fe13c4044842b03ea139423b408989e2022404a8076811305fc044841509e2189c32886570a2e128c06c82b703f60ec41ac84c9137a23dc48b81c505110d66245835917d507ee516807709160c041c1417f89e2142c03b848b084a13cc21584770cae06bc0fd817f17d6128a285c4150a1600341e880bb88ba02ea285c4f10aae142c23b455788ca10c444044f18d061be432386830dd2191c222844709e1155623284311c71154e35f800e8aa31b3c491453985da08c414f427d923a1b144f0420d84fa0944132820c81fb03f415242bb8f2220ec1a883530dc609c40ae8159057513ae275800e83d7080c48c41658a5230b209fc1eb054903c607882a482431e8441d81650a7204fc1cb812086eb0dd415244098812080a2a7c4f5023110be21782a483e307c415244898c2a04aa02bc34b03ae015a1cac5bf0b7a087c10c8b6a81ff122412f40eb81d603fc19e42a591860a9400083948233096c036815302320e8a133c0f304cd12be16381e2857712bc15d454d8036246204accad012a128a2a5c51709e5128e00984a2847b08f428a85d08a8b0c040ea80f31119150e4858917001a2232144c289136d128e008800b06790a262518950832714cc37540c18182064a087c289021d013602681928117022c0c94105820a064a112c22503250a86150819280ff01fc0c942ed85da064a20fc41f032508861108192812f0a2404b411585120452085c28902150c86190819283b307640c940b18162064a080c101032507a60f481928a830a246a64287850e064a1ebc3d703250b86170819285070a24141453f964e064a29ecabb032514ee1448ac88a6b0a24335429d853a064a14cc299032514ce32781928a4f19340c94525851219b2291c2890cd10206040819287030e040c942eb85d6064a17fc28905fd0a06144828085470a8c0c945218cc2064a28dc66303250a161448284854f0a9c0c9438785120e1a1c4c2890711145e32c81928a2b197c0c9436386c6064a118c231032508ee11d819285df0bbc0c9422f845e064a1bac37503250dee1bd819286df0dbc0c944c3890a10121a4c6ad098507861a489ee811b02340f08278853f0a7c0c9406382320a2c036825b02a6018c1d14513878e1332287c01b1215143626488f686fb0df40c9450991220d04173446d88e6126c28543d191520cbe36282e78562223202bc82f105a1e9c3fa83d10596015a158c0010602222a154c2490589096612082591715015e28c80568387124c3198ac68267) (ReplayFast.packedGroup 6 0x148c30f800f037a0eec15c82c3020d011e003864708fe128c0e788d102d62faa021c26d04be187c29184a3000e073c23f40178002240c2748005105e1e9c02a805b01ae015c07d80170dda0324150830d17620e0447340178002240c023804300aa035c07d86e90a2a23f42fd862700b623a4002882d0fea2094565882f0f4e2134274800d002e1bb41508121174a072c5d88ac3037e0e2c1c7826d095615b408287af1936117c1fd85bc81f7000402d88e900aa001441687f5105e1e9c274800d00ee1464212829503ae2ec4561859307160b0202bc00106160e0c473404780aa035c28b800100b623a4002882f0f4e13a4481800d00ee011c37482a100ae15642a38ac3033a128a06bc00100b623a402a8005105e1e9c274890301ae010c00381d707960e2c1c980e984de097a06bc05b000223a402a8005105e1e9c2748903001a01dc34b8dd105aa35ac4738dc101d21094186830b07160e4c06480fb04be13cc6d5861f1066148a02dc055001a01dc02d80d700860b5414780e98002001441787a709d229ea06bc0010612239c099830f00aa001441687f5105e1e9c274800d00ee001c0eb80ff07160e64147826d04be045c2b681a703320b2c2c982470a32035c6a5405b801a01dc02a80010266059c0e5805b01d20c244738005105a1fd448180ff07160e640b88519084a151c2c9800b0ada092c360822282e3015402d86ec82cf016c07480fb052a020437781950a66059c0054055800201541f18d8d11cd04ce188830f10110156000805506120fba02ac001120a04cc002882d0f7e2094525882f0f4e213447684e9001a01dc474838f174a1b7436f851908ce0b745fc8cc301f636ac26788fd07da101c49688f102e212cc02a8d6c85bb00340008005104a292c4818077120a1b7c28c8ded08c20542099c001000a2094525882f0f4e208c1d384e9001a01dc5d883cb173a03ec0e0842f1b5637b426788fd07a601ac099819115da0b740ab835311d103fe0008383062220241938333000a1b4447c882f0f4e003403b83cb03ae072c07d80fe87070c9c000830507dd0e06000838d11d10dfe2e5853504460dee100836108390de60cc825e86e306b41ef436d8812153a146c28d00bd0a3e14a828f0dd90dae60883c9000e0b540f042b7884203dc03684f7019d06be15b86bf035d0d960068076835f0d940d74369839610ba1b2c26f056d0d8e000850d07e632121b0c063001d0d7e031835e835f0adc36081ae856f0adc11684790e76187c13f8551035d0ade1168511056e003a198c27f0aa10c76231842b01ee002c00980110a250ade15b827f124608b43678198856f1afc137c6c1033109a60f8827507c1071e0fb81f3011d05760ae8891111a0d0445441af84ca003c12f8447037a130203ac4eb00e9051618182b4817705144ac403b835a09b2013c027035e0664007803b0a221bb201dc1af0332097c0fb835703e6023c01d8403094e0ada013c265004d00ee32b84a50d71009e0d7819904be0dcc13c837703ee0d5c0f9808f0256009c0d681b50d6a36a435d86270c8e02a459085070a7609ac10a803b006e2dc4000850d11e223a442688ed11fa05c405d4075894e0802023c6ed0a8e011c375402f8c8214bc03a83f108d5009e003802f0ca2071c1e18269004d06be00086bf12060be41b9830106060c741ec820d035e09ba124c4ad066216f2095c24902550d662fd8160868f255c1a1c0010d8a23ac180890a8473066411c433988c2018c27142fb885603c421784ca85db03c40d842e98ce215b400742c18ada09b214ec20f001d04be07782a3025d077e239849b03be023a0f7c1ef053a11da15bc265040105be0b78382856b05bc1c342af82de1202156c16f09050a960b7838882d705bc0b5418f831e0a920c8c191054906560ca82a485470dec15242a187020a920efc1df054907be0f782a4853f10cc152429d88d20a920edc1db054907760ee82a483130624152408181020a9207dc0fb054903e607c82a48317062c15241ed83da0a920f3c1e705490a562ae82a4851f0db4152428986fe0a9213cc379054909d61b882a481cf039c15240ef81de0a920b3c167054909be37883be801f1be4007426d8dfa003a12fc6fb001d092e380800e844b1114007422384de003a107c68d001d081e1d9800e83f70ed400741f7875e003a0f9c3ad001d07a61dc800e839f160c00741c584ea003a0dac3a5001d06b61d5800e834f1a24007419d8d06003a0ccc1cf001d015e02b800680e70d2c03940598682371200ec01d00b100261168008805708bc015419785f612220c6c2f90931060622b844e8283071c0a0417f84ca13e20bdc385054105d62328b6882e30f744814045855e01120aec33312160d0c4ab4153873620ca0a7c64b0c49052612d8c04824314cc1be851b1129037629b80dd0672288459483e5024104661c8819c8203003403b81010449041621f800e8203148429384a281d3156408240e584d600c462d40d1800201dc006888b018301e41a74085868e13a203fc3650549009604287ab004a04e2037c2ef04ca0302031c43d001d00d627d806280570dbc175829e8047272c0a9828b04b6008c0368aa1040628e4074811907fa32c2013c28f0d650056066892310f625dc18a80e513de05244fa810100fe0dec1b78363054a))) (q (q (ReplayFast.packedGroup 6 0x6d40f9845d0132059c24d80c31b6e14640c586e310762cac5cf803f137a082c07b835f054a29ac29f40b980c602ca058c5ed0be20402045c22304bd0176230805d0872118c39d822306c101760318339017211ca00ac015115100261a38017001101561808b408013015417386c5001101560048055023e033c02a4009844e0d1c02e83d1067e002202ec32700aa0174212842b011603dc1fc82b70269022e02e805509ee0d1c00381e101160b5424584f30c4e109406b8903043a024c59a87830eda0a5c03880b102de03c407a825b014e205417181fb035d03c602a805d085604c2058c42b09ee109409f80f1051e06440c1847281171b640e5824280bb089c02e8347064e22a40ae800880bb0154215823b0002240c07b80df0996133417d8293037e06dc15a820703c501561a380d700ee003402a800707a20784045805d07fe050c269801b0161050e02e834700ee00340a183d0817f1b0c2a6405d811601541a38077001a0f4400381e101ae09fc49180b308ba0d840c484b104462cd4481821106ce0172053c26d04be08940d7408b868e01dc00683d10116028c02a834700ee022c00683d1014e0004058c6c50426017602e8232814f0d1c03b8b410117003402dc23b07a101561a38077001a015405882b1001a1b5202ac08b00ee016c03580d702e605f405f845d00c6209c269801b00aa1b1405386c1037105ce31f85ff100102fe269801b069d016e03b808b02fa134c00d834701ae248c4fa80011206016c4c886cf0045016e269801b08ba018c21180bf03c2059c1b0826d02e6069c0cc805b077502fe031863f05aa17f40e980bf18d1074e1c582d508ba07d429b8cb910821e9c1e681c103a507d622e813f03a7099c62d417d8166050e0518b40816709fc05940cd833205f205fc6710495022e1a38077001a022c1588077001a1b5403b80b1801a22a2045c0d7068e08ec045806a80b7072402d408b819a08ec269801b08ba018c03b80b103c20bbc0a1808b0a6e01542ff86c106c6189c0e9408b80c6117409f812f011611cc04285ff0a3202fa0b3c1f50989050e22581670931022e0f084d30036022c02a40b189a6006c03b85fb0c6602c40a1853706c502c6031845d104e134c00d86c50162244436081b9069d050e097834e819b0334220824100ee00340a140cd819a08f2120c6c304fd08f65a0823a811704fc22b808a84770054121420f84961b040e242078892081c107824a847317ec0f04233800e018c22e818906c209b421882c7043628b4261417380c60d840b9826c837301b422b825b0a9e0a2c162826b04ce016c1ae405d80c60d8413682c704360eec0dc805c819f10ac07b830706020a4c26580cf037e018c14e809884430c0419a420d883a1b04129823883e3255c36186c50a1d074e0cc8220839727d41be848a837f10e418e41af88ae071411181e3011e12c428241938c661c6a0c4c06306c211cc257826c830b03e419e411f82a2047c1a7408b889610142378225020a0a7c0d784a3033a022a0b9c2c702e307ec047412b825601ea0b5c00303ca135456d830d0076018c09341218d8204820b3c1af08e1054e0e281e2823f047c19c413387be0d54112826c82430be4132810082370dd40f881f705c20f8206bc0d70235045e1ab8172821f11dc0d786b88203066435d845100f503fe0fc8c8681f7043c15740eb89f600d45518a3918e5038e11a832504ce03660c484ca81af2784180856a819306641254097835a097a03dc1c706f101ae36186c50036249202dc45d044a01ea017c48f005d016626b835280af08941aa4031835e0fa200cc06304d9005e0068077002e0c1c1828301066600c428c805700b6032402d80590062025c0068077002e0c14183833d00ae0c0419984250ab2151c14a82330016006406b806b0c49035e0ce822303a6309c0f040198a32187c12f8019001d016e02c80570062005c1828307067a003403b840f048217442e785ed00b610942a38295178a268202dc017060a0c1c19e8241001a01dc20785cf0bda174402c8031012e015c1808bc700b606bc1ad405b860a0c1c19e8241081e174402d80e3030a078202cc00d00ee005c1828307067a015c018830106660c0c11d80d7081e040411e85cf01c6118c2f680410dae24f4492882f0f4e016206bc017060a0c1c19e8031001a01dc06b85590a8e0df40c9800a81af015c018800d00ee005c18283070a320c0419980c98d8a2d04492891d017e17fc48884ed01b1025e006807703ae0da2035c30506060a0414182bf04bd016e182840f048217442e78153055a1164308809680af005c180805680ab1b1448840438dba18cc1ad4031802e0c040218437002e003403b8305060e0cf40758dab060209f400b8031060e0c140068077067a37b418080550546003403b8057008211845a04055802e00c41838305001a01dc07584cf04aa0cf46d5840700d60c04199830300122f9c0f082ef050e1b0410640318086005c1818305060e0cf4006807701d6133c0188255080e36ac18084370666100402a85ed04d60b2c02b856b0c7e17fc5be891080af0ccc00440558666002436b882514962bb42b5404789a207844f085fd1321010e0968017060a0c1c19e83c1001a01dc07584cf081a101c6f68dab06020c0c37486ed04660df41448043008e) (ReplayFast.packedGroup 6 0x95c0ff83110745008600f8005001207444bb887b044e00744fa80d70a6218fc4078835074e21045698021127601b40f0833103320de40bf819702e10086598838d06a22c9408c82cd05a609cc0ad804f0a05007602b8017000a007c00481d101ae007416a80210606089c4c8893b071a1362010c01f003a002400b8005004201dc557827b18b5008606b84b5044e25dc43d80df06ce24ec01080238da2008a010c2d503a20e341e687a30ee21e7c565879d074e18dc69585ef0b7a086410f816107ee19cc02c401d83c2002400b827f01be0d9c198826503320de40078a2d037a0f9c04780cd1b5209440a4847c802f001400f800901ae090c00b803503c1005e04280118bf62f0a002c005000223ac1108010800b004400b86d9000a0c5418086c5042d001600880090042035c00f808501a212d402e81e1002618dc1ff82d5111621340eb8005028e20bc4158493092e12443d387230ee20f3c1ac82b3004a02dc00e8138804b20bc391802480bb0214000888b03ae001441787a707960e2c0744021804207c2025c37903d20442010c011002e0084180840a8043004400b80d1052a0bb40a84011802e255c121828900420044006807701fa0172008c28918860c1400840218512037a00bc01f01ae008402581e100e6018c0378017115501be01a806f00ab1b040cc805480df01bc00b889680df17fc69188250dae016e1a58508806b016c1d086c10069018e031806b0041018e06b801f0042012c0f0806300fa01dc03f807900fe035c00f802100960784031807d00de01da03fc6c5004101f60b986c50d8201f40cc82a9017d01f6488820d09a6006a02ac2a900a9018e000806280e70d0c010404b81ae008400f80090bf6012c1a380731b9e22aa039c6c500e60b9a025c0090042007c06b81f107fe018c02586c500de01e60ff81d480df01bc05f404b80d601dc2fd8637009605cc29486c306822ba400d89190d8201c61f682031221018e03c83ee8043255c0108057802e22a2010c0d70012007c4ab805712ee21ec4fa822700c603bc01080df00e208fc27d80d880e3007c4ab822701ae00244bb887b00c60f14037c0ef09de038c6a9402192ae25dc43d89f5044e018c07781e100ee14a427e8835107620fc1d38b2b0fea01bc03f893b071a0d44138827702ca2644036861500e22cc4165826b004201f44e5808705e901f625c83f7013d01c60e081550252021a037c9f512ee21ec11380df00c7240c4fd8093144201f43d0883b0a5a147449680ec80af089c4ab801f05aa035c31b8009064e015c4fa88a902ba2dda02ec0171885015e121805701fa007c06b863712ae002406f807f12760e344fa86dd107a29343b881c101c20ea44c8405792ae01dc00688a901ae01dc1218957003e0b5400480ef00ae01fc49d89f50a52127c5988991038201b40aa86d1010d015e00f8957048603bc06b807705aa18dc0048325042a0c0c49d838d13ea14a40c38b3115a2055c0e08071031d007e1a3801f00ae01740318301002e2232031c05d002e091202ec12d00ba08bc1be85450649017600082bc80b71b1412140578d8a0d1c0008903002e0052021c1e703b6023a00fc347002e007a01ac2650332139a00fc01f115601ac4fa801f868e002406b8035003e016c19785ff03c2000436282bd06020c84488401f80b6078400f8085068214240ea86c100dd007e02d832f003e04bc00080c0803f007c36b4035868e002406b805b065e17ec3198001006a0d04274812f0d861534021807701ee13bc6aa4043868218cc361854d0036127c56386c102da1234145806d04b613d422140358bf618cc02580430d821b0c362801b0a9a00d448840438bf61a5c36b81c3104a04bc52580790085012e03b85290e3500f62498c9b05d21a72018c0810462041c01e40199b621bac07d86ec8023039c0c2400980120044018804b09aa05ac1ea801919fa00fa025c0090022012c01d805706e1012e0188373069e0224018c0ff038e00c201fc1c504bd00c61ed804b0496112437640138472035a008c009002206b40b58132802310dc004801102d60dc417c803103c1004601f80090026004401f80090062135402e820e8063035c319803f0bf6004400483df05960bac1aa8225049619c419d8410802300fc0048011002704840f04011802200c406b863f00c600240e381f9035a06d401f85fb01fe0a945a0801308ba116c23084c91a62068c44b4031801200fc0908030812324a4474403180c600240e381f9035a00fc06b81e10bf618cc5a080ff06de004c22e83190002032a009c49b080a146424686e5107a1dc434e8671001d00460318009038e07e40fb835503e606b401f80d7012202540f080b108a2043c23b81ef033a146414f8031085e002c4188013002206346b3879a812b0d542fd8b4101fe09a404a831904c6032a04ac45d0132062c0ef409182360022031c009035a00fc02ec0631681012e1ed83d903ca0d7201fc03f017209b201fc0d7001202e4113838b036a07dc0e38355007e012c1e2404586a20d4c138804502b20822025c12d012224ec13f887b12ee03fc04a824306de012c4de846106be12840e4805c809718fc069853705761b8c5958835074e0d4413b810d009502561348242807f22a405980d7001202e40e38181132207dc1aa809500ce)) (q (ReplayFast.packedGroup 6 0xa016c205000500ae543800280532a9c00140278c96000a011c5cf0005007e1158002803b19740014019846e000a009c013002f0494001401387de000c12e8b65046e0c1c18283b68013121423b400380060022008c2750169000e35f80028013089c3658002800b073c13640038022007c00b8009000a0004481800301ae014c00989010032360401986c10592054200cc5310325001606b80050022005c0018001003a1a5c1ba86d905d600646c081ad06120c2c1eb81dd03da023c024830d101202041188539054e0134310844d00ca052c33280bd08f2065200cc2eb120600742fd83750dae20bc39183ef035a0c2c1eb81c103ba07b40478049049e04241868b8f02760064404401d92020dd4179801c8007090c0018244802f004400b801f800a006e11782eb06de107c1f081b5038e05ec05080a50056188406d40198186014401840178626090c008800506ee0102008c0d70032008c0f086370036007c00b802d06020024008802702ee20fc3fa8029005e1b144468d51122100be36186c5111a246448b84bf14bd00a669886d4804f0c0421a4023805a001400b82290332099417c86b51b521aec292807b015209ac11a831a8023007c0028017005a0c0406b801b0032002400881e1002618dc03585310d86009c0118b2301ee2d042778069052602340aa835505be017a011c029004626cc27a806d04b600bc0aa402981ee03cc2a789b2804f127c57486c500e22d02011c25b0752017c172828c802300b400280170332099417c80110d7601ec05680a9064600a200dc019002e002406b801b03c2007c0118637044e27d445481771aa220fc4c887f51a6226f452f856d068a0f12011c02d062a04b400283c10012005c00c801b03c2009c1a6878d0f821e2c00f80d70c6e0c0c43d822713ea24ec0bb8023106a20f44de83a70ee203dc01a8991008e013c24982d718ca0b3c1ce8c3d0af1009e00f80d70036078431b802d000a006400b8009060621ec11389f5127605dc41a883d0f120e9c3b88023137a03dc18280351322011c027849318ca0b5c1658671004e022c1ef82850536017a013c38b038e01140b4832c8047002406b802d002e12d424f80231321007e016801f0009006e0168005002e066413282f90d7601ec05480d504d500660168017000a00245138b6906e6009c23c8523060e006c00c830503360e7a016c03d005a000442680d70486005c0028009006e241431f85310dca210441d8ad3155200ec44583191a9e0734184841b0122240400981791aa2124469883948077090c001c003000900de01e802d0002090c00b80050012035c01389010c6e000c4458319035a094c185803b007e0cdc18688090376023c093857309b60b2410a803700d223c40cf850c807b00041218017000a035c01e834f0836032c480403d800200b44268243002e001400480d7004e240400986370006222c36b81cd105a20ac3fa8771141200f4478825b009623dc02b810900aa239c0d682d080af1b5c4128acb171e03141ca40558212044c14888f880971b5c41687f5105e1c8c41281cd01a6026c3618ccb027a12341958428805b002412180010096241406b863f002e00140298901002601540018319035a094c1858337061a202436e883b02a22aa42df82c902460854478835504c215cc24f802d011e23dc6aa81c509b6092a02ac4950dad000e001834e80a7090c00b80050332025c1a7404b8486001413c8041815e0d3a01ac06d04b62abc1d4802f94720d541464029802e0014004826503320be40668da902561ad41ef847d021607dc0fe8163001e136c23d401f84ea007c17b8355038e07741ed401f84ea00761ec83e103da071a00dc373060a006c69f831a8037039c07c839e802f1b04198401180220f6420b83da802307dc08b81c6800b0d1c002801f0012035c00b801d003600a42fd8bc5065e0b542fd863703a200441a080a3122203844a1881900ee1fd407b8bb7168214640d840298036002400e8017000a007c0e880d703c200a402580410bfe1b041328199005e189c320863f0c5e21fc4bd80bb0dae2efc417882d05960b3416987a70fea1adc608848d0b2e0c7c0d584b2805f016c2ff81d1177e1b5c16682d3105e2094416882b0f4e1c8c5658a4b0fea00bc60881a5101e0e2c43f88ab060224941cb824b0ada164c2cb851f01da092402983f5006901064c98041112d012e00e86c1003a0784014805b001200140e8801f03320de4007838b0ada06f41b583e70f4a0bf406640298012005c00e801b0d8209940cc8379001e0c0c0de83e7019a36a423e8067009628b200dc009003a035c002801f005217ec5e2832f00da005c014801d000a007c00480d70d82006c03b80f7060203aa00dc5fb0c6e14ac36286c3190a0fb400d81ea8053005c00e805503c100863628542803b005c002801f0012035c00e8021005218dc16a804f8d2e011c4c889f509260bc2014c1d103c225dc4c8822704fe27d431f880f0a62210441d883f0f4e1c8c55487f5004a22a40ae8bb1158e297c6b88083071615b406485f3013a16f401480358432109c254813a804b051406f402180ae007c01082d50012035c31b801d000a074411389f5101e0ef442087a706520f32010c06d002e0074002801f03c218540108077155e03dc06f8a39056a) (ReplayFast.packedGroup 5 0xa000c49186cf0001001613f80038d82000600b80010006001c4de801b0022002c00e830312ae00344548009000a00bc01d400580420014232810504da003c51681c5090a078c23b40098006004400d8021000e115c0538009005e1cec37580350446007c0278115009900460038001137a00444ab800d1246000c00d800513de27d40098027002a00944544013800e00044de801112ae0034454801b000604fc00580ef007e006401d80df00260264011841301ca107423a8028804f21ec48189fb01b90046001801b0022002a00ec175005e289a00dc0070205002e003824280131194082847302a6003a003c00300360d3c0298007003200ec019801d004e1afc0098303060a0c1c1e3804b00161194082826d145a086c0044021803a137a00dc6bf069e000c000803f003200ec009802308ea006c0228307049a0f1c0258039008200dc04c834880370004001834f0d7e0084008c03b007e00640118475000a006c028861d002214d2014c6ad040100160cc8265000a112c018804700e900460e3808a800b06641bd4003805a00140088003124600044de804d0056014c01489ef12ae0d9c00682d5060e24ec454838d008a031c126899100962052016c00500220a24014c005062a0044001800100a608441b289568023000c00089bd002208b44ab800d1152001400980428023000400189bd13ea14a401f8005003200ec0088023007a189c1f688a90dc6034c41d8b2b1b4500161218003805a00a4001834f02ba0c0c35f8001009a00fc01580190076004c2a0830700660074013824d078e012c00580490082121c17f8a2d0009000e016834f0052015400080770a56013401581e10d861b142a1890b1232074416a800302be244202ac02d08160d3a016c34f00521afc009802d008700fc00c8023007600040228307049a0f1c025804900c201042438043006e0c0c15a82988087008c23a80ef00860c940a686ad09ba0802016c001004100a61a78053069e000401f8019007600f4011862707da00a413a86c5122e249409b888c805300a41828307005a0f1a009c1c50025014e1b9803f060a00a400c8307005a0f1c019403d80020114183801904a20934011805f078e099c02580f3008201842438355023a053201dc0190075004e128803c80030004009400386da000a028c37f0005013e0a78002809b0764001404b84b2000a024c0ab0005011e0a08002808b131c00140418366000a01fc25d000500f616c800280770c5c00140378342000a01ac2ab000500ce16d8002806306a4001402f9a0e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444573 : (runProg 6 (evenMask 217) (s2444573,get4 s2444573 0) p2444573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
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
  intro h30 h44 h58 h59 h64 h84 h89 h92 h122 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u25 := (R u89 Z1235 89)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2444573 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,Z810,Z1750,Z2664⟩,⟨⟨Z290,Z3936,Z290,Z290⟩,(R Z1070 u69 69),(R u37 (R u7 Z1973 7) 37),Z2833⟩,⟨⟨Z487,Z4030,Z487,Z487⟩,(R u121 (R u89 Z1265 89) 121),(R Z2273 u124 124),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z684,Z4102,Z684,Z684⟩,Z1546,Z2418,Z3566⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3857,(R u1 Z42 1),(R u1 Z42 1)⟩,Z884,Z1817,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z362 71),Z3953,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1124,Z2051,Z2882⟩,⟨⟨Z535,Z4046,Z535,Z535⟩,(R (R Z1314 u30 30) u58 58),Z2335,Z3338⟩,⟨⟨(R u7 Z714 7),Z4121,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1579,Z2468,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3879,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z910,Z1868,Z2772⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z3976,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,(R u71 Z1171 71),(R (R Z2143 u44 44) u58 58),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z574,Z4065,Z574,Z574⟩,Z1401,Z2356,Z3425⟩,⟨⟨Z758,Z4139,Z758,Z758⟩,Z1606,(R (R Z2565 u49 49) u58 58),Z3658⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3916,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R u84 Z1017 84) u92 92),(R u37 Z1910 37),Z2798⟩,⟨⟨Z467,Z4013,Z467,Z467⟩,Z1210,(R (R Z2217 u105 105) u123 123),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩,⟨⟨Z626,Z4084,Z626,Z626⟩,Z1530,Z2376,Z3488⟩,⟨⟨Z790,(R Z4155 u124 124),Z790,Z790⟩,(R (R Z1658 u92 92) u128 128),Z2639,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z823 1),Z1754,Z2679⟩,⟨⟨(R u71 Z321 71),Z3941,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1076,(R u101 (R u71 Z1999 71) 101),Z2841⟩,⟨⟨Z493,Z4034,Z493,Z493⟩,(R u121 (R u89 Z1274 89) 121),(R u37 Z2278 37),Z3319⟩,⟨⟨Z694,Z4107,Z694,Z694⟩,Z1551,Z2432,Z3572⟩⟩,⟨⟨⟨Z61,Z3861,Z61,Z61⟩,(R u84 Z892 84),Z1834,Z2754⟩,⟨⟨(R u71 Z367 71),(R Z3957 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1132 7),Z2055,Z2886⟩,⟨⟨Z544,Z4050,Z544,Z544⟩,(R u59 Z1348 59),Z2341,Z3353⟩,⟨⟨(R u7 Z723 7),Z4125,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1585,(R Z2482 u128 128),Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3896,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z940 u20 20),(R u101 Z1889 101),Z2783⟩,⟨⟨Z444,Z3999,Z444,Z444⟩,Z1177,(R (R Z2164 u105 105) u122 122),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z581,Z4069,Z581,Z581⟩,Z1410,Z2362,Z3436⟩,⟨⟨Z768,Z4143,Z768,Z768⟩,(R (R Z1628 u30 30) u64 64),(R (R Z2588 u113 113) u122 122),Z3665⟩⟩,⟨⟨⟨Z185,Z3922,Z185,Z185⟩,(R (R u84 Z1021 84) u92 92),(R u37 Z1915 37),Z2802⟩,⟨⟨Z473,Z4018,Z473,Z473⟩,Z1217,(R (R Z2222 u105 105) u123 123),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z638,Z4088,Z638,Z638⟩,Z1534,Z2380,Z3525⟩,⟨⟨Z796,(R Z4159 u124 124),Z796,Z796⟩,(R u101 (R u65 Z1692 65) 101),(R Z2645 u123 123),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u89 (R u65 Z851 65) 89),Z1760,(R u84 Z2686 84)⟩,⟨⟨Z334,Z3945,Z334,Z334⟩,Z1089,Z2025,Z2855⟩,⟨⟨Z500,Z4038,Z500,Z500⟩,(R u121 (R u89 Z1280 89) 121),(R u101 Z2304 101),Z3324⟩,⟨⟨Z700,(R Z4111 u124 124),Z700,Z700⟩,Z1556,(R Z2457 u44 44),Z3593⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z902 84),(R Z1842 u44 44),Z2762⟩,⟨⟨Z386,Z3962,Z386,Z386⟩,(R u7 Z1145 7),Z2059,Z2901⟩,⟨⟨Z557,Z4056,Z557,Z557⟩,(R u89 Z1379 89),Z2345,Z3375⟩,⟨⟨(R u71 Z740 71),Z4131,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1592,(R Z2487 u128 128),Z3641⟩⟩,⟨⟨⟨Z141,Z3905,Z141,Z141⟩,(R u84 Z950 84),(R u101 Z1895 101),Z2790⟩,⟨⟨Z452,Z4004,Z452,Z452⟩,Z1191,(R Z2169 u122 122),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R Z596 u92 92),Z4073,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2368,Z3446⟩,⟨⟨Z774,Z4147,Z774,Z774⟩,(R (R Z1632 u30 30) u64 64),(R (R Z2592 u113 113) u122 122),Z3689⟩⟩,⟨⟨⟨Z247,Z3928,Z247,Z247⟩,Z1025,(R u101 Z1934 101),Z2806⟩,⟨⟨Z479,Z4022,Z479,Z479⟩,Z1222,Z2254,Z3211⟩,⟨⟨Z653,Z4094,Z653,Z653⟩,Z1538,Z2385,Z3540⟩,⟨⟨Z800,Z4163,Z800,Z800⟩,Z1724,Z2649,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3831,(R u1 Z36 1),(R u1 Z36 1)⟩,Z871,Z1791,Z2700⟩,⟨⟨(R u7 Z341 7),Z3949,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1117,Z2034,Z2875⟩,⟨⟨Z523,Z4042,Z523,Z523⟩,(R (R (R Z1310 u25 25) u30 30) u58 58),Z2329,Z3331⟩,⟨⟨Z705,Z4115,Z705,Z705⟩,Z1560,(R (R Z2461 u44 44) u64 64),Z3612⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z906 84),Z1852,Z2767⟩,⟨⟨(R u65 Z415 65),Z3971,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1163 71),(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z2909 u128 128)⟩,⟨⟨(R Z569 u44 44),Z4061,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1395,Z2349,Z3386⟩,⟨⟨(R u71 Z748 71),Z4135,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1598,Z2557,Z3651⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3910,(R Z164 u20 20),(R Z164 u20 20)⟩,Z969,(R u101 Z1901 101),Z2794⟩,⟨⟨Z456,Z4009,Z456,Z456⟩,Z1202,Z2201,Z3158⟩,⟨⟨Z602,Z4077,Z602,Z602⟩,Z1476,Z2372,Z3454⟩,⟨⟨Z778,Z4151,Z778,Z778⟩,(R (R Z1654 u92 92) u128 128),(R Z2617 u49 49),Z3713⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3932,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1038,(R u101 Z1939 101),Z2811⟩,⟨⟨Z483,Z4026,Z483,Z483⟩,(R u84 Z1226 84),Z2262,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z675 u30 30),(R Z4098 u124 124),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1542,Z2408,Z3550⟩,⟨⟨Z804,Z4167,Z804,Z804⟩,Z1732,Z2655,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3782,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z811,Z1751,Z2674⟩,⟨⟨(R u7 Z304 7),Z3937,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1974 7) 37),Z2834⟩,⟨⟨Z489,(R Z4031 u124 124),Z489,Z489⟩,(R u121 (R u89 Z1268 89) 121),(R Z2274 u124 124),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z687,Z4103,Z687,Z687⟩,Z1547,Z2420,Z3568⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z885 u20 20),Z1818,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z363 71),Z3954,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1125,Z2052,(R Z2883 u64 64)⟩,⟨⟨Z538,(R Z4047 u124 124),Z538,Z538⟩,Z1331,Z2336,Z3339⟩,⟨⟨(R u7 Z716 7),Z4122,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1580,Z2472,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z915,Z1869,Z2773⟩,⟨⟨Z440,(R Z3977 u124 124),Z440,Z440⟩,(R u71 Z1172 71),Z2154,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z576,Z4066,Z576,Z576⟩,Z1404,Z2358,Z3427⟩,⟨⟨Z759,Z4140,Z759,Z759⟩,Z1611,(R (R Z2566 u49 49) u58 58),Z3660⟩⟩,⟨⟨⟨Z182,Z3919,Z182,Z182⟩,(R (R u84 Z1018 84) u92 92),(R u37 Z1911 37),Z2799⟩,⟨⟨Z469,(R Z4014 u124 124),Z469,Z469⟩,Z1212,(R (R Z2219 u105 105) u123 123),(R (R (R Z3183 u30 30) u58 58) u61 61)⟩,⟨⟨Z628,Z4085,Z628,Z628⟩,Z1531,Z2377,Z3489⟩,⟨⟨Z791,Z4156,Z791,Z791⟩,Z1659,(R (R Z2641 u113 113) u123 123),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3822,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z840 65),Z1755,(R u84 Z2680 84)⟩,⟨⟨(R u71 Z328 71),Z3942,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1079,(R u101 (R u71 Z2000 71) 101),Z2843⟩,⟨⟨Z496,Z4035,Z496,Z496⟩,(R u121 (R u89 Z1276 89) 121),(R u37 Z2285 37),Z3321⟩,⟨⟨Z697,Z4108,Z697,Z697⟩,Z1553,Z2435,Z3583⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z894 84),Z1837,Z2755⟩,⟨⟨(R u71 Z368 71),Z3958,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1137 7),Z2056,Z2888⟩,⟨⟨Z545,Z4052,Z545,Z545⟩,(R u59 Z1360 59),Z2342,Z3359⟩,⟨⟨(R u7 Z725 7),(R Z4126 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1586,(R Z2484 u128 128),Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3902,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z945 84),(R u101 Z1890 101),Z2784⟩,⟨⟨Z447,Z4000,Z447,Z447⟩,Z1182,(R (R Z2166 u105 105) u122 122),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z583,Z4070,Z583,Z583⟩,Z1413,Z2365,Z3437⟩,⟨⟨Z770,(R Z4144 u124 124),Z770,Z770⟩,(R (R Z1629 u30 30) u64 64),(R (R Z2589 u113 113) u122 122),Z3666⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3923,(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R u84 Z1022 84) u92 92),Z1931,Z2803⟩,⟨⟨Z476,Z4019,Z476,Z476⟩,(R u84 Z1219 84),Z2250,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z646 u69 69),Z4090,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1535,Z2381,Z3530⟩,⟨⟨Z797,Z4160,Z797,Z797⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2646 u113 113) u123 123),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3828,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u89 (R u65 Z854 65) 89),Z1761,(R u84 Z2689 84)⟩,⟨⟨(R u7 Z335 7),Z3946,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1098 u30 30),Z2028,Z2856⟩,⟨⟨Z503,Z4039,Z503,Z503⟩,(R u89 Z1282 89),(R u101 Z2311 101),Z3325⟩,⟨⟨Z701,Z4112,Z701,Z701⟩,Z1557,(R (R Z2458 u44 44) u64 64),Z3594⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z903 84),(R Z1843 u44 44),Z2764⟩,⟨⟨Z387,Z3963,Z387,Z387⟩,(R u7 Z1149 7),Z2060,(R Z2906 u128 128)⟩,⟨⟨Z558,Z4057,Z558,Z558⟩,(R u89 Z1381 89),Z2346,Z3382⟩,⟨⟨(R u71 Z742 71),Z4132,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1594,Z2541,Z3644⟩⟩,⟨⟨⟨Z156,Z3906,Z156,Z156⟩,(R u84 Z952 84),(R u101 Z1896 101),Z2791⟩,⟨⟨Z453,Z4005,Z453,Z453⟩,Z1196,Z2170,(R u59 Z3024 59)⟩,⟨⟨(R Z597 u92 92),Z4074,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2369,Z3449⟩,⟨⟨Z775,Z4148,Z775,Z775⟩,Z1634,(R Z2593 u122 122),Z3708⟩⟩,⟨⟨⟨Z264,Z3929,Z264,Z264⟩,Z1028,(R u101 Z1936 101),Z2807⟩,⟨⟨Z480,Z4023,Z480,Z480⟩,Z1223,Z2256,(R u59 Z3230 59)⟩,⟨⟨Z659,Z4095,Z659,Z659⟩,Z1539,Z2388,Z3545⟩,⟨⟨Z801,Z4164,Z801,Z801⟩,Z1726,Z2650,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3853,(R u1 Z38 1),(R u1 Z38 1)⟩,Z873,Z1799,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z342 7),Z3950,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1120,Z2048,Z2878⟩,⟨⟨Z525,Z4043,Z525,Z525⟩,(R (R (R Z1311 u25 25) u30 30) u58 58),Z2330,Z3333⟩,⟨⟨(R u7 Z707 7),Z4116,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1562,Z2462,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,Z907,Z1865,Z2768⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z3972,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,(R u71 Z1165 71),(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z2910 u128 128)⟩,⟨⟨(R Z571 u44 44),(R Z4062 u124 124),(R Z571 u44 44),(R Z571 u44 44)⟩,Z1397,Z2351,Z3390⟩,⟨⟨(R u71 Z749 71),Z4136,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1600,Z2560,Z3653⟩⟩,⟨⟨⟨Z178,Z3912,Z178,Z178⟩,(R u84 Z1002 84),(R u101 (R Z1904 u69 69) 101),Z2795⟩,⟨⟨Z458,Z4010,Z458,Z458⟩,(R Z1203 u20 20),Z2203,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z605,Z4078,Z605,Z605⟩,(R Z1497 u125 125),Z2373,Z3455⟩,⟨⟨Z785,Z4152,Z785,Z785⟩,(R (R Z1655 u92 92) u128 128),Z2626,Z3715⟩⟩,⟨⟨⟨Z285,(R Z3933 u124 124),Z285,Z285⟩,(R Z1046 u5 5),Z1957,Z2813⟩,⟨⟨Z484,Z4027,Z484,Z484⟩,(R u84 Z1227 84),Z2264,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z676 u30 30),Z4099,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1543,Z2409,Z3551⟩,⟨Z805,Z1734,Z2658,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3783,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z814 1),Z1752,Z2676⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3938,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1074 u69 69),(R u101 (R u71 Z1988 71) 101),Z2837⟩,⟨⟨Z491,Z4032,Z491,Z491⟩,(R u121 (R u89 Z1270 89) 121),(R Z2275 u124 124),Z3317⟩,⟨⟨Z688,Z4105,Z688,Z688⟩,Z1549,Z2427,Z3569⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z887 u20 20),Z1825,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z365 71),Z3955,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1126,Z2053,(R Z2884 u64 64)⟩,⟨⟨Z540,Z4048,Z540,Z540⟩,(R (R Z1340 u92 92) u122 122),Z2339,Z3351⟩,⟨⟨(R u7 Z719 7),Z4123,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1583,Z2476,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z917,Z1870,Z2780⟩,⟨⟨Z441,Z3978,Z441,Z441⟩,(R u71 Z1174 71),Z2156,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z577,Z4067,Z577,Z577⟩,Z1406,Z2359,Z3433⟩,⟨⟨Z761,Z4141,Z761,Z761⟩,Z1614,(R Z2567 u58 58),Z3661⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3920,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1019 84),(R u37 Z1912 37),Z2800⟩,⟨⟨Z470,Z4016,Z470,Z470⟩,(R u84 Z1213 84),(R (R Z2220 u105 105) u123 123),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z632,Z4086,Z632,Z632⟩,Z1532,Z2378,Z3495⟩,⟨⟨Z794,Z4157,Z794,Z794⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2642 u113 113) u123 123),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z843 65),Z1756,(R u84 Z2683 84)⟩,⟨⟨(R u71 Z330 71),Z3943,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1082,Z2011,Z2847⟩,⟨⟨Z497,Z4036,Z497,Z497⟩,(R u121 (R u89 Z1277 89) 121),(R u37 Z2291 37),Z3322⟩,⟨⟨Z698,Z4109,Z698,Z698⟩,Z1554,Z2439,Z3585⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,Z897,(R Z1839 u44 44),Z2758⟩,⟨⟨(R u71 Z369 71),Z3959,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1139 7),Z2057,Z2889⟩,⟨⟨Z546,Z4053,Z546,Z546⟩,(R Z1362 u25 25),Z2343,Z3372⟩,⟨⟨(R u71 Z736 71),(R Z4127 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1588,(R Z2485 u128 128),Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3903,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z947 84),(R u101 Z1891 101),Z2786⟩,⟨⟨Z450,Z4001,Z450,Z450⟩,Z1184,(R (R Z2167 u105 105) u122 122),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R Z593 u92 92),Z4071,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1420 u20 20),Z2366,Z3439⟩,⟨⟨Z771,Z4145,Z771,Z771⟩,(R (R Z1630 u30 30) u64 64),(R Z2590 u113 113),Z3670⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3924,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1023,(R u101 Z1932 101),Z2804⟩,⟨⟨Z477,Z4020,Z477,Z477⟩,(R u84 Z1220 84),Z2251,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z651 u69 69),Z4092,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1536,Z2382,Z3531⟩,⟨⟨Z798,Z4161,Z798,Z798⟩,Z1712,Z2647,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3829,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z864,Z1763,(R u84 Z2692 84)⟩,⟨⟨(R u7 Z339 7),Z3947,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1101 u30 30),Z2029,Z2858⟩,⟨⟨Z519,Z4040,Z519,Z519⟩,Z1288,(R u101 Z2317 101),Z3327⟩,⟨⟨Z703,Z4113,Z703,Z703⟩,Z1558,(R Z2459 u64 64),Z3596⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z904 84),(R Z1844 u44 44),Z2765⟩,⟨⟨(R u1 Z392 1),Z3965,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1151,Z2117,(R Z2907 u128 128)⟩,⟨⟨Z567,Z4058,Z567,Z567⟩,Z1384,Z2347,Z3384⟩,⟨⟨(R u71 Z745 71),Z4133,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1595,Z2553,Z3645⟩⟩,⟨⟨⟨Z159,Z3908,Z159,Z159⟩,Z958,(R u101 Z1898 101),Z2792⟩,⟨⟨Z454,Z4007,Z454,Z454⟩,Z1197,(R u59 Z2189 59),(R u59 Z3061 59)⟩,⟨⟨(R Z598 u92 92),Z4075,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),Z2370,Z3451⟩,⟨⟨Z776,Z4149,Z776,Z776⟩,Z1635,Z2594,Z3710⟩⟩,⟨⟨⟨Z267,Z3930,Z267,Z267⟩,Z1030,(R u101 Z1937 101),Z2808⟩,⟨⟨Z481,Z4024,Z481,Z481⟩,Z1224,Z2258,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z670,Z4096,Z670,Z670⟩,Z1540,Z2389,Z3546⟩,⟨⟨Z802,(R Z4165 u124 124),Z802,Z802⟩,Z1728,Z2652,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,Z882,Z1813,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u7 Z343 7),Z3951,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1122,Z2049,(R Z2880 u64 64)⟩,⟨⟨Z526,Z4044,Z526,Z526⟩,(R (R Z1312 u25 25) u58 58),Z2332,Z3335⟩,⟨⟨(R u7 Z710 7),Z4117,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1564,Z2463,Z3614⟩⟩,⟨⟨⟨Z87,Z3877,Z87,Z87⟩,Z908,Z1866,Z2770⟩,⟨⟨(R u65 Z424 65),Z3973,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1167 71),(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z2911 u128 128)⟩,⟨⟨(R Z572 u44 44),Z4063,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1398,Z2353,Z3422⟩,⟨⟨(R u71 Z751 71),(R Z4137 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1603,(R (R Z2562 u49 49) u58 58),Z3654⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3913,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1008 84),Z1905,Z2796⟩,⟨⟨Z459,Z4011,Z459,Z459⟩,(R Z1205 u20 20),Z2205,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨Z609,Z4080,Z609,Z609⟩,Z1528,Z2374,Z3456⟩,⟨⟨Z787,Z4153,Z787,Z787⟩,(R Z1656 u128 128),Z2627,Z3716⟩⟩,⟨⟨⟨Z286,(R Z3934 u124 124),Z286,Z286⟩,Z1053,(R u37 (R u7 Z1962 7) 37),Z2815⟩,⟨⟨Z485,Z4028,Z485,Z485⟩,Z1228,Z2267,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z678 u30 30),Z4100,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1544,Z2411,Z3563⟩,⟨Z806,Z1735,Z2659,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z817 1),Z1753,(R u84 Z2677 84)⟩,⟨⟨(R u71 Z320 71),Z3939,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1997 71) 101),Z2839⟩,⟨⟨Z492,Z4033,Z492,Z492⟩,(R u121 (R u89 Z1271 89) 121),Z2276,Z3318⟩,⟨⟨Z690,Z4106,Z690,Z690⟩,Z1550,Z2430,Z3570⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z891 84),Z1831,Z2753⟩,⟨⟨(R u71 Z366 71),Z3956,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1128,Z2054,(R Z2885 u64 64)⟩,⟨⟨Z541,Z4049,Z541,Z541⟩,Z1341,Z2340,Z3352⟩,⟨⟨(R u7 Z722 7),Z4124,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1584,Z2479,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3895,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z928,(R u37 (R Z1888 u5 5) 37),Z2781⟩,⟨⟨Z443,Z3979,Z443,Z443⟩,(R u71 Z1175 71),Z2161,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z579,Z4068,Z579,Z579⟩,Z1407,Z2361,Z3434⟩,⟨⟨Z764,Z4142,Z764,Z764⟩,(R Z1627 u30 30),Z2579,Z3663⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3921,(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R u84 Z1020 84) u92 92),(R u37 Z1913 37),Z2801⟩,⟨⟨Z472,Z4017,Z472,Z472⟩,(R u84 Z1215 84),(R Z2221 u123 123),Z3204⟩,⟨⟨Z635,Z4087,Z635,Z635⟩,Z1533,Z2379,Z3501⟩,⟨⟨Z795,Z4158,Z795,Z795⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2644 u113 113) u123 123),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z849 65),Z1758,Z2685⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3944,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1083,Z2022,Z2850⟩,⟨⟨Z499,Z4037,Z499,Z499⟩,(R u121 (R u89 Z1279 89) 121),(R (R Z2299 u41 41) u61 61),Z3323⟩,⟨⟨Z699,Z4110,Z699,Z699⟩,Z1555,(R (R Z2456 u44 44) u64 64),Z3589⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z901 84),(R Z1840 u44 44),Z2760⟩,⟨⟨(R u71 Z370 71),Z3961,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1141 7),Z2058,Z2897⟩,⟨⟨Z548,Z4055,Z548,Z548⟩,(R u89 Z1378 89),Z2344,Z3373⟩,⟨⟨(R u71 Z739 71),Z4130,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1589,(R Z2486 u128 128),Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3904,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z948 84),(R u101 Z1892 101),Z2788⟩,⟨⟨Z451,Z4002,Z451,Z451⟩,Z1186,(R (R Z2168 u105 105) u122 122),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R Z595 u92 92),Z4072,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1447,Z2367,Z3443⟩,⟨⟨Z772,Z4146,Z772,Z772⟩,(R Z1631 u64 64),(R (R Z2591 u113 113) u122 122),Z3675⟩⟩,⟨⟨⟨Z189,Z3926,Z189,Z189⟩,Z1024,(R u101 Z1933 101),Z2805⟩,⟨⟨Z478,Z4021,Z478,Z478⟩,(R u84 Z1221 84),Z2253,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z652,Z4093,Z652,Z652⟩,Z1537,Z2383,Z3534⟩,⟨⟨Z799,(R Z4162 u124 124),Z799,Z799⟩,Z1723,Z2648,Z3757⟩⟩⟩,⟨⟨⟨⟨Z35,Z3830,Z35,Z35⟩,Z869,Z1765,(R Z2694 u124 124)⟩,⟨⟨(R u7 Z340 7),Z3948,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1102 u30 30),Z2031,Z2859⟩,⟨⟨Z522,Z4041,Z522,Z522⟩,Z1302,(R (R Z2325 u105 105) u125 125),Z3328⟩,⟨⟨Z704,Z4114,Z704,Z704⟩,Z1559,(R (R Z2460 u44 44) u64 64),Z3610⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z905 84),Z1849,Z2766⟩,⟨⟨(R u1 Z398 1),Z3968,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1161 71),Z2135,Z2908⟩,⟨⟨(R Z568 u44 44),Z4060,(R Z568 u44 44),(R Z568 u44 44)⟩,(R (R Z1392 u92 92) u123 123),Z2348,Z3385⟩,⟨⟨(R u71 Z746 71),Z4134,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1597,Z2554,Z3647⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3909,(R Z162 u20 20),(R Z162 u20 20)⟩,Z961,(R u101 Z1899 101),Z2793⟩,⟨⟨Z455,Z4008,Z455,Z455⟩,Z1198,(R (R Z2192 u41 41) u44 44),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z599,(R Z4076 u124 124),Z599,Z599⟩,Z1475,Z2371,Z3452⟩,⟨⟨Z777,(R Z4150 u124 124),Z777,Z777⟩,(R Z1653 u92 92),(R u59 Z2611 59),Z3712⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3931,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1032,(R u101 Z1938 101),Z2810⟩,⟨⟨Z482,Z4025,Z482,Z482⟩,(R u84 Z1225 84),Z2260,Z3257⟩,⟨⟨(R Z673 u30 30),(R Z4097 u124 124),(R Z673 u30 30),(R Z673 u30 30)⟩,Z1541,Z2392,Z3547⟩,⟨⟨Z803,(R Z4166 u124 124),Z803,Z803⟩,Z1729,Z2653,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3855,(R u1 Z41 1),(R u1 Z41 1)⟩,Z883,Z1814,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z344 7),Z3952,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1123,Z2050,(R Z2881 u64 64)⟩,⟨⟨Z529,Z4045,Z529,Z529⟩,(R (R (R Z1313 u25 25) u30 30) u58 58),Z2333,Z3337⟩,⟨⟨(R u7 Z713 7),Z4119,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1565,Z2465,Z3615⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,Z909,Z1867,Z2771⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z3975,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,(R u71 Z1169 71),(R (R Z2142 u41 41) u58 58),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z573,Z4064,Z573,Z573⟩,Z1400,Z2354,Z3424⟩,⟨⟨Z754,Z4138,Z754,Z754⟩,Z1605,(R (R Z2563 u49 49) u58 58),Z3656⟩⟩,⟨⟨⟨Z180,Z3914,Z180,Z180⟩,(R u84 Z1012 84),(R u37 Z1907 37),Z2797⟩,⟨⟨Z460,Z4012,Z460,Z460⟩,(R u84 Z1209 84),Z2214,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z621 u5 5),Z4083,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1529,Z2375,Z3458⟩,⟨⟨Z788,Z4154,Z788,Z788⟩,(R (R Z1657 u92 92) u128 128),Z2630,Z3741⟩⟩,⟨⟨⟨Z287,Z3935,Z287,Z287⟩,Z1058,(R u37 (R u7 Z1971 7) 37),Z2832⟩,⟨⟨Z486,Z4029,Z486,Z486⟩,Z1232,(R Z2270 u124 124),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z681,Z4101,Z681,Z681⟩,Z1545,Z2414,Z3564⟩,⟨Z807,Z1749,Z2661,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444573 ok2444573)
