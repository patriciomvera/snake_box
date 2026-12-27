import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2488235 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3293467) (lf 286739) (lf 286739)) (lf 12013854883) (lf 69823350956079) (lf 9076843046387410583718)) (node (node (lf 14026940553) (lf 3375445) (lf 14026940553) (lf 14026940553)) (lf 58827831877675) (lf 116561924366468) (lf 8855504637150434525356)) (node (node (lf 87421443301523) (lf 98967589650476) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446957) (lf 14295916693) (lf 811059)) (node (lf 2080595991) (lf 93696104730989123407757334) (lf 140202833862875) (lf 141304358985951))) (node (node (node (lf 11074117765) (lf 3260711) (lf 11074117765) (lf 11074117765)) (lf 12148056227) (lf 140200686117047) (lf 7449960491)) (node (node (lf 12013723795) (lf 3342691) (lf 12013723795) (lf 12013723795)) (lf 1053944578930204834) (lf 1925325) (lf 140203907735787)) (node (node (lf 84626873552489231146975240) (lf 1966192) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 132503030833297) (lf 1108007568553853078) (lf 8523800663)) (node (lf 8191210140627843104918) (lf 35737953558553) (lf 17248821409) (lf 141304358904033))) (node (node (node (lf 24740957921293) (lf 3359031) (lf 24740957921293) (lf 24740957921293)) (lf 1368103) (lf 1581121) (lf 68726792478821)) (node (node (lf 29139004465157) (lf 3285391) (lf 29139004465157) (lf 29139004465157)) (lf 130304812884109) (lf 15906480269) (lf 62129856716849)) (node (lf 10404368998033204142098) (lf 12550840499) (lf 1794259) (lf 8523833451)) (node (lf 87046200935750735069642768) (lf 106115557187765) (lf 59930162520101) (lf 3293443))) (node (node (node (lf 1302673) (lf 3473729) (lf 1302673) (lf 1302673)) (lf 15637733541) (lf 869299194305052832) (lf 132507057873069)) (node (node (lf 117110136316053) (lf 3375485) (lf 117110136316053) (lf 117110136316053)) (lf 11879702699) (lf 5839167571) (lf 132507057660081)) (node (lf 1279039888305635340) (lf 103915996995749) (lf 16980287693) (lf 208915598884972)) (node (lf 8264866511433774596240) (lf 103915996946589) (lf 1892455) (lf 3244303)))) (node (node (node (node (lf 1335443) (lf 3490077) (lf 1335443) (lf 1335443)) (lf 8338730055520019054755) (lf 69823216705591) (lf 62129454243941)) (node (node (lf 7674638256168252833928) (lf 3539285) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816082665643) (lf 1753287) (lf 1957999)) (node (node (lf 118208171548823) (lf 100067638165556) (lf 118208171548823) (lf 118208171548823)) (lf 11216124826914795126800) (lf 1761367) (lf 2023651)) (node (lf 6375596055) (lf 105015642742935) (lf 140202699612375) (lf 140204578824415))) (node (node (node (lf 13221798021) (lf 3309867) (lf 13221798021) (lf 13221798021)) (lf 125906229436579) (lf 105015911309471) (lf 16846266603)) (node (node (lf 1220629) (lf 3457381) (lf 1220629) (lf 1220629)) (lf 59926672416811) (lf 7315497029) (lf 140203907735727)) (node (lf 88520954912905) (lf 132504104607889) (lf 794711) (lf 7986667575)) (node (lf 53328528793629) (lf 11585104751532957909034) (lf 7181475939) (lf 141304224686273))) (node (node (node (lf 9887797121270329483268) (lf 3522871) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1324114368627269666) (lf 1441187619047669808) (lf 62129722662989)) (node (node (lf 83418980732527781374738436) (lf 3408241) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8707709976289488486540) (lf 7584096337) (lf 13577312605488510795824)) (node (lf 102814874558611) (lf 12282388643) (lf 15101288661) (lf 8255135803)) (node (lf 106113677910169) (lf 103916399665325) (lf 13134568226422340206628) (lf 3449251))) (node (node (node (lf 1187857) (lf 3424585) (lf 1187857) (lf 1187857)) (lf 11879620745) (lf 1153027620231053472) (lf 139104396091621)) (node (node (lf 117110136283269) (lf 3473789) (lf 117110136283269) (lf 117110136283269)) (lf 11745452199) (lf 5839151123) (lf 8892402629997261095088)) (node (lf 10537361557) (lf 103366241173668) (lf 1008926177527169180) (lf 25502392428)) (node (lf 1335331) (lf 7084401006900703232156) (lf 108203214755541699262988326) (lf 3490065)))) (node (node (node (node (lf 4630618117) (lf 3277089) (lf 4630618117) (lf 4630618117)) (lf 55528894275619) (lf 69823216672799) (lf 132506789404901)) (node (node (lf 5570207763) (lf 3244383) (lf 5570207763) (lf 5570207763)) (lf 129205167038635) (lf 663623) (lf 62129856897071)) (node (node (lf 118209782210711) (lf 1523770) (lf 118209782210711) (lf 118209782210711)) (lf 12953460911) (lf 52232641470487) (lf 2056403)) (node (lf 12819112095) (lf 855784546461073558) (lf 1144037465621479582) (lf 9445881521099734106302))) (node (node (node (lf 1677795333) (lf 3178801) (lf 1677795333) (lf 1677795333)) (lf 12148056197) (lf 140200551833775) (lf 16040943787)) (node (node (lf 29139004465171) (lf 3424615) (lf 29139004465171) (lf 29139004465171)) (lf 11068532859376786292772) (lf 14027432133) (lf 140203773452463)) (node (lf 84122707067016) (lf 3959857203) (lf 6510256153) (lf 16577781975)) (node (lf 35736342732825) (lf 105016045559979) (lf 15504023779) (lf 1157564759124345024))) (node (node (node (lf 112711552868493) (lf 3391803) (lf 112711552868493) (lf 112711552868493)) (lf 12282355879) (lf 106115691421873) (lf 62129722466349)) (node (node (lf 99516339626131) (lf 3359091) (lf 99516339626131) (lf 99516339626131)) (lf 3288719403) (lf 132506252353741) (lf 141303419363565)) (node (lf 981871590655615122) (lf 6863008549520194945170) (lf 14698586269) (lf 16980598971)) (node (lf 106113677893785) (lf 139100906021037) (lf 130307497681061) (lf 3522821))) (node (node (node (lf 3288604689) (lf 3293515) (lf 3288604689) (lf 3288604689)) (lf 127555161342116) (lf 6778626117) (lf 139104396091565)) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 14295916691) (lf 1007735)) (node (lf 12684861589) (lf 103366241058964) (lf 69825498701915) (lf 2089087)) (node (lf 2886000675) (lf 1564735) (lf 131407143526599) (lf 3211543)))) (node (node (node (node (lf 10000343173) (lf 3227941) (lf 10000343173) (lf 10000343173)) (lf 55528894275589) (lf 106115691405471) (lf 131957033582820)) (node (node (lf 10134659219) (lf 3408225) (lf 10134659219) (lf 10134659219)) (lf 129205167022243) (lf 876621) (lf 13503521126143666995246)) (node (node (lf 963870386419851410) (lf 1753174) (lf 963870386419851410) (lf 963870386419851410)) (lf 11879686289) (lf 1108007568553951430) (lf 1728691)) (node (lf 14966579355) (lf 1107989974220062870) (lf 15101321425) (lf 9408965512754617893054))) (node (node (node (lf 10268778629) (lf 3424565) (lf 10268778629) (lf 10268778629)) (lf 125906229502117) (lf 9371810785588751548574) (lf 1941613)) (node (node (lf 29139004497941) (lf 3309933) (lf 29139004497941) (lf 29139004497941)) (lf 130304812884139) (lf 15906480325) (lf 1144045712696983726)) (node (lf 32437673631771) (lf 3691405347) (lf 6376087579) (lf 8523849851)) (node (lf 53330676293661) (lf 9224227824150620029082) (lf 15504007331) (lf 3227907))) (node (node (node (lf 918828891648401540) (lf 3350935) (lf 918828891648401540) (lf 918828891648401540)) (lf 127005875364007) (lf 141300197744801) (lf 68726792233005)) (node (node (lf 99516339658901) (lf 3252619) (lf 99516339658901) (lf 99516339658901)) (lf 4228243499) (lf 131956429430988) (lf 141303419347177)) (node (lf 18143888236557) (lf 1387139475112869908) (lf 15101239453) (lf 16846250171)) (node (lf 106113677861009) (lf 139101174472885) (lf 8707908163813707907236) (lf 3178765))) (node (node (node (lf 9731940489) (lf 3490125) (lf 9731940489) (lf 9731940489)) (lf 127555161325704) (lf 55530505150469) (lf 130307497500845)) (node (node (lf 30238650327059) (lf 3539327) (lf 30238650327059) (lf 30238650327059)) (lf 35737416622125) (lf 981902380739747986) (lf 1007715)) (node (lf 2214846491) (lf 93694038668630720082395158) (lf 69825364418591) (lf 14093884496544365527102)) (node (lf 11476967587) (lf 69823350956091) (lf 131407143297191) (lf 3424537))))) (node (node (node (node (node (lf 141839281831940) (lf 3375389) (lf 141839281831940) (lf 141839281831940)) (lf 15235080355) (lf 69823350956063) (lf 9076870068535266164902)) (node (node (lf 11879587985) (lf 3424597) (lf 11879587985) (lf 11879587985)) (lf 58827831894059) (lf 125358017388676) (lf 9298240007368015970476)) (node (node (lf 100615582834835) (lf 125355869110316) (lf 100615582834835) (lf 100615582834835)) (lf 62125695672337) (lf 117112149942421) (lf 679987)) (node (lf 4228112411) (lf 93696104730988573316399126) (lf 140202833862871) (lf 141304358985919))) (node (node (node (lf 13221601413) (lf 3309863) (lf 13221601413) (lf 13221601413)) (lf 15369281699) (lf 140200686117039) (lf 109412288176133265261609002)) (node (node (lf 14161207443) (lf 3375461) (lf 14161207443) (lf 14161207443)) (lf 1053944579064422562) (lf 1925339) (lf 132507192090799)) (node (node (lf 88520954929301) (lf 2064508) (lf 88520954929301) (lf 88520954929301)) (lf 12953460881) (lf 6510272597) (lf 8523800631)) (node (lf 1318945) (lf 35737953542169) (lf 1153045214564843680) (lf 141304358904001))) (node (node (node (lf 24740957888517) (lf 3408183) (lf 24740957888517) (lf 24740957888517)) (lf 56628540137507) (lf 35738356228145) (lf 59930565189677)) (node (node (lf 46731190509573) (lf 3309935) (lf 46731190509573) (lf 46731190509573)) (lf 6936768500368374268044) (lf 1712209) (lf 62129722499121)) (node (lf 10404369013426501148690) (lf 12148170915) (lf 2056411) (lf 8523833435)) (node (lf 87046201075363972919787536) (lf 106115557187757) (lf 59930430971941) (lf 3326211))) (node (node (node (lf 1433745) (lf 3506497) (lf 1433745) (lf 1433745)) (lf 11879637129) (lf 1153027620231151792) (lf 139104127639781)) (node (node (lf 99516339626117) (lf 3391869) (lf 99516339626117) (lf 99516339626117)) (lf 11879702695) (lf 6107603027) (lf 141303419314353)) (node (lf 1279038238836817932) (lf 103915996995733) (lf 14295867549) (lf 25502392442)) (node (lf 8265006124671624773784) (lf 139100905971885) (lf 61029808365607) (lf 3260687)))) (node (node (node (node (lf 10872832132) (lf 3522845) (lf 10872832132) (lf 10872832132)) (lf 1351717) (lf 69823216705583) (lf 7047274597)) (node (node (lf 1204243) (lf 3359063) (lf 1204243) (lf 1204243)) (lf 129204361732267) (lf 1884359) (lf 62129856929895)) (node (node (lf 118209782161559) (lf 116560312827956) (lf 118209782161559) (lf 118209782161559)) (lf 11879702701) (lf 5839151127) (lf 2023635)) (node (lf 6375858207) (lf 135802505322663) (lf 140202699612319) (lf 140204578824383))) (node (node (node (lf 7231862348606289805445) (lf 3326251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12148121765) (lf 140200551866551) (lf 15906726059)) (node (node (lf 15944596496403) (lf 3539301) (lf 15944596496403) (lf 15944596496403)) (lf 59926403964965) (lf 5167947789) (lf 140203773485287)) (node (lf 720660063086346376) (lf 8855301943827497320592) (lf 6510272537) (lf 17114783975)) (node (lf 35736342749209) (lf 11585104751532957909018) (lf 6778806307) (lf 141304224555201))) (node (node (node (lf 86321394720901) (lf 3227961) (lf 86321394720901) (lf 86321394720901)) (lf 11745419427) (lf 1441187619047669792) (lf 62129722662957)) (node (node (lf 86321931657363) (lf 3441009) (lf 86321931657363) (lf 86321931657363)) (lf 8707709974640019669132) (lf 6510223377) (lf 13577312605488242360368)) (node (lf 120409073885339) (lf 12282388627) (lf 16980386011) (lf 17114833147)) (node (lf 123705863954585) (lf 103916399665309) (lf 13134550210374361710628) (lf 3482023))) (node (node (node (lf 2214731789) (lf 3195211) (lf 2214731789) (lf 2214731789)) (lf 15637717129) (lf 1153027620096835744) (lf 132507057823949)) (node (node (lf 6641530511650192507012) (lf 3506557) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226795) (lf 12470404365078758055954) (lf 9445818464107209818288)) (node (lf 12684861595) (lf 103366241173652) (lf 1135030266031079580) (lf 17249050861)) (node (lf 2617548835) (lf 9298023808194401632412) (lf 108203214782563847118569510) (lf 3358995)))) (node (node (node (node (lf 2483200005) (lf 3359011) (lf 2483200005) (lf 2483200005)) (lf 29140078338053) (lf 96114251522628260181950494) (lf 15638257893)) (node (node (lf 1812127763) (lf 3277151) (lf 1812127763) (lf 1812127763)) (lf 102816082649251) (lf 663621) (lf 69826572574767)) (node (node (lf 819742003801809042) (lf 1572928) (lf 819742003801809042) (lf 819742003801809042)) (lf 16174686383) (lf 52232641372183) (lf 2056371)) (node (lf 14966595743) (lf 1107989974220161190) (lf 1144036915530088606) (lf 9445881521099733975230))) (node (node (node (lf 1677860873) (lf 3244337) (lf 1677860873) (lf 1677860873)) (lf 15369412773) (lf 140200551833759) (lf 15772442795)) (node (node (lf 46731190509587) (lf 3457383) (lf 46731190509587) (lf 46731190509587)) (lf 11068532857727317475340) (lf 1712333) (lf 1080995317913796782)) (node (lf 87971199107208) (lf 3557187619) (lf 696345) (lf 16577781943)) (node (lf 53328528777241) (lf 105015911211163) (lf 15772459235) (lf 1157563658807279808))) (node (node (node (lf 95118293049477) (lf 3440955) (lf 95118293049477) (lf 95118293049477)) (lf 15503581351) (lf 106115691421857) (lf 68726792429645)) (node (node (lf 117108525670547) (lf 3391859) (lf 117108525670547) (lf 117108525670547)) (lf 3288719399) (lf 123709085556881) (lf 132507192107217)) (node (lf 981886983952629915) (lf 1482805) (lf 16980336797) (lf 17114816747)) (node (lf 123705863938201) (lf 139100906021021) (lf 130307497435301) (lf 3547567))) (node (node (node (lf 5436088337) (lf 3342667) (lf 5436088337) (lf 5436088337)) (lf 1044931881714614408) (lf 6778691653) (lf 132507057627309)) (node (node (lf 30238247673875) (lf 3408255) (lf 30238247673875) (lf 30238247673875)) (lf 16040583343) (lf 14698602707) (lf 974947)) (node (lf 12684861581) (lf 1499191) (lf 69825498701911) (lf 14093884496544902529118)) (node (lf 6644097059) (lf 35738356244535) (lf 131407143526567) (lf 3227927)))) (node (node (node (node (lf 11074084997) (lf 3309861) (lf 11074084997) (lf 11074084997)) (lf 10773132750418740527108) (lf 140200686117051) (lf 1925227)) (node (node (lf 10403094675) (lf 3490145) (lf 10403094675) (lf 10403094675)) (lf 837765199746654370) (lf 876635) (lf 13503584177088541573166)) (node (node (lf 1253401) (lf 1835104) (lf 1253401) (lf 1253401)) (lf 16174686381) (lf 999917328870719638) (lf 1126035161941164210)) (node (lf 12819095703) (lf 9076653868811560468630) (lf 15101321377) (lf 141304359002353))) (node (node (node (lf 10268844169) (lf 3473717) (lf 10268844169) (lf 10268844169)) (lf 125905692565637) (lf 9371810785588751483038) (lf 62129722712165)) (node (node (lf 46731190542357) (lf 3211631) (lf 46731190542357) (lf 46731190542357)) (lf 130304812916909) (lf 13758931085) (lf 1974385)) (node (lf 32437539397651) (lf 3691405331) (lf 6107586587) (lf 8389615723)) (node (lf 35736342700049) (lf 9224227824150619963546) (lf 15772442787) (lf 3252619))) (node (node (node (lf 918828892453707908) (lf 3375425) (lf 918828892453707908) (lf 918828892453707908)) (lf 1035927981531652258) (lf 141300197728433) (lf 110016382146554406048989228)) (node (node (lf 117108525703317) (lf 3449251) (lf 117108525703317) (lf 117108525703317)) (lf 7449468971) (lf 123159329734800) (lf 132507057856721)) (node (lf 15944730714125) (lf 11363446580124630417428) (lf 16980385997) (lf 16846119099)) (node (lf 123705863905425) (lf 106115557073053) (lf 1044961022799544484) (lf 3195149))) (node (node (node (lf 10805715085) (lf 3227987) (lf 10805715085) (lf 10805715085)) (lf 1400875) (lf 55531042021381) (lf 139104127393965)) (node (node (lf 47832446984211) (lf 105563317338136) (lf 47832446984211) (lf 47832446984211)) (lf 62125695688749) (lf 1744981) (lf 1007699)) (node (lf 2214846487) (lf 93696104730989123407855654) (lf 12913153249393756520478) (lf 14093884494345342271550)) (node (lf 12013838499) (lf 35738356211759) (lf 9076870068535266394310) (lf 3195163))))) (node (node (node (node (node (lf 1204357) (lf 3391773) (lf 1204357) (lf 1204357)) (lf 12013887651) (lf 34638576148527) (lf 9076870067985174806694)) (node (node (lf 14027071633) (lf 3473749) (lf 14027071633) (lf 14027071633)) (lf 10994736874783114616866) (lf 1630279) (lf 9298226494919463764140)) (node (node (lf 118207768879251) (lf 131952938975276) (lf 118207768879251) (lf 118207768879251)) (lf 62126769446929) (lf 14295802005) (lf 13651140118577370775602)) (node (lf 6375596059) (lf 105015642841255) (lf 123710025162911) (lf 141304358887615))) (node (node (node (lf 11074183301) (lf 3326247) (lf 11074183301) (lf 11074183301)) (lf 99517413499043) (lf 140200686117023) (lf 16040960235)) (node (node (lf 12013756563) (lf 3391845) (lf 12013756563) (lf 12013756563)) (lf 1417261) (lf 15705260236) (lf 140203907735783)) (node (node (lf 84122774184073) (lf 2080894) (lf 84122774184073) (lf 84122774184073)) (lf 16174817457) (lf 712789) (lf 7986798679)) (node (lf 18144022470681) (lf 1405158271937314840) (lf 1859683) (lf 141304358772929))) (node (node (node (lf 42334217805837) (lf 3424567) (lf 42334217805837) (lf 42334217805837)) (lf 56628540203047) (lf 35738356162593) (lf 68726792478765)) (node (node (lf 46732801187861) (lf 3342703) (lf 46732801187861) (lf 46732801187861)) (lf 8707709976289488486564) (lf 6510223437) (lf 13577312605488510992464)) (node (lf 87421711769747) (lf 12148170899) (lf 1794203) (lf 8523833403)) (node (lf 88521357631641) (lf 106115557187741) (lf 59930162274341) (lf 3350935))) (node (node (node (lf 1433759) (lf 3522881) (lf 1433759) (lf 1433759)) (lf 15637815463) (lf 1153027620231151776) (lf 130307900350637)) (node (node (lf 117108525670533) (lf 3416479) (lf 117108525670533) (lf 117108525670533)) (lf 12819243183) (lf 5704933395) (lf 9445818464107210014928)) (node (lf 1279039888305586188) (lf 99517816152213) (lf 16980287645) (lf 208915598884972)) (node (lf 8265006124671624773776) (lf 139100905971869) (lf 108203214782563847118798918) (lf 3293455)))) (node (node (node (node (lf 1089541) (lf 3178785) (lf 1089541) (lf 1089541)) (lf 29140078338083) (lf 69823216705567) (lf 7584161895)) (node (node (lf 1543675923) (lf 3359067) (lf 1543675923) (lf 1543675923)) (lf 102815948431523) (lf 15436792007) (lf 69826572574827)) (node (node (lf 100615985488019) (lf 1474612) (lf 100615985488019) (lf 100615985488019)) (lf 106114751783085) (lf 6376054855) (lf 2023603)) (node (lf 10805829787) (lf 135802505322647) (lf 140202699579551) (lf 140203773386943))) (node (node (node (lf 1122313) (lf 3457325) (lf 1122313) (lf 1122313)) (lf 11611185285) (lf 140200551866543) (lf 16040943843)) (node (node (lf 29138736029715) (lf 3359079) (lf 29138736029715) (lf 29138736029715)) (lf 59926403964941) (lf 7315496973) (lf 131407411994799)) (node (lf 720660063086346376) (lf 1466419) (lf 712729) (lf 17114783959)) (node (lf 53330676293663) (lf 11585104749883086422042) (lf 6913024035) (lf 141303419248833))) (node (node (node (lf 95117487743109) (lf 3277113) (lf 95117487743109) (lf 95117487743109)) (lf 12282290339) (lf 1441187619047604256) (lf 68727060930637)) (node (node (lf 99516071190675) (lf 3457393) (lf 99516071190675) (lf 99516071190675)) (lf 8707709976289488437388) (lf 7583965201) (lf 13577312604388730732592)) (node (lf 102815008776339) (lf 12550824099) (lf 15101288605) (lf 16980599019)) (node (lf 123708011454623) (lf 139100906021045) (lf 13134568224772871192612) (lf 3490053))) (node (node (node (lf 3288473613) (lf 3244363) (lf 3288473613) (lf 3288473613)) (lf 15637815433) (lf 1613893) (lf 132507057823917)) (node (node (lf 7822122132367603810436) (lf 3539325) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452267) (lf 14430150867) (lf 9445818464106941382832)) (node (lf 12684894365) (lf 99517749035156) (lf 1135026967093543068) (lf 16980484285)) (node (lf 2885984291) (lf 9298010295745849426076) (lf 131407277777095) (lf 3178773)))) (node (node (node (node (lf 4630814725) (lf 3178789) (lf 4630814725) (lf 4630814725)) (lf 55528894341157) (lf 106115691405495) (lf 16175145191)) (node (node (lf 5570256915) (lf 3318163) (lf 5570256915) (lf 5570256915)) (lf 129204361715875) (lf 860229) (lf 69826438324327)) (node (node (lf 963857191877664914) (lf 117661971955796) (lf 963857191877664914) (lf 963857191877664914)) (lf 132504104607919) (lf 103367511432038389123694614) (lf 1859795)) (node (lf 10671579287) (lf 1107989974220161174) (lf 1843297) (lf 9445881521099197104318))) (node (node (node (lf 1188963496839159812) (lf 3375413) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 15369281669) (lf 7084410014100092207262) (lf 16846250155)) (node (node (lf 46732801122323) (lf 3539303) (lf 46732801122323) (lf 46732801122323)) (lf 11068532859376786243596) (lf 15906513101) (lf 1144046262788374702)) (node (lf 87971199090824) (lf 3557187603) (lf 794649) (lf 16577650871)) (node (lf 35736342732817) (lf 7010609527555859234970) (lf 15369789603) (lf 3162371))) (node (node (node (lf 112711552966797) (lf 3522875) (lf 112711552966797) (lf 112711552966797)) (lf 15503646887) (lf 141300197744829) (lf 68726792429613)) (node (node (lf 117110136283283) (lf 3424627) (lf 117110136283283) (lf 117110136283283)) (lf 7449485359) (lf 132505178579089) (lf 132507192107185)) (node (lf 1286173) (lf 31339638464533) (lf 15101239501) (lf 17114816731)) (node (lf 106113677893777) (lf 106115557138605) (lf 1062977070778040516) (lf 3383707))) (node (node (node (lf 5436219409) (lf 3440973) (lf 5436219409) (lf 5436219409)) (lf 127554490237064) (lf 6778560517) (lf 139104127590605)) (node (node (lf 30238650343447) (lf 3441023) (lf 30238650343447) (lf 30238650343447)) (lf 8781505959783715651750) (lf 14430134419) (lf 974931)) (node (lf 6936696433977169445004) (lf 34638441930791) (lf 69825498701855) (lf 14093884496544902529086)) (node (lf 87650737709102135901454371) (lf 35738356244527) (lf 127008828350631) (lf 3277079)))) (node (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (lf 10773348923200854310916) (lf 106115691372719) (lf 7315742763)) (node (node (lf 12013707411) (lf 3514795) (lf 12013707411) (lf 12013707411)) (lf 1053937981860438178) (lf 181426532859980) (lf 13503584176538450182190)) (node (node (lf 18143619768341) (lf 1867876) (lf 18143619768341) (lf 18143619768341)) (lf 106114751766673) (lf 1108007568553951382) (lf 2023543)) (node (lf 14966579351) (lf 35737953558581) (lf 17248821457) (lf 141304359002337))) (node (node (node (lf 83572548509828) (lf 3506485) (lf 83572548509828) (lf 83572548509828)) (lf 125906229436549) (lf 9371810785588483047582) (lf 68727060930667)) (node (node (lf 29138736029701) (lf 3244399) (lf 29138736029701) (lf 29138736029701)) (lf 130304812884133) (lf 1941709) (lf 62129856946225)) (node (lf 50031738724379) (lf 3959840803) (lf 12765696389844703002650) (lf 8389615707)) (node (lf 53330676293657) (lf 9224218816401005428890) (lf 1053968771944571042) (lf 3260675))) (node (node (node (lf 385055) (lf 3408193) (lf 385055) (lf 385055)) (lf 11879637157) (lf 141300197728417) (lf 132507057873125)) (node (node (lf 99516071190661) (lf 3187075) (lf 99516071190661) (lf 99516071190661)) (lf 7449468967) (lf 131955422757008) (lf 132507057856689)) (node (lf 10477894764999764770828) (lf 1387137825643986964) (lf 15101173917) (lf 2072701)) (node (lf 123708011454617) (lf 139101174472877) (lf 1062975421309026468) (lf 3162383))) (node (node (node (lf 10805715081) (lf 3277139) (lf 10805715081) (lf 10805715081)) (lf 32438747504683) (lf 125908377247941) (lf 9298240007368016167116)) (node (node (lf 10256632915856673923090) (lf 1245208) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 62126769446959) (lf 1531270608053633044) (lf 1007667)) (node (lf 4228128799) (lf 93696104730989123407855638) (lf 12913288357382577635358) (lf 115457101795695841518534718)) (node (lf 15235063971) (lf 35738356211743) (lf 9076870068535266394278) (lf 3244315))))) (node (node (node (node (node (lf 1335429) (lf 3440925) (lf 1335429) (lf 1335429)) (lf 15235113123) (lf 34638576148511) (lf 1908841)) (node (node (lf 14027202705) (lf 3490133) (lf 14027202705) (lf 14027202705)) (lf 96218878664867) (lf 6912925767) (lf 9298240007367613317292)) (node (node (lf 100615985504407) (lf 1409068) (lf 100615985504407) (lf 100615985504407)) (lf 11215908654132681342992) (lf 117112082825364) (lf 2056439)) (node (lf 4228112407) (lf 100617327796375) (lf 140202833862815) (lf 141304358756543))) (node (node (node (lf 13221666949) (lf 3195179) (lf 13221666949) (lf 13221666949)) (lf 125905692565667) (lf 105015911309487) (lf 15906726115)) (node (node (lf 7748434236364146507923) (lf 3424613) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26941055131685) (lf 1679437) (lf 132507192058031)) (node (lf 88520954929289) (lf 16174686353) (lf 5839167513) (lf 7986798647)) (node (lf 35736342749213) (lf 1531963) (lf 6913040483) (lf 141304224686305))) (node (node (node (lf 9887797112474236461060) (lf 3473719) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1324087980348203042) (lf 11806208975238511067168) (lf 68727060930661)) (node (node (lf 46732801122309) (lf 3375473) (lf 46732801122309) (lf 46732801122309)) (lf 8707655931444491223180) (lf 7583965261) (lf 13577312605488510992432)) (node (lf 102815008792731) (lf 12550856883) (lf 14967070875) (lf 8255266875)) (node (lf 106113677910173) (lf 139101174472891) (lf 13134568226422340206660) (lf 3416479))) (node (node (node (lf 11678236816) (lf 3547567) (lf 11678236816) (lf 11678236816)) (lf 15637733513) (lf 9445602264933595480224) (lf 139104127639725)) (node (node (lf 117110136348821) (lf 3441021) (lf 117110136348821) (lf 117110136348821)) (lf 16040468655) (lf 6107619411) (lf 9445818464107210014896)) (node (lf 88521223397517) (lf 103915996881045) (lf 16980222109) (lf 208915598884972)) (node (lf 8265006124671490523280) (lf 139100905906333) (lf 108203214782563847118798886) (lf 3326223)))) (node (node (node (node (lf 1409392645) (lf 3244321) (lf 1409392645) (lf 1409392645)) (lf 55528357404707) (lf 69823216672815) (lf 7584161893)) (node (node (lf 1812111379) (lf 3211615) (lf 1812111379) (lf 1812111379)) (lf 129204227498147) (lf 581701) (lf 69826572574823)) (node (node (lf 118209782145171) (lf 1490998) (lf 118209782145171) (lf 118209782145171)) (lf 132503030849709) (lf 6376054807) (lf 2056419)) (node (lf 10805829783) (lf 135801968320663) (lf 1008928926708973726) (lf 9445881521099734106334))) (node (node (node (lf 1140924421) (lf 3522861) (lf 1140924421) (lf 1140924421)) (lf 15369347237) (lf 140200551866527) (lf 16846282987)) (node (node (lf 46730922074131) (lf 3408231) (lf 46730922074131) (lf 46730922074131)) (lf 59926672416805) (lf 12249124497688531337228) (lf 140203773485231)) (node (lf 87971199107220) (lf 3691421747) (lf 794709) (lf 17114783927)) (node (lf 18143888220177) (lf 94905178124557991190806554) (lf 13060772241828668530722) (lf 1157564759124345056))) (node (node (node (lf 95118293082253) (lf 3359035) (lf 95118293082253) (lf 95118293082253)) (lf 15503515811) (lf 1441187618644951072) (lf 68727060930605)) (node (node (lf 117108257235091) (lf 3482023) (lf 117108257235091) (lf 117108257235091)) (lf 1433647) (lf 62128917192721) (lf 132507192107241)) (node (lf 120409073868947) (lf 12550824083) (lf 16980336853) (lf 16980599003)) (node (lf 88521223381137) (lf 103916399599773) (lf 13134568226422339960868) (lf 3514795))) (node (node (node (lf 3288473609) (lf 3260747) (lf 3288473609) (lf 3288473609)) (lf 96768164659336) (lf 5704884293) (lf 139104396091597)) (node (node (lf 7822230220957683957892) (lf 3359103) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226791) (lf 14698586323) (lf 9445818463007429755056)) (node (lf 10537312397) (lf 846776247694688404) (lf 1826911) (lf 1153060609606910140)) (node (lf 6644080675) (lf 9298023808193998979228) (lf 128108608413863) (lf 3227925)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3195173) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528357404677) (lf 106115691405487) (lf 16175145189)) (node (node (lf 82814444134824463330082835) (lf 3342687) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 129205167055019) (lf 12101532530699875680264) (lf 69826438291503)) (node (node (lf 963870386419859607) (lf 1736788) (lf 963870386419859607) (lf 963870386419859607)) (lf 12953460909) (lf 122609976533143) (lf 1859763)) (node (lf 12819095707) (lf 1107986125593821334) (lf 1585320401457250336) (lf 9445881518900173848766))) (node (node (node (lf 9731907717) (lf 3391797) (lf 9731907717) (lf 9731907717)) (lf 99517413499013) (lf 9371810785588751548590) (lf 9224444023324234498218)) (node (node (lf 15944596496389) (lf 3539307) (lf 15944596496389) (lf 15944596496389)) (lf 97318390292645) (lf 1679557) (lf 1144046262788341934)) (node (lf 1269787) (lf 3959873587) (lf 6376087635) (lf 2056315)) (node (lf 53328528777233) (lf 9224227824150620029098) (lf 15772475619) (lf 3195139))) (node (node (node (lf 918820095555379332) (lf 3277119) (lf 918820095555379332) (lf 918820095555379332)) (lf 127005875298467) (lf 141300197744817) (lf 59930162339885)) (node (node (lf 86321931657349) (lf 3539315) (lf 86321931657349) (lf 86321931657349)) (lf 3154468903) (lf 132506252353681) (lf 132507192074417)) (node (lf 18143888236565) (lf 1387139475112869924) (lf 16980386005) (lf 17114816699)) (node (lf 123708011454621) (lf 106115557138589) (lf 1062977070778040484) (lf 3227913))) (node (node (node (lf 82209907429036952849055752) (lf 3457357) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 127555161342088) (lf 55531042086981) (lf 139104127590573)) (node (node (lf 47832447000599) (lf 3473791) (lf 47832447000599) (lf 47832447000599)) (lf 1450033) (lf 14698569875) (lf 974899)) (node (lf 1302559) (lf 65425170178103) (lf 69825364451415) (lf 14093884496544902398014)) (node (lf 11208532131) (lf 35738356244511) (lf 135805726941351) (lf 3408153)))) (node (node (node (node (lf 10000375941) (lf 3227943) (lf 10000375941) (lf 10000375941)) (lf 11611185315) (lf 106115691372703) (lf 7449960547)) (node (node (lf 10403111059) (lf 3539297) (lf 10403111059) (lf 10403111059)) (lf 1053944579064430763) (lf 1794253) (lf 132507192090855)) (node (node (lf 2214797321) (lf 1884262) (lf 2214797321) (lf 2214797321)) (lf 132504104607917) (lf 1108003719927611542) (lf 8523800679)) (node (lf 14966841503) (lf 31339772813337) (lf 15101206689) (lf 141304359002305))) (node (node (node (lf 1155085) (lf 3522869) (lf 1155085) (lf 1155085)) (lf 8412526040113556504708) (lf 9371806279240076607646) (lf 62129722712109)) (node (node (lf 46732801155093) (lf 3260783) (lf 46732801155093) (lf 46732801155093)) (lf 130303739076749) (lf 1679501) (lf 62129856913457)) (node (lf 32437673615379) (lf 12282405043) (lf 1827035) (lf 8389615675)) (node (lf 53330676293649) (lf 9224227823600260169882) (lf 1876069) (lf 3285391))) (node (node (node (lf 148437157003280) (lf 3440961) (lf 148437157003280) (lf 148437157003280)) (lf 11208532105) (lf 141300197630113) (lf 139104396091627)) (node (node (lf 117108257235077) (lf 3219847) (lf 117108257235077) (lf 117108257235077)) (lf 7449600047) (lf 1728595) (lf 141303419347121)) (node (lf 1279039888305635348) (lf 1387139475112755220) (lf 16980385949) (lf 208915598884972)) (node (lf 123708011454609) (lf 139101174472861) (lf 1062977070777794724) (lf 3211535))) (node (node (node (lf 11879456905) (lf 3342675) (lf 11879456905) (lf 11879456905)) (lf 32438613270563) (lf 125908377182341) (lf 9298240007368016167084)) (node (node (lf 10256777031044749778962) (lf 1277980) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 35737416605713) (lf 14295916741) (lf 811091)) (node (lf 6375612447) (lf 93696104703966975552176150) (lf 123710025195735) (lf 141304358985967)) (node (lf 11476983971) (lf 69823350956087) (lf 8781695141208057757862) (lf 3277083))))))
set_option maxRecDepth 524288 in
private def p2488235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa571c2550bfa1e141c947d791b21f5a570c72b0d4a17ea56fc32f01722b6a56ec31708c504a603e8019025200f2439c87309392b6e1ac8837906e048256cc34107920dba4f3c397072a0bbc4f34ad78722097c1b64ad586da2b4e38c850695a3007401e4acf8e0e0e4a566c6fd0e021d9c565c8a90b912b261978356958f03d4079895a958b0e8c1af4aad88e62ab2561c761158326b436649f981ee1ca41be49b5890e17a249cc24d13690c3618e830d00cd0c1e183893900bd22a64fc88a89083191c3b047df8fbe017a3eac8410faa216c2254abf92ae0d7255ec0e706d52aee08280a695730b8414f4ab784660da255ac6110bad2ace087839695631d2c492486d90da1272557c1b108952ab62d385c69557042c28f4aa988e6183c2e74aa78602113a552c1bd08952a8e11785d69543184c2eb4a9f82160e5254ec03b02652a6e19286ee9533049c1374a97849a0e4a437c47d0bb91efe24e87bf10dd2a5602a82cc92bf0ba40ff82a28ff316cc4a647cb92be1fe23e4c83910761f243e588e711522a1a539c5b10c2629ca549ca7f046a09d42eb85db09720074240498d83962632548c10b072d2a3e180864f151528be39f84090e4628bc3b04a8d8c2609c2545c73f07e61d84544c96f0891140e2818480950f172437c876093531bf437b89a8911723c4445409b813615140a84a8583b2271e191846890af0f044e3441380be104c3f188c110ad2a0e0c9808300cd1fb600180c90f6a23743f64a8188fa129253fc23508fe176a53ec5850212147253dc69f0b6e17ea53cc57f09e6146253bc10700cd29d61ff84489327264c4274a738446175a477c8ef11e220d2538c31300cd29be06f850694db1c3c3c84a098e962822535c329062a019a534c08305ce019a533c33106ad29961828a63899e1b32530c7390ec1297e198835d0ef725dc3b041e791b6239a0f1c1e300c2079a3bcc77b0de21de24ffc7450751221e4ab83569107236c44147cf907220f43e487cf11ce221c4ff4a5d862e291252dc72308120df252cc6fd0ec5295e5258067028e10a41dc4a4b8512292a52ac32504f1294e177827694a31a3c3624a4f8e6a0e52435c86b0939293619b83f30755292e21383b690131f3c4044a49885a10bc0334a478b061cb43c94a45843e09ba521c7d5109e0eaa520c28d07791f163e2887293df105c4f74a3f8ae61dda51ec18d07720ef450fc191143d28ee1858066947310ac1ca4a3784a2109c1c84a3581a20daa519c74d0e9e1292518c5390b2d28be3bb8a2d934e2382515c423084a019a514c27703ee09e2513c25100cd289614682c49447036c47f4a21869e0d340054a1f85d6019a50ec5b10ba9286e33b85d694330894505480591ca201250bc9c906bd285633485d694270c6c33886ee942308ac18d8278941f1cbc2198394941b095413a4a0b87c60da2504c6a50f21111e1f98446940f1d5c1df4a058e72280e32a876094031cfc3b149ff89fa1bec3b149fd8e12175a4fdc7070771279615a89e50ec127e646788e893ef09341a4839693eb1084397879093e7255c2e549f18496019a4f7c41900cd202e128880b083a27b6386839893d709341a4839093d30b944f3c19100cd202e20e83908fa71f4c40549e591d220b6467882c93c70c4403349e19192229647288a493bf09e413b81f7047d277611083688f8f22943e388c90d99276e1a1836893b3160c4ebc72d0a3927563f887fb91be1fea4e9c0d5138527461ec836a939f0d14066836a939b0c5c115826e939719dc3b749c9927e2172413c8df104d240e1158902938f0d041b449c58392019a4e1c4f1014d229e46d88a693830c9437349bf83ba246a2f1c5e30ee920864608820935326a422449bd833205424ddc4090eed26e602f849d0fbe26de46f886a936b0e4c1cb819b022926ce2368506936325bc227496792ce112244dc89d113526be276851e935b238c46448c7934e231a4d5c34501aa0daa4d4c775132f265c47748b191b622c2424c7d31091269e47888ee934b0da41b580d51269268e278871a934316c430985fc933f0d144cec3430015266e0ca809f02252666276851c91eb23d4422c8db1089265e478885a907f1f4c41f499589da146241bc83711ca1fda468c7050ec623444c9c8f111c1264600585b5131f176c2eb84b9090126360ed806693171f5426f898991a21c124c3c325039211a24c2c0e706dd1f9e02f87c50fcd260e10a8356930307fc12d497f839a077c033497d864a09c24bdc66d0472175a4bcc3310ece0d644bbc94511cd25d63e7888692e70cc41ac4971889625be42e88e391ca238a4b6c23306d925ae27b871a92d3228c456c8f11159259e1bd896590b6258e478884092c307f42de495f91b6217a4aec16502be010c09d813912b7000c02f87b711be1f7a3ddc0030f731eec3dc49598b92255e41d8955919e22a24a9c32f06b121963e9886492a3153c2b084a4929f03c41be494d8a96156c252494b80c2018c21a4949800612743dc88d910d9251e1ec876e928b1f2441c49438e7e1d824a0c4d7064e1bb23e1c0030f8a1f0a49fc8e5106d24f618d86e69277017c18489398fba2374418493784560da249ac221126708c400549318c2a095413b492f848a1a442f3492d9222241c49083f312570c0422449298442002a493c39d1219) (q (ReplayFast.packedGroup 6 0x1d4c3c74bd190da16ac3dd4bb390ce103c5d989b8977b209c3ef48b986d20dc41a283431779196e2048774893b196c24e88b8979f1a343ba4bcd868a002a5e5c4f30e352f260dd87cc978f16d42ee4bc5880e0df25d8c63b176219244334bc38e5e0cfc2108392978315bc3bb4bbf87e21e42207c411081e1f7a5dec0e300152eee0dc844a97730cfc1b54bb783560fdc225417d82fa05fc3bb4ba58e8a15d45d24bb58e8a102c5d9c6930ee92ec631d85cf08ee219a5d7c6890bf92eb611b837090431d1439183f3066e112c42d8963109e269c52d837b13fe0eac5d587770eea03cc07a82dd03e214e40a0824910421ffa5d5c3f917112ea65c183f108c12e9e347871f0ee518ee31d85a90b912e96206877697471c8448c4ba1918e1b1a5cfc9c906ad2abe1fc8aae973725cc1fc8b9a973b25cc0de8b9b9392112a5ccc87110752e5e20084030f992e5645585ca972718943594b9187260e5c0cd8b8f813204525c6c9e10d8d2e2e3a28a3e97131d145c14b87867e0da25c2c4730b95265e3a283f90892265c5c14a3f8e4228fa5c1c71f0d1e1dd25c0c5a70bd12dfe0788378875f017c3f188290ffe0a140a083ae96fb15c42ba89b883eb09fc2d681f4812f1394079809696f7241433784a496f314e40a040d181c603440054b77817e0d625bac64b15512d7e310805f11861a6251ac34514692ce628e84f309492c063108ae5800620a414249d5812605044ea80fe9577269c3ba467b8cf612924adc27d12b5297e18086cc80ef0104265807694af1c8c1bd4a078372057a4fdc195013e0462478c2fd0c7a26e2472c4d70f421bba46fc6ab0b6e18da46ec347051a087c12682090e120e5c1c98107084e019c01d831904dd236e067810310fe04ac51b88d98076019a46bc28d16be129246ac32f10f20d64469c93f10850ece1e183b308ae0b22467c51b0a3a1cc424548cd8b661c6a460c3470856281a45fc0cf157522de19983350f7522ce1338392914300dc044489d8e1a27ea44ac5710ae621cc3df87e50f8616ac4c4488d869e270a43fc34f09e204040a680a6829f15143ad814f10fb0d341de487b8e22141a43cc32f06f9180e197837a829f1d6c005814f069e0ef22ffc5ff0e12180a0a7c14f0015205657287bb102a21b4329821c90ef0f3c52b48598e7e297a281c0270a05209642c8824893b225424e405f912a017a001c8950005200644a88008f7b23043de486b918222fa275c8d909d5212e46c884a903f236440f481991b220623f9c8d90fe51fbe46c87ee90cf237c43547b791be1eda3edc8df0fb51f4646e87d0802f219c00b482f90ce20ba409c8db102521a646d88688fd723943f5485191ca21423eec89d0fb901de44e80768f8322743e047e1919e1f8243ac8cf119921c646788b28a7b23c429e41f591e207d204bc8f1012d1c1646b87049027235438247eb91a61c12311c8b70c4516be45085ae8a7b223429e44eb90f613aa3f4c87f09d51f9643e84ea895f21d425747e190ee12ba3eec879095d1276438849c83eb204c0fa40978fd6025a03bc7e900ed017e3f2805e8fa31f7402f47cd8fc2017a00bc7d1002d1f063e6801680071f0400147bd8f7a000a56fc39f15bd295e1a38a56888f0e74223492f8e4e24ba579c72b1601176630985d894970d1c5254a37868e28da52dc33714b528661a18a1893030ba44c0416985da2bca04dc169013520ae142857b167220aa5b9c4210f4611a25b8c68f0b4e179a3f1c7e300bd26de12982f4911f15ec24e89b7111d1ede3db800291df23bc4b94b6f806e09ba5b6c03b14b92dae14782c490ab219c42a484f91e2213a4f4c08313d128ee18c8a3a96d316d41044b678e1e17f25b2c7010b912d8e08783948f6b000c10e87b511ba20524c4c8f113110c3e190830f00cd2d8614683b696bf1d641db4b5d851e08225adc31900cd1ee606384398282000c3dc87fc886f10e4032843696b3147438a85fc8f8b12743e2882a96af00e409944bf80761e5c09a84bf003e016a5aac56f0a312d4e39a811107292d463898792969f12f425f82c896132c243c98251169b1c4c1c94b4b8b061e625a4c10b0a3520e61a383cf0eb20a441db41e783ce20e25a3c6a10f212d1625984bd0dd52d0e1018b4184021c6a59fc03b02552cf630b86ee967715e42bb89b8901b203402f4b3990b2225a406c7dd11ba203259bc73113412cd6336822f0bbd2cce355879095ff031457f45218212161428dc51b0e161482536c7390ec5205e46f88168fc723043f143bb8d4a29b457043b587761c4c1da41e783ce2802598c5430a8a0ee2597c04f02e92cb633986ea965705542b64b298cc21baa593c101025d2c96082851c8bb308bc2d885d896470a041d44b21803a176a58fc3950726041c5134b1d84a20e4a58dc73915ed2c66078812a962f1a243ba4b158336019a589c5410a7e1462588c41f083a019a587cacd161b1f241ab4b0b8646278a584c72f0f2a1e4c389862f072609543594b07886210cc0334797807602223cac7970e0e1e52582c03b02692c0e26486cc9603094c35885fc95ff2bdc1ac4afd81e2147257dc5b115c12be6192846895ef20e40f3876295eb03c42b7851c95e718c414e4af1846a175a577c21f051a0b0a576c28d04112bae1c4827695d30cc41ae4ae78e721dda572c8dd0f6a) (ReplayFast.packedGroup 6 0xb325b7c32316dd0396072800a9a4308544834d1f882a0d1c1c94d1d85ee1b3268dc22d16dd346629589189a2f3374138821f0015345623f85dd0b66254260fc613183d344e331876e9a23192c68389e114a1343e5888b5300cd3436657803d04e9342e1a38251084e0e4a684c7190a31341e10a864b19752b761ee8adc9a0b0c8c01bc03704f1340e486839f121d340615d86250d0533fe003801918b2009c13c85db05c616c412d4a2d945a2e2267ec5b9049e17f265bccb711e52e063058b809273002449c4cfb832e10ea5c2c60b0b4e2e1267cc60b0b4e26d267bc47108ea252267ac39703360e4a679c027090130460de84c91821211e393884707052afe3258215157e32ea678c34b022933be10a835c99db1bc43b04c4f989e2ab2675c4f1126a1c641b64ce994fe16cc673c5630aa21292672c50708da313c2e34ce38a0e12dc241432b84e232bc195443184a210c41c94ce184160db266fc64717ce32f266ec271003609da66dc62d0e3524e61a4893899b30c6401b8cd7845a09e254bc349152d335612a839699a7193c5304cd18e3e100434b8774941f04345074ccf846a09e2666c37106d608841188bcc9993182466449dd86862772071c0e31989332e2048b8a9993191c5f54cc787960daa662c23106e131c63238c711979330e47988e30ebd33062048b88997f239c5024cbd8c8e32ea2bac723081e1f7c2ba87769977169c30485c899730f841b84cb791c6281265ac33708120e0a141c86d05061f32659c5810eaa1e4a658c34904ae0e5a55dc2930411222e2f7848a8a2b1ce438f868f14c22fac4708443157503f64d3888b0e721c842bb853d0a2a2b9c0c180fc995f09c403f8274995b0e8c2254ab386962aca59dc2350446002a4f6c7390e42191c3078ba10d1a1a4c3b08c5111c2131c26689a716761dda1c8c9ed072132ae3318675094919be337865f094932a63ad84a4994f0bac177820897971d543968bca994b0f844c24ca38e7619043b04ca18dfe171a64fc10b119d2f462d48bd087330c8c1888b1100ce041c1cc4acb9596281264dc72b1935327610a865506ae1bf43b04bfd8e662ff264dc6b108461e4264cc735153d325e0838132992b04d40c781309927095413b8c91826a04c40c78a70991f160c3968518991b0954399839294131e6c3958a089917084410c88b70f6e02c41ac4c8986ae1c042e54c8784221eea184c2150611321605887b6990307546404c838d3e16dc2fe4a9586362a52640c1c700cd2a8e2d8866d154531fe210872f08ca118c4408a6895f7184457d4c7d8b061e843c74c7b8d4a1cac3c7819f0f2131e641f8c609063210c4b188e310b6112c326c3fb07fa19323e8c73b0c8a1d82326c7d110621d8c3b4873b0e7a19344dc8659061131de0de844e98eb068c2344c738c8e2982638c8a914c131be4708a6098db0cbc39c89f9108631ae471876291e3018c01e464d8c9a23c2423c8470bd123d63ba88f507012e865d08774971b191c5c64c6997061a3c5d04c678e7a1d8a632c64d0ed12b16224844f182e0fec0df89b8906f20dc5624c63958a0d5c05e88b698c31f7c3e687b7116e02b41ac4b6596ca0d5a440c18f03262202560cac10ed1317605481348c7b18f462e4c5f85fa23c44dc8c5d8e761d8262dc6930d1a26e262cc019004a09d262bc01d005209d262ac4c90c1a2942151c22d00a60b34161862b0545314e42e88e30ed13146323860f15852dc63048b70989f22a43b44c4d94c20ffc4b84c4b81c22b525a8c3d5170d22065a883948b8b1c144c4883f110223841ae84fd0b8a1d9a624cb830df2179261ac22b14151f6661a85d4808f1f443ec8046988b1d046224c4788ea22da622c7431371310e23885c6988316dc38d4c3f81be141c00e8130987b1d0c3b94c3b8dfe173261cc2d9082530de37786e505ce1ae261ac029090130ce0dc8596986306e4062844f13920d625edc6890f1d278e6188bdb1622071c4f1846298630754617c32308d530b63a6876e985702fc46a4c29842a0d7a613c989106930961ec8ab698470d0c49c4c21896e177a11dc2270476002a4d6c36d15aa0d141a189ac983f16c43004c1d81e215bc4674a158c2e28524d6c47f00151d963b289ad0d91306e1df83b7078a054260cc81311cd305e1fe8c15835a112a609c1a30269304622686cd181f21d44304c0d8602193c226896f0ec1302e17782f10f2107fe17481fe86b708641ad4b61869a2d82604c34f02920ee2603c723073a031460341ff83fe0a72538c32714e1301e1ff88d4980b0cbc1ff837c971b2e342e34c0384560d041e483688fb70cfc1c9404982be05940c180490fb61f7a53ec56f0b4521c638c870d14f9211e43888469803028408c4bff896e21ea5fecb1107260e5412c8a7697f7139c274894897f31cd408589ae97ef0a641044bf586920d2c0054bf386720cec3db4b2d864213545964bf18b0626525f7c7590f4210ac3978b4697db1c5428349b193621da25f5ca6117d326b43634be792aa23a43b045738e4215cc3b94be58ec226b43624be392ee0d5a5f0c31f07aa11aa5efc5b512f52f7619f836c834b04e40d2815e97b72c442324405880e10143e644f789ee0d1438d4bd9804a002a5ebc3f717ae112a45dc8bb0d312f5e0bc83aa97ab16a42e34bc5866e03d45e24bd38d42))) (q (q (ReplayFast.packedGroup 6 0x380448e4e438a4e245a072c52d1231034e06980e49c831aac2db860498ff1e7c3a58c7e9c7f36f448d49e387be278a5bfc3f116fd38f62a98567094938ee4c186550ef538e633185dc9c6f19ac2524e3592321c9448f4e3384aa33745fa4e3187e21e62717c6390c9e175c716c22f120d38ae33389069c2f046c37886f70e3a2464394890f04aa108468f839307222444389871917ea0d2c70b8e21022a2474032819d0f261e7c4918d830ec223b441f898312e6241c05c831711fe0f6c1514e298ea62332713c58d0a3938963aa8e239502176a710c6130b6229fc5fa871a9c3f08541808dc69c3b37744924e1b89ea1c6a70cc58313ae1e945238421084a044c0508549119a34e270bc7a30d4a27d270ac3df11fd384e2da871a8bbf11f433c85de9c2335fc2a784a49c1f1a9463e4a39868e28e2706c19b086937ce38e891f09161c9448c8d351be5382e6f089169c131d5c1a3871a9c0f2c1c3c987910b1a381635480669c07122c28c4e018de2210263fcc7f13e937fe2d8822f0bb537f61808c769bf71a942fe4df9827a26e26fbc3e7139537d63788c6a9be7160c28c4df18e2a13fc2ee4def8c72175a6a2c5b71a8a0d4438d4ded8c6a08226f5c6f10ec525664ac83569bd3346c0054de796762a326f2c2111029378e29989169bbb14cc391890f0e3e247c12a8dd91246046c39089191baa2acc6ed891d06a61bcc37b89171a6a37846f189131bba23b441f835d19de082c48383171a2e09bc30386151b06339400c855901d5378e6ea89171bc2376449186f707462c6c1ac4de18172377e2ac88fe9bbb1c8448c8723121e1c7c48f82551566248c5308ddb123a360c5028615064a345c4834dd98a6637626edc6131ba5376648b8dd78aae375629a891a9ba716c459d8a931a193746040808704ed373e29f84a49b9b2c6c1ab4dcb8b6e1d646a24dc991ce29826e3c6f7173f2e7c2274dc5922e370e47f8565124537061fc844a9b7f0d1c1cb4dbd8a62245a6ddc81f172d36e60628972953f1cd41a38a9e9b5706fc182844e903708c46d5443381ee10ca10dc0031036086a6dbc34112d936d63478bea9b6700f41374ce18c0a181c2d28ce10b9136c61f88b609b5f193c3b041f983f20ee26bbcd7706bd36b6278800a9b5703741b84da984d204d26d3c103072d36961f98bba9b470f341b54da188da312a6cfc1bf0fcd35b61168d6c9b3b08ac1b84d7b866e35ea5c0c83f14cd123e2478b809b3702341bf4d9985fe26e26cbc0e11359295e1ce832f07fe295a6cac617046625f26c9c3cd06d1364653a896f14c11f1e30784c90f8d221e197839d1a0e085444349678482259a6c7c32f073a0d5a6c6ccf51a16019a6c5c44912de28124e4c9c912a5361e06c837087030e0437b83789953095c1c9488191ce1c0445385c8857f0f3c14682bf11020d346c38147077a12f46544d898e021bcc1bd4af592c6269c6028af50eed290605f88fc91030f3c14682bf043e0b2a15fc00714820f3c02a82bf11012bb61278aec9b0f28ec5774d8585920b0c31c820b0b91360e48e89210c8e248a437c2270cf221ba43ec739147d21de3328d82887b0cbc4fc42bf851a001c52083cf069a015402784a513de29242dd887d0eb2065c43b843d194e0bcc15f86369b0719e42524d818c8e173a6bfc4bd0edd35f6492891b0f4224826bdc40914ad35e649f88e314b329641ac4d77818222da520c3cf02961d6c5108a40896b1bb425a86e69aeb0bac1614d73853221f265fc945197d35c619284609adf0c942334d6d80a60b3216fc77705be1dca14bc759082e0a5c1db4d6b88d611941948a2a948704dc5214b478ea62d1a43ec75910f935a632e85d69acf0a241614d658eb6052c1dc4d638cbe1dba6b0c34306d52c56235846505ca01fc58a4d5f8b06168c0408a2a9abb160c592c4f51649356e32987689ab333d41c9820905d610ea406c80d0381355e1f883f30f261d5c4884aed869a16e410f8aec980b1c8c6024baf84822eba6aac6730cc212926a2c2910cc21a7c31b4c2b8eb218ac1df4bf797da17525d9c723176520861d0882088670e7c61540af8e5e10ca04bc0af012d1a1e2dd8bf68cff19fc250868698bf0c1462f40fd89ce03f2649c6151925313e3058c4e95c71cbc5714c23873a3512551c61115450a8e00382a291af00246114077836e01da440c34d11ad10ce2198880952b19cc54a43bb8e560eea0fac33d03e9025e19d809696d719945b54d1b8632346a680c6d51a012ab63058aac996b1c8c65a44318e5e10c263ec72d18f92aae39a8aaa956b16c455a4bf7869a2fda45fc4f5117d2dee33d8b7a947b018451e4ab38e6a2aca33dc6670cf5237e3a988de90ff033c43f4ca98eb232a25b5c22716d5354e383870905d60bcc31b4d518892113c1fa81bf0f99353e384898e85c709e4171825a9a9b0374118836c9a97325408c4d4985220ef26a3c70d06d935161f988d49a87199c3b747d58faa180a6a0c197013534fe4bb87689a7b018401d8119026534ee2a48d398aaa129269bc4750432172a071ca3513ba038c0054d35922e13b448c4c1b8b4e182c2e44195877e065460d41f9882e0ef40fc829c9a6714d4294852f11fa24645fc89169a631184697c317120d34b629489189a57247c694c2550e66307a693c8f91a4b21544ff4d238cee) (ReplayFast.packedGroup 6 0x243c1ce82a51bee12ac47f4b7f9a42243c393891f0b62244c706874b0dea1ca448c839d0e3a159447f81b90992184c50d89070602371c227820b10c2175c43a863919561b242c48bda8deb2dfc48e8d21121e1ca4489839d1c1a1dc437b86f5123635f43ce87a1124635166c18ce79c0223b4473883f114e0d6405486f30c1e171c2368473122e34d428346f58dea34844878b7f123a244c1ce86f10dee248c6738e3b120d339e2978d21121e1c9c48f85950f66383435289230e5224645bf8913073a0d4c37886f70e3a245c69a8df50ec62174476883f06b202a46718005000e339c3a98d4499cf141c25b8ce7094a23fc3aa858903721e641f8844a97ff0e7437986f7042a192c70f830106ae06b40df81b910762514416895510be0ad42e68e671ca91bd62978bfe89571bd437b81b91862031418282fd06b220f44a2880912ea217c0b284fd089612ac008804897ff38343cd89211a42243c393891f16fe2474489839d0de21bdc48b856511fe06e470f89070ed62ffc48883f30896216c42783a904f6237c4a84bff9cca25425bfc9131c2e248c7068d21121e1c9c48f87291232184c2d8839d0ee21bc437b871d16fe246c6be85831c5e1d844768865107e363c10585d70bb612e45ff891715fe23fc2a68877094a241c3a986ab1c6224aa5ffc6130b622ffc1278d3b0d5617f25bfc9131c2e248c7068d21121e1c9c48f872912320e7437886f70e3a16543d987630d4a238447689a112c620fc1208d8f04162ad4335865d094a1d542c484f30f322dfc4674e179c2e38343cd8921122634844878727123e16c43098a1b120e0c043ce891b073a1bdc48b8c3111fe39b442e893f1cd6363a736c5b10c26286c483879b12421d2c1ce892d12560f4c1f88c090ed629cc578800a9c2f38343cd8921122634844878727123e16c43098a1b120e0c043ce891b073a159447f8e171cd7082c3b585d6943708bc50d4e69825e04d408488d89ccf0fec17e84489ccb0a4446f4e638aa22a0257bc6f10dee2bdc1ab4e61840a237a72cc3d10edd389e34e80038006230a690ce0d0be21c7447e89131a42042c70585f111fa348472c871d02160944713803b0266076c72e891a9cbf073c09580d70196002a72ec48b1a65389e0858e1900ce1c647134e5982163962727c2551c1534862f888fd0de21bdc38e8e3504aa3484727891b1cbe248c72e81070206394c01d81db148a396c48389210c9e1d84476883f18ba0d7272fce4f123617c447e8e351cba041c38e8e530076396c49082550206291448381db1a421bdc09a80a906ba20ec4aa8489183e390448e895116ea245a72ece351cb3095438e8e0a9c9f1c742f888fd1c6a348412a8e59020e040c729803b148a241c72d8e4e9a43095472e839707221c5c5fa8b071526346c690891c9cbb082c12a81070206394c01d8a45195e241c30982151239396e53889309cb338d412a871d072e0e4438b8bf506962c1c72480391a361a944838e4f9c9e248272bc52f122d39562558011008d393e71a871d0912132460f891d0c1e192c7274e5384aa386403387171ca31ac47244a459a360c64522800a9c9f38d4379871d0b92229c46586c50d9a1a2417b83011c9209bc48385b91c9b08b40054e4b810e1b9a33cc5dd0cf219942a484a484af095c3004e1d80ce2c1c5a94e19960e2c7a48ac52f0a5224525f4cbe90ec1383670689250e46243a70bc1b91b8d38362f8871d124a23f438f8721123e246412a810b1c170e5c1c88ddd938e2fd25a6c03904aa0e441cb8e3318b227a40954a938c262a4a4e3c03916ae04c44f4802504dd25fe4718a6c8be30d4c6ee85f10746340c492891308422d3471a8dd50f4a291c38984311a1e25fc4e34df38b121e4a6edcbf516c6002a5a6cddd0be224941d1891306a6340c210811b0e3a09541c987130a6a246c3d28a47169934e612a83930696376a2f8c5f11baa377438e89250f4a34e471a891f0b061c9c48784210f261e5438987530862343c359897f06462dca69ccd391bc533c63d2878f0f2a1d4c3aa8a2b09a612925a6c7a50e3a2464394890f04aa10845a683910726161c6784d398be237546ee89250f4a046c37b871d1c2e155c2c184ed1a72156447f80b906b237cc30a86a5128228ac3ca4df39246360c378877a969b09542108b4d0f2534e669c8e1896cf0c6c48345f18be237546ee892516ce378a6e9ccb309492d9e27d8df28be317c46f145f58e961e743c745f189f6377470e89250236375438e8913121e1ca448c8d350b06155c28c89230bea1a2435285f90be217b44908b67123a360c3078e0111da23a441f88751b1e1b1c10582f704e12d9e6e9800917fd17d670e890f0e52246438e8dd51bba249427d8557124617d44d08b67123a24847058e008beb13ec70e890f0e5234d46ee89251baa24642c189d70aae248c38e85190b2a094c12785ef0bea2ffc48e8e0b1c0224846be8c7d0f2a1d5c7064e0b9baa1bdc476883f1c160d625ffc4fb1a6a24642c189d714fe002c05080990e362f2c3a98bff09492d9e30a8b669c9312243024e458c2a1a942ff4e1d9c3a37647228de29c8f149c48c4e459246039427d8dd50dee382c1ac894511ce391c30a86131c8a2482723c2550e3a391c48e8e0112421a945b3cb6718f9391e2768e211a731d4c3aa8d389c8b)) (q (ReplayFast.packedGroup 6 0xddc4908a6b0c2a12d21bbc56f03462804475889b0992165a06dc8170de2249422c85f111fa0a2c06d89210d4a35ac1bb84231456114401d8e690c2a04cc13c8a29020a2f621bbc9d708d1036e40b86f1124a11642f888fd05160d4c38e83771456036c48d85831aba357c2d1813519e2134c35584a514f215242a685f90bda31640774377902e1bc449284590e3a08041bc84a501b6246c2c184b30b45036e72b86f1124a205c03f892301b62474323837681b7205c378892508b20a2c38e86f7084a117c06d892088bf29ac37940db85161bc449286f7084a2c2c03f828b0de2249437b8a2b102e11642f888fd0e3a11ac06d891708be0414297891b0b06357c2d1813519e2134c0b8856d14f217e46f3445f8be223f43788925102e0a2c37b84590266357c22f40db88b20a2c23585f111fa1bc449288170dee106c2d8807f06a62bcc0998135020a037c06d800b07da089c59985050cf12cce2d8886f08b20a2c23586bb0de2249437b8a2b09b202241608a7295e70a2c37889250dee28ac2f8803b11f9275e535858d0f291bde38e84590de2249440b828b08d217c447e86f7138b042458546f788d216c4099861316162bcc2c686f70e22275a40bc6f1124a11642f888fd05161c7448c8729121e1084234839984aa0e62379c6a50c2212ac37384b5102d0de63aa8df284b312d425242018ea62cca03fc71d06a60a2c2f888fd08b21bcc12c890f0e5201fc48c837908bd01fe48c874b122e34d44a886ab0b6e1e443c7871b083628ac03f81050a2e0d441008e4080ff1d2c64d86f502662d5c097807f019e11ac005876d1cc1096614585f111fa1bcc22c874b19361bd412c46f788d21e4c03f858d00cd096621084690e3a09640838b0a8de72494378c71d051617c447e8723121e1c8448c810b16fe0764588825888b30a2c22c891f0e3e249438e85f111fa1c9c4878e350842042c1ca8bf507222d5c0ec81c9144d11664e2828b0f4a116422fc52f1235116614589c50f3e248c3d189210f4a246c2f888fd0de61bc448b8459123a360c65484ed06ee068c0ec81c908be019c3af88e711d6229c44d82530992183c2cb85c90ade082c54c89d686ef1c7414585f111fa2ffc48784ed123a1bc437b876111c223b4427883f1a4202a406f80cf06b233bc0058377120e093c5768a5d062e345c5b68911024a28ac1d489af0a3a09ec2f6858d136e019a690c4ed026a339e01c8ce2995317c447e828b0e3a2464394890f195207640e48e5299532464394890f122e17c447e828b0e3a108412c810317b62b8e06f8765807204d222cc917051627143cf89230f4624843d2891b0be223f4378871d15c613b43b281a303b2072422c80670d621d8c475889b18fa13242cb856f13ae1e6409187531502141a63ec7550b121e623b2c5f111fa0a2c4e2879f12461e9448d85b10f462484378871d0c262bcc7178a7f1cd21324067800b049e17f46f3868905ee1d925ffc42102160962571cae312312f6e5fa8ca900152b8e4e2828b0e52243c21085b10be223f438e8259020e184c5718b0b1c652dfe12c813315ef00ec5884a0984aa0e424e2c71d051617c447e89250e46243c3908919021609645888459153909661ca839117ea09645ab86f583b227122fac50705cb0074671428b8dea3484487872912321c9c48f85f111fa383438e828b12360b942fa892085cb160c3528c7d09561e5438887570ea614744a584a50212019c1728b448beb17d448e871d1c1a34844878727123e1ca448c828b12360de44918913073a1bdc3238ce68beb1c7470685f111fa34844878727123e1ca448c86f50516246c1bc89230b06244c1ce86f10dee17d435586b1131a168c25984a50a9a152447f8aff122d17d638e8e0d0be223f4690890f0e4e247c39489190dea0a2c48d85830f1e1e5438887570a3a252c084806705de26821bcc5830bea1aac4a6428b9c1a34844878727123e0de449086a512260a2c49186f5073a1bdc504891d15ee37ac476883f1306241c49ec61512792bde38e8e0d1a42243c39489190dea1c9c48f86a50956244c1ce86f10dee18e43b088ed107e260c550cd55120d282638e8e0d1a42243c39489190dea1c9c48f86a50956244c378876311da20fc6c7820b156a237e33588178cba1292255c7550b121e3a1bcc9130516248c690890f073a1aec39486f706f2351448e437992260a2c4918d21121e0e7457b820b0dea1ca448c8727123e383437886f70e3a16c43b188ed10ca20fc6d58e67182e0d643ef84ab06f22a82255c0130b62082c35d839d120e24b4495820d0eae0fc46ab87b70f22162430980b50d56176c540891686f3244c14589231a42243c1ce86f10e5224643b188ed10ca399c60b8dab0fbe205c57b86f7107e0d6400988e112c616fc37a8e0d0e3a0a9443b858909e6355c28e80f1043a07ac1bc428b9c1a1d2c37a8d21121e1ca448c8727123e1c7425589210d4a28243c785890cde395c3a5876f09da25442db88df05161c6c175820507620a6a255c6f51a42243c393891f1226383438e84ab123a2ffc483828b12a2395a2b3ce3d11fd0a2e3a586ab0cce237c73287910f1e0a2c0cf84348957244c690890f0e4e247c1ce86f70b622dfc48b84ab120e0c0461888ff0c26154c6558a1d15e2159c24044ab922638343a586f51a42) (ReplayFast.packedGroup 6 0x3ad648f86070c16183448e89210f4e19a475987f915e2120425084d1186d3ace30b86690ff21752758c48b11fa38fc757ce991d5b1cd40858aab1c1627dc27a800b04a226345ab4eab846e08940054ea98b7235340054ea788e6191c5f38d809d4b08cc6c94ea1836a3a82751c7a70e6e1d1448883cd0ede152c3374ea185fe11325ffce99067e1cd40858bff13ee1bca74fc3e314321bcc1b54d5f84660db449086f30b6a357a6c3c3e11b0d3a763b088e7114e2ab448e4a158ff2285274dc3ff121e0fe448883f11d3623f222cc3910206244446e8e4d08b13a6e54f8e998a4a246274bc103001533263478cc89d2b247c483891d140a19544548c1a95771d94005451592220d1c1c983910e121ccc081810708b2145401c803b00162aec033451584de09d45388607123e241c28a892088b30e4408381031222237451d845900153a4e29d84e50285145632785149d232c7c01d81db02693a3e1e489069d1b1ce442888e313fe0aa43b04baf92c6269c6bd8baf0ee90ebe3108539075d364e1a08d929d17008c2404e8981a223fa741c9071d0623fa71fc771088213ec71f48f585a60b5447a4e878e721bb437786890c72330e66187749d0b19b43774e83857e0342740ccf514e209ba67dc33f06da08c411089351bb6043c27a8ab3014e0bbc67d4e7f920e39f619f8c349cf71a243744d998fa2366273cc4e5131139de3338291058939d62d985d69ce71ccc12a89a09c7f05dc71f88fc9ce31d0c2b887769973036465c4d3f9306195469f4e3993e6363a0bbc1771249178e32a8c4c8a230e7439c83ff12c6269c2f188790a222b9a6c6c7391cd6178e19783ff12c6269c4c485e314ad34861ce84490896399c0388c49834e322a4d6c68f115a269c62449978e8a2eac4cb88f9060a0bf4432883f10aa112c1ac8bd7135905de0bb891a99b30d14066836c92cf08c401c827904ea0bdc4b34cbf8b6638e24d6c0c5101924ce65f89828fd3184c2ed417782ee244a2f7c7c30fd105de72b8d2102ee36342f7890f1266248a4cec233135924ce1ff8919125321f44bf88f28bdf03842768507133a12dc499816d0ad614fc73089290e1a0d041a18d090a3a0fac005810903ca122c68d85ef19b124ce1b889ab13ba24ca6c6c1771cae3484738890d09f6046c48783ff073a248c48c8e5310fa23e441f88491b1a363a738c90d1cae13b46908177121e0ffc197839d12463954735c7391aef23843b14c9581c224a4278867882ef395c0bb8d2d01c213b42b2854f133a35dc73089290e1a0d0c684851d0016049c1188c9504de122c2f782789aef064c2c8467986da08cc33c499d81c204d409780391aee04144ce417782ee243272cc4bd094905de6968e6b073a0ffc72b811b0aca23fc0dc8bbb0faa216c42e8963127e301407884ed0a120e746c7895303d602c406087b70a9e1fc407f81771cb1363652b8c0512a602346c64c8b8fbe1f34645871c9827304c2264c95826a325404181e49c1b0f3c4834d8791fe24341158d8694bf183c32584c914bd2bd61ce8e0c93170cbc4c58af486b7031c1ad4e6f933e0db2736c9dd16eb1bcc6664a3587ca036451a893506e11f1e10a864b06021f1c5ba4e6b9a42243a732c0391a9a09e4137888b1a11398627a8105119d359e1858d669cbb12242ff4c1d983a1dda72cc591119d38d61db8e3507792bd61ff8af49cab258c4d3837d183a2b9a729c1b91be935ae3478d6a96b3210c47988790c061dd407882410d122d62622cc5b188a1dd271dc4e109ca03fa71ac19702a12eb606e8bac9c3f042428d496b869e25aa70bc34f029235242524cc781b20d046634a25844a2892706c0c5139327242254e018e8a2442114c229047a002a684c70d1a1137de06289529b3f06b46cf4df592e229b26f9c0230905368e1a08da288bf0d3c22f407380e62032579c67715e5117e27a845e9bd3014c4cf4dc799c600a42834d8d802607ac3f64d5d867e35dc6ae89289aef00e4070836d044208cc6d68ce2925303841b68d4d125135ae45689a70bce1be45d34d5f8466185c1b680dd131d35661268a970b6a35641d882089abb03346aac103026135161208ba29a43246c72e8d211a5928363098b3b1419348612a873302162acc50489f7138e002a678c0df0015256637e86f912b132c61488ca98b6618da480c3d11201326e08189c28def0cfc0858bff0dee1bca0e2c147038931060f4828497ff1cd40858131025e01f44f34bbd9026214a5d1c21f147609ba5bfc25104dd2db65388278969b1edc40e8246966703741b64b2f8072002a513ca2707212bce3a88e58838b07140ba4a6f82922cbc0334a2b9b1a040c6f443f5909e26241d583ad0b520fd45de828493af02343f649cb87261c5c7244817834e06d43e6471d9aee0d5a37bc73319611bce06680dd00151bc63a8876e8cf30db41188ce28bf327741b58bd906d117c63a68c4084af16e412b456d81aa03a400544d39746249222fc149014d116601c826e86f31c5c12a8a9317e90dde1ee89ca851709545a68bf5072d077623f8a6e80ff17c438e828b11fa116403f8e35123e1c7c3938925121e1084085839507221c4c3c98c0b0b1a036e542806680ff11642f888fd05161c7403f89230de2249406d81d903ba072437a8a2b12361ac464d82010f2a1d5c3aa84a51222)))) (q (q (q (ReplayFast.packedGroup 6 0x1fc46a42e38f4e0b8a1ccc733073110ce3948432984701fc611410d8696043267cc3d11ced1fa62d887e88e4b1c9467c4a2587922892616c3cf185937ce3978e089b7f184c6ff4c05873a30126cec1d9167d21be2da886e90f301fc43c460380fe180a63ec72d18f912ae39684aa94731cbc51c42018e5608026a2c72b1c81095e399825699630f644ee4c4987aa3672525c4bb1be5286e2d88a1a93530ebc74d88fd13e226a471f4901879a24024d4c7510ee23514736890d018a26a44838a4b1456247c35b8c49123a19dc2ad854b19621292515c8dd068e09543998a2b1b7d35161e683d1121a241c06289a992560c0442d885d134e24fc1af8359042a1bf44d4891d17063512723c733123d385e05a833506b136ee0888066935b0c14364c1b5089d0ebe1d789228a271de44d686fd0e860df4289857a875f248429989f10d920ebc39c8e3f0b2a36ec487832f15fe31645364dbb93e21b241d78e3f0b2a29b439c88e111da31644d38b9517061dd448e8d45923e1a247394cb98c2616c42eb46c9875e1dc422087b10d92208629988fc8d930fe448883ff121e0d1c1f889f11c7e2a7c6468919123e130c483882114da1834347873911c223b445689a7107e1b245d34821868e031447f83cf107235946dd46c986b21c0428685e489871a3c39c830119a6193c47088ed11d2269c4328875174e113c364856f0346130c2d143af93e232e46a28ba11512243448388ff04560f8470b8911170e243c19b8821035606ec7358963109e0ebc6bd81f113fd0ebe19b873912c6213c4d38a5b075627fc5738775176a03cc1d74e1793e23514544890d197237e65d08d869bb735941db82911b7535166a28cb89b7715742524d4587fe0fe41f8873913e22434488890f0682351447f83cb191a247c5b88ab71239361e47f83cb120e3a0c6ce4d4583621d8c4768865089e0c046018906997327c471f8595194232e46a24a8986022a246694d4591fa31646618cd3120d330e47f8d87121932e639c89f10ec637d447088ed036a069c4b189a710ca2e0c3ba84490d260c0448f890d11fa241c3e687f3103e2ffc4878cb91222296c6bd83371c7609240f988d0997308ac1e48aed0de60dc2650c3ff121a23f45ff890e95231cd454843398caa0ce40d58c4c96ef0cbc5bb4c49818a2e5444488f917061bf437d87410e860d644a2885f0892112c18282fd034e26e423b84fc972b219441f844908960c1417e8c4896e31a3c323873914c231c466488e1060a0bf445689a716e21dd40f583ff1729091e40f8246867303dc1ff87391b16281447a82ff11c21f344b1881f13f20e0419c824882ff05fc4064bc983562f22648c3a918d707c41244c598e72238447689a710ca1dd4573844908961a4c0bf8305101930b670b875909492e860d88df4932f0cc41fc8996972b36ec12340178086085c0188017172905165598e46821b04340a280a696db302449a4a9380da24ea53ec735152e376a50ac60f1d4d27c629980b290e308cc50a485186da324413742ab88e6169c42888a505560ea2430c2550c2a1ccc62c8bf5072e33d40928e5a886f15140a942e38ab6152c252866f185902ce74d8eb105c623f44f88e3f09f602cc11986130b62263c06e803914fa2a4a059c0b3124639b41e68771088210dc1f18e3f10c2248430a87a710e2088449a8367146a094c353831305ea1b9c32f82a0946b263409a812f0076040403348718c2a3a643988a3506da267c438803916d928d630a8e6d07c60f3406686f306c63aa4127820904e2320c55c4861921e02cc4918e6d079a244419b874507c6241c51a88ff123a183c180864b17421a24430844d034631ac49a8367026a04bc135825f020a3972635c4731cda31ac1b68135192300e44cf48618e8a2e8442d8861109e269c43a83ab0eee1b3409e8185099a131c62d4c6b8152033437983631d52093c104827b13fe214c44188a718d129f6129898d026902ce48780b314fa248262bc313126a09c253ec6150e7214943b1891911c21cc44d38ae70eea15bc3448b25126a33f4379800b0072324413c40b38e721d7448e8353088238fc3b886bb0c8e1ec462b869318d602cc47f81d301b232e41b8890707960c044888c51145e130c53e40b38c1e191c239876311ce3a9c44188a70b8e1bfc2d584fd018602cc10d87bb102e3032635c60f04163a9a634cca109f9315e39c8cc285c73ac474d88fd123e0b8c4f8c927121d0b8e63489f11242185c27d82331abe1c5c1a1899f0bb600e41718c5693e331a471f877109f6122c6358923121e24744908eb51cda3a8c3d383cd07c6244448383370a4a24646a287770ade146c6848e6102123534005893514e20db409181250b4609bc26b89f09a8b11cc2d388f911e6215445289ff05572ab415585ca98d71ce4487891d12423ae4483822b06361d8c4708963134e1ddc2b785251232146c6848e6101e204246018e6506da244400581251a8a32d2634c68f0c1a31a463589231d4a243c51a8e6d122223fc1f1874517120cdc48388f911ee0c04432885510ea1b1c2268ea113fe0eac31f8651034e09f46fc4e019972241a634c60d18d6248c48e8e6d07c6241c180864b18d20f347004c6b8e7231aa75cca050caa3ade47388a7155931ae5c18c6b11e53ac647e8eb10e660954705810b1d31) (ReplayFast.packedGroup 6 0x125c48c8731190614340bd88ff018a13f2286c4df0df6233c2b7857f0b0a1df42528a710d1212d224bc525122d05ee008890d11fa01fc3b8844102ee157c061c9170a1e248402e891d0022243403f80b311fa248c184890f06b601c42e0849680e30cbc1ff873900fe02cc5308d91189a2384473807112c6269c3018c0502f60b4c0614497922e017449188fd0022243428789210612243c39c891f0a4a2464398898b1cd50d6e1978dcc8613247c723886104aa0c2464981271c150c2648f861510c2324c09780390216040c24482570015070634f894c80bb24741ad8923092e243c3b88011121a23f403f89170a1e24842f085a7088205dc2458eb508e6149471c89190a4229c4008890d042a241c108821900fe1dc422088fd02ee245c287892107fe02cc2ca850d106a216c4a98e170892112c06287bb00e2203c419830900ba0702286c67107fe0044486807f0ee2110447e81770f4e258c4d38c0501e2146c2b787790d121664375435b922e125c4878011121a01fc6c684e11232139427184df065e0ffc39c891d0b4e02cc72a860b08e63a7475c88351c7219041ad8de4892f245c47e8011121a178403f8771088205dc171c48b1d5d0abe1af80c50fb9091e123886c85571ce4536823d8662169c03f88e111ce213c45689a71312229c1d4872519a213a469b81f1169900d639c807f15ce1dd44f685790aee1a4c3608305188a1f3423887d71b02086401a850d092d00461a980110ee2110411e88fd122e243c39181770556155c49142ab91fa0d4c0088917047a243c39183ff01c226743b8844102ee03846758739123a339c09a8763034626342d0859f11c223b44d388650eea113434482f70556248474386eb0c0e185448f86390b4e3392155c73916e2303448f890704a608ac428423d86a6004447e8d5d122d07ce38f8b70836b037411e836c80231dc4008871f0e46243447e84d3123e1bdc48740c38fc6017c3fa88231c7609240f98812802324346508827121e004449180c31c7e143c49082e3079a244419b83e3120e0f9447f8ea30b2a27c40be885b1d42112c22481a705f21f9c02f8897118a208c0da88f91092215428941b58eea1ddc34c849b0c42187c2bd89ff09c22ef20bec33712c6213c4d38d7b13fe1dd416e86210a261a6441288c4818738fc287892105c60f34488833707c6241c1f288ff1d4627c4438891d0b4e0aac305847310ba210c479844b0892296c668817d102e1fcc71d898911462ab415785ca802300444888827121e0cdc39c88fd121a143c4908e3f0b2a27c465084fb0186247c0da89a90c2a259c4cf8d5f123a19546c58a05189a0bfc17c8e8d11c2203442e884f17ad06d619b873913e2143c6fa8763034e06d447088ed12c6213c4d388651af627fc3ba8a7505a62d7a061c0111222209c487833711fa2434287892113e2328406189a90e663ae44cf891d0c2e259a399c50f09f61cca061c73911fa27c46fa8763125a068c4708343133e258c37980391632296a008c827121e243465083a711fa295c2f089970e7238fc2ca89f10a1e37d43b181a7036a238447688e7134e21943e988830eea1ddc53a82d50fc6017c3ef88930ffe230c34c849b0c3e15ec27088d106762fcc0a180c309fa00440b14a57868223f448f892d132f331c47f492d8e7223f428789f109f637d43b181a7036a238447689a710ca334453a893b0e673ae439949018ca6171a413c8fd17fe2432399cd5f12390e6e3998255073520764a9890e8e871ccc66a45bd8c66081c2de470591fe0f94071450f8a66143a35fc10f08bd143e28786bf0a1e1c8c48788fd0a1e1c7c3b884d30dee247a35fc07f1219143e287899682f705ec0be86bd8dfa0df2289c3370e8a32446bd450f8a261af474d89f1121e244419b87450a1e216c42e8963109e269c4028d7b14b60ea41d58bb517561dd40f880930c42092440e881f104e1edc40b82850086030c0b2450f8a261af448786bb1d360ebc4f8892d0892112c152850f121a0f8c62d45138a26217449f86bd13e2243c6fb86bb075e24341e68c5a8a273a6c4f8890112561124225850f834e0bf418280c50d7a38fc2ca86bb1d360ebc4f8890f120e0cbc6038953102e1f7c3f38835107620fc3f9881f112e258c4d389551c76295c28986bf0ef21dd43a1850f0af5144e4d38513123e092450d81eb03e624745d887430e09192623b864918d1240635d8e9b075e27c422483011202316a289c9630d1e144c5c14c5b91fa39b44864a1b8c26286a4d4ccc3120d1af635e89978d760ebc71f87dd8abe23fa35ec8fd0d7627c44d486bd10ba24fc4888bff1b72243235ec6bb075e26a44f88e9b08920c0422581a700e238fc2ca8911120e1d1473e890d066203144cb8359123e20d441e873304aa213c4d383ab0eea04f40ac86890d7a1b0462d89a10fba11dc48e417f88961124038817e96b31c8c5ac4d9985f23662636c39f18d9262e1ce898a802f02dc00b4d59844635623eac39d0fa90a2e399828a9bb71cbc70c4b598e622d624c5c07f13150aae30582aa8b8b01fc2e24d6b879e376a00bc475002d35661a48d589a731ccc69c47d580fe1f52631c3a318c51c8638f8d6a8a231c842884a6f879e29ba5edc73317b5381e3998e209bff1cbc703428b8c260a2a67fc23519fd34463048d1091ab)) (q (ReplayFast.packedGroup 6 0x11040bb805d0166185c69d80fd8b6635a2059c9230e720044486803500fe017427d80b312220fe407e890f124e39ac4b189a702fa296c573851101e215bc48c8d35119d03f6059891107f224744918035124223f4008890d00ba0dcc0a183091232182c15540b3806a2484008890d003e247410a890700ba01fc3b8844111fa05dc059891f0187372c69d40b3802223f4486807f0ee211040bb805d003e082c48e8215120e00d4490831b0186243c49380b3124603f469d8a6d0d0e238412089630c0503f6008890d00fe1dc422088fd02ee248c02e801f0416247410a8907006a248418d80c3121e169c07e84df0c1601c448e850719ca15242aa8a4b0c72129414882c681fb0cbc39c807f11a1030e46e807102fe0944685826f0e16339a059c03512420044486801f123a0854483831b041623f403f8771088205dc02e83f107fe243c46e834700e23a443858ce319ce30fc1c7826e80e3033c678403591fa0044486807f0ee211040bb805d0aae017401a801f04160044486807f0ee2110447e8177124601c448883f90a92155453684a511c216cc4d38bab123e184c2ed85d709fe21dc31480b280e3248c39c8011121a017401a801f041601fc3b8844111fa05dc03885490aaa29b425288e10b661d644d38b83123e184c2ed85d709fe21dc059ce07120e243c4938a8880e30044486892308821aec3b887b1003e082c47e807f02ee01741f883ff0186243c1a38c8d123e130c48388dd0a92155443b84a51be216cc3ac829103ba18dc1df800b0d6e027c51b403591fa0044486807f0ee211040bb805d0aae0044486801f123a0854483860f0d7623f403f8771088205dc02e85951246360c0f98a61123e238447389a710d2229c038890f028628ac48c891107f200d2038c8ed107e219403f83ff124e348462c401f91fa0174008890d00fe1dc422081770aae004402e8771088223f400f88ff121a01fc2ac8176803f248c008890d01fa017400f80b312461ce4008890d11fa050c2448d29123e01c43b188e111da269c432883f19a2112c38e881680e3007c47e805d02861224694891f0166248c39c80710ec623f439c8011121a01fc3b8844102ee017447088ed109e269c432883f1706248430b817b12220cc41d58ae9026e02a40ab844d05ee070466e827117ea088c64d800a838309441268389131a28d45ab800a82f710a42138a71131a019c01d8aeb026501c600f88fd00ba0044486807f0ee211040bb8143091234a448f80b3124601c44888a010022243419888fd0e7201fc3b8844102ee2384476884f134e219441f877517061a24490861707560ea4574815704f602a422682f702f60944126817f931a28d455d417b87220bd413b810711b101c61d38070803f248c008890d003e03f6487892706b5007e47e805d0022243403f8771088205dc0a1891906e62474059892301fa05ec5308a051b06241c184831b0c160aac4888429084e23744c6806711b600ec26b87970016007c09a417b91fa0174008890d00fe050c244891906e6247405989230e72238447389a710d2229c3ba868902fe24440bd891f061209542ff89210c0e00d20bfc8fd00ba0044486807f0ee211040bb8143124610a4213898d00ce236c01d8133026a0e341c480df148a002c74a85b91c91050e5fc87350216393c24540fd92461ce43b188fd06e6247405989230e720044486807f00ba13ec47089a715ce1dd42b7868901fa14240a1891102f6247c7238255139505ee305823c8287004447e805d09f6243403f89230166269c573856f01fa22b448e83a7068e323448f8e950e4a090422c40fd923234d464f40b391fa0044486807f0ee211040bb805d1bbe0fc41fc891111fa0ffc4878a9f12320d1c646891f090e004448689230166030c200840307fe0fe45368dcd11c223b4199833510ca20fc3e9835f0e3a03043fe8b97102e1edc22787f100da03f40a18160818723f41ff890f07f224441f88011121a248c03f8771088205dc02e8071818601c40618515072208d474b40c3849a088c28a40b387e20fe448883ff121e0d1c47e8c8d00222434491807f0ee211040bb805d1d2a237422c807184a2263446d8ae3001500a6014800a80bb01c4491805d122e143c4908011121a01fc3b8844111fa05dc3d386690ff2185c7598af10902128426886e5038230da038c011121a017448b850f124201fc0bd820b01661bfc0618d8d123e01c431c8ab481671ce4008890d00ba245c287892100fe02cc0bf890f07fe0cbc30b82af05ba36343f5891f11e62f045ac42dd865e1ce403f84df1caa35da157c05d122e143c4908011121a01fc0bd817f121e185c105891909c2363448f80710b6237ba0bfc9170a1e2484008890d00fe1dc422088fd02ee0c242f0848b092e3ab448c417b8022243448b807f0ee2110447e81770b2a030c39c807f01660ffc1978d8f15fe20d44a28963134e217c30187770eea0b740bf40c38022243448b850f124201fc3b8844111fa05dc48783090bc20b8a02ec011121a01fc3b8844111fa05dc48b850f1242030c3d3805d123e185448e817b042a241c3388a13127a134434f854b094905ee008890d11fa01fc3b8844102ee245c059850f1242030c157883512c60174184890f180a03c41ff8603048220f44ba89a7123a11cc3d3891f0c2a) (ReplayFast.packedGroup 6 0x337a413c533104708f448b480f8896259443c47ff81e203dc48c8d3513b10bb610c8c8685470a8c17687908547014c6ba82a285db014c15182ed05851fe633d8b7b0cbe24120a3c2bf18120edc1dc800b0512051c5ad8d6c8fef13cc2c4851c8f971f2c22546c18d82112a3f9c1ed07511fc63978bef0856374a256c165095a1d9a3eec4d10d4a185425e86e48fb3085455447d7832210d2201c73f08051ec663d84348ef310ac1c9473392e21d8238ec33f126d038e07188fe8e07241c1808d7c8ceb12dc33a8a1c8def1e742c743218c620bb435941bb809a0b1a0d5c1ab037630e20bfc4d5064205fa360cd7910b9129e25284a713710c3e18786ea8d6f21dc483469399be247232cc7a10f261e442c38e048c8b0044492461f84622f7201bc33f14fa387411880368bc7043c52745c18a8e26f22bdc1690f2115e61d0890e8aef246c48c872d169514860338515828e23fa289cb6d11fd144632c87688a1f0f2c47f44ff8eae2492261cbd10b950cf619e827f13fd12ee334876e8937092c10442ab8eb20aaa22cc7591a9110ee25d8e8a884f1f642eb44038662309c4b9435f8802031c109835e88031eec45b820d06ad0ffe1bd837d048a090c56343f995da247a1d7c7010b990e6e1808e7e871b093400540318172254a008c0110062375219cca19120d00c601885571bc60042168c33f13490aae31583bc848f0d3c00540318062243c1ff892300220e84261891705560044552844b02fb246c0abc1b11bbd04761a084588063248c0088157023a24341d18533122e05f447f8031048e2442018c011124600c40ab811d121a14cc48b83a30a221cd41a380b312362a94155c97f10b9091e19a8aa5047b156448d417d924604744868011074600c4288873502ae0e34729891112360d1c059411d924600c42888157067e08cc1b6877108821cd41b48d5901a223fc0088ba1023a15b448b4157806200441fc8911068e144439a84c3122e02cc6ea40c38cb2191443940b389da34ec3ac88cc80bb0d1c0594031802200c46ea4035846203a41b6403192460044018891107f2130c48b8157006a243c3918337018627e448c8d3502860172061c97f108500d60088923123a00c44888157006a2434261891702361dc4220817d0a2100d61fc873900fe0cd419880c31b822edc22481bb047a191c01a82fd14c208641088c7911d908f649d82d505a2349c3ba4157924624742208011023600c448883f90986245c1d0890f074624343b8817d02ae0cfc4d2855907d505f619f89a50e6a33ec2ac80e901aa0fac53e800b049a33d421d88f11745055e48c877102ae0bdc18d89ed1241055e19f822b06da03a406a800b12720934384826f041200f4143806108762e3c4f5411d8a1e24840088771074627c4486871f09a60cfc48f874304aa185427f810f18ad01762ac885b155e23fa018c923123a1ce40088031121e0e841ff872300ba2434213832f123214cc69a8e55106a216c6c78953195a112410c8211023a06ac0dd88f518c1017648785951246247402e890f07fe00441d08df9124501761a0872307fe00441d08739140a178c5448d8b11c206c40d581bb05f2269c47f805f0fc62b9c3ba83cb1186224c02e83390d32126c2bd405d940a239c45386551d72306c48b820b130900c648e8923002205f4486803100b9030e1d18a05042a362c47682f9047a21940d58cac80bb055c019c8ff0a66156448b4031923a14440be890d00fe0d1c491801107e2091c4838031123e0e6c57680f1021e002c116803311fe0f3c0bd8a95075e158c48b4033801a004412389070802100c1d181b1017214cc48b80c30422017442e87f7089e048401982ab127625143238dc8818700441d1803501862482018c011124624740be890d048e241c1f885110e6a14242f0848b0986245c69a851f01e200c447f81f38ac605ea018c07f16e2091c2008403074606c405c81f3017206c41d18031106d1446072801082f70f3c1a388391aca12920abc17b02ad143610a801e848f100420183a3140a0854476823d10ca20fc2278c63179105f61a3892302fa091c284850d122e34d433c80e901aa002c49a824d0d0e34ea286c7351a160d1c008850f124213fc48f871f1d7227c46fc44ff8e86095430a810f1b7624d46574247868e0dcc49187390022046c3b8891909a6122460189070caa281447088e7115a269c4538ae70eea15dc3448247123e391c12a8b9119c217fa123c5a70c1633443928c1b0d2a171c1078471048d05f61a383f102fa246453e84c3122e34d40748678898714cc008445987962612213c3ff18d90e3e33585d4871b0e8c0d880b917350cd642e833391c62802171c723175d0b7605c88d4855f0e8c0d880b913910aae1d184030802318211eca0505fe23b43e6883f18c507ce02e885d0fee113c0908033127501761088219042a01720e0c4f119c505fe33986ee82fb14b4008417b8422086410a83a3036202e4225885d00bb24fc471835914c2328c6338335102900d6323860f14c2220458640318b4e1ce41d1803100662e5c01a805c82af0e8c0d880b9142e112a0a1c9a712c61d1460e8a5a81670f2c55e405d80fe318c45b8c26806b1c0c6e6401f8caa2b2a008c7710882004448688fd00fe05dc02e8557006a248400f820b11fa0044486807f0ee2))) (q (q (ReplayFast.packedGroup 6 0x14243968bf10aee3784197807f12a62b6c41a883b128a00b44b1895510be0dfc227824105ee09dc13785ed041608bc48f8cbd12390536115877a80a314cc48b8037029a01443a58e7d0aca1f0c48688ff07a202e4488855712362e7401b814d00a214cc48b855712360fc468c872f0e961e4c3c884ed0b1a254433386310d5e18b4033871b06322fd40bfc22d03750146299891702f601420b5c23d11fd014601b814d00a205ac49187cb121a0cd4488842b0a66245c0f9817d91fe02e4360416b8a66245c0b5817b837a05f20b5c0e5124624843e5890d0e5e0dcc0b588ff017205ec3ab87b1122105ee1f887710f26291c2b7891b1af21ec442e88991b56113c2cb82fd0d86104c3b4818311da1f4c503416b8a66245c49188370a66245c1f889210e5e1e443c985890b1a07cc488873f02d6080431886250d5e247c033804f06320b1c105822f0d250146491811b0a6600dc0a687cb121a05ec0d880b901ca055418d872f088219640f187b10d8224441f88757068e1e443c98dff0d421624252805109aa05fc459808882f723fc0728037029a051c48885330cb2246c0de817b066b0cd422541478856051a0bdc533122e20dc0a683f10a661cbc48b87910f261a842c4816a828f1d5c1a383cf02f619cc0a347cb8e5e0486299891705a20cfc11583e106da23fc05480e901aa06c4005824d13ee2a5c67a80f107e22e8c01687cb0241053601b814d121e14cc48b874b0f860f4448883f30aca23fc1f182af12191f0e6a18e108ef70fc41f9891107922b645b0856c8547209c47f414d81ca243c01b814d121a37543968533122e160c6ab82af1bbd05363968923121e14cc48b811b04561dec490814d1b060a8c0d887c312361c0c3b4891111da1d5c1e48ad910ca15b46d88bba8f871cb429987ff0b06355c07a42a3854a361c151891105ee2a2a0a6c7c30362375439685090a661ffc0a685831aae122c30985b11c5e03d23e1c22b11fe0f8445c477b8456245c276872d121e0c6c32c891b0546055438189110eae0f241a08ad90e3603542b68207077a266c2e0851c8e070fcc500896f17750a8e11582a511fe361c1f08ca50e260a8c4cf4037806e03921c7ca81071d043612a8e4480bb1e746ea403780ba043429989171bae23fc0d8890712461dec381892311fe06c44838533122e0dcc3b88441124235f401b890d017235e4360885d089e0bfc17c87b10826060c5038807101225144758a588f6328044bb8972806f1cbc168833f07d610c470e842b064e0e4c54b803704c215b41b64703924623fc0d889070e061dee180864f13611c0e29989211baa1966284814d0cb2122a086cdd902191afe11182708d7b358c70843cb922e0eee2ab891a85b312f434141ab81e22352086c05d120e23fc491810d123a0b6432a81b103550b6629a89210ee2110448d8d7d07960b6448f86a51282196424486a50e560eec57085ff14921c3c60587b08cb31a94395858309562f4c3ee84a48ab309a473742d98bc214cc16c891a879714cc48d89210c2a0b66245852d029b246469a8c8e821b241c02e88ff0362248c4878441021a24341f780b912a6251442f82d9154e053216cc0b912a6251442f87c307962eea0a6c9210c2e02e44a9883512c60cbc03f81b10ee214cc48d8d7d0ffe2b7c611837d06fe00b448883f104821d5c32c827704ea2274538823504460534005410d920e23fc49182d90c9e043216cc907036204340d5c3011361043629a8533122e08cc490861701fa06ac086891a83571c3c712410d907206ac086891e83572bec7078488821b14cc48b85e110c103d6225885b10ba258c4718ced0d7a1d8202ec533122e159407a810d123a14d4483892300ba243410a86550356244439f877b14cd06ae49183a7120e017448682150caa14cc48b83730ee2156416c883b128a20b442f82b1089e06ac22442d9842a195464e8c6311da2194417844f08920ac416c8bc88ab3246c48387710e060c0449085550fe1043607a89070a66245c491805d121a15642b185511236129408686bf1242244430b80fd1402082c5c088ec8d7f14cc48b8923021a248430b8ce90d7e3462440cc6710d91afe2768df30b6a002c06986be821b193c6298dfc80bb14cc48b82d100ba0cfc073891106da33ac39f89350466247432a810d106f1d543a9816b8ac61292086c10d0a66245c397871b0ab2158c2a8816b0ece246c25289c311da06f4316810f10ca112c2c78e3081eb20dc07a4851842a363a41bc53302aa20c63ae8dc4823b07ac3da40f5904e06f4483890f12460474486807f065e1f0c17f82f910620f2c1be844b01ea217449f88508f8706f463b885d127e238c5648953041a084c05687c30ec61cf406189b087970ff41fd82ff0c9a25dc428411d8a66245c0de811d12220fcc39f844b10ba238c1e58a0312390f2e1f98337037a112c42d896313f22464396873f109e0eac09b85331a6a2174471891707962484289c64f0ed10f2e11980e70c2e03f46748837133e1c6c2da85b10016247c4e18727129d04760aa8757079604741198513123a0fc432a8c53089521ce32a8871842a306a428cac9041a2142434c00b1442268a430c52d09162fc448c48519592084c63048398e5a039241bc70f0eaa39642eb46598f2232cc32c86a1064e38dc4724833842a) (ReplayFast.packedGroup 6 0x11a222bc457161628260838390940f094c03340eb804a03aa501c31d101e0724186449b869a0a4c24d49f786461e5a4f9c009051a0afc71a49f189da1cc438d49ed81e236724ecc24f0bfd247e1ec846a91b70f0448845e18bc2236a2dec5e10b790c862f083208313062448f41f783ee247a4e9ccb9123d209e413891e87930f2448f49cb8bc22e4a4e4c5e11c050436086891e8ceb19d448f49bd966e247a171c2e3123d26ee53d891e936f33f448f49a99d52247a3a1c743123d2696646891e9347286c48f47e98fd2247a4d0ca0d123d17c62f8891e87330e6448f49979342247a1bcc379123d264e69c891e931b38cc48f493d927a247a4c5ca09123d0806100891e930b2f6c48f49839a8a247a4c0ce07123d25fe6df891e84af095c48f428b8516247a4b9ce49123d25c66f3891e92df307c48f49699546247a4b3ca1d123d2596641891e92c32ad448f495b97fa247a4a7c9b7123d17662ec891e929b29cc48f4941951a247a129c253123d093e127891e8d4f1a9c48f46b18d62247a355c6ab123d1a7e34f891e8d5b1ab448f45b98b72247a12ac255123d1cae395891e8e631cc448f46158c2a247a309c613123d24de2f089808d671784359425b8bc2096a302c605123d17fe2ff891e8bfb17f448f46018c02247a2fdc5fb123d1a96352891e8bef17dc48f45f38be6247a498c5e112c116de2db891e8b6316c448f448d8bc2123235cc5e10d7118662f0861889171784245492d9262247a308c611123d24161928b3c92030c5c23348f591522102478c3c7101e1194472c32313dd06ae28d83f10355237639f8dae91b70bcc35c48d98e5e1d2c210879f0f252336282813491730f746a148b785da21b218ec46b08ca0c744f7432988ca11ac19489ee916700e466746bf849a1afa3afc34513a5106639e875e83f31d144dd40978276025a04dc3411b46364c20c809b055607e20d7c1af02c9225e0748370856f0adc170829c90fb11ac232841f161521de1d5886193261d8241cc877178d1f46323860f0b8d14463e88511110105de03f84f30a3229e42c48176906f08d468248278c2a38cc64644f589ea041428f46bd8d7a1d344a8480f88d6118c0ec89ee900f1d141d589ff027204ec4ad480583b211aa3ffccb710f91fde45287eb1a6e1fc2360cce30a0e001436047f189d2139c5fd8cf71201061e3928969183503fe1bf837b030e03fa3eec40b0026102452d8d7b13fe1dd404681eb160119e61a280d50cf11f2e14a82f48f871d4c66d87908d9318f46338c651372317c36442dd9a0603dc16e41f783ee39223d9cd0712ae178a3bdc02d1249050e20481428cb71d1432d47798e7e262237ec9f306b91bc64bb89828d8730643b346c1803a063a349c29f041119663978778881b10341d581850eed187618282fd101917b636386cd0d2201ca224c3c70de1069e63384490896069c62f45e38662260a2bdc1b9089d15de005834506d9155e1a1836c89ab0cfc4b6445f805a23f2209c299076d102e20583a905b61dd21e4c6150e5637ea1d3c49f09461a0219ac49f09461a1217cc0050012040411f80cd02550abe1978afe840f09345d141f38c2e3a120f1c33f0bc506ee1898c0b04dd06c632a8a86831f352c098418984a639420c1c18301ce33aa0c1c33f01ce06240c1836c8313158c2a8872f067e38a4252418381ce371a0bec18f022905ee45485ce82af08cc30b8278829b062443c4147898e1334622412187f60be422440b38e5e1d5c2bd88c080df19ac377405d9cc6141a028c6651ce900de1a58b62805b014402e802c806708bc65f402d80a200dc2208923005a1cbc090890d006601bc48d87b3037a0cd4488814702f901be299891702ae01443d08033124600dc016872f024224342998917066a32b4488885d0eae0d1c215893f11c601bc05c8d6b11fd01be1a389230e5e0d6437e87611b0602cc07240338a66245c0bd8dd5006e014401687710b2a1e846be80e512461cbc090890d006602e43d889110ee2048448683730a66245c1d383470166248c03788ed1b061da2037c0b910ca1f4c22782fd060a104c0c1815e805b248c487806f005a1d5c48883f3066901be299817b122d00b6487892300a214cc48b8037088200b4037890d066a32b440787d5055e244442e80f101ee1ffc12088ff127e24643d983cf057e034c6c7831b08be082c138800b0db235b2037c90f124614cc48b84410456112c42d885d12c6213c40288e3029a246c3d9831b0362346439684ed00dd06c62998917054a02a456c89110e7e0cdc1d583a9011e09ec0d888ff1bd602dc3b4837b0c3a07c416b8ae480df08ac03789110e7e0cdc1d4827b036223fc0b28769007e18e416341b187c232946f482c280df08ac1528d8700de04dc503414d8a66245c225885d11c608ac072811b0e5a13b42c1851d133601bc500891080df0f241a08ad90e360ef4103856c805b243c4918051088200b448d87b31a3200dc18d8533122e053448683f312220fc4028806f017223fc1e782bf1812002c1168d6d152a19843688c7d094901be396803706360cbc1f989110a66245c4a9883d128a202442f88e7089e1934037806d15b6059407888ff0ac61fdc1e782bf185a129400586611ad900b601b892300a21dc42ca8d7d01ca14cc48787ff0b2a245c0a6890d07e2)) (q (ReplayFast.packedGroup 6 0x2c72143c6f5152a29dc097405d88ae09bc01d8b110722041c033812502462c7c1b681030e161c245098461152200e448c800b09360824143829500ba248c29487aa80bb1d741f68525122e017467343998f5a24820fbc53f0b1d048e09181f704de284c1c3813284d701c448b41f782462ad4585412386960d2459740cd84aa0e64066826f007200ec5fa895a819b0e64066803b04d626344ad40cd8246033449a41238246076403189a104160e644968aa304aa391c4c289a515220e5c2108103122a16e40fb86b5094618bc27c8501026a02a4537c90d1222248c6c188588a03391c28085f089f313e450d491584aa2614723839702062452524c497123126161a58349122b048c0ec8bd90269048e4ad8b110e320d2c1a4898b0052048c4c28737804a04d2091c10b137e048c283891486f309bc509803b14190a2e69589a10e6e0a2c1bc89a5091200ec1798dba8a23076c0e5806686bf238c1af8510879f0a941f441cf8eae0f3c0658c09149210b421781cf14dd2ede3d68d6e97632a544f74baf862a18545d5c25304e12e8e1a083c1156d2e8618886f4973b093c0054b9b8b62175a25dc7a909752e5e3d689bf08d12db63d58b6c96ef0c945bb87ad08c52dde3d68b768e3b0f5438e4b93815233ba440cb0f0c8224fc45288e306ae3224623888093831eb44e04aa384aa2a8a260c0890dde130402d4a2b89a212024dec61303be073403386a704a617fc4de848893030d1470d432b8c2e109a173ce4704aa260439b861314560de467a84f105ce29c451d8b3b06552db65bb8b6c963b1cd45888b1d1a1d2e3e4d589dd112f24d444b800a970f1eb45f04a7b8c2a09544b241b58466001c01c88b3036a09d4189825a819b03340818a7a86bf385c1af49a18516040c4d04b818d422f4c2c3830e8963175425886e4948f030c3b445818b02291a5bdc1cd0b0a168a1ffc06907fd294625985a2918f29444638b88947b297c607844c856f0d042318465161628f40c68759076a215c4ee82b696ef2c440ef887c96e304ec09e894896db118c23281cd16152d8e24485fa87ef0fdc60a4b5f8d4a24f250fc2cd058a01ec50f4b5b893e128c33e4b59839a077c0334b4b89ae168a25dc3d9096e12ea4abc95710e525e639f8978967b1cb42c1879293cb1bbc3c286e8808f29c4376400f8e7e192c10a885918a2279400784c7099a011a56ac3c3063a118c0ef89ee8e6f391c39b48bd917a1a62172c0e11b8e04d41728ad495af1eb40ef81cd15ad2cde07e8e22815704ec055815e966b0cfc723871a948f1cac5234b198e5a38a2582c07904dd29061ec83708ccf0a3c33382c49467290448b44b7896e28ca3a7cd2b04aa2acc244473784aa265a25bcb19160a2ac43a887370ab608d4111822f00162444483890d066212dc30386130c2e098449084c90d1e14a448c8ab3121e102432d88f911ee215443a83a918aa0aa436544b78e9e1c3c25b85d4963308cc5824b0d8d12196a3a7c74f19552c163a7870f195628cc25b85dc95f700444894af787b22e1a578c61717bd2bb639685830a312bae3d1832508c5240e119890295c708cc66c4ae18dda098c2ff4adf937e04ba56dc72d0b062f4a56cc5830f1d2b5e0338a6b0d4e1bb21ffc72707fd0b761a982dc90ef1cfc43b440b8e8a102a206c74508190e3e24f838e880701fc2014acd873a37da3ecc64b0fb102ce21580b293ef07644fb465b8e46196a0fcc72303f110f61cf843c95970e7c5bb4abd8c2e2cd248dc7a915791ebe38f89248b2b16543d741e18b2a07820f2c59503c915ae2ca856a8ad316542b444db8b2a136a26cc59509b116462ca85908b1f16542c745a38b46246a0edc1db1235077e0ef891a8397072c48d41cd839a246a2bfc57f123515362a6891a8a97152c48d45a18b42246a2a4c549123516762ce891a8b3f167c48d44d789ae246a2cdc59b123516662cc891a8b0b161448d45878b0e246a2c0c5811235160e2c1891a89a3134448d45558aaa246a2aec55d1235156e2ad891a8f431e8448d41d383a6246a2afc55f12351eb63d6891a8f4f1e9c48d479d8f3a246a3d2c7a51235075e0eb891a8f571eac48d4ac7897a308255ec79b0c892aee11789d295332c2c23446458c8a244a45bc0110ef50b8e20482e2893b22dc24e4a038786280a52bcacd14ad284e37a82511532202a496ca1312592ad60e48c968fa311cc27e86ff0fa12abe18b83d508c51f7612184388d370cc439f807f14021ec46e688e112c6213c4d387dc8007000c34d4a8b820628e230ec73f151621dc39981790c392aa601d8dda8ccb0d2c6d342cb852219941654aa5807e0572551ce471a3d25f6110824f0c2a25f21e4c5b9049e0f2254fc34304420db23bcc3370ef12a560ec8b04951b0f044074a89864a203a543c341192929ee19f880b1b3a1bd45888ad7025529e61a3865894eb16d40054a738e561a943c84a598b621c6a52bc7c906b90dae4e780e106d60dc438c83430052141a527c1c914d506d619f81b4948f1a943c74a378c2a17fa242c4850bc928d63a685b70d3e18da515c255130213c44b84a1d8c2a1ea4192865f0d3e1b9a403c33d100d140638c870b0a02287409a803b16222c7a50ec70b0e321bd40ec841d163d286e2dc8e4706921c6a50cc9ef0771285e1e3880e94272bdc4134a0d9622) (ReplayFast.packedGroup 6 0x10343e6418784aa264c309874f16222cec65741318052048e6f188fc8147028c58889a517ea0c5c12a822d04de0064568871911fa14cc1bc40a38d76028c30983171c8e095447e80631a362fd41cb839308420434559800b148a087c2dc8b5d00fa01e404082090d6a181428b812305722c543b584bd0cf9048e16684550a6a168a086c0e511f9041e48e86bb1246360c2e488a91285028e18b8e4704aa345c4c68ab30726108420e84890c0217fc2db86b48097391c12a802912421854025831b1a2e26341388ab30e9e0e5c48c8b910146371c24b404b92421854723825500960cfc3a18cf514e209c449a80991566041c4898011124a1224086410784aa1854723833f19ea29c41388233134a29ec5888dd117720f6422a86ef020712f4342404b9242185412a802911fa24340418913064a09c466e81030a6a012a081ce4712721224695823e810700441d1877a809718547238255064a1eb45bb8ab3131a3374413845300160e5c58e82571ba2145c2d140298052248418482070052012c041838480972484025810300ba244c00889251afa04c40c3805d12260044492872f0e262fd401c850302462c1c1c88791020e3812098c91d120e01744898011124a04c40c3cddb064e135c0b7413184820e1439288af114a0cfc5fa8387121a00e43718215170a245a081c1030c2e0a1c02e89130022249439786651676002c01c85028207185c488805d1226004449281871bb6040c01d83270712055c13c890d041604cc09880850152279431c866910b2248a0c3c71706962fd41c38b3b0072176c01381308207185c02e8913002224943978ddb072a00ec1938103167609e2025c92100ba244c0088925070a0d1c5458659071a376c126825500720c9c041892508561d5c490872f1afa135c0ed87930166022402585c0810714242468d328053081c483805d1226004449283850106082c01483471516196459d824104aa247432581868053020c1058207120e01744898301002224941c28373122207f419f834b17ea243459d800d123a192c01481891a0e036c455882f056209f413f8451030e2d3405880b50617208c47f402986962fd4012834900520c2c38c88f506f3141c48b430b97ea009401c837883fb01744898011124a0e146ed8061007607f400481031cbe22840048523122e09ac21b89c283fb01744898011124a376c01d8207120e020c49a8b3b121a24740fe800b004a04d402e8913002224946ed83010346076c18589a507e228f2185c45103b507f64838b3b123a192c02e8913121a00444928ddb0076244410583010e5e2a5c1f881fd1976036c45580a910ca304a0fec05d12260044492872f152e07f41268b3b070a14244b986890f0a1e2c3558907123a192c48989110602183c1f489231c7a0c2a1f4c73f17d10c2e1f48e111491020e103830b070a1494041438d97ea01744898011124a2a2c1c68658810701744898011124a2fd439784bf0cca002c02e8913002224942188a79070a14246ed803b04ea1224280826f01061aec39786190b6a2da455c84a11c5218ac21445018b72260c34944bf80ba244c008892517ea376c01d824d001609ac6aa430b8d7601744898011124a00e41858ddb03121c6425f89170a020e1c3714501807209d40ee861886170e1428484891a660c2a25fc52507090c2e0ed8039026a0e14003850083a7074c47f42078616081c1c2850900ba244c00889250e5e199412a848d097e0d2c6ed8d3303b512fe185805d1226004449282070696040c54e8dda861701744898011124a0d24554830a840f002c1c2850900ba244c24480391a66081a185c009069209345228dda840f0c2c0ed81cb0022081c5138b0712490c2e25f8133040f040c0838067040e3934185418984aa391c1c285091bb62c1c38b8391031229da25fc061040e0e14280813482df076c01d8089026a05bc25f44298852177247ac52307091c0609e813913711b8e06f81308d7f1c0437c83aa870b1b8c6998919070a2a442458254870b1afc48c810b070a3772371c6bf1232042c3718bf51522094412a88a100ce067c2458b48914300ec0ed81328dc7246435f873502162d5c4e381db070a279a35fc919021632644c5871909162aaa281c27504de1cbc1938e810dae1b8c58387130f2113e606789c288af18242d386470e7e23d42e3445194be2784683430b86162dfa214c50302690de60ed813482470c9c0ed84d702450b8601c8cd6850f0d24126822316d21afc1708a710636041c1c8842901fa0a7a091c0211141036e1988abe819b26fc09a405d80ba042c06d405d80ba033469689be80bb036c081805d003600ec0928b1117ea24640058b1f04461c2c6718496819b036c1438b11019a048a143c287019b03342458d32850f04d406d81071616040c091838904ee0a1c5bb84d7148a05c425f428780ba009406d8103019a002c11186188247017409a8025020e2c2c081820b019a048c5cb87ab0f4a24844918925001631c4111891c81b7202c37a813300ba097c01d8b110721017614380db02660de4143805d0076098c50640db86f2094402e80da86f30174143887d06f22c2c2288a0881b7041c1c480da850f2e84509412389f211a202ec05d049a094414381230dea115c317c9190a03149413544f9992e2c2a22bc10b153a))))) (q (q (q (ReplayFast.packedGroup 6 0x139c274821105da04e414184990fed08be3d6820796b211a2100c53516ed07f648d86bc82a700a40078153001105f638c870b09e213b40be839482a7090441081531246245c0c3c3bb030714d447e4153921a01fc0c188e10916054a0c1ca6d1249054e490860d124a1a3c45687210bd615bc24389191a6a1cd428c4145923a169c239805e826308bc582810787ba348a004c0090261017e10a86fc801300a4004805f11f9040e0ef87ab08d1017e6eb89228013002448680790146003c0148103028a105421089071622346c03483f100be10844928739082a244458883f100fe15542a484a5140223844d381070eea248434487ad09ae2ca202fc9110662249439c807f1402238442789a7081a0ea45c5840b0eea188448c805f156620a4620800a828b040c483814507261c645fa822d04de006400e8506828b1cd4086410f8f5a043a088ca2d11b9043e30b84d70dda1bbc31285e08207040c48e810d054a1d7439a8ab31a3e2cec48882710c2e2484327894311c2269c083839114fa0e4c088847f16de1c5c03385dd05b218ac31282f4820f0fc42108b891249040e32a80ed12321cd468f89110e7e2f9c438890c81db14b447e40d18f4a1eb44928c711241002603c800f17862494004820b045608cc49a8221120e24742d380d1122e0b442b684f107820f6448889230e8a19543b388e7114e26cc2e640d1801224d455989190052149c47e409f92460f645b64009867e028c014826f00120db406a891711fa034400c814501d9002603c8bc3067e028c00780290012027c384873504122d4442b836902060a7c03281151015040e39a8919000e0024051807904de128c08189eb083e2c4422984550b26020429485a282071cd4051826f00520454030803c813f001c004826f15ee09c45e1833f11fa347c3ed88d7007a1074040871d13b611541eb810316d20a7c1b6809f09da03b2081c509067e18642998d35013e178408186ea813f16ec6f6871a80f3028c007802911fa244c00885330106249448b890d0e5e0cfc0c182d10862027c53c8cf50726019c0838bdd172215b4276810f07d601e458c85b510de2f2c252407984de01e4138861902a61c6c5e58b5d094a1e2c3c18b2c82a716f42dd82c70ce61b6436784ab0949043e276874b0e3616ec4a84107922600a447e8083121a14cc48b82d1046624d41b382310381027e01488fd1226020c486833f0a66245c0088925049a15b430f836d0016283c115802911fa244c2998917010624341688011124a060c0078233126a0d9c278810707d628e46f9809f0b7a2302083c4f103060cfc397874b1b461c6c49884a30c5a054c3af8389021e1f0c37b87988147003c01488fd01462c2c20f8187121a041c1c8811101c9041e19289210c1a0c5c483831116160bdc47e824104ba099408387170e1a1c4c38c834717ea0e1c48881fd1246193c6da8925040224742eb8a7f1396245c4fa85310f49080639f8833124107f624588fd040224940fe851f12310806490879f13c627d447f89cb0172175c06d891c83fb121c03f89210c1a14a43478b6d0bd622bc4528d07123a1db42eb4107883e041a0c3c0a31616107c01488fd067e041e5a980e4814700a447e8913002214cc0418925122e2434397833f020e33d40518a711241041e126825d01ab15b45ee40a3805223f44898533122e020c48682d1067e004449281830e5e0bdc67a865914760fac3a580a309aa2e442b684ed1c25028e4898011124a00a447e8083121a0cfc32c8533122e060c16883eb120e1cbc1c983f1001e183448e864b0145003e01488fd04aa391c025800f122600442998083124a245c4868183067e26941688cf50cb20fc406a82f71476241c1f5874b020d035647e89130a66245c1688011124a0cfc4d28b0704aa19640c18e47030e0fac1158d1b04de2f7403e808101aa2e4429a800b09da160c50d87830b45061e47e89130a66245c19f89a507e200444928e7d07361d2c483810785ce2474325860f014730441dd400f80961aec01488fd0146241c0c381070cfe04c40fe84ed12a22a8c723874d0c4e17c459a832d123a243410a876d001e31fc49241fd9c8e09540fe86250c4e25ca0fec9510cfd041e014804b01462a8c72382550262081c083833f134a2f7420e80e901aa2e4400584ed0b72082450d8635053d041e0518907030e2474551891111fa2434198821503fa041c49141fd923a243410a81fd123a243410a8aa312220cc4007895104022492103c029030e2474098804b0146241c5518e4704aa23f410582070fb62694486832d001e2494083892312a208063cf8200820f183c32587c919de02e447f85350479003e48e864b1bae248c63789a7109e1dc4488890d123a01fc307864b1246041c3e48cef0816103418180b9001d081e1058029030e2474098804b0c1e028c483864b15462444723825511fa0fc421089250e8a07f4168893507b22acc49184d314c2007c47085a5134e2c5c4b941fd954624442108925162201a41f8891d0c1e192c486807f0662041c10381fd1069081e486833106ba14d405c8e1516d907f63a2884f134e0ea41d5840b081a1dd43bb827b05021a2429c854f094e1d340c4c5b70c6d041e48e890d12220cc403f89250d76248c0838a6114de16ac47080bd015a213c4d387bb0816) (q (ReplayFast.packedGroup 6 0x26a361c93d120d1ad64808906863b0c7448342d9854a0b6217cc2a505f10cd6152833483e707cc48346979ace241a33dc67b120d00ce019890680a301444834693957a241a22cc459120d1a1657989068d073aac48346819346241a33fccf9120d19f674f89068bbf177c483467792d2241a15fc2bf120d19ce62489068ce32dac483466d9b0a241a335cb61120d199643789068cc32b744834659986a241a0ffc2a503fd08ee11d89068c6b2f84483430d861a241a1d9c3b3120d18b65a789068c472bbc4834169854a05a230fca0b120d180652e89068bf3284448345f1939a241a2f4c2a513bd013e0278906809b0134483405b854a016a148c291120d0a3e14789068bcf0a9434142c18582241a15cc2b9120d0aee15d89068bc30a9434245d1854a1a02029c053120d0a36146890687cf0f9c4834059854a016214ec2a505390b1e163890685930b24483405580aa241a11fc2a5047d0a8615282a0858b0b1448342cd859a241a1f5c2a507d50fb615283ec8b83198448345bd8ce6241a2c9c671120d15c633b8906857b0af448343d187a2241a116c22d120d087e10f8906844b08944834237846e241a18cc319120d08ae115890687b70f6c48343e187c2241a1eac3d5120d0fbe15283ee8a8f1cb456c42b787822a3447282b68a7713742d14523944a241a28bc3f107fe27ba172cceb05c9140e17986b28a031c5c4d444d581720e7c46a44d3816a1ee2260c5a306ef12cc26e4295896e0dda125c5bb04960a5410444bf80ca072473442898512241a132c265142d062e108821915c905360c5814c85870b0c48344b18e822f3a255cb71075902660998099026912a64df84a7970e241a24cc839120d0f8e1f1890687ef36ac1fb8d5105fa1f32246c01111f511e633584b088ab1e842c18794847308e448344518cda241a21bc7070e1a1c244f8891885ab1b3416a86c483871f8c40881c2878726fc27682e4863f0c7c1e18466886314fc2d1442987e2102423183c31221107e20487fe883b152c20ac55b0949104e46f89671502259434f8731091217fa113c227120d079e0f38a6687d325ec48343df8ec61cf452343dd8dda12d41d1c4db1ba2018c040839b9452096a1cbc44b089e0ff46cc4395866e10244ff439195aa241a1c6c72712c622b42f585e90d122efc6c4438b8c8e2c0a1c4c31f120d0e1e1e1890686f319845c042559cce095442d4367837226c2174c7b7081d0a6e0b4829b05d217f21a4c3dd120d04462048110868f22e44a8414389da050a051c71101450cee321865710cd06fe2b88c3c835b06b40df87de8097012c48743278e8a0eac19e8b708637392c26d43178606298a184c74d1a250c1e1a982e79a0623f2171c25304dd0b46004890e856308542e742ad8e8a0b8a14fc759069a104a143c70f0b6e1dbc6bf868084cb2e84478426189e213b408c41998a8e06642c7425d8dfe1fc20d4c1b703520c1a12bc7a115b509564568963125e09141fd8d88849b20fc4328b95135a399c1fe8c8a847b00ec4f74207903e1f32100c5b5069a1c6a0fac5b10bb61774308868283c71cec39e886c82ff0cec6cd40d18d8e0344362417d867639e20aec90313a5054e25b8a58821f1eb42328463039a29aa06ac6150dd9034603a8306813f1d5c04f40a38f422cf204fc7a114e5010e0218041066e201a02fc861075614ec361403791c21d9a007c695050234943114009801e028c03c800904a200dc057892500be2d6406a820b0456097c13082330462247404f80d118e211a443e892116220f5c26b84c081ab002401b824d005223f406a8de280bf00a402f8d1911f9017e01b80790052017c49183d905a202ce6de88fc80bf02bc49280b312221d1401b833f00f22c74034800f0f5e00241268241005223f402f820b045608cc49a8907123a022c0f18a050b4e19541f888e111ce269c0fa88a7174a2b9c3ba85cd0ae21a5c34a87cd137211e43dd40b3806e0cfc03c84150782078c2fc40af806e0024126825100f2028c01488fd084202bc0f189350842035448b8531016502be03c80a3001209442108d2d0165017e06a8dbc806f002412880790146003c01488fd00be108401b80af123214ac059c7a5040d02be210872f015e2c2429a8582815f14d43d24037921a208448b87a308422bac1288b73190205f40578067010a01f4087891d0b4e23f447f80b9045e1cbc03f824d0482182c6968a7d006e05742c485c102fe27d434486a10bce129445a883f02a6241c059821515d224420a9c3c302a505fe3a587530eae1e242528b2d07d905761288b730f4602bc0338c8108422bac39788d90f262f4c3aa8757094a0fb40a9c95f0ce605fa087c61703e61bbc13c86690ba237cc1f6405f8052003c05180790012208448b88fd02a6017c30b810f02ba043453e8b1d0e2e29fa0aec617106e29f4086410f91fa208402f8b110a6a043a02fc925121a090448e8201047a248c48d83df07ba0f1c47f8907122202e410a874515d220d40fa80b9042a2ba441d8955107a202441a884f0662169c3058871002e017c32184a916e20eb41d582ad07e231d40ae423d924a245c128848b0a6a09043d68b5908d20fc41c58389162210540348911047a23fc05c8255135e246212ac3310c161ce42d3807f0e4a22d4457883f10aa1fac57483ab13fe) (ReplayFast.packedGroup 6 0x3a3c4888029121e0fcc19b8015123a08ac1b68717133e177401c82c1005507b61a98065124203ac49180a302ba0f8447f83d512263a3c4888029121e0fcc19b8015123a2bec49283630de616d41138bcb1d31079607884fd09be142c48c872d0916147a00ac73f0c8e115c66f884110ee0054470813b109e1fcc10d415d939e1c844cf868306d103ae1f1867d0e42267a051c0a30de619cc489822b01461bcc014890f1c0233641b8836d085223fc005832d12220fcc39f800d00ca24841a980eb0c8e2104307887711c2239c09e813b109e229c1d4815d0b5607b42e4415d8c1e086c2e7863b19ed03ae48e861302ba0aec45940a38052243c1a18339044a16e449180a312220cdc39f836907aa244c114876311c2213c1d4827b0abd028e112842880cb0794070891700ca244c29784a880cb01941128e0111fe0794070891701520d0c075891d00521104008892516ce0f2424582370a5e149448c858315da146c38a81090146329c21a423786863a3c14687570a46188c1de8639007e04dc55681630fa622aa114c011124a0fc41f989111d1e1d5c33541e580ca08942ab40658de60194339891280cb0194379822b06d906ee245852f0f090196008892508821bcc35d80290e1a1c4c4cf82371c022d9c01c826f04f2185412d806300ca06ec6be81e5026903ae11c871d0de60db438b861707d1034e4cf822916d2002a04ec1fb01a602741b280ea850b154c47f42578aa223fa087c3c1021d073e2f88d2f12be0b0a0e2c69f0d8502be1448b590d69027e1e08464805b0cbc3ae85bf06a62bec4898003124a249c4908d83005a02bc4888d3f013d02be19783f3128618745ca88ec813f244c1a9892715f62494001892108be1d742df8d83013e23b43b4409f86a6249c197883f049a0d6447f80a91c1a0afc0e7800b0a9a157402984a5038a0a443c5407987520eac142813d0f89000e1a98913124e0ebc57d89250fb6160400182570b06129426885a30a2212f435486eb13d21152001cafb124a000c057890e800701e43ed8003094a134448c891300fe0ebc0a28923013e16f43a088b5107e0de23a0c60b090e169c2f2868916ce1baa1bcc5550aba245c56688fe813f08544ab8ac880f31f6c00184a512262bec49283af0d4a01e404f883512c6180c1208489146d027e42885bd0e8101e657d892512260fc41f9809f1221000e57d89250d421f8c00186150b6e2d8a001c3af15f624943f18b4707e22f4c489891900f2243c3a9861b0d76182c001859906f11f8e0a2892315f6244c48c8079121e24943a986a10e121cac3f182110486363c5cc87248fc7182c2d3832f0c3601fc3f18835107625544398d370fe217044c486370e7e0a4448847e3865e186c03f835710a208642e0863704f60a44488873f07e60ea442988a70fe2204a3edc3af0217042c2a489168b032bec492845f12250ebe35d87ad15f635f2085c3af02160314279c54d11fd042e41a852512322084279857f119e042c40e43af88e6051449189630a6623f42a685410a7e23fc1d78581124a2bec39a89110a4a246446780f10216296c48745818a821604245878595da3a621d7c0c50caa08543c283af107613f44aa8c3a8f4f194c3b345818eaa1602353c6a70dcd191612985fe8b6702ec05c890a828b152c0a2455f849e08222a3c9b713b21cc42444145828a151c322432b8a2239a20a2c7a7028a181c33783250dde13442528a1d0776182c195891c828b157c0a288fe882b26fc23541458f4e105432f874d128e24341dd8917018a00244878325143a0cbc29988fd137e11ac1a481450657197c25085b306551f360048d028f8f16a432185c88e030ea41d5827d0e01151e2ad85470e97152c25245478d420eec48b85250f4e1d2c2a3891886bf24fc1af47c3862211823dcc90d122e1f1c48e401b8e2e006c59047af80fe1c8c484478b8dee08b416140e781ce23fa061c73f10a6239c1d483ab0ece09f409e813901851e262c0892485bf0b7c45e4785818a30a23c1c03b013234f23bdc9fb077a0ed40cd8c008d9334bc1a4846a834f217c4738e6718ca1b241fe81a687b70f6c47f477785e209ca3bacc170f990ca606f8134843b157c47f41d783ae23fa087c7ad0652043a064c3431c25000610e800101911d9606e87648edb09ec162476b865e24ca32cc0df03ba141c6e38a4b059912662c983e30ede1c4c32c4227844e1262378c5930edd01be268806e87f70ff41fd832f12761bc4326475f865e243a061c7e701850ebe10a86551112221441f8955075e33ba194c9ef03be0ca21efc2ef08d1078e3b18d5b03c50e6e1e08a88871b367c1ef40fb86da03641f54003890e0cbc2d3807f0ee208544288e39106a11d44b188ad071a0df42f28243048a03ec0014277873609da3a7c0910fc91d0e2dd828f0c6d03f630b80fc88530d047478368852b0a54483431f863e241a170c429120d0a96170890685370a9414d41318262241a1d3c2a5074d0a1e152828682df0a940b741f5854a07d2083c107120d0d1e1a38906861f0c3c48341cf839e241a1bcc379120d199e33389068e832d7c483473b943e241a165c2cb120d1cd650189068e432eb4483471d95e2241a387c9f3120d1bde51d89068dc72abc48346cd9576241a363c97f120d17662ec890687f30fe4483409b854a))) (q (q (ReplayFast.packedGroup 6 0x44c28d810c8723001c004846b08d20fdc12d8391000e002412d865d094612f40a283de87ef19742518009097a0514177839107bf0b9c1eb823116561614137439180721cdc13741cb800e08fc00481cb0f5a0c943768cdd0b3e0f7c12d41cb8cba00240e5836986d223f20e5cafb0376011c3b28003921a243c001891c808f072c2cf8046847f0ebc1c885c10c52128c27c8615001212f40a2862f07ee1b842cf84d70a8e2bec235846913de191400586df05ce08fc1f68baf01962c9c03346df87ae0fa4595464599ba094c033819b16ae0b9c1eb8231165609e42c2c0e919d617d2246c12f0202041403384890c890fde30a86ed064a0c4c5388369091a14442d1819d0b0a04cc24483f68c5f1854250869f0cfa16640cf8046872312f43a984f9028a12f42f08b670c2a002436f827104a6093c57d87ad07222d6411786ed087e129c2cc819b05ce1d54097851b0c5d1b7e00482bd04560b9c0758afa89f3185425e814508a219743a984f904662bec3d68325137a11ac23486ed09ae27bc1f684f3094913e625e865d08a21b7c1d7861504e2093c12982790b621d4c0a286ed15f616642cf84d708d2019c0cd81970eaa17ec38681f5003a1d1c4c784f900151d5625284890a82233a3a9c1bb0d4e1e2425246df897a0c9453886df15f6161c25086a70d3d19ce0dd86728e8f1bb413c84d700791cee2c086788ce7110c34f45f18886108434141299b2a178433981290be11a9e22f845709490c5618a86a68e1f16e45a044c38f521af219dc657008a11c43f042a98e1e28744a8407788121d1442789a7072a0cf43be828104fa1cea017c4090e8a20d441e883b109e25541ca83ab067a1f1c13e813b027204f467b85cf0cae0aa4261833b005e01da3a0c409109e269c2058395067a196c140873b8f6e22ea397c3250e411cb6197835c8e5724341ec8c5a8e430744235471d8c2a2a6a387c9170dcb14bc0a2433b8fbe26e419d8bd48d73020c48646b188aa06bc4cc43e1885619f20a5c21b051a0f840a583bc8d5f153c2c8451f8a3e06742c8445982921162302c5b70c3a1a7c30281af09111216242851a8a071a7c28186828d57161c03346a98b0219f21f7c5570dd505560aa83ee879f05541e743eb82aa0faa0f0c15503c115a60aa85688ad705542b543ed82aa0fb2077c15501dd016e0aa805a80af055402b415182aa05420bac17511fd0f9e1f388fe8abb157447f41c7838e23fa027c04f11fd05ce0b988fe82db05b447f405380a623fa06bc0d711fd05c60b888fe83ab075447f41d183a223fa2b2c56511fd0f4e1e988fe878b0f1447f43e587ca23fa1ebc3d711fd032e06588fe81b3036447f405580aa23fa2b1c56311fd052e0a588fe82cf059c47f4149829223fa2cac7710b2910fe3b8843e8b231dc42c846a58ee21ae2350c79912491a7e3c789248d071e4c492467d8f22249233cc7951249161e2c389248cbf1e94492461d8d5624922c5c58b124916f63578924885b10b4492442f885e2492212c4251249108e21189248b131624492458d8b1a24922dac6b11249106e20d89248843108449245838f0e24922c0c6a91249155e35089248aa71a9449245518f1a2492215c42b124915363d189248a471e04492450b8efe2492278c79b1249134e3cf892489431cac492445f8eaa249222bc75312491156396892488871cbc49243fb88860fea02fc73d00bd003e3a3800e82871c8c0a1424d873a093204dc3c7013510a606284d2831708540c542dd86e60b72098cd2f02610fde30a8ae0873f0e7c0184237866e08da1c5c60f071506d630b81b487d313c433c43e38eb625aa0c4c759031100ae115802a87c30d3438743c993d21cea18ec387063907ce5b381f286cb1d341b2438f86a61f321c6c65f14690de616b8c6a86d315e448943658cc632a215ac145124108362a48979018a245a0aec32f010601fc106892b10b621744b1893f06be0df44eb8952823b057439f83f3065e01fc4b1884f023a0df40498a4c80d7363c4a2885f1cce239c41d882d065e020c180892b056a2e7c1fe806b071a203208ec237151e04720f7c1ed159907ae0f581ef13690b6e16d8b0080030cc40418865107e0fdc1ac83570fde2064009800086c7399c3ba43398a92129218dc08311f90b4e3ce8924857f03040588948857709e41b6801d133d0a464738a0507a907ee37a80711cd102760fd84fb04d6027211cc4a1071d08de1f9837a809b018437b804d045a0b32114c37b05a606b2113c93704e1089649b82c68437383447f41ed928a069a0f2cb670c2a0a920c0c18113a90626148818883771e8449241af8b0624920aec73f1aed03ae19287ad0829034e3898ace817f02e405f8830814724344878d0312a5019619b8043035e201a015c3d51a5e0b0a014c31b0dc90056075892302ba3a3c4888a0100ca03ac491815d1d1e2444014890f066e1cfc1ea891307e6238442783a904f6239c441896307c223fc051892104560d4c00a891d005607b448b846d15c62bec492872703762ccc4b680d3015209040f2838283770194075892302ba3a3c4888029121e0cdc1ea891307e60f8447f80a3124208ac1a98015123a00ac0f6891715f6249438c81ba83db038423f8e6e805700ac07081ed122d00ae1a98065124203ac49180a302ba0f8447f83d51226) (ReplayFast.packedGroup 6 0x131419d43ff92922dc43a483aa87d3161c58543e1835e1a0a19fc6b9067e15e445b437d92420bbe307891c845b014c1168b67059a12f42e082c184ae1292133c5530cf9096e2d884a11736179c30e8457049717ec0258488847f154c2a6867c846b108432f846884430a241db420d878a1182101c24f0d0d070600281c083eb1414679419d80061b9c2ce86e882df03ac5cb83ed13de135c0b7410b88121c02076c945114e2d92044c3ed00b627bc26b89f6809706bc22a869e806b06bc003c4551329000e25e8145075e001c25286290c4a18ac0258089121a000c1a0803502161a7c2cd81af123203b448b8b2b1042143c06c877b025d042e0258003011224341a084551232125c076cc9501d900d622183e08007244431c81451246001c46f891d154200d4489873f0ece239c45388e1109e258c02584bd094a1894314861b075e000c004862f121e182c2d38c1b0e4e0cdc1f98a4d0b8e083c10b805f06fa024c2388948806b0224486804b000e237c48e8aa1075e12f40a28325021e044c4888b2b006a2e3c22981f48113012c0a28923000e237c48e84bd094a18943148aa1075e000c31c8215161e182c317404b828a248c00388df123a2a8400186bb15f60674486876b09f2012a003c3af0006001c57d8089033a2474085890c800f13cc2a1853f075e051449180030c72080c48786730886001c341890d0856083448842038a92245c27985410a8614fc1d780030406246422a869f0d06001c1f8890d018a2bf446a42038a92125a044c14512461eb4001863911be14fc2a1854909e6245c101890d000e06740444203818a25e448881cb128a239c292876712321ce420d84550d05072e4a982d0806b0514491873f006a1eb400186390b4e182c3b3800911c20c940e5890f12c611a447e833707e2191400b83fe83eb1eb42cd873b16b106760ce81cb89521eb425e8145064a044c0e58b2b0b0a197419c41cb828a128c19a826705dd067601a871f000612f431c8821122e15240ce873911be23f448e84a500122a845c785a70c16186c48783c10ece244447088e708120cdc4b1884f114e0df419e805f0b8e03cc67b419d828a248a01ac615006903a6250867c806b00d43d68007097a051419281130dda2cac2cf84a30c6a099c2f0824b04f207d400e8746806b0fa4074870d12fa00d400540e9833a189c314865d000e072c30a85fd091213b4387800b01d217d46e38a548397067430a89ba833b12f419c40078c4a051425e80070bc212942a4891710421b5431286cf028a099c12540078c4a12f400384a50a92048a003c6d50c4a1b3c25e8145000e0bc41338270800f144436986d10d9e12f40a285f90076019c00381cb033a04ba0e5c6d30da2168a003c0e101b210c4595400380061b3c36a8145097a18940e5826704e20bc400484a50a861524110855304b6001c1018235131e178211ac01506d22d6425342218c4a129436786d5028a099c13882f104f21b4c3528afb15ae25f42fb85f3094e17840fa84f7003a002a0e5c0030da61b5431286cf001212f40a282e7044203ac5cb84a509e6072c4fb803b058209e42f0823500b5072e17989bf0da61b440e5422f85e61a9413b812980761912001c23f0916002409482e7028a12f40018221064a2e5c31c8923121e1294486832f0a9213cc48b80c5045e1ce43b388ed11ce20fc453835d0a4a2ab448c891d1626185c459820b1a9d08be0758145083619141f684d7058227da110c90f124e244a094c3af028a12f40018267025208bc11084a90bc20bbe30b824b9b2e22cc5718990844312f4001822115f6373c33c422f828a12f40018267025208fc5b386dd0bc206d45718a750bb6365c24042218496088453886e1033e168a110c22f047e04a40a284bd0006099c004827104f20bbc01c825b040612942a4898f0441099e11985e1045508be0948003097a0514117424b8252000c25e8145008e08be30b82218bc20052094c003047e002425e814506d21eb4192822116b2167c37686170252178417786e284430c943d6814508d2129c2f08617046636543a382ef000e096a044c7ad0cf2108c3228b591695000e00484bd028a128c00182e706d21eb4192811301122caa089c1d707ae11aa044c00900060da419287ad05ce044c31586270b8212f40b583e900b6002c1a182210e8e082412586db04ce08bc5ac80890397168c0cf80668007197425e811309061704251823f028a072c36c86dd0db6000c36f81d30e6e2caa36fc4bd0946197411f85c103961b6436e86db0006161408986df0b451cde0708ceb1b8e312a36fcafb133e06bc64a8a488b0b051407589bf07bd000e0048145000616145cb4645884a108c0334585937e168c0b7819f0b09072e32e85c1094608fc25e814503961eb419280eb172e26fc37684d713de0f7c1f68171025e066c2c2c067084613e649183f7923a243450288a910e50f7e1eb8b2b0723038417241cb875e002432e8003097a044c2518145039616641c8800b07d239845244391868608841b68c95165603620e5c0470dda29c42d18afb0b0d044e0e586db0db2128c11f8009097a0514245811307220da400285a316ae067408c8afb035d0e461b48039000a166c0e98b2b01be063c4ca8afb08a9044e11f848b03961b7436c800500120e440e6859b137e)) (q (ReplayFast.packedGroup 6 0x2340dc8367177602c41fd82ed099601b444885291866058429c857c811b03ec48682d1124e24843f6808b011a21e41f989110726086c116800a81eb11141144091923a183c48980fb121a08d448e891301f6243404886470ed223b412682d0812323f4489891d005a081c48e80fb121a00b43238b0f0422086427d80f50122244207ac02d07260b44264891d0c8e2c3c108820b00fe1aec56082f705fa0c1407a88e111da258c432883f06c6254c40f82ed02fe022c12082490016186401c827281eb0c1417e8647083231940f18ca30c9a219c62f82ed035a03e407a420781f624341038235873a0b42103c64701f6243448b876911d221d453288ed107e21945878e1705da0d8c16841db859a0b140278053126e36ca0e6ca3102c106266bf83a70edd03a6250826681a713c449040c387ce1dbc14287f8812f18740c4409180fe0cc439f894311c223b44278865107e2f5c6d583590fda024404783f4805b2474016865f012e2ac40a2892101860f641358349078e24440e68b5901a6114c0748d030f6624320e6c097077600b404b8ab103b609ac0e6891c83b7197c2f883e904690736558865f03b603dc0e641db81860fc41ec8e150b660f1c4888349028a2484558865f040e076c025426b805a025c48e865f11fa09940618e15122226fc364872b079608540a28921018a0e1457440c38cbe12f432280c281d316d407440c38cbe1194061859b0cf1081e48c890d121e10cc48b41db883a243406d861c839b390c48c41a58ede35fc31285d0822711246bf85d0812f025c49140f788aa0f8204fc1710655025e04f80e5013e025c016844d0cbe1154341845f08ae12942aa8de28187119423181cd14d1027e04b891d005a113400482d10cbe23f44df846508d22a6469783250caa2484061891901ee044c04f8911034a245c528854907bd069639f872909c21d9c47087790b4e12841d0868308be047e52884a4822726fc32f84650cf224341f6832f09fe1a0c38684a10642341c1df88ab13f620fc5c98ade81ef248448e83c507ae2444486830b042a1cfc50a40c3937e11a41928a8506ee2dea04bc91d005a0024168865f07e2106c212864512222c2c034873f066e076c04b891901ee1ca425e811304d60f5432a8527122e047c1c182410aaa030c3b38339114e238430d884f0e02110c2d3860b188505661d483ab04fa0de409c8206823f2114061411387b6044c4868d03087a234c2f1409780d2244400482d10cbe12f4151826b07aa025c48b80350916063a04bc655066e1cfc05d876711c223b4475884f012e1f4c1d483ab034a09fc140827d12ba1c043ef815908ee1edc10b811f0f8109ae48883370e7e243468183ed00fe0e7c41a894512c6213c473837b07521d9c3d381f105ae190403c41db805a191400488fd090a2474016844d0c8a197c2128b0b082a00ec20d89110e7e108c19581db015224846c181710ece239c44188a70fa209ac48b8a2901c200d41f6888b0c01077e0ef87828a030f545c7444d889a06bc072444d8b0e00b432f844d005a161c28081af090a1912280c65f0842034c54c448583be1e0c47e444d953226fc47e43a18942115c30e867c85ff03c407b86b11231063e2aa8549094a115c30e804a813f106c04f40fb802a23f206ec3a1116d00b606e83bb05a200b4489837311fa0da445b402d81ba24740048605005a24340708e6d19d6141c0b58ce70bea23341f585110b4217e206ec2ff01f6244c48b8533028a24841698ab1123a00244878a490096107430e8887121a316c1e6853a800b001406e818e870b20ec4aa87d885ff03ec4898917123a14cc47e814512420b4c55880150012243403f821d018a243c4938acd106a22b474c8455035e012c341868907e2107446a861d01e2169c304848481f7245c41089170c4e3a6422a81af164a14241c28913123a248c016890d126a03ec2848385035e115422689211afa076c025868305fe16042a986290869113622a81af0a0211cc32a8b250602183c226862f0d121a82280cb250e2a2724280444d87e20c0449a851311da239c4328883114e11343e881a301521d94195899f194e002a317cbe90df22e3207dc71309fe03ec73640d58aa60352313c627123918a6245842a83b7076c5a5462782460024302431184360c4411080668c0b0054486802d924600b448745f98b3610b42de86788a7705141698ab108aa06bc02586830ab60bcc3eb894b0a750bfe0d7845509fe012c17f86828bef154c36145f58aaa0ce22f9c4570aae012a2cec61d0c6d110e25084570c090e4e27f814a86972b941d442ff85e610bc033425190be239c2bd8bbb05fe193208ac4ff085a1aa2069c4210cbe017422181cd16b20944405839301a60d2c2f881af022904662c38118825b1dec096458582ce1e2a0f3c3ad146210e208ec39d03ce047406387b082970d340a5409b8ea2026c224457994d620122b4c3250225066627f86790cfa11540cc45218a42286228ac1d500cd12f60ef8c2e894f0c8c32243a7874e15a224cc9fb02e905b6118837102da1d92188c4ff085e0c42110c4ff085a0882241c4f109310c4610d85150771008616482c50042015a136c65f137e00ec3228469064a2c2c188826d04d2161c33c89cb0d6627f422b86828863128432286a7047d10ae2c38e1e8677) (ReplayFast.packedGroup 6 0x1912106c3d7040f23f45c78dbc837b14d4016419988c611ac0ea864482d30f646588e8913a233145e6415b864a153420d84ff078a056c233870d113a07541db81990a420a4c0b4418d921a0b4400482e71591056e2a684ff08360f1408a84670d06064c28a4085810a060c01640db8ede0a143374085923a00b402480db010a056c49082d1031a1864297891706d6038422d8206831b1324304864b056e244419b818d12461cfc2898cdf15862f9447088e9041e085c153868b109e0cec255418d83a20f5c23284a708d5056e2d3854d0736248c488860b0caa1cfc3b388e7114e306c55685c70416368448b408581b601241ec84d301ea063404240f5837a118c527846481b7243448e80f51a0e229c473851312460124269890d01ea056c48e8d07114e232c132891101b602a4062891d0c12192c01684c91a3a1aec30c802d040f245c2948d3503c7339c6e3827882b7247468388a71196239c3258049005a07440ad89230716250c17b8911083608320e6c38b1245056e042804881eb24744868215009200b4490860b00ba0b442a6852f122e03d4491865510e6229c52b88e701521d9c39f89110836261c5428067022a1c2c22a86c081eb2474486802d00920c942a6852f122e08545588561039a306c31c80f50a9e129404e850902b5027601d8063122e34d448c845503f62d0c2dd8a9504de027438d41cd923a00b42978917042a22ac41f872d015201242a68325005a2a542a7866f01e906f621285790c8906b6078808c831b012401684d315620f64658881b031226ac005415b80ba07643c140c388aa2ac42698323161619140d640a787ae39b2042c1d109a6385423284a70e4101260248912808b011426284ae80db0acc0ad83ac809301b40428049005a029c06141178d760df449184c91581030e0c1852f122e0dac54383ea814f029c03ac07511f9029e0368085009200b40dc891d014e0c0406b891701c2368c168891107e628f2053c06d1242034c06b891701c233ac08b831314e2030c05380390ab1029e7368ab10092029c1b6870d0d062a0c09a40a7926a0d8417c8101031a029a061c921018629c20d6c58d0d05030e0cd816d04c609a4061416d833606440954117805a248406980091cda0f3408b854f0cdd045e55881cc81eb15844a884db07dd03a6529827681cf12d426d40c381a62484558836d0e1a267c01c8275025609bc4f486d70cf901b60428049005a2474061892300da0b42061c90d042a06e4168839d1b1e251442f8aa7121a14bc48b8ab11242034c0fe83cf018618542a980e9076210bc1c68a710a9e0962061c92101a608541688d8f106a258c1ce8ab1091625442ab81ad0cfa1a7c1f8842f10f207dc07889ae810b030c3828913121a020c47e891d00922434061802d01ce159448982d1073a214441a89631076255427882151562245c1688b85094218542a980e9136e1a7c1f88091033e21e453880f101aa12d426d8085167d039e06185651226012449087b90059030e024802d123a244c49182d10012195403680c3104223f41b48917067e06f4073816d122213fc287836f1ac208c449a8dad0292223407a83b908aa10bc08b416d87e61cfc39940f589fe052438d83b9077a10b4319829c818700b44918e570092244c168891d00da036467580d902da338a046c241070501b64868927065e34fa024c02d00da244c024808d1242164c27885f716ce120c55882d10012243449380c307a2244407a8917039b15844a885570dd6136c030894b0cfa19e422a81f681eb1c9c0dc8acd018a20d441e894512c6202442f823702be0594223824502722a4a061c6f11241023649084f11562030a024c2d1122601b4024831b121a08ac07d833f0c3d0126489802d01ea06e448e8015121a0e74046860904aa0124126889f02ff05fc0d6c52908aa24620bfc48b099214a42cb8d3516aa2462024c32f073a06e40628af5159a30c41f983fd107a20ec182880912ea25540af86490fbe01243fd847b1d2613f2046c015121a244c01680f503720dcc0368ab1094214bc48b817f12a216dc30e808d0e86244403883f30faa09044b989f103820d420bfc54f0cf503e61a7845881eb01b406ec565122e035e297802c8123035c065800a811b38ac04b406d922601b403ac0dd05a101b64918913005a2474048892101f60b444868927065e01fc297891700da03e432086530b860d5c41a883d128a24fc4b1889b10be239c6338867158a03d422583f107e61934488807509fe319c168860b0942154c350856f1866023207cc0fb121a0b4419789270ed203e45f1406d8a5e01b448b408d90ce21744218ac501ea112c32683f300d22444188821b045a2882036c17f0ca6190407d890d05a2249c47e892116ce06b447088ed11d6258c432883f0fa6226c6c789530432084404681b90af62eec15f83fb099601b40e641ad8ca619041688c67035a078c6bc888104220afa0f1cc670f7e224c42e8899182e2b145dd864d099614a42be8c32835b28044888c670ca6190431c82d114460e4c10d81ad04161274166808b00a6002a0d6c7630df2319c433807f065e38e4440846d10ba210c56280f5089619340348ad3062105fe07d890d05a2249c58780f981f62434108821905a2249c3b488e111da23ac4b18865107e1f4c44d8c1712a6)))) (q (q (q (ReplayFast.packedGroup 6 0x26ca020c021123a169c0078c1b1146229c427832708e2011201fc9230dca248201bc9210986245a016c03f0616008401f8921121a00b44918739123a1954168804117ce247401080111226075c23983af064a11ac1e2891108d20fc439c8655065e085403f85cd0b56012405a80c70f761ff401b884f00ee0eac0c28b788093085432a8858808313e4010403f921a00b449180210e720b441978011122624841928009123a01fc4998a0505ce238447688e703a2213c4d3883f114e33bc297891710e6185401f8911078a35c44f7803b065217a201fc409072a103432d840b075639c41408699011e050440088c2805b0084008891312420c940a287a91c2a1c8435e80b2804306f4010804101f50086486802102b20104024802d123a00fc02686470ed223b441f839f05a10136004838f017206cc490890f0146153441a883d128a2024473852b02be246409b845500da244427f841b070e19ac18f811507721a0c0c9834f0b12019c0058aa1009901b605c81b302be01fc39f80ab12f204f425686390c8217dc3df85a70ef214c43f2405f82ce0ed201fc04100920f6c0108159005a247401f891108360e4c69881c703aa019c1888289069e0ed42c2800a807f00fc490864707b6110439f83311286238447688e911d6258c427883f10ea226c0368d310346071c0ea830d00ce002416882cf066201fc0518d03178a02b405e83570416084463084cf00be181c3048baa80db0f6c1f884210c8a21dc02781d5026e05d405480a280bf034416d81e6807f0f6c2a683890331008603d890d11fa035c0248159008200b448e803f0d7605643ae8041009234bc02f891108360e1c69881d90dea07241108289069e0ed4316815116b6008202fc049008234bc0168159123a191c3b488eb113623a443a88e7114e1d74220891705de073426482d50d8a017c250806d041606a42cb856f0a5234d448c851d010201c4092824f04dd01b632388590162191c42c863b0b920304036405f85de056448e86470ed201240208d2f11ce229c47088ad0d7601fc2d38cbd0c32171c10582710482123a01fc92105a200242a683890e6a244401f81a303b21bd42c0805f0c0e185403e863902b501f62d3873f00fe1d9c47088ed11ce1de43e988a71a6e1724105821100fa0d540af813b027a1ef429487e480fb1cfc3b388e1115a258c197854d00fe25e405881610f7a09043fa872501fd017e07386ec807f153439a8911065e03d41c4807f08d20fc43228069007601f430386150b4e017c31c86410ca604e44018835114634dc62e835d041608441378b71126e058c01f82c68273169c39f884f115a1de41d583a9027604f409c8283137213ac122872480bf1cfc03f876700be2384473884f114e0eac1d485c70b9204ec09c847105da0a0a076c46907e2191401d826f035a04ca03ec0e904f20af42fb407b8082012401680d707b603b42a688fd122e34bc0e884610ac61364322804f0f2d00ae1158d2f07aa1b8c235841b0c8a0f2403d807d005618ac0e7416181ea34bc137803b0c8a11a437a858105ea0ae40adc6eb168a136a0acc1591246010402484d315620d1a0acc92302b202cc01641598082012426986c90cc20764322413587b634bc39041138a6223f2076c3db1a5e0662042c4d3124502066e38ce7097e04d458582e30de901060168183008201240ac804106a6046c0248441005a021407680811242044c1d2884d10d6212c48e864b056e0b4449189110a261cfc19b88e111d2213c43a837d022e132418b8be505f61014591869c82270104024811302b3035c48b8b8f01c2117417241138226247404089210c96010402480ed010a00b415b82d112462444289873f11c223a44b1884f10ea035c48b80e1153e0df408b84c917ca0c5c17b868902b20e8423482a1129e1bd20acc33707e219140ac89ed0701044e0208049005a083402480a700810206020804901da0214250802d0a9a154c30a83250dce12d437683350d4e178421880810d3e16dc03082790b1e260449a40ed808202142508049005a134c55883d905520a1c0d2867d0d3e10940fb898102d206244f88343112d03760e3851481ab023c29e4041921a037406a891d042a02142508049005a248c1688655065e010448884ff083608fc490851311da239c474883f114e21d41ae80c101620df408b84c90c76172417d86c500db16ac7134041865e195410a873f10b21d9c06080b111c223b4474884f0fa620bc036827f05021eec19d83ff16e210140db804102c1035606e891d121a0854024802d1246195406a818d107625144aa88e7128603b40d840d59246247432a82d1010a012401681d101ae245c51180d506fa24842648113122204fe20d83c508c20bdc5604113865e085432a87c906ba046c39f894318a22f9447088e705f60c0c42788a7056218ec2e484750d3a16ac46287ed0fce04fc20386be81ab0214024802d0a9a18542a9832501aa12d454a84da81db24440ad860f12410376042804905522ac426980dd1222106c1e383a10225037648682d101ba08a447e802d00120b9c2988917010a012415484d301da0e844a840ed923a2484325808500920fc4322806906fa0cc410a835712b203b441a885312c60564301422980922ac42698085005a035c48b85291232030c4a883a1013a) (ReplayFast.packedGroup 6 0xf6c6988d2f0012015420b89ef01220cac02784991b39009e013800a808701b449140378ca600da01fc963028627e448c403195d204ec0c5402f808600c435d803f06fa003c010891d137e01740b5802f0f5e01b46c182d112462434197873918e62384473884f134e229c03c891108120e545da8877096204ec09e818b14de00dc2e480c117a101e6010800f137e01b4491873900ba0e1c69883f1082e27bc5c181df07f207ea036c7ab0d9100fe0108011007e0eec491403f801e244c280803e80ab052c311875b0eb20154252403f921a00c4010891d18e623b441f82d111fa0e7c0b5403180422bec0078921007e1eb4018855505a201b448e87ad001e04d4254873512220cdc4868b67137e11a41f8802100ba1ebc39c85a70c16122c03e8919090e023c45188e11a6e1d9c320865300f21c9442388af01e21fac097825d03d201c203cc337048a090c03c8bfb1779023e243891d0c16169c19b80210e72003c42788ad131227fc39285e509d2139c310824504860b6c0c58cf701821bf203ec7ad137e15540078b6708d21cd402e802109da152455084a500fa26544678d53021210fa03ec00f0042067c2cc843f05e60c3a03dc5c1038900c6490800f007e0b44004850100621eb4007855500db152455081c5094900c6486832f11fa340c01087230f5a003c5b38739123a13ec2d3860b0a5a00c40b5839f017220d441e883b12c6213c4c4880912aa34dc03689110a2e2edc05781a3076a19b409b8aa480db102452d8d7b00da0eaa018c91d0c16169c19780210e72003c1ed8387006202e448888351076100c2048963109e255426a8603075634dc036c0f3048604f42f7403180620f6a026cb130a3e1462020c06705120ed2017c05d192a0f0c07087190d8100b61ec8cb116e9005e1e38d731a820a7a007c00f004200bc39c891d002e1aec1be80111226192c1688723005a2e3c00f83c114c2244447088e708120cdc42789a7114e21dc1d4833d09621034205813b027a051c67b8c51054e3602016c04d005e0b44004800f0042247400b86bb06fa0044489864b121a010410a832f0f92298467788e111ce02a442789a7114e033456f85cf08da11c423a816b10f600b42a4855512221294010801112262a544f780390382339c005871905320652026c02f05a2003c0108739123a1d7400b86bb06fa0044489864b099201344868b8f003e144c1e0811711c223a45f289110606213c19d868d066e042a026c00f0992008439c891d0c960854286832f14c21f2462886ff0b5216ac47088e719de0bec18189a7114e15d42e7847108ea2df443380d50f6d00be00b892300420044489804d0776003c2648021002e248c35d837d123a192c48682151a2214d447e806d005e24443a8807d0b92169403d8071069a27c4696407d85a20cbc455883f00fa0d72017c91d001e13240108d1105a20cbc10a80170d760df40178ae900fb02a403dc52900ef13ec01080111226246469a808080db370c00bc91d001e245c00b80210e7201dc486852f0022244c32582d10a6614945308a1500da23f448c88e111ce082c4df8049109e220c45383430b72093c3e88209015209ec1b8839511b501de10a8a14802f248c48b80210022244c72b807706a614cc00b407785a2245c007891d121a08543ec832f115620fc1ae80c5043901b601087230e72003c48e884111c2269c2d38cdf19922e0c0be820f042e0c0c174404d87b22e3a020c021123a2434173876a803f0f5c07140178e56248a007c921003e010c03b8917001e005a01bc47102f61d9a00bc3250c2a25f42b68ceb0a0e371c15d400f80da247402085a7009a182c00b8021003e01dc48b80430caa00dc1688b8f021e244419b84090522003c45385c708e20c9c42788e1140901de299804c80db00dc021801f0f5a15a2026c04311fa007c01b89bf009a0e4448b404d806e007c02089bf0042247432a8a0511ce229c556897d1d320126379812f0eca0414005404395f60082020c037007f0ad4491402d866e10241ca802d0cb500de490891d004200fc0208a0511da1f4c47089a7109e00dc47e852b03660044489801f05a21c8c0248917171e0f044888409015639c4021833d02ca02dc02287bd0b4e1d3c3bc4049806e044a022c72312220cdc3a04041803e0084008891307ae00dc103403f806e008400f89230022244c1ec87a9007e0024192891f08c6026c0c8843f00c6078201fc0db0e9a159a01bc92105a200dc49180210e721d8c47089a70022244c00f8325007e25f430a86f30a5e245c67581e2807f0c94010891d0caa169c01f8917171e038467583c11222107c0fc89190ade39846728507126a181c15d403f989e247201bc11b00420044489801f06a61caa016c621064d007e0108037123a24341688009065e007c1738932803f0104486802d006e0084168832f0022244c49083250eba05bc010891d0e7200fc32a821500fe29b447088ed11ce23a441f88a719de0304058833b008a007c24a85cc808b269c010891d0b5216ac5e888950f760b7c0df4041806e0fdc010403f8caa03143b3897719dd00de49180210022244c01f8037078e244448b802105a210240088913124224341988745123a0aa42d38145005a085403f860b005e1cb405480c10082195c321832710a6229c40985cb09be)) (q (ReplayFast.packedGroup 6 0x58c0b780bd0a8e002c0388a950919051e0f3809b82c605bc2a48050806f0114487803f006e06d40678529123210dc25f8b250a7e164201bc163124205bc10785950e72059405a80af0136179c53084a30c4a23844d3856b02c605bc05e8547001600dc48c8489199628fc2fd891107e20f140a4889c813705bc69782e104e224a4129824f03f62462028c0b500a2043a022c739007e010c1a981630d761854103890f065e051c0db820b004206d4045809b14da238447689a7107e0d740608045069e15ac2a1854509460f8c4f88437091224a42b983f10d120efc0ff85fe813718540b181d104ae07940de8211013506b642481ac828f051c010816b064a06d40758b97019e2ec41f6421184be23320dbc32502c6185405e827104f22ebc127803b0dea002c03380cf164d00fe4918043060e00fc105835b121d00fe021890f11fa00fc58d839e828f000c0a3403f80860c1c0db890f065e23f40b182111242193c53088e102de02f40b280b5015e179c3128547001600fc4888149069e0f14155421182c6185412b8190836f248c0f38043121e23f40db839f128a239c5308639039900fe204803e836f06dc0b7805104ae043a064c0c90015003e136800e841f38bc007411d94ea003a008c0110239083612d800e840f08e4007401b8036003a100c365001d0006008800083fb0a2c00741f7920a003a07ec0fd001d07ce5d1800e83e325b4007406f80de003a064c0c9001d00ce019800e83d3267400741e79c5a003a0f2c8df001d078e11d800e83c315c400741dd8d02003a0ecc295001d073e2ec800e839b1b3400741c98bbe003a0e2c6b7001d07066db800e837f1a1400741bd8826003a0dbc6c7001d04c6098800e836b2cec00741b38402003a083c107001d054e0a9800e83630c2400741a9896e003a0d2c479001d065625d800e832706d40074191966e003a0c6c0110f69062e571800e83130b2c00741819166003a0bdcac7001d05be309800e82d3265c007416593a6003a0b1c5b1001d05864b3800e82b7253400741598cea003a0abc96f001d053e4a0800e82971fa4007414792c2003a0a1c157001d05060f9800e827b2f1c007405180a2003a09dc693001d04e6213800e82533a940074125931e003a08bccbf001d04560ee800e822737c4007410f9502003a084c971001d03fe6ca800e81eb365c00740f38ce2003a073c665001d038e5fb800e81b7345400740d79956003a06accff001d0346612800e819b00442d740c7956e003a05eca7f001d02de331800e816b176c00740b38446003a057c47d001d02b62e9800e815711fc007409b8baa003a04ac5d7001d023e2ee800e81031144007407d8c2e003a03dc669001d01e6119800e80872434021800f01c216c43098a7f15c62a7c0054043801e16c43098a7f04663434127856d0aed00de0078a2303a212fc0978e691616041412989708063003c3098e2d1a5e09e40948468805f003c25085b10c2208e44dd8752804319dc00740118b7e003e00480111cae243c018802115f6010c008800f1a5e00bc1a481fd00f223f430c85291a6a023c0f1402f80fa2434197891d0062169c01087af005e010c00889230e7229b446888e111da239c26f884f134e20fc453839f11fa182c69b807b1222102420583950cb607e41d586950276062c01b889480f700440108afb001e34bc1c3880f0b2a008457d800f070e34bc407808101be01c4146807b029e2a82040c02115f6003c69781e319c61b6432c4031921e008403e890d0f5e00c4008892300f223f4696800f00422bec1a48d2f09da0204047c071043e199c4a84031865e2474010802f00860044007875d0e7229b447088ed12c6213c4d3883f073e23f404789110812102c1ca8ccb0cb607e41d586211a6a24642b7813b0062233c06080f105b607c41c1408f80422bec00780110e6a0fe42ca8d2d001e07946d6802115f601c4040407d80422bec007850080f70a3410f82c4805f008457d802f00f314d40084077809e0b32036c5630581017e1ed81c703aa0c344f780670512017c164402f91fa017403b88fd00da00bc0e8800f07b6004401080fb1246243c48681351a6216541f8807912222474305832f0022008439c871f0b4e280446888e111ce258c42789a7114e0eac5d28ccb1ce234dc0c080950fba0e0a03cca2303a20f6c4f78257009e2a841d9817480ef1594017406d91fa004472b8a2300ee14a4008404389f600be72b8011805e245c41080210022244c00789bf0086003c00a890d123a008439c82d100120cbc03680c500f2244403e808f124211cc292891900f6169c30585c50dfa138c27282110432026c320881481373adc3b3407b801e00840088913137e000c697846900f61cc430a871d062a134421f819b033e2ce2047c02108120cbc03f891d0c8e31cc43b88e111da213c4d3883f072a102c258803080fb00844888409121a0314197875d123a0044489800f0f5a28046c18a6f11c221dc1088219109e269c09d839505b6196a03cc00f002a243403680c5004200444898739137e247418e83991082239c44188a70fa101b60078015121a0b4419780210e721d7403f8011122626fc48e83db026a34c4075839907e2360c02a891110ee250c51788e10a72061442789a7072a102c2588a150a4a08444154055937e) (ReplayFast.packedGroup 6 0x243417380410062000435d85950d1e0b9c491890f0e721324306804307b600aa021c64f17c900ae015869b122100ae0f38d2f0056119c4f7806d009e0622015c1e701ba00ac0b3869680830b9c48680410063248c47e80b90061010649082e7121a1d7c491856304ae3734252820b01f9009601280ee807f000416881f30222244201bc2f10d4900c653688ed107e2072017ccc1000100ae1e2803e80030024000401d8352031c3b7400180fa02dc03e801d014a24844878001122e248c01589130a6623f4017804101f600c41f58e6c8063248c03e801d014a00ac4898001122e00bc4908533121e010447e83410002058c0b780791a9a0492017c001122e14cc47e801d094201f40b1802f01b205bc03c80431cda00dc19580b50576122425c80ac805f01f401780310aba1292018c01d0056244c491890f00fa02944908001122e2434008891109fe249c017853309421874018864f06020d7c035885d04260574090844f07e20ff440686a1006e01a43554031803a071404b402f924601f400e80a50056244c00089170a662484487849f094600bc0188041921a249c0f7403181f6179c021402b80fa0074015801d00fa03ac02489bf0cbe1284018804100a21a0c23284ff07d90146212841b137e197c0188b0b07da1052024c0eb003a01f432f84a1005e157435384a50c3a1a7c020c16f137e197c2508163035e161c2448a990aa217ea017c07d09e5007e3d581a90a96035c4a3401d80fa02dc0178afb00fa058c0b78079008602d400e84b900a20f542f386250c56032400f88fd137e012437984891a8e17ea00fc90f005e2bec0f98911081205bc0b1807900a20f5400f8001122e248c39c80430c721d9c470884f11da1f4c05d8065001a0492017c90d12462bec4878001122e05bc0808041005e244404d8091140225dc06a409188120cbc39c87230142193c46e8a2f10ee23844768539030a258c42789a7107e0e5419e84b108520d741098439012605f465a80cd104a0de2017c90d0e72000448b8afb00fa04244df802f0c9e1d84476883f01aa0f14042855d094a02441958e988123032c04881b5040503560b7890f065e000448b8163018a14941ae8919041604ac25f80d5024904ae0b78b0b04f2053c01d8a06805f0e1c0e2802e8213243c4868001122e23f4084864f0ec225dc5654109838a0732020c9230e72010457d409b921e10244868001122e058c47e82e7159610cc41a809b12310106486890f0002245c03e84f30a8214fc157852505ce24643988b250a3a2714020410180fa2bec490816f07320c94037800102c6000c09c40eb8002048a064c07902c60d0c2af40c78a96035a05bc00102c605bc0ac8139016e1d2a05ec7ab03b100ae021816f02c601e405a84b9014a197c106802a803b01e40b1816f016a00041928125003a050a056cd010bf5029630a80a481131eb4192806f01d62e5c0c08088814b02940b185530376069435340a58942058c2a981bb049502860b7800102c634bc0f382a50249026e39882ac810b105c3e1408387a606c42b3407d8002395a028c0c7199a27741a280d5001500de25085b5006d010e03c8164805f00040f38d2f005e073a020c16f03022e74084403f83aa071c4f78040805f10ec166400180020eec01780510002035c250803f0352058c0b780c902ca05840a981b5021e0d3c021402f80a2000457d80d702ca06d40178d2c80a3153c00040438c3a18dc0b1816f02b60a6a017c02f019e1cc459284bf0d5d00fe0ee8001807e000201bc25302d1000600080371246243c021835300a2244403e892111ba23844b180831226249c547408382c6010c0b780bd005e01fc19780370942020c0db85b5016606d437a81fb00e236b424481570482097c09580f1014204041c1871b00ce0fc42858a84810705bc01781630bf617f44db848904a607ea028c001006e014203ec4a1005e058c2a98615040e17ec2fe86a7091213b44f8870f05360d440678b250a0e16240c884a5015a18da028c07d09fe12840b1816f017a01440db80b310d101f627f84a10aa61854028c1630bf602f44db808309110086057856a8003051c487892300860d4c01b802112420144488807d1226249c38184fb02c605bc107800111da250a028c0370942058c0b780bd03ce0fe402883e30015020e12389f080fb1284017816302de02f40f38d2f00a209e413884ef08be00ec129824f0e36191403386f500160294050858b034100fe0fe802e806f00bc0fe8036805f002403e802f1246026c01f80850106153c06b408382de05640ec84a102c6056c224829b010503260b1816f017a13bc6d680d702b5026e017892300fa128448681a902c605bc05e807902ca052c05b810f09de13dc06440838352058c2a7859d094901f60c38036805f1d740178183008600dc105807f060e243c01f88fd15920cbc32f82ff106a063c4b1837f048212842448156808b01f4490402f830600dc02284a102c605bc05e8d0d016a093c0578dad001600bc24486b10d4e028438d402f82de12840b1802f036e17ea022c183013500fe47e8083122500de57d8923007e058c022890f124200dc4df816f041e298447089a7028e0524344865b122206dc05981b500e221fc2a48a950aaa019c35684a4836f05bc0b18165016a189405785e68293))) (q (q (ReplayFast.packedGroup 6 0x7a2007c5130c9e23a443a8c54800700240158003002e003c48b8e99000200ac00b800300ba00c400786bb137e197c245805f0076108c012400f8002017435d89bf0cbe122c01a800f03be04cc04c8119098100ee0d7845514a22c4c595403180ba1aec0b589171d32000432f89bf091606bc02f85a30982108c043809f033100ae47e8de30002000c00b88fd091600d407240038012005c2208003121e243401580310076010449187ab0ab61aec13283bb122e010c26e8e990f5609942ad89bf0a9612945bd8a99087e0bcc175820080870c8c081806300c210fa020c001121a1834347811b00fe1ce4669864f008623845f584cd098e22b44d382fb170610440e18041122e0abc1ba80508083000439c8cd311c2269c5c1840f082201fc347877311da1f4c473832f0aaa1524252861b176614dc29c881302be16b40608c848077243c05e89230e720cbc03f8a6d11c2269c01d802f122100f619988f2807700040f38d2f137e0e1c69883f113de2e0c01d88a111f206b41374031802e000c0158921009e00c2015c001121e26fc10e89230e7200ac347860d007a334c088864f11c224445f589a7078a0bdc5d4403d80020874491802b0e72243c4df83db1a5e079c698805507e224445c188f911e621544718395009a2982015c399124201143978171064a2e5c037802b137e13cc0ce84a50d4610fc0cd812e8063010449040038012000447e890d002e122c48782e70006248c0a2821d0f5602fc00e8921078e244400084090e8a1a3c03f81cb05ba235441a891901e2269c3be856f0a35000e486890f05ce23f400b80650062075c02c89210006167c0fb403180ca0b9c48788fd121a005c01e805902d628cc0338069122201ac018403d80ca1d74486890f11fa01b41cf883512c614b448c8123000224841928017008a01bc173890f091600f402d891107da296c5db80f1135e146c0cf857f087e07946a984a480b7005c038805b13dd01c60008017064a01bc24580030a9206740fb84a50b321d643188d090a36266c1df403d92420c9402281e7010204ec0a089c109ae00f2036c01702d6048a02cc52d00b1019647e80e50002005c1cc82e7121e23f4486850900b20194519806712220f140348d2f03ce076c035c4f3038901a666988ed107e028a033c8ef005d01961cc850902d601660008739073e20d44a28963134e239c5d3814d00b1017e0d784550a321c4407b40258002156c0d4848b006a06bc22a8e690a0613d401281f5022d01764df865f12422be432f864500b7135c00181f6808300041c480810f5a010201ec001015603f401e87770d490166633863d18ca223a028c4910bd5013e0a28045011101064df804503ce0174373804108d1013631c876c809302cc0c8404181fa08ba00bc5290306010400b852f122e00040d4848b123234d422a80c3135e265408a84f50b1206d4005811d01ae2d0c38d813d04de08144a88505024e08042de8e68808300040c1804109921834486807f002e122c4918049009a144c32788e111d62b04168896311360bdc197852f0a52245c69a8919022a115427a8995036a002c2b78597034603b42c1852308c206cc1f6404d8002012424581e71a5e14bc29489171a6a246408a845509ea2654005858901ce0714252828f0d4e0b1c04e80568093000449180490c9e0744264860d09160134488873f00862b0c34482f70a5e14a448b8d351232288c08a825708aa13d454a8e690ac6129400586450d4e2d0c3e5404980120122026c00103a21324306813e8093000469781e703a20f6c69886450076013c13789370585010600b892103060174020402188aa2654283853f00410106000854d008a0c9402083dd0b021bd2020c0010a9a0114192846907ba155c117403180be0f6c35a8d2f03ce01dc4f7402b800207441e2808508c208f413b40178a5e00240158183121a0004020868f122e243c3068529099200c419789191a6a159400b891108121d1401788c711f223dc328863f10aa21d408583030d95005e0248071002e2542024c001078e122c25f8a9512a20134033870d052d01060008921008a1ea403d83250dde12cc1d14031800207842b283490ac234bc0f3810701b60b1402b8937026100ae48b800100561aec34785951246243c39c8a6d099218344708043134e34bc1708b8280570004020802b1242011419280311246243c53688e1134e01241f689110102079c0e4865b074639ea024c529123234d402481b510fe0d3c08288bf119e15142c84049800224841928045091609e4138803b126e27bc026817b0e1a1c1c2b58545077d00c6000802b008a248419281810082243438f848b1246243c39c8a6d065e23844b1884f134e14a448c8d3500622444204839503f20eac13d856f026e146428d8d09117e1c2407881b500160234104403180022484022832500620604245804d0e121c34103805b074615ac4fb89ef16610106000802b00821aec2ca813500920f1448889230222243a024c13503a2288c390846516160c8c0b68197007205d42b1805880830004015890d124201143af83251246243c39c8041078a24442b1825714020e8c0f288e10dd2269c586404180020c940c081d1144635c41f880e9007627bc48880310ac6280402c88e1148605d2018c0010102079c11382c48057) (ReplayFast.packedGroup 5 0x4e48b8007804e005c001801b1226243449180130152288c01680130036248400380df019e047402281b50a920642009c00900060004489892300262434003890f124e00a4180864f0c1a0954017808b02d6069c01089b1128a03042008816805f0004001801b15f6001c48989230026243c014848b006a249c547891109fe193c18086bb0a9206d401780311b5a05ac08982d9007226c40aa862b034604b2018c0010006006c38c871515f6001c24580350936144408982d9025e27ec130819b185500be00d800315f6001c0b58555022a0554252800b1ae60a7c21781508053000c000890d065e244c4938923002601fc57d800702d6069c2458945116200a401a860d06ae07ac48c4029800624341978913124e248c0d38021128a0304058818d06ad004e001801b000e152449081e515f635f4022801301c6043c2ab819d008e36a200bc0170035009e00383ba8027001c2a480fd0322043c5f640078036005c00080031226001c0dc802700260c0457d84fb05a2249c2bd8863113605fa003c0071b85004e00180071246244c2b2890d05a2249c0148013122100a60f381e10aca0f444a8856101b6062433f831900ad004e000832f03720fcc6d287d510ba090c49f835712a6004c058818c804f000c003892315f62484069807b12a215842ab80450051001e00d80170036000c013890d1226001c0548a23005b0b44010c92703da254a003c0030002244c013875d09161834264852900560084003402b8c9e0c0456040078006000400d81e709162bec27d89191a6a1154003811504ae158c27a858d0016071425286f7051e03cc0b982c6804f006c01380a91446037c067811d0006244c490890d05a201140da892712a602544a28251010100860018afb09f6246469a8020804f000400d80030eba13ec490890d15f601142458529123234d42838455004e02bc0bb856a804f000400d848b08aa13b408a84f504ae0474024800a804b046c00dc0750033000c489400f95f6000e00480010006122c0078019003626fc32f802d014e007c48c84970006005c00c401f806a00ea00dc019000601e407a8e56803323f40c1810d0002003c24580351bc5003e487800f0006006400f89228033000400181f3122201e400c802f11ee21d462a8639003632c40688a410e2e0d14013808e8037003c4914019801e000c49181951241003e001800f004a00fc00a400f8006003c0f98911121e00f4017400f801e000c49087ad00f2011407e80ff064a050c01587470032006c0f8402b806e0002007c001030600940078015000500960008003031601e4490804503260474092801781c2)) (q (ReplayFast.packedGroup 4 0xd448c81af035603da006c00f0032002c01d82d30ab62434487832f124e01fc10e81bf004e014c4888835107a10741f98963109e25d430d8237007e0104019846d005e00dc37d8043001a0d2a005c019121e249c48689230076005c02d80111222002c180864f00b22174464892b089e0ff401480248017003c1c9821b09e6157425280f903c6008c0054017801e248401d8d7d121e011400b8019001e00b46be8923121a0cbc493805910ba006c0138053009a01244a2873d008e239c01a83971232068c00f401b803600d448c401b801e01844908d7d035e17cc279811e802f005c0104001801e115435384a50b12000200bc08102762d9c00b40138856006a002c0050035004600880128007000c1f5406381b2006a000c503000101860e9801a80bb000c1e7405b83de004a02cc35f0025005600a801a80af006c0c9800080ab062c00d4053959a004a012c0250bda0002028c02500e5013e736801a800f001c092404d95fe004a024c7cf0025011e2378012808713940094041848a000201fc243000100f63488000807714bc00940398072006a01bc007090100d629280128063000c21a402f89fa004a016c48b000100a63068000804f031400940238436014c0c484a48043001c09d8a2b0281005e00d800103ce00e4011822504e5) (ReplayFast.packedGroup 3 0x24006800b007600040278011002a000c2ad8079083a045c01b803900090006006800b0076003c00386bb009e004400a8003005a0b4c2ad81a90096004c02f80010b7a00c200ac00b0032003401d800f000e04a40e089230152144c4738883005a00a401a802b123206bc22a851909be124c01740118016003400c803b00c6001c180890f009e07040f883e512220cb449183f30e7e00a43278c0d17d221dc561803d02f20142003c00b1242015403c804500ae0474003400d802a002e004800f001600ec169801d001a004402e821c80230064007800b00760b4c0d4890f124e24340418027005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488235 : (runProg 6 (evenMask 217) (s2488235,get4 s2488235 0) p2488235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h30 h44 h58 h60 h64 h84 h92 h100 h110 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u36 := (R (R (R Z4111 u60 60) u100 100) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2488235 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3447,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z851 65),Z1562,Z2644⟩,⟨⟨(R u71 Z367 71),Z3707,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1032,(R (R Z1760 u97 97) u100 100),Z2802⟩,⟨⟨Z520,Z3999,Z520,Z520⟩,Z1197,(R u110 Z2150 110),(R u57 Z2927 57)⟩,⟨(R u7 Z716 7),Z1366,Z2411,Z3240⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3503,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z892 84),Z1586,(R u37 Z2716 37)⟩,⟨⟨(R u65 Z427 65),Z3774,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1074 u69 69),(R u101 Z1892 101),Z2834⟩,⟨⟨Z567,(R (R Z4162 u60 60) u124 124),Z567,Z567⟩,Z1224,(R Z2221 u108 108),(R u57 Z3011 57)⟩,⟨Z754,Z1400,(R u110 Z2477 110),Z3298⟩⟩,⟨⟨⟨Z261,Z3572,Z261,Z261⟩,Z917,Z1606,Z2758⟩,⟨⟨Z457,Z3823,Z457,Z457⟩,Z1122,(R u101 Z1941 101),Z2869⟩,⟨(R Z621 u5 5),(R u121 Z1268 121),(R u110 (R u101 Z2307 101) 110),(R u57 Z3116 57)⟩,⟨Z780,Z1527,Z2548,Z3325⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3617,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1000 84),(R Z1653 u92 92),Z2783⟩,⟨⟨Z482,Z3873,Z482,Z482⟩,(R u71 Z1158 71),(R u57 Z2067 57),Z2901⟩,⟨(R (R Z676 u30 30) u46 46),Z1319,(R u110 Z2372 110),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z806,Z1543,Z2594,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3456,(R u65 Z31 65),(R u65 Z31 65)⟩,Z859,Z1566,Z2648⟩,⟨⟨Z386,Z3715,Z386,Z386⟩,Z1051,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2806⟩,⟨⟨Z526,Z4017,Z526,Z526⟩,(R Z1205 u20 20),Z2170,(R u121 Z2936 121)⟩,⟨(R u7 Z723 7),Z1384,Z2420,Z3251⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,(R u65 Z71 65),(R u65 Z71 65)⟩,Z899,Z1591,(R u101 Z2734 101)⟩,⟨⟨Z440,Z3780,Z440,Z440⟩,Z1080,(R u37 Z1911 37),Z2841⟩,⟨Z583,Z1228,(R u44 (R u36 Z2228 36) 44),(R u57 Z3015 57)⟩,⟨Z762,(R Z1469 u30 30),(R u57 Z2493 57),Z3305⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3579,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z940 u3 3) u20 20),(R (R Z1628 u30 30) u64 64),Z2765⟩,⟨⟨Z462,Z3827,Z462,Z462⟩,Z1126,(R u36 Z2028 36),(R Z2883 u64 64)⟩,⟨Z631,(R u121 Z1276 121),(R u110 Z2356 110),(R u57 Z3124 57)⟩,⟨Z790,Z1531,(R Z2563 u58 58),Z3333⟩⟩,⟨⟨⟨Z334,Z3654,Z334,Z334⟩,(R u84 Z1008 84),(R Z1657 u92 92),Z2790⟩,⟨⟨Z486,Z3877,Z486,Z486⟩,(R u71 Z1167 71),(R u57 Z2080 57),Z2908⟩,⟨(R u110 Z685 110),(R (R Z1336 u92 92) u122 122),(R u110 Z2377 110),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩,⟨Z811,Z1547,Z2618,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3472,(R u1 Z42 1),(R u1 Z42 1)⟩,Z873,Z1572,Z2674⟩,⟨⟨(R u1 Z396 1),Z3753,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1058,(R u44 (R u36 Z1823 36) 44),Z2813⟩,⟨⟨Z538,(R (R Z4062 u60 60) u124 124),Z538,Z538⟩,(R u84 Z1213 84),Z2183,(R u121 Z2940 121)⟩,⟨(R u71 Z739 71),(R Z1388 u92 92),(R Z2432 u103 103),Z3259⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3545,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u84 Z904 84),Z1597,(R u101 Z2742 101)⟩,⟨⟨Z446,Z3787,Z446,Z446⟩,(R Z1098 u30 30),(R u101 Z1932 101),Z2850⟩,⟨(R (R Z596 u92 92) u108 108),(R u57 Z1242 57),(R u44 Z2236 44),(R u121 Z3039 121)⟩,⟨Z770,Z1475,(R u121 Z2516 121),(R Z3312 u124 124)⟩⟩,⟨⟨⟨Z289,Z3591,Z289,Z289⟩,(R u84 Z948 84),Z1634,Z2769⟩,⟨⟨Z472,Z3833,Z472,Z472⟩,(R u7 Z1132 7),Z2051,Z2887⟩,⟨(R Z647 u69 69),Z1282,(R u110 Z2362 110),(R u121 Z3138 121)⟩,⟨Z796,Z1535,Z2574,Z3338⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3668,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R u84 Z1018 84) u92 92),(R u36 Z1724 36),Z2794⟩,⟨⟨Z493,Z3881,Z493,Z493⟩,(R u71 Z1174 71),(R u121 Z2100 121),(R u57 Z2919 57)⟩,⟨(R u110 Z697 110),(R (R Z1340 u92 92) u122 122),Z2385,Z3211⟩,⟨(R u1 Z823 1),Z1553,Z2632,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3491,(R u65 Z63 65),(R u65 Z63 65)⟩,Z884,Z1582,(R (R Z2694 u100 100) u124 124)⟩,⟨⟨(R u65 Z415 65),Z3759,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1067,(R u37 Z1876 37),(R Z2829 u39 39)⟩,⟨⟨(R Z545 u67 67),(R (R Z4144 u60 60) u124 124),(R Z545 u67 67),(R Z545 u67 67)⟩,(R u84 Z1220 84),(R Z2217 u108 108),(R u121 Z2944 121)⟩,⟨(R u71 Z746 71),(R Z1392 u92 92),(R u110 Z2463 110),Z3263⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3566,(R u84 Z181 84),(R u84 Z181 84)⟩,Z908,Z1602,Z2753⟩,⟨⟨Z452,Z3816,Z452,Z452⟩,Z1111,(R u101 Z1937 101),(R Z2858 u103 103)⟩,⟨Z602,(R u57 Z1250 57),(R u37 Z2291 37),(R u57 Z3106 57)⟩,⟨Z774,Z1496,(R u121 Z2529 121),Z3321⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3613,(R Z296 u69 69),(R Z296 u69 69)⟩,Z961,Z1642,Z2773⟩,⟨⟨Z478,Z3854,Z478,Z478⟩,(R u7 Z1143 7),(R (R Z2058 u100 100) u103 103),Z2896⟩,⟨Z654,(R (R Z1311 u30 30) u58 58),(R u110 Z2368 110),(R u121 Z3149 121)⟩,⟨Z801,Z1539,Z2590,Z3372⟩⟩,⟨⟨⟨(R u71 Z361 71),Z3677,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R u84 Z1022 84) u92 92),Z1731,Z2798⟩,⟨⟨Z505,Z3886,Z505,Z505⟩,Z1184,(R Z2112 u97 97),(R u57 Z2923 57)⟩,⟨(R u7 Z707 7),Z1362,Z2401,(R Z3235 u64 64)⟩,⟨(R u65 Z843 65),Z1557,Z2639,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3451,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z853 65),Z1563,Z2645⟩,⟨⟨(R u71 Z368 71),Z3710,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1038,(R (R Z1761 u97 97) u100 100),Z2803⟩,⟨⟨Z522,Z4011,Z522,Z522⟩,Z1198,Z2152,(R u57 Z2928 57)⟩,⟨(R u7 Z719 7),Z1367,Z2414,Z3241⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z894 84),Z1588,Z2722⟩,⟨⟨(R u65 Z428 65),Z3775,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1075 u69 69),(R u101 Z1901 101),Z2836⟩,⟨⟨Z573,(R (R Z4165 u60 60) u124 124),Z573,Z573⟩,(R u84 Z1225 84),(R u44 Z2224 44),(R u57 Z3012 57)⟩,⟨Z758,Z1406,(R Z2486 u108 108),Z3299⟩⟩,⟨⟨⟨Z264,Z3574,Z264,Z264⟩,Z932,Z1611,Z2760⟩,⟨⟨Z458,Z3824,Z458,Z458⟩,Z1123,Z2011,Z2875⟩,⟨(R Z625 u5 5),(R u121 Z1270 121),(R u110 (R u101 Z2310 101) 110),(R u57 Z3117 57)⟩,⟨Z783,Z1528,Z2554,Z3327⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3618,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1002 84),(R Z1654 u92 92),Z2784⟩,⟨⟨Z483,Z3874,Z483,Z483⟩,(R u71 Z1161 71),(R u57 Z2070 57),Z2903⟩,⟨(R (R Z677 u30 30) u46 46),Z1320,(R u110 Z2373 110),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩,⟨Z807,Z1544,Z2607,Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3458,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z864,Z1568,(R u36 Z2650 36)⟩,⟨⟨Z387,Z3716,Z387,Z387⟩,Z1053,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2807⟩,⟨⟨Z529,Z4025,Z529,Z529⟩,(R u84 Z1209 84),(R u44 Z2174 44),(R u121 Z2937 121)⟩,⟨(R u7 Z725 7),Z1385,Z2424,Z3252⟩⟩,⟨⟨⟨Z87,Z3525,Z87,Z87⟩,(R u84 Z901 84),Z1592,(R u101 Z2736 101)⟩,⟨⟨Z441,Z3783,Z441,Z441⟩,Z1083,(R u37 Z1912 37),Z2843⟩,⟨(R Z593 u92 92),Z1232,(R u44 Z2230 44),(R u121 Z3036 121)⟩,⟨Z764,(R Z1470 u30 30),(R u57 Z2497 57),Z3306⟩⟩,⟨⟨⟨Z284,Z3583,Z284,Z284⟩,(R u84 Z944 84),(R (R Z1629 u30 30) u64 64),Z2766⟩,⟨⟨Z467,Z3828,Z467,Z467⟩,Z1127,(R u36 Z2029 36),(R Z2884 u64 64)⟩,⟨Z635,(R u121 Z1277 121),(R u110 Z2358 110),(R u121 Z3132 121)⟩,⟨Z791,Z1532,(R Z2565 u58 58),Z3335⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3663,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u84 Z1012 84),(R Z1658 u92 92),Z2791⟩,⟨⟨Z487,Z3878,Z487,Z487⟩,(R u71 Z1169 71),(R Z2086 u33 33),Z2909⟩,⟨(R u110 Z688 110),(R (R Z1337 u92 92) u122 122),(R u110 Z2379 110),(R u110 Z3198 110)⟩,⟨(R u1 Z814 1),Z1550,Z2619,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3477,(R u1 Z43 1),(R u1 Z43 1)⟩,Z881,Z1579,(R u84 Z2677 84)⟩,⟨⟨(R u1 Z398 1),Z3754,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1060,(R u44 (R u36 Z1829 36) 44),Z2815⟩,⟨⟨(R Z540 u67 67),(R (R Z4076 u60 60) u124 124),(R Z540 u67 67),(R Z540 u67 67)⟩,(R u84 Z1215 84),Z2188,(R u121 Z2941 121)⟩,⟨(R u71 Z740 71),(R Z1389 u92 92),(R Z2434 u103 103),Z3260⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3547,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u84 Z905 84),Z1598,(R u101 Z2745 101)⟩,⟨⟨Z447,Z3789,Z447,Z447⟩,(R Z1101 u30 30),(R u110 (R u101 Z1933 101) 110),(R Z2855 u103 103)⟩,⟨(R (R Z597 u92 92) u108 108),(R u57 Z1244 57),(R u44 (R u36 Z2238 36) 44),(R u121 Z3040 121)⟩,⟨Z771,Z1487,(R u121 Z2519 121),(R Z3316 u124 124)⟩⟩,⟨⟨⟨Z290,Z3593,Z290,Z290⟩,(R u84 Z950 84),Z1635,Z2770⟩,⟨⟨Z473,Z3835,Z473,Z473⟩,(R u7 Z1135 7),Z2052,Z2888⟩,⟨(R Z649 u69 69),Z1288,(R u110 Z2365 110),(R u121 Z3142 121)⟩,⟨Z797,Z1536,Z2586,Z3339⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3670,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1019 84),(R u36 Z1726 36),Z2795⟩,⟨⟨Z496,Z3882,Z496,Z496⟩,(R u71 Z1175 71),(R u121 Z2102 121),(R u57 Z2920 57)⟩,⟨(R u110 Z698 110),Z1341,Z2388,(R Z3232 u64 64)⟩,⟨(R u1 Z827 1),Z1554,Z2633,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3495,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z885 u20 20),Z1583,Z2700⟩,⟨⟨(R u65 Z418 65),Z3762,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1070 u69 69),(R u37 Z1885 37),(R Z2830 u39 39)⟩,⟨⟨Z546,(R (R Z4150 u60 60) u124 124),Z546,Z546⟩,(R u84 Z1221 84),(R Z2218 u108 108),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 Z748 71),Z1393,(R u110 Z2465 110),Z3292⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3568,(R u84 Z184 84),(R u84 Z184 84)⟩,Z909,Z1603,Z2754⟩,⟨⟨Z453,Z3820,Z453,Z453⟩,Z1117,(R u101 Z1938 101),Z2859⟩,⟨Z605,(R u57 Z1251 57),(R u37 Z2294 37),(R u57 Z3110 57)⟩,⟨Z775,Z1497,(R u121 Z2532 121),Z3322⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3614,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z969 u67 67),Z1647,Z2776⟩,⟨⟨Z479,Z3861,Z479,Z479⟩,(R u7 Z1145 7),(R (R Z2059 u100 100) u103 103),Z2897⟩,⟨Z657,(R Z1312 u58 58),(R u110 Z2369 110),(R u121 Z3150 121)⟩,⟨Z802,Z1540,(R Z2591 u122 122),Z3373⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3701,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1023,Z1732,Z2799⟩,⟨⟨Z509,Z3945,Z509,Z509⟩,Z1186,Z2117,(R u57 Z2924 57)⟩,⟨(R u7 Z710 7),Z1363,(R Z2404 u39 39),(R Z3236 u64 64)⟩,⟨(R u65 Z845 65),Z1558,Z2641,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z854 65),Z1564,Z2646⟩,⟨⟨(R u71 Z369 71),Z3712,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1046 u5 5),Z1765,Z2804⟩,⟨⟨Z523,Z4013,Z523,Z523⟩,Z1202,(R u110 Z2161 110),(R (R u57 Z2929 57) u58 58)⟩,⟨(R u7 Z720 7),Z1378,Z2415,Z3246⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3506,(R u65 Z69 65),(R u65 Z69 65)⟩,Z895,Z1589,(R u101 Z2729 101)⟩,⟨⟨(R u65 Z430 65),Z3776,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1076,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2837⟩,⟨⟨Z574,(R (R Z4166 u60 60) u124 124),Z574,Z574⟩,(R u84 Z1226 84),(R u44 (R u36 Z2225 36) 44),(R u57 Z3013 57)⟩,⟨Z759,(R (R Z1420 u20 20) u60 60),Z2488,Z3300⟩⟩,⟨⟨⟨Z267,Z3575,Z267,Z267⟩,Z935,Z1614,Z2762⟩,⟨⟨Z459,Z3825,Z459,Z459⟩,Z1124,(R u36 Z2022 36),(R Z2880 u64 64)⟩,⟨Z626,(R u121 Z1271 121),(R u110 (R u101 Z2311 101) 110),(R u57 Z3118 57)⟩,⟨Z785,Z1529,Z2560,Z3328⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3619,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1003 84),(R Z1655 u92 92),Z2786⟩,⟨⟨Z484,Z3875,Z484,Z484⟩,(R u71 Z1163 71),(R u57 Z2074 57),Z2906⟩,⟨(R (R Z678 u30 30) u46 46),Z1322,(R u110 Z2374 110),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨Z808,Z1545,Z2615,Z3388⟩⟩⟩,⟨⟨⟨⟨Z35,Z3469,Z35,Z35⟩,Z869,Z1569,(R u36 Z2653 36)⟩,⟨⟨(R u1 Z389 1),Z3733,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1054,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2808⟩,⟨⟨Z531,(R (R Z4031 u60 60) u124 124),Z531,Z531⟩,Z1210,(R u44 Z2175 44),(R u121 Z2938 121)⟩,⟨(R u71 Z733 71),Z1386,Z2427,Z3257⟩⟩,⟨⟨⟨Z141,Z3531,Z141,Z141⟩,(R u84 Z902 84),Z1594,(R u101 Z2738 101)⟩,⟨⟨Z443,Z3784,Z443,Z443⟩,Z1086,(R u37 Z1915 37),Z2845⟩,⟨(R Z594 u108 108),Z1235,(R u44 (R u36 Z2232 36) 44),(R u121 Z3037 121)⟩,⟨Z768,(R Z1472 u30 30),(R u57 Z2503 57),Z3310⟩⟩,⟨⟨⟨Z285,Z3585,Z285,Z285⟩,(R u84 Z945 84),(R (R Z1630 u30 30) u64 64),Z2767⟩,⟨⟨Z469,Z3829,Z469,Z469⟩,Z1128,(R u36 Z2030 36),(R Z2885 u64 64)⟩,⟨Z637,(R u121 Z1279 121),(R u110 Z2359 110),(R u121 Z3136 121)⟩,⟨Z794,Z1533,(R Z2566 u58 58),Z3336⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3665,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u84 Z1015 84),Z1712,Z2792⟩,⟨⟨Z488,Z3879,Z488,Z488⟩,(R u71 Z1171 71),(R u121 Z2093 121),Z2910⟩,⟨(R u110 Z694 110),(R (R Z1338 u92 92) u122 122),(R u110 Z2380 110),(R u110 Z3204 110)⟩,⟨(R u1 Z817 1),Z1551,Z2626,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3488,(R u1 Z45 1),(R u1 Z45 1)⟩,Z882,Z1580,(R u84 Z2680 84)⟩,⟨⟨(R u1 Z405 1),Z3756,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1062,(R u44 (R u36 Z1832 36) 44),Z2817⟩,⟨⟨(R Z541 u67 67),Z4132,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1217,Z2196,(R u121 Z2942 121)⟩,⟨(R u71 Z742 71),(R Z1390 u92 92),Z2435,Z3261⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3563,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z906 84),Z1600,(R u101 Z2746 101)⟩,⟨⟨Z450,Z3792,Z450,Z450⟩,(R Z1102 u30 30),(R u101 Z1934 101),(R Z2856 u103 103)⟩,⟨(R (R Z598 u92 92) u108 108),(R u57 Z1245 57),(R u44 (R u36 Z2241 36) 44),(R u121 Z3041 121)⟩,⟨Z772,Z1494,(R u121 Z2523 121),Z3317⟩⟩,⟨⟨⟨Z293,Z3596,Z293,Z293⟩,(R u84 Z952 84),Z1636,Z2771⟩,⟨⟨Z476,Z3837,Z476,Z476⟩,(R u7 Z1139 7),Z2053,Z2889⟩,⟨Z652,Z1302,(R u110 Z2366 110),(R u121 Z3143 121)⟩,⟨Z798,Z1537,(R Z2588 u122 122),Z3341⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3674,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R u84 Z1020 84) u92 92),(R u36 Z1728 36),Z2796⟩,⟨⟨Z499,Z3883,Z499,Z499⟩,Z1177,(R u121 Z2106 121),(R u57 Z2921 57)⟩,⟨Z699,Z1346,Z2392,(R Z3233 u64 64)⟩,⟨Z833,Z1555,Z2636,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z887 u20 20),Z1584,(R u37 Z2710 37)⟩,⟨⟨(R u65 Z421 65),Z3763,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1072 u69 69),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2832 u39 39)⟩,⟨⟨Z547,(R (R Z4155 u60 60) u124 124),Z547,Z547⟩,Z1222,(R Z2219 u108 108),Z2999⟩,⟨(R u71 Z749 71),Z1395,(R u110 Z2475 110),Z3293⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3569,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,Z910,Z1604,Z2755⟩,⟨⟨Z454,Z3821,Z454,Z454⟩,Z1120,(R u110 (R u101 Z1939 101) 110),Z2863⟩,⟨Z609,(R u57 Z1253 57),(R Z2299 u46 46),(R u57 Z3111 57)⟩,⟨Z777,Z1498,(R Z2537 u97 97),Z3323⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3615,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u84 Z997 84),Z1648,Z2780⟩,⟨⟨Z480,Z3866,Z480,Z480⟩,(R u7 Z1148 7),(R (R Z2060 u100 100) u103 103),Z2898⟩,⟨(R Z673 u30 30),(R (R Z1313 u30 30) u58 58),(R u110 Z2370 110),Z3158⟩,⟨Z803,Z1541,(R Z2592 u122 122),Z3382⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3703,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1025,Z1755,Z2800⟩,⟨⟨(R Z514 u3 3),(R (R Z3957 u60 60) u124 124),(R Z514 u3 3),(R Z514 u3 3)⟩,Z1191,(R (R Z2142 u46 46) u58 58),(R u57 Z2925 57)⟩,⟨(R u7 Z713 7),Z1364,(R Z2408 u39 39),Z3237⟩,⟨(R u65 Z847 65),Z1559,Z2642,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3454,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z856 65),Z1565,Z2647⟩,⟨⟨(R u71 Z370 71),Z3713,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1050,(R u36 Z1773 36),Z2805⟩,⟨⟨Z525,(R (R Z4014 u60 60) u124 124),Z525,Z525⟩,(R Z1203 u20 20),(R (R Z2167 u108 108) u122 122),(R u121 Z2935 121)⟩,⟨(R u7 Z722 7),Z1381,Z2418,Z3247⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,(R u65 Z70 65),(R u65 Z70 65)⟩,Z897,Z1590,(R u101 Z2732 101)⟩,⟨⟨Z436,Z3778,Z436,Z436⟩,Z1077,Z1905,Z2839⟩,⟨Z577,(R u84 Z1227 84),(R u44 Z2227 44),(R u57 Z3014 57)⟩,⟨Z761,Z1447,(R u57 Z2490 57),Z3304⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3577,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z938 u3 3) u20 20),(R Z1627 u30 30),Z2764⟩,⟨⟨Z460,Z3826,Z460,Z460⟩,Z1125,(R u36 Z2023 36),(R Z2881 u64 64)⟩,⟨Z628,(R u121 Z1274 121),(R u101 Z2317 101),(R u57 Z3123 57)⟩,⟨Z787,Z1530,(R Z2562 u58 58),Z3331⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3620,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u84 Z1006 84),Z1656,Z2788⟩,⟨⟨Z485,Z3876,Z485,Z485⟩,(R u71 Z1165 71),(R u57 Z2076 57),Z2907⟩,⟨Z680,Z1331,(R u110 Z2375 110),(R (R (R Z3183 u30 30) u46 46) u58 58)⟩,⟨Z810,Z1546,Z2616,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3471,(R u1 Z40 1),(R u1 Z40 1)⟩,Z871,Z1571,(R u36 Z2659 36)⟩,⟨⟨(R u1 Z392 1),Z3752,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1056,(R u44 (R u36 Z1820 36) 44),Z2811⟩,⟨⟨Z535,(R (R Z4047 u60 60) u124 124),Z535,Z535⟩,Z1212,(R u44 Z2177 44),(R u121 Z2939 121)⟩,⟨(R u71 Z736 71),Z1387,(R Z2430 u103 103),Z3258⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3534,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u84 Z903 84),Z1595,(R u101 Z2740 101)⟩,⟨⟨Z444,Z3786,Z444,Z444⟩,Z1089,(R Z1931 u46 46),Z2847⟩,⟨(R (R Z595 u92 92) u108 108),(R u57 Z1239 57),(R u44 (R u36 Z2234 36) 44),(R u121 Z3038 121)⟩,⟨Z769,Z1473,(R Z2511 u33 33),(R Z3311 u124 124)⟩⟩,⟨⟨⟨Z287,Z3589,Z287,Z287⟩,(R u84 Z947 84),(R (R Z1632 u30 30) u64 64),Z2768⟩,⟨⟨Z470,Z3830,Z470,Z470⟩,Z1129,Z2031,Z2886⟩,⟨Z644,(R u121 Z1280 121),(R u110 Z2361 110),(R u121 Z3137 121)⟩,⟨Z795,Z1534,(R Z2567 u58 58),Z3337⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3666,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R u84 Z1017 84) u92 92),(R u36 Z1723 36),Z2793⟩,⟨⟨Z491,Z3880,Z491,Z491⟩,(R u71 Z1172 71),(R u121 Z2096 121),Z2911⟩,⟨(R u110 Z696 110),(R Z1339 u122 122),Z2382,(R Z3206 u122 122)⟩,⟨(R u1 Z821 1),Z1552,Z2630,Z3415⟩⟩⟩,⟨⟨⟨⟨Z61,Z3489,Z61,Z61⟩,Z883,Z1581,(R u84 Z2686 84)⟩,⟨⟨Z410,Z3757,Z410,Z410⟩,Z1064,(R u36 Z1841 36),Z2824⟩,⟨⟨(R Z544 u67 67),(R (R Z4137 u60 60) u124 124),(R Z544 u67 67),(R Z544 u67 67)⟩,(R u84 Z1219 84),Z2214,(R u121 Z2943 121)⟩,⟨(R u71 Z745 71),(R Z1391 u92 92),(R (R Z2459 u46 46) u64 64),Z3262⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3564,(R u84 Z179 84),(R u84 Z179 84)⟩,Z907,Z1601,Z2748⟩,⟨⟨Z451,Z3809,Z451,Z451⟩,Z1103,(R u110 (R u101 Z1936 101) 110),(R Z2857 u103 103)⟩,⟨Z599,(R u57 Z1248 57),(R u37 Z2287 37),Z3105⟩,⟨Z773,Z1495,(R u121 Z2525 121),Z3319⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3610,(R Z295 u69 69),(R Z295 u69 69)⟩,Z958,Z1641,Z2772⟩,⟨⟨Z477,Z3841,Z477,Z477⟩,(R u7 Z1141 7),Z2057,Z2892⟩,⟨Z653,(R (R Z1310 u30 30) u58 58),(R u110 Z2367 110),(R u121 Z3144 121)⟩,⟨Z800,Z1538,(R Z2589 u122 122),Z3353⟩⟩,⟨⟨⟨Z360,Z3675,Z360,Z360⟩,(R (R u84 Z1021 84) u92 92),Z1729,Z2797⟩,⟨⟨Z503,Z3884,Z503,Z503⟩,Z1182,(R u121 Z2109 121),(R u57 Z2922 57)⟩,⟨Z705,Z1348,Z2394,(R Z3234 u64 64)⟩,⟨(R u65 Z840 65),Z1556,Z2638,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3501,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z891 84),Z1585,(R u37 Z2712 37)⟩,⟨⟨(R u65 Z424 65),Z3764,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1073 u69 69),(R u101 Z1891 101),Z2833⟩,⟨⟨(R u44 Z564 44),(R (R Z4159 u60 60) u124 124),(R u44 Z564 44),(R u44 Z564 44)⟩,Z1223,(R Z2220 u108 108),(R u57 Z3010 57)⟩,⟨(R u71 Z751 71),Z1397,(R u110 Z2476 110),Z3294⟩⟩,⟨⟨⟨Z247,Z3570,Z247,Z247⟩,Z915,Z1605,Z2757⟩,⟨⟨Z456,Z3822,Z456,Z456⟩,Z1121,(R u110 (R u101 Z1940 101) 110),Z2866⟩,⟨Z611,(R u121 Z1265 121),(R u110 (R u101 Z2304 101) 110),(R u57 Z3112 57)⟩,⟨Z778,Z1499,Z2541,Z3324⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3616,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u84 Z999 84),Z1652,Z2781⟩,⟨⟨Z481,Z3868,Z481,Z481⟩,(R u7 Z1149 7),Z2064,Z2900⟩,⟨(R (R Z675 u30 30) u46 46),(R (R Z1314 u30 30) u58 58),(R u110 Z2371 110),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨Z804,Z1542,(R Z2593 u122 122),Z3384⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3706,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1028,Z1758,Z2801⟩,⟨⟨(R Z515 u3 3),(R (R Z3977 u60 60) u124 124),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1196,(R u110 Z2148 110),(R u57 Z2926 57)⟩,⟨(R u7 Z714 7),Z1365,Z2409,Z3239⟩,⟨(R u65 Z849 65),Z1560,Z2643,Z3446⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488235 ok2488235)
