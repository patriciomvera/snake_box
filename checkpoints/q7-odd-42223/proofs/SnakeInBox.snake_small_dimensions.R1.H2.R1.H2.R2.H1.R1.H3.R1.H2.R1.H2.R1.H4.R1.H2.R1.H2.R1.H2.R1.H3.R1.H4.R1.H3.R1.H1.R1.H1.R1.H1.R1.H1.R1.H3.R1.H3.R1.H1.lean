import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s1652099 : Store4 := (node (node (node (node (node (lf 286725) (lf 117111747322053) (lf 8389607516) (lf 286725)) (node (lf 47832447000599) (lf 9002984002601856041108) (lf 3244363) (lf 47832447000599)) (node (lf 3020202019) (lf 53332689952801) (lf 116561655005256) (lf 3020202019)) (node (lf 3355738132) (lf 68726792233005) (lf 3355738132) (lf 3355738132))) (node (node (lf 1122313) (lf 1646665) (lf 141304291885248) (lf 1122313)) (node (lf 17593863929864) (lf 119311441764553) (lf 3252619) (lf 17593863929864)) (node (lf 12282290339) (lf 15504007331) (lf 1835104) (lf 12282290339)) (node (lf 549473243359494186) (lf 1007667) (lf 549473243359494186) (lf 549473243359494186))) (node (node (lf 11678236816) (lf 7315497029) (lf 3244303) (lf 11678236816)) (node (lf 990879889287708812) (lf 53332555817045) (lf 125355869110316) (lf 990879889287708812)) (node (lf 3288719399) (lf 1892455) (lf 3288719399) (lf 3288719399)) (node (lf 35738356211743) (lf 1859795) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 7748434236364146507923) (lf 6107619411) (lf 3260711) (lf 7748434236364146507923)) (node (lf 35736342700049) (lf 139103053717709) (lf 117660227125306) (lf 35736342700049)) (node (lf 11879686289) (lf 57731273498697) (lf 11879686289) (lf 11879686289)) (node (lf 7084410014100092207262) (lf 8389615707) (lf 7084410014100092207262) (lf 7084410014100092207262)))) (node (node (node (lf 2483101701) (lf 125907571875973) (lf 69827243663455) (lf 2483101701)) (node (lf 10256777031044749778962) (lf 52232641372183) (lf 3342673) (lf 10256777031044749778962)) (node (lf 6778298373) (lf 53332488618016) (lf 117661971955796) (lf 6778298373)) (node (lf 34088551858214) (lf 139104127590605) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 84122371432581) (lf 468414498119122952) (lf 3227907) (lf 84122371432581)) (node (lf 7969714099905612644488) (lf 123709622493385) (lf 102264782405656) (lf 7969714099905612644488)) (node (lf 12416508041) (lf 59930430971941) (lf 1884262) (lf 12416508041)) (node (lf 1532077) (lf 67076786634802) (lf 1532077) (lf 1532077))) (node (node (lf 3288604689) (lf 14832738501) (lf 3178773) (lf 3288604689)) (node (lf 6375612447) (lf 68725987057749) (lf 102266795671606) (lf 6375612447)) (node (lf 7449468967) (lf 468430992672604198) (lf 7449468967) (lf 7449468967)) (node (lf 69823216705591) (lf 16980549861) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 1677893637) (lf 14295916691) (lf 3309873) (lf 1677893637)) (node (lf 10625756950164884619280) (lf 69825498701915) (lf 1523770) (lf 10625756950164884619280)) (node (lf 483379) (lf 15638257893) (lf 483379) (lf 483379)) (node (lf 4362584112) (lf 8523833403) (lf 4362584112) (lf 4362584112)))) (node (node (node (lf 4630814725) (lf 1026932878649892996) (lf 69827176415294) (lf 4630814725)) (node (lf 118209782161559) (lf 51682885550102) (lf 3318163) (lf 118209782161559)) (node (lf 11611185285) (lf 6913040483) (lf 1736788) (lf 11611185285)) (node (lf 7010591510958326464662) (lf 69826438324327) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 10268844169) (lf 181426532859980) (lf 3293443) (lf 10268844169)) (node (lf 7969822190145161560200) (lf 1008925627905638600) (lf 125354526933016) (lf 7969822190145161560200)) (node (lf 1044936280432230536) (lf 468429893160960036) (lf 139654889193596) (lf 1044936280432230536)) (node (lf 2072769) (lf 2007251) (lf 2072769) (lf 2072769))) (node (node (lf 10805715081) (lf 53331750363153) (lf 3277079) (lf 10805715081)) (node (lf 10805829783) (lf 12839492374438441861196) (lf 123157516910646) (lf 10805829783)) (node (lf 12819226795) (lf 9076870068535266394310) (lf 12819226795) (lf 12819226795)) (node (lf 96114251522628260181950494) (lf 17114783959) (lf 96114251522628260181950494) (lf 96114251522628260181950494))) (node (node (lf 10268876947) (lf 51132995624981) (lf 3178821) (lf 10268876947)) (node (lf 15100813465) (lf 69825364418591) (lf 116561118134336) (lf 15100813465)) (node (lf 12550856883) (lf 7315742819) (lf 12550856883) (lf 12550856883)) (node (lf 1613893) (lf 16980598971) (lf 1613893) (lf 1613893)))) (node (node (node (lf 11074183301) (lf 179227241021511) (lf 9445881521099197104318) (lf 11074183301)) (node (lf 18143619768341) (lf 9076770979996205891734) (lf 3244399) (lf 18143619768341)) (node (lf 30239724199971) (lf 15504023779) (lf 126458199326806) (lf 30239724199971)) (node (lf 9076653869361651826838) (lf 140203773485287) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 253969) (lf 5436448837) (lf 3211529) (lf 253969)) (node (lf 1319067) (lf 6241869851) (lf 102266124582956) (lf 1319067)) (node (lf 59926672416811) (lf 8707908163813707907236) (lf 59926672416811) (lf 59926672416811)) (node (lf 35738356244527) (lf 2023635) (lf 35738356244527) (lf 35738356244527))) (node (node (lf 1543675923) (lf 1728595) (lf 3178789) (lf 1543675923)) (node (lf 14966841503) (lf 14832853205) (lf 139650191573046) (lf 14966841503)) (node (lf 35737416622125) (lf 9076870068535266164902) (lf 35737416622125) (lf 35737416622125)) (node (lf 140200551866543) (lf 16577650871) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 14295441557) (lf 119311307530437) (lf 3227975) (lf 14295441557)) (node (lf 2885984291) (lf 140202833862871) (lf 126456722931776) (lf 2885984291)) (node (lf 12550824083) (lf 68726792478821) (lf 12550824083) (lf 12550824083)) (node (lf 55531042021381) (lf 16846250171) (lf 55531042021381) (lf 55531042021381))))) (node (node (node (node (lf 141839281831940) (lf 125907840344261) (lf 8389492828) (lf 141839281831940)) (node (lf 47832446984211) (lf 9003002017000365523092) (lf 3260747) (lf 47832446984211)) (node (lf 6778298403) (lf 53332622934096) (lf 117661166649416) (lf 6778298403)) (node (lf 294932) (lf 13429720636300764741676) (lf 294932) (lf 294932))) (node (node (lf 40133852209157) (lf 40136939708425) (lf 141304157438144) (lf 40133852209157)) (node (lf 119307817394327) (lf 119311441764505) (lf 3187075) (lf 119307817394327)) (node (lf 12282355879) (lf 15772442787) (lf 138553498501216) (lf 12282355879)) (node (lf 549473243359494170) (lf 811091) (lf 549473243359494170) (lf 549473243359494170))) (node (node (lf 2214731785) (lf 7315628109) (lf 3260687) (lf 2214731785)) (node (lf 2214846491) (lf 68725987057755) (lf 1409068) (lf 2214846491)) (node (lf 4228259887) (lf 61029808136231) (lf 4228259887) (lf 4228259887)) (node (lf 69823350956087) (lf 1859763) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 1220629) (lf 5839151123) (lf 3309863) (lf 1220629)) (node (lf 53330676293657) (lf 14832804045) (lf 123157785346106) (lf 53330676293657)) (node (lf 864788446912544912) (lf 7047274569) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9371810785588751483038) (lf 8389615675) (lf 9371810785588751483038) (lf 9371810785588751483038)))) (node (node (node (lf 4630585349) (lf 125908377247941) (lf 69826438225983) (lf 4630585349)) (node (lf 10256777044239291965458) (lf 51682885648454) (lf 3244381) (lf 10256777044239291965458)) (node (lf 10773348923200854310916) (lf 9445746397716005191888) (lf 123159530176596) (lf 10773348923200854310916)) (node (lf 34088551858198) (lf 139104127393965) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 10268778629) (lf 468418346611146760) (lf 3252619) (lf 10268778629)) (node (lf 7969822190145161576596) (lf 123709622493337) (lf 105563317338136) (lf 7969822190145161576596)) (node (lf 828759099600830600) (lf 57731139018789) (lf 138553901154406) (lf 828759099600830600)) (node (lf 16980074669) (lf 2023669) (lf 16980074669) (lf 16980074669))) (node (node (lf 5436088337) (lf 15906480325) (lf 3227925) (lf 5436088337)) (node (lf 4228112407) (lf 68725987057741) (lf 105565330604086) (lf 4228112407)) (node (lf 7449600047) (lf 495453140528185382) (lf 7449600047) (lf 7449600047)) (node (lf 69823216705567) (lf 16980549845) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 5704458261) (lf 14698602707) (lf 3244351) (lf 5704458261)) (node (lf 10805829785) (lf 69825498701911) (lf 138550948364346) (lf 10805829785)) (node (lf 417827) (lf 15638257865) (lf 417827) (lf 417827)) (node (lf 4362584096) (lf 17114833147) (lf 4362584096) (lf 4362584096)))) (node (node (node (lf 10000343173) (lf 1630279) (lf 69826371108926) (lf 10000343173)) (node (lf 118209782145171) (lf 9076798002144061571270) (lf 3342687) (lf 118209782145171)) (node (lf 15369281669) (lf 7181492323) (lf 138552693194836) (lf 15369281669)) (node (lf 9076653869361651925158) (lf 69826438291503) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 110511187435657) (lf 1794253) (lf 3326211) (lf 110511187435657)) (node (lf 1269787) (lf 1794139) (lf 1245208) (lf 1269787)) (node (lf 1044936280432214152) (lf 486445941139210276) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 2072749) (lf 2007219) (lf 2072749) (lf 2072749))) (node (node (lf 11879456905) (lf 1513262256791060496) (lf 3326231) (lf 11879456905)) (node (lf 12819112095) (lf 123709890978005) (lf 125356540198966) (lf 12819112095)) (node (lf 12819226791) (lf 9076870068535266394278) (lf 12819226791) (lf 12819226791)) (node (lf 105015911309487) (lf 17114783927) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 117108257235091) (lf 50583239802948) (lf 3227973) (lf 117108257235091)) (node (lf 123705863905425) (lf 12913153249393756520478) (lf 117660629778496) (lf 123705863905425)) (node (lf 12282388643) (lf 16040960235) (lf 12282388643) (lf 12282388643)) (node (lf 55531042054213) (lf 17114816747) (lf 55531042054213) (lf 55531042054213)))) (node (node (node (lf 13221666949) (lf 14362935495) (lf 9445881518900173848766) (lf 13221666949)) (node (lf 18143619751945) (lf 9076798002144061472918) (lf 3285391) (lf 18143619751945)) (node (lf 1324087980348203042) (lf 15772459235) (lf 1753174) (lf 1324087980348203042)) (node (lf 9076653868811560468630) (lf 131407344877742) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 385055) (lf 6241787981) (lf 3227913) (lf 385055)) (node (lf 1269909) (lf 14967070875) (lf 105564659515436) (lf 1269909)) (node (lf 59926403964965) (lf 9003056068993060733092) (lf 59926403964965) (lf 59926403964965)) (node (lf 35738356244511) (lf 2023603) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 1812111379) (lf 5839167571) (lf 3309861) (lf 1812111379)) (node (lf 1318945) (lf 139103322218709) (lf 105565599039546) (lf 1318945)) (node (lf 35737416605713) (lf 9076870067985174806694) (lf 35737416605713) (lf 35737416605713)) (node (lf 140200551866527) (lf 2056315) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 117108257235077) (lf 9003002018649834406084) (lf 3342663) (lf 117108257235077)) (node (lf 11208532131) (lf 1144037465621479582) (lf 1572928) (lf 11208532131)) (node (lf 409636) (lf 68726792478765) (lf 409636) (lf 409636)) (node (lf 11953868503918762827780) (lf 16846119099) (lf 11953868503918762827780) (lf 11953868503918762827780))))) (node (node (node (node (lf 10872832132) (lf 125908377215173) (lf 9445872513900345131228) (lf 10872832132)) (node (lf 47832447049751) (lf 9003002018649834291348) (lf 3293515) (lf 47832447049751)) (node (lf 3020201989) (lf 53332622934048) (lf 1638472) (lf 3020201989)) (node (lf 1499191) (lf 139104127639781) (lf 1499191) (lf 1499191))) (node (node (lf 1188963496839159812) (lf 44535120437257) (lf 3162371) (lf 1188963496839159812)) (node (lf 119307280507017) (lf 123709622509721) (lf 3219847) (lf 119307280507017)) (node (lf 15503646887) (lf 1876069) (lf 139653010145376) (lf 15503646887)) (node (lf 549471593488007194) (lf 811059) (lf 549471593488007194) (lf 549471593488007194))) (node (node (lf 3288473609) (lf 14027432133) (lf 3293455) (lf 3288473609)) (node (lf 2214846487) (lf 68725718605909) (lf 138550008840236) (lf 2214846487)) (node (lf 7449485359) (lf 495453140528414790) (lf 7449485359) (lf 7449485359)) (node (lf 69823350956079) (lf 1728691) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 1677893651) (lf 14430150867) (lf 3178801) (lf 1677893651)) (node (lf 53330676293649) (lf 16980353237) (lf 125356808634426) (lf 53330676293649)) (node (lf 1466419) (lf 7047258185) (lf 1466419) (lf 1466419)) (node (lf 1581121) (lf 8523833451) (lf 1581121) (lf 1581121)))) (node (node (node (lf 2483200005) (lf 125908377182341) (lf 69827176546398) (lf 2483200005)) (node (lf 100615582834835) (lf 51682885648406) (lf 3277149) (lf 100615582834835)) (node (lf 11611185315) (lf 9445746397716005191840) (lf 125358553464916) (lf 11611185315)) (node (lf 30239925518358) (lf 1135037413930401964) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 110511187370117) (lf 8560226109437932765320) (lf 3260675) (lf 110511187370117)) (node (lf 7969822186296669536392) (lf 119311307448473) (lf 116558433779736) (lf 7969822186296669536392)) (node (lf 1044936280432230564) (lf 59930162274341) (lf 2064508) (lf 1044936280432230564)) (node (lf 2072763) (lf 2056437) (lf 2072763) (lf 2072763))) (node (node (lf 5436219409) (lf 53331750395977) (lf 3211543) (lf 5436219409)) (node (lf 6375596055) (lf 68725718556749) (lf 116560447045686) (lf 6375596055)) (node (lf 12819243183) (lf 495452590436827174) (lf 12819243183) (lf 12819243183)) (node (lf 69823216672815) (lf 16443547861) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 5704425477) (lf 14430134419) (lf 3277119) (lf 5704425477)) (node (lf 123705863954585) (lf 53332690001951) (lf 139650460008506) (lf 123705863954585)) (node (lf 417811) (lf 15638241481) (lf 417811) (lf 417811)) (node (lf 35738289045536) (lf 16980599019) (lf 35738289045536) (lf 35738289045536)))) (node (node (node (lf 11074084997) (lf 56630687899719) (lf 9445881521099734106334) (lf 11074084997)) (node (lf 118209782210711) (lf 8191327264458147414166) (lf 3178861) (lf 118209782210711)) (node (lf 1026915284114751620) (lf 6913024035) (lf 139652204838996) (lf 1026915284114751620)) (node (lf 9076653869361651925142) (lf 1648378493627318318) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 13490135177) (lf 15705260236) (lf 3350935) (lf 13490135177)) (node (lf 10671579283) (lf 6376104027) (lf 138548666662936) (lf 10671579283)) (node (lf 129205167022243) (lf 9003074085041039229124) (lf 129205167022243) (lf 129205167022243)) (node (lf 1564735) (lf 2056439) (lf 1564735) (lf 1564735))) (node (node (lf 11879587985) (lf 114912656949392) (lf 3178785) (lf 11879587985)) (node (lf 14966579355) (lf 139103322218715) (lf 1490998) (lf 14966579355)) (node (lf 16040583343) (lf 8781695141208057757862) (lf 16040583343) (lf 16040583343)) (node (lf 105015911309471) (lf 16577781975) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 14295408787) (lf 50583239802900) (lf 3342661) (lf 14295408787)) (node (lf 1335331) (lf 12913288357382577635358) (lf 123158187999296) (lf 1335331)) (node (lf 12282388627) (lf 9224444023324234498218) (lf 12282388627) (lf 12282388627)) (node (lf 46734143692805) (lf 17114816731) (lf 46734143692805) (lf 46734143692805)))) (node (node (node (lf 13221798021) (lf 15436677319) (lf 9408965512754617893054) (lf 13221798021)) (node (lf 17593863946260) (lf 9076798001593970114710) (lf 3309935) (lf 17593863946260)) (node (lf 1324114368627269666) (lf 15369789603) (lf 138552827412566) (lf 1324114368627269666)) (node (lf 12416639129) (lf 1007715) (lf 12416639129) (lf 12416639129))) (node (node (lf 148437157003280) (lf 7315529805) (lf 3162383) (lf 148437157003280)) (node (lf 1319061) (lf 9224371956933029675162) (lf 116559775957036) (lf 1319061)) (node (lf 59926672416805) (lf 9003074083391570215076) (lf 59926672416805) (lf 59926672416805)) (node (lf 69823350956091) (lf 2056419) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 5570207763) (lf 6107603027) (lf 3211559) (lf 5570207763)) (node (lf 35736342749209) (lf 15101305045) (lf 109963645616186) (lf 35736342749209)) (node (lf 1369121227842879504) (lf 1908841) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 140200551833775) (lf 8523849851) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 14295408773) (lf 8117540287063797563540) (lf 3162443) (lf 14295408773)) (node (lf 8338730055520019054755) (lf 1843297) (lf 138551351017536) (lf 8338730055520019054755)) (node (lf 409620) (lf 68726792429645) (lf 409620) (lf 409620)) (node (lf 11953940561512800755716) (lf 2072701) (lf 11953940561512800755716) (lf 11953940561512800755716))))) (node (node (node (node (lf 1409359877) (lf 117111478853765) (lf 2089087) (lf 1409359877)) (node (lf 10256632915856673923090) (lf 1761367) (lf 3342667) (lf 10256632915856673923090)) (node (lf 6778363941) (lf 53332622835744) (lf 138551887888456) (lf 6778363941)) (node (lf 34638307581975) (lf 139104127639725) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 1188989885118226436) (lf 468418346611163204) (lf 3195139) (lf 1188989885118226436)) (node (lf 6789122479188201341064) (lf 119311441666201) (lf 94568200896536) (lf 6789122479188201341064)) (node (lf 127005875298467) (lf 59930162520101) (lf 1867876) (lf 127005875298467)) (node (lf 1581243) (lf 679987) (lf 1581243) (lf 1581243))) (node (node (lf 5435957257) (lf 15906513101) (lf 3326223) (lf 5435957257)) (node (lf 4228128799) (lf 53332555767885) (lf 139649520484396) (lf 4228128799)) (node (lf 4228243495) (lf 495453140528414758) (lf 4228243495) (lf 4228243495)) (node (lf 69823350956063) (lf 9224480056518695862450) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 5704425491) (lf 14698586323) (lf 3260721) (lf 5704425491)) (node (lf 10625612834976808763408) (lf 1826911) (lf 126456320278586) (lf 10625612834976808763408)) (node (lf 450611) (lf 128108608659657) (lf 450611) (lf 450611)) (node (lf 35738356162593) (lf 8523833435) (lf 35738356162593) (lf 35738356162593)))) (node (node (node (lf 4630683653) (lf 954875284611965060) (lf 69827176546366) (lf 4630683653)) (node (lf 100615985504407) (lf 47834259308566) (lf 3277151) (lf 100615985504407)) (node (lf 15369281699) (lf 9445746397716005126304) (lf 126458065109076) (lf 15369281699)) (node (lf 135801968320663) (lf 1957999) (lf 135801968320663) (lf 135801968320663))) (node (node (lf 13490004101) (lf 8560262138234951729288) (lf 3285391) (lf 13490004101)) (node (lf 7969822190145161576584) (lf 123709622395033) (lf 123155503644696) (lf 7969822190145161576584)) (node (lf 1044936279761125512) (lf 486445941139456036) (lf 2080894) (lf 1044936279761125512)) (node (lf 1581229) (lf 2007267) (lf 1581229) (lf 1581229))) (node (node (lf 14026940557) (lf 53331750395921) (lf 3227927) (lf 14026940557)) (node (lf 6375858207) (lf 12839366271999406669900) (lf 117659958689846) (lf 6375858207)) (node (lf 16040468655) (lf 131407143297191) (lf 16040468655) (lf 16040468655)) (node (lf 69823216672799) (lf 17114783975) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 10182981044251920580612) (lf 1744981) (lf 3309887) (lf 10182981044251920580612)) (node (lf 10805780625) (lf 69825498701855) (lf 109964048269376) (lf 10805780625)) (node (lf 3959873587) (lf 7449976939) (lf 3959873587) (lf 3959873587)) (node (lf 4362469408) (lf 16980599003) (lf 4362469408) (lf 4362469408)))) (node (node (node (lf 13221568645) (lf 179226167279687) (lf 9445881521099733975230) (lf 13221568645)) (node (lf 1253401) (lf 9076798002144061571222) (lf 3211631) (lf 1253401)) (node (lf 1368103) (lf 7181459491) (lf 125358687682646) (lf 1368103)) (node (lf 9076626847213796245654) (lf 1648386740300103726) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 9731940485) (lf 1679437) (lf 3178761) (lf 9731940485)) (node (lf 12550627475) (lf 6241869907) (lf 100067101294636) (lf 12550627475)) (node (lf 26941055131685) (lf 9003074085041039229092) (lf 26941055131685) (lf 26941055131685)) (node (lf 35738356244535) (lf 2023651) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 14027071633) (lf 123159329734800) (lf 3277089) (lf 14027071633)) (node (lf 12819095703) (lf 139103053766869) (lf 138550679928886) (lf 12819095703)) (node (lf 1450033) (lf 9076843046387410583718) (lf 1450033) (lf 1450033)) (node (lf 140200551866551) (lf 16577781943) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 10268876933) (lf 46734747664404) (lf 3211591) (lf 10268876933)) (node (lf 2617548835) (lf 140202833862875) (lf 125357211287616) (lf 2617548835)) (node (lf 12550824099) (lf 1941613) (lf 12550824099) (lf 12550824099)) (node (lf 55530236715013) (lf 17114816699) (lf 55530236715013) (lf 55530236715013)))) (node (node (node (lf 7231862348606289805445) (lf 15436792007) (lf 141304359002337) (lf 7231862348606289805445)) (node (lf 17593863946248) (lf 123709622509781) (lf 3342703) (lf 17593863946248)) (node (lf 11745419427) (lf 15772475619) (lf 139652339056726) (lf 11745419427)) (node (lf 279255615845777434) (lf 1007699) (lf 279255615845777434) (lf 279255615845777434))) (node (node (lf 1433745) (lf 6241755205) (lf 3211535) (lf 1433745)) (node (lf 1810593) (lf 1810525) (lf 117659287601196) (lf 1810593)) (node (lf 3288719403) (lf 9003074085041038983332) (lf 3288719403) (lf 3288719403)) (node (lf 35738356211759) (lf 2056403) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 3422740499) (lf 5704933395) (lf 3227943) (lf 3422740499)) (node (lf 53330676293663) (lf 16980386013) (lf 116560715481146) (lf 53330676293663)) (node (lf 11879702701) (lf 7047274597) (lf 11879702701) (lf 11879702701)) (node (lf 140200551833759) (lf 8389615723) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 1237015) (lf 9003002018649834406036) (lf 3195211) (lf 1237015)) (node (lf 1351717) (lf 53332690051105) (lf 139650862661696) (lf 1351717)) (node (lf 3355738132) (lf 68726792429613) (lf 3355738132) (lf 3355738132)) (node (lf 11953940565911115702276) (lf 8389607532) (lf 11953940565911115702276) (lf 11953940565911115702276))))))
set_option maxRecDepth 65536 in
private def p1652099 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ce293835f0a51 0x62a29ac20504f5 0x70429bc28d074e 0x119229cc08505da) (w 0xf40ae843d0946 0xffa29ec0490a77 0x10d4219453f87c6 0xddc1ff44338006)) (q (w 0x150e031817c8a83 0x8c421484a10901 0x59c0be45458006 0x15260b4817a8a8f) (w 0x10a6001842b0851 0xf421384a5087d 0x38c0f5442b8006 0x15360b4817c8a97))) (q (q (w 0x111a2a7c10702f5 0x9fa223c03d086a 0xd4a2a8c07304d2 0xcea2a9c31906d2) (w 0x11fa13cc3c104f2 0xf4118843f094a 0x118624d84608aab 0x122abc26900c1)) (q (w 0xf0413d455980e6 0x156e1e68205066a 0x157615680730159 0xf0418e85590501) (w 0x99c13f4559879a 0x4c407d81148abf 0x34c02040fb8266 0x642099c14d022b)))) (q (q (q (w 0x6620a6c12102e6 0x59c0c441998776 0x4840b981968777 0xf34102833a8ac3) (w 0xd3e1a7841c8ac7 0xffa20ec3e30801 0x10122b2c3dd06fe 0x4ba2b3c3eb0792)) (q (w 0xc6419a4569824a 0x15b6087812e8ad7 0x15be15780f1015d 0x65a2b8c1230081) (w 0xf0413f45738242 0x48c0e981908aeb 0x15e617584108aef 0x114c1188435090d))) (q (q (w 0xf2c132827e886b 0x105a229c07905ca 0x1022bdc2f907a2 0x8c20ecc1d903b6) (w 0x2dc2ab41db88fe 0x15fe1d084008afb 0x10422c0c1c90315 0xe9c13b45838742)) (q (w 0x161e035858582fa 0x16261148047044d 0xbea2c5c25b0519 0xffa06ac0d50576) (w 0xdac10d42bb87ba 0x1ec140458d843e 0x164618d83348b1f 0xcea2c9c10f066d))))) (q (q (q (q (w 0x16561e68113041a 0xc6410283670675 0x165e133828286cf 0x1bc21284a30891) (w 0x44c09744498006 0x110c24d846c8b33 0x60a236c03d03a2 0xb5c2cb459b80d6)) (q (w 0xcbc1ce83fe8b2f 0x167e1b4812c8b3b 0xcec1258017041d 0x1654089812f066e) (w 0xc641b48592802f 0x8c42178482841f 0x14ba217c48d0497 0x6740ca448387d6))) (q (q (w 0x1ac13b45938122 0x168e1b483368b43 0x2722d2c1b50325 0x24414c45a781c6) (w 0x16ae12d82728b53 0x65a240c4810461 0x4940c945ad8126 0x16c608385488b5f)) (q (w 0x62a21fc43f0079 0xe9c13a45b38102 0x16de0b3817a8b6b 0x15122dcc39f04e9) (w 0xa12189c313062a 0x28213ec27d0762 0x54c08a428580d6 0x9fa08ac197032a)))) (q (q (q (w 0x59c0c6415385ca 0x121e24382308b77 0xbea2dac5b502f9 0x9ae14c829b04d6) (w 0xa3a17dc4a10875 0x5040c4443b80fe 0x11ce25084728b7b 0x16fe25184250005)) (q (w 0xcda2e0c3dd0821 0xa5a2e1c3c90226 0x5f22e2c07f05ce 0x1ac2da45c78afe) (w 0x172e1ee84008b93 0xa3a2ccc02f0b31 0xebc19c45cd84b6 0xe7c1394339867e))) (q (q (w 0xed420c42738802 0x77c020433f8836 0x24405541dd83ba 0x64c047857083bf) (w 0xafc2e543b5832a 0x13b417584e08833 0x126c221441b89c6 0xa541dc829a8887)) (q (w 0x10740d484da852b 0x10f425184548537 0x39e01e80e70b9f 0x171a2e7c5cf0079) (w 0xd405845d180d6 0x175604882948ba7 0x2561ec80950329 0x115e233849b08ad)))))) (q (q (q (q (q (w 0xe5423f84a5092d 0xb2420e44678462 0xd3e1a7819a88ff 0x11f425184950705) (w 0x128c22c43838462 0x1096001810b084a 0x4ca197c3a5065d 0x109c001405580aa)) (q (w 0x109e035854c8267 0x1372221c4430079 0x165a23ec4e706c6 0xf341b344958796) (w 0x125e0b7858086cf 0xed22bbc1710aed 0x10b400143b5833a 0xe2188002885b))) (q (q (w 0xf2218c4410079 0x111401e443d887a 0x8c62428230807b 0x4ca21ec4a30879) (w 0x12940ed4133894a 0x1106250847883b7 0x113a222c4a10895 0x128422f444b8942)) (q (w 0x10b624d842c889f 0xf2001c4910005 0x1244118403d8922 0x12041be810a8463) (w 0xdf62df842908b2 0xd561aa83b706b1 0xcf21acc1670315 0x5b421443b7879a)))) (q (q (q (w 0xf3429a445f82d6 0xf3418d83c688f3 0xa5c1ea821c890b 0xebc2ba4491852a) (w 0x12422384928937 0x100406482b505e6 0xf742e081eb03d2 0x2a409480aa85e7)) (q (w 0x4a608b818d00fe 0x6361d683bf04fd 0xd461e7839906a1 0xe6601e849d0729) (w 0x9d21d6c06b02f9 0xbbc2aa425f84be 0xc441a442e985d2 0x10c422082188927))) (q (q (w 0xb0416384868943 0x128e1f485788583 0x15e21b9c3730735 0x10c21cdc3e9037a) (w 0x22a252c1c5038e 0x72c208453585de 0x15d60de84108397 0x72e1f482ef0395)) (q (w 0x160606380c90821 0x9d2045c2eb0115 0x27212ec25d056a 0x7aa2cbc0dd019a) (w 0xb422ebc0dd0376 0x9da246c24b091a 0x148213bc275047e 0x12322ecc52f083e))))) (q (q (q (q (w 0x97413a848d84ee 0x9d6065809c84bb 0x10fa2edc45f0901 0x7ba0e6c1cf039a) (w 0xe2411a41cf81c6 0xe2e1c582348713 0xcf22eec3890a4d 0x384218431d863a)) (q (w 0xb3e21782ce8bbf 0x68a217c3a30691 0x30e0dd81eb0186 0x33606280cd0609) (w 0x10021d8c3b10669 0xbac20645e1858a 0x17960e184108bc7 0xcec1d783c10501))) (q (q (w 0x1219dc3cd040a 0x179e0b983af82ea 0xd1a09ac13501f9 0x110424045e981ee) (w 0x59c0e1818a8bd7 0x5fe084817e8bdb 0x7042f7c0df03d5 0x1fc17384908383)) (q (w 0xd5e18c83568923 0xeb22f8c2150689 0xe9c14645f382ce 0xd12040c0810b66) (w 0xf9c2aa45b38746 0x17de0fb845e8beb 0xa2a2fcc5830311 0xf942fa45fb84b6)))) (q (q (q (w 0xf1406c80948beb 0x25614a829904d6 0x36617582ed08d9 0x4ba135c059010d) (w 0x5ea14ac0130032 0x1940be4299865e 0x10fc218813308be 0x5ec034845e85db)) (q (w 0xafc13f432f8306 0x3940f745fd80c6 0x6fc07285548bff 0x18060f481ef0382) (w 0xffc12182c30901 0x1e413e46038802 0x5f42fe84008c0b 0x181e10a82908bfb))) (q (q (w 0x18261ef837b07fd 0x10bc145460b82ba 0x11c02183068c1b 0xc641e483348087) (w 0xcd60818428808f 0x183e0bd83a50661 0x10c2308c1f30b09 0xc24182804d019e)) (q (w 0x34405646138286 0x11423640d18162 0x15a60ce85688c2b 0xdfc0bd83a107fd) (w 0x2342ae4617820e 0x186e0b3854e8c33 0xa661bf81070531 0x18761ef837907fd))))))) (q (q (q (q (q (q (w 0x120c8c1990321 0x16b20ccc113021e 0x14c09745ad82ea 0x5cc0024053825a) (w 0x2ac00980ae825f 0x5cc09381968027 0x1a401180a0824f 0x1e4156827c8047)) (q (w 0x3e409f842a8c3f 0x3e607281e70342 0x73421f82ef0821 0x79e1238256839b) (w 0x91e0e28393081d 0xbe01782090459 0x1f4116c3c10505 0x5409842578b2a))) (q (q (w 0x14c0b14015825a 0x9241084053825a 0x8d2096c28104fe 0x95c18d82e305b2) (w 0x10320b1c595041a 0x35c0c9421187ba 0xe7c14540d7832e 0x180a124c2eb0af2)) (q (w 0x94418342578c3a 0x9b4049829c84a3 0xd861b0849285c7 0x5c409181d30325) (w 0xd5e1b4835683a7 0x1662249c36d0b21 0xf5c1ab459186da 0x79c19c4599824a)))) (q (q (q (w 0xbe1b68209005e 0x9520f3c5b3051d 0x340374245848a 0x7dc084833080df) (w 0x6e4072843083ef 0xd42198c1e903de 0xe141c44351863e 0xe1e1c3838a8713)) (q (w 0x16b2171c3d905c5 0xe1c261438b87b2 0x4d60bb8134870f 0x17822d4c3d90b51) (w 0xf340b145ad87c2 0x5e2c8801682c7 0x172a017c113005d 0xc8c09a45918592))) (q (q (w 0xc8e1e083b0826b 0x78a1d8c5cf01d1 0x35c0c980fd02a2 0x78e165840281fb) (w 0x16ce208814b0819 0x173e21483810901 0x6940bd813b07fd 0xf742bc413b82d2)) (q (w 0x17860338132834b 0x6222e2c5c50821 0x7a2310c1670386 0x56c2aa4623836e) (w 0x189e0fb84488c4b 0x17fe252815b0bfd 0x7a40f5805b01f1 0x6f41f481a3001a))))) (q (q (q (q (w 0x5a40e585490a9a 0x72e03585a681f3 0x162a2d3c07f0521 0x3dc215462985d6) (w 0x18ae10a828a8857 0x18b603280690865 0x18be08b807f0321 0x164e1ec81710b25)) (q (w 0x65a318c1f30b41 0x18d603f863382e2 0xc1a31bc1bd03d5 0x9f231cc3050476) (w 0xa8423c463b840a 0x9ec00d827e8543 0x9ee081837c8037 0xa821bec1990b3d))) (q (q (w 0x6d40c842a184ca 0x50c176459f822e 0x18fe103827c8c7b 0x8d220fc41f0a59) (w 0xd9428246418416 0x179c1e346438a4e 0x19161b483190b2a 0x179a1f9c3f30909)) (q (w 0xcf200ac125002a 0x16341a94647870a 0x1c4002435386b6 0x15400c812a86b7) (w 0x16360158013015a 0x29a00bc369002d 0x65c00a829500aa 0xac0ce81250322)))) (q (q (q (w 0xcc07780b0802b 0xa5624286408067 0x7e0898037003d 0xed201bc1210ad9) (w 0xfd4320448583ba 0x181617286048adb 0x102324c05b0891 0x9b4002464b81de)) (q (w 0x193e15184528c9b 0x163a328c1b503d5 0x4940c8458f841a 0x179c0cb4653833a) (w 0x560ce8125002a 0x2a22c7c3cd0b1d 0xa603b802901de 0xf0c09280170bcd))) (q (q (w 0x162401240178766 0x2dc03045898452 0x15ce2b98004816f 0x1574056807b0bce) (w 0x18406a82e28abb 0x452030c26d0126 0x2342be40d581de 0x1dc002457d82e2)) (q (w 0x35232bc0710cab 0x119c20640a38146 0xf5c09346598b66 0x12fc1cd84b8824f) (w 0x19761b786588cb7 0x197e28e839b09d5 0x17aa330c16d010d 0xf941f382190472)))))) (q (q (q (q (q (w 0x15e412485ab0606 0xbac2fd423985d6 0x21c02f817c8b57 0x71c2f7405f84d6) (w 0xb2c1b78466810f 0xac002426b8586 0x36c03185eb814e 0x6d40b281eb02fa)) (q (w 0xe2c3298197024e 0x67409283d70122 0x7a40b285a4824f 0x4c407f815702f6) (w 0xf5c01a836b0ad2 0x145a098c19d024a 0x5b42bc85030c4e 0x60c1d083a502d6))) (q (q (w 0x55c09580ff02f6 0x2940da864303d2 0x25c0b886330326 0x4c410d8357033a) (w 0x1922052c3d7024a 0x15340d18103001a 0x5a41f481bd0a92 0xd4a0abc4e10a2e)) (q (w 0x6d41c781930786 0x4941eb8579081a 0x164224416585d6 0x5ec0fb828d0206) (w 0xe841ce839f02fa 0x139426e836502ca 0x2940ab82eb0736 0xac410d826f06ae)))) (q (q (q (w 0x4941eb8097024e 0x14842978131033a 0x18d426d40a589f6 0x5941cf83e9051a) (w 0x13cc175812507ae 0x145c1cd84e4824f 0x55e32f865b0aca 0x64e28e86290a25)) (q (w 0x7ac1c980e50885 0x7ba0d1c0870826 0x17fc0d141f782b6 0x21c02f84510896) (w 0x17a1abc58b0347 0x39a1b5c1db089a 0xc1418185810096 0xbfc0f5404b8b66))) (q (q (w 0x18409085ea81cf 0xf640ce81970146 0xfa42ba40618122 0x6421c9c4e70147) (w 0x3ac02081230ca2 0xac05380db01de 0x5d40b98005033a 0xac4048821d00c2)) (q (w 0xf642b9417384de 0x5cc0388077025e 0x9bc1588091033a 0xfa4274412f814a) (w 0x15c40c841738822 0x5cc175851a8787 0xf0c225c1b502e7 0x5ca2b8c0ef01d6))))) (q (q (q (q (w 0x15ce09782a7035a 0x12e22bac1ad0725 0x96c14681a30366 0x6b427384e10836) (w 0x61404b8573037a 0x15ce09782a7014a 0x146210bc2170695 0x6f40b945fb8c52)) (q (w 0x17fe0d6817389c2 0x14b2313c07700c1 0x18a60a681b50b82 0x18ce05380eb0c95) (w 0x15dc31486358cae 0x532314c035033a 0x112e0ce86570896 0x18a42258571014d))) (q (q (w 0x112e01a82a7033a 0x162a2b8c5910a39 0xbac225862980fe 0x15cc09782a70ae2) (w 0x5c405184de825f 0xa8c2b0865700c2 0x29a051c19d07b2 0x8a2225c03101de)) (q (w 0x138423e8229842a 0xa0c1f481f109ba 0x15840da83b90822 0x840158005029a) (w 0x8541244021833a 0x137427081b50493 0x36c07586370786 0x1e42258021014e)))) (q (q (q (w 0x9242704021833a 0x6d420883e909ba 0x5d42ab80b50786 0xb9422581ad0042) (w 0x28c15883cb00f2 0x29410e812f033a 0x182010c0a50aea 0xa742b083c50cae)) (q (w 0x106a030c19d07b2 0x1840d680a781f2 0x8417380a5043a 0x2d60d684de8043) (w 0xa9c15685090736 0x1382010c12f0042 0x9261cf83e9051a 0x6f426e860709c1))) (q (q (w 0x9261c982490822 0x106e0d680a7814e 0x106c23ec2ad0a21 0x294010807f0122) (w 0xb9c0514021825e 0x3ac2f5406180c2 0x674225814d0786 0x28c0ea80408147)) (q (w 0x1e422585770afa 0xe4421a441b833a 0x84402f82430586 0x197c04382bb0b96) (w 0x106c02fc2490726 0x28a124c185012e 0x7ac27081b50afa 0x1e42e582ff0c6e)))))))) (q (q (q (q (q (q (q (w 0xac412482eb0a3a 0x4bc052821d00c2 0x39412840618042 0xb2c16183910aaa) (w 0x172c1088247010e 0x28e28e850307ba 0x5ec0be844500dd 0x103428383910c06)) (q (w 0xe9c1cf8263042a 0x1be051828d0522 0x84415d85b304d5 0x1bc29583dd0b96) (w 0xba4234860a80df 0x12fa051c2ef007a 0x91c051815b0352 0x172c12182ff03de))) (q (q (w 0x147428c83dd07fe 0x244053806f05d6 0x8423e806100fe 0x8609780a5012e) (w 0x1584225862706b5 0x15dc2c981d50082 0x136c0ce83d902e2 0xa9c10e841107d2)) (q (w 0x1dc3194061814a 0x48c0ba80050056 0x1840da8191032a 0x1860ce83d90ac2) (w 0x136c051c1ad09f9 0x18d2097c4a30b82 0x6d40a681910246 0x13cc1588035025e)))) (q (q (q (w 0x840ce826f00c2 0x64408b860c80c3 0xd8c10a84a3036a 0x106c27984ef09b6) (w 0x18427882a3055a 0x8405284f9033a 0x10442cf834880c3 0x646145839f0746)) (q (w 0x13ba0cac58b09e5 0x65427882ad0c0e 0x18403f809109e6 0x18601080a509f2) (w 0xb8c1e286270009 0xa9c2b0821d053a 0xbac27983d90122 0x294010806105ce))) (q (q (w 0x172c28e4021833a 0x4cc22e811a80c3 0x82400f802e814b 0x1240ac83b0803f) (w 0x1482017c1eb03d2 0x85428240218042 0x57c0b08040832b 0x826086812b02c3)) (q (w 0xa3a010c0210a5d 0xc1a128c26300b2 0x3940f7826b809a 0x84404383910aaa) (w 0x172c16582c3048e 0xf1a147c3dd05d6 0x45214ec3f10796 0x24405680ab00a2))))) (q (q (q (q (w 0xb42f3405187b2 0x25402880ad043a 0x14aa153c3d90122 0x1962158c50f0b22) (w 0x13f41ee84bb0c12 0xba6065828c85c7 0x64204ac0910129 0x68c05341918b4e)) (q (w 0x5cc175839b0972 0x6b40b982eb0726 0x87404a8185012e 0x2560d98021033a) (w 0x5ce1b182150321 0x137a0d1c657054d 0xbac1cd84b906ae 0x23403880ac85df))) (q (q (w 0x1dc10f801e86af 0xdb401b80050346 0x7e0ce803506ae 0x24415385610ca9) (w 0x6b42724037833a 0x25400f81a381f2 0x1954056435b8042 0x162c03f83938ac2)) (q (w 0xbac1cd81ad09be 0x67401a83570bfe 0x18140f883328747 0x3ec1ba835d06ee) (w 0x1540a8815501fe 0x74c1da823501fa 0xf1413380050246 0x126c10382010082)))) (q (q (q (w 0x344058827f031a 0xb9430281b30066 0xd5c01b83a300f2 0xd6c192819d0042) (w 0x2ba019c095006a 0x139a02ac0ad017a 0x54a04ac0f9035a 0x6b426e40bd80f2)) (q (w 0x146a068c191042a 0x6cc17740fb87b2 0x61404b80fb035a 0xee401080bd012a) (w 0xdb411740338066 0xda04ac035040a 0xde0ce82a700e2 0x34207dc3c90345))) (q (q (w 0xbac2ba819d06be 0x2ba068c39b01f6 0x3561d583b301aa 0x35403f858b0a21) (w 0xf2c0ce80d1006a 0x8401b85ff05d6 0x12019c0330756 0xe2c32985610b1a)) (q (w 0x4941eb819d0122 0x65c2c683ae81a3 0x1fc06ac6530ac2 0xbac0b2839f051a) (w 0x4941eb819d0a36 0xce010803301a2 0x13840f581710b49 0x6642b440fb81f2)))))) (q (q (q (q (q (w 0xe7c0b240fd86d2 0xda0a8c2eb051a 0xe4a01bc02107b2 0x2f20a9c19d06ae) (w 0xa3427882590796 0xd40a9807f0b16 0xf0c0da812e82cb 0xd405780ef01d6)) (q (w 0x674175817309de 0xee405e84f10c52 0x5cc27781650756 0xdc279819d05d6) (w 0x49a057c02109f2 0x8401980af01a2 0x15c42844033833a 0x141c2c88500815f))) (q (q (w 0x49e1478192817b 0x2f401a815300fe 0xbac0ce82b102e6 0x179c08a412f815e) (w 0x2b4055844b0056 0x12056c079033a 0x8240af812b0222 0x74c053801f02ae)) (q (w 0x2c407780410246 0x23403f8079033a 0x29a00fc0ad011e 0xc401a804103a6) (w 0x2b403f808f003e 0xdc0ce8021025e 0x8402a401f8066 0x5cc05e4055833a)))) (q (q (q (w 0x2bc175806f0bf6 0x1fc09382b080df 0xcc01b80af00aa 0x2ac0a6865680ab) (w 0x15dc02080eb03aa 0xd402f806f00fe 0x2bc17580550062 0x6740108185012e)) (q (w 0x2c2018c033006e 0x1e413f819d017e 0x18202ac3b90756 0x4d202fc24905d6) (w 0x63c0538005021e 0x190402f807f011a 0x1540158035025a 0x9fc14082bf05b2))) (q (q (w 0xeac1dc803100f2 0xcc01b8021003e 0xf5c0ce80d4803f 0x1fc0a8402b824a) (w 0xae0ce80af0056 0x126c108838f06a5 0x172c07d82bf05fe 0x54409283d70a3a)) (q (w 0x67403c80ad00fe 0x7c068802b07ae 0x148427d80330042 0x860d684ec803f) (w 0x7c297402b8a9a 0x3407b8448803f 0xce13680b68063 0x179420983e50731))))) (q (q (q (q (w 0x11dc16381da806f 0x8641f283e70472 0x9aa02ac5ab0af2 0x5e4019405f8092) (w 0x18616480a28067 0x9fa037c06704bd 0x1792047c3cd0832 0xf740e185cb01ce)) (q (w 0x62c24885c08147 0x127c1278446814f 0xd0c055c39508ce 0xa2c20983070292) (w 0xf941f381890a72 0x70c2f283a1073e 0x5dc14e40ad85d6 0x17f427e40af8642))) (q (q (w 0x17141ac40b784ca 0x2fe0318546817b 0x34622f810102f5 0x3562da806d0bc2) (w 0xb1c17f85f50821 0x56c218843f01aa 0x21c0f481eb02b2 0x3e40d684c881ab)) (q (w 0x3ae00f84cb01cf 0x136a030c06109b5 0xb02077c1c9035a 0xe406681cd07ca) (w 0x4cc22880890076 0x62207dc433085a 0x16ac20985830686 0x1560e182eb00aa)))) (q (q (q (w 0x3940f6804d0611 0x3ec22881190886 0x17b403780cd0112 0xda026c1c30c42) (w 0x104c07282150292 0x2b402a85390b56 0xbac2fc81c305d6 0x1b402640378386)) (q (w 0xde01b816702fa 0x188420981490be9 0x37c07282ff0bca 0xdc16381c303d6) (w 0x3ea01bc0eb012e 0x4040e484970946 0x6cc0d684bb09b6 0x5f40bd806d00ce))) (q (q (w 0xdc075809702ce 0x13607c80b4806f 0x13aa01bc03709e2 0x354262405581f2) (w 0x152037c1c30b22 0x135c03781a90b22 0x164427e40558b22 0x15601b801f00aa)) (q (w 0x133427880a30a25 0xde00f803700aa 0xc202ac01f01cd 0x18842f685b700b2) (w 0x25c018c16702fa 0x15401b806f84de 0x178c32e82ba80ab 0xbac14782cb0586))))))) (q (q (q (q (q (q (w 0x135c26783dd0b96 0xc613780970062 0x6a425b40898546 0x132404784d30c2e) (w 0x135c13280f900f2 0x7c02a808900de 0xdc00f8031006e 0x193c01b403180aa)) (q (w 0x1be2a784ba80ab 0xd6407b80830891 0x10ba044c00d0776 0x854148828b030e) (w 0x3bc044408f86c6 0x9bc04b817d02f6 0x1542798167006e 0x156018801f0996))) (q (q (w 0x136c044c1a905c5 0xb2c16181c9011e 0x13bc175804b034a 0x25c15182ad09e6) (w 0x12ea051c4fd07ba 0xafc27b829b0c36 0x2fc140827f040a 0x13f42798265014e)) (q (w 0xeac05e40a782ce 0x99427e83dd014e 0x6a425d40a789e6 0xf3427b83650532) (w 0x2b627e83dd016e 0x1be27b81a900dd 0x99414080b7840a 0x2f41e6806e817b)))) (q (q (q (w 0x72426d80ad09de 0x2fc0b384f3014e 0x23c044406f8146 0x72426d82eb09de) (w 0x9f405b84fd034a 0xafc16582c309b6 0xbac0d2804b0392 0x25c05f80a300de)) (q (w 0x15427e83dd02ce 0x7c01884cb006e 0x12406283b08063 0xde0f481eb0282) (w 0x1882025c31b0c8d 0x70c04b8359006e 0x7c01884d109ea 0x1240a0842a8063))) (q (q (w 0xde0f481eb0776 0xdc010c1b70041 0x7042db806d00ce 0x7c26c816702fa) (w 0x15601884ff0a4a 0x16dc041800d006d 0x5f428f83590a72 0x20e0b382a300df)) (q (w 0x59c041845300dd 0x136427f80210a4a 0xc402a8515003e 0x15603d85588043) (w 0x1be09e83810c01 0x341ac8059006d 0x18243128600806f 0x6a426340838382))))) (q (q (q (q (w 0xf7c1f0806f0113 0x1074200840309da 0x13b2037c5250b6e 0x6fc0db80830112) (w 0x5f40e085b7006e 0x1bc16582c302ce 0x136429280210a62 0x7e01884ff003e)) (q (w 0x9c01c808b0085 0x7e40998439089a 0x5ac0b686310b42 0x16ac29a4021874e) (w 0x7f41128223060e 0x4cc2df844d08e2 0x5ac0b685a10016 0x6b4254400b874e))) (q (q (w 0x16d4035802781f2 0xc607c80b5003e 0x2a013c01f004d 0xeb40e581c30042) (w 0x2e07182850a96 0x27a010c2c7004e 0x11402f844d0116 0x5b403484a50266)) (q (w 0x5ec0c1832f02d6 0x132013c1c301c6 0x138a010c0310042 0x12bc2858427035a) (w 0x12d2010c01f0042 0xb1c2da40318b22 0x2e018806b0016 0x120422c86090215)))) (q (q (q (w 0x44196845f0b7e 0xb340c185a10576 0xe9c0b5816d058a 0x148c035817d0ba2) (w 0x8400f800b095e 0x4f40d484bc8017 0x21c2a582bb004e 0x38c0f780f909be)) (q (w 0x2c256850b0a26 0x176a005c01f0042 0x18242e3817d058a 0x9e30486248043) (w 0xc600f85c90955 0x12ac018842700c1 0x2c00f84f509e2 0xc624685b88017))) (q (q (w 0x101c0f2826f0015 0x1360a2853a8017 0x16ba030c159004d 0x102c1a5406f87ae) (w 0x21e0b98363042a 0xd8c10a840b03cd 0x96c315408982e6 0x23e20483448117)) (q (w 0xea42e682f10cc1 0x28e12d81850322 0x23e1ce808f0321 0x5ac22884610235) (w 0xea40518361048e 0xc4410a825b030a 0x29e008845e8147 0xec2056c0dd0bbd)))))) (q (q (q (q (q (w 0xe7c01840b58192 0x14f2018c3e507ce 0x7ac1788145004e 0xf742e0840f03d2) (w 0x9e2e582c5059a 0x9c0f4814505e5 0xf74207800b05fa 0x13a42c984d4804f)) (q (w 0x2de0da81bd0386 0x102c1b7836b0b15 0x2243178086817b 0xb9c18682af0a0a) (w 0x1bc29480bd081a 0x135428d8171033a 0x70c0e380b709d2 0x79421081b5037a))) (q (q (w 0xb3415f82bb080e 0x12cc07885cb058a 0x9e01383dd0016 0xcb400880210849) (w 0x5ac0b681830b42 0x9c035817d074e 0x14b415d85cb059a 0x1be0b6817c804f)) (q (w 0xf24025408780ce 0x2261e682788097 0x191200ac3690029 0xf4c1a740b787ae) (w 0xc61ee8030817b 0x5205fc3d30909 0xf3405b401587ae 0x3361f1813a816f)))) (q (q (q (w 0x7ac0f480490169 0x18c15281de816b 0x16041d0818a81ab 0x24c01940e7818a) (w 0xf5c092819a8067 0x14615280508127 0x23e10a808f0145 0x12051c1010a89)) (q (w 0x1ec13e401d803a 0x4d432040eb841a 0x1ee03d863e81df 0xdb42b180550675) (w 0x9841454055840a 0x1d400240f9856a 0x6e13f801b01f7 0x121a08ac3fb0c81))) (q (q (w 0x8208cc38106f6 0x86035858703ea 0x1208dc0ff0305 0x2bc14e812382f2) (w 0x49e1348004815f 0x202095c391081d 0x9c288408185d6 0x7c00584ac825b)) (q (w 0x4b200fc40703ca 0x4b60de84e9035a 0x4be0ae845701d1 0x7ac0a280490b02) (w 0x1602099c40f03d2 0xbc0f5817b0742 0x6cc253813b820e 0x4b400f82fd0962))))) (q (q (q (q (w 0x4c3264141804e 0xa9404885a90ac2 0x874047851b07b2 0xd040ce801f0a0a) (w 0x4ac12e401386be 0x146c12d858b0062 0x2c403f809100c6 0x4c15780350ade)) (q (w 0x7c078819d05fa 0x3a401d815c8027 0x41c2df845508ca 0x183c02481030212) (w 0x14140f981e903d6 0x14a404381310c86 0x5041fe82fd0026 0x4e096801f004e))) (q (q (w 0x162c01880d50a2d 0x7ac06480c50b02 0x3c40d984c1005e 0x9c0a08013033a) (w 0x1354096801f05fa 0x16040a2812e8027 0xba01dc049081e 0xbf4047c1eb01ce)) (q (w 0x2c6009812d003e 0x39c1d085bd0761 0x7a40f580490076 0x4b400f82fd0162) (w 0x159428640138026 0xbf409980130a26 0x144c1ee812d003e 0xbf409d403b8026)))) (q (q (q (w 0x4c286812d003e 0x2c40d984bc8163 0x10a2009c0130076 0x4140c1403b81a2) (w 0x6b427440b180da 0x14206ac1bd0193 0x13a4031851b02e2 0x3141f480310b16)) (q (w 0x2d4017819d0822 0x7ac047815909aa 0x7c17e80d503d2 0x13a2028c0270966) (w 0x4cc1f484c30356 0x9c00f82fd01aa 0x165c026401f80a2 0x13a2026c40f0822))) (q (q (w 0x166a028c1ad084e 0x114142408f814e 0x23c17680ad03de 0xeb42c2816b0022) (w 0x714053c06b0b36 0xc402640b5838e 0x374053806b02b2 0x2d40f481eb0092)) (q (w 0x100a005c00b05fa 0x1512018c2cd0702 0x31c13a404d8b5a 0x2d606782e8814f) (w 0x42a049c1710125 0x116c23881fd0042 0x4419680030b7e 0xb342cd858507fe))))))))) (q (q (q (q (q (q (q (q (w 0x171c1d0816b02da 0x13aa001c06b02fa 0x15ea010c3eb07ee 0x17cc26b40c7883e) (w 0x6d406340d58006 0xa12063c0030a3a 0x5a40a180a70c2a 0x148c071817d03de)) (q (w 0xc035800b018e 0xcac0fe40c7830a 0x24c29583470116 0xb4415a858b00fe) (w 0x51c0a181ef01c6 0x122c23881d10296 0x4404785bf08d6 0x13ac2cd858504ee))) (q (q (w 0xe940b4816b02da 0x6d4005817d0b6a 0xc12d80b5030a 0x1fe06a80c700d6) (w 0xc03f854d0041 0x59c26a402180d6 0x144010407f82fa 0x8401585308043)) (q (w 0xe035800b0006 0xc430481590aa9 0xcb4212400b8b5a 0x16141ff800b0022) (w 0x7ac06e80e10b36 0x7a41d0816b02da 0x14b4001806b075a 0x2e06981e08007)))) (q (q (q (w 0xa010c3890a4d 0x6a4274400380a2 0xcd2028c4c30057 0x19401d406b8212) (w 0xb0c200408b82fa 0x5ec19783a10902 0x22e22f808a811f 0x24e24083e10c05)) (q (w 0x28a05ac2030469 0x23c03480650586 0x33c0538639060a 0x1a42a6408f81c6) (w 0x23c218846d0116 0x56c0ac854b0c12 0x7a2047c0e303de 0x41419740a382b2))) (q (q (w 0x3840fb408b8116 0x8541b18348814f 0x4fc09c853a818f 0xffc0d080c303d2) (w 0xfd415e40c387c6 0xf1a069c26705b2 0x35614183f30ada 0xa0a06ec6090c05)) (q (w 0x21425040e78646 0xeda074c28d0516 0xfe408a4109845a 0x96421d81968217) (w 0x341764115878a 0x81408d833c8257 0xc42d684808237 0x2442ae40318c12))))) (q (q (q (q (w 0xd4151819d07b2 0x4be18c85a2825b 0xb3c19382b70751 0x107430e83ff0486) (w 0xeb4098c3e302d2 0x21c026413382d2 0x196032806e809b 0x187a037c3710751)) (q (w 0x1ba09cc20505ca 0x1004121804d04e2 0x2fa026c54d02d2 0x67404681750896) (w 0x7e001801e80df 0x32c02280090c79 0x27405081eb03de 0x5f40b5818301c6))) (q (q (w 0x27604580dc8013 0x28613282a304fd 0x120205fc2ad00a9 0xec01840dd80d6) (w 0x161400881828063 0xab404a403b80da 0x3c0088180812b 0x4c40bd413b83fe)) (q (w 0x19c018413182d2 0x13209fc17d00da 0xffc036817b0206 0x40e1f181690c22) (w 0x5fa018c0870061 0x3140f5414180d2 0x5161a0821c818b 0x14a20a6c341043d)))) (q (q (q (w 0xc7c29441518632 0x55e1a0853282a7 0x14a20afc3550a51 0xda4294416587ae) (w 0x5d61ea852882e3 0x14a20bcc3cf0a51 0xd9c2944125824a 0x606107852882ff)) (q (w 0x14a20c2c3510a51 0x11c29441878ad2 0x63e1be8528808f 0x14a200ac0150a51) (w 0x15ac29440b7816e 0x2f605e85288323 0x14a200bc0170a51 0x3f429441938aa6))) (q (q (w 0x65e2cc852881fb 0xdca057c0af0a51 0x4bc294419b8682 0x5041f0827a825f) (w 0x15fc200840302f6 0x50630e80650c2e 0x175c09581b90145 0x5a40bd810102fa)) (q (w 0x12c11b82348147 0x14440f881ff092a 0x29c051404b8a4e 0xb8416b82348147) (w 0x48e0bb8122814f 0x4ae1328175078d 0x2ba01bc0c5006d 0x6042e1801d04d2)))))) (q (q (q (q (q (w 0xe140b8812f008e 0x760a981790796 0x63a023c0630929 0x2be09280b704d2) (w 0x3161c281710321 0x81419d80890505 0x1cc1404089879a 0x44c0a6800504ca)) (q (w 0xf3402a8095021e 0x150c0504055840a 0xc601d803080e7 0xdfc083835f0b39) (w 0x41408085ce8077 0x182429f805b0572 0x33420e854d0a92 0x336099854880b7))) (q (q (w 0x62a081c1030261 0x59c2db817d006e 0x41e0bc8416806f 0x4c610282ad0ab1) (w 0xbb206ec0dd0705 0x56c004806901a2 0xc22068c0e303de 0x14fa099c24d0596)) (q (w 0xbd20a9c54901ba 0x17c1a6809f0512 0x5741cb8039008a 0x123c234849d01ee) (w 0x1514189808b065e 0xb0c049824b0462 0x7bc2a581430596 0x38c004806900ca)))) (q (q (q (w 0x8f404583828073 0xc24309814107c2 0x152c01c84030802 0x15201cc0e303de) (w 0xaa42904045855a 0x17e16d852080ab 0x1482045c2ab0a41 0x3c4290409f85be)) (q (w 0x50616e852081e3 0x14820aec2f90a41 0xabc290417785ee 0x63e15285208317) (w 0x14820d0c29f0a41 0xb5429041a385a6 0x3b60768520834b 0x1482079c0f30a41))) (q (q (w 0xc3429041ab8616 0x6f618785208373 0x1ea0dfc2fd0845 0x15c0d5407b855a) (w 0x43c07d40578372 0xc942ee83b70032 0xefc1728283077a 0xf241f683ef0c82)) (q (w 0x120c00f85108033 0x660d884fb0032 0x11e207dc1250325 0xe0a0c9c2670346) (w 0xe520d1c24306de 0x59407d41ab8932 0xea402e817c81f7 0x176035832702da))))) (q (q (q (q (w 0x1ae1e8815d082d 0x188c0f580490185 0xa4a024c16f036e 0x6ec2f740c382ba) (w 0xde0db803682df 0x3f20dbc3630be1 0x37200ac015011a 0xf7c120817b027e)) (q (w 0x100413984030afe 0x60a046c0870b5a 0x6da008c011001e 0xf7c1ff837106de) (w 0x5840cc805281bb 0x5c06b8269029e 0x2dc07d8171015e 0x158a00bc165024a))) (q (q (w 0x17dc049405386da 0x16741bc817b0c1e 0x86422081aa8127 0x104c1cf83e50516) (w 0x119a057c2eb0af2 0x2bc021822b047e 0xe3c109815f06ba 0xd0c0558303022e)) (q (w 0x6240a4839f0516 0xf9429b80850b06 0xbac2bc83e70826 0x94000811c8087) (w 0x10dc231823f0456 0x10f401e80e90bea 0x2ac1ae83030086 0x524109834302be)))) (q (q (q (w 0xe3c0c4828b022e 0x2141cf83e707ca 0x14dc2bc84130b06 0x136a000c08105d6) (w 0x7240e181ad0362 0x54419b40018002 0x2060c585d28087 0x2ae045805f0aa1)) (q (w 0x2be010861b070d 0xbe1ac8085005d 0xaa022c04502ad 0x1412042c4c3006e) (w 0xce41b1831b016a 0xf241c48043066e 0x564218404386ba 0x81412240b582b6))) (q (q (w 0x2ec05c8495037a 0x2e60d2817701a6 0x6f40dc818b04a9 0x144400184b301e2) (w 0x6940bb82330172 0x7640aa800a8173 0x105402b81b903ba 0x2e1e8818f00d6)) (q (w 0xbe001802f0109 0x130c0598137033d 0x152403181b30182 0x13a402781690a9a) (w 0xbc26a81d703ba 0x7ac0f480db037a 0x2e4293402f836a 0x66c042861b007e))))))) (q (q (q (q (q (q (w 0x5e420284d5015e 0x105c19f83ab07a6 0x794005851b005e 0x27c29780030966) (w 0x149c01085668017 0x130c2d884e8805f 0x5dc01781b3035a 0x2e297809f0016)) (q (w 0x130a00fc26f003d 0x2d4198402f8366 0x15240b781010852 0x2c404381ad09d2) (w 0x7c005802f805e 0x120c00c80128017 0x1762009c00304de 0x4c005801f005e))) (q (q (w 0x1b4026853e8017 0x4e1f1816902fa 0x7e005852d01ea 0xc259807100dd) (w 0xbe00580270a5e 0xb141d4831702a5 0x2340098067059a 0xf8c0b4825b02fa)) (q (w 0x2f2009c00b0a5a 0xa401681dd028a 0x7c00280770152 0xf142ea802f01e2) (w 0x11fc0c7815d052e 0x9c29783d30a5a 0x4c28d80910016 0xc259808509aa)))) (q (q (q (w 0x5740488297077e 0x11fc009851b031e 0xf4c29680030966 0x9c297808509aa) (w 0x14b401880510016 0x43400240038016 0x6740c386190222 0x2e1ae8045006a)) (q (w 0x4b404a814d0029 0x186c0424013806a 0x149c040819d09aa 0x50407880790c76) (w 0x5600185110116 0xa6426181030055 0x5428285270c86 0x48410a8114803f))) (q (q (w 0x5e1dc819d002e 0x43c09a804909d1 0x3cc0768040804f 0x59c013811f0252) (w 0x190428d801709aa 0x9fc2af80a1000a 0x3ac2a8827d031a 0x54282808b03ca)) (q (w 0xc288801f079a 0xc0a08510802b 0x7c03c8014803f 0x2da00ac0030a22) (w 0x16dc27484d50216 0x1407f82690a92 0xf340c0812f0322 0x86c0c2401f82e2))))) (q (q (q (q (w 0x4ac0bf81a9071a 0xb3c09180ff046e 0xf841ef84e902f6 0x14fc29783a107b6) (w 0xddc15d840307fe 0x5c40a88163003e 0x9e1fe8511079a 0x149c066861700a1)) (q (w 0xc00a84b3004e 0x6e093801a804f 0xec26180cd0055 0x9c00a84b30a4e) (w 0xdec15985448053 0x130c1058235020a 0x4840d4831d026a 0x1d40c1800501fe))) (q (q (w 0xddc1e6806300fa 0x44c10681088057 0x65407c402d879a 0x6c01980550a36) (w 0xc72017c141000a 0xbc087812101de 0xdec16782b3005a 0x90c01581a90986)) (q (w 0x5ac2bf84d509d2 0xf340a0816702d2 0x85a015c3770a22 0x52c0a3828d0456) (w 0x26c15b82b504a6 0x100407080ad0132 0x4ec1f081ef03d2 0x11d42448119027a)))) (q (q (q (w 0x18b4212842908f6 0x5f4034817b064a 0x9c01480650056 0xbe00a84b30006) (w 0x68428282150a35 0x3dc00d834900aa 0xc60a080f5062a 0xc42128381005d)) (q (w 0x5ec0318069005a 0x12cc032802b02fa 0xc940138141002a 0xc2888029079a) (w 0x1542ad401586ee 0x541ae83630a0a 0xc288814106ee 0x14a00ac029004e))) (q (q (w 0x11e400d83c1021e 0xd8c0b1850500aa 0x6e1e6814106ba 0x30a015c36d0111) (w 0x146c0d0826507a2 0x14140a28227042a 0xb3c11d823f0056 0x5ec201806301fe)) (q (w 0xf841ef852f02fa 0x6c1ff82bb0742 0xc2888141002a 0x146a00ac029004e) (w 0x164c28d401b8452 0x33c26a84b3051a 0x184041808f0196 0x6d40a181a90986)))))) (q (q (q (q (q (w 0x540f781eb0266 0x9e1ee83e1073e 0xa609e81e300c1 0xa0416c81230529) (w 0x99405083d10b1e 0x41a015c3cd0546 0xa3412882e7042a 0x1640da802b0a36)) (q (w 0x404014844903d2 0x37c25981a90986 0xc288802701c6 0x7941fe8015037e) (w 0x14bc1f0839f07b6 0x5f4006806307ba 0xe4259400d8742 0xc28880bf02fe))) (q (q (w 0x9e1ef83dd002a 0x3fc013800d0a09 0x109418985e8801b 0x2403280690346) (w 0x100416582c3013a 0x1622013c3ff002a 0x11cc17d810503fe 0x37410a86030706)) (q (w 0x12cc03c80a10a36 0xddc0978363004e 0xafc16182cb07fe 0xf3419280150802) (w 0x9e07f80030a22 0xdb410285410671 0xc28880270a0a 0x34274402781fe)))) (q (q (q (w 0x5ec006c02707c6 0x18c1bb80e6804f 0x100415f800907fe 0xdb410280130966) (w 0xc28883cd002a 0x9c0b384d50742 0x68c05283468027 0x8c0e7809d0286)) (q (w 0xe94192854b01c6 0xb0c0b6816b02ce 0x18c016801f06c6 0xffc1bb800d0306) (w 0x9c1d08401057e 0x14140018511002a 0x1c00d40238026 0x12cc22480a1001e))) (q (q (w 0xb400f83630046 0x60c1ff806306ee 0x4c2828401057e 0x9c1d0816b02da) (w 0xc28883cd001a 0x24c02e8602800f 0xd9416583ff06f2 0x440fd400d8802)) (q (w 0x4602e860e801f 0xca4005832f0965 0xb2c26a800f0022 0xffc261808508e6) (w 0x144430b82570802 0x149c00685050006 0x142005c015000e 0x149c005861707c6))))) (q (q (q (q (w 0x6cc2964007800e 0x322005c4c3000e 0x1c296800b0b62 0xe14249400d8a4e) (w 0xf2c10282a1014e 0xdc274400f8a36 0xf1c2ca84d50246 0xd8c0a88175016e)) (q (w 0x146c132800f0a0a 0x6400185110796 0xd74003852d001a 0x29c13380d4801f) (w 0x5e400e80430246 0xdc29780ff09d2 0x1fc00085b700c6 0x5440cb859509aa))) (q (q (w 0xf2c11083630436 0xc28880070a5a 0x3c143835d001a 0x177402381828003) (w 0x5fc062819101fe 0x3e10283250796 0x125401082e501cd 0x14b41e5800900c6)) (q (w 0x8141ae8325000e 0xc28880010a0a 0x1140074009801a 0x428280090966) (w 0x14b4001851106ba 0x65a000c00d000e 0x74406c819d02e6 0x342db854909aa)))) (q (q (q (w 0x39401e846f03d2 0xa32004c1ef01be 0x5f411580590602 0x117c025802504c6) (w 0x3fc08081050852 0x65a007c2fb08e6 0x13541d28147018e 0x342db817b0012)) (q (w 0xcc4064400983d2 0x37c0728009001e 0x1e404b832503de 0x146c09c85050436) (w 0x14440d984c30c9e 0x1c296800d0006 0x5bc06440098002 0x4742dd84d4801f))) (q (q (w 0x162402c8215032e 0x10a422f804b02fa 0xc9407f8101020a 0x4622782fb08e6) (w 0x2d400885490191 0x130c0048159001e 0x6cc28d821b0a0a 0x25c327813900f2)) (q (w 0x14b400680030a22 0x2d2000c001000e 0x3c0d984c301a2 0x38c0f581ef0286) (w 0x12ca004c0070a5a 0x14b2000c0090002 0x262748007035a 0x28c005400d806e)))))))) (q (q (q (w 0xf2c039400f8012 0x5a4003852d00be 0x144400784b30012 0x46a008c0010006) (w 0x64c098802100c6 0x22c1e583250c76 0x149a009c05f00f6 0x2400580130b62)) (q (w 0xc288800f0966 0x4e003852d0002 0x149c07580170009 0x18c13f818d0a9e) (w 0x146c009850502fa 0x12cc04580ab0022 0x5a400684d5001e 0x402f800b0012))) (q (w 0x1444003852d0796 0x130a000c1e50006 0x427d4003835e 0x14b402d80028003) (w 0x69c27440038362 0x10006 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1652099 : (runProg 5 (evenMask 217) (s1652099,get4 s1652099 0) p1652099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h26 h28 h33 h44 h56 h58 h59 h60 h64 h84 h94 h120
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u78 := (R (R (R Z3976 u14 14) u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1652099 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1749,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u1 Z6 1)⟩,⟨Z503,Z2167,Z3665,Z503⟩,⟨(R u26 Z869 26),Z2444,Z4105,(R u26 Z869 26)⟩,⟨(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2773,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z141,Z1818,(R (R Z3312 u120 120) u124 124),Z141⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z2251,Z3854,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u84 Z945 84),(R u121 Z2529 121),(R (R Z4149 u56 56) u120 120),(R u84 Z945 84)⟩,⟨(R (R Z1469 u30 30) u157 157),(R u57 Z2925 57),(R (R Z1469 u30 30) u157 157),(R (R Z1469 u30 30) u157 157)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u37 Z1911 37),Z3385,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u78 Z700 78),Z2330,Z4011,(R u78 Z700 78)⟩,⟨(R u7 Z1135 7),Z2594,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1559,(R u121 Z2942 121),Z1559,Z1559⟩⟩,⟨⟨Z436,(R u57 Z2076 57),Z3503,Z436⟩,⟨Z775,Z2372,Z4057,Z775⟩,⟨(R u84 Z1220 84),Z2650,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1600,(R u57 Z3111 57),Z1600,Z1600⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1754,Z3225,(R u1 Z38 1)⟩,⟨(R Z515 u3 3),Z2188,Z3696,(R Z515 u3 3)⟩,⟨(R u26 Z884 26),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4132,(R u26 Z884 26)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2796,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z178,(R (R Z1842 u44 44) u164 164),Z3321,Z178⟩,⟨Z594,Z2260,Z3944,Z594⟩,⟨(R u84 Z1004 84),Z2554,(R (R Z4158 u56 56) u120 120),(R u84 Z1004 84)⟩,⟨(R u94 (R u78 Z1534 78) 94),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u94 (R u78 Z1534 78) 94),(R u94 (R u78 Z1534 78) 94)⟩⟩,⟨⟨(R u7 Z342 7),(R u101 Z1936 101),Z3412,(R u7 Z342 7)⟩,⟨(R u7 Z714 7),Z2341,Z4034,(R u7 Z714 7)⟩,⟨(R u7 Z1148 7),(R (R Z2618 u59 59) u179 179),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1566,(R u121 Z2977 121),Z1566,Z1566⟩⟩,⟨⟨(R u26 Z454 26),(R u121 Z2100 121),Z3550,(R u26 Z454 26)⟩,⟨(R Z780 u14 14),Z2385,(R (R Z4061 u56 56) u120 120),(R Z780 u14 14)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u84 Z2677 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z3118 57),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1761 u97 97),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u1 Z45 1)⟩,⟨Z529,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3756,Z529⟩,⟨(R u84 Z902 84),(R u57 Z2490 57),(R (R Z4136 u56 56) u120 120),(R u84 Z902 84)⟩,⟨Z1388,Z2817,Z1388,Z1388⟩⟩,⟨⟨(R u84 Z184 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3325,(R u84 Z184 84)⟩,⟨Z598,(R Z2270 u124 124),Z3954,Z598⟩,⟨(R u84 Z1021 84),(R (R Z2565 u58 58) u178 178),Z4167,(R u84 Z1021 84)⟩,⟨(R u94 (R u78 Z1542 78) 94),(R u121 Z2933 121),(R u94 (R u78 Z1542 78) 94),(R u94 (R u78 Z1542 78) 94)⟩⟩,⟨⟨(R u71 Z365 71),Z2029,Z3427,(R u71 Z365 71)⟩,⟨(R u71 Z736 71),(R Z2353 u14 14),Z4043,(R u71 Z736 71)⟩,⟨(R u71 Z1169 71),Z2641,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1579,(R u121 Z3037 121),Z1579,Z1579⟩⟩,⟨⟨(R u78 Z467 78),Z2124,Z3632,(R u78 Z467 78)⟩,⟨(R u78 Z797 78),Z2401,Z4070,(R u78 Z797 78)⟩,⟨(R u121 Z1274 121),(R u37 Z2706 37),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1712,(R u121 Z3138 121),Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z1788 u3 3) u33 33) u39 39),Z3261,(R u65 Z69 65)⟩,⟨Z547,Z2220,Z3821,Z547⟩,⟨Z928,(R u121 Z2516 121),Z4142,Z928⟩,⟨Z1392,Z2843,Z1392,Z1392⟩⟩,⟨⟨(R u7 Z304 7),(R u37 Z1906 37),Z3352,(R u7 Z304 7)⟩,⟨(R u94 (R u78 Z681 78) 94),(R u37 Z2285 37),Z4001,(R u94 (R u78 Z681 78) 94)⟩,⟨Z1080,Z2590,Z1080,Z1080⟩,⟨Z1555,(R u121 Z2937 121),Z1555,Z1555⟩⟩,⟨⟨(R u1 Z389 1),Z2064,Z3488,(R u1 Z389 1)⟩,⟨(R u71 Z751 71),(R u78 Z2362 78),Z4049,(R u71 Z751 71)⟩,⟨Z1184,Z2645,Z1184,Z1184⟩,⟨Z1594,(R u121 Z3041 121),Z1594,Z1594⟩⟩,⟨⟨(R u78 Z479 78),Z2145,Z3645,(R u78 Z479 78)⟩,⟨(R u1 Z817 1),Z2414,Z4074,(R u1 Z817 1)⟩,⟨(R u121 Z1280 121),Z2758,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1732,(R u121 Z3149 121),Z1732,Z1732⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1750,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z509,Z2168,Z3666,Z509⟩,⟨(R u26 Z873 26),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4106,(R u26 Z873 26)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R Z2776 u56 56),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z156,Z1822,(R (R Z3316 u120 120) u124 124),Z156⟩,⟨Z579,Z2253,Z3866,Z579⟩,⟨(R u84 Z948 84),(R u121 Z2532 121),Z4151,(R u84 Z948 84)⟩,⟨(R (R Z1470 u30 30) u157 157),(R u57 Z2926 57),(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩⟩,⟨⟨(R u7 Z339 7),(R u37 Z1913 37),Z3386,(R u7 Z339 7)⟩,⟨(R u7 Z707 7),Z2332,(R (R Z4013 u56 56) u120 120),(R u7 Z707 7)⟩,⟨(R u7 Z1137 7),Z2613,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1560,(R u121 Z2943 121),Z1560,Z1560⟩⟩,⟨⟨Z440,(R u57 Z2080 57),Z3505,Z440⟩,⟨Z777,(R u78 Z2373 78),Z4058,Z777⟩,⟨(R Z1232 u120 120),(R u60 Z2655 60),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1603,(R u57 Z3112 57),Z1603,Z1603⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1755,Z3231,(R u1 Z39 1)⟩,⟨(R Z519 u3 3),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3745,(R Z519 u3 3)⟩,⟨(R Z887 u20 20),Z2482,Z4133,(R Z887 u20 20)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2799,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1844 u44 44) u164 164),Z3322,(R u84 Z181 84)⟩,⟨Z595,Z2262,Z3945,Z595⟩,⟨(R u84 Z1017 84),Z2557,Z4160,(R u84 Z1017 84)⟩,⟨(R u94 Z1535 94),(R u121 Z2930 121),(R u94 Z1535 94),(R u94 Z1535 94)⟩⟩,⟨⟨(R u7 Z343 7),(R u101 Z1937 101),Z3415,(R u7 Z343 7)⟩,⟨(R u7 Z722 7),Z2343,Z4035,(R u7 Z722 7)⟩,⟨(R u7 Z1149 7),(R (R Z2619 u59 59) u179 179),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1569,(R u121 Z2978 121),Z1569,Z1569⟩⟩,⟨⟨(R u26 Z456 26),(R u121 Z2102 121),Z3609,(R u26 Z456 26)⟩,⟨(R u78 Z785 78),Z2388,Z4063,(R u78 Z785 78)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R u84 Z2683 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z3132 121),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1765,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z63 65)⟩,⟨Z535,Z2217,Z3757,Z535⟩,⟨(R u84 Z906 84),(R u57 Z2499 57),Z4138,(R u84 Z906 84)⟩,⟨Z1389,Z2824,Z1389,Z1389⟩⟩,⟨⟨Z185,(R u101 Z1891 101),Z3327,Z185⟩,⟨Z599,Z2276,(R (R Z3956 u56 56) u120 120),Z599⟩,⟨(R u84 Z1022 84),(R (R Z2567 u58 58) u178 178),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u94 (R u78 Z1546 78) 94),(R u121 Z2934 121),(R u94 (R u78 Z1546 78) 94),(R u94 (R u78 Z1546 78) 94)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z2035 u39 39) u56 56),Z3430,(R u71 Z366 71)⟩,⟨(R u71 Z739 71),Z2356,Z4044,(R u71 Z739 71)⟩,⟨(R u71 Z1172 71),Z2642,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1590,(R u121 Z3038 121),Z1590,Z1590⟩⟩,⟨⟨Z470,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3635,Z470⟩,⟨Z802,(R Z2404 u39 39),Z4071,Z802⟩,⟨(R u121 Z1276 121),(R u101 Z2729 101),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1726,(R u121 Z3142 121),Z1726,Z1726⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3262,(R u65 Z70 65)⟩,⟨Z557,Z2221,Z3823,Z557⟩,⟨(R (R Z938 u3 3) u20 20),(R u121 Z2519 121),(R (R Z4143 u56 56) u120 120),(R (R Z938 u3 3) u20 20)⟩,⟨Z1393,(R (R Z2855 u103 103) u120 120),Z1393,Z1393⟩⟩,⟨⟨(R u7 Z314 7),(R u37 Z1907 37),Z3353,(R u7 Z314 7)⟩,⟨(R u94 (R u78 Z684 78) 94),(R u101 Z2317 101),Z4002,(R u94 (R u78 Z684 78) 94)⟩,⟨Z1083,Z2591,Z1083,Z1083⟩,⟨Z1556,(R u121 Z2938 121),Z1556,Z1556⟩⟩,⟨⟨(R u1 Z392 1),(R u57 Z2067 57),Z3495,(R u1 Z392 1)⟩,⟨Z758,Z2367,Z4050,Z758⟩,⟨Z1196,Z2646,Z1196,Z1196⟩,⟨Z1595,Z3105,Z1595,Z1595⟩⟩,⟨⟨Z481,Z2164,Z3651,Z481⟩,⟨(R u65 Z840 65),(R Z2432 u103 103),(R (R Z4075 u56 56) u120 120),(R u65 Z840 65)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2762,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z1734 u33 33),(R u121 Z3150 121),(R Z1734 u33 33),(R Z1734 u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1752,Z3205,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z512,Z2169,Z3668,Z512⟩,⟨(R u26 Z881 26),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z4110 u56 56) u120 120),(R u26 Z881 26)⟩,⟨Z1341,Z2784,Z1341,Z1341⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),Z1831,Z3317,(R (R Z162 u3 3) u20 20)⟩,⟨Z581,Z2256,Z3868,Z581⟩,⟨(R u84 Z952 84),Z2541,Z4152,(R u84 Z952 84)⟩,⟨(R (R Z1472 u30 30) u157 157),(R u57 Z2927 57),(R (R Z1472 u30 30) u157 157),(R (R Z1472 u30 30) u157 157)⟩⟩,⟨⟨(R u7 Z340 7),(R u101 Z1932 101),Z3388,(R u7 Z340 7)⟩,⟨(R u7 Z710 7),Z2335,Z4015,(R u7 Z710 7)⟩,⟨(R u7 Z1139 7),(R (R Z2615 u59 59) u179 179),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1562,(R u121 Z2944 121),Z1562,Z1562⟩⟩,⟨⟨(R u26 Z443 26),(R u121 Z2093 121),Z3545,(R u26 Z443 26)⟩,⟨Z778,(R u78 Z2374 78),Z4059,Z778⟩,⟨Z1235,(R u60 Z2661 60),Z1235,Z1235⟩,⟨Z1606,(R u57 Z3116 57),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1758,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u1 Z43 1)⟩,⟨Z522,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3746,Z522⟩,⟨(R u84 Z891 84),Z2484,Z4134,(R u84 Z891 84)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2803 u120 120),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z182,Z1867,Z3323,Z182⟩,⟨Z596,Z2264,Z3951,Z596⟩,⟨(R u84 Z1018 84),Z2560,(R (R Z4163 u56 56) u120 120),(R u84 Z1018 84)⟩,⟨(R u94 (R u78 Z1536 78) 94),(R u121 Z2931 121),(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩⟩,⟨⟨(R u7 Z344 7),Z2022,Z3424,(R u7 Z344 7)⟩,⟨(R u7 Z723 7),Z2346,Z4041,(R u7 Z723 7)⟩,⟨(R u71 Z1163 71),(R (R Z2620 u59 59) u179 179),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1571,(R u121 Z2980 121),Z1571,Z1571⟩⟩,⟨⟨(R u26 Z460 26),(R u121 Z2106 121),Z3610,(R u26 Z460 26)⟩,⟨Z791,Z2389,Z4064,Z791⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u84 Z2689 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z3136 121),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1773,Z3258,(R u65 Z64 65)⟩,⟨Z538,Z2218,Z3810,Z538⟩,⟨(R Z915 u90 90),(R u57 Z2503 57),Z4139,(R Z915 u90 90)⟩,⟨Z1390,(R (R Z2829 u39 39) u56 56),Z1390,Z1390⟩⟩,⟨⟨(R u84 Z187 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3328,(R u84 Z187 84)⟩,⟨(R u78 Z626 78),(R u37 Z2278 37),Z3958,(R u78 Z626 78)⟩,⟨Z1067,Z2588,Z1067,Z1067⟩,⟨Z1553,(R u121 Z2935 121),Z1553,Z1553⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z2060 u103 103) u120 120),Z3469,(R u71 Z368 71)⟩,⟨(R u71 Z746 71),Z2358,(R (R Z4046 u56 56) u120 120),(R u71 Z746 71)⟩,⟨(R u71 Z1175 71),Z2643,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1591,(R u121 Z3039 121),Z1591,Z1591⟩⟩,⟨⟨(R u78 Z473 78),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3641,(R u78 Z473 78)⟩,⟨Z811,(R Z2408 u39 39),Z4072,Z811⟩,⟨(R u121 Z1277 121),Z2748,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1727,(R u121 Z3143 121),Z1727,Z1727⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3263,(R u65 Z71 65)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z2222,Z3824,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R (R Z940 u3 3) u20 20),(R u121 Z2523 121),Z4145,(R (R Z940 u3 3) u20 20)⟩,⟨(R u84 Z1428 84),(R u57 Z2923 57),(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u37 Z1908 37),Z3382,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u94 (R u78 Z690 78) 94),Z2325,Z4008,(R u94 (R u78 Z690 78) 94)⟩,⟨Z1089,Z2592,Z1089,Z1089⟩,⟨Z1557,(R u121 Z2939 121),Z1557,Z1557⟩⟩,⟨⟨(R u1 Z396 1),(R u57 Z2070 57),Z3500,(R u1 Z396 1)⟩,⟨Z764,(R u78 Z2368 78),Z4053,Z764⟩,⟨(R (R Z1205 u20 20) u56 56),Z2647,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1597,(R u57 Z3106 57),Z1597,Z1597⟩⟩,⟨⟨(R u78 Z484 78),Z2165,Z3661,(R u78 Z484 78)⟩,⟨Z859,Z2435,Z4077,Z859⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2770,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z1735 u33 33),Z3158,(R Z1735 u33 33),(R Z1735 u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1753,Z3211,(R u1 Z37 1)⟩,⟨(R Z514 u3 3),Z2170,Z3670,(R Z514 u3 3)⟩,⟨(R u26 Z882 26),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4112,(R u26 Z882 26)⟩,⟨Z1358,Z2788,Z1358,Z1358⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z1839 u44 44) u164 164),Z3319,(R (R Z164 u3 3) u20 20)⟩,⟨Z593,Z2258,Z3941,Z593⟩,⟨Z958,Z2548,(R (R Z4154 u56 56) u120 120),Z958⟩,⟨(R u94 (R u78 Z1529 78) 94),(R u57 Z2928 57),(R u94 (R u78 Z1529 78) 94),(R u94 (R u78 Z1529 78) 94)⟩⟩,⟨⟨(R u7 Z341 7),(R u101 Z1934 101),Z3390,(R u7 Z341 7)⟩,⟨(R u7 Z713 7),Z2340,Z4016,(R u7 Z713 7)⟩,⟨(R u7 Z1146 7),(R (R Z2616 u59 59) u179 179),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1563,(R u121 Z2945 121),Z1563,Z1563⟩⟩,⟨⟨(R u26 Z450 26),(R u121 Z2096 121),Z3548,(R u26 Z450 26)⟩,⟨(R Z779 u14 14),Z2382,Z4060,(R Z779 u14 14)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2676,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z1614,(R u57 Z3117 57),Z1614,Z1614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1760 u97 97),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u1 Z44 1)⟩,⟨Z525,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3754,Z525⟩,⟨(R u84 Z894 84),Z2485,Z4135,(R u84 Z894 84)⟩,⟨Z1387,Z2806,Z1387,Z1387⟩⟩,⟨⟨(R u84 Z183 84),Z1868,Z3324,(R u84 Z183 84)⟩,⟨Z597,Z2267,Z3953,Z597⟩,⟨(R u84 Z1020 84),(R (R Z2563 u58 58) u178 178),(R (R Z4164 u56 56) u120 120),(R u84 Z1020 84)⟩,⟨(R u94 (R u78 Z1540 78) 94),(R u121 Z2932 121),(R u94 (R u78 Z1540 78) 94),(R u94 (R u78 Z1540 78) 94)⟩⟩,⟨⟨(R u71 Z364 71),Z2026,Z3425,(R u71 Z364 71)⟩,⟨(R u7 Z725 7),(R Z2351 u14 14),Z4042,(R u7 Z725 7)⟩,⟨(R u71 Z1165 71),Z2639,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1572,(R u121 Z3036 121),Z1572,Z1572⟩⟩,⟨⟨(R Z462 u14 14),Z2117,Z3611,(R Z462 u14 14)⟩,⟨(R u78 Z795 78),Z2392,Z4067,(R u78 Z795 78)⟩,⟨(R u57 Z1248 57),(R u37 Z2703 37),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z3137 121),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1787 u3 3) u33 33) u39 39),Z3260,(R u65 Z65 65)⟩,⟨Z546,Z2219,Z3820,Z546⟩,⟨Z917,(R u57 Z2506 57),Z4141,Z917⟩,⟨Z1391,(R (R Z2830 u39 39) u56 56),Z1391,Z1391⟩⟩,⟨⟨(R u78 Z284 78),Z1905,Z3351,(R u78 Z284 78)⟩,⟨(R u78 Z631 78),(R u37 Z2281 37),Z4000,(R u78 Z631 78)⟩,⟨Z1077,Z2589,Z1077,Z1077⟩,⟨Z1554,(R u121 Z2936 121),Z1554,Z1554⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z2061 u103 103) u120 120),Z3472,(R u71 Z369 71)⟩,⟨(R u71 Z748 71),Z2361,Z4048,(R u71 Z748 71)⟩,⟨Z1182,Z2644,Z1182,Z1182⟩,⟨Z1592,(R u121 Z3040 121),Z1592,Z1592⟩⟩,⟨⟨(R u78 Z477 78),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3644,(R u78 Z477 78)⟩,⟨(R u1 Z814 1),Z2411,Z4073,(R u1 Z814 1)⟩,⟨(R u121 Z1279 121),Z2753,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1728,(R u121 Z3144 121),Z1728,Z1728⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3293,Z87⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z2250,Z3825,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u84 Z944 84),(R u121 Z2525 121),Z4146,(R u84 Z944 84)⟩,⟨(R (R Z1468 u30 30) u157 157),(R u57 Z2924 57),(R (R Z1468 u30 30) u157 157),(R (R Z1468 u30 30) u157 157)⟩⟩,⟨⟨(R u71 Z321 71),(R u37 Z1910 37),Z3384,(R u71 Z321 71)⟩,⟨(R u94 (R u78 Z694 78) 94),Z2329,Z4009,(R u94 (R u78 Z694 78) 94)⟩,⟨(R u7 Z1132 7),Z2593,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1558,(R u121 Z2940 121),Z1558,Z1558⟩⟩,⟨⟨(R u1 Z401 1),(R u57 Z2074 57),Z3501,(R u1 Z401 1)⟩,⟨Z768,(R u78 Z2371 78),Z4056,Z768⟩,⟨(R u84 Z1209 84),(R u60 Z2649 60),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1598,(R u57 Z3110 57),Z1598,Z1598⟩⟩,⟨⟨Z493,Z2166,Z3663,Z493⟩,⟨Z864,Z2439,Z4078,Z864⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2771,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨(R Z1737 u33 33),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z1737 u33 33),(R Z1737 u33 33)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1652099 ok1652099)
