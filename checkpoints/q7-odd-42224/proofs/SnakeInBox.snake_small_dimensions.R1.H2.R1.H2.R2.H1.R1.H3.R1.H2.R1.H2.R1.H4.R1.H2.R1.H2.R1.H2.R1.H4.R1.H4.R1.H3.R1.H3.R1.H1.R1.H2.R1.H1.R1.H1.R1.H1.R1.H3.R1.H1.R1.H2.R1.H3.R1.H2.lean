import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2480233 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16107044943) (lf 155653) (lf 155653)) (lf 96218878664867) (lf 119311374549144) (lf 17114833147)) (node (lf 10805715081) (lf 12282405017) (lf 1843297) (lf 3326231)) (node (lf 120407060603027) (lf 1728707) (lf 7047274569) (lf 10201653272)) (node (lf 123708011454621) (lf 1810637) (lf 131407411994799) (lf 12886310976))) (node (node (node (lf 11074084997) (lf 131956697071716) (lf 11074084997) (lf 11074084997)) (lf 11745452199) (lf 6510321755) (lf 572024230804963390)) (node (lf 1220629) (lf 4094058539) (lf 141302345375905) (lf 3309863)) (node (lf 990879889489084564) (lf 1468220762757857351) (lf 132506789404841) (lf 17046757502)) (node (lf 11208532131) (lf 62127843385361) (lf 141303419363537) (lf 1474639))) (node (node (lf 9740205152083120300036) (lf 97318524526761) (lf 139103322218701) (lf 141304224686305)) (node (lf 47830836387863) (lf 4362592287) (lf 15772475619) (lf 3227973)) (node (lf 12819112095) (lf 128107668906183) (lf 16980467941) (lf 138548666662936)) (node (lf 95119098552453) (lf 14430134419) (lf 2023635) (lf 15302312036))) (node (node (lf 385055) (lf 417827) (lf 69825364451415) (lf 3350935)) (node (lf 17593863946248) (lf 1144019871287591070) (lf 4353927054535982596134) (lf 3342673)) (node (lf 35736342732817) (lf 1695949) (lf 62129856929895) (lf 12080971816)) (node (lf 6715398561535624495238) (lf 531472590289027094) (lf 17114783975) (lf 13423370312)))) (node (node (node (node (lf 1335429) (lf 17046683727) (lf 1335429) (lf 1335429)) (lf 11611234445) (lf 6241869851) (lf 17114816731)) (node (lf 7674638256168252833928) (lf 12953493673) (lf 53332555735073) (lf 3326235)) (node (lf 33537319477269) (lf 6778593349) (lf 62129454227497) (lf 1474695)) (node (lf 8265006124671624773784) (lf 778319) (lf 9372026984762365821102) (lf 1695916))) (node (node (node (lf 13221798021) (lf 138553901154406) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 6510321741) (lf 9445881521099734106334)) (node (lf 1677893637) (lf 549473243426603050) (lf 9445746397715736690848) (lf 3260721)) (node (lf 1302559) (lf 7896134315035445444742) (lf 1080992019110461608) (lf 12080840728)) (node (lf 15235113123) (lf 132506252353741) (lf 974947) (lf 15302295652))) (node (node (lf 6198790635083801870468) (lf 132504104607919) (lf 1135030266232520908) (lf 1157564759124345024)) (node (lf 118209782161559) (lf 8523341871) (lf 55531981545509) (lf 3227975)) (node (lf 14966579355) (lf 128107668971721) (lf 16175112397) (lf 12080873500)) (node (lf 125906229436549) (lf 6241804309) (lf 2056371) (lf 17047142526))) (node (node (lf 1433745) (lf 12148170899) (lf 105785658228184424664121374) (lf 3326217)) (node (lf 14563877015) (lf 35738356162593) (lf 131407143526599) (lf 3244383)) (node (lf 53330676293657) (lf 1794243) (lf 62129856897071) (lf 109962437656616)) (node (lf 22542605918217) (lf 9076798002144061571270) (lf 16577781943) (lf 15302418532)))) (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 16846135515) (lf 68727664771132)) (node (lf 1812127763) (lf 105565331554472) (lf 53332488618016) (lf 3326241)) (node (lf 3394471143134332141588) (lf 11953940561512800755716) (lf 7584161865) (lf 13422878792)) (node (lf 2617548835) (lf 1827023) (lf 62129789796432) (lf 15436447846))) (node (node (node (lf 1368199) (lf 139654889193596) (lf 1368199) (lf 1368199)) (lf 62125695688745) (lf 68725987057693) (lf 9445881518900173848766)) (node (lf 99516339626131) (lf 549473242755448858) (lf 7181475939) (lf 3244349)) (node (lf 6375612447) (lf 40136939708425) (lf 7449960491) (lf 109961363914776)) (node (lf 55528088969221) (lf 132506252353681) (lf 1007699) (lf 17047126142))) (node (node (lf 112710479126669) (lf 106114751766673) (lf 1135030266232406172) (lf 3162371)) (node (lf 7895918115861830975622) (lf 106115691372703) (lf 55531914428452) (lf 3195211)) (node (lf 18144022470681) (lf 8560262138234951729288) (lf 16174915757) (lf 13892812828)) (node (lf 56628003282983) (lf 6174687252) (lf 1126035161941164210) (lf 13893107776))) (node (node (lf 1187857) (lf 12148170901) (lf 140202833862871) (lf 3260687)) (node (lf 14563877001) (lf 35738289045536) (lf 9076870067985174806694) (lf 3228003)) (node (lf 88521357631641) (lf 1679437) (lf 69826438291503) (lf 123156577386536)) (node (lf 468400752277372964) (lf 9076798002144061472918) (lf 8389615723) (lf 13422420040)))) (node (node (node (node (lf 2483101701) (lf 125359358771296) (lf 2483101701) (lf 2483101701)) (lf 7449600047) (lf 14698569883) (lf 140754468946140)) (node (lf 10403111059) (lf 4228358195) (lf 141302345490641) (lf 3162407)) (node (lf 88521223348365) (lf 918844288368394372) (lf 132506789404901) (lf 15033491552)) (node (lf 2886000675) (lf 62128917192781) (lf 62129386946608) (lf 1491124))) (node (node (lf 40133852209157) (lf 62125695639569) (lf 105181121531399715726917660) (lf 141304359002305)) (node (lf 810731505810817156) (lf 68723839311901) (lf 7181459491) (lf 3309887)) (node (lf 6375596055) (lf 468418346611163144) (lf 1925347) (lf 123155503644696)) (node (lf 99517413499043) (lf 712787) (lf 679987) (lf 1491023))) (node (node (lf 918828891648401540) (lf 132503030800529) (lf 53332690034719) (lf 3252619)) (node (lf 18143619768329) (lf 140200551833775) (lf 1892455) (lf 3342667)) (node (lf 53330676293663) (lf 876621) (lf 16980222125) (lf 131951865233436)) (node (lf 127005875314855) (lf 1761367) (lf 974935) (lf 126456722931776))) (node (node (lf 5436088337) (lf 12819292311) (lf 140202699612319) (lf 3277077)) (node (lf 6107144219) (lf 17248559265) (lf 57731273498697) (lf 3342703)) (node (lf 88521223381137) (lf 14832771277) (lf 140203907735783) (lf 138549740404776)) (node (lf 8560081976655523119240) (lf 119311441666201) (lf 8523833435) (lf 14362001487))))) (node (node (node (node (node (lf 286739) (lf 16107823216) (lf 286739) (lf 286739)) (lf 129204361732267) (lf 123159866572952) (lf 16980599019)) (node (lf 14026940553) (lf 12953510057) (lf 53332690051153) (lf 3162395)) (node (lf 119857371898002) (lf 1859779) (lf 7047274537) (lf 10470088732)) (node (lf 123705863905425) (lf 1679501) (lf 140203773485231) (lf 1597612))) (node (node (node (lf 13221568645) (lf 138553766936676) (lf 13221568645) (lf 13221568645)) (lf 12819226795) (lf 53332555816989) (lf 572024230268092478)) (node (lf 1677893651) (lf 4228276267) (lf 8302034753247350751392) (lf 3244331)) (node (lf 990879889489084556) (lf 1468229558850879559) (lf 128108608430249) (lf 85772107743256)) (node (lf 15235063971) (lf 62128917192721) (lf 16175145137) (lf 1695924))) (node (node (lf 110511187370117) (lf 106114751783085) (lf 123709890863261) (lf 141304224686273)) (node (lf 1252017190694215698) (lf 8523358271) (lf 15504007331) (lf 3293509)) (node (lf 14966595743) (lf 119310502125705) (lf 15772459181) (lf 139648178307096)) (node (lf 99517145063557) (lf 14698569875) (lf 2023603) (lf 15436529766))) (node (node (lf 647199) (lf 417811) (lf 69825364451359) (lf 3178761)) (node (lf 17593863929864) (lf 1581121) (lf 4353900032388126785574) (lf 3178845)) (node (lf 53330676293661) (lf 1794253) (lf 69826572574827) (lf 12215189544)) (node (lf 8486285992611741450374) (lf 119311441748167) (lf 17114783959) (lf 1597519)))) (node (node (node (node (lf 1597573) (lf 17047347326) (lf 1597573) (lf 1597573)) (lf 11611185293) (lf 6376087579) (lf 2072701)) (node (lf 1204243) (lf 12953493657) (lf 53332622934096) (lf 3178785)) (node (lf 51129505521685) (lf 4899512325) (lf 7047258185) (lf 1491079)) (node (lf 8265006124671624741008) (lf 909391) (lf 1974385) (lf 14362706006))) (node (node (node (lf 7231862348606289805445) (lf 139653412798566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8781505959783715651750) (lf 8389402717) (lf 9445881521099734106302)) (node (lf 1946329093) (lf 549473243426603034) (lf 9445746396616225063072) (lf 3309873)) (node (lf 2214846491) (lf 8486430125394151096454) (lf 1080992019110232232) (lf 12215058456)) (node (lf 8338730055520019054755) (lf 132506252353737) (lf 974931) (lf 15436513382))) (node (node (lf 7379454313395251101828) (lf 106114751766697) (lf 1008927827197264028) (lf 1157564759124213952)) (node (lf 118209782145171) (lf 8523341855) (lf 57181383442500) (lf 3260743)) (node (lf 12819095703) (lf 8560262142083443769540) (lf 16175112365) (lf 12215091228)) (node (lf 1368103) (lf 5570600981) (lf 1859795) (lf 13087801408))) (node (node (lf 1302663) (lf 12282388643) (lf 105785658223678075989245982) (lf 3162383)) (node (lf 14563877013) (lf 35738221944865) (lf 9076870068535266394310) (lf 3277151)) (node (lf 53330676293649) (lf 1925315) (lf 69826572574767) (lf 11274936360)) (node (lf 26940786663433) (lf 8191327264458147414166) (lf 16577650871) (lf 16107724912)))) (node (node (node (node (lf 1597587) (lf 131955757547606) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 14832853147) (lf 8389361724)) (node (lf 3422740499) (lf 100067639099544) (lf 123710025212113) (lf 3178789)) (node (lf 88521223397525) (lf 125907840344261) (lf 7584161833) (lf 1105999)) (node (lf 2885984291) (lf 1958095) (lf 62129789796400) (lf 16107536496))) (node (node (lf 1630343) (lf 62126769446959) (lf 8389369933) (lf 9408965512754617893054)) (node (lf 86321931657349) (lf 4362575901) (lf 6778806307) (lf 3309885)) (node (lf 2080595991) (lf 44535120437257) (lf 7181459499) (lf 10201194520)) (node (lf 1315073083908046852) (lf 8855378520966094717072) (lf 1007667) (lf 12886392896))) (node (node (lf 95118293049477) (lf 132504104607917) (lf 1826911) (lf 3187075)) (node (lf 1253401) (lf 140200686117047) (lf 57181383196708) (lf 3244363)) (node (lf 35736342749213) (lf 8560262142083443769480) (lf 16980418765) (lf 117658213859356)) (node (lf 1324114368627269666) (lf 5503483924) (lf 2023543) (lf 117660629778496))) (node (node (lf 2214731785) (lf 12148056213) (lf 123710025162911) (lf 3293455)) (node (lf 7969714099905612644488) (lf 35738154827808) (lf 1908841) (lf 3211631)) (node (lf 123705863954589) (lf 5436448837) (lf 110620845065368920025317422) (lf 125355600674856)) (node (lf 468396903785332744) (lf 9076798001593970114710) (lf 8389615707) (lf 125357748158536)))) (node (node (node (node (lf 4630585349) (lf 131956428636256) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 16846119067) (lf 2089087)) (node (lf 14161207443) (lf 4228358187) (lf 141302345490593) (lf 3211559)) (node (lf 121506840682645) (lf 1026932878448541828) (lf 128108608659657) (lf 15301927012)) (node (lf 6644097059) (lf 53331750395921) (lf 17248952559) (lf 12886376512))) (node (node (lf 22541666230281) (lf 62126769446929) (lf 139103322218715) (lf 141304358904033)) (node (lf 1237015) (lf 1423205656265465884) (lf 13060772241828668530722) (lf 3350935)) (node (lf 6375858207) (lf 468418346611146760) (lf 1925291) (lf 125354526933016)) (node (lf 125905692565667) (lf 745555) (lf 549504032302579762) (lf 1695926))) (node (node (lf 253969) (lf 132504104607889) (lf 69825498701911) (lf 3285391)) (node (lf 18143619751945) (lf 140200551833759) (lf 61029808365639) (lf 3178833)) (node (lf 18143888220177) (lf 876623) (lf 1135039063198040268) (lf 138548935098396)) (node (lf 100617059360931) (lf 52232641372183) (lf 8523800679) (lf 131954281152576))) (node (node (lf 5436219409) (lf 9076653868811560468630) (lf 140202699579551) (lf 3211543)) (node (lf 6107127827) (lf 1153027620231053472) (lf 7584161895) (lf 3252619)) (node (lf 123705863938201) (lf 14027432077) (lf 132507192058031) (lf 139649252048936)) (node (lf 1400875) (lf 123709622395033) (lf 1040507) (lf 15033172047))))) (node (node (node (node (node (lf 141839281831940) (lf 16912449615) (lf 141839281831940) (lf 141839281831940)) (lf 129204227498147) (lf 1794139) (lf 16980599003)) (node (lf 11879587985) (lf 12953510041) (lf 53332690051105) (lf 3195163)) (node (lf 1286173) (lf 1613893) (lf 7584161893) (lf 11275395112)) (node (lf 123708011454617) (lf 663631) (lf 140203773452463) (lf 13423181896))) (node (node (node (lf 11074117765) (lf 139653278580836) (lf 11074117765) (lf 11074117765)) (lf 12819226791) (lf 8389369947) (lf 572022031244836926)) (node (lf 1946329107) (lf 8254906411) (lf 9445746397716005191840) (lf 3309867)) (node (lf 990878240020267148) (lf 1468229559387799623) (lf 132506789388489) (lf 92369177608216)) (node (lf 11476983971) (lf 101553310987325458780586000) (lf 9445818464106941382832) (lf 14362771542))) (node (node (lf 110511187435657) (lf 132503030849709) (lf 139103322218653) (lf 141304224555201)) (node (lf 1252047977422454807) (lf 69823350956079) (lf 8634112179769926238370) (lf 3342661)) (node (lf 10671579287) (lf 128106595147913) (lf 16980467885) (lf 92369446043676)) (node (lf 99517413499013) (lf 981902380672499858) (lf 2056419) (lf 16107618416))) (node (node (lf 1216014783430770704) (lf 12282405043) (lf 69825364418591) (lf 3211529)) (node (lf 10268893333) (lf 35738356260913) (lf 4353927054535982366758) (lf 3277149)) (node (lf 35736342700049) (lf 1794255) (lf 62129856929839) (lf 105564391079976)) (node (lf 1384489) (lf 122610110881943) (lf 17114783927) (lf 14362894422)))) (node (node (node (node (lf 1204359) (lf 123159664394326) (lf 1204359) (lf 1204359)) (lf 792728653582860428) (lf 4501428942933745877018) (lf 8389607516)) (node (lf 1543675923) (lf 12148088985) (lf 53332622934048) (lf 3211553)) (node (lf 51131384602653) (lf 6778626117) (lf 7047258153) (lf 12886007872)) (node (lf 8265006124671490523280) (lf 1712335) (lf 62129856913457) (lf 15033794656))) (node (node (node (lf 1122439) (lf 138554572243056) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 6510321693) (lf 9445881521099733975230)) (node (lf 10182728842672787832836) (lf 549473243426537498) (lf 1859683) (lf 3178813)) (node (lf 2214846487) (lf 8486466157489704943750) (lf 1925227) (lf 105563317338136)) (node (lf 1351717) (lf 123709085524113) (lf 974899) (lf 16107602032))) (node (node (lf 1155085) (lf 97318390276241) (lf 1135030266232520860) (lf 1157564758318907584)) (node (lf 118209782210711) (lf 11732696719620923834398) (lf 57181383442468) (lf 3342663)) (node (lf 14966841503) (lf 7969930299079227113608) (lf 16980517069) (lf 105563585773596)) (node (lf 25841275035683) (lf 6241689621) (lf 1859763) (lf 109964048269376))) (node (node (lf 1433759) (lf 12282388627) (lf 123710025195735) (lf 3211535)) (node (lf 10805780617) (lf 35738289143856) (lf 9076870068535266394278) (lf 3318163)) (node (lf 87046200935750735069642768) (lf 1925339) (lf 69826438324327) (lf 13892911144)) (node (lf 26940786647049) (lf 9076798002144061571222) (lf 2056315) (lf 16913031292)))) (node (node (node (node (lf 1597603) (lf 138552827412566) (lf 1597603) (lf 1597603)) (lf 7449468971) (lf 14967070931) (lf 17249050875)) (node (lf 3025491222364862709779) (lf 105565331456152) (lf 141302345490653) (lf 3309861)) (node (lf 86322065875085) (lf 125907571875973) (lf 62129453998121) (lf 1695879)) (node (lf 3422855203) (lf 1712209) (lf 508967238012370992) (lf 16912842876))) (node (node (lf 1122313) (lf 35737416572945) (lf 6241755165) (lf 141304359002353)) (node (lf 99516339658901) (lf 8389140541) (lf 7181492323) (lf 3326269)) (node (lf 6375596059) (lf 468418346611163204) (lf 549499634860179498) (lf 13892780056)) (node (lf 1315106069256880132) (lf 8855446076609906966672) (lf 811091) (lf 1597622))) (node (node (lf 112710479093893) (lf 132503030833297) (lf 53332690034775) (lf 3195139)) (node (lf 18143619768341) (lf 140200686117039) (lf 15369789605) (lf 3260747)) (node (lf 35736342749209) (lf 8560262142083443753096) (lf 16980418733) (lf 123155772080156)) (node (lf 127004935774371) (lf 50583038361620) (lf 1040503) (lf 123158187999296))) (node (node (lf 3288473609) (lf 99517749035156) (lf 140202833862815) (lf 3326223)) (node (lf 1269787) (lf 12953575601) (lf 62129454243941) (lf 3285391)) (node (lf 123705863954585) (lf 6241787981) (lf 110621361574202983892762670) (lf 126455112319016)) (node (lf 468400752277372936) (lf 123709622509769) (lf 1024123) (lf 131954818023496)))) (node (node (node (node (lf 4630683653) (lf 138553498501216) (lf 4630683653) (lf 4630683653)) (lf 12819243183) (lf 9224371956933029675162) (lf 572024230805094494)) (node (lf 14161240211) (lf 4228358171) (lf 141302345474265) (lf 3227943)) (node (lf 720662262378037388) (lf 1630279) (lf 128108608659625) (lf 16107233392)) (node (lf 6644129827) (lf 62128917192777) (lf 16175194321) (lf 1597620))) (node (node (lf 40134926082057) (lf 11216124826914795094032) (lf 123709890977949) (lf 141304358904001)) (node (lf 17044108140563) (lf 1564735) (lf 15504023779) (lf 3178821)) (node (lf 10805829787) (lf 119310502125765) (lf 16980517099) (lf 126454038577176)) (node (lf 125906229436579) (lf 679955) (lf 2056439) (lf 14362787926))) (node (node (lf 385041) (lf 8855301943827497287824) (lf 53332690001951) (lf 3293443)) (node (lf 17593863946260) (lf 1144019871287656622) (lf 61029808365607) (lf 3211601)) (node (lf 35736342732825) (lf 876635) (lf 1080992568731861164) (lf 139648446742556)) (node (lf 127005875298467) (lf 531476438915366982) (lf 8523800663) (lf 138551351017536))) (node (node (lf 2951695242168969035784) (lf 12953510069) (lf 8265145767599913156766) (lf 3227927)) (node (lf 10404368998033204142098) (lf 1614019) (lf 62129454243913) (lf 3187075)) (node (lf 106113677893777) (lf 14832738501) (lf 140203907735727) (lf 1474732)) (node (lf 7181000739) (lf 123159866687688) (lf 1007723) (lf 15034081376))))) (node (node (node (node (node (lf 1106053) (lf 16913129596) (lf 1106053) (lf 1106053)) (lf 128654538793122) (lf 6376104027) (lf 17114816747)) (node (lf 14027071633) (lf 12282306713) (lf 53332689952801) (lf 3277083)) (node (lf 51129505521691) (lf 5167980613) (lf 62129454227529) (lf 1409159)) (node (lf 123708011454609) (lf 647239) (lf 8855513644349823500462) (lf 1409103))) (node (node (node (lf 11074183301) (lf 131956831289446) (lf 11074183301) (lf 11074183301)) (lf 16040452263) (lf 6241869853) (lf 141304358985919)) (node (lf 1946361877) (lf 279256165601591322) (lf 9445746397716005126304) (lf 3178801)) (node (lf 990879889489035404) (lf 127008023060679) (lf 132506789159081) (lf 11543969816)) (node (lf 15235080355) (lf 101553901283135817486237712) (lf 1007735) (lf 15033860192))) (node (node (lf 110512261177481) (lf 132503030849705) (lf 139103053652125) (lf 141303419248833)) (node (lf 1252047977422446610) (lf 69823350956063) (lf 1876069) (lf 3211591)) (node (lf 12819095707) (lf 119311039013061) (lf 16980517093) (lf 11544002588)) (node (lf 125906229502117) (lf 6241804357) (lf 2056403) (lf 16912924796))) (node (node (lf 1302673) (lf 12148170915) (lf 105784551419033653416149022) (lf 3227913)) (node (lf 10805780631) (lf 35738356260897) (lf 128108608643271) (lf 3211615)) (node (lf 53328528744465) (lf 1925327) (lf 69826572574823) (lf 13087604776)) (node (lf 26940786663461) (lf 122609976533143) (lf 16577781975) (lf 15033983072)))) (node (node (node (node (lf 1335431) (lf 125358687682646) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 14967087323) (lf 8389607484)) (node (lf 1812111379) (lf 12953395353) (lf 53332622835744) (lf 3277089)) (node (lf 51131384569877) (lf 6778560517) (lf 57731139051561) (lf 1597575)) (node (lf 1335331) (lf 1695943) (lf 62129856716849) (lf 15302230116))) (node (node (node (lf 1237127) (lf 139654083887216) (lf 1237127) (lf 1237127)) (lf 35737416622121) (lf 53332555702301) (lf 9445881521099197104318)) (node (lf 99516071190675) (lf 549472143243821082) (lf 6913040483) (lf 3195197)) (node (lf 4228128799) (lf 1646665) (lf 7449960547) (lf 13087473688)) (node (lf 55528088969251) (lf 132505178546321) (lf 1007715) (lf 16912908412))) (node (node (lf 95118293082253) (lf 132503030833321) (lf 1135028616763637916) (lf 1157563658807279808)) (node (lf 6715326495144419672198) (lf 106115691372719) (lf 468429893160960036) (lf 3162443)) (node (lf 1318945) (lf 8560226109437932765320) (lf 16980517037) (lf 13087506460)) (node (lf 56627600613411) (lf 6174687300) (lf 1728691) (lf 12885549120))) (node (node (lf 927837191354318982) (lf 12148170917) (lf 140202833862875) (lf 3244303)) (node (lf 14563942553) (lf 35738289143840) (lf 9076843046387410583718) (lf 3342687)) (node (lf 87046201075363972919820304) (lf 1053962173398220994) (lf 69826438324271) (lf 117659019165736)) (node (lf 57727649128457) (lf 9076770979996205891734) (lf 8523849851) (lf 17047249022)))) (node (node (node (node (lf 873787397950718084) (lf 139652339056726) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 14967070875) (lf 17249050845)) (node (lf 10403094675) (lf 105565197238424) (lf 123710025212065) (lf 3326245)) (node (lf 121506572230805) (lf 1026932878649893058) (lf 7047028777) (lf 14362402902)) (node (lf 6644080675) (lf 53331750395977) (lf 508967238012370992) (lf 17047060606))) (node (node (lf 22541666164741) (lf 62126769446953) (lf 8389369885) (lf 141304359002337)) (node (lf 99516339626117) (lf 8389107741) (lf 6913024035) (lf 3162431)) (node (lf 4228112407) (lf 468414498119122952) (lf 1958123) (lf 117657945423896)) (node (lf 99517145063587) (lf 1728595) (lf 811059) (lf 13423263816))) (node (node (lf 112711552966797) (lf 132504104607913) (lf 69825498701915) (lf 3227907)) (node (lf 13745439023113) (lf 140200686117023) (lf 1044961022799544484) (lf 3293515)) (node (lf 53328528793625) (lf 745549) (lf 15369609389) (lf 125354795368476)) (node (lf 127005338443943) (lf 6174572564) (lf 974951) (lf 125357211287616))) (node (node (lf 3288604689) (lf 12819292327) (lf 140202699612375) (lf 3195157)) (node (lf 1946378259) (lf 12953575585) (lf 7047274597) (lf 3309935)) (node (lf 123708011454623) (lf 6241755205) (lf 140203907735787) (lf 131952670539816)) (node (lf 468400752277356552) (lf 123709622509721) (lf 8523833451) (lf 138551887888456)))) (node (node (node (node (lf 4630814725) (lf 139653010145376) (lf 4630814725) (lf 4630814725)) (lf 16040468655) (lf 1810525) (lf 572024230805094462)) (node (lf 7748434236364146507923) (lf 8254906429) (lf 141302345441441) (lf 3260711)) (node (lf 8117288054694580748428) (lf 56630687899719) (lf 132506789404873) (lf 16912539772)) (node (lf 3615787041520735256611) (lf 53331750363153) (lf 141303419363561) (lf 13423247432))) (node (node (lf 9740205143287027277828) (lf 11216124835161333678096) (lf 139103053766813) (lf 141304358772929)) (node (lf 47830433718291) (lf 4362592303) (lf 15369789603) (lf 3195205)) (node (lf 10805829783) (lf 114912455614601) (lf 16175161517) (lf 131951596797976)) (node (lf 99517413531813) (lf 14698602707) (lf 2023651) (lf 15033876576))) (node (node (lf 647185) (lf 1466419) (lf 69825498701855) (lf 3326211)) (node (lf 13745371906056) (lf 1144019871287656606) (lf 4353927054535982596166) (lf 3244369)) (node (lf 53328528777241) (lf 1486246157188972620) (lf 1957999) (lf 11544100904)) (node (lf 127005875364007) (lf 531476438915366934) (lf 7986798679) (lf 139650862661696))) (node (node (lf 14026940557) (lf 12282405033) (lf 9371954918371161129118) (lf 3277079)) (node (lf 87421711769747) (lf 1630403) (lf 62129454243881) (lf 3219847)) (node (lf 123705863938193) (lf 1679557) (lf 140203773485287) (lf 1491116)) (node (lf 1342130966160039970) (lf 123159866687640) (lf 1007707) (lf 15435874383))))))
set_option maxRecDepth 524288 in
private def p2480233 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cbe39780168f071ed400b47678f96005a3a7c79d002d1bfe3f280168dfb1d3c00b46fb8fd2005a378c7ef002d1bb63b380168daf1e0c00b46c98fc2005a35dc7e3002d0da61b4801685ff0bfc00b43018602005a17ec2fd002d0c0e18180168cbf1aec32f46b58d761ad234bc6bb0d2d1a4635d86908d131aec34446818d761a02334c6bb0cd10d7e376835e80cb1bb403240058dda0012361c6ed0d8512ee37d84ba8d3b1bec34e467d8df619f235fc6fb0d911ade37f88928cab1bfc32a46af8dfe1afa34cc6ff0d5d19de37f86768cd71bf433546838dfa1ada339c6fd0d3119be37e868289771bc425d435f8dae0d7a032c67300c919ae33580648cbb19bc03240058cba001232fc65f0009228e25e893a8d530e2c354488189ee22a2367c2ff114515d61338880874f0e141d34573871615ca235c38b0ae911a61c4846a88cf0e2423343b5871211a21d2c38507490ece1c986ce86330bf418c404b805a012a024c02d00910e361c683b283c70e341da40d1805e0342067c02f019d00c601881e28b0f0e4c2c341e18062078223fc39108fd0f1618083c4862f0bf418b458987261622262c303098911f61c8847c865b0bfc196432b85fe0caa44fc391113d216e017885a929b220c31f847507e318bc1f884a69297159c25784e0929318fc23884a4928f10dc48649418bce0c9c27548a78cfe19c6338806485a30014453867a859f165c2af863281730ef42dd4027859e0b44194804f0246049c04b80b902060024013836d128125160eb822a92871bfc00f86558caa00124a0c207041924fe1848336927b159c30f493b8bd2174249cc50d0a26208249bc5910b32158c11c8860926b114c319493388561832498c30909a51bd62fa86f4828302140a046f58856184212ac4bf0355091612a824500dd1b4610281aa85bf114c31042dd85be01b416e46a986be15cc36886ff0de51a3e35486f50d1d24be22983e8925b1044207862c925700bc01887210bca09ea494c5ef0c19249e1dd85ba924b119423088609247240c1e745c180ca19ac37e868a87e30e542af859687d70fac2e083f09243179c19383f0923f1e4441d878e8ce31bd4338491d8baa1f2248dc5d90f790c6e17e831a92330af417d49178a3e15e42d24915829e0bea227c105089d244e441806f04860bea445c5e308e20fd4445862c920716d41e584ce86f30df41bc834a8a33173c1f6432985a20b3c03742498af2178431f8519097a13b4481803105fe0e3c12483a9065118c616c82db00dd18be31885bd0c5d2446308890f8b620f3a228c3b907c111362288363089924362f78610921717bc31046518dfa194400246c18df61b02484c51b09d5199e37d8666920f10ac482c5f50c19240e2f0857909d50fbe1f783f1077e11fa480c5f50862184236cc6d906bd23fe0e5827a91fb10ac47dc5f5056a184247cc2bd04f523de18483d291eb12d425b884491e710ac1e848f18b620f42469c30911a523be1ce833a91db073c27148eb84a2090c037466d8cda0192474c4af09bd22f60a48102910f18043f7880b117a221a473c3a711cb019436d86fd0cd5238e159885691c3058c17948df885a0f4246ec3b907a1236e0e382749187029c46148d9873a124246bc2b311ad1b4e369835e91af057417748d587720f3a469c4af0995234606483ee919f0c2428384d2919b05a406e48b9813222e2465c42d1189232626785b507a5231e1848872918b0c241eb48c382be230601e80e2917f0e0c09348bd8ab21e5a45dc7df04fa1f2236ac6ad0575196e1af865b0da9088611081a5040d22e60a28102916f00f406f48b58e860a043e448b3862a135a458c0bb01b922be1ce8338907712f42f383270a3613ba194c5790bc220ec275862908e20ca2124c5790bc2169412482d708ea18c243ec46d077e0fa2123c24700dd096e300887c8493096c124806e8d9f021410f806e8ca7194c367835e915b032419383ee9157159c22d8622915312bc26648a78dfe1952452c23b07461662451c32d0a460ca20c6c5ef0c1d06260c480670319228603a807305e1227e0a4841708fd18961dc83de8c4718942d38622913b159c2c8489b864e0fca44cc2b50e81225e394889584fe1caa449c6d106bd224629982b0911f18dc446c4710bc618b2445c5c707d9222622d8620910f180c302836e910b0eac1fd84aa91070b5416b806e910306e413a487f85021d8a43ec5790c551b2e37a86ca90f70a1c3cc4879864e179c1f748778bea184243ac4af09ee133a0a0c21d028201ba439c3b907a521c615c861290df178c1f646858dfe1a12436c3b707a521ae21683d690d318dc3ea48678f5214943d6486585160a343b2425784ae169234fc6f50d3d218e2b4856110c301941af866d0dfe1b4242fc42d02c6123242ec4bd0a3a13b242dc1450132033a42cc5670b25215e0ae82f290ab10dc308485380ca010433586fd0cc5214620f860c8ceb1b34330c0650cc219d2427c16905dd21361d884a69097058c1774659800a019432a86ff0cd9195e00286590cad21261df83f2908f028413a4845800a0d7c32b86fb0da5210e2fa860e908317d441fc2b50c1d20f6032823d0cd61bf4353483b8c0e18241b7483982fe05cc037483783020bea1b5c36b002d10be1cc842f092120d63e184fb0f8920ce3e085050f89) (ReplayFast.packedGroup 6 0x1af433685130b1609f43268107018e195446e8873124e274a083c7cd0176000c1de80bf13aa0f4c2dd87d3060a12bc1fa87d9064e0d3424c83ea81ef17544f485fb139626ec338867f0dd60194350866b0d1619b4289816f140603e44d880f70b6e16e4130826307a20f4c32a8435003e0c2c01b86b713f607cc06f856303a618741ed84de81ef17542fd89cb0a2603e44d887d713d203dc4848655006e037c06383b911ba16ec21a8107021a1adc29982ae81ef0ef407b8a05821a0f4207cc3bb01f2109c203840c92131ecc2ea89cb140a0ee43e980c708ce17ac45b861d0f9a157c2b387d9097a0c9c4844a0587a216ec21a84b90d6d03de1de80f707a216ec1578427086a14cc35b4a0384fa27b2500c40708cd27fe40c81c70f19249e4d884b3124d27c62ea89bb0b1627a42fd89cb0c3612044d689c90c9926b60718037118219ac35e866d0a2617ec2ea89c5135e23744d688729393057c2ea89e90bf6272c4dd866b0d5a2674289866d13820aec2dc8685077a03f415789c5077216d432e86bf0ce219fc2c5861b018e22dc06f8321006e27240cc84e304fa1edc3e087c30f7a16262f3851b0b1127064ce89cb07a210a42448936852f270414b89f093fb0b0417749fb8cd619c435e867f062200044fcc03713ef031c06f49f5845e0afc17649f393e61f7c31a87da93e718e4321882e93e31ec431c879a93df1e5c2aa8824939b144c4ce866d0cba275432a86bf007a22dc1ce833b06720ef405f8307064a27342dd49ed8f6619143df49eb81fa253a4f4c5fb13a20b2c06e49c193820a5e171829693cf08d40b282f093cb055409c80dc93c71adc375846711ba0ddc43944078776101c1e849e185860b8c2fd89cb0c3612040b48981119a193446080e305e2162c01b822f0ce219fc063800304c60ef404889d50b7612bc4a749df938a028c05489c30ca927164ce89b0938317542fd89cb0f36191432187a70f5a271c28989bb1382028405380a301521d24093804d138a19b403ec16700f927162fd89c493bb15543d449db8776108422b840c93b309840c989d785760aba4e0c5d51376144c3d389c70bf6272c4ce8961138219b2168c3b9077a0b4406342cb8bf604e416549d58cd619b435e8655077a0f441e989d386ee0c424e8c12f026218824e7c5c102dd273625a86b693970e2c1c4861c939326743368655077a0f4421484850d6e158c30e407d807608e41d1807c938709844e149af81ba038c4ce8961006e19b433886af136219fc4d780c6938f17ec22f82ca938b195413089bf138706bc25989030b7527064d889bf8f5226f62aa877c92d716642c9839912d526ee2fd82c90ad6187a4d8c9b10b72098413189b987a60c3c32a49b1936e267c4d888c8936f06bc0d88655077a26d62dd84c907a526ce4cf84d313630c3435b49af877a0f441e989ad88520c424d3c76d134d26ae093857500a61b5c134820b04e926a61618620934f002c00a80130dad20ee161883a934b0e9c24749a38ace176c30e49a1891e163c311499f896213324cec3bb08420f424cdc597090e188a4ccc5630b250b2e1658620932f12b426641a5834a09ea4cac06d00ce09724c9c2c311ad26460e5898f817609ea4a9c7d112a526361dc88de8df7002c37d48938a9e15142ac8619100618144498013002a005a4c5c32307b9262616282c70cb9261e1d386530db526162a6860512ed260e2a9854112a926062fd82c3111125563d1895492ff02ec06f497d8a6e161a4bdc309067525e60b4815d0ea925de3dd80150016004c38348df814e237a4bac5fb111120ee2fd893c8b130c9c25e883b09d6089c29b858892e7197c4b8c42112df10a436c496d872a129a1cbc39f072e258a4b5c5630d6d22262ee8888927b176c49e49698cba1afc19149678a1e0c244644965872a1662352c0650ce21a9434381ff01fa0ac24b1c45708be21824b0c03b02ce038a4afc4870b31257601e851503ed256e3c487930a9a1fb600587ec92b30ef41e849578f46186429e854d0c0a255600a801300161bfa4a9c0150026002c38147138c3218142ac85450fa2224c00a871292a3102c07e469982be055c0b382bb0d3219b24a7c5fb0c3e0ac410a853100ca1bdc2b947e591261f9249fc39910c124ee1f583ed00660efc1e08015060122a6287893e9127186430186050ab2002a3f7c127024602c408147ed8026005436747eb8b960fa23f4c03d0a2a0e74460833b079a12423f3c23705e11f9630c86030c0a156400a80130e011bee00a80130df51f8e248848f084211a23f0c3870cea0c923e5c18f0ca91ed615987468633135c1bf83188f3b1dac32c47838ff619623b3c3b10c7612aa3a7c5ef12160bbc17686110262101c23380770cc21bba35dc6bb0cb11cbe129864705f51c6e25284a30756192238bc4b10b751c5625985ba8e27004c38140178e3a005a388c7190f691c3e38f879c8e031c0439747078e161e0a381c70d0ecd1bfe384874e8dfb1c5c37f46fb8e061bf2378c71b0df51bb639086f08daf1c1437646cf8e0e1b5a364c7110d910e3e1c786ce86df1c541b746bb8e261aea17fc03305fd0cb61c7832c86570e3c1954325870e0c92191c38706450c861c3832086df1c3c1b74015802a0dba005c00b06dd004e009836e802f1fac00b47b58fce005a3cec7ed002d)) (q (ReplayFast.packedGroup 6 0x207a372c6370c6a206a154c513046e1ac415486c1870a0e2c2cb46b1858205543f342a98a2608dc15485990d130dd41b983d6881303743f382bf114e26ba154c513046e1ac40ae84090b7216c41dd83bd05520afc2c98565042a1b64158868901f90aa611b85130cd619c4154867f135e22da204c15d046e0f441e989f90d820d742ff84090dca164c4f68215042e0ac40fa826104c600f432882a893db27e433580650d260aa437b803d0612257423581f5039e06d2372c23713f20afc3358693055200f4184895d03ea06440da46c1846e164c21cc4390dca19c42b2865a8d63144c11b88c10fce0afc33582a98db60e942cc40638cde267403185ad0b4e16a42d583d311be274c15481570d8227cc28980dd026e04cc15582b11182038c01b86b10d8a1b641888531133e07b42c946c182ae22bc36049e38aaa2082360c15705821f9c0ab82f11182038c4f281ed03de123c1d386df099a1b04188466f93c605a44e242a980c616ac4e988df07a617644ce8481055205a433786b8915f00dc07146b982d2230435ac9ed0cd619c436d86eb074e1ab6234848e8cdf0b8c2ec85a90ba6221c2c58513046e193406e82f301760bc44fc88c1057a0afc4fd84cd0b2619b40d681af0abe1adc32a86330a5a022c33783630ab20e0c3da878b024611ec081466f8bae17642e9866f123611dc4bb466f8722099413d8275125619bc18580b7001611dc3a9466f8722077400a847710210c2e18083030ba10aa603185ab13a6237c1e983d10bae17642d385ad13e6144c15489f9061e0c2c11889fa8553144c33782a9057708c44f842a98cd6019433687e10d5a1af435c82cd05520c4401e88ae8553267c0d7865505760aa415585310122164c0f680de8cdf144c4ce86b70db219b435a82a70912037433782ad05760aaa156c2310432164a153c2310b31018e4ce82a700c6055c46080dd01c604dc09c80bd026600dc247848d085a10a415682f1046e28261d386df0dba195c35b8a0784c217f40fe82b0855b27cc28982ad0b5e16c42fe83d30db2194c32f86bd06221ace0d784cc855b0ab42dc82b105561ac436c81fd0576001435946b18d6a0aea156c3d313ee224413086570ca21ac435e8311133e0aec15681ed0a62164a448c8910b7527de36c86530cbe1af42d9c2610e2a0c42153c2a702d216cc4f6c22f13b30afc17845b382d227140718037118223342d986a0938b0e141c4848e8d4305a44ce866b0cda19c432e86bd0db61bac33f89af13a61a842fe86b6935f0ee41de80c68d4326741e989d30d6e0e9c188848f096211a42dd80bf04c2195a2d9c16901c600dc4608513046e0bcc178829f0b2616641c583990cd619b44d786bd138a0c4443942a7933a278c4f985130d4208c44f882a70d6e12ee1cc8598854f144c4ec82310d8e12ec2d985b1054d2766118803d073a07d410b8596854f164c4ce89d30a2608c436c86b511be0f4410c8569042a0c8c2cc82bb0906122415383dd0cde037225dc6e70cf608c4289899d09760ee41de846913ee278401b899d0db2194c35e86b50d12267432f81cd03ea07c401e81af062221ac07e89d8897708c44ce83d313a627b44fc84bb0b76098432b86d313e315942c944bb846227c425d49f9806e007c0fb49f1839a065c0f849ed8462000c13185bb097712ec4f5c52f0b2512ee11886d30b2608c42b48217097613240f849e3901218e43e746a1933a19b435085b10bfa275e4e986b68d4319c433f86eb0cda019435c86a10cd61af43568513133a271436a89d70b7209841e883d313a6195400f86b7006e07cc07181d3091215842c849d78a2627144ce89d7077211a44f086b713f21a144ce865503fa278c461831110d5278e07e82cd056127861cc84290915275e342899d11be16ec4e980fd0d6e14cc4eb46d58006000413189cc81ef17542fd89cb13d203dc17182c30c42187c4f388d7080e1b544b786e30ae215bc4c584670dce1a1435b89d30b720ef44f549d387a20ddc1e9498b877221cc1e8837712eb196c37284388dc7101c33586710dc61bac23383b910e60f441bb843892df0b0c4f389e913c11b562ea85fb1396186c2c589bb0ac6193433686710902278a07bc0f712c21b54493c03b01c601e403b85130b31041e34d81d281ef03dc08386d587b61f5432087da87b71914321881a820f17544f485fb1396267408388c101ba038c01b83db0592187c4ba82150ade19bc15885b904c2098c1e886a78cbe25ba337c99d0122031c33d86850d6e03f4214886b06e612421edc5fb139619b41ed89cb0cba1afc338867f133a08fc06383b908b60f742dd861d09b60c8a11fc66d00060ef44ea83d30b760c3425886b6820f17544ce89e90bf6272c0af81070592188430f84850ae208541e885b9077a253c15480fd0cde1b52083c5d5133a27a42fd89cb0cda197435f81070b72098413183d107a61954214848506160c3c35b89fb0c3a15b44c541078baa27a42fd89cb0ce219fc33686850cd61ab4353815f133a041c1dc83bd01fa031c06f80370caa242411f850d0fae15543c0423f93b2275c0cc823f03e12426321849984fa1f12083c99d13960f442dd8429090a1adc297861c81ef17544f485fb1396186c4dd866d13e203dc06e88c101c600d401b810707b709841318654820f27b4338867f0cd6) (q (ReplayFast.packedGroup 6 0x5a44b788cd05e2230407182bf145300dc35046b9933a20b440285ab0baa17644e988310d7218f43ee41a580c61ebc03181a50f2926464c881f4834b018c0d289e29437028405382750eb609a4133812700a61c3a4f9c65d0cda26c405180a91386195a4f1c8e50fb9277e05180bd01b9239613e87c6834b162c0318741100a0b8c11b86b10c9e192424088e30eb6069441181c701ee028405b80b1018a1376387818f04ce12fc14a85e509ba155c2a1836a89bb101430485d1076e0f4c4fc8382887310e410ac3bb039903ee2ff8357007a00ec1d286df0db6195c335826301f60afc10a82b0834b131c0318741046e238c3ad82e3034907362ff835d06ae08dc4ae81f103ee00dc01d84dd0b2e0e9436f86db0cd60afc0e682f11406195c06c826301f6025226ec21700ca197437b846b0bae13740e785bb1173098c32b46898b26166410b862791ca0e9221cc5931366085c33643838b261664344843912b208fa1b5c807002a002c009870e834b162c324864f0b26157c1b585c90b7a181c31386090ab60e0c0938123016e02c445c81030e1e01b403381b904ba08340d2829486d70dac2ad83630706049c09180b1020611d40a386330bca0a521b5c71f06da14ec29c89df041606e40e2812701620daa4efc0f7016e02c4387826703560a5413b85e50c66174423883c49127157c4a046998abe146c4a0406380c61a643f2c7350fca1c9a34cc0630d32224a4ebc3a9094d056e01d815b01c52726302895b92b627062a785591381224e30c86030c0a224c4ad49c1900600540058013002d1c4e4b5871292930fd44a449ad8f5a151c3d4496b8a9e278a493c5d90c4922fe1d584a68e271e4c2a3878e8d33287434c80a1014e1c4c3a481270706228e30c86030c0a2552389c0a10c32228c301860513e609f44bb88bf0e951b562ac877e8d33175428985fb139626ec49389e90cda198437787130d32275c15e82c30f3628a411682fa8d33144c2ea89bb13d217ec4e589270cda26744d681690d320af44b5822d05f61e6a34cc5d50a2627a42fd89bb1396249c33689ad138216e44ce815f0d0a277c36a80fd02d21a6415547138baa144c2fd89cb13d226ec49386610dde19b44e489d7057a0b0c514822d05f61c4a4ebc9cb0c42187c20384670ac60ee44eb47138e26286a514c6610dc219b42fd85990b261a241d2856311821adc07c89ce939317544dd89e90bf6272c49389ad02d22724513c7130f01289611b8a2382d20bca510c77d143f15642a28954943b221c30c4a1b846e1e0250cc157142f04dc06e4a15857a23fa062c03b0551018e03180c50e521cb44bac27d0e550316062891f8e7e24262a7872690970acc425429d84c60ef42dd83d113a614bc24286b705e208d4117866c818b031416182e30bf6175430d87330b16144c11b864d090220ec30f89bb05da158c15987290e462424050829c92130b0c2ea82ed056617ec17889d10c42101c4c586e308ce228437481f703ea1a740c881d287b7101c1e8816793a625d2062c7430c7218dc31a872d0e721cfc11b866f0e460314050829d0e51031639682370a2619bc39181670e66267439480c507b622942cc8593073208fc00c82170cda197435b869d0ac2074a00cc1f1003207d2337c2b311c10f6e0c78297053b03dc093820b0e4d0a5e05880b70e0108fe32a86570cda159436940c58e6603120b3c2c102b21f9a062c513046e16641ce88a5133a000413183bd07a212243f382f3057e0a7c160829d047e19c404a85d90cfe0312031c29700c6028405380a30152059c337890907b603dc50a86410eb2247c3c94a159036284e2a7878c940707dc06d82f0921302844518a0313e5228e28980a105c60b0c11b80f70fce06b406d81f68cdf229c4d7851310d208dc35888a3024e03dc337820b07060094038805891471d5431b875c8cdf03dc0d685990b2625740f88385042e19b433580650db61bdc1d283590caa073c23541678152028c05380a10cde228c0b3890913e5284629882b08d4f084c30f41678baa17ec4e5861b0902162c289864d142200ec0b38239074607dc0fa848f0b2e12440c884570ac61a9a508c5fb04fa26ec4e589c70cda277c3e08a0f8aaa1dfa506c4210919228e2ea85fb1396271c05180a7058605a44c0862113ce1f9c1788457045e19b433886850cfe03f445181ef1417031c07048a38bf6272c32e86bf0ce219fc33680a90146031c070803d03d60c8432a85fb139609844a784b709c519be05380a10cde27cc31c875d0f2e228c09349f38e9a03dc3c0891f8416049a451c5750416014c376878584d209d2337c66f110e02a405180a701420b8c3c288a30a1a247c01d823513e307dc4f7c1ad01ed228e17188a301ed247e05080a7014602a4443866f0f0a05a417180f7035a247c2d485af1146270c2698657079a0c3418486df13db0e9c248491f81ee1334451c9ed13de18d43c9478582d20b8c28982370d621f9c17982bf053e0a643f488a501ee06b40f881cb0cda1e1432a89df0336073c4f685bb0efe1e3c3c883b704ca228a3c2c1ad0b5217642eb84cd13da1e1448f878a93db071c10581270ead03de13a82650529018e14b80f700c600ec4b089af10d20aa60b280e280c7018c45389af055221a24d7c6390c8a207a434c8690fbd229e372882f0c82) (ReplayFast.packedGroup 6 0x1ebc40280fb039a0a76515898b104507363a080a105c6073440e829d094e0eac3fb803d13e10e0e0b2865c853b114c23888150c4a02ec06b80d50f8e07d417885e504ca28520e6c7410152028c050880502d2276417882bd0f8e262c2f28265104628cc01d81a59322038207dc741014e1d6c05480a30142162c3d7871f100e20142e985a90bb2175c40a87c7105215e407d881d02d2069411a822f0cd6197436d86571316208c0d783cb099d069617882bd0c5e18ac093879508ee181c02b836a80fb018c0ab804d0e82031403e812913ca0b040aa86b913c6230406e80e3045a20c43ca87f7018204cc0f681eb034a07342a58822839b205446088c9061a0734247881d081211c425341cd8fee162c1ca83a7122e1b7c41486bf095e0c8427141a58e3e201c2eb8829122e0ebc2d3806e80fb018c0ab804d0e82201403e81a50bf60b0c310861f08a60734117821713b207d440e803d094e0eac3fb41cd8bf60b0c31084070c3e264c06286710dc619fc4668981053a031a0d2c0630e82055c02681cd034a208a0e6c8050b1601f40e6881d106203143d7871f100e10242538471102a21cc1878383041e08bc471875b07e21e52204c39507561fdc01e897a87e311d4237806f009e1fba1c1c8050cc2197433686cd097622e44b387f70756129c2298471102a0ee41ee8625017e0c8c32b84af04c216ea0e6c0c502d2233446080e3006e1a8411789d880fb1c7c40385d30b5617542ec85d713a620c440a87c7105215e403e88c102d2207407dc471109a18c4317407d906215e440a80c50b1620143fb851f064e13ac2e2862908e220740b4899d0d6901363a0882d046e238c3ad86b10f5e201407d80a1014602a40908127009a0e0c41181cd0f2a013c03e881d07e220c44dd82c313ce28ca1f8c7410152028c11b871f100e20141f8806f041e28cc01d816503ea03840e580bb0f8e179413288f887e311d40a383f080fb02a4051823700fa276451943838142262a0e6c7af0f8e09942ec88150baa20c42d485ad0ba60134416823711c61d6c38f88070f2a015c02780530c62073440e8471094e12941fa838c839b08dc358880500fa05a451289d90fce0a6c32e8a2d0cad03ee3a0882d046e238c3588805018a03ec2ea85fb13760b0c204896e81f71d04062882d046e238c3ad86b10f5e0b8c40288310e36102407d88230f2a071c07b80b70162137207dc409046e073407d8215806e06c40fb40fb846e1ac407d88b712ba0c240d782d107a503ee062823711c61ac407d843903e103ee11b81af07060d5c15385930d1203ec0fa41cd881203143588661097627cc10a83bb0362073225dc5b10bfa17fc4e986d8842b0314358866d0cba10244f988b90429102606282370d6212ec0b48a2513b226743f380e308120a64330866d053e00dc2dd86d9136212e44e6471b906208dc2ec88150e3620742388965094d1c6e40285d30f8e1ebc13287950b560f4c18285d71052274c2ec80c5046e238c3ad86b102d21fa44ec899d119a1f9c07186710cda27ec4d980bb057a00d433f81ad04f6031c0ee808b0e1e02dc029802a82af018c31e81568d471f7447287ae8c7b1434411851307b720b40d2c54b0f2906460fb819103e9055e03181a5105a0f6c0ab87dd0c8e18f440e88310baa271a0abc74107b6055c05080a70eb6048407a81270f5e04a402d8061105a1c7c40382e30582055435c898b045a208c3ca804f00de169c35188310c9617ec165862101c2114c232803d102a1fdc1fa871a8d4703d405480a3105a201431d881d03ff07fc2d785b10bfa17fc4db86df0da60f2c21483ce83ff02a405189c30cae1a8c36f81ff0b6e132c1e5c30d06120f344f641ff856207fc25888910796132a2d3c71f100e16b42d385d50bae0ac441887c7105207ec318857d1413077c115415780b620b440289e3106218ec31e881d0fba055c4ce8a19119a27944ef88c101c604cc246848f006e0dd450449e38baa27a235cc2c102aa0bc21edc7af0e820f6c35c80a1014602a44f18a1b1045278e4028a2913c628ae11a822f146528a641688050b521754418863d0fba08d4117865d136f1acc32b46b9905a1ae4402881d0c8e18ec3ee8831018a08bc2ea85fb13260b0c4b7c6e30c411ae640289610d72278c4b08169119a08bc4b788c11452038a1edc9b710460f6c0508a1b93c6262e1718a1b01ed0f6e4168741100a28ac40e86470c761f7441888e3018a17542fd82c30eb61e54310861f038e101c371856f01ee262c10b83db016e02c42338019077a1c3c374818f0cad286e0e38794936f20b43a08805136e028c0548a1b103a191c31d87dd106217542fd82c313ce0bc430f8a3301b6085c0fa4a1b81421d04053875b0242049c05480a3146228d401d81f7035a286c3ca48f985c6279c47c8294946b02a405188051466278c4ecc16913b128ce330865d0cae12cc0d789c3099e17f42ff830d0db128c640285d30b5a16a42ea85d710621f1c31e82650fba05a417982f1057a0afc14d879500a628b432b86550cba1a6c01d8a2f83a607d2516c18f035e067c38781cb013209ea4dbc82d100a28ac40e86470c761f7441888e3018a17542fd82c30c42187c20386e3042e15bc4c581f107b6119c2dc89b70dcd28ae40289610d7228ac4f148b9835e22e44db4a2b92c2)))) (q (q (ReplayFast.packedGroup 6 0x37c03b819103ea07dc0838333836a00044fc8332820f085432b8263077a16ec257810685931adc37386d90d22278c2ea886102de0b2446080dd01c6188401b8467077221cc05f89f683371f3c05080a301520f340cd81c701ed1ae62ea86a30f9e1f6c358803b01c601dc0c881f50542152c3eb42a18962085426583c70b76098c15086550a6a1a6c2b681d28d63278c2ea80030d470b2434cc56f0c3d000e4e7866d0cba230406e80e30d5e19f401b869913aa0c4400183328d3312c445c84cc8d1708d42d6c16505e504ae03188410255169e2b1861e825717d4095860e8a671a8c3eb44dd816e1c1a251c755016202dc388419b8fae07fc25141998bea1834212863d0d4208ac26e41578bea1a843e787d7045618342128094825717d435081570b4e0664483827d0b5a066c34c80a10d7202a405185f5056e1a8430686ad084a0f242dd83e1097214cc328812b0d1605ba350c4330c191a6615b85f50c1a18f421286ad0d321a842cc85d30d6e064436e803d07491ab611c80790b311a8631e86990a6116b648e863f0f7d14c631e85930ba616b42988261025704bc09582b08d3308c44e789e30d5a1efa1f0c0a10db2197c0c781fd8efe1d2c0e3812704ea014c134870683371fec4e5863f1011066615b85f50c1a10ac21284330c7a131c26e80a1014602a41e683c904fa1ae40fe86d90d6e197c36386dd033600f4070833b0742064411888610b6e06640c981f283371acc2dd84ad096e066c0cb832303e207cc11c80d7074a0f842c887bd0f6e1a643e141fd84fa1ae437b803d066e038419d83a10d4212e40fe85bb0a6a16dc2ec85d70aca1f82350c27d098e197c32886e10d261dfc3a581b5038e049c350827500a608c4358826904ce1aea37bc6b30b7612e4297865f0b261644370823907491ae612f86b584ea071c3bf46b3923624743df89490f6d1ac61d2858f007a038409c81370f7e188c356c63f0f911a862cc895d07491376071803b006e230435084dd06be1adc32986f70d8e1b7435e83a5062216442cc83d310e608c40f585ab0b6a0c84271846a89bb038c01d80dd1182137413084b903fa14d42b285b70cd61b6c1d2859903da07ac0cf45b7826e04cc15844dd81c600ec01b80dd1182137411889d513be04dc09986510d7a1b6c18883a507a616442dc8a108b4f1ab435182b70bea18342158425086618f40ff85a7012b07fc2e982310472273c096812b116e037c01b81ed099a267c26985b70b5216d404a89f68d5b08ac351c27d0f811a862ea89bb1182038c4f1803b0c4e24da324c6db074908ae2fa860d08561094219822b0c7b0e141c58590845707fc11585a7814602a41e684a3899612c4422422b8b4e07fe25986b282af0adc2c585f50c161f3c3e8870d0f02193c324874d0902055c26381c701ee028405880b70e06063c14a85e50c1a07fc21284330ba608b41188239139e04a4098812d116e1f3449387d308e20fd42518395075a1644318806f0abe076c100822a8ba716642c980790b5a04b409588b701be0e9401b85d283ff038c01d803701ba02ec46087cd09021f3c30684250866137411889d513be07fc32f87d30d8a11c41fa831110da0fb20abc7810f9e0adc2fa860b0fae1834212843302ae03dc0d681c5037213344cf88cf09a61c0c2d485b5061e022c4fb41578fae1d3438687d10f9e162c05080b1016e1c0c0c7826703720a542d3863d046208e40ab89cf025204b403780df03b608040f68997035518f610a85990b2601e42d6812d025622dc1d285d38dbe195c13183bd012916b60b789cf0d1a159435b45a79182037407180370076137411881ed099a267c26985a90b6a21844ef89f689bb16642c983a50dbe1b7436d86570d6e02f42b2866a80c7013426e80628ab70fd425244dd8ef20a743bc8777087314143b985550ebd0f2e1df85d080c7018c3bc86190c0618144d385590ebd0aa63b981c70ebd018e3bc8063053b153c3af406380c61d943b081a984fa1d8a08ac5e71135018e392876100c60284053874513561d7a031c2e30eee1de43b580630c3617542fd89bb0586278c4c9864d0c42120437188a10551018e3b087050ef6221c31b877102d20a74452806305821ae40ff88d7045a1dbc3b187450ebe178c13289ab0ab2151405880b7134e0c2c23b83bf083a06e42e8811503520832031c06302d2038c466899d0ed619b433886610dd612ec1e58039073a2364247842908d21adc1dc80bf0f3a098425c85ba8813158426f43cb8cba214c33e800100360cce43980c6853b018c0b480e3133a221c3b0876b0e0a174c2d585d907a6237c3b1801b0e8a0994452829d13ca277c247875f073a26ac02080b1016e19943e5830a853b006c429867106661bac356406384662762026c0630c7a01320ffc0c101b90136031804d0d45055e033804f0fde0d8c1b6855a81f72534489407d84fa1eba026c0630e82055c38f88070f5e013403e80a1014e1d6c07d806100b604a416081550d7208b43ca8121024e262c07a804f104601bc2d381ff106217ec4e38621103a114c20484a683ff1e54053875b0142049c02b812101ea162c0ff881d0812129c29f846f06d507fe05480a3100a07fa07dc7410152028c05087af100a03ec41885d505860a7405082e30e8207364f78a0281f71d0405480a30142) (q (ReplayFast.packedGroup 6 0x96e31a85e104b51a0e30086350c31081e106853f040d19ee18f83dc8ceb029c46e4673814602a432a4659846a05ac179460f88ba115443045f18be2183a27ec56b0ac621820e0c39d09fa2272061c1c100a6083429d8206811b0234061463d89ea176c2b388e88ba713d44a545a98b9616fc468455b84d617a40ee827a8a2b06b413a44dd873a123a1f8c58f065217dc30f435f8bee0d7a1f0c3b907b90f1e162823305e1024e04980c286bf17e4430435b89821742199c5f90c390ca61d1893e862b07b407142cd873a14542cb42c982d20bc2150c6050c310a6e2fa87c684b316ac1dc83bd09c61954128c6c70641091e12c824684930c84113c6bf0da5080e27084df03a207f633a832083c3030405f8658836b177422d861c8337089c0f0416f8612143c096c4cb0b6a0f3a095c4250c21041e26e874a81ff02c413a40b98b32164c1d1839910c5009e1e182690ba1000e00180270a261eb428680378f52152c3be402780c6000c01385130a06145c28684f3006e1c6c13e854b0f81016e02c8126806f1e4c4108827097a1fd4401871d0bea071c26b85430aae0c1418a8933103601743ac870d014202c443982fd102600541fa85e7064e21f2013c063000614342898843056a1f5c3ed854b0f01000e02d872900c60174001805b0dee1df438487a30e9200dc3d6825305f6009c14940378f321df438487a300ba1d242fa89330f4e02e43d886a10f420b8c3068425020e04ac2b180370db2028405180a90cbe049c090818f00a6013c37f832901fe23ac41b412b8b26066c30f40b985a602e441b41078baa17643d887a505a611c441b84a7045a259202dc06300b604aa07dc12d0272123205cc22d04a203ea04ac2610e29016e031800300b6041a030c2630171017e10b821303e101762fa82b710a9016e2fa860f0c1a0adc21584250866025402e805b0142028c05483cd0e0a1e1403084cb070a0e1c1c5838910021e1c2d484af066a1874101405b82de06d402f805b00761adc1af80df01c619ec34a807703220ccc0fb41b583fa0b8c150824904fa1ee414d820f10c105be0ff81b1036a05bc02f803b0da6038c32b807704c60ef44da81f682df06c40da82e302de0a864e582c8840720243f887ff04a60eac48b41b58baa05be101816e80bb017405083cd03321e120cdc22d1231066625884ca80bb06640cd805d00b600ec06f80e300f201dc0fe82a103ea07dc0c882cd06760f1c4fc81b50d2619cc32881d304c612d42dd42cd859a00044fc83d310e616d4063867f0d961a7c19081d30ada137a166c1b505a21a541e986c306210a860fe81f703220b8c15089f9067605ba150c1b50d261a0c3288263077a0244166889083fb09f40fe419b86b60b8c35882490336083c14dc27d0f921f143a5877f0f7e1c2c3dd83f10e5e2134441424982de08ae45b812d118107f62eb86b3123a1f043e287bf0f860cbc124419b86b60b8c4e788c102dd06661ad82e303fe12c4265830902de175435886a30076038c03b82a103e905be13e87c50e961dfc3e487bf0e161eec3db872f05aa0fc445f40958bea183421984250c1e0adc171863d033600dc05180a900c218f405081fd0f1e09f41f0406183fe211201bc63d0bea183421984250856183c15b819905361adc32980950d5a1b1c34686dd0de61af40b78061026204b449388b701be0c841d280370b221664188846b03d60f4c2eb85b509c5066e2fa860f056e0b8c0cd822b01421e12298c27d0e950ce613482670e0d08ae31e85f50c1a10cc212842b0c1e0adc17181990d5a14c411889cf04fa04c409689e3116e249c3e487bf0f7a156c3db419b8c7a17d43068433084a10ac30782b7045612c404a83cd0995055e36984b30cad041e03185f50006183c30682b5056e10ac21284330f9e1e043a687d50336055c3ed83390fbe175408343398a7e174c25384a5072a0eac1d484010f9a254c2f1803d116e0ce41df80bb063a0fca2e9c46f08ea254c02b87ee82af17d430782b50c1a10cc3c08425033610ac3ea82b70e9a1f3c0ab8199038e1ab407b80b1016e1c0c0c785d30462273c4f1812d02621f7c45b89270f9a1f4c2adc4710ab51a46215890c8b0308bc16282ec84070c2445b88c107a604b4168400380c6000c394812b92ea04aa0d8c30f03622322095c8410e59000e031812b0bea183c00185f50d221eb432389330f4d000e2fa860f00060adc3a487a30e121e843be86f705c617d4350860d085610943d386d30c7e1ec42ea829b0142028c05483c9024e048432b804f00a6015c0c782610dfe16ec3cc810101fe23d4194801311d601bc3d582030b02282214dc5f50c1a109421586a105921ab40cc40038f420adc37b82e30bea1a84306842b0f4e18fc3d885d51376158c2c9861d0c3e08e409d829b0cba000c29a80a3015212e432b46f790821e6a348c2b50f3504ae031812b0dee1a423c2c1fd0e3709f43bf41fd84fa1f040e381fd04ce09d2386c7590f26208409381c700a609d41348267002d1bde2fa860d08561bda382c7fb0eaa1e343698657024e063c0ff80530e2227fc3c246f78d72191c24c46b984fa1efa348c5f510821a44307469787760f3a348c781056e1f3c3ed85f50c1a10ac21284330faa18ec3ef85d50336041e4f186b90db21adc36986810d2e0b2402e803b01c6) (ReplayFast.packedGroup 6 0xb840a6814707e604842e586d08a73088c2e5853913130fcc44f81209307232c075805507f20cac38980ef01d617ac4c1877d130b014c37f498392fe1e2413d806d006125fe3c48147023901561408054928f0ae44a34055850e1e6c02a87a69247248c17982ef046a2622491c15302c2197202ac4d901a6015419783f90f421ec43b087a508b60ee44bd892706461b1c36686bf0d02024c0da815902d6248c2c08968836b12341ba84210d6d024e2fb81b5111214bc16380930b7525ee22d83e092d30e1c4b4422788b622242ee88d5091617dc2fc832306e6089a491c3b902b20b9c0468889133a274c2fb86d280ab01543d888cb86c21d22425c42d1196231405280ab035e195a278c65d131208bc17841dd83ba18621f1c9810f4907762a7864c80ab1ec40758055013f258c34887ae80ab03bc1fe80c90bd20154261826b03ba156c15e809f0ba20f8c278855f104f17ec30f409f8022180c30288270241015607783fd019217a402a826d07820d3c04f81010026111c09380570ef90156077876110961bfc30286030016111c02a8126918b0c2449188c492eb05642464963856a1eba425c79f02de1c562a7877c82df193430c841f087e05bc4c187a886c30b0c4254317824e00ac223831682430d8409047138782032c04f889f0e290d6e13683c101961c4c04f434f8c060d6a014c4c312c500860108029069d2596005801512c925be20f848c8893182423b863286fb0df4224496580261c02378c00b0026005437848b98e8a22e43af496383ba13ba4aec04500dd256630086370c510e3e278838f09d913062bf84c109e1253646f874a929710fc2238976929325fc1f9493f8016004c00a86fc8e23004c00580150e2124ee20f804c9273077c4c749378a2e14343f942f985f21f12499c6370c7620b2364c0150d91246622986fb091923ae2be806e917f15143cb48b9887e15144d3411f883e047a424c477109120e6303836a901708dc179436186c22462403c361117d200e1b088b8848f0d84123400b86c2002a009c36100251ff61b088ea8fa30d8449d401586c200520a0c361028118c61b08630848b0d8412243ef86c20fba037c36100dd1eee1b088388f4710fc2a283e68f130474093841302051c4e44f83ec809302040244351860a0d421edc71307b50dd62468375091d0d863d1836104fe1eea2d6c23b0b591db611d82f08e6b05ac11d82f28d2b197c36641b3819e0fca002c0050d2a06ca1b0c3610ed91a3605b805302490d863dd87d106c2210c15a836087270c34265436186c21eea1c8c0bb124d0d861b087d086cf057c2464361900e0d841c887ba83a71a340e94365821228121b0c8070f760e4c3c4823706ca0d9c1b087e7029e0bb415987a30d621114140804c8727200c39a4391857a202c1c88393126d1cd63c487fd046e0e441c9873505920af449989378c02179431949338f1208dc3fe87350592202e161880a925f0794001419f8966067a48ec14f00c5200e14087a28fd71fac27847d1925e1f423c4c7891266200c1b2891c92671eec497c27d0f4524962f78932923b1c743f488410fa1246e018827a9233111c21f8014922f164c29a8590922724e43bb4901829e0bc212ec0d903e9086e10681ab04360972073c0110ab6039c068463d8c7a268c18e892e8ca3194433148f993360bc2324c3090ca61922474c2bd05d9238e10688d7835a1332469c7ad046e1d82468c771046e206a45cc543117122fe2ac8545002922e62ab8014915b1eb449e87aa91370e0430c41b1815206c242ac0a312b120de2a2877e8c87111450e42f990aa0bdc42a82f90c861f1c14d88368c8714f44c2864291230cac1f948558f320a243b1828b10aa000a441c50b10fb0c24351486d85121d8a434c41f1251218e145872a8433188410c861c90ab1dfc2a7829b0a9e21443e348378efe094c41b89330f7d209e0a381028c87190c30c87ff8a9a10fc3fac53d12ed1fc6338867f018d17062e0816c8fdb06e40e2870e8fd315443e5c53f06d5165e28285968f0b153c3cb43f1870a0fc2386c5eb0f0914d61c285348d131b0434446e387121b8a05cc6c1017109662da8258847f0e2c11f42a78a120a9a156c50905590e5e1c483968bbb177438644fd871613f2194c3850651183e1c4860e8f0f0e2449240f98bfe03e2124c38912c5030e1c4824880130024061404d83ca01323c2c3f9115917ce15b8900825717cc09544f989f2234a3a8c5eb11a103fe13480fe8e5f17e44ed47158bd61c5214bc0b5052d1c762a289c08ddb26bc43446d98f121fb21c7c033071d0cb6019832c865700cc19543e79016002c1f3440987760ef432f86cd0db20c8420443e79016005400986ec87cb0f9c1f2834c88ff053420a847e8493116c22b82488e37173c1f447158782032c1f9439f873e05ac248470d88b622242d883dc88630f142e8414582be10c4248409981320512382c5db058a15c430f46fb883e186218dc37f0635174e2ed85d289eb12bc27a84e08a6b0ca42c785348de705a44604145828a0342365c46f0c1218b2361c0090061008e011831a8d6710dc46e46b18ea21bea112c23705d9088e111822503550f2e30485e307951ab6478860c8d470f4c34fc5b50995108e211845709191a761ce848a82af12c40ab46938ace1382346c69d0cb9))) (q (ReplayFast.packedGroup 6 0x24c22f89a08627117c27e42df888e10fc4b242c78b6209da162c853008202f432842918cca010213bc0430c3d089e2fc84570a72188210ec619113622fc1f3843f007f0acc3ae402d807e00b43e4420585661d4a0fec3b707d1068628588c482f317ec2dd417188be25d2021c2f10922084c021407b82d60bc403d849082df17dc4b8411f87160e24311403f805a00fc077c28d0f3103a60db81c30e0d00fe01f80e881cb0ca42b986a90df20e6c33040598ace0162049c4fd06be187a035c6230c4217e427e40658a7a256a01fc02d007e1eca021c07b00ca0fc4355403f86c2010a00cc019007d010e4c0802d00861f1c15a8092808700b43a582c3005a1ef43b1804301de02d4072816f0f86179c19381710f8214340908453023e0fa413a85cb00d6147c3e287e7046e257a0b8c5470b1105be016883b02531dfc2a787c481cb02d401687bd0f721edc28b812108a6283c3e0808d01ca06b418e8275023f170c38d4043808603a2079c23502c20bc2021c043005a1eca021c02d0ec6010c01680f30e961f1c15c809281e7010c01687b90e96058c216885f08be116c3de83f90f6e145c1cf84f110961f040168a0e81e31a5419140ef805a1e62021c04301d300b43df406b89de13ac0d0819a80ab01e42e04043805a1ecc016876300aa136401680d300d60f6422d83fd065e03a416382c50f720ee4312897b064625a436386cd02d61a0402140e980d60f641fe80e900a903ae0e2827481d30cbc26c80ab92f622241c383230bee17e411386c708521ada035c2c3005a0a44035802d01d21ef413780f101de03ac1fc877f067202ac029831681d309bc07880ef01d600b426380e90d220bb411b83da81d3099c134877f0aaa02ac15a870e80d700b4035829081cb0c2419a8337090e120c17881ed118902ae0298127023a00ac209837c813f0ad43ca406b81d61ef41fc87b70d6a1f0418485170f7201ac28a808d88be115c18484cf118a16bc2588429090a187c35b82f100be08d4336406b8c4216bc28a84ce80ab00b43e1802d0f6600b402a80d305861d8c22d88890bba16c404683de80ab00b43e1802d00aa1edc1fc87bc80ab00b407480eb065e0ff419587b3005a0a4402a809f0b8601aa04fc92300d5024e34887c680ab00b414880550b861ad202ac2c300a901ae3e083090a2a21d202ac6b50b9e01541f9402d805a0a043d8405b82b227f202cc4e10b5e268a016c287005901562fd82de805b0a043d382810059012e09b83de805b00b43cd404588320f12016c2810ec20a0401683e28087024c0da402d813e232c06485eb005a01543d585fb058618843be84531242010c3cf854f02dd010e2e385ed07da114c4d4402d805a00de14087a6805b0a043cd802d01ca028414084d900aa17ec16189810c4222b43be87a508a617ac1f683b711e6153c3d7402d805a00ce140879a805b260414087a5050201542f580c90f421d84281802d0e92058c216885f0846124422983ed07d60edc18e83d1079e0294055837311ea138c26f81cf0ada2112016c0550502032445587610a061e842f5835b09b2012c016806b00ce04a40b880f3006a010c37f8033008a0c7428c87ad00b2016c13d81cb09c612bc01b405b8dfe22ac2f58277029a0fb42e5877d040a06aa02cc503035a06840f981f704f6074411a82bd0efa06ec2fd87a90c3e188443a856d061a0922022c2810bd60d6c06480f300861bfc01a832f0f421d442d483eb06260edc1df889f08fe016413d87a9039612bc0fa84e3046a08bc0fe4033806a0cbc06485eb068a1d441f5845308fe09ec0e581f5046a08bc0fe86c2805b015426c804b0502032445587610a0617ac1ad83ef063a00cc28c87ad023e00b40bc806f12fe09ec0e581db09c60bfc25684af10ce22cc3d4402d81e601141a2802d067e010c37f81db04f6087411485a50c96153430b854f00b5047e140805501921d8428185eb07de0c7428c87ad09b2012c45581ad023e03cc0a782c312b9047e1408035068a00b419f81f303ee072c116827b0efa08a408f48ab8bd6173c45583ec92ff053c15e895d85de1df42a789628fa3115c5064205840a1f4402b897e862703242f5875107d6173c180847f034209ea08fc5a50a9e192a02cc4d7060a0c4c40183cf00b2047a361c4f309c616bc4d445198ace17ac26f84e50b5e072c49e861d057a114c28c827a809703242f5832b0ea20fbc1f585cf00da019c0b8847f01e609ec361804a8e270acc3a44055850e0152355c6ab047909b613687128e0b187c382856d0491248e2e783f31157114c2fd89a880ab0a0402a46d19136206c29e843f0e2101563cd80550f4d19fe17682ef046a170202ac055013e1ec22b8c2b50d2114e6173848c80ab01543cd43758c32151c32640558f4e1ec402a80c907c5015602a87a6828f1604491405580aa1ec2046c3870772116c45588890c4617dc2fc8571011a0e1c1788375028e08bc18f86a880ab01541f142e18b7a0772046c15902d60d7c33889d30cfe02320a3c2f106ea123c11a8986805b00b44ae41218bf6188202ac05507f20cac2f580eb01de04842e7826d04d60fcc3be88cb113e261408e41219196260c07780eb00aa0fe4195877d0bd60b84090827b034e051a170c5c70c0626220a3c5d1077e201a090c7130bd609dc4bf820b0a72) (q (ReplayFast.packedGroup 6 0x2c40fd401f835a007c26684d3011612cc187879c827b00ec01e8626811b160417781310cfd01ae34f83d480870ee433d401f803e06fc0db81c30d9d007e3af81c503721b5a001c01f00061dc43d3827f0f7d00b603b8213107900860b2866c80070b8c30d802d003e1ce416181e50f4e1e34012881d0042264c0d6875501ee0a54251813d04da0bc40a78002804b17bc41f401f8c360b8c0168043003e1ca401282c302d2023405180a900d600141e48195032e05e2012c2e30c3600b400f872902d215c43d781e5004903ce38a88d2803f058c30d82e3008615c4161801f01e6089c0b481ad04ea097c2e4808d014602a408f87d100d6107c21483c903ba17ec1ba85bb02ae1e3a0b1c2c3003e03cc050808d823e0232035c5fb00d502360b487d105e2038c4508163085217ec046862108be04820b1c8f100d503ce02182c3003e0b8c30d802d035a079407b80a102d20c54164401f85c6186c016802905c6186c0168043035a15c43a081e5058603dc0798723052e02842fd89c70c3e1c9c00f841f03ba01ee3028806803f063c4ce873300f60f5c1e8801f077a155432a86570e7619b4186834481e70284399886b02c610b4079801f0fce05c41e8873f09e20ef42a38657035e1cea136c43f100d07ee0fd875a844f1f1c13f87788087186c171804283ef02a445741678782032c1f64043805a00840b38043058607da0fdc0b70e1d07de0f281f702d203f42f7842b00d7188422b838900d503f613f87c680870b0c016802103ee05a40fd80fd085a010a0fdc7790ed617bc215862108ae01aa07ec1fb059208d411785fb0c42010c21480fc83f707ec492877883f705a43f341f791fa1d020b3c8fd0f5d01ae0b88276804300844c9806a8127059c478406b81261efc161809300d61e3413f87710eaa00b4305813d05e2053c026843f088e1514388405f83ee017c06d86e2827b09fc50988d0815702c40554121823e0c4a072c1fb056102ae05b801681270b0c049802102d202ac02187d1023e10b4214808d0eb102ae010802d012606243058043083e09b40314093804202ac32681690fa2010c20f84290c321814301811f011a256a021c169091a116c248817100f61f44178811f0bf6187c2c78043042613c435f867d01ca00f404940e5823e19b4090835906e603941908226815702ac09e826d00410b1e1e6830f10a6038a136c16905e2047c20f8547084210a40f2858b0bf6188430f845f042620f445080e30152028c1e6826d0b161814301895a84db07743c7815709a104f601080ab027a07942c5807b02d212440b887d1023e04841b982c7079d04f6010816901560e7c0b8811f03ca162c18982f08157162c010816901560bc43e8813d0ed20b8420f826d08a6117c22d876f065222843af830701c207743b980bb0b8e220408a877486531dac2c583138bf61a9c41e42e18fa21dac2c58171092201ec0908373079e16d426885470ee504f6010816901561f44178858b005a0cbc201813d083e09b4229845f08b61dbc178876b0ebe17ec0ee82e10c3e171c10983ed107a02ec45080e084db10a420f86230c42084c2f685f70d520dd44408772827b1dac09e416f8a1e2312090c3a70dba1b6c35b866b0bee1a62055c02102d2271408282f1045e08d40558429024209b422f866102de162c07ec61f02d2271422f86710d0e197433e866d08b61f4412487050a5e018407e894f04c2031c33980dc860f0dd42a086050a92152c36c426d938a162c24783a70db6271c3354121804202ac0908483007a145c37983cd067502ae0b482f1046a08bc3e889c50b1605c424684910cba19ac336845b0d7e1b6c2fd80ab074e0c841ac8373044e039430f42278a060f5c1e786730b6a23b2055c16905e217ec30f803d02d208d4117865d0cfa116c049c3970a5e0184505406b8f4e00840b487d10f4201ac3d6831705860236178823b012501ae3d3802100d605a404682c30ec21e7c29387a7044e107c4de87a911021eac05587a50efa17ec0ee861f0b8a224a113c7a70fa21e8409ec1710bf609da046c7a70f4202344de87a90612142c26788c9096612c405480a312e502360d089be80d71e9c01081e502d2009638a88d305860bc2010c021004900a644a8724804b00b419440218586008405081e5005a1ce4035873f0e5200942168723052e151c39d89670e62220439e80ab0a3e1cdc2f3832700520a52012c0a10e7e0f442da85470e7614342664021805a01ac39f87290586079401687390e6603dc113873b0a1a0c1c20f842d0e46023439888810e7a02ac28f8737064e09b40128021024a049c1d7813d03150236184808d099e16bc3104307805a089c39d850d03ca1ce407b88c50e62220439e80ab0a3e1cdc193830704db0a542f3802904da1c02183c1c50e4d089e016837c80d7162c01687390c9a0b0c035841f0fc901ae03d806b133a0f441eb85b10772187c49e83130e6e157c39e830d060e1cec1138731097a1c94291894080d701ec0b880a1070e1cec2828903133e0f3c186806b08ae092427e833e870f1ca4194837d83ca03dc0e387268653225c392422782e2144c11b81f111f20bb42cc82170ac6089c19443618ab2254a1adc6530cc50c4e30f83130c410d162b786d2867f08cc47c4335861a0f5a18bc42907321242049c3c705e2) (ReplayFast.packedGroup 6 0xc02a802501a6264c30582c305de09dc3a340258c16034c161899305de053c03184450a9e1d6200bc2b30baa000c02a80170eb20ad43ad8641032d005e17085d50006015417180d3004a111407e8793011202842ba8129022e071400b81010e39045e08b80f6825315d43468125002e082c07f408980aa175400182e1004a03f43c98089022f09fc3e240fd888a19040e18618811317540018025088a182c0698063029e03742408055025203142a788010586024c165862105e208bc371402585c21754012809f056a022407e87ed02020e5a07ec117056a03f4170411781120ad417082e301a61de408b892f0633044c07b411781120b8417180d3022e03da044c2e101120ad407e40898baa0ad438f809f004a0b8400182e301a61de418c81b9011224bc0b987bb048a0804106811901ed0c662ea82b5013e0094170800305c6034c0b180f704160494044c43d072d011e0238088821b0434183c15709950b8615985d5000601544b1810982121eb215cc2b90f5d0a762a5809e847b0a3415a8778828f051c016805500ca151c18387ac82db0a343d64147805a0c544a38147058605b20a3c33b09020b0c0a3416d8bde05b42f785d5065105b62ea89ca828f17bc02a8947028d00b602a80650e7e00b42a38898805b015439f89090e660cec240874106320b0c01641478baa05b2084c641021104a614e8776811b1eac19387a480cb0b0c032833b011a0154094410d884a1a5a046c10d023e120404687c6821b251c3e34065847a019414087a880cb08f417082c306760e3c0328281050e1d82032c64100ca0a04084c749088a255a032c0550502019408f879f0612042427c82b30612143417781470d7e0434192833703da0f22086c309118e042c46a410985da0bc4084810d07ad0196159864105de053c442843b00c90e3e02a823d05021eb211ec2e100aa247a0b6c61f05da0bbc109807713a208f4347816c811b0ad4016c5ef0baa0154046802c86eb00340038700867717540014319928e1d0216ec1bf0529097e00b81b90f250766229896e8263264406f40f5895a235a072c4b509bd017e28084f70fe50156161805f0262182c02a80d30b161e842fd85d5000624f424087ab1376187c310833f1326157c3a48319088a039407a81550042198433986ef0f3217a40ec885d0f5202541dc837481eb162c02a80d30262182c02f82c30baa000c4c98749088a03940f285fb0c3e158c2af833f0c4226ec49e87ab05e2163c2c6877d0aaa1ea401c879f0f32114c2f481d907260e3a072c8d31202018a048c13301221fc202fc5d50262017c19d82c30632028400183d5045a186c171827f05ba0b0c3a5877f088a17ec41d81bf01fe15d430f87c304ea1c1c2af825f0d1a00244a280f501c90f5605082c304fe0bc40a7877f0e9606fc07f8575088a049c029870680bf0cec2ea80550006017c098860b01a60b8c3b58745088a0b0c2fd89bb00c60cfc18c861f0c42053c05080a30152158c17880f70b1a06b43af81c70ee6134c1e4801f12060c3423189f68677264c02a431980aa175419f811f00061204098860b0631017e098805501a608dc02f85d500060b0c178814f06761114497433b80aa08dc178815d0e95017e2ea826500aa08dc098860b01a6000c24082c30fce053c0ae815502ca047c176892f088a1ed402f85fb0eae0cec05088da87270c9c1fa87ea813b1144070803d007625a2022c09d00890e0e0058015061504c62c585d5004901562ea8055070603bc0984055870601543b1413187061caa02ac2370726000c24082c30a2617ec31089bb05e204c402a439387060b0c39582b305da08dc077876280d70c34035438787aa1df21c1c383050e0e1a1c7c85d0f521e941c78787095a0e4a1eac50513b90e1e1c182c3070e0bc414087610a26000c1ea85fb07060e1c24089bb13a2015602a859887ab0e0c143838305660b0c17683878b160a0446943838006162c1618025070e1c8c222860b07061c941e3c063046e24021c3c2b3058608941c3438587720f1a09ec38502790f2628589308677175419d43c78b561022049c5ef012506d64e281b480ab0e1402a40598bb601621d7c3811171010e2ef804282cf17ac0b3439f8bc611221cdc5e109810e5e2a787e88673099419c438b8a261c921c3c725070709fc394437d8a2607d218cc0930c42279419d4025804a1ebc18c87c686eb0eec233431984fe0c621acc15d014e0372016c5ef0c3e000c240802d05da084c3a7402d8bde242c30f82ed05de1194016434593ca101c430433f82ca1db2049c5f70bf2024a19dc61f0c4215ac37140938b62024a194c0030902023218cc025105a0c6416183290ad6209a194c779100a0b0c02f8823046e0bc40b2815502ba034c3d7800309020b8c3ca81c70bf603dc31080a10dc5017e289823705e205940aa815d000612042fd861f0c4215ac371805f004206bc3394319804a0c62046c08d0c410c663a083158f5e0c4e14087c6860f0a043e242e1804a1d0414087ae85930a0439f42978632155c2a1800a8043055401040398612233c19d84cb0d4600e425980a3000909de222891c83f7004c00586c8838714f44e441978f6a15640e181970c31070e30186050d6106de2ac8976832f15140cac43b0d6105e60aa838282e3064451741638eb6))))) (q (q (q (ReplayFast.packedGroup 6 0xc08882bd110e03fc2f2826512560f2409b8801103605a4179821101ae249c46680e108a601d4319827f0cda157c3bb867303d602740f784b709c1035e0018111110e1794132892b0792176440d816910020ee417180d3017609ec13f81cb0eee07dc32c81e10f2619840c780ab01ee236c0d68821122607cc04a80d7097503fe105863701fe0ee44a687be81ff082c10f85ad026e18dc17180d30f721efc0b48a2310161dfc11682110ec619b40df80ff001209d411d80a1017e2332004c33904e2002211dc0ff01aa09d438380a1031e038c439801b0ca908d62ac819c843f18d43e2420b857a082c036c003110e0ee43df81690df6237c246874b08a601b431742138006221c15e862d0c56114c00188870f7e01b442f874a8417000c3218003110e1d2c05386fb11b907e644d87f4833f114c23e848d028624ea0cec36f070501b630c8537129500c601880698022069c2e88415078900d601583b910820af43d785d9018a179401a813700d20d64493819d02d201b20cec5ad108220140b1c84100060afc33686610dc619cc3778261076a17fc20585bb033a0aba034c265017609ec11381cb046e202c289825c806b0cdc420882d018a176438f83b9057a00d43ad806911be2072034c2650bca0f6408b893300d218b431586cb08a615e41ef80bb04f609fc0fc4035908220b406282650bca17641ec82bd01a6011c40e83ff02d20bcc0b1892708a20384229831d006a18b4319859f0b4215e41a98829063e1fda0b1c21102d2041413285d9108220141dc82bd017609ec11381cb0cb207dc3ca81e1031e09840b1827511b606b44118095054a067a023c82d0bca1c7c1ec8117126601a4033817f076218b431586cb08a615dc2bc836b088601443b38401008e249c05d827b03f300c40d380110861031642087c680570af411a802b0f4a1ef4062881304161d4c0ae81f8841703144098003022220340b481f9901609fc3b741118c6e190a062c265000624ac2f28887079100ae0018235110e0b0415f82bd111e00ac3d087a702d2031440587350cc21df41c386ef01d210844b8855508d21ea426e82c7033103a646c848d10aa11a43f881111339031615e8003110e223c3d381690bc61eb431a820a80570af40018887111e178c16082bf1082034c062802b04ca24ac074814f02d20ba44bc87fb004209fc3b880630a26107c42a878d00ee206410a8655034706bc0c889b301b604061dd83d080ef071c46d80ff04da01da074c2bd00560994001892b110e223c420880b04fe1dac155810101d21d12080c80b0ed6178c00188870202107c223843f11b20e0c29682f30476215418b848d0fe20d14088c0e10152214a080c80b0bc6000c44382e301a6018c08082f30ebe08ec2ac85550a8a0e0c3b98477077e107400f83188203178c27d85050eea1dcc2a98541097a0f2c1c1402b8006221c44787bf0f7200ac3a580e9814e05a447080dd0476024413b402b911e03a42e685cf067209bc13881010b16178c06986d5106e25dc23b841d10b621bc1f9840306820d0c19e84d70056014c2ae40e981d2040641b894a81d3041444787bf02d2202c3b1858b0bc6034c36a883712ee11dc1cf83bf07961074080885b01d221bc1f98275080613a41a08343020e161c0d3821f03f1031615e8003110e03140b48178818b0af415f83a904fe0994001892b110e223c42082e301a6068c0c48063083e0ea413f8003110e084c31a88010eb21ddc05380c5022202441ac4213911e178c44d892d0895068e13285e30792084c1ea836d087e11dc1df83cb00c61074089810104ea13540d1855d01aa0c2a1eac71d0f250f2631a854d0d0618ac49685770707004c1c14179911e178c372817910350ea60018887111e178c3e287bf0c6a05a41c9c9190c5908d642080d30f5e1f1c11a86090c0e0dac19b827f0ef2202c0a7815d02d2018c1c7c75b0677110c40e433790820b864168609072e1e52110c22104f508d642087af05c205a403682e102d2120442087c705c6034c13f82f3046a06242268062846b21043bc882d0f8e099440a880505820afc15e82350cda1e54194808b01621fc446d88230a1a03740ff867286531fb413280d504ea1c3c05088b10bc609ec0d383cb072d0b8615e8841102a178c40e84710c66157c44689330f8e01b417482cb84fe1de4161c5130b2501b6405822680130024029806900da062c3c442ab90161dc213bc42d0221084e2ac8792841718b4229896f12ad05e6316862b113611dc2bb8710825f04bc50b4137826e04ec493402f8c7611c4317820b0af200bc0bc420b8752110c31784a70afa1eea0e1c7bb088621320bcc4710b7a171c4458890826309fc3bd412b84fe1dc2090c27f0eed047e13f8744822f18ec316862b08ea23aa023c247008d03ae2ec83e081ab02dc075408981aa0364289813080ef02dc1854025816e072413a4017825617c443084330c25000e08f80170baa0b0c177815502ba0bb403b8025022e000c24085fb0c3e1884109808902f2008405180a90cae1a1413089510555047e00b85d505860bbc0aa814f05da01dc012811700aa034c2f7890d0c3e107c109892f1079045e4e585ef100903f60ab84ce804b005c2ea802505860bb402a81e505de01dc0aa81208113047c2ea80930dc61882012c0170baa) (ReplayFast.packedGroup 6 0x26c48d40cb8bb204dc00181110772221c17382e5057a1fec065829f05320afc2dd87bf04fe17940a4877103ee069401d803d0cda198437c85930a5e11ac25784b70ce62752065c2bd0dca206c30c81eb087e17940fc40ab814207dc466805783fe0782000c001057a00d43d2802b05ca1df42a78056811718d434181d90c5901a62af893480af1eb41c38179143d0006015800100ae09940124057857a00ac01a800100d2000c4208057110e1794044863505c6034c0c482e705ca09fc15980630eaa1d6420f8149091a114c07f4069800200ac012c2b30e95000600182bd005600d402b888705ce0b9417180d3020a0afc16080010b86099c13482650672041c3bf87bd0e16071407b83a90012162c120824d012a01bc23d80fe8003000c44382bd0002179449583c9004a1fe440688130f16156413f80d50ede05240fb88a50cda01a413a857511b606b437e880f03e2022c4d981cb0caa101413d81cf033a026c1a7881080d3204c18b87f90bca028405880dd133a0c2c05d886104f6156c296806903b6161c31940258006000449585e5110e09fc05581490d82058c18b88a50cda03a4012855901aa032c13a8575035a04f418540cb8bca028405880dd133a0c2c05d86b704f614b40d383cb033900962f2827f0292069401e86c10cda062c13a81ad03e2072c13d80bb01960374339818f061600940ff878e831707dc3368317014202dc05880dd133a0c2c05d86b7031e156c4ea8791095e175c2b0820281d31b0433086ef110e1d7c074855912e214b40ce81798b26157c1cf4163910e17943c685590b26157c1cf85450339052628984388157221c13f85e512560f240bc88010eee1e4c06a80c503ee069401d803d0cd6198436d86ef015609d40d6825f027b07c406588fe8157028405580dd133a063c16880d788d2274c4d240c58a1a25aa000c003110e0b8c069877f0f7a1c2c3df85e307921f1404a88a5000201c616e827480031ee433086ef01a6028406e87f1052a00040f28070812b1554419407181c62674429846909b9015e4438637111e190c102403580560b9c1728841057a0b8c3d7803507b201c42e485bd0bda1824303809f06d60acc3ad8057044e031440e813d012a20b4327851301ae18ba04ac2e71082089c0fb83b9053217642dd87c705820afc40282e5057a02140d2803b0a92208c04a84af03c2027209ec45308fa12340a48143083e048a062c8410c12181c1b587c706e20b0415f85bd0b920af4240813d05c101c601a88410f5e00ac42085d9077201c440e83d905ce0af417180d3018a1794132829f053216ec11384ad0ba2020431686330c9e15e414e8829095e208a040c415033d01c642080751082176409b83b9100a0b9c17282bd0006034c06285e504ca011c14f8299057e16ec1138513034a00ec33086f90b26157c297863308d6114c26d80ea806b21043d7880500560b9c17282bd00060b8c06988150bc600d42e486090c0e027c1b582b3057e0b041b8875b0f8e015c113827f02c6207404080710c9e162c04281a5007a00ec33586610db61bbc1d387e2810b143414e882281032104113860905ca157c04082c3105902061cb809e80e320741b885e3100a18bc229847b091a123c20f8421072a018c0c58081010a01c42a88861105a155c1bf84dd0a26164c41187f70a5e0f9411088e282c71724303860906d60dc42f18481005e20b409ec513034a04f42cc4035908200ac01a807585661d6a01ac841102a1ebc01580350bc60b9c1728841057a0b8c062827f0ef201d42c585130c9e11c407fc63301af157c2c9407584ca178c416809f00ea15e42bb829d065200441e084c50ba101d61cf8396806b21043d7802b057a210440a85e30c56157c17382e5006a0b2c0624035857a210440a85e30c56157c316847b08ee114c446881d100a1c7c41685790afa15dc414806f06d6175c0388371091a123c21080c504ca09fc3bc8503034a00f41d386df0dba1afc35b832101c900ae001802b077200d403a87a10bb2035c3d38169026e0bcc10880ff0c6a1eb42d683170cda1df41c3816308aa183c0ccc5fd0f4215543d484b1012a26cc0cc80611285058e10881370bb20ee4075848d091e13740da842112d217f425a85bb054614d207fc7990bca221c15e839281af00ac01a80750f3217943d08003110e0af431b86cb0c5a18ac22981110e9203fc06b87ac81ff17641dc80a7009605742d680eb10ae084407188730662006c405885281af15dc2a6895480eb0ee415e80ff00ea00c406b8979101609fc15588df0e89035e13280030bca221c31b808880631794001888707b20af406b81630c5a18ac22981ef04b615f41c8826504f609fc01841ef9036217c3ac4163877218d437288df0eb102263158619125a022206bc003110e17941328637057a1b2c31580899136035a03ac0ff04ca0af4001892b0bca176444383b905c6034c0828111079204dc03a85ad0112249c0b1816914460c5c466880b0422183c05080a3015217f413f80f70f3a025415441638712058a044c5ad026e099415e82e301a609fc04481691446271418b880b0ebe084433681ef014203dc46d81ad0ee614144cf81f38c1e06d20f7c0e310e6006c42988c70aaa1dca044c7710556234404441eb8c56186444d843f01af14dc0ce40758bb2)) (q (ReplayFast.packedGroup 6 0x4440048265110e000417180d300ae009440081210f26079406280470142028c05480f711b60bc44f381ad104208bc0458903034201b42468491079e038409c837311cd0026004879880cf153c3d64045820a0422004c003006a044400481690f7d00260228001006a000c088877f05e208b43f382e301a6019c03a826900121d8a03ac58b0efe271400082f104660cfc3f382e301a6035403880a10162037407180950e0e063c2aa87c110fa1a8c18782c480cf000c01a81110f7d0116022803480af1b943688618808b1f143ff8682804b1a0c21f8024806b004400080d3006a18243038963013e01141b582b30eb6089c02b814f02d20cec0264057844e1824303836b0fce15444164035802200d415a8074806b0114402801112c60204132809f000200d440e816904fe1de43f3882d010a0bc44f381f7045e011c05080a311b6208c03680e100ae019a036c0a303da240c036808b091a12441e7845906e6055c266408b885210841e680fc80db19b40ff865480cf022c2148421079a0c1a023c16900020bc411781f713ce230406e80470772176443980c103c2274c33586610d7a12ec2d9404782d20374460800105e208bc0fb89e70fce000c048804713be03ec4f28429091e0e9c36f86dd0cae281c0da4047933a230403686710cd60ef437586db01ad00d6022801112c6020413285e5013e041400080d3090202743bc80350fce144c11b814f02aa0594026841f088610f41b5852d008e237446a80a101b6236c0fa8823061a0c2434440478a2600043f3816502aa08dc402881508e2011c06d819103ea19cc33682170b25011e42a880507a20f5c47883b70b7216ac2da83bb13f2011c45b87f707ea0fa418e83271052138c0e881cf0d49011e06c819105a100d638f882d006a019c0bf8046813b00444b1827f0101022e07d87f081031f1c022c2b5002100c6123824f001a001c00786ce804b1c744ad853d0f25005e20f86ac8023000c01287b1004a000c00b8831000200443bd8225004a000c0188081103e229c0ae8044802f0094001800101161dec40480168117009400187b1002309fc012801080a3029c35940358bca18c408b4025804a0574040402b88520cd2012c03500a200d43a48025005502262f2844508de1b2c4ac82d90abe1eec4b68594806b00040448035011200ac000809d0156022c112884f025502ae04e802b0006221c00086190156089413f83ae8157186421f82650bca226c0ce853d07a90276000884f0f7d022e42786e480730e7428380388113000c01586370c860004044808b0eb2089408f408b800600ac31b8643110e14f404586370c31022e22081948113000c01586370c861d2a015c02b10861eba028c0310f4d00fe0d78654805f19cc4dc402b80020224420875b007e0994113802b102a000406982270e3e089441682ef029e1e5401782db0c62011e028892f087a1f2a017c26505c2011a015c00101a600fc238871f0bca08944168933005e0b6431887bb125e070c21e802b06d5005e17782ed0d160554117801680a30d8c22180510fdd00ae303802a8113210c3e3402f8bc62234365802f1071020600082ee807f213c40e403592f20bba018c001109d00ae3148577033a110c4eb4001806a0acc00080030f620004001875d006200fc01a85d9026e0b9c1dc88411062221c39082bd05c6034c015826504fe1dec15f829f053216ec3cb86170aaa24bc0ee88250f7612bc415809d0bd224e201ac001000600d43d8403f8002000c3d880350006000401f80031082000441880310c2e205c443872105c6034c015826504fe018c3cb81dd0a8a156406a849b093e0f9c0b383bf083a0da40898574806b00040018841106200c430b80d30f9209fc3bd891d006901b606e89610fe100c6000800300621ec2022c6430eb900c60018001108220c4443821d00060004018881f108220c40b4802b026200d64058785105d00c60008003108220c4321875d110e0acc0ae802b04fe186444d877b08760f9c405853d105d00ae000801180061f22000c02b00221c4c0088001000600d4443802b05ce0af409b80310f4e1df415f87990bca17643d083b901161eb418b8387114a19b40f9835d033100c601a802580060442008c02b00220994012801104ca170c01a800302221efc1098045043d004601a8001077200ac173884105c6034c008803100da12040c485d9026e271418b829f05320afc01285bb04fe018c0a4841f114a2374246866d0c1e12e4339406d85661d5431b8196806300c40124011805600d400083b905ce176409b80cb138a00442c5831700da17942f0829f05320afc2dd87c3106a12d445281f30cd901b601580350002000c15e88870022032c2ec813707720b9c1728045053e0a6415f85bb095a174403684150c66157c2c9827f029101b618b89c507b20f14058809b04ea09fc13d81ad0292072c0f888a50ebe19b42ac81f30a5a0672022c02b05ce00042ec83170b16271409b803507720b9414f8299057e16ec3bf8095114a19b44f581f28023032c2ec800302220ee417382e5057a0a7c14c85bb095a00442f2821f00d9004615f89c5000604441ec888710820af406980890116174410f8793008a09fc2ac8777018a0694040803b0c66004421f8555025202ac4104011833a0f142bf85830022) (q (ReplayFast.packedGroup 6 0x1cc10d41bb837a06ec3be416982d2074a00dc169003504360b4810c846705a4422409382d2024a117c1690fe1089e0b4835e82af05a40ab422182d20e120f0c16903c1080e0b48202843705a44e7421382d226ca0c7c16910c1059e0b4865a827f05a435b413d82d2198209bc1690ce1046e0b4866c823305a433540e982d21b4a060c1690cb900be1418798803f181430185530aaa1b6200bc3b902cd001605a821f01ce08843b280b1016e1c0c05a80a1000a086c3ee8017125d0016002802f003e011a017c119000a1d9405880b70e06099c0dc817302fe01bc1008803041a1f5c116813d027e04dc3ed80c10a1216fc2e280e9005e18cc0d3862a805f1f6c42c87de800b02c405b870304ce06e401787d3077e063c08d8119022600140fc817302fe107403785c50402030409e820c800b044c08d83bf008e0014302841d0a9e11dc109418f816202dc38180b5031e011c10dc26d0435063e0c787648437182c031418f83ee02d4497402f8eca02c405b870304ce06e405a80a1077200bc25f85550fba152c47981f7125e030608c817302fe01bc100821a805f05a405a872d07721d9405880b70e06063c05087d7005e011c1e981f7061e24bc0a7817302fe0374071806f0076083c0f040bf8832106c2e8402f880a1d9405880b70e06063c05a872d0142182c13680630a9e053c3ed81690a120ee446e80dd07a60ddc05f80c1061e00bc42280e3057600ec336422181ce050e13f87b281cf02d410f80b1016e000401687010e8621043a0860104da18642aa854f100e062c39d873f0a0a225c01687430e8210143008725052a018c11b85e5029e164c178855f057a0b041cf86330172050c073421f8e4e00043c0401188d205a437486e70d7e1adc190801082d31ee43d0827d050205a201ac4ff0069087624083fe842b12042254213890219320f1c48103c500de25480368423129c01b420b894a00da102c4ab006d060e0c18036830f061c01b417382e600da0bac175006d05de0bb803683f311b401b41f7887a00da0fac43b006d06160c2803683e7127c01b41ef87ee00da0f5c3f5006d077e1fd803683bb0ec401b41d9894200da0ebc3ad006d07561d58036839b125c01b41c3892600da0dac473006d069e24d8036834b11d401b41a388de00da0d0c471006d067e24a8036833b110c01b4199888200da0cbc63b006d05ee0bd803682ff05fc01b4195888a00da0c9c647006d064624e8036831718dc01b41898c7e00da0c0c181006d05e6322803682df08dc2cb41698e6600043e74163886e184a01bc0370faa1ae43d3403782c600dc3df416785e20d941764165812e18a20b1c0010e71057607480d104d61742003c0070ff9055600382fc8293001c1814147800e0da20a0c007060104fe0038140827b001c1224137800e0eca037c00700dd04d617c874a8267117c4e8848c8263107c47d412b89b225f2033c85d00cd04a61cd806681cf039c0334115822a019a090c70d00cd047e43c8066822f077c033411183ae019a084c1d500cd041e1938066820315ec03340fd8b0a019a078c57f00cd03a6261806681cb178403340db8bce019a06cc52100cd035e28e806681a317a403340cb8a36019a062c51f00cd02f626c8586815713b4033409f89de019a04ec4eb00cd025e2bc8066812b139c0334091897a019a045c4d90659022626c8528810b1364195408189b214aa007c425020100361bd838c800f1c24385800f000e0034140837504fa0004381407b8002051a03bc097008101d61d182390b31019e3d580670f8501b620f890480cf09f43ec828100021cf202bc3df07ba02fc0784047920e1f72022c2810f65010620b88bc8073007c3c040358ad20744272402586121f3200fc54506c1006e28781b102de259c051808a8023158407240098a0a134a002c07b0c31000e09f80d08003000c00287b10006001400882b510620acc3ae8001110e0b8c3cb81dd0ab21e8a000c003000a004415a8831110e0874159875d0002034c2408445114e002413f83c70ef5002600187c9000b00440028713002200143da80350a9e00244bc801100020acc3ac87e7023e1d2a004c6370566065a002c0350022002400f800502d21e9c175877d0c6e15640228545070e1c240448954800b007c3be8003006a009408887a70aaa1ea4000838705e208cc19f87e70ab200e418b87a10a8a2554202801b014602a40ab84cb099a0f34002848d092209840c9858f008e03ec09a80e1056201042fe835a808f245c2fe88608037037407186a30036010442986650cd202f432a89b3097609840c985b6804b00d400f802180ce1df200fc0090bca000c01a88870c16004400082e301a60994088801f029e05940b482eb0256015c13f87190ff6144c026841f088e10fc3c6871100ee14b440c8021004a02840e6402587a20f5c03583bb0c920a9a010c85500220bac10a81690ff605940aa802103461e0a00fc003006a0444004826500020b8c01287e70256011c13f814905e20cfc119801f01c601b42dc826304c215541e9877300360c240178290803f0c5c3b580d30142028c05480f711b606b43b9808b091a007c266845902ad01b63b5800101ba038c4ce85550ee600e4351801b0082214c3328669026602f432a89b30976064c158404784fe1d7a012c003006a) (ReplayFast.packedGroup 6 0x2dc0588702820b041410a411d823a0b0a091c1230585049609282c282e705cc161417f82fe0b0a0cac195058506760ce82c283af07dc161404f809e0b0a029c053058502ce05982c2816f02dc161411382260b0a0bec17d058502c605882c2816b02d416141cf888e0b0a0e5c633048107163148240837718b412041b58c5609020d2c62f0481068e0d282408313062412040f181e209020c5c4790481060e16b824082d70b54120416985b209020b3c477048103f607e824082b30b4c12041378afa090204bc097048104a631c824081cb039412041218c12090208cc607048103fe2f1824081e7179412040e98b6a088206fc1e501bd018e2198062819b1444477405983be0162064c5db039d02e60dd81da815b012c10c408f8122071203fc1df03ad00760fa801c801b01fc006408d8c32226c11a82e280f308bc16140698346090202dc5eb019a06d41f640558316090200ec17905410066000872910f623f43d7805b00d2012c16e88d30f5e1d84159808f137e122c1ce807900aa09044f080ff047a00040ff8593003a15a42b28217011a006407480c90cc90076245839d00f21234056800102d6046433b8663003a02e2064c67700390236072879f01fe1ca435f86670646006407581cb0f4a02343cc80c9024204a442485cf02cd023e056876101fe0004210824f0f5203cc04787e681e70afc173848f09ba0e8c08c866303fe02e605c8169003101a647e87af0ec203fc079806881ff143428989ac80d31d8447e87af05de01a415e895f0fcd02b60ac82c105e101a602a82410f5e08f43cc84530bca03fa02dc76111fa1ebc11e80010306016c32c89f500960b74469880b0a26089447082bd0f321794047806908a6121c167408f89121662034c7990bca144c08c8663026e19e40348019003a093c3d481ff017205a200ec3bb0bfe26741e7840d003a023c05642ef80960b72165c1ad03da0b2a176c27f0599065e0cb8240834306841204133884204ca093c127058507e60f581f9006d0bae21f82c285d30ac43ee40998f7a01443954003800602641e1841c85cb0654161841f0cea089a07cc0a701f10b8e0fa895485c319d416fc1f5033224fa16ec2190f590b6e49487dc859b1ecc02a87c48597211c071425580021d920d4c25503521d9212ac0010e4905960b282408403289c0fa803882f705ec16141db83b6080412a42418f62090445d418183020b0a147c2e3051e21943b042c58baa26ea161c2c30e9a000439182c50e910b262fe871684db182c30c81f5046a09b2163c455141903b6076834c858b0a043a542c38a621d2201ac4f70bae00d444e42bb827211a215ac1ad0b8609d2158c0010e810abe0b68776854b0054152410d8a1a0432155c2810e0d0aa63d982a780021caa152c0130016087e0008700800b0174002874c836f06dc10f407180e2087a14bc297043d0a8e1cb821e853f201c10f4207840e087a003c007043d0a762ba821e8413082410f42018402087a121c243043d0a662a1821e80a7014c10f425d8aae087a0dcc53f043d03d60dc821e815f09a4057802701ea09d210cc7c50592000424c87da821b0c2408641bf837e087a0b6c21902d9013e027821e82db05b439f80010fb5086614187c4841b083410f41338776115c2fc83570baa18742b5872f026608644ce825d0d3a01e406086af003a023c2d98656852317dc2d3425f843e001c17d42519006087a0f8c0a702b60f444e98427031d04f609e86e083a3236c10f409b805217ac04d873681cf034401440d58426046a014c02903a1026e22d85fb134500a6394822704fe1c94025873f046e19bc1138723005a1d0c01482bd04fe1c94025873f046e0e2c132860105c6087c07380d511b603dc2ba873b035a1c040f881cb04f6026c0de4227844e062c0bc8743049300b439642278fca089c11ac545043d089e0fa819912c9080e2a8821e83a31cb40e4c27d0e5107160e480cb1165059e11a821e827f071410f4063861a243c350402980c61bd43a08029044a247a031c13f029e1c8c15a8741043e1cac13f80630a8a0b7a09fc2ef05e20ad43a0821f0a9e1cfc11b80288187156410f405983aa059a025c54f043d00d627f8567073a0e8c1cc825f006a0164311861d03a216bc2d885f7044e137c09f804b04a100d627f8567073a0e8c1cc845b08be080c25a8249018600d20e3c1c7043d09de00a800b00260bfa138c0010e7509be2a5821e84db09b40cc838e84db0dac0ca86b080971174025416782ea00da007c00f02ce280210cc21900f2046a0e7c4b7039e1a4a0abc0a90146055a135c30902590986000872884a7094c10f424b8496087a12fc457066505ae0ac816b0235097621083ce84b70f3c1de83bb046508be0b9822e849f155410f424d8742166205cc4fb0171006600c837c80cb0004032421f843e1dfa123c1d503be00da10fc21f04fa1df210fc77d0502087a122c1e70b2501a61ce82cd00d2122a0c1c07b0f6105d60c1817500dd08f60008887003e01920ebc18303ae00da03cc48d00f2122a06fc547047901ce06e807301bd059e0b386ea8483000445a423b8a0a1a8a117c17f00dd05960d181648437078411741bd899a220425681bc82ef05dc0c3806e83a70adc43b4031806216920dec26501a217420b2c0e502c906de2a281b680e7)))) (q (q (ReplayFast.packedGroup 6 0x1d8a02fc0f1026200540c4805f042e0464090827d0f5a080c4aa4131802a0624078805f02b2068c003813080bf00540c4805f029606940a9817705f6094c3e24153826e1f120a5c06902961f1202fc015031205340c387c503ba017c034814b840606e44bb40ab815604c602e80ee8157062405540f181e20174050850d002a062405580ee81e303c40698015029a061c036410b850a1f1a078c01501d6072439540ef83020bea075c015019f0a2c062c2850f3102f6072811901e206d2036c06d125d02ae11680070b26068c0fb40a582ee0bea01bc1190179005600a8037014a0a9c13f8260814b0a1c07740558a0a08ec0ab84ca806f0054018c1430f35005600a80cf002a052a00bc0c5015500560b98031000200540bf816a802b00dc0b98031002a01540bf8312802b00dc0b98031026200540568312802b08dc00a80ff03420acc189888711d206ea00ac237014214341598313110e030c30c8235083e07d416f8013002a002c46a88dd002e0c3c05282f302c2054c0ff82ad0d7500de0b98031006e01543d780550572058a01bc0a102e600c407580ff034207bc0bf87af110e0bbc10381bb045205d401b40eb82e60284018817f02161ebc3d2888700960bbc4698017057a1e6407981b50376157c229816f01d60e5418e82b31016053c0ef804b040a06641718043011203c2085c7a50216043e16e804b0f5d042e1dc879f061223dc46a810f0216202a0bfc43710e105ce0b4813180ba00c60188131019f095439240318262033c018416b844e1d02067c001044e2104174406f816e087a018c16b02621f740c68197006224bc0b9817f00de04dc0dc8203044a048406782a883271764286888103fe015a0c6c13101421f6c3cd872d001206b40c2c00501ed05f6286855f01fa164c2eb81e709e900262868905084a107c0ff8063036200244cf8213079a08cc497814f02e605fc07189df00de00ec107811a826304c418a816b910e01541364037834200dc10383950abe05ba0b4c7dd00aa08020b2c851024d052e43f876082632104096c0450f3503b60c58417000e03e40a682fa81b305340dd40a181421ea2066c069042d0286050853280bf017c108407380e6274406e40b382fa01ba050c27105021f0204cc15901e606d204bc1a1037501fe29d820c80e300f4066405980a602cc093404386f2008a018c03100be0a8a018c031083e012c0e1804303260b6a021c031083e24a402180310386103c02587dd00b20614123405f90d200c202cc031083e24a420f804b00b1010e018841f0096010c494805984de08ba021c031083e012c11e804312521d02021c1d503ae00c420f80a7008603640e9892900961de40ea832f09e603142928823042a22040fc81b1035e053c07183d103d20962021c031083e24a4025818d0f5d00b6000802c8063012c0cb8031008604dc02f840f03ae01640388241056101c60cb8043026e00c402f840f00b2075c0c681d50f36025c0fc841f0f4a19d4394405f8086063429b838112a9010e0cb838100be081c2e381210232010a02fc031032e107c02f840f0822075c0b281a5038a086404585c3025a01fc04c88d511ba0c14050807103aa077c07680368133017c0eb807f083e012c3cd82b90c261eba03fc03100be10440cb840f034a086406c8099029a01fc149412d883e04b43e980990f4904b602588711029017e0dc805e819f03cc0b481b4812f05dc0b581fc80bf012c01881970702017c2d1809712aa02640fe82fa812f0e041b5813112a5017e00a80130016055413b81d50b4a0d2c12981df0449010e0098277034203fc1f483f303de06940a5822502b2033a018c26f0062010c0c687a880870e0401882210fe6065c103880f00be010c22982190f81017e0cb838102ca06e43784031832e0e0409684f300be142c49b8097033e00c43b4412d837204b41c0826b04e607ec20782190f6d09ce096818d0f3d09ae090811903f504b6184841f025908be3fb88230a1609aa103c1a101fe07120fec193039a08bc0bb409985ea0bdc0fe8183029a05ac145819303aa107c02580990e820a8c0eb81f90cea205204cc19303aa0a2c13e8381009606e410381d703f20262103c44f002a004c0278207020609cc08e41fd83aa064c20f81fd03f224a4151425781ca06d20e9c2530b4906360c6827d0a6e0e044bb81d703a60634145827d083e095c39541d3831a09f402587c6831b012c0e98281031a1f1a0e1c26f00c906360e982810a6e0e040c681d712ed06360e9859b050216741c0841f0096113c20782b7031a04dc0ba803704de070a12bc0a70d59090620f8870847b092400082da83a7012c29b8381083e08940eb823d03a61f7211ec8710561070e02581df0386025c3db84f90f81070e03282da829b060c0b5806e81b3149c0ea819304ad00c606c80e5038a06d40e1814d006108660cb8218845f04dc0d24225854a254a110c12102321bc210cc0f30389085e0798159037507f6145841f009607f44948215014e1d020fec381083e012c0eb81b903f9085649488dd102907f6494836a833f03942e28121023209dc04e40238696008c1a941918fb6012c3ee40f9809e048a06ac9bb014e03e40ad89e901a9036e069841f032a06440cf82e5014e1f4c1e880db020e07f20fbc55f034903a606480e883b7) (q (ReplayFast.packedGroup 6 0xa00bc4bf000500560c481210199004613780028013048408c8954800b131c001c01100ca002400280030fb9002600480038096000c16e40098012001403e400980121e6405680038022000c00a801700ca1d9413f879a802f005413e80030ec20a0c00ac0110b160b343cc828900061d8a004c0050f8d000e00885d50142000c2828009006a04cc0d889bb138e005c00a83bd0146098c03a82c90056063a00bc69b023600ec11c8170802b00fc10940098012004403280150066092200ac0090006001400880150e82026c0734015850a002600880650f66015c395400580062494008400380620044032879b000600c400880650089000e00880150bf6000c0028851125d0016018801100ca1ecc00482dd0006028400a850d049217540f2879b000a009403185fb0362053c03c820f00321f3449481ff0036005c25784cb00c20f3432b89e901c600ec060401781a2045c0808016803712b44f784cc8033043405188c08013004403280310142005428682490baa000c03185fb0362009400482c500da06bc482814f084a01541e684c913d2010c07180610076086a001c0310022019405080150a1a09240f281b1004a06443ee82c5032a1ecc3cd804d04ca08040a78079034e07cc0ec805b009200e430a831b03fe0084068811700321f341a68355020e025400185d1004e09ec0a080f50445006601e801b115203840f0801880b704fc05b8274806300c40088015004a0604494841f019e24ba02bc28b0f3100c60188025021605e40ca80c30516228a018c031002a00940c0804d032a01f2018c025030200c2021c5d5012601ca018c015004a01340ca87c6805f09f4436402580ba0094017827d0f8e00740db402f80ba043c050802f02d60044053803107ae0c241e883b711e2237401287af0f3e1e940bc81eb0f3217ac02d863d000e047c05d8279122a0372018c10f00860cbc21a8427005e05ac05380a10022015c286815b036207fc01884fd0b22164c1d282310279015e0098024808700bc0b580a70142220c3cf402f804a0a2c0628025802201943cd8025002200bc2c58281059900be008806500ba0642012c01100ca1e6c008806500ba06442c5802505da1d92012c01104920284032805d03221f741008505014e06c4017841f07a20f5c0358025065e03a406d402f8022019402e802f032100c605385d502a204bc4ef8291046500be00882490142029c28281b10baa01340a780d5137627a407180dd035e07b4168899903e10086050850d0022159c44082450ba5006e11c824c802b006c010802f002a1d82017c28f0035008600d828300ed006e00880650eca1e6c00880650285006619287e10d8e19cc1154015851206a2008c015120e0042009c02f0ec10046008801311ca004400a8129110e186444d80190036057c20f8105014e2634202836701ba0aec09c86e90cfa2154063401b8252221c30c889b046a09f417589768033004413e886280271ebc009801b002a00444438129085a1e64014821708a60d9a009c7af002204a4443801303ca006c010829302b2085c02f8a2102520bac00c4021802602844438011025200842c58799013204ac0be8880803703140084013910e0044094802f00250066076818b0165004600d801100320984011c27f0551006600c8014803700c40084019851a0062008c01104aa00443b280150e4a21fc00c4013875e1862008c013014a0044000804b0fb50046009800100260054050850d0036057c21780a71186263421688df133a03743e687d306ce0edc2d580bb01f6114c008811480370294050801301a61e6c28688870f660994037801b0046185c443892f007222040b383bf035a10740898274804709944438039077e05740de81db0a29006e05080a5002600543d980d30f3609942c5821d0fa6006c04484f901161f34011841f039e010c46a81e301060d42011c0150b1624bc0618023010e078a00dc88700de034c00d814f0c2e24ba00dc3b90bb21e6c28681b1062e0b1c0ff8057046208e4165899f0036183c0c940578772164c2cc839d0746015c241845d10aa08fa037c61905d600e2014c0f30051004e07580a5002a012c16e82370cde0294078801301e60a04014401380260a52020c0b100dd004e07880a500960b7407580a1110e03fc02084af016a143400982b50999010605080a5110e03c402582dd01d603fc0728013816a0a7411b850d110e030c11a86170b26157c00980af028e014c0938125029e01043f382bd039503fe05a829d0c32226c17582350027002c00982aa81e303ac00c801481d704b439640a5814a03ac00a801911fa0a0417440eb808e0052052c015008e023647e87c680bf03f412b4015802a017c13e808c80bf017c00a8189110e029404b80eb044e186420f8195046a0b82055c1890346073412f408d80be221c00a81890119029602f8887002a06240c180eb044e007430c889b083e065405388dd046a0a7c13b82df0016004c07f81a1028206ca02fc01500be0a0c05287c6812f03fc04b40a5814a017c00a805d0312092c07740a5802a017c0ac807785121e62027c04f01f201dc093405f80be005403e87c700bf00540c4805f01560abc129813101e2069409b80a4826302ac1578069040606e44d340ab802a02840788505031202aa078c01502b2) (ReplayFast.packedGroup 5 0x7940408181002e00ac0eb892e8027017409a400f90da001a004c5f3001e04d40e0800c800f0314010805d0f3200242c58013002a001c00640098026005400480f302b200bc39487ad001a00143cf803d0312021412980ef006a01443d240358342025c05385c7129100be3b082830011004e0628012804300943d74013802600540178181125e0084031402f804a00d200ac025002900260048292801f00143db4009802205b2002c0250012001447240098f5e001602e8005050a015c002c039000a239413e802f002e01140c080670012107c14d860c801306240c0804f00ca08441a483470035001600287ae800f06240ac80ef0486001c0d18217006e0692002c03900260cbc00881810e521eb43cc892f083e067403185f50a5a1a8400280f302b2062400480ab0375001600688550a06268c49e80c9027600ec00780a90cbe001412d403b88c2237405482328073005448388e4802f009c2e6801700b6052200ac9070f5d00163628004801b009400680150502003400a827d05d200e40008899108500e6006827f006301140c24015802a1bdc3d74015802a0a14006401580c21ebc02e800d006205641418907002a062405e81810ec225540ce892e806300c401ac7af086e24a2018c02d0f3600c4006818105061ebc03387608067004416e4031924a1eba006c0250019006600f826c801b1f1c02e805f0f3200e4006828b016a0044022802700920ce4005c17b00a6016408e81d7033a040c005899500fd003602f8799007e00e414a805d0032004407280350066099c00681d7006100360c08189009e08440068123017e00c2019c18100da009c36b85f5016e014c0b2402784d202c402440198302062407280350032099c01880bf024201a40eb80f901b1006600c8033006a011400d80210086039402a815504ee048401340398f320a3402f8799007e00e421b803b006a06fc00d8305056e244201cc289007201e401d8035037e006c1bf80e50042089409081d7004e01340a380b7009501360df803504ce0424026403f8f8e017401f805f00d60044166406b8302015c3b1806790d224ba01fc79905121ecc15482cd007e01ea032c1810312082c027c1810312068c0278007029a03ba031c1d7033a2552030c2610f35017e01289070f8d00e607280fd022200e202ac035013e066c04e404d835602fc10481228097014c09340038172000a024c1d1000501160e380028087023c001403f81be000a00fc01f000500ee06b80028073019c00140358122000a019c0cb000500c6128800280570a5c0014025849e000a010c2990005006e26b8002800b0014188401984ba))) (q (ReplayFast.packedGroup 3 0x10420f892f04ca000c03c4015800a008c004401391fa00360028015001e05a402e8005002a003c0098011002e00343ee40178dda006200ac005004a011a009c011000a050a008c0050f35003e002802d004a0ba43cd8045030a0014016879b00220bb2006c005006100260028060800f1ecc002c00704fa001c1458009000e001400687b70e561f1c00f81290c3208d444d8977003a0bac461886c801b00143db872b001e005c006858b00290036006800503ca162c0408013000d005e00887c4802701141ce8071028a0c1400b801a8013002401287c68013001c145800f0026162c004801580ba00340038045000a) (q (ReplayFast.packedGroup 2 0x3c02282750066162c013800d000a000419c4005800a000c004808c800b000c004800680070094001400180020014005400f816a0002006c28d00010026140800080071ebc42080108003001400680010006003c17480290551000e0028013001a000430588990012011402e85f5002a03dc3088725052a) (ReplayFast.packedGroup 0 0x4a000c00080090f8d000602e80250006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480233 : (runProg 6 (evenMask 217) (s2480233,get4 s2480233 0) p2480233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h26 h27 h28 h29 h33 h42 h44 h58 h60 h64 h92 h93 h94 h106 h118 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480233 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4124,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1050,(R (R Z2273 u106 106) u124 124),(R u121 Z3132 121)⟩,⟨(R u71 Z365 71),(R u92 Z1423 92),Z2435,Z3430⟩,⟨Z632,(R u101 (R u65 Z1703 65) 101),(R u60 Z2655 60),Z3896⟩,⟨Z800,(R u118 (R u101 Z1939 101) 118),Z2845,(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4154,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1167 71),(R u42 Z2330 42),(R (R Z3234 u64 64) u191 191)⟩,⟨Z440,(R u29 Z1452 29),Z2481,Z3505⟩,⟨(R Z701 u94 94),(R (R Z1787 u3 3) u33 33),Z2680,Z3938⟩,⟨(R u65 Z840 65),Z2030,Z2893,(R Z4023 u26 26)⟩⟩,⟨⟨(R Z164 u3 3),Z1209,Z2369,Z3304⟩,⟨Z500,(R u29 Z1556 29),(R u121 Z2525 121),Z3635⟩,⟨(R u71 Z739 71),Z1852,(R u118 Z2784 118),Z3958⟩,⟨Z902,(R u121 Z2106 121),(R u121 Z2937 121),(R Z4044 u27 27)⟩⟩,⟨⟨(R u7 Z314 7),(R u57 (R u29 Z1253 29) 57),Z2394,Z3328⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1603 u93 93),(R Z2616 u179 179),Z3696⟩,⟨Z772,(R u101 Z1889 101),Z2807,(R Z3981 u26 26)⟩,⟨Z964,(R (R Z2194 u44 44) u171 171),(R u121 Z3036 121),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4130,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u118 Z1112 118),(R u37 Z2285 37),(R u121 Z3143 121)⟩,⟨Z386,(R u92 Z1431 92),Z2450,Z3449⟩,⟨Z664,(R u42 Z1726 42),Z2660,(R Z3904 u26 26)⟩,⟨Z807,(R u37 (R u7 Z1973 7) 37),Z2856,(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4160,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1175 71),(R u42 Z2340 42),Z3258⟩,⟨(R u42 Z455 42),(R (R u29 Z1469 29) u157 157),Z2486,Z3548⟩,⟨Z705,Z1813,(R Z2695 u124 124),(R Z3942 u26 26)⟩,⟨(R u65 Z856 65),Z2051,(R u57 Z2920 57),(R Z4028 u26 26)⟩⟩,⟨⟨Z188,Z1217,(R Z2376 u106 106),(R Z3312 u124 124)⟩,⟨Z529,(R u29 Z1568 29),Z2551,Z3645⟩,⟨(R u71 Z746 71),Z1861,(R u118 Z2791 118),(R Z3962 u26 26)⟩,⟨Z910,(R u42 Z2124 42),(R u121 Z2941 121),(R Z4049 u27 27)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1271 121),Z2406,Z3359⟩,⟨(R u92 Z582 92),Z1614,Z2632,Z3753⟩,⟨Z777,(R u101 Z1898 101),Z2813,Z3987⟩,⟨Z973,Z2217,(R u121 Z3040 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1137 7),(R u101 Z2310 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z398 1),(R (R u92 Z1442 92) u124 124),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3475⟩,⟨(R Z675 u142 142),(R Z1735 u33 33),(R u60 Z2664 60),Z3916⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1999 71) 101),(R (R (R Z2880 u54 54) u64 64) u184 184),(R Z4012 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4167,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1189,Z2345,Z3262⟩,⟨Z472,(R (R u29 Z1473 29) u157 157),(R u57 Z2493 57),Z3601⟩,⟨(R u7 Z714 7),Z1822,(R u37 Z2716 37),Z3948⟩,⟨Z880,Z2057,(R u57 Z2924 57),(R Z4033 u26 26)⟩⟩,⟨⟨Z288,Z1222,(R Z2381 u106 106),Z3317⟩,⟨Z541,Z1585,(R (R (R Z2566 u54 54) u58 58) u178 178),Z3663⟩,⟨Z759,Z1868,(R u118 Z2795 118),Z3970⟩,⟨Z924,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R (R u121 Z2945 121) u122 122),Z4069⟩⟩,⟨⟨Z334,(R u92 Z1317 92),Z2414,Z3386⟩,⟨(R u92 Z592 92),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2646,Z3769⟩,⟨Z785,Z1905,Z2824,Z3992⟩,⟨(R (R Z992 u28 28) u148 148),Z2221,(R u57 Z3110 57),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4147,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1149 7),(R u101 Z2320 101),(R (R Z3207 u94 94) u122 122)⟩,⟨(R u65 Z424 65),(R u29 Z1448 29),Z2469,Z3498⟩,⟨Z689,(R Z1760 u106 106),Z2674,Z3926⟩,⟨(R u1 Z823 1),Z2025,(R (R (R Z2885 u54 54) u64 64) u184 184),(R (R Z4017 u26 26) u27 27)⟩⟩,⟨⟨Z156,Z1201,Z2353,Z3294⟩,⟨(R Z490 u106 106),Z1516,(R u57 Z2506 57),Z3611⟩,⟨(R u7 Z723 7),(R (R Z1843 u44 44) u164 164),(R u118 (R u101 Z2732 101) 118),Z3953⟩,⟨Z895,(R u57 (R u42 Z2067 42) 57),(R u57 Z2928 57),(R Z4039 u27 27)⟩⟩,⟨⟨(R Z296 u69 69),Z1227,Z2386,Z3322⟩,⟨Z551,Z1597,Z2594,Z3670⟩,⟨Z768,(R u37 Z1876 37),(R u118 Z2799 118),Z3976⟩,⟨Z952,Z2170,(R u60 (R u57 Z3002 57) 60),Z4074⟩⟩,⟨⟨(R u7 Z343 7),(R u92 Z1373 92),Z2424,Z3417⟩,⟨(R u29 Z609 29),(R u92 Z1651 92),Z2650,Z3825⟩,⟨Z795,(R u101 Z1933 101),Z2837,Z3997⟩,⟨Z1019,Z2258,(R u57 Z3117 57),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4125,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1053,(R (R Z2275 u106 106) u124 124),(R u121 Z3136 121)⟩,⟨(R u71 Z367 71),(R u92 Z1425 92),Z2437,Z3441⟩,⟨(R (R Z651 u69 69) u93 93),(R u101 (R u65 Z1704 65) 101),(R u60 Z2656 60),Z3898⟩,⟨Z802,(R u118 (R u101 Z1941 101) 118),Z2847,(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4156,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1169 71),Z2333,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u42 Z444 42),(R u29 Z1458 29),Z2483,Z3521⟩,⟨(R Z702 u94 94),(R (R Z1788 u3 3) u33 33),Z2683,Z3939⟩,⟨(R u65 Z847 65),Z2031,(R u118 Z2898 118),(R Z4024 u26 26)⟩⟩,⟨⟨Z182,Z1210,Z2370,Z3305⟩,⟨(R (R Z514 u3 3) u27 27),(R u29 Z1557 29),(R u121 Z2529 121),Z3639⟩,⟨(R u71 Z740 71),Z1853,(R u118 Z2786 118),Z3959⟩,⟨Z904,(R u121 Z2109 121),(R u121 Z2938 121),(R Z4045 u27 27)⟩⟩,⟨⟨(R u7 Z315 7),(R u57 (R u29 Z1254 29) 57),Z2398,Z3351⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1606,(R Z2618 u179 179),Z3742⟩,⟨Z774,(R u101 Z1891 101),Z2808,(R Z3982 u27 27)⟩,⟨Z966,Z2198,(R u121 Z3037 121),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4131,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u118 Z1121 118),(R u37 Z2291 37),Z3158⟩,⟨Z387,(R u92 Z1432 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3469⟩,⟨Z665,(R u42 Z1727 42),(R u60 Z2661 60),(R Z3906 u27 27)⟩,⟨Z809,(R u37 (R u7 Z1974 7) 37),Z2859,(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z87,Z4161,Z87,Z87⟩,Z1177,(R u42 Z2341 42),Z3259⟩,⟨(R u42 Z458 42),(R (R u29 Z1470 29) u157 157),Z2487,Z3550⟩,⟨(R u7 Z707 7),Z1814,(R Z2698 u124 124),(R Z3943 u27 27)⟩,⟨Z859,Z2054,(R u57 Z2921 57),(R Z4029 u26 26)⟩⟩,⟨⟨Z190,Z1219,(R Z2377 u106 106),(R Z3313 u124 124)⟩,⟨Z535,(R u29 Z1569 29),(R (R (R Z2562 u54 54) u58 58) u178 178),Z3647⟩,⟨(R u71 Z748 71),Z1865,(R u118 Z2792 118),(R Z3963 u27 27)⟩,⟨Z917,(R u42 Z2126 42),(R u121 Z2942 121),Z4066⟩⟩,⟨⟨(R u71 Z327 71),(R u121 Z1276 121),Z2408,Z3382⟩,⟨(R u92 Z588 92),Z1620,Z2641,Z3754⟩,⟨Z778,(R u101 Z1899 101),Z2815,Z3988⟩,⟨Z976,Z2218,(R u121 Z3041 121),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4143,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1139 7),(R u101 Z2311 101),(R (R (R (R Z3184 u54 54) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z401 1),(R (R u92 Z1444 92) u124 124),Z2463,Z3488⟩,⟨Z679,Z1750,(R u60 Z2665 60),Z3919⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z2000 71) 101),(R (R (R Z2881 u54 54) u64 64) u184 184),(R Z4013 u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1191,(R u42 Z2346 42),Z3263⟩,⟨Z477,(R u29 Z1503 29),(R u57 Z2497 57),Z3603⟩,⟨(R u7 Z716 7),Z1831,(R u37 Z2719 37),Z3949⟩,⟨(R (R Z885 u22 22) u26 26),Z2060,(R u57 Z2925 57),(R Z4035 u27 27)⟩⟩,⟨⟨Z290,Z1223,Z2382,Z3318⟩,⟨Z546,Z1586,(R (R (R Z2567 u54 54) u58 58) u178 178),Z3665⟩,⟨Z761,Z1869,(R u118 Z2796 118),Z3972⟩,⟨(R (R Z943 u3 3) u27 27),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z2999,Z4071⟩⟩,⟨⟨(R u7 Z339 7),(R u92 Z1328 92),Z2415,Z3388⟩,⟨Z594,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2647,Z3820⟩,⟨Z788,(R u37 Z1906 37),Z2829,Z3993⟩,⟨(R (R Z994 u28 28) u148 148),Z2222,(R u57 Z3111 57),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4149,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1161 71),(R u101 Z2322 101),Z3211⟩,⟨(R u65 Z428 65),(R u29 Z1449 29),Z2471,Z3500⟩,⟨Z691,(R Z1763 u106 106),Z2676,Z3928⟩,⟨(R u1 Z827 1),Z2026,(R u118 Z2887 118),(R Z4019 u26 26)⟩⟩,⟨⟨Z158,Z1202,Z2358,Z3298⟩,⟨Z493,(R (R Z1526 u22 22) u26 26),(R Z2511 u33 33),Z3613⟩,⟨(R u7 Z725 7),(R (R Z1844 u44 44) u164 164),(R u118 (R u101 Z2736 101) 118),Z3954⟩,⟨Z897,(R u57 (R u42 Z2070 42) 57),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4040 u27 27)⟩⟩,⟨⟨(R u7 Z304 7),Z1228,Z2388,Z3324⟩,⟨Z557,Z1598,Z2606,Z3689⟩,⟨Z769,(R u37 Z1880 37),(R u118 Z2800 118),Z3978⟩,⟨Z954,Z2188,(R u57 Z3010 57),Z4075⟩⟩,⟨⟨(R u7 Z344 7),Z1393,Z2427,Z3424⟩,⟨(R u29 Z618 29),(R Z1656 u94 94),(R u60 Z2652 60),Z3854⟩,⟨Z797,(R u101 Z1935 101),Z2839,Z3998⟩,⟨Z1023,Z2267,(R u57 (R u29 Z3118 29) 57),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4128,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1056,Z2276,(R u121 Z3137 121)⟩,⟨(R u71 Z368 71),(R u92 Z1426 92),Z2439,Z3443⟩,⟨Z652,Z1712,(R u60 Z2658 60),Z3900⟩,⟨Z803,(R u37 (R u7 Z1962 7) 37),Z2850,(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4157,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1172 71),(R u42 Z2335 42),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u42 Z447 42),(R u29 Z1462 29),Z2484,Z3524⟩,⟨(R Z703 u94 94),(R (R Z1791 u3 3) u33 33),Z2685,Z3940⟩,⟨(R u65 Z849 65),Z2033,Z2910,(R Z4026 u26 26)⟩⟩,⟨⟨Z185,Z1212,Z2371,Z3306⟩,⟨(R (R Z518 u3 3) u27 27),Z1562,Z2537,Z3641⟩,⟨(R u71 Z742 71),Z1854,(R u118 Z2788 118),Z3960⟩,⟨Z907,(R Z2112 u106 106),(R u121 Z2939 121),(R Z4046 u27 27)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u121 Z1265 121),Z2401,Z3352⟩,⟨(R u92 Z575 92),Z1608,(R Z2619 u179 179),Z3746⟩,⟨Z775,(R u101 Z1895 101),Z2810,Z3984⟩,⟨Z970,Z2203,(R u121 Z3038 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1123 u94 94),(R Z2299 u173 173),(R (R (R (R Z3179 u54 54) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z389 1),(R u92 Z1434 92),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3470⟩,⟨Z668,(R u42 Z1729 42),(R u60 Z2662 60),Z3910⟩,⟨Z810,(R u101 (R u71 Z1988 71) 101),Z2866,(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4163,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1182,(R u42 Z2342 42),Z3260⟩,⟨(R Z461 u26 26),(R (R u29 Z1471 29) u157 157),Z2488,Z3598⟩,⟨(R u7 Z710 7),Z1817,Z2700,Z3945⟩,⟨Z864,Z2055,(R u57 Z2922 57),(R Z4030 u26 26)⟩⟩,⟨⟨Z247,Z1220,(R Z2378 u106 106),(R Z3315 u124 124)⟩,⟨Z538,(R Z1578 u27 27),(R (R (R Z2563 u54 54) u58 58) u178 178),Z3651⟩,⟨(R u71 Z751 71),Z1866,(R u118 Z2793 118),Z3965⟩,⟨Z918,(R u42 Z2135 42),(R u121 Z2943 121),Z4067⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1277 121),Z2409,Z3384⟩,⟨(R u92 Z589 92),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2642,Z3756⟩,⟨Z780,(R u101 Z1901 101),Z2817,Z3989⟩,⟨Z982,Z2219,Z3105,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4145,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1145 7),(R u101 Z2313 101),(R u118 Z3186 118)⟩,⟨(R Z410 u137 137),(R (R u92 Z1445 92) u124 124),Z2464,Z3495⟩,⟨Z683,Z1754,Z2666,Z3920⟩,⟨(R u1 Z819 1),Z2011,(R (R Z2882 u54 54) u184 184),(R Z4015 u22 22)⟩⟩,⟨⟨Z141,Z1199,(R u42 Z2347 42),Z3292⟩,⟨Z478,(R u29 Z1504 29),(R u57 Z2499 57),Z3604⟩,⟨(R u7 Z720 7),(R (R Z1839 u44 44) u164 164),(R (R Z2722 u54 54) u181 181),Z3950⟩,⟨(R (R Z889 u22 22) u26 26),Z2061,(R u57 Z2926 57),(R Z4037 u27 27)⟩⟩,⟨⟨Z291,Z1224,Z2383,Z3319⟩,⟨Z547,Z1588,(R u118 Z2574 118),Z3666⟩,⟨Z764,Z1870,(R u118 Z2797 118),Z3973⟩,⟨Z947,(R (R (R u42 Z2142 42) u58 58) u170 170),(R u60 (R u57 Z3000 57) 60),Z4072⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1339 u94 94) u122 122),Z2418,Z3390⟩,⟨Z599,(R u92 Z1637 92),Z2648,Z3823⟩,⟨Z791,(R u37 Z1907 37),Z2832,Z3994⟩,⟨(R (R Z995 u28 28) u148 148),Z2254,(R u57 (R u29 Z3112 29) 57),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4151,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1163 71),Z2325,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u65 Z431 65),(R u29 Z1450 29),Z2473,Z3501⟩,⟨(R Z699 u94 94),Z1765,Z2677,Z3932⟩,⟨(R u1 Z830 1),Z2028,(R u118 Z2888 118),(R Z4021 u26 26)⟩⟩,⟨⟨Z161,(R Z1205 u22 22),Z2359,Z3299⟩,⟨Z494,Z1553,(R u121 Z2516 121),Z3632⟩,⟨(R u71 Z733 71),Z1846,(R u118 Z2781 118),Z3955⟩,⟨Z899,(R u57 (R u42 Z2074 42) 57),(R u121 Z2935 121),(R Z4042 u27 27)⟩⟩,⟨⟨(R u7 Z305 7),Z1233,Z2389,Z3325⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1601 u93 93),Z2607,Z3690⟩,⟨Z770,(R u37 Z1885 37),(R u118 Z2802 118),Z3979⟩,⟨Z958,(R (R Z2191 u44 44) u171 171),(R u57 Z3011 57),Z4077⟩⟩,⟨⟨(R Z360 u136 136),(R u92 Z1421 92),Z2430,Z3425⟩,⟨(R Z621 u5 5),(R u101 (R u65 Z1692 65) 101),Z2653,Z3866⟩,⟨Z798,(R u101 Z1936 101),Z2841,(R (R Z3999 u22 22) u26 26)⟩,⟨(R u29 Z1041 29),(R (R Z2270 u106 106) u124 124),(R u57 (R u29 Z3123 29) 57),Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4129,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1075 u69 69) u93 93),(R u37 Z2278 37),(R u121 Z3142 121)⟩,⟨(R u71 Z369 71),(R u92 Z1428 92),Z2444,Z3446⟩,⟨Z656,(R u42 Z1723 42),Z2659,(R Z3902 u22 22)⟩,⟨Z804,(R u37 (R u7 Z1971 7) 37),Z2855,(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4158,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1174 71),(R u42 Z2336 42),Z3241⟩,⟨(R u42 Z453 42),(R (R u29 Z1468 29) u157 157),Z2485,Z3545⟩,⟨(R Z704 u94 94),Z1799,Z2692,(R Z3941 u22 22)⟩,⟨(R u65 Z853 65),Z2034,(R u57 Z2919 57),(R Z4027 u26 26)⟩⟩,⟨⟨Z186,Z1215,Z2375,Z3310⟩,⟨(R (R Z519 u3 3) u27 27),Z1563,Z2541,Z3644⟩,⟨(R u71 Z745 71),Z1855,(R u118 Z2790 118),(R Z3961 u22 22)⟩,⟨Z908,(R u42 Z2122 42),(R u121 Z2940 121),(R Z4048 u27 27)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1270 121),Z2404,Z3353⟩,⟨(R u92 Z578 92),Z1609,Z2623,Z3752⟩,⟨Z776,(R u101 Z1896 101),Z2811,Z3986⟩,⟨Z971,Z2214,(R u121 Z3039 121),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4141,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R u101 Z2304 101),(R (R (R (R Z3180 u54 54) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z392 1),(R u92 Z1437 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3472⟩,⟨Z671,(R u42 Z1732 42),Z2663,Z3914⟩,⟨Z811,(R u101 (R u71 Z1997 71) 101),Z2869,(R Z4011 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4164,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1187,Z2344,Z3261⟩,⟨Z469,(R (R u29 Z1472 29) u157 157),(R u57 Z2490 57),Z3599⟩,⟨(R u7 Z713 7),Z1818,(R u37 Z2712 37),Z3947⟩,⟨Z868,Z2056,(R u57 Z2923 57),(R Z4032 u26 26)⟩⟩,⟨⟨Z287,Z1221,(R Z2380 u106 106),(R Z3316 u124 124)⟩,⟨Z540,Z1584,(R (R Z2565 u58 58) u178 178),Z3661⟩,⟨Z758,Z1867,(R u118 Z2794 118),Z3967⟩,⟨Z921,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u121 Z2944 121),Z4068⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u92 Z1316 92),Z2411,Z3385⟩,⟨(R u92 Z591 92),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2644,Z3757⟩,⟨Z782,(R u101 (R Z1904 u69 69) 101),Z2821,Z3991⟩,⟨Z989,Z2220,(R u57 Z3106 57),Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4146,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1148 7),(R u101 Z2317 101),(R u118 Z3198 118)⟩,⟨(R u65 Z418 65),(R (R u92 Z1446 92) u124 124),Z2465,Z3496⟩,⟨Z685,(R Z1759 u106 106),(R u60 Z2667 60),Z3924⟩,⟨(R u1 Z821 1),Z2022,(R (R Z2884 u64 64) u184 184),(R Z4016 u22 22)⟩⟩,⟨⟨Z155,Z1200,(R u42 Z2348 42),Z3293⟩,⟨Z483,(R u29 Z1510 29),(R u57 Z2503 57),Z3606⟩,⟨(R u7 Z722 7),(R (R Z1842 u44 44) u164 164),(R u118 (R u101 Z2729 101) 118),Z3952⟩,⟨Z892,Z2064,(R u57 Z2927 57),(R Z4038 u27 27)⟩⟩,⟨⟨Z293,Z1226,Z2385,Z3321⟩,⟨Z548,Z1589,(R Z2591 u122 122),Z3668⟩,⟨Z765,(R u37 Z1875 37),(R u118 Z2798 118),Z3974⟩,⟨Z950,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u60 (R u57 Z3001 57) 60),Z4073⟩⟩,⟨⟨(R u7 Z342 7),(R u92 Z1372 92),Z2420,Z3413⟩,⟨(R u29 Z605 29),(R u92 Z1638 92),(R u60 Z2649 60),Z3824⟩,⟨Z794,(R u37 Z1910 37),Z2834,Z3995⟩,⟨(R (R Z996 u28 28) u148 148),Z2256,(R u57 Z3116 57),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4152,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1165 71),Z2329,(R (R Z3233 u64 64) u191 191)⟩,⟨Z436,(R u29 Z1451 29),Z2480,Z3503⟩,⟨Z700,Z1773,Z2679,Z3936⟩,⟨(R Z833 u145 145),Z2029,Z2890,(R Z4022 u26 26)⟩⟩,⟨⟨(R Z163 u3 3),(R Z1206 u22 22),Z2365,Z3300⟩,⟨Z497,(R u29 Z1555 29),(R u121 Z2523 121),Z3633⟩,⟨(R u71 Z736 71),Z1851,(R u118 Z2783 118),Z3956⟩,⟨Z901,(R u121 Z2102 121),(R u121 Z2936 121),(R Z4043 u27 27)⟩⟩,⟨⟨(R u7 Z306 7),Z1235,Z2392,Z3327⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1602 u93 93),(R Z2615 u179 179),Z3691⟩,⟨Z771,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2806,(R Z3980 u22 22)⟩,⟨Z961,(R (R Z2193 u44 44) u171 171),(R u57 Z3013 57),Z4078⟩⟩,⟨⟨(R u71 Z364 71),(R u92 Z1422 92),Z2432,Z3427⟩,⟨Z626,(R u101 (R u65 Z1698 65) 101),Z2654,Z3868⟩,⟨Z799,(R u118 (R u101 Z1937 101) 118),Z2843,(R (R Z4000 u22 22) u27 27)⟩,⟨(R (R Z1046 u5 5) u22 22),(R (R Z2272 u106 106) u124 124),(R u57 (R u29 Z3124 29) 57),Z4122⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480233 ok2480233)
