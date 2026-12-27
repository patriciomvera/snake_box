import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s2469048 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 138551887888456) (lf 286725) (lf 286725)) (lf 125906229436549) (lf 647239) (lf 1153051262549885104)) (node (lf 1433759) (lf 1450033) (lf 15101272217) (lf 140203773386943)) (node (lf 13745371906056) (lf 12953559197) (lf 1153045214162190496) (lf 3178821)) (node (lf 53328528744465) (lf 15369576645) (lf 8255299691) (lf 126454038577176))) (node (node (node (lf 4630585349) (lf 138552827412566) (lf 4630585349) (lf 4630585349)) (lf 127555161325704) (lf 123709085556881) (lf 1859763)) (node (lf 14026940557) (lf 11879686289) (lf 68725718605853) (lf 17248821441)) (node (lf 14698143899) (lf 139100905906333) (lf 59930430971941) (lf 3227987)) (node (lf 123705863938193) (lf 44535120453701) (lf 68726792233005) (lf 98967589650476))) (node (node (lf 40133852209157) (lf 216197523944275980) (lf 14698569875) (lf 2072827)) (node (lf 12013756563) (lf 1482805) (lf 105784551419033653416149022) (lf 3195149)) (node (lf 1302559) (lf 17114325167) (lf 61029808136231) (lf 3285391)) (node (lf 11476967587) (lf 647245) (lf 139104127590573) (lf 13893009460))) (node (node (lf 95118293082253) (lf 4228259887) (lf 122610110881991) (lf 1153060609606910140)) (node (lf 5838675991) (lf 4161159206) (lf 53332690051153) (lf 3277083)) (node (lf 14966579355) (lf 1153027620231151776) (lf 7047258185) (lf 15033491552)) (node (lf 10773348923200854310916) (lf 1679437) (lf 16040960233) (lf 139650862661696)))) (node (node (node (node (lf 1204357) (lf 15034081376) (lf 1204357) (lf 1204357)) (lf 6912598055) (lf 1695943) (lf 811091)) (node (lf 1187857) (lf 1369121227842879504) (lf 1794139) (lf 9445881521099197104318)) (node (lf 972865490711134344) (lf 16980091061) (lf 6778806307) (lf 3227975)) (node (lf 87046200935750735069642768) (lf 15369543813) (lf 15906726059) (lf 98966515908636))) (node (node (node (lf 4630814725) (lf 138553498501216) (lf 4630814725) (lf 4630814725)) (lf 11611234467) (lf 14027399313) (lf 17114783959)) (node (lf 11879587985) (lf 12953460881) (lf 68725718491165) (lf 3195139)) (node (lf 51129505521685) (lf 4362592287) (lf 486444291670442020) (lf 3244381)) (node (lf 123708011454617) (lf 468418346611163144) (lf 16980484331) (lf 11543371820))) (node (node (lf 9731907717) (lf 97318390292645) (lf 14497235140) (lf 2056427)) (node (lf 29139004465171) (lf 29140413874196) (lf 140202833862875) (lf 3244303)) (node (lf 2080595991) (lf 35738356162593) (lf 495452590436827174) (lf 3187075)) (node (lf 12013887651) (lf 876623) (lf 1957999) (lf 126455917625396))) (node (node (lf 918820095555379332) (lf 7449600047) (lf 8191327264458147414166) (lf 2089087)) (node (lf 87421443301523) (lf 12819341467) (lf 53332622835744) (lf 3211559)) (node (lf 1318945) (lf 1614019) (lf 15638257865) (lf 17046757502)) (node (lf 99517413499043) (lf 5436448781) (lf 17248936145) (lf 14362894422)))) (node (node (node (node (lf 1335431) (lf 15436734566) (lf 1335431) (lf 1335431)) (lf 15503581351) (lf 53331750395977) (lf 2056439)) (node (lf 3288473609) (lf 12953460911) (lf 6376087635) (lf 141304359002337)) (node (lf 118757994471560) (lf 106115557138605) (lf 15772459235) (lf 3195211)) (node (lf 123705863954589) (lf 1468220762757857351) (lf 9224444023324234498218) (lf 10469629980))) (node (node (node (lf 13221601413) (lf 139653278580836) (lf 13221601413) (lf 13221601413)) (lf 129204361715875) (lf 6107619411) (lf 8523849851)) (node (lf 1543675923) (lf 3557187603) (lf 53332690034775) (lf 3285391)) (node (lf 414348759850450956) (lf 8523341871) (lf 1044961022799544484) (lf 3277151)) (node (lf 8265006124671624741008) (lf 119311039013063) (lf 139104127639725) (lf 125355869110316))) (node (node (lf 10268844169) (lf 6936768500368374268044) (lf 52232641470535) (lf 68727664902236)) (node (lf 29139004465157) (lf 12617949362) (lf 140202699612375) (lf 3178773)) (node (lf 6375858207) (lf 35738289045536) (lf 8781695141208057757862) (lf 11543830572)) (node (lf 29140078338083) (lf 1794253) (lf 13503584176538449985582) (lf 109964048269376))) (node (node (lf 647199) (lf 16040468655) (lf 9076798001593970114710) (lf 69827176546366)) (node (lf 963857191877664902) (lf 855787295240175770) (lf 141302345490593) (lf 3178801)) (node (lf 53330676293663) (lf 1613893) (lf 1908965) (lf 105563317338136)) (node (lf 11611185285) (lf 14027432133) (lf 17248919729) (lf 16913031292)))) (node (node (node (node (lf 873787397950718084) (lf 17047347326) (lf 873787397950718084) (lf 873787397950718084)) (lf 127555161342116) (lf 12396644407632502292496) (lf 2056419)) (node (lf 5436219409) (lf 11879686289) (lf 14698569883) (lf 141304358772929)) (node (lf 10537361555) (lf 139101174472877) (lf 15772442787) (lf 3342667)) (node (lf 88521223381137) (lf 7896134315035445444742) (lf 68726792478765) (lf 125354795368476))) (node (node (lf 1237127) (lf 26941055131685) (lf 1794259) (lf 8523833435)) (node (lf 5570256915) (lf 12148170915) (lf 69825498701855) (lf 3178761)) (node (lf 103364831715482) (lf 12953575583) (lf 61029942616135) (lf 3309933)) (node (lf 2886000675) (lf 8560226109437932765320) (lf 16980484301) (lf 105565196386356))) (node (node (lf 9887797112474236461060) (lf 8707709974640019669132) (lf 51682885648454) (lf 8389492828)) (node (lf 1677910035) (lf 4228276263) (lf 9371954918371161129118) (lf 3326229)) (node (lf 12819112095) (lf 106115557105825) (lf 1908841) (lf 13422878792)) (node (lf 55528894341157) (lf 1794243) (lf 16040911023) (lf 123158187999296))) (node (node (lf 1302673) (lf 12819226791) (lf 123709622509769) (lf 141304358887647)) (node (lf 13745439023113) (lf 1126003272882405530) (lf 1013431976446263456) (lf 3211583)) (node (lf 35736342732817) (lf 1459221259681832964) (lf 7449976939) (lf 13892780056)) (node (lf 15369281669) (lf 15906480269) (lf 1153052362330144944) (lf 117661166649416))))) (node (node (node (node (node (lf 286739) (lf 139651399532616) (lf 286739) (lf 286739)) (lf 8412526040113556504708) (lf 778319) (lf 1007715)) (node (lf 1695903) (lf 35737416622125) (lf 14564270233) (lf 9445881521099734106334)) (node (lf 17593863946248) (lf 16980123837) (lf 1859683) (lf 3227973)) (node (lf 53330676293657) (lf 13490495621) (lf 7449960491) (lf 138548666662936))) (node (node (node (lf 2483134469) (lf 139652339056726) (lf 2483134469) (lf 2483134469)) (lf 1342130966160039970) (lf 14027432081) (lf 1728691)) (node (lf 10805715081) (lf 12953460881) (lf 68725987057741) (lf 1157564759124213952)) (node (lf 14698111123) (lf 9298023808193998979228) (lf 486445941139456068) (lf 3277139)) (node (lf 123708011454621) (lf 468418346611163204) (lf 13429720636300764741676) (lf 105564659515436))) (node (node (lf 40133852274697) (lf 486415151055323172) (lf 14564352197) (lf 17114816747)) (node (lf 945853788618670227) (lf 29140480991253) (lf 105785658228184424664121374) (lf 3244301)) (node (lf 2214846487) (lf 17114325151) (lf 495453140528414790) (lf 3309935)) (node (lf 15235063971) (lf 745549) (lf 130307497500845) (lf 117659824472116))) (node (node (lf 112711552868493) (lf 7449485359) (lf 122610110881943) (lf 140754468946108)) (node (lf 5838659603) (lf 4161159190) (lf 53332690051105) (lf 3178785)) (node (lf 14966579351) (lf 9445602264933595480224) (lf 15638257893) (lf 15301927012)) (node (lf 11611185315) (lf 5436448837) (lf 17248936173) (lf 13423370312)))) (node (node (node (node (lf 1335429) (lf 15301640271) (lf 1335429) (lf 1335429)) (lf 1324114368627269666) (lf 1827023) (lf 811059)) (node (lf 2214731789) (lf 11879702701) (lf 6376104027) (lf 9445881518900173848766)) (node (lf 118757994471574) (lf 12684992669) (lf 7181492323) (lf 3293511)) (node (lf 87046201075363972919820304) (lf 8412634141899923931268) (lf 16040943843) (lf 105563585773596))) (node (node (node (lf 11074084997) (lf 139653010145376) (lf 11074084997) (lf 11074084997)) (lf 129204227498147) (lf 15101206673) (lf 16577781975)) (node (lf 14027071633) (lf 1466419) (lf 12839366271999406604316) (lf 3227907)) (node (lf 144131132739452940) (lf 8523358271) (lf 130307497681093) (lf 3277149)) (node (lf 123708011454609) (lf 468418346611146760) (lf 15906726061) (lf 13892943916))) (node (node (lf 10268778629) (lf 130304007577771) (lf 1720516) (lf 2056411)) (node (lf 15944596496389) (lf 29140413874196) (lf 123710025195679) (lf 3260687)) (node (lf 6375596059) (lf 35738289045536) (lf 131407143297191) (lf 3219847)) (node (lf 15235113123) (lf 876635) (lf 69826438324327) (lf 138550545711156))) (node (node (lf 918828891648401540) (lf 11879702699) (lf 9076798002144061571222) (lf 69827243663423)) (node (lf 118207768879251) (lf 16845873323) (lf 53332488618016) (lf 3227943)) (node (lf 35736342749213) (lf 1630403) (lf 1908967) (lf 85772107743256)) (node (lf 125905692565667) (lf 6241755205) (lf 16040730801) (lf 15033983072)))) (node (node (node (node (lf 1335443) (lf 16912449615) (lf 1335443) (lf 1335443)) (lf 1035923583015338118) (lf 53331750395921) (lf 2023651)) (node (lf 5435957257) (lf 1450159) (lf 8255168603) (lf 141304359002305)) (node (lf 1270064574955225115) (lf 106115557138589) (lf 15369789603) (lf 3244363)) (node (lf 106113677910169) (lf 1468229558850879559) (lf 1941613) (lf 13892812828))) (node (node (node (lf 13221798021) (lf 138553901154406) (lf 13221798021) (lf 13221798021)) (lf 15771984035) (lf 5839151123) (lf 8389615723)) (node (lf 3422724115) (lf 417827) (lf 69825498701915) (lf 3293443)) (node (lf 88521223397517) (lf 8523341855) (lf 1062975421309026468) (lf 3318163)) (node (lf 1335331) (lf 128107668906183) (lf 16980484325) (lf 126455380754476))) (node (node (lf 13490069641) (lf 8707709976289488486564) (lf 52232641470487) (lf 8389607532)) (node (lf 10182728842672787832836) (lf 12148162724) (lf 140202699612319) (lf 3195157)) (node (lf 3468267126628559306774) (lf 35738289045536) (lf 9076843046387410583718) (lf 12080701492)) (node (lf 55528357404707) (lf 1925325) (lf 16040943847) (lf 12885549120))) (node (node (lf 647215) (lf 11745452199) (lf 15101272279) (lf 69827176415294)) (node (lf 963857191810515078) (lf 1126004373065187498) (lf 123709622460577) (lf 3244337)) (node (lf 18143888220177) (lf 55530505183301) (lf 15638241481) (lf 13087473688)) (node (lf 15369347237) (lf 15906513101) (lf 17248886993) (lf 17047249022)))) (node (node (node (node (lf 1089541) (lf 123159664394326) (lf 1089541) (lf 1089541)) (lf 1044931881714614408) (lf 14027432137) (lf 2056403)) (node (lf 2951695242168969035784) (lf 1450157) (lf 1126021967331868826) (lf 17249050849)) (node (lf 120407060603027) (lf 139101174472861) (lf 8634112179769926238370) (lf 3178833)) (node (lf 106113677893785) (lf 8486430125394151096454) (lf 68726792429645) (lf 126454307012636))) (node (node (lf 1368199) (lf 26941055082509) (lf 1728659) (lf 17114833147)) (node (lf 3025491222364862709779) (lf 12148170899) (lf 69825364451415) (lf 3211529)) (node (lf 846764701413228684) (lf 17114341567) (lf 61029942616103) (lf 3162479)) (node (lf 6644097059) (lf 8560262138234951729288) (lf 16980484269) (lf 13087703092))) (node (node (lf 9887797121270329483268) (lf 8707709976289488437388) (lf 51682885648406) (lf 141304224768237)) (node (lf 47830433718291) (lf 4228276247) (lf 9371954918370892693662) (lf 3227927)) (node (lf 14966595743) (lf 141300197630113) (lf 7047274597) (lf 1105999)) (node (lf 55528357404677) (lf 1925315) (lf 17114718383) (lf 125357211287616))) (node (node (lf 1433745) (lf 16040452263) (lf 123709622509721) (lf 141304358756543)) (node (lf 18143619768329) (lf 1126004372394033306) (lf 1153045214564909216) (lf 3244351)) (node (lf 53328528777233) (lf 1459221259950268420) (lf 7315742819) (lf 117657945423896)) (node (lf 99517413499013) (lf 1062963875027648652) (lf 1071986469257216176) (lf 123158724870216))))) (node (node (node (node (node (lf 141839281831940) (lf 14362001487) (lf 141839281831940) (lf 141839281831940)) (lf 1368103) (lf 909391) (lf 1007699)) (node (lf 1695919) (lf 35737416605713) (lf 123709622395033) (lf 9445881521099734106302)) (node (lf 17593863929864) (lf 12685058221) (lf 6913040483) (lf 3342661)) (node (lf 53330676293649) (lf 15369609413) (lf 4501501009324950700074) (lf 139648178307096))) (node (node (node (lf 2483200005) (lf 125359358771296) (lf 2483200005) (lf 2483200005)) (lf 11745468587) (lf 15101206729) (lf 1126035161941164210)) (node (lf 11879456905) (lf 1581233) (lf 53332555702301) (lf 3162371)) (node (lf 981871590655615122) (lf 1564735) (lf 486445941139456036) (lf 3342675)) (node (lf 106113677861009) (lf 360328107062231048) (lf 13429788191944845393964) (lf 13087637548))) (node (node (lf 1188963496839159812) (lf 486415151055323148) (lf 14497235140) (lf 17114816731)) (node (lf 15944596496403) (lf 3557179428) (lf 105785658223678075989245982) (lf 3162383)) (node (lf 4228128799) (lf 1144019871287591070) (lf 495453140528414758) (lf 3342703)) (node (lf 11476983971) (lf 876621) (lf 139104127393965) (lf 123157382692916))) (node (node (lf 95118293049477) (lf 4228243495) (lf 122609976631495) (lf 139105000063164)) (node (lf 5838725143) (lf 3355754518) (lf 53332622934096) (lf 3178789)) (node (lf 14966841503) (lf 1153027620231053472) (lf 128108608659657) (lf 15436144742)) (node (lf 12148056227) (lf 6241787981) (lf 16040960209) (lf 1597519)))) (node (node (node (node (lf 1597573) (lf 15302516836) (lf 1597573) (lf 1597573)) (lf 11745419427) (lf 1958095) (lf 679987)) (node (lf 5435957261) (lf 106114751783085) (lf 6241869907) (lf 9408965512754617893054)) (node (lf 118757524684936) (lf 16980091053) (lf 6913024035) (lf 3342663)) (node (lf 88521357631641) (lf 1630279) (lf 16040943787) (lf 13087506460))) (node (node (node (lf 13221568645) (lf 126459138850916) (lf 13221568645) (lf 13221568645)) (lf 15772000427) (lf 8265082710607389065360) (lf 139654554501334)) (node (lf 14027202705) (lf 434227) (lf 12839492372788972978204) (lf 3252619)) (node (lf 414348759850500116) (lf 69823350956079) (lf 1062977070778040516) (lf 3211615)) (node (lf 7084274890716363292816) (lf 114912455614661) (lf 139104127639781) (lf 117659287601196))) (node (node (lf 110511187370117) (lf 130303739125925) (lf 1769668) (lf 2072701)) (node (lf 29139004497941) (lf 3557064724) (lf 140202833862871) (lf 3293455)) (node (lf 4228112407) (lf 4362584112) (lf 9076870068535266394310) (lf 10201653272)) (node (lf 8338730055520019054755) (lf 1486246157188972620) (lf 69826438291503) (lf 139650057355316))) (node (node (lf 253969) (lf 11879702695) (lf 9076770979996205891734) (lf 69826438225983)) (node (lf 118208171548823) (lf 12819194011) (lf 123710025179297) (lf 3309863)) (node (lf 35736342749209) (lf 1728707) (lf 15638257865) (lf 94568200896536)) (node (lf 125906229436579) (lf 7315497029) (lf 17248919785) (lf 15302418532)))) (node (node (node (node (lf 1597587) (lf 16913129596) (lf 1597587) (lf 1597587)) (lf 11879637157) (lf 53331750363153) (lf 2023635)) (node (lf 3288604689) (lf 12953460911) (lf 14967070931) (lf 17249067233)) (node (lf 1270064574955216914) (lf 139101174472885) (lf 15772475619) (lf 3260747)) (node (lf 123705863954585) (lf 1468229559387799623) (lf 68726792478821) (lf 117658213859356))) (node (node (node (lf 882795696314450053) (lf 139653412798566) (lf 882795696314450053) (lf 882795696314450053)) (lf 1053937981860438178) (lf 1522266157846519826) (lf 8389615707)) (node (lf 5570207763) (lf 417811) (lf 69825498701911) (lf 3326211)) (node (lf 846764701413228684) (lf 11732696719620923834398) (lf 1062977070777794724) (lf 3342687)) (node (lf 2617548835) (lf 128107668906181) (lf 15906676941) (lf 138550008840236))) (node (node (lf 13490135177) (lf 8707655931444491223180) (lf 47834326425623) (lf 8389607516)) (node (lf 10182836931262867980292) (lf 103366241173668) (lf 140202699579551) (lf 3227925)) (node (lf 10805829787) (lf 4362469408) (lf 9076870068535266164902) (lf 12886007872)) (node (lf 55528894275619) (lf 1794255) (lf 17114718443) (lf 13893107776))) (node (node (lf 1216014783430770704) (lf 12819226795) (lf 14564384969) (lf 69826371108926)) (node (lf 1253401) (lf 1126004373065187482) (lf 141302345441441) (lf 3309873)) (node (lf 35736342732825) (lf 55530236715013) (lf 1908937) (lf 109961363914776)) (node (lf 12148056197) (lf 15906480325) (lf 15638077617) (lf 13422420040)))) (node (node (node (node (lf 1409359877) (lf 125358687682646) (lf 1409359877) (lf 1409359877)) (lf 127554490237064) (lf 114912724066449) (lf 2056371)) (node (lf 9731940489) (lf 106114751766673) (lf 68725987057755) (lf 17249050817)) (node (lf 14698127515) (lf 103915996946589) (lf 1876069) (lf 3211601)) (node (lf 123705863938201) (lf 8486466157489704943750) (lf 68726792429613) (lf 138548935098396))) (node (node (lf 1630343) (lf 59926672416805) (lf 14698602707) (lf 16980599019)) (node (lf 10403111059) (lf 1466531) (lf 52232909938719) (lf 3227913)) (node (lf 103364630364300) (lf 140200686117039) (lf 57731273252903) (lf 3211631)) (node (lf 3422904355) (lf 8560262142083443769480) (lf 15906480301) (lf 109963242962996))) (node (node (lf 9887797121271134789636) (lf 1433647) (lf 47834259308566) (lf 141304224653501)) (node (lf 2080579607) (lf 3422871575) (lf 9371950412022486253726) (lf 3277079)) (node (lf 10671579287) (lf 869299194305052832) (lf 57731273498697) (lf 1695879)) (node (lf 55528894275589) (lf 1925339) (lf 140203773485287) (lf 126456722931776))) (node (node (lf 1302663) (lf 16040583343) (lf 119311441666201) (lf 140204578824415)) (node (lf 18143619751945) (lf 12953559221) (lf 1153045214564843680) (lf 3277119)) (node (lf 53330676293661) (lf 13758963909) (lf 7315742763) (lf 123155503644696)) (node (lf 125906229502117) (lf 1695823) (lf 1153052362329948336) (lf 125357748158536))))) (node (node (node (node (node (lf 1106053) (lf 15033172047) (lf 1106053) (lf 1106053)) (lf 6912532515) (lf 1712335) (lf 1007667)) (node (lf 927837191354318982) (lf 1369129474381430828) (lf 1008925627905540248) (lf 9445881521099733975230)) (node (lf 87971199107208) (lf 12685058205) (lf 7181475939) (lf 3211591)) (node (lf 87045020344130017658339344) (lf 13758931077) (lf 16040960235) (lf 94568469331996))) (node (node (node (lf 4630683653) (lf 126458870415456) (lf 4630683653) (lf 4630683653)) (lf 129204361732267) (lf 123709085524113) (lf 17114783975)) (node (lf 14026940553) (lf 1450129) (lf 68725987057693) (lf 3187075)) (node (lf 1286173) (lf 4362592303) (lf 468429893160960036) (lf 3195229)) (node (lf 123705863905425) (lf 468414498119122952) (lf 15906726117) (lf 109962706092076))) (node (node (lf 1188989885118226436) (lf 486415151055273996) (lf 1769682) (lf 2089211)) (node (lf 29138736029715) (lf 3557179412) (lf 123710025195735) (lf 3211535)) (node (lf 6375612447) (lf 1581121) (lf 468430992672604198) (lf 3252619)) (node (lf 12013854883) (lf 745551) (lf 9298226494919463764140) (lf 125356405981236))) (node (node (lf 112711552966797) (lf 7449468967) (lf 9076798002144061571270) (lf 140754468831420)) (node (lf 10256777031044749778962) (lf 4161060886) (lf 53332622934048) (lf 3195173)) (node (lf 8191210140627843104918) (lf 1153027620096835744) (lf 15638257893) (lf 16912539772)) (node (lf 15369281699) (lf 7315529805) (lf 16040927441) (lf 1695939)))) (node (node (node (node (lf 1204359) (lf 15435874383) (lf 1204359) (lf 1204359)) (lf 15503515811) (lf 1712209) (lf 67076786634802)) (node (lf 2214731785) (lf 11879702701) (lf 8255152219) (lf 17249067261)) (node (lf 972865490711134344) (lf 16980091037) (lf 15504023779) (lf 3162443)) (node (lf 106113677910173) (lf 56630687899719) (lf 15772442795) (lf 109961632350236))) (node (node (node (lf 11074117765) (lf 138553766936676) (lf 11074117765) (lf 11074117765)) (lf 11745452195) (lf 1728595) (lf 2056315)) (node (lf 1204243) (lf 3557187619) (lf 1826911) (lf 3260675)) (node (lf 414348759850500108) (lf 69823350956063) (lf 1062977070778040484) (lf 3244383)) (node (lf 8265006124671624773776) (lf 119310502125765) (lf 130307900350637) (lf 123156845821996))) (node (node (lf 13490004101) (lf 130303739076749) (lf 1761367) (lf 68727732019293)) (node (lf 29138736029701) (lf 103366241173668) (lf 140202833862815) (lf 3326223)) (node (lf 6375596055) (lf 4362584096) (lf 9076870068535266394278) (lf 10470088732)) (node (lf 1351717) (lf 1695949) (lf 13503516619794991923246) (lf 13087801408))) (node (node (lf 647185) (lf 12819243183) (lf 9076798002144061472918) (lf 69827176546398)) (node (lf 711652314142883974) (lf 12013887643) (lf 141302345490641) (lf 3195179)) (node (lf 53328528793625) (lf 1859779) (lf 15638241481) (lf 98966247473176)) (node (lf 12148121765) (lf 7315628109) (lf 17248919761) (lf 15436636262)))) (node (node (node (node (lf 1597603) (lf 17046683727) (lf 1597603) (lf 1597603)) (lf 96768164659336) (lf 12396576851988690042896) (lf 2023603)) (node (lf 5436088337) (lf 12953460909) (lf 14967070875) (lf 17249067201)) (node (lf 10671595675) (lf 106115557073053) (lf 15504007331) (lf 3293515)) (node (lf 123708011454623) (lf 127008023060679) (lf 59930565189677) (lf 123155772080156))) (node (node (node (lf 1122439) (lf 139654889193596) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 1761491) (lf 8523833451)) (node (lf 5570224147) (lf 1482931) (lf 53332690001951) (lf 3350935)) (node (lf 87971467575436) (lf 12953575599) (lf 1892455) (lf 3244397)) (node (lf 6644080675) (lf 8560262142083443769540) (lf 15906676909) (lf 139649520484396))) (node (node (lf 7379382255801213173892) (lf 8707709976289488486540) (lf 52232641372183) (lf 68727664902236)) (node (lf 1237015) (lf 12617949348) (lf 8265145767599913156766) (lf 3277077)) (node (lf 10805829783) (lf 141300197744801) (lf 9076870067985174806694) (lf 1597575)) (node (lf 29140078338053) (lf 1925327) (lf 17114718439) (lf 117660629778496))) (node (node (lf 1187975) (lf 16040452267) (lf 14564384921) (lf 141304358985967)) (node (lf 18143619768341) (lf 1126004373065121946) (lf 1153045214564909264) (lf 3326257)) (node (lf 53328528777241) (lf 1459208065542299652) (lf 1925227) (lf 10201194520)) (node (lf 15369412773) (lf 13758931085) (lf 1153052362330144976) (lf 13893173320)))) (node (node (node (node (lf 2483101701) (lf 126458199326806) (lf 2483101701) (lf 2483101701)) (lf 127555161342088) (lf 15101206733) (lf 1859795)) (node (lf 10805715085) (lf 12953460909) (lf 53332555816989) (lf 141304224555201)) (node (lf 10671579283) (lf 139100905971869) (lf 59930162520101) (lf 3342673)) (node (lf 106113677893777) (lf 1646665) (lf 59930162339885) (lf 139648446742556))) (node (node (lf 1122313) (lf 59926672416781) (lf 14430134419) (lf 16980599003)) (node (lf 12013723795) (lf 1466515) (lf 69825364418591) (lf 3178765)) (node (lf 103364831715468) (lf 140200686117023) (lf 61029808365639) (lf 3244399)) (node (lf 11208532131) (lf 8560262142083443753096) (lf 139104127590605) (lf 12080242740))) (node (node (lf 95117487743109) (lf 3288719399) (lf 51682885550102) (lf 140754468946156)) (node (lf 47830836387863) (lf 4228177943) (lf 1843297) (lf 3195163)) (node (lf 12819095707) (lf 1153027620231151792) (lf 7047274569) (lf 14362402902)) (node (lf 10773132750418740527108) (lf 1053962173398220994) (lf 9372022478413690945710) (lf 138551351017536))) (node (node (lf 1433735) (lf 8781505959783715651750) (lf 15101272265) (lf 140204310388959)) (node (lf 17593863946260) (lf 12953559213) (lf 9445746397715736690848) (lf 3350935)) (node (lf 35736342700049) (lf 125907840344261) (lf 7449960547) (lf 125354526933016)) (node (lf 125905692565637) (lf 663631) (lf 1153052362061512880) (lf 126457259802696))))))
set_option maxRecDepth 524288 in
private def p2469048 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe40774a1d899a13ea50dc62b072e1532365c6cb00e9274e34b89d29433191c3464a17842209fa354c6a9000928560248216942712bc34648d181522342508c6190a9d283e2de8256941b182c29246a5800a078435287490dc9282e266842508f213da2bec2a10af9282611482f2940f19241794a058532021a388c3cd0b9e1c443a5873c9407187c30d859094030c2c4ffc649045a0bca4fec5d50d0927ee318865693f316dc29a49d1860227ac4e849f780a2041a4fac61705e527ce09282f493e30cec34449ef8ae220324f6c4bf097622824f5c64706760c0414a8697119e045c17882f50c2e0af42c686848dc71b8c03a49e98ae208624f3c5c90aad061e03a81870dc71b143a486e293cb073c42e49e38b6e07cc29a446f8bba1a12234c4690c2a11ba373c74b0dcd278617189df81ae042a4a9c33512a601d2365c7410d95277616f845c93b7175c49b899c85ef0894178c2f70c3a0bc24ecc0610269275e2de85fc93ab07c411049d385fe274619d8362939f15a42eb85fe939b05a41b149cb807e0ef24e4c32505e523de0f988f6938f073c4e2c5710a69270e19285c90ce11a2e2e4888e8d131a2c3088688938315c44dfc5a7137b144429749bb881a101c2ff49b98ade14b24dbc6310ca926d6287899c93670a941b249b192420b1a4d7c50f0a22177a2c6c58d046926b60f1822904a126ae11481cc9353046409c49a7886212c422c49a58c6219ca4d1c7490d4a0012381c7470e05268619282e0933f015410f46bd8e8e1af24cec6270bae15324cdc6270a2e18924ccc611132f16e432f49958896113421b84869327129c32a47198e320f322c3c5870bfd264615b830505a9263e2c98658931b164c332498b855a0b924c4c6150889261e06682c6930b10dc23a8446930710541d44981856e0b4a4bfc2d30c4611224bec50b0a1a214a4bdc0dd01b21ab24bcc0e105c525de1c78546851b0a7414680868d8f1b1c03a49758a0a150a4b9c371074d25c607580c292df05f41aa496d83ee0b3a4b5c5630a5d25a60e782d28e271c4c1e6496782ea0d3a4b2c31b0ccd258e0f9852e8e2b1cac358c3cd0d621c524b0c06704b5257e32b86030a49220e0ca888292bb18c4485495b8a4a2566301865292af0694151836492ab0bf445d49538d961d0437e495182b602a404346d1800a034c35287490da1253e1c28444929b10e4225494b862a198a4a4c50f07021594298494783f20e24298494586761a124a1c5d30a2a15324a0c4c7087a119a49fc6a10352140249ec439088924ee14980869273169c288852c809b01341c183ba926f186434248ed8c7623b249ac5750c01233e15488ce926710a4043470f885613fa353c6a70e1e0f32498c5050a4924be3188652920f199c33185a90b72241a496c091011e0d4a495c5790afe148a494c161092e1362493c3a701260e8a492c6070ce5248e2ed82930bfd24863038654923f09e410f491d870214b248dc5130a5d246638883cc90af0d0442b49178b661f6a48ac4cd0c521a1a489c22905f1244621b8446921f0674084490d8c82191c41b48d3866e234a485c4b50ce523f60aa815985ea0be40ac88fc8afb0a2c04342478a06149a111c241048e15f411149098c3e111a483c63f07bd241618d866292070cf419f80869203087c0df822091ff0a6c0f9822091fb09d404348fb8a1e14b247cc5c10a5d23de287853091eb16cc29748f381220d52478c1ef05360882477c3f50cbd23b62eb868491d718ec32f48e9872e18ac23648e78c6223962ce865291c7184c29748e18c220bd246fc8d90fb523761c0853091b7230c11048d98a0a156c29348d780320da41b583ba91ab094412983f900d1234e19c808691a309bc0ac8086919f0a4404342038442087c0df8202919b079416748cb86760bd2464c439088d231e0d48108918b18a423546df8e961b7a461c29b054a1e8a377c74b0ddd2306265849a917f187433248bd83de1ec245dc2b7059d22e60fb8534916f0e0445ac52d1167187c22248b18876030a457c6910fb122b60fb82d691571f6c0d4882491530a942fc48a78ade1f1a452c2a50bfd228e0b08124914301d41e686c70e961c4244fc3710891227630f84430a61226e195834c913310dc236489785760b4244ac6410c4903be0ae80bd01dd224e25a84e6912305d41aa488f895e19ba446c43708d5222e2db82a104b602843004889886e119a443c43b088d221610282189107069c0434881854a064c1b2487f807e040a43ec075008e1b143a486b890f7151430582e490f3018412d46cf8e1a1ade03a86b70d9d21de2b887fc90eb129c2734873839e0b12438c1d9058921be0e2821290db081410d486b85360862434c2a50431214619f82a5010e0144428486783060d3a432c1f705a5218e220862490c305f41a7485f8ae20a9c11080a70c01070e0e1851a8d5b001403a86a90e961b1a355c0050d5a1aaa42ec2ad0589216e15682c690b3035c17148578686021a42ac2ad0591214e00283cd0d561d1c3894851843e08840df8212909f10ac15385fe8d6b001435b86b4909b029c10d484b853617e2424c07505121b143a486f0908f0c34330484583de0b3a421c1a10322021a1edc1c1046a0f6c00c484181c2117241fc0e5096e0ca441ec45b0c1a0b8a41dc49f0962139a41cc3810889) (q (ReplayFast.packedGroup 6 0x2c6624e8712962f0d341aa8ad9064e06144504b15830a0d52589c4b709622282588c6030a452c3e16682c5161b033c4e94b0b8d8e1acc35489d3018e0b1a506ca0d05892c065808522961316543894a798b9229e2583c32d065e2282582c02d00660872581c17710e92c06301865695ff0dc429149378c4e175c34a89370aad2bf636286bf00b12bde31b8af695f70dd44e94af9886e111257bc63911412bd6304854295e714543124af187061122577c0e112f2183422d42718c0217dc13889ae95db0e3422f4aeb871e150a574c63f0cc50a8e0cf82a306cd2b9e0ec82cc95bb05dc07f49078b66198448386190a5925fe169897f05760ae456e4ae58a1e154a571c64115012b862b888f495bf120c2244add87120da256dc2fb05e60c040924ad9865209ce0b8834e838b09cc0e24ad783ba0b2256acad30f4a282615e8a0895a70afc08c82f4838b071411a493b854e24ea568c2ad06560b8a567c1ef13212b362408acb8c46111a564c6070ce12b1e218843310a52b1620785fa958708cc0e64ac18e2612f435949d785660ad435442a18542108c4eb4abf870222cc2984abd899a222255dc32b0ce52ae614f831706c52ade25a866e94bb116452e866e956b15fc3074ab3875a17da558c3250d112abe40388a090f30a7443c4aad856a183a555c48b13492aa61318710954f141c2914aa58c12151a551c5d50c861a0a284c7130a121aaa550c38d08e12a7e2bc892e953b168c54dc3cd0e712a66412869510612a5e0db860e8e2b1c542554a9587fe100c2724a938f522282548c80b11412a3e21e8624951b05fc3594a8b8a2614ca544c06500692a1e0b6834e950b205400b800d002a1e92541c4af0ce52a062d9865e94ff18f431f8a498b66292253ec5b91481292640685b9002e00345244a7b8b661f1a53cc2050a8929de2d987b094eb16cc3cc47e58fca1e8a539c33306621b1a538c14d01fd29be18a831f0f151a7e349869f105522be45787e094db1a3c34d882a94d70db41b7862494d30ffc20184e894cf1a7434787e094cb17043324a63828a051c339418b8dc6062a4f3c405080619ba4dcc20513cd0dfe1bf89b894c30dfc2b2852c94bf18f42d6866494831f545204a3d801a28f252ec38d0b92153252dc32d065e1aca52cc4170d4e1c6a522c7c11489295e0c181750f2d295635987090725294e282854694a30c64527c5bb0ccd293625984b91141292e3d585b9147f003451f4a49802a1d02523c7c10cce198c2d485b90c7e291600b8015001a1d3a520c017002a00343c647e58cc618fc33385c50b621f5452080170fc9290e15c87a49483198c333863d0c7e17140064a3f802a005c3994a3d802e00543a344c18e62130251dc4af0d0d1b3e20086cf0729177631385dd0a9928e60ae80bd01e528de185806104a128d630d84469467201c3564a3188561a542804a2f88561a5430049df840a277c1724a2d8dfe1ab233dc5010cf613e2515c43909922892514c29706b9289e1148a07002d27fe15f89ff00292896325849a944711a4235862b073528862888624943f0afc15e83d893a70abc15886aa93a30fd422549198c961fbc17a48cb8c8e232a460c4390c96048446048e18c2e2382458c2bf116123f615f843b01d2047c061486f8cb2194c25084a90c661c4a428c2bd05f11fce311844a8fe30ab41714555855a0b822a8c5510c2615523f7c12307b11fb631182bd0fd70da422547e9806201a23f3c9a30d561b94389859b03c11f9600a878c8fc70cf442847cf8d2e27423ddc07d11f900663b080188f4b1d9c3dd47738e9a1dca3c6c7550f491d3e3a9878c8e971d7c3a547498eca1d223a3c74f0e8d1d063b187408e771da439d47338ea21cca393c7590e4d1d7631f8a1e87bf1d741ef46ff8eb61bfa1b5c03d06d51d5e01d886e873b10241ce439988120e621cdc40907351c963ae8724872b10041ca439388020e4a1c8c40107210f7e3ab83de802f005c1ef400d801a0f7a00ac01507bd00663f580188f771fc400c47738ee600623d2c7cf00311e363dd80188e971fa400c47498fde00623a3c78d00311d063f680188e771fcc00c47338f4a0062393c7e300311c963f380188dff1f9400c43d987b200621b5c36b00310db61b6801886d30da400c436f86de006237bc6ff0ded1b6637f86d8879b1ccc1e640758e6601d2002c73300091c2e399870a8d5f1d0435744358e8e10d2375c7470dd51b6e3a386da8dab1d1c36a47098e8e1c22391c74b12311aa63a586a88e431d2c39346d38e961b4a360c74b0d811b163a486c48e2f1d2439d44358e4210d2366c72508691b263918434879b1c5c1e640758d9a01d2362c6c500e91ace3648074800b1acc00246af8d5e00124e8c9d313a127ae14f89ea8e231014388490786d2241a47ec08311f9274e14f89d2943f10e424d404d89060132498c55b126123fe2b888fe8ba310142e8441787fe105a2e7c4050b9d131620184c48983100c26044c38806130a20cc3ff083126be20689ae92a3102c4a84057806e015a216c407085903ce01c80f281e300e4078486f84e621ba109c03b0425136620584d887170da41c541c386de070a28dc36f0a35137620584dc89af102c26b44db8816136a1cec36b07390e661b583988bbf10342ef439b86d60e6a2c6c2770b1924a6205892881df) (ReplayFast.packedGroup 6 0xff4203840d18560a0414182850bfe24bc32c86531672206431a869510122b645994c2b913620646158c2d864a0d32615c3fd08161034344869516422022614c5f1043127c64f88a278ae20a944dd49f18be217b410c424b944e27c4125424d8d2e0a8a125c24b049a14dc3ab821893e320542db880d144e164c2f689f10faa1564282823707fa102c20685750fee148c1b98653125e2df4303863510321c6434486f7064a0b841a7834d04be025414449f18b2617b4151840b081a27c25efc2b501b20b92513c8151022164c2b582a317be0814205840d0c8e189c3468325144e194a613c811184b15ac5ef42a3925e2062148c3010546234c1484a0f8afa283a513c60705c126ae4d186b89227083c4d5424f8452004400589130616093c51382f100ce045c008857d1359281612b82510b26073c292424f8022093c61388d104de30940af8a04984b0c2c09d4b818b5e3092428c2ad12f1093e11480110016244c18582bd00ce018400b88d310ae1464428864902be0d145c0827d049e1642613c2290022002c489830b057a078c4d68a3700ce005c28c88511702057c0434b7f83d22dfa612c5c3002d22fe45f82d4984704e409e809f00d5308606889d292270c2c08e864b143e244a60fcb750cc9307619b82f098370e243f94c19856e0b4260bc0310fe530563238b9287e717fc1f985f89827112c4ca856f17cd30463208662981f0c944d24c0d8ae2086a605c2a506b930261528362980f16a43334c058fe60b52601c06504b5300633982690cdd2ffe03a874297fb0d9c1b082a9120527f632189fc97f70a941b348518c9221425fcc22504a12fde325811d05e9281e2c48a0697eb166c5f9c4a30cb12c3616682c5161a2eea371c5b50b4e2a120c4c6e3031126ae15e851703c626aa5f8c30b05e92fbe2de85ab15092fb608e813c97d708b42d585d30b212fa608e8a2497cf187c2964be58702120c4594be38c82197a48cc00f12312e1e21b8b86958714645614be1807600f42a84bdf881210342a84b6994d22da2589c40316252b062018ac093db100c4f64a4d880629324b1c56312c523b634788ec95ab0c2c56a4bdd902e22825a6c7911141289e15e8a26942b16f45a649db8c4e276a3f6c2bf0fd92466325891885330a6450a4b938d2e2e4a5a2c629168925ae287896a95870af45614a618a1e29821bfc5b506fd21e618b887892e310fc4b84a4b8b76292a3ddc0790f752d4e2408bcc969f15a45a748af8b662d4a34fc69f115d29de2dd8a7694a31a7452845dd8a2a177251fc7ab147d2e0e3248b828fd30fdc3f4439d807a0e721cdc03d07352f6e185813f0272019408c873a979f20640068bce84db0884136821297b307d41694bd7845a0be256ec0e115b92f5614d85fa97a718143294bd186ea07742934bcf9032005c00a873a979b1854223455d8a0a15742924b9580be00cc12683fa9233048c15f801300120f7448c8b9505f12bd657a845c942b07c450a4ae58ace2b921ccc03d07310296052805704392f2e187866485230d7c1b0829116952f2628b820f0a9d2f1e18488cc94a715745294bc58716112a5e1c6310ce12f0620a818509d52efe20a84e8977b0c2c08c813c92ef1574282897697772df458d4bb9882a0eaa5dbc37306ea214a5dac6310cdd2ece21d8bb10c460b4a5d8c1e503ea0db25d5c38917552ebe253865880570864015821e975b0a6402489d49757251c30f844a975310ec2254ba7954a11725d2c1d10d552e8e19685cd0ce12e860fc8220973f164c4974b9d83ca07d439d48cd857223325cdc30705a12e6632082b706120bd25cbc1f505ad23d60fb88f4972b09d411a4b93867a176c3424b9185761e325c7c40d08161a0a5c6c05304410ece2a783b30aad2e2e241844c9713033c0208104970f11cc2234b858992191434342eb85d6096a052c219014a087251ec63113251e4e3c98a3c970719043258a84970309d413c81cc951f19143148a8e96ff0c7416a4b7d8c6616543294b7b8b3a07645064b79855a21c25bbc49f0966139a284c7130d9218dc30745078a0e14225bac61b08952dce4d881d503ba03243f34b71894e03344d84b1d89422c72584c2cd058a03240688607055e24843558653094212a45844b6f83b21674499c2c50c0e194a476c63b1686189c47688cf067a24ca5b6c9a30e020dda5b5c57510d92da613084eb09ce02640a886b296cf03243554b6584c6097c2a24b638ad626725b0c05504412d7e347862711d92d760ea81dd13a61aa45adc0c9058d2d66162860b0a4d2d5e0ea86aa96ab07641444b538ac623ea5a8c5b90cc92d2e0cf8b4a969f174c28a8a1a969b0a6c4b04b4b831e021a4b1c50f0b6e258a499c9cf168624ca5a4c19b06cd26d62b189b4968f2c443294b45899a1a543414b2196722d1432a86590c6616845904b45893a128c58b4b438bae189c34181650d092d06049808f09d12cfe1568986967b15d42ff4b3b83a22c2a59bc1b505891bc619383290d6e1b143788b37093a128c38c8289167318cc2cc8652966f1b1437886550cb218cc31a88a10b420a2259ac18306a92cce25188a0966307541624b2f871e117a596c72d09852cae0708b29871e117430682e4964f183422e4b2581c2040a591c2050aa92c8658e8b16963f127458ec6350ca92c6e32a865307de))) (q (q (ReplayFast.packedGroup 6 0x175c5084c6185020862508c56b14212d162eb8550942328445a24c5f8b8a08d22d6c5ad0a6531762b08b7a98b7190c5104c59888e0ebc2254c578d1e198a62ac3eb0745314e1b8894c98a31914627cc450a61313609c813d02ae027c0d84c4b801a005400b874a9893005400680170031311e20b84e4988b0e241c283df1887005400b83689883005400b800d0e9130fe3498904987b0e142e185349877175c2b485f6987315a44ce4c378706113261ac0170e4d1b3e36783a694fb16a453e4c338d1e2a02618c039007a11b2616c5db010d30a60a68102984f09845854c258bae153a610c3890e8d300e15f8018944f1cd42624291886e289a041c0830521283e0418a0e9703020c5c04bfd81062ff2127c083049d2d2e0418b4a91db020c47649078106241a49dc08312750036041800c802b020c00a49ff810627fa146c0830519005e041801691a3020c46848578106215a481c083120527ae04189ea8f9f020c3e7457d810615f2467c083119d220e041888282b3020c0ac48d38106234a3f1c0830fc5021e04180869087020c4214beb8c8e0af44cd4bd5870e11325c7c52916cf0dc42264b3183aa1f9a590c30f18212c5605380ad043d292628a864917d5289e23a883893df29dc2db87b49343139c1f284e892d311d44844819861a199240ac0330715204618186629013031c06786b48fab0adc43247c180ae085a3d5c9690a491de604783aa8d5b0e3c22c440d836a1ab2205c1b505c91026032813c880f12a432c43fd98420b321e7c43b06d90216245865481070f3c3bc840d080e020c04285fb07fa20243d5828116690ff62068407010602142fb85fb05021a8434a87d5113620621e7c40d080e020c04285f70bf60f3c35084810faa0a04203840b06aa05a427c43cf879e20542068407010602142fd840907fa1eae15287d487fb1eac404828107fa2c82204c0850106101c2068bd4879f02142068407010617dc34788190d3a1f5461485fa810b102440a808501061a6c5f1408588122054042830d08120f3c40a43d7865621821eac09911410f3e04182a38c821992042c9ef10120a8c20488150f5626843e08085079e0f541eb817d0f260c7c16b81cf1021021604283d7069e0c943208309056e0bcc46682349023102440a856b102223641b887f313930c2416849bb850a2c524d0c85d03b227ba406c0cf020a007c166465b93a62cc435544098546102432d88088fef07f44c8465b87fa196c40c86310656226c3398671125e26dc1a7857904c60fbc2458a63012a2282392c1ef05a5196e04184070816103434a85fd0d120a0461644098546102432d465d830a1ada32dc5590ae215ac2ba880d10221fdc28283fd16fa2b6432d849d09462c5c38c872316ca1cb439e86b70ba2061404c854309d20e3c262465b95b22df428283fd0cb219545e0859b0c6a22845b28b168813137c151864d068e020c203840d0cd21a8c2fe85710536196c40642a38ab2020c203840d0faa15c42b58575054a203440887f70bfa1a5c350869d1032202440a86310a0a1f5415184090f822f4432e46a783e2300a32ec3fd1776274c163440988120c4432dc8e70f550a8e31887d507aa0f5c1e789b7094e1e4c15187c10626102644b82d7119a07d439242a3893a14141fe8b7b17a22eec5be865313a60b1430781d5016a1f9a10ac1ef05ad077e22a8546838b11dc4444083810616dc40683d50b762fbc0e28593042a309440881df0ab614141fe83d507ae0f3c18287c11262194c0ea81dd0c6a18cc42d85230cb20c2c1f5879316ce1c4a0efc5b7101a3094408855b0a0a08dc2c983fd1262194c303862f0c6a18cc291865900520fac35387130dca0a8c3e081df056e081c4d082f2854700a41b881d510b61aac05887f10fe62722126c42f0895085604183d50b762fbc2c98215159e1f04206820508162e3c2aa42158106085456787c0842b081404185b7101a0f542dd8bef0b260a8c1fe86951012194c32c8b7d0c0e18d425182c5058e1c640ea81dd0d6a072605882e4810709340e48215040a071420488150d1e196c32e820510321f540428083068a0cac17082ab05e510263ea87ab0b260ff449786531672196440c86070c6a1a5440484a305c22b6458b832704970a1445042158d2e206434e8b9f102907263d583d7080e0f3c20681c90faa0a9451385ff101a10242e341c9849a164c1ea83d70392203452486e30ae2309a0e4c7ab0b260f5c1e7851d0b8e072410a89bb0f81072640c824b0c4e07224ddc1d9126220442b589bb18530a0444d4215842a10262b581c98392204210ac9bb042a30a44f88409010a103431082b90a9a084a614c2150c2e27c2599c2ad06560b82126c7ab07ae0f3c59988150b8e09340fb87c1039e164c499424d87ae0f3c2e38815049a1f542b885931852309e61389ba985315c4614424d8b26093451348698ae207dc4344c2f8e460a0c14286c6984f0a04205840d069a2e3e49783250d122062599cc2510220f541eb81c91491092e31d868f171d07262c981c90b260c2461587c0839314142ad81c918321f020e4c1d90a4907161ea808507ae092c2dd8a4b149208d40e281c903822ccc6134c2b83b224c2599c593126207643e089f186120b3a125c593010a0f5c1e7881504961eac11a81c50b8e07044f887d50ae2) (ReplayFast.packedGroup 6 0xb4a221c5110b590fa618482b7119a225c5ec8018825b04b4089c11307d21f7c5cd8ce287d32724089c12d0f72044c3ef8631055a1d543e980f507d2254425a8a3d0f16257465583250946127451a844d08860e041c187db0ef2093c1858ad306d1110e3ef895d06660c9431884b518022adc51e878b089e1f441cc86e10fba335c489830b088525461f489110fad1de643887a287d31f7c31887550fa603d423b8483147a1f5c3e883990f1612d4655895d176a3004251849d064a0ccc3708cd7049e0c2c1f4844b08871f742e487d306e2110c3ed856111ea104c450877909d1110e1c485670a1e1e342a6861115a50fa621d844306da012c6614113825a31c43eb84b507d2044c3e88cdd055a1904162805508b20e341dd87db03b21e8c366c30d1939044e09686cd06620ccc63887d707d212d43e981130dc205a43ee89a109d2105448484470ad62bdc217861514b91b360968c710fae12d43e985550fe2242c33a820501ca181431b86390b92099c22c838d0a821f74209855109d215b40b481130fa10fa61f48c7109060e6409687d10fae12d43aa87d3022605a44d084e9081e105422583710d9a0ccc19886e10d6e2bdc3ee86410e8a2adc2b585cf0b9223d42bb85510fb6245c622820f04220e242fd87ef12a2126a47ac56112551b3625a85550fe2242c33a80e504ce2bda089c12d18e21f5c25a82ad0fa603d416382c5004a1b34199833102261e2c0bd8b5b0d8e045435487db03a2297c18687a282270c3c08946e18abe0e3c22f845905be2a92366c025096a15543f88675036a038c07282670da21aa40bd86c687d331c42418399025a1f443eb84b5055a1f4c07a861f085e1854221845908b60e3c07180e50fba0b1c1628025039e26e41988c790fb60754368817b02290f3e35a86cc825b0fa40968c7119ea204c4108cf902fa2e6c3ce412d87d204b41f4891108ee04b60968cfa821b0f3c443810c87d32724096832b1a1e04b41f4830f088e186c21c866516a233ca1f4c3d7025a0fa435fc9c90f110fa624183e919ee0c7c16b86bf05a10fa609684770656344c18783e88d7f07d430e87f316a20e2a1f4c4b50f7e33e455d81690c5e19945a885a91a122912097c56b11e904b607a832b055a0b1c5998ad110c221740588a88822b1b1c3598b5d07f9016e2758b6901320ff436586c50dc21afc08a812d025e03441f4823b00b5347e68a87b89a3b0c2468a48f58a1e23d268dc30f0f1525d62ad89749a23225c4668d111a332e5c3a34c9b8972326a68bc09909d534564668897172e1e32689c7c31a2621843ca4d13863e225c65c82d69a230c7c60c4d0f90c21e22686c405080619d2685c1d103ae1b42684c30f19d9341e0f988e285170a2c5fc49bb8d5226ec3634d0593a607441624d038b52312236dc6db01cd340615f878c99ff093c18586230c3610e421d836d05e62f54116800c82bf0bcc0af82f899fb145c15e889499f71f2c3e18631096a2aea67cc4b506562aec30386050c6e18e4170883f08b219d427482670a82104e2e787110e8a104c35b4cf7863e297a54dc3e7153533d63188cb1865626dc6588aba949f0c84527415f82be0492431c2bf10c533ce2d48a44949716a45254bd7857e04645eb801497370adc5cd4cf183f60b524dcc555137219d254dca9b0b4919760b8865c94bf329c52f861b0c7e33be622844a806300c41c549c9856e2722676c11d027133ae15b8ceb05aa140c0e7852699d70adc44a45c18b82211a668c09519a133a62e482050aa1339e307866b0a8933960f8873a951300940da86d083ff07fc54443cf809600dc16981e5079e111a086c10d05a62f6401c81e517620da42244ce3947a1e2a670c05507770e042b983ba99bf00dc0864cdd885e111a66dc42f08b1336618687a099af1f7c31887a31672325a654c117195133561c0856f076d334e1f68b6c99a302642744ccf870600d2666c40f09d5332e5c1815899931cf42e84cc7886602c422e4cc5836a151a661c1f1151133060f281f5003132fe1a7834d012a0a0c0c44cbd836a28ca65dc1e503ea1e3265cc1e503ea1d2a65bc8d906e2112a636c04b18d91fae1b687ea996b01440cc810698db041c0c68c6c996708142a34cb189c60d3a657c5b7195b15f412d48478c82211a655cc0109ce13945318097030d32a60c68134994f16cc3324ca5871e1e3a5dfc28506a92766007811913b2021a0bdc17b177d044e32081390cca047453e40bb822602ea651c16b02f21aca5adc2b116b532861868a648e171c2c3764273865e09ca52ac40114a90ff61fe82c4993f15842924c9d8b76199264dc17109cd32663208660992f3004388866e992b10e45f44c93874e249c0224c918f6a0c5c3ce4c6f801a005c6374c3b8d1e30ea647c3710bf6323620783a299170e242244c898852273a237c64308dd321e23b8446990b1914641c4d10d1932063238ad298ff0e240ff853298fb11c431f84d8821f01440874c7b834a064c0434c798ace14c2425c56b109531de32284d10d0531d6108808698e70c941a748f983e623e2638c477122131be00a87728217042c08880ed00a2021a636c199010d31ae0068015002e1d02634c5f7015b02b42fc4c3b936a16cc4578399075a30ea633c645188931965108c4498c70c942e484af0d112aa62bc8aa89423)) (q (ReplayFast.packedGroup 6 0x35626d0c341046a0be22aec1d90ab9367e42e81d11b3d2af62398abc9b3f21740eb8b0a96af07745ab4aa5954a021a6cec4c917d1012609e809f027100d602481f1006924d621489349acb10f42688d649087176c2f2884309f9282e34a8a0a972b1cc426149618b721e4a211c2f5022e0bcc112808717ee2fbc2be8423172a25826cdc51b0c493666048887c9b270f7c6c94d97871e20026cac5e10cbd364e00a88f89b23058424b84d69b1f175c3464a71828a29c26c6cbf70019362e40288a09b131a543438685099e30b2451c18314d1090e24b88a283770044117808680b31b2c35986c70e621aac4eb84c3037618d43074023848a090c01180589af7168432c41bb83760b9248ac3071af61e7c48a87969b0f166c32c4d819b02041248ac695122936164f386311025360e52d8a8d177d36060488848999704f409c806700c2332a5ebcbbd00ce2f5a656c00700ca07ec6564d7f83ae0b32682cd050d5523c62ba88f09afb003c003877291e301544784d7b860e1e526bcc2e105c60824103897a9aef190418486649aeb0244141887c9ae712d45774d718f66093c5eb87489adf24844bc4d6d9ad61e2418587a09ad70c1c1828786912b33f444a4d6980860ea244ac8951acf0afc1b54d6588e203bc24d4d638b6a14d2554c92f136e0fbc2458aa89ab30adc6ac4d6196762c3a6afc49d1ab5357649789b716720fbc38a4d5b8b42166438c4a218c9228826acc30705a9355e362871b0831355610282e69aa716d42964d518c963112593c0e1164d353e4f6866e964f2c9c4bc4d4d8862116a6a5c031027d3526245843108b133a60708a6b19d20b9a6a3c03107160fd412a4d458ae62afa40cc641103132863208ca09a871a6c5404d418712113269fc03306d134f6223844d08723112691c55f0ab61ff20fac1f51a4534ee2cd852295931af40234a6b959225e247cc00d002e29aa45fc593039e22fa0a5c14314c6181c17141498296052449282e28acf159c47c4d39861e0c343c34d29869e0d3404a8d288dc3075c3704ceb861233aa61fc63b187d016e130805a8e3f2a5438f4413880a104a54dc3ff1535276618589d897b7093c5ed4c6d800e31b2508c62914212ff634b8bfc86430c842e24af189062bc25ebc30b17ad34de31d8c5691ef159c47b4409863a10224fbc1a513ed32163148c8498ef18a463b446f8c4e11ba4f7c51d13dd0c4618a88cc842b0c4410a4bef8b762fba371c5b30dc52dfe15c8b7e80630fdc01848f98a1e23e266cc30919b134d615882c69a67275c1714b8d95a20d3c42d8b8d10b934c614588429a5f2e6c5678786908f16ec4234c4d82da313261ac63f0b7200540068c349a5b18f431f87929a5707ec4c84d29828e0622546c16d15192f5e5eb864900292e360a1840c960b15d449d8b8d010d09b61368b049a4f01440884d258b2624c2691c1e50f49348604883a89a2719b457a49f387ba19244f94d0f919a34260fa874699f707bc0f281f50e65092e141824a99f3295c1a74cf7839e338a626c17f0d8d11060f6891a818704646268bbd0186019c30d844117ad33d62ba821a99e715fc3884ce3856e27c266bc5b70c01330e13b85de997b16e43334c4783ca07d43b94a4d8c96047450f82f48e3f1adc526871f188d32ae132854484972ce41254c2f9682040a557c9d3086a183a552c4230bf517162e2866495131aa435d80469373024400f8b0a8fef18e4259867283ff2b646178b16825b04b441589b9106e07fc3e687f7094e1e7c18389ba8fef04b43f089b9106e07fc3e687f7106219642ce87b7060a26ea3fbc82b102e195432c86330c6a1fdc3db85a1162e0a0c5ae41ff825a1f8441589b9106e07fc54484a7094612743cf82ad102e0b1c56c885d081a0c9c5ae830b0f6d2a260ff882b055a205c1638ad910ba195432c840d0c6618d41938aa50f6e0c2c55741ff905607fc4188a89094e128c24e879f055a205c07a82c715b221744388b7d039e07740ea840d0f6e2c5c39186d1064e0a0437886e90e5a02bc05a80b119a20b9412784c5040a082c39d845d00960e3c10d857510052a260ff88311056205c5444b33815e1cea544c2ad058e2b6442e86550cb22df420686350b362a220ffc2ad1056205c1638b33094e128c24e879f15b221742068325064e2d743db81ff18f3186c325864919dd2d7656c8b3904962c5a599c81713622b6442e86550cb218bc3198635154a1edc2068325064e07fc557c79f02fa2d6c02d835483ff093c569873b00960e240ff440d804a1fc4058840c954b08f42d08b1695131c8c58b83270692345c36349b9825a26e43e68a5d861226ee44b8b9d05ad26e609687e113721e7c4dd8641064e0ca441582ad102e0b1c5ad80d110ba1b8436687b69377218441549b9825a190418786650b7216a45e788c91a1204743ae8477031a136a370c1d1137510361a6834f0aaa025412f840c825b04b43ec86e1105231c440d86310656269433884bf09760cac4db889b069e24bc04a826307de15e455746e1825a1b841f44951904a2de43d746e1825a1f6437089510f2e0ab4195885d0fe22ccc1a6834f058e02c40da825f02d602540688a3292a3190418788c90cca16e468146e1855a0cac23b881b0fe22ccc07180e5058e0d341a7885d004a097c04a8cbc87d30fa43e245ad8576) (ReplayFast.packedGroup 6 0x195458184eb14d20f9c319815107a909b609381830c9a1ea4320830f0cca292c244843917d212bc27389a1095a1cac35886371575072e3238ad30232368202cc08503960162016c02d04d92a862ce895a9467111c311810c943300e466f491584022452278c68d09e21a1249bc44b18b6319c312491583da0db2462cb7d16721ec23b0c7490ab61d022eec59d0cb1163e3218af28b1715c4110451b871e157c2a343e1828a30a20e5c695039620cc28d81f7105e07bc3da85d707c1072e0fb81ef0395146e0fb81ef0c4e20cc0e5c6951052060c1a787b506aa0a0c1428813150e30c40e586c70d661e7441080e115ba031406589d70d56081c17241cb8a361ed415b882903060d3c3238325186220cc417855b0a0a10dc31480f50b16189459d81cb0d1a0bec2e480ef1542150a2c5c82f07c219dc2ea8d9a8a3718a43da86950bae146c41783e19052060c40980f506aa28ec14183e1150e0d3c362832518621c6c323879d0d1a127c25284af03fe13a42cb8417073e15844ca8371154d146e2b586290bae2f240fb850f12d6251c37187a505762a3a1f0c34f09ce0c942578a18810b016404286690d2a2efa042c4370c5201641f087a90d2a1ebc0c1835510ce021419286f101ae334432384af118a11c423a867888c70fac29143e180b21a545e9869508c6219c67c834f02d20f82231c695064a371c1928b39150e284451d8695086e18a433480f506aa0a0432382b70c4a070c6cb84750b16146c33c85dd01de118c17d868d0396163c2ed82348cf318a42308d8f0735177650884370c5211c433c84d109aa37243148647086e0adc3128503089e19a43b089151ac615ac2ee85511b2608444e88aa4922b0adc192854505be081c08180ff003a28cc05780c51982245416a458b8ff61fd46e0451b8abe15846b1850f104a202c6e041c3880a2ffc2e8405980b2070c3da88290306162c28d882101c2204c51d8355050620fc1a7810301fe1b1c1928c31003a1e744eb8d99018a0b941cf86a90732081c419856b13b5162e0c188130f960ab41aa82c70506031c54386e110b9146e1a784370c520c946188647056e1a1434386250baa134459d8d930c5210dc312858b0bae146c0fb8571126d070e02c866903862efe5df87a90f5a1ebc070818301092efe5438a111476372c5df4a8786522a1a6e5c1831b9329a46e04bbf9036038450e4a3b82fe2efa0e1c059038618a451d8bd397a62844433834f0f8a201c63a8a8c97a728441948bd302fe060c3e288071b3d2f4e1aa828517a629a43784bd38f8a201c5e94dc78306295c1838d59190233020e1c0590385365e21b86290c8e0adc4848624838718a40e18a3b8f5e1ea44338b35064a1bc466886471475070e0e181690306295c1f0c3071ab226a466041c3942210dc3148355069e0a1419283290c8e0adc34286870c4a17242eb85d509a2140c6c983e11ac6365c08180ff003a070c43d854305b2081c20086c704961aa431a8da3816a183a6cbc6290c8e10dc15b86250a060c9434285c905be070c2a24d63904e203c6e041c38c8e0adc31486850baa1a1c2688d930bae10dc312855903862cec28d81f7126d2cee00981cb04860bea49bcc651ac5070e31486470d0a17542eb8437056e18946d181c31ab1016602c88130f6a365c3e582ad1416208449b816d02fe0b1c067885110ba0c9c59d4d9780b21ed45058d969b8b01240ac4d9790420384409893702d205d43ce8c31069a2c9c4bc82e7107a0a0c15984af151a13ec375847f1b2e082a618c325060e356464081f4926f2084070881306aa040c07f834f050a0a0c00e832506521acc3638d9913ae0e7c1728399040a24dc419838f040e117421986aa80b3282c02c8c310f521e843d682ad01c20b1c067885105ca21741938329036a2c2c0bf808498eb36ac0eb8b0e9863137c3348c3102da05fc63a80e11422287263ac8050f8628446cf4c3189be19a461880e106aa0a14141834f0652287650e84010806117a618c8050f862f4e1aa828505060d3c1948d9e80b3282c02c87a90f5a0384042816902ea2e563c38b859ab20c1c4d48cfa810b040c1aa834f01220c9c194884880b301640ba816d02fe137c3348b9b0109287636586b70e62287432a86531ab610c4245845a943b181431a84c308b502160428a11864e0a0c1a64085967202141e185a117a6284202ccc7317362efc1a7832706522ce426f866900b2164c2ce85a1010a2c7454881f70ae226fc4718535170a3112042c795169a038431a8431010a116a02cc6530cb2181431a8a110952362c070845d01fe040c22d8401003a031402c4a118f2a1e4407086cb172a116a505c473099a10dc462862918622af450e8a0b09ee055c1cd842b18ea28426e1c5b50c0137060c18355050a1bc44334dbf861607c4032828b000e0e1c01a87f3027e1eec0434dbd83e201943538a1517da16ac00640c386160afc0614dbb895e3342667c1f100ca333a4dec5af137936e625384ea943b11cc50e4ccf809e333a6dbc57503e60e044fc4db583e616dc2b888ff10be14d41c480569aa731146a94db3819a2b726d8c6150895314630c8c509b5f1c4c31a8b1a9b57274c6d54c338c7630ca6d6cb390ca6196430384a30e2636ae16380c71a0936a631a84a310a5369e0da86a49b4b074442e4da383ee)))) (q (q (ReplayFast.packedGroup 6 0x33c6bf4ccd8c621274251882d00b21f24407895d134a19c440f84e30af20a4454e87130ffe2e246d545f58f3607a43ee833b03d21f743b285f493d707a43ee8765136e195432c88351b36164c34b83010beb27ac2fa49658b661a744b2491b923620b2613c483157d246e392857103d21f7448d88330b6609c248dc1e90fba01643e48765147a129c5b88835199a1e02392c1e90fba1a7434b8833147a20d2135c2c7055e0b340c180ff020a0d3c1aa814d0122007c61341e983d201646b187c883d320d40f4868f04d62c843cd426b83d21a3c02c87c915b20ab44078861064e211c3d98b5b0dc20b120f4c0590f922b64407883303d21e6c4b7817d10c2129c5ad8b1d00b507a602c87c915b20ab4407826b0f02219c59a82c5058e0c9c14081cf018e1b843d9867706162fb40f4426b80b21f2456c82ad04d62844392891b149b2de4416491b80b21f24156880f123607442b889bf17560b1c37080af01621d241728513041614c429786eb188a164c2448bf29237016442e87c88e4b01644f287c884d701643e487b30cee21cc13546778f660c2c3b2806500c2019c6b88857149909ae185876517da32a42be81e984b616f42d58c4080b3246c02c81e9104e0adc6e040598e4a1e6c183826b0fba193415b87811ab221140fb8059105a19dc41a472584d61f740f488270c9a0adc6e0878102ea0d3c19588350e4a02126e0c481021907a615b81e90f662e6c169879b03ee129c2ee882c83d30c140f44dbf87de13aa6dec68f11d5368e2b7891c939b18d424e86508beb0d8c5a585db0bf217f434484af081e17d44e684e89b43109423f8cd484d70bf41354ccd854a1f8c34b888112ae0d940438169199a248a472c8e50f6507a644b81e905ad366e318833b10693666314868484d7225c4668b970e910926124826b0469351e473882c968f16745a3491b939220ca1eac3d510c107ee2db8d41110e1d240f5891a83d307ec0f4874896eb019409f467791ce2b3c3d942eb8c8220cc30d82eb08960f4c1e88d5f105a18bc3b2837107ea0fc462183870ffe1584329859d0f662d6414d81cf0c0217ec6a3867719850bae6af882d0c5e156432985930b3a1ecc2ba829b16ea0dc41fb838716b2073c1758d469abf191c5548571106a18645cf852c9703192c3248c4095172e045454cad8caa357c329440b855a216c65680f7081526e60ba80cd12ce0b1c1aa832f065a0abc16689b90209365e195831c9ac7203c5c64d518c622c365dd8b5716192e361958b8c9a972d5c5874c638abe0e3c6314d3b8c4e163a69ac2bf023237125b9c0c71a692506246860e887f19642ce86550c662c745b9443d887a119c4a084d1025903ae21f80eb08d9346e1b3835f034a234a689c60f17a233e62198431158e2edc69d4ccb823a04f46658065143d039e17282e1029a039a621c38306fa310a67bc24305e133c66a2857319c2251c0f3836a99bf11fc320869b0cbe265c2d488c907be005c006801506d20db42224cd79192111c660c6151b2532b60128b0a993b0b340668d1a99331bb41054c67895e2cba230c4610731236e0e781d911b530c63d188c31861318e0708b2715ea318c22f4c5b864a1552618c24f0616030c6de878c971f0c1c3c54aa98c923542477c6330b2a1942214c4290bfd110e324862488130b143058b8e863b18c44d2867115520d3200dc01b0ede096619587771719080625a845e8037080400d83090f05006e12c801a8403006c100878304b318c420486530efe164c2878565123908063208c9d0cca16e42d48c6f1232110a00dc2010f0614dc00d89c90edd080629b801b0ede1df43bb89b7040230c43b642018efa129c3b5831d04b1006e3be877711de1dac1a38201003626dc3bf8c310eda030c127877307122652618c49d094618c41398b390496325c271835484031df4477876b0eea1e0c320830f0d9a329c332876d0efe164c1008ae18ac22832477c77d0eee1dd40be8a3d10c20d543c186cd0eda080414283fd14b51b3632086cc84e30c0c64c420184e21dbc0ec82010efd09c667b878284031e0c1cf84df039e19a457085b303da15c430986190c3e1884289876f0a6a075c0e882010d3a0a9413885f911de10b403d89ae84031d343bb877118ca0e243f7849b194e1dcc257830f015e1dac355886102f6296a0f6c1ed040130766ac876a97e72ce45bfc65909461c4a2dfc30b1696089460e4443856e311c16a4201840216b43b941ed83da0ae4169420184020e24221894d18de16fc4e2425996fe2fcc12c877297e70adc67849d388fe068c6a544098efa194c32a85930b3a129c3b6876b16fe10244e9877288130c7465680650812055409f49d38ed60c7412cc2bb1089006e3be83470eee2dbc3b682590c0e24845dd84a713a61dac00d824f01861dca12ccb6f0eda2df43bb82c5058e073c0ee81d5186218bc31a825910a61f9c5f942598eee02bc064876b0616093c3b98dbf00ca2fb4006822d04b209442c9828117e62c5a618cbbb0ca61aac28f8da2985308cc1794c258ad62ffe3138c2497a7344c22f4bbf87a20f742e34b3b88b611640728a5495e719bc33a826115ed2a9e59c8b1a954b15c466b40b381fe040c00e80d5016a02cc30747a98306139c0a88a6909d6196432a83e70c6622821eac183094e2cd41308b1d0cb2) (q (ReplayFast.packedGroup 6 0x3c00c82330ebe0bdc51a8421179a0fe2210c011000e003c00c875f01c201f44bc8aef1ae6214415982b509c61cec3a98103003a1abc36b80d51192049c25381250ece0d3c5cc833b0ea90fe646483250022001c0078019143235f4119875f05ee01dc21f84210a760c3c09f866507f20f7c2d8806a8a7701f40088007001e1d1c09280cd17321d4a210c011000e003c00c8a191afa08cc3af80e100fa135c21f83250eb61d9c25384a3093a10843a3878d089a0cac193873b16ba1a34399830b0baa04fc1fb83de887f004450c8d7d046601f43af80e100ee06c403e84d7064a1d7c0088007001e0064210c011000e003c223842f08b612d439d83db8d2e1a1a119c03d007211a4257807d11322be4315862906e201643b484d912520f741ed89a5124a19cc33a876705c2180c119853b0b2616cc291876287b7184430b807f00220c94195875511c20bec17f823485ef038407f84e305d7337422d42438162116a119c6410cca1d6c0088007001e35dc1818753171a1e320fdc55902cf16cc45c40e991ce1d8a05ecb570ec502ee21c83de810707dc3b1407980fe0044187866505e62fdc5038c5f07bd017619a86fb0df21aac36f80c701b202ea02cc08300ba209c02c87dd03521a8403c893f08561d9415288d306c901e6041805d0902209a02cc7811066020c02e8827017a067402c88350ffe1ecc6a380bd00ba209c041819d0f02016441a87ff0f66120451a844d159a2d4c4198631024e203c3b28997070a2e1c2238887103e10e447c85a70466280c2e4866f0976357202cc05d104e020c05e819d0eca191c02c882d0ae207ec11b82eb0486020403c8343099e045c6c481670c2e238c07482fb03f20f6a175c05d104e1a5432387650b4e16d46208d9d09921854421868284871a5449d8a2f185a17e20fdc0830eca1ecc33b830b03e632a465740598f0220cc02c87c916de1ecc05e805d104e020c0ce87fe817b0d1c3c08059017a0c8c3cd808300ba209c2408243105a15c40fd42438f0220cc02c87c9101e07065be8b1d10b6217406880c9087e07542548852821f191c3428687021e163417982f1057e090a087c013057a090c17a40bd817a1ecc02c87c9149a043c041805d104e12043c088330eca357c4cb8887057a144c17982f5038208bc121888309f613e42f985ef0a5d043e3b28325118220d442b805d104e020c0d38481146102f63c0883301060174413876505ee02f4192848112ca215c0d384210cf502f6041805d104e01643e4876509020bac5048bd50e9223f415f82f305ea089405e8883021e021a4cbc08300ba209c2408d41110e1d2217bc2f713d620d4195899693d7017434a8826932f20d4460c781063a20ca387c495088d0bde041805d104e120438788c113d6265c17b49eb81060174413848113d6265e0d3850091831c3c02e88270f0220cc3b2842b132e0bde02e88270eca2a7c460849705ee021a54fcc4113fe08b467b470f9702020c02e882709021c3c27d808300ba209c24087651106089456582f28e1f0174413808309021c3c4f5c78110661d944cbc32510ae259618e88348e1f069c387478180ba209c34d805d104e190432f80830902265c2d488c91881020e02e882712ca20cc04187dd0f0227ac4168d97106a1a54505839d1b4236d404249eb92ca20cc02c87c900ba209c3c0876513d6181c3188835058e03343cd8871058a19dc3d981cf061634c43ff49eb92ca20cc02c87c90f02203c4f585930b3a1ecc14d8a9f0f362ae606685950b362dcc16382cd055e077442984a113612a7e3b2824f06161ffc3538749177a34d40338b8093d72594329883292cb0174413869b00ba209c3c080590f922c8460886410f360c346a180cd0f662b9c416408392ca01643e487810eca27ac066808293d701643e482c700b20ab43e4496580ba1a84413408381061e6a48dc08f07510dee0f8828a85970dec013802905951ffe18587fe91cb120c67048db823a308a392cb570e250a761818c10850f0d9c1b0829d11a507a62418d4480bb0a1c41980590f920ab402c87c900ba07a43ee887114a21eca143c0590f920ab402e880f0e4a1e6c1438781058a0b1c0ee81d5018e1aac5dd8b7d1b5227aa143c7250f360a1c0f487dd054a01740cd8b4906ca0c5c6cd88e48e4b01643e48287055a07a43ee82a500ba1d945b8878110e21ecc17f8d1a850f01643e482ad00ba07a43ee88710f661c9417f879b0fba0a943b287ff050e16fc2de85ab023a31023ffc24f16ea26a43a446f396e62c32361c8db058917d62c98ae089c3012c5d04287969616fc112813304ad017648d879b105a01740f487dd12ca20cc1438697106a1384638881e89c318c44858ab7136e09a4251849d153e1c42143c1e90fba1d94041405d8f0207a43ee882d12361e6c4b2883300b21f2440789eb093a01742c985b70f6631d45f9405d83d21f7448d879b105a2594419878100b21f2418089eb093a128c26f880f00ba1a5c41a8631125e2a9c54e85770af22ed455b84af103e10dc5f48c45182501760f487dd105a246c3cd896510661e044f5849d094601643e48b73101e1d942fa88350c6224bc6668325154e1ecc54e8ab90af215ec0b48b4b176a2adc12e84b909c2207c14887ff17122abc36186f30d660174021828701352a9e63a8aa69ac7) (ReplayFast.packedGroup 6 0xd4c04186ce81ab040402084750eb102ee05e82ad0ea6011c3af80111afa0174003800f003200f401c84af097210dc23a84710eb218ac02c80d501760ad415986070022001c00780ff020a0b6c02080430ce2173451640d5808e1d7c02e8475007a12bc01c843708e218ac02c8011000e003c00c80bd055a1d4c15a82b30c0e0aac6be81fb0d5e1b5c06a899513260dc43b3808313e107ee0088007001e032c01387470106356205ec1fb008e1d7c0088d7d00ba001c00780190eb610dc23a875904ca1d4c5c482f7017a0b1c16280cd0e8e0c3c3b383b90766193c553830b0e6502f6023875f00ba11d400380bd076a16a42dc85b307be0e2c4a643b5808e1d7c21b807d007a00e46de86650c2231f205ec2f703f600446be80470ebe017423a875904ca1d4c5c48437000e003c00c875b0ece0b1405e83b30772193c55383b4877300f400880070072003c27389b7095e1cec3148470876b2dcc3ad84a3093a193c3798763153a25ac2bd857900b2183c2af86c90a8a081c35743b396e600ec01b875b0022001c00789cd0ca619646d6863309461ccc3898b570ec60a6c60640bd96e61d6c0088007001e164c4e686530cb236b431984a30e661c4c2db80bc85ef0994439875284cb00446be8007001e006413283b30f1a0ee40fe8307076907f603e80770362011c3af805d08ea10dc0088d7d000e003c00c803d00720bdc23884af09b234dc3b38b030e8e04fc4ca83f7006207f403543bb8656219a1dcc3b30022003c003878d1afa006416b8011000e003c6ac83b586121d1c1ea87668767099417e82d7048f0bf4023875f00ba11d43ac843700fa00f401d8039039e0d4c17b847109b226541b880830eca175c4da8557048e1d8a041c1cf11b2020a17bc1cf001e1844315805903ee33ec3b189310b261674332876684cb011c3af81fb0022001c00782650f1a0bdc1a743538ac2020a17bc03d0022001c007832b0e76191c3148d6484cb0bf41e880470ebe017423a826485b300ec01b82a5042d09960038995115a0e2a0fdc2650ea600446be8007001e07ea132c0111afa099407b885a84cb00446be82d90ea6099407e885a84cb0044003800f003235f417182e504ca0b643a9816f0302040406780c7166e28b216cc007001e00440fdc0190177060c049c43f0ea9011e0088007001e00646be805d089e121c1d980e1008e116c0498103000e003c00881770e8e1cec0c18755187e1d9c2718181096e03846b7892108d20b92049c011000e003c00c8d7d01c201742278487008e116c25b884106a60ecc39d839f017625e442882e70c0e182c15982b50ea60b641da81fb0dbe28b43578181125a024c36b84eb01661d5425382f70ecd0ed61c9870b04150b6601e803b04121d942b68b4481770044003800f003235f4070805d089e121c023845b095e0d4c1d9873b064a02ec3b286271b1d02ee0088007001e00646be80e100ba113c243804708b612dc257884106a60ecc39d875b03f602ec3b185050dbe0b64172887b05660ad44eb8269145a0eec62688f285b31414192839f0eb6099416c887d0c1e060404984eb0aea0ed41b885230b26193c6de8766876b00f401b83b91b621a1c2f4868c817701742278487007a00dc1c085730772304c22585a7083602ea0fdc53700760044003800f0ab21d8429e838105ca278c156875310d207ec3c680850ecd011e0088007001e00641d9873b073e0384217860d12f20b941f084b708a2011c0c080ff0206007404984eb076a0164103867b0ec21b2e1c0844a8cf71824217875b15ea112c1b883810ec624ac29183ef158d0ed61da805c808f09943ad86c50d7211a407f8103003a011a234c75b04ca1b2c37e818306690f86306897901c20b9413284330c1210bc0088007001e00641d9873b073e117c234853d040e14ec1f08a2d0dbe040408180cf004a009c33d46df803a007c01080ff10aa19ee29381830ea61d8c3aa85f385fa22b21f0ca7107c20074544453b830230ba258c9310052148a234c05d0eca0ed62eb8be1076a112a1d9c0e1096a080422d860d0c0a0b9455b85410b921d942b68be086a7038401d86190c2218bc3238769156e12d410085c908b60ecc306805904671504172405d8466017431786410caa1d9a02ec233002228646be8007001e006401e803900ba1d7c23484af09ce05a40c181770eaa1d1c258862906020d4a258c03d007222621a9c929027101761198011143235f4003800f00321d6c070805d030620fc44980ff0206139c275801d0962024c2f987530a760b9c699835304be1b1a29dc325064e0adc3d48767119201e429d45f38022001c007873b10a236cc19387470f521d9c2f7c30f1a6d01760088a191afa03841198007001e00643aa843f0ea60ab442882e504ca17bc2f98059040e36cc02e8433077605440b784e687771d6c4a9833503021bec07f8103003a1aaa02ec0e1055a0b94103885104ca00f401b884108b60e3c25b84b10eb201741dd87630cef033c56b45f38022001c0078019143235f41198755087e1d4c2f7873b0bae189c01e803b1212155a2f7c85101c20ab41728265096a0804199889309ca116c0c0860508622adc2e485410eca104c52a8be1074223d42b18762887f0bf460c4421871e01621fcc8c902490bde349894a8467004450c8d7d000e))) (q (q (ReplayFast.packedGroup 6 0x16e468184390b662c84187811d1232325434785b10aa608d4470816509b516c618785df129a2fb41c18030864320a418786410cca0c842d887c9189120b620583f70dfa1d642a8482780f207f4342881f98d21bf2407c6e505e91ffe15283030f351fbe15e8c02881b0c9459140bd817a10323f6c211010d1fae021898282bf004c114824f02bd1f8e070824d08b50a1e21b82350c49001e00382868fbb001c69a47cf800e24523e4c007199516fe00385be8f67001c62147a9800e34fa3cdc0071a35108e00384228f03001c5824769800e33fa3b3c00717651d960038c7a8217001c0854763800e283a3b0c00717f91d7e0038bb08eb7001c5a543e1800e0f823acc00712751d5e003897e8eab001c3f74753800e287a146c00705191d4600387ec86d3001c1b4436f800e0dba1ecc00707b11d3600388d686db001c1b64749800e288a385c00711a11bf600388568df3001c48146f3800e1f3a2bec0070af9056600381588dcb001c4694213800e084a043c007010d1b7e253898e8daf001c46746cf841e024a348c31b120a29fc333467b870e0fea316c47508cd18ae5be8b7316de248432a8659058a19dc31a8b308c4f2b3c04245e9861230422efc0070fd517663188aa68baf176c19e86888a6f14dc661405996c6016200dc01b00b1174e69d80588b1f309402c456d8b1e01622b5cbff00b100b629b802c8ad3225402c4567928601622b2cce900b1158e5e480588aaf159c02c455399fa0162097c12f00b1154664480588a9f212c02c446f88de01622a6cc3900b1152e61d80588a7b23dc02c451797d6016228aca4900b1143e489805889e32b9402c44b792c60162238ca1b00b111a64ed805888a323ec02c4421969e016220dc96b00b1102e5af805887f322bc02c43f7968601621f0c8ed00b10f7e4da80588773298402c43b5942e01621d9c9cf00b10e764cd80588737267402c4397929201621a9c8e900b108461088058868b152c02c420f841e016217dc39700b10bde2ec805885b3174c02c42658a2e0162123c62700b108d63158058842714dc3f141fd8ad601620fdc56500b106be2b4805881d314dc3ab40d58a6e084a049c55100b1020e2a7805880ff154c02c407d8a9a016203cc5d700b101de28a805880bb143c02c40478a6e0e7201ec5370bbd00ee29b839a8073158c02c40378a6e18b2008c33b0c8e3662007c2b705fa232a003c05d00f21d4c3ad8007171a1da2003c047007a003c0038abd0ebd003e314875f000f001c02e80790ea60ab4023875b00220b1400780931afa2144543817f064e102a007c0790ea60ab416281cf00ba0d54140803b006e085a003c05d00f21d4c1568047006e1d6c00880070072003c3a382c7171a033439d874d0c8e12040848169069e0c9403b8bcd09e101de003807700ba01e43a9800f00221d6c5c685d50e7501de02380790ea60ab402e8007001e00443a382c70eb62e3439d80cd0e9a120401b8039021205a41a78325010601dc5158647089a111c62286230c2a1d8c17d84f103821634186876680ef191c56582f480d70a5c1b1405d8eaa001c0078011008e01e43a982ad058e03543a38301034601fc03e8077027204fc08e80931afa03a4239875f10a20c9402e875100d621c41e983f70ec608d43f98c7915b5017603c87530022011c15682c7000e003c3aa80d50e8e024c6be8b73058a009407484730ebe038417281b513461b9442883250602068c09c811d00fa08dc02e8649045a2b6c3f989d30a3a0782074c011000e003c06a8747012635f418081a30272047409f807d00ee113451a891107ee1d7c1ef806b10a208b41928acb15b5024e240809281ab00dc01c80cd0e9a120446340bd82860d3a049c0370072243a03cc04700f21d342408a18810701f400783f880f3024c041875f008e137c0088007001e038415b80790ece02f41838305150e1d1c3a88175142228ec1a7832b143902f60238093056e01e43b382d5108a1d4404281f701d21da203cc34700fe01f4008800f061219046088691068a01e44f982f3108a08d2041cb87008f020c3a982ad058a073c16c804680bb04fc09c8067023a0f7a023c0830ea60ab402e804708ee1d7c24187590022001c0078019007a00ec3ad878d025a20fc06a82c7058a103419381af0ece02f43a3830b0ea22de43708763198e0e3c3b2862715c902f63ad82ad058e0b1441f840d02fa25bc41d84a7017906be3ad82ad058e0b1420683270022001c007830d061e1d443a38b5b0dc103560088007001e0064041875300ba011c23b875f0f1a20fc15684830eb203d43ad80d50ece0b1c162840d039e009419381af06aa25bc0c286c70d661b4c37580d3000602c466382e5071e082a0d7c03b006e1d6c14086f1043610540488559075215ac21040d5808e34dc09640bd96b6016a041c43f008e01f403b80370072041c5cd81ae808f0044003800f003200f401c8d7d008e1d7c05e82ad0ea6020c39d8629086e11c425784d101761d9c58187471ab2091c05e82ad0ea60044003800f003235f4041803d008e1d7c39d8629007210dc23884af01761d9c58187471ab20c1c26881fc81770c2469b4083817a0ab43a982b50566181c023875f002235f402e8007001e006405d8c010ce60ccc16d853b145a035400e80cb004e1d1c23a8d590eb2) (ReplayFast.packedGroup 6 0x6e009801b030629a402d80c30f3e033413540c38026006c09a818314d2016c06189b903821b343c340c393721e7202dc0130036060c534813504b220dc02d813504b204b43da830b0186093c2ef806517da085c006822d00ca0c2c5ba813d022e06c4054884a842f09b4032830b070e2dd43f989950f7606c420e821684db186c5c183870895096612c826d0d9a1eda136c01b04b2004c0c1834f064a19041878a5f0cca2d4441885a9179e21c41558bf684b3004c00d81c10d9a004c136801a8383060c534805b84e6219c1aa82611b06060c1aa828514d209ac0678d60803704d409687830f0a006c320805b0ed60c3c3668665194e1db42c98c2b0efd016e09680130eee1e1409a8783003605f45bb8b5b10c225bc139805b04c21294366876d050a22843598af70b96142c1fe8ab703ae2aba09ac12d038204d412c878484ef26dc24e84a304e6092a09ac0130382219c19580130382060c534835510ce098413b8135050a367a09ac277002607040c1812d14d20d544338261026a1edc42480890616093c0618bdb0bbe06c40328117027909de0098ad90381085e2de867a838304b409a87e10fa6004c3b88631154e30c20d2c725153904d632686a3025a004c09a878b0f3e24bc009876b0f222cd413985930502219c19685d916e635443c38799109202246098381070a10b4552413596e228f43c2412585fe063c3ad828d17f100b634b86f8803324d469285508027004c3ec802d003208543e24019826a004c3ec802d05fe0a5c0e0879b03261d940d28357044a0bc4016822500261f6417f82ad00320a5c16281cf051623543f48009024a126422541c1803207043cb413580261f6401682ff052e0d7400c879700261f6419286e5026a070659f877c826b0ab400987d910b227da00cc02d00261f6414b8127062e006409a835c803300b412783170eb616fc08c813306f600620acc1f30b6e15c412982770bf1012602481590271004e0168013159e1f12009c217005a07042db857103e627e414d829d002612dc07480d504a6095403d830b0fd10a7601681c103e615c44fc85b705961df414d88ff005a012c0288019049e08a43f48254842f00b40e081f30ae221aa0e0c1c1104902f6156885d058e02f417141c1805a0a6c4f2834705961df4096829d005a201c15681c10f2e093c185881b01ae1fc41728325040a320410b804b0031206e016830b049e32d437e8c81003231b4032828a8fdf15d45b042cb868e00b407a82cb0fde07c440d47ef859600b4185834701ea0b2c016829b142a1fbc40dc02d049e030c00c47ef805a019435382510b122fb462442cb94ae1e5c16587c5019a201c07f802d046e0d541a78261029a3602165cacf005b206c016877d05961f6414e864d0109043e34b8c150fde043a3fdc56f11b91ebe132820f0b1d079615c81e505a517c62338689007601e219bc56f066d0b2e165843f0f890c4e18982d0805b1ebc14e802d104a16743fd402d85961f1440d81f705a6188430e82b91082012c2b885310a5e088401687590be20fda463c1a51a4d1fee16587c5053a194c42a82b70c06120c16987fb039e327a460c5230a06141402c46f98ec20d7c0d286f890fb0bf43cd4857854a1e6a42ac767088d20ae2548d7a90370b2c3e2829d10561ebc473882503ee0b4c31088410ae2251a3f7c75b0de51c062b885a70a2228844df852d0876079c3d442cb853a1ebc326887d064a25442b887ef05961df442b882b0e02021440d87d90c5221740e789bf18a20f6c268885490af1ebc43e89510fde0b2c156832b0fb20b1c4f288568e031ebc43e89510fde0b2c3be8571053a193441580850fb21a5c3be8c630ff621740e78336859715c428e82ad053a03d4638881b008e23943fd855f071e21740e781d703a20b1c6638d050d521b444d1873f0d761c046498371059614c41e284a90a0626dc2a188b984d21742457c38111ca225657c80468fdf254414e87ef105618c442e8653039e164c20d47ef80ba15c41ef885d039e251c1cb89bf0a621fbc1cc8893951e3112441c51306dd21f63d78555040a2de4412885d039e15c443e87d918c20d3243ec55516f2209410282a513d121ee0e781e890d300e402e856a90af1df40668797060215c44df8bab10aa0f4446d4855989231142da8c12866f0e0455f889d08950bb612380790d0904d63cb86e5033e0ce419b8301049e018409a89d905da0064425c1f1146d210e02e862490830ae415d801890770c7c608483583261b5a419c2fb01d520a62d9841a8bdf01e4341455381c20cac5938a6b05ce0e342e482050a820fa60fe8092854711d41a9429d90520fa415188290fb21a7414e87d889b707f434e82a50b520b642fc4321890633c2151c34710520c8436687af09b61e5c2f7882b025a1df415185930b6630ac41244db8d9a1ebc1a384db025a19a42a9882503b2156c6de85b18b26283226dc6cd0f5e1df406684db0aa62b9c4124553986620aa26dc77d100e26e2190c829068e136c2dd8553105604b400d880713720c843cb45538d1e18ec2d844db89b60d1c6de882b025a006c151c553054516c612388268aa7201c4dc830f0f2d136e1a388070b2616cc2dc8d03104a136c3cb8553105604b44dc801a8aa71ebc0ec863f0d1e102c1fb87590dfa154457087fa89b7)) (q (ReplayFast.packedGroup 6 0x1bc1e08695102d01be037824d101600bc03985590ac2156c3fa8425076e0b642ff8759099e0fda1dbc42508fe01bc1e485ff0eb20a4c26583b70f660efa1e4c42508fe01bc17b83b7077e1c3c3d943b788fe01bc029808702b614021d9c42508fe131c17d84210f660eda039c06f00e613341e0881680e7100c200880500e6120422b4073900a01cc36687f480e701bc126880b084a0f0440b84cf00e61d641d9437f880610041fe424d80de0dfc12687f486ff11fc1c0856f12720f241f088b306fd0f2624a8444878300bc6c2424d80de0f041cf847308c2093440243c182521efc0fb875680df152c392806f11920f82037c06f005e0f041fb43c783ee26fa1e0c5a70baa1a242b8881e84b3156c039c50504b101be2a5806f00e3109427b406f8fea202c2a583c9078e0f04039807100de1be44888d8a8e4b107c27b46f98a961584366c40308020ffc22c83a3085e227a2a5c403080211cc240880508af1ddc1fec0e108bd0936126802f07be0fde6c28816859f07dc1cb416783f6017448e412f85f618b2055c4fb015613da017c02f1222059a017c02f08e6059a017c12f04da1efc01786cd0fa500be097826d0f7e29a40b4817d0f220c7c44b813f119a0b5c01786fe82cf04bc13687bf07920f1c1e0807300e201bc16785590abe156c3fa8a910702059a167c805025e100c2008456853b1094300424d8abe100c1fe86ac825f09343fa81290f7e04bc40b868f0c76091c03c8683059e0f24037807300e20f041e3831f169a0c543e9829d099a05f4534429d849a1fd409788170d1e18ec12380790d060fdc37c87770a96202c2b0829d085e182439283710a461d6e2c9865e8e4b253422484d709010a7614e88048df3093407a812f102e091c31d868f00f2209c34185b90b520f8421c84d1099215262438446859f04bc40b863b0cc604bc3478816825f09343fa81290f7e0c2412687f50a9204bc09482cf0f7d152609482b70f7d04be12687f5025e15840e781290f7e15244f38d0d0c0614942c983090cc20cac34e87d2825f0f241e383c100e601c40378a91049a1fd4094812f0f7d093637c824d0fa61bcc488407f84ca083c03f46f9900a09343e986f30deb100c2008cdd08b11bce241847f11461dda366c3150d3a198c31e86f2849b1a7412687bf062a1b3433186f38c7e32f41f046cd8d3a09343df8315180d1a8e04386d705ee17fa0a5c485035214020a2c14502951a861e88d52821f0cec08742898aea0a2223ec47d1065175e34b85d68d3715c44f144ff890630da00dc69d0035137e26f86a2890f137c243442d89be10b226cc4df09b1135e26f84d6802713fc00944f989f2004a27ec4fd002513ee27d801289ef13dc00945018a02004a0d3c1a7002506ae0d58012832306440094195832a004a0cbc1970025131e2638012835306a400944ed89da004a239c473002513d627a801288f711ec009447988f2004a242c485002513ce2798012885710ac0094427884e004a212c425002513be2778012899f133c00944cb8996004a264c4c9002513362668012883f107c00946958d2a004a0cec19d002506860d080128d331a8400944818902004a33dc69b0025154634c80128347068c009447f88fe004a008c6f303461a5c3ad85d70c8e2e4c30b8301033e203c2ed80111b21006e347869b0035152620184050c5e18ec337881687c3005c00a800d0dfd093609487f50a920934136801b07c2102c34785510df90f8620583430eb109361528549002604a43fa826d07c2093440b462b86061a7442b407f846a0bec03f45498252337c3fa449983e6106a094c12900260e7c13681fd0932205c03c8695109e15241cc839b0126186410883f7010d152634a8a0a893304a400984030802279c3028459170e2012094c4df025219a400d82a5049b36146868a690d3a0c940b4830306c504a613681290ac2202c12682ad10e6106a094c12906e210041ff83a2849b205c136807902520e7c1ef88690b4e0e641028c4518b63212094c2ad14d205a420183ff09ca205c20081290f221bcc3e988a30eee1264402824d08b1126623b8af888af11641fec60904b104a609482c684db100c20083ff04da18241fe87f50abe1ab440283a306e2107621b844a87fb09b4282880b0c06140c6d185930b66194c409437b890622ba0f0c85b058a00940f0429d8806100422c42718f5214b2136c26d1016156c12c426d880a100412c85490abe08143fa829d0cd23614138826d003509c62d9869d04e10a761368013053a1ddc45187d3102e1ddc00982cb88060ffc274816902ee1bcc3c8429d8ae201544f2821c85130a944cf426d8702368423f889484b310042028542842f29a45b484a3163101b60c18a6906aa219c03686590caa13ac5b4862b0c6a0f9c63a8a9c80db060c534826b019e2dcc1aa886704c2128c24e8daf0d620f34429897d18ea2c3c39886f50e8606d414485d100da024466885490206115c26241c189d6139c04c8b1283632df45bf4135823a2fc2096c769088d030e20884a309d5016e14d8a150d4e16ac5e7401b825a006c3b880c3058a04d43ef8b3f00b61e2a061c0c3026a006c3ef812d0ee2182c1618c9d0c82329c33287db0b2629f46298528818704d400d87df025a1dc459f878b059a016e320830f0d9a329c3d181d90fb5) (ReplayFast.packedGroup 6 0xb1443881cf122d1ae6000832b0d7218ac48a8770922f1f6c48b841a9227244c2734925840a0b7c5768092920f12b427346b9896a038422f838d00020b6c17282050a7e116c3028ab70b920fa229fc001096a1ae407082db08b6117c17286050a822ada16dc60d05b6116a0efc1df05c9116625a86090a7e11620efc1df19cd1de600d89070fb514fe301853f156d1ae6000832b0d720ab43bc891d8c82006c54047798ef2245618188e58d3a30423bcc7db0e2b006c42387788d73000419586b88ddb1d7c16a46b9939219d63b7862b0f71173e3b787bd11ca1f1a046c0550906044203ac7df03ea2552000cd73096a20f44858675124a039430286390c6e17241708459040a099c1c685410126104c2ac84e5011a100403a8b3b0e2a1ae437683eb07560114000820a811b12d448586390cea18dc41e80e5124a0b84133860508b2150420984e5040a17241c680930ab2173c5a083ab07d61c42045c08b011a13a2489c09709c9173e25a890b0cea181431b845907261c242e7490f8d3206a41b24905865602f2080c01b108d023e07f808f0201130626584c0915324cc2ca82c516b22bec40d45bf8d3222a2092c24f17b616fc099811919ca0492481cb210036238a47dc425033a121428048ed8c9a23b247cc6530c0e180c3198635058e148c32c80c907d61bfc5b648ed906e2dbc3db88ed0df223de2cd8595163a2d6c0d248ed906e24cc0ea88f711da200a47bc5610ca6181c30186330c6a0b1c29180c90dfd23b641b82370f6e23b43c280cd058e36dc30388311026194a476c7b7053615d402a822111fe073c37c883091d30bdc1da48e382521f322bdc6330ca615ec2bc88d08383195431981c091bb172446848db871e00fc4b9421d871e331c3684129843a1f845cd8acf0f3e1edc52e883702521e140ba8355150e2844142840516722c743e9840717b90efe2ba8425077d235e13381c28527125466441298faa20c44c081ef0f6e073c4dd8129100615845508309106d04a64c081291739087617e89ba801707dc005804b09c2087414980d4805300a401382cc91ab2f6c3db48d3864e0d32468c55f15d514b60d0808687e314b41f885f6919f128c24e872284b311e412c48cb8dca0bca45ec52f0bf209ec4d748af899217ba451c1f7173e106a228c07907be00e455984508673063c19c836284db0bf40874259884a133412c85d704da004a450c5751245227e192889581121e5a43ec38f0ab614142ce85230ca62df430286350dfe038c22e4807854a21f23ddc505100e2c4c3564249856e0d7c1b086d70f76055432482f112aa2334124419786be0d840cb86d69127133423348738afa17f2437c1970356021a435c3270b4d216621283bc90a700f403d842c853b15d414e484f8c521334343484b80a6086a424c2ff000e0d7c0d586e490832d5c28f82b10c1e02d416345cf8e7e173a419c3ef0af21532024c64b023a0122351c6990356065c3514827937e313a316c43910710ece21b823505f618b40d783b2904b06ac15483628bdf091c2f7412f846a10dc097481f862a0b5a0d8c3770e060ffa0c5c695050215f41a684cf1561023e047818a805f00bc0d8481b805e36ba13bc02f04ed069601781a4817b00bc05e4817805e32b2409c02f1571202e01789b88bb300bc2ec426b805e09aa403c02f19f120160178bf28feb00bc68947e7805e2bca3f1c02f14b11f660178d748fa700bc6ad47c5805e214a3dfc02f1ab91e6e0178d568f2f00bc6bc4791805e2c1a3bec02f18991dde0178a8c8ed300bc6944115805e0452370c02f0dc1092e017824a8eaf00bc42441ff805e07fa391c02f16b91c660178cbe8e2b00bc57b4507805e141a32ec02f0cb9061e01781868e2700bc6514189805e0622387c02f1775142601785088dff00bc5db46f9805e2c2237ac02f16351bce0178b0a8de300bc57e46cd805e2c5a363c02f0de11b160178ac68d6f00bc4a9418b805e062a359c02f14b51ac60178a728b4f00bc450454d805e2a722a5c02f0e290f3601783cc899700bc3584495805e1c8a22bc02f0e31101601786b6880700bc3634075805e01d2200c02f0d890ffe017871287ef00bc35943c9805e1f9a1e0c02f10dd0ede017897a8737107c280437f802a005c00685de85bb182c16e85468627182c16e851a859707dc45e426d832e021a132c5db010d096621381ab00250936212801280df07dc2d6402f88020ffc1db880b005e1fd42b083c906e20e8a017c02f076e202c037880505960e0c12c82650dfe04a41bf87768253120c443406f92d200be1e4824d0f7e09b409487f5035e01bc0178813080610145da8a69102e05a403c839b0ad60ab423883af040a0b9440280e113be1dda126c3c9076e202c03783c10ab215842ad87f5070609341f08a9500de00bc40984a70f220c4c22386f30fa50f861c18615087610e41b687b305b2158a1e0c3c906e20edc405802f1026100c202840107fe09645da83a3102e1fd403c81af0a9a11c41d786f510090b2e1658b8b0eed0b2e1e0881700de228c16587d2876f0edc3df81290fea0e042018291100a2e2c3f18776876f0edc1e4c4030802112c217843708b220121dbc40107fe0dc41c083890fea0f0440b824d07460e043fa855f00e60e641ef424d85760ae437f4073886e174c02e889280df))))) (q (q (q (ReplayFast.packedGroup 6 0x318c3b6492d8d2a01e4496832505da1a2430c8a3500b211fc230492d804a073c32685550fe208140da80b10da2021446181fd043124ae28d87ac8e2718a4389471f824e03d438f8c710da212bc07187ac84ff0bdc13f42658c6618d41ff41c9856a0722109c69704260a944ab888104ca17e20cbc699032d24a634c81a303d10fb61f683e70755249649787b6922f16d429946938d2620421e0c6530c0e0b1c06880cd01920f043b649138ade0e042418839127222cc21c86a1147d098e13185d091ef11cc57c48d78c8e110a131c26904c60d32380c5710c2a10e45f3870118890ac621b8473088d00a61628b59141a0abc158802919a522a64b38b9b0f0d226651e84809127186c31e863f0f66112a42cc47f0ff7197c4648a4a80ff06bc03f47ed8a261fea2b6c695109d110e34a82ec80ef01dc22141cb8c8e091c2b6839d03961ea42254779887633ea38fc19d090213ea21ac0b701c210d238ac69910de0d92389c473113105760ae849a8df315d437c471186e232320d3c1a71a4d1c1624a8b2c8df3015424288588dd3006c59046d9947a2082365c42d0bf91ae628d89770a1a1a92335c04b13a9170613385d08aff0e3c59488d715e915de2b887c68a930e3c5d3454191fa021a29dc6550ac2128c32985951152210437a453982a221d226ec473086e18a444944b587da0f9c1d14459859a2ce40eb87c4832b069c0ca808688271be40ee81d508250db621d836c884f109c0434417850a0a0c1fb43c18cb20f0425386ab090206cc22388871a820db2209c8f711f10e9606b87f08727097c3ab4379840a262a19cc0d713150b6e0a18756852f02543ab42438d561c4a0f4c47f084a14020c3c69903460a940a283390dca10ac27e8ced09b9023e0c38789055a023c16241458d323022047c1450ed603840c38789131606d43f88333066205ec568808f019e1bcc0e782050f160ab40f48103007e010c3c7847f1a8a1e644388787052e33d20f4c17b028a1dac07081870f121fc44c5833306622b4404780cf036a202438280c70d521ba410581e90de6073c192878b055a05a407e80970486329423f8d450f3221c43c382ff0d3201aa121c45f074a19b43c78af508fe15642ad8abf0f3107a60f4845f08ba19b43048af511a2156c1bc41e986e232940efc47f0899061e0c3879d028a1dac07081df06562c9c53582e70a820c720efc2b703f6077c0f48787030e0806473879c83d308543c541df92da1e620c3c30902f619ec608414582f6061c3c48145178e338c6848481110d05163ce81870f1203d40bd81450f1606a434c878b03f62fea0a2c63106560c7444d834f0ce217340a280950311061e0bd81870f3a077c482878a83bf06a4334892f03be1e1c14b82ff06ba120446386e483bf164c15682c5039e2de43cc85710d320a9445e8218830f03d4315817b0f160cac56880e503be006c2e0818683bf1c643c3418780361e645bc88470f0d05ee25a8075055a02cc07a817b176a28f4000832b06660cc40c384a3093a077a071c43301c6116a0efc2c5058e24bc012857908ae1b6406980b5048505ee0598075055a14fc000833106660cac25a87df0402077c17f8301058e0b143da879d019203440e7887103a21aac41783f703d205ec40042018a7e000419587df016601d41568765058a073c14a82db08b21fbc400838f0a360b7c10042db839e08ce14a81fd042208620efc001065614fc0ef87de830f244c0c384e683bf0c9460540b38a7228f425a8bb5089e02cc1cf8487046502ce03a8539016612d45da8631055a1dd40ef8459082e183c3bf842f0d95077e25a80b30eea000429c8bb5147a077c489832b0ee21dac0448393093a18c41988333035e0b6a1c9c38d19b6316216dc3010b92024c16d84e902d204e408b87ec85b70b6c20941df86620ccc19584b503be061c4d389a1072502ce25a8539176a000422780e10166116c1cf842f0a9114e629f8001096a113c3c180e108b610bc3028ab701660e7c2a4440197361daa16dc5790ca502ce25a80e10a76077c22f407580ea02ca0efc4b505b60cc41998a5508b214e42a081de80eb100403a44ff87421392200c4010a7e000419582fd147a1f7a03ac4010a7e00041958897147a01d2200c001065607ec2008b9b112e343c4aa4233896a000416d866b066208cc24e84a3088e10bc3568cf30c1d1006000832b17361e2a0fdc2fd171d02ce29f87cb00020cac3dc8a3d0f120c0429f87cb03f61ef43188ab700020ccc1988a3d0466128c24e878906560c9425a840109d2105435885a70da615fc27f876f01c202ca27fc7b90336302a200c00106561ee41928169181508ce000833106660cac25a89fb09ce244c2728579030e10440708d4d0b4d07ee29f87cb073e07ec3e3863100020cc419984b5156e08cc253849d09461e2420b833108021c4220bc4b500020b6c22c855b03be0b7c2a0845e88030cac3dc83010b920b6c2bb85cb035e249417280e10ede13fc5c587b30ea201221c9c4b5080210142d3871b0e1a172c20b839309d208040708186846723bc4fd89130b361c7a0fdc51d073e07ec29f87cb0c62000425a844f008e173c07082db08be08cc55b41fb872e07ec02e8381128e079c5d4874e8a7f12d4000832b0a7e0b6c35c89171a3e07f438a8778922f0c2418687b90f46) (q (ReplayFast.packedGroup 6 0x2cc3d389670eda120c46441bb837636f20e3cbc10ead06ee320859314ee16a452580b308721e9c416855b0a0a2bfc22541a597361e820b9c3a5020d030647786510b36115a01bc02f0eda069415887ad01c20e740818169006e05cc5ca403781661ed401b87b1037600bc3b681a50b2a0ac43d680e1073a040c0e5859b0182071a0e5c7ad01c21ec42b0816d02ea05fc3c38d6b056e04846ac87b70afe1de40e5439d85621eb405987b5006e1ec40dd859b0b2a0694060802f0eda010c0e3855304bb02143db41c78f46230c34c8767088e071c43784ed09e609742eb85fd0f6e17243188d4e838f0bf41b341bb81661ed4017876d006e1ec42b088c5125e194c30386030c0a18d4291837106e623dc24a87ad0e5a03844bc845b02a2130a0d2c7a1055a02cc3da802f0eda00dc3d885610376166c2ca867716e60b1432d851f034a0994307848d0ca906ee3da87b10eda06ec329865907d62c420ddc7b5118a194c32c8b3f0c6a152a060c02f0eda00dc05985930182171c1fa87b511ee1eb4070892f0f6e191c63185ef05da12bc192883c82430cac45440c18f6a1a5449240b3805e1db40e38c110166006c3d040b3805e1db40e38c1101821eb40598d370f6d02ce059867a81830adc017876d006e071c3208665073e10dc02cc44b13a2205416a4037806e00bc3b680590896187c21d8439147e03043e7891681830f043c34059806e107402c40738a260af43124059806e00bc3b6844b085e185402c87ad01c20e7c1cc898b08ba08141c784f080b310ec31181270f4235b402c4037805e1db41cf8389188a01cc3db80c10c2e18441ce8037046a00e43d683990aca02cc192832b0f461a640c387870792246417a82f3104a1ccc09081ba87930bf41e0cb3f0f41061e1808186806f1ed430b8037005e1db43db839f07820f240bb81830f0e1e8c64a8301095e303c5fb43c98f6e18c424480c307921e1c64a84af134a300433784e90666172c20a8a92879328f43db43c1887211cc263874901de28921cec0c10c2200bc3b681c7194d030621c8389005e1db43a980c10f6a1904312852b070f19940e3ccd9167e34e2060c389087201cc3db8753091214743188aa90c4a144c3aa8a25095e195432988330cdd02ee0708b2e80e70e24017876d119201cc05d8247127615443d1868f010a1ed205dc6450872132424d87550a261d4449b40738c8a10e41c4802f073e121c26886290936359401d807301821ccc0e3886880b31f3c16a402f80b21e840178c710f5a0e1c0bd80bb0f6d0e1e240867b070d0166017839f18e20e643d6891d00361ec42b080590f6e14fc2408387946a1fea02cc8eb0b26292c4a68371118100be63887ad01ea1ed41e087b1070e0ab442d82c5004a07541ce87b7005e081402c853b16fa18d41e487870da2004405887a30fe20c94193840a879300945d780c90791016663887ad0f6a0f043d88387055a1584162839d0f6e075442d8025073e0e6407a8481121211341b88695036e01643c3838f019226ac649439d83aa1584318892f16fa147c3fa438798e21eb43d083870e261eda1c3c7a107821ec42b087b518e21eb41cf86b9070e14144bb838f0412081c2a1876708960dc42938523074e249c47a859b003e1eea1c3c7a107320adc1c383d10872112c5ec838a870f1e8415b86470f62091c38f85d3073a112c3128a3f06e2140c1c385270e66073c2d6471f8c3e01621e0c3c10f420b2e28e82b705960b4a389c17b0d73120451943c18f6a0e7c63883990f5a03d41e087870e261edc1ef838f10ba216c66380250d711c4e156817b058e241424087a31a82221c16286990e6600940d9871e878331c41cf8399078200e41ef87b7147a1204223844d119218541c28567147d0f0628e8c710f5a157c1c783c1163a15ec25a854c8b1f0ab43da87a308260b1c4828787036e1eda2bcc0790d1911a631484cd0d2a2a8c03c872518ee28fa205c39f081601e40fe858f0126186430f83990cf2111a205c1d508161eb41c7845d086624a2205c505073e00ec0ea8561055a18a420586970d2a216c29d87a31252206c05a86330eda11dc44484af16ce24aa205c39f055a06dc163402f8aaa0c94205802f0f69102e2b0801b0c76102c28289770a8a1eb42e48d98805f07740ea82ad0ac211a401782c70a7615e4319863511f22d6c1e44469873e15544c5832501ae118401d89770e261eb2230c69500f207f43448469099a0e62017c1cf073e0ab416380250392155419284610f6223140ea853b16ae18d41e4802e92530ab41638025024e206c368446180f2091c01c805d07be26fc628882719060e620dbc7a7055a0b140db8929048e11841028555064a0bb430c861d0c3618bc49b853b0f61118603c87a710d21ec429d81fd0b1e18bc049890908c217ba494c7a7055a0b1409389290f5a206c638876c9257183c31a85230b36193c22b865d09cd206e326808500221e8a2bcc55f055a0b1401281c913161b4435580f70186099440d86530a1615e42a24929804a318c1c78cc70d731b440da86b8836f00940938695125a24a43d3803b036e0c942aa87f1036a035c05887130da2087663187ac836f009449d821d146a06d40db884f125524a634a864d125223ec3d1893f810a1db210ec93b146a213c3d68c63043924ee23984810f5a) (ReplayFast.packedGroup 6 0xcac471412b864a1dec05c832b086e1e1431484cd0d2a17c205cc4730ef502de2cb859f0929008e011886103720a0c011817d04ba02dc56c80b8816f1584282809b016e05c205cc5050ac209741ba81b905060a141fb8403004605f40de89d7080a1cd41b985a70b2e24c40e9823b0d560e1c19584c509d20e842a181bb016a02e409541bd8a0a15840dc82850506101439a802302fa097452989770a8a0e841a884e90cda13120dcc96f004505c61d085428047158401182830a0a0cca011c02301160d5456c82850805026e04d84ea80471584282825d06e609140118543074205c41ba89d70c1e06f424a85970b0a15744988239039e2ce459a82da82e31c840dc84950c6618dc25684eb09ca05c432e8a26837b124424684e48373124c24784e4804709741b9839d048a0dd401183cb06a205c40c281830116070c37886ef096618e433983490372073c0ec82da837314141118241037a06e43078a53091a13fa1a8c34f016f02dc1e583290656070a05bcbc1082a026e24584e8811705c40c28402804709741b9839d06a2165c12e8373073a0d442c185cb048a0dd449881d301161b0439084ad1782008c04d8171074a139a04dcbc10d52172c2028735098a139c1a489d71a6602dc0dd408b8e5a2b64262840301160a140c284151682026a1d2c151069d0d4624a84cb06a21cf439582850ba212b464d85a6873b08dc28e859d11ce27344628292848b09741b985050ac20e3c4bb8543134e099c391856112ee14141c7854304ce269c12e837506e609141428387036a24c42cb84cb08ae2c4c395865d120d0e1e1c7854304ce269c41f81ff08061aa44eb8433037509162b089770a0a0e3c2a18267134e09741ba837306a2165c2c18245107e0d540c286f086a3125426584570e7a1cac32e85d1095a0d445e0879084bb14142b085270a46073c0ec823d0b3a165c2cf825d02fa060c1c3849505b60e3c4d342db873a226c16d439d873a1afc3ce439d873a35643e5439d98e21f0c18f8d10870f06140b88403066709a41a642db8f061e143b7876b0d1e20ea134c2691955097628285610a46149c11e8354843b20143298d050c0e071e0eb82c48383064429641b78b6619040db865e815b02b421641b780360c243dc41b383ce1fb203ac0750f85069600d865e82df0c3c0b7416188960584226416f91ca34543dc801b1821058621b848681bb192415e8c28806f05bc19980dc802300443d08037087e1e8a0a4c2fd049102ce24b816109ad00be43784fb0a02133c2134011855a0b140e782c7005e02cc3db80370f46230c2ba8b610eda03340088786805f02cc3db82ad006e1e8c3d381490f6a1a5c017876d058e03340db878682931e9c05987b7006e1e8c61f878710b603341ce40b3816605243da80370f46224c4c287ad02f61a7442c40b382921ed43d381a5005e02cc3b6863d070d06963d381490f6a02cc1ee8a4a82930ab401b87a302421ec4497885b0b260b140e78025138a0e141c483810f4e00bc3b680cd018e1e1c1808c2302321ccc0d986a482430ab4318892f0b2a166c16289b71082147c4a083fe821b1a5447d403782921ed410e88c50242069401b84a3093a1b3201bc14902420d540b481c106561edc3238037043a1ec41a38695021a07a42ad858f170a1e820d2c1490f6a04841aa821d118a070419587b7064e00dc3d886550cb218d42cd84950d9a1df434a876d11f60e92090c1490f6a00dc0e0832b0f6e02143b683490502087446287b1005e1e9c2ba812100aa085c0d2885b10ba2d5c4f2886d0391070601b8b9b0f4215543f8834d069e097c04a82da806f08740a487b50f0e2c7446280370f6e0cac318889b136e0c741a78ba3095202540b585a6806f05243da80370f0e191c31481c10f4e071c430847308d2133401d8888838f0c9419483270ada129c0e3896e838305243da8787043a231458e8037073e0704253817d09d619641aa83e701321f8a0e0c4750187109434a84cd09ed00de3d680c30c361924323864b0f6e05ec01b87a70f6611fc2224121884a1a54491819503d10436192832b08861eda061c7870f5a030c3d3821d0f6205243da83470242129c25484a108fe10940e0832506560ca419387b70d2a0bb40f484f70ab6056c46284130b4e1e8404482b7021a06b20e0c1490f6a129c212847f069e05a40f484f90d2a12bc4d287b682431eb406187a702921ed410e87b1024207041a7896702d202343b641c182921ed4192832b0f6e1a541768085008e1be43b6412182fa2ebc43083550b360702061c1490f6a0484253817d12de218406181c1864e0702090c1490f6a08743d8856108261e8409087b7056e097419288a90eda1204086412182420e76017876c84bb1a54176893b18c604343b6421d84ba0e743b683c10f4e0f243c38967064a0cac3db86470d2a213c10e82ec879309740d282b1073a1db43d680e10a3a2dcc42e885b131600946d343c1870209740ef439d873a0e9601787a6873b09742408839110e187c190425d82921ed41ce87a7005e1db4433832b04b90e760a487b505221eb40bd87b7122624fa0e5c47f0c5906ee2c08ab482a7172c2d34149837619ec00d87a10d1e1edc1958b9b10c21e1a06ec0dd029212e40a9402186ee009c010810483772c843c381bb0f6e0cac5f185a91496))) (q (q (ReplayFast.packedGroup 6 0x42280c9ff002113fe5148010851b0a3400844f994a20042279c9ad002113c611b858c898f15f400844bd9322004225cc8ff0021080e11b820280c30184008405f80be0042113c22700210a3e1478010845b08b4008422b84560042259c5af002101960328010845308a4008425584aa004212bc2570021019e033801080c7018c00844938b860042129c2530021096e12d8010892316ac008447d8b7a004223cc5bb00210c16182801083e307c400841e383c6004214dc29b002107be0f78010862f0c5c008430b86160042191c237064511c6593838d0ac911662d08d0504c90abe1578458880f0e04497859317ce101a234c325112a1b92128c205162908c615682c5163e0b1c0e880c710121f4c10e420d88e6133427d41cd959e00420c9c33b06bd042e28c820d04620732040c0810326042a112c225002101fe1288010809b08d423e82fb00aa06bc03f804d0e9904b6096801088cb1dac070879488a710942b78600832b06541cd445195160042218c315112e311c40f4115822a1dc200cc5750032073c4254419884a06bc35144098ab6008c0ec802887e30e3c4ba43af807216d41f842a1854200420f6c695099a17ba0dfc1af08e1045620c8783081219a40df876f00362c843b58c11022a07b43bf41bf88321e0c2048309037e004469583af064a0d3c0b4817d0ed6093c4d485de875f06fc0088d2b08321e0c18482b70c82282417a85df024617144ff41bf88321e0c18483af037e30421d7c4190f0619042048bcb07ae1daa0dfc23708321e0c18482b70c8216a42d985b90bc617b43bf837f123210e42c982d519ae253402c81cf075e1ea449881bf0125109e2d4841d8b720dfa20cc63119621022205c32b069d09de196863104ee205c32e835488130fd43c18631065a102419587690ce50cb63188ba3065a0c72204c3f50f061024318832b1b2e226c1a78ba302d60a5a204c3f50f0618c41958abb14220d3c086816b0ed1101e23f883887eb19041fa877f0cf62a021fac67b0cbe164c2dd801107ea17a43b743f583b22834204856108fe1dd2186ca65002104563c2817d06aa09cc1a7832d06120c343b78011050a04520f6c1ed123a1dba0f6c1f703d90f262db801087831d4c31243a9911600421d2c67b0cbd0bfe2b88d06853f0a7c17f8362829710940a541eb83d600421d0c017001a00541b541f383e600421cec5ff07e610b458a807b014e0c6648080d485b7073c60e4147871e1f5a061c1a90aa20d92009c2370c9a1ee400983511422030c1a78147021a02142a987cc828f051c0a1883c821b0d341428b390e32101458e87d3080e115a061c7b900260d4408687bd16722844192832b06521f34323869505da157c1c782630caa194c6a485a10b4e030c04bc0971235098e1c786030c0a277428d410d8f722ce40098351089e1934508810d136e196416d87cd0b2616742d086350f8e125406186950efa11443b780470df104363dc835108fe098c08684a90f121efc3e687b906a211fc21286950a0222840e04263891e194c2c9859d0f8e229c45b410d8f72284459c8351092a132c39580c30efa1dbc13185a7049605e444d8789021a1f32131c16b0955030e1a783550652092a009c7b90f8628441318013119e11e418c892f01861f3218cc59d05221f1a009ca110c9a26dc32c82db0f9a164c2ce85a10c5e18d431488a70e461a542128479099a1a1c009870b0c01098e3dc8a1104c62c7c18c42638f72098c1ce87cd0f8600ec26e439d865618c449789a5113626dc1a78a630b42122c12542638f7a0e743e387b9046e19346cb87cd04c602143b7439d8f722ce43e1859d0ac2194c30186350a460dc41b981ff11ed098e07a87b91b2e1f343e1839d064a0174323823507be15e433c84651916098a1cec05d0a3a0d341a785770ad6081417382e102860ad436d8416870f1f1c2b087bc86a32c7c199ca1106331c8c2518d7a8627182435642db8caa1f2a131c4370c8e145c14382bf0e9d09763238944848b0a7c008424185fe004211dc3690a61088e466822284730c640084223912e34620e1c59306e2307a0dcc0cd15cd05c63ed882f0f321a7434840e580860ea404b8102808b008c2828561050605c40ed81d3047a148c2b0838f06e601141d4879b01ca10640a8814f1a661c72022c5610a0a0e3c2a1804501ca06e40dd831308b906e6306843308a61aac171832907ed03961c786ad08be10cc35580e507ed01161b9838f0d8a011456086ac808b1af4355804501b611720b8c1b902e20dd41b98283071e14142b0854312620ea42cb8223008a08e44f6826303861cf425e80b684730e3c356845f0862037c2d342238b2e0dcc35d86bd016e2b0421886ac837314142b0852682e3008c1b984190e361c5c38e8283071e14142b0854312621e6c2cb80b70ba212f431c832f0ce504ae011834f02e21a540958561071e14142a185c90046088c0dc863b11d6164c2ae852306e2318c1a7876f064a12044c48684844715842ce895b03a621f20dccb790f9504ae011839f069e04ac0dc82231046239c410867b1642190411c879510161f0a111c023046e1a543238b790f86088c11cc3090cc5088e0428820837b11cc44441b980460ac2095c03b02560c940b881b909022de451987c2837311ec31484cd08ce186c2b6417196f2) (ReplayFast.packedGroup 6 0x5e00b841f8faa1e220a7c14f08b90c8e6a4854b07ca3152160c6ad0f1d005e48e879d002e0d443c540178f16005c1608c75060b28443bb42c18ed612042b88d41110e1d1c28981e71192209a0c4c18901bb31d41fb401785822474191878b069e0d5419283290ae2105c63a876b0902350444387470a26037435088c9002d0bb6141841718ea0432138c3050f120bb420f827103b21e6402e8039128e1d1c0e7841b14ea209c191855c84e31e24162860b04e21e7432085190036197c3cc85930b7216a42948c530f2514663c482710f3a190416282ab06f2210c1b6838907f109c6162860705560de45b786530f32164c02e8c790c4a00e420d843b04e10bb6182878910ba0c143c482ed08df04043ce42ed860a1e243c5885b039e365c23780bd0f3e1e64192832703aa0bb420986eb16ae082c0e4446f883e017401c84990aae16ec4a3857f0b261e743c9836d125e194c3cf862f048e0f02228c3c90835107e3c583050f121ebc482879e87c311e42c143058f16088c18283090f3a365c3cf8b390c4e1dac35c87d5163e1e645fa81fe854710dc15143b585ee08941da42ed8d2a01e4176846f0d1219143c984cf08fa0ee620f862c86f3091c11a879f011e1e52148c29b0539053e0a7870482971a640a5421d868e07ea016c761106a00b20c9c5a5079a1ce20c3c2410325036e1488831030e08740bb879f03061f8406d883702521f3411885af0a2d0a460c3821d02ee1e7c0c187e101b620dc09487cd16de049210ec21d1062036c41b818702d204a43e682910fc205d43cf8b6f11a90a4606d883702521f3410e8831030e05a434c8379028a07a4148437982521f3415682a5043a061c19282e301ee0ee2148c80318ba09020f5c1eb08a1087607a8291030e04a42b88bab0f9a217442d81cf01ee0de405240db830e240c3cf817702ea1a7c32087e102d213e454081e9129620c440183e10f99031606d80c501fd061e4718187043a20dc5b8879f16e614643f0880d163e077c09245178ae20a942db81f3062e0f2425b83851382145c129842d0a6e17ea28cc187043a20dc5b9834706aa219c269826b09be0a0441880cf0ae2085c2d785b703e617141e48385117a213421642179672341410b421d920614620efc21d1672341422c86f4834b107c6e1418783be1f840d280cd0f3e0ac40c341a583be1f840d28831054a0b340e78105007e162a0efc53f03be200c1aa828505062e245438da50de514fe0d2883103be200c1e4857d0fc20d54140834f0a7e03343cf830b049e235463c81c10fba08942ef806504ad15f60928519967e1e7a0d2c1df100614740d287e10d320f841228519024a1e7a28cc0cd0a310f862b081d918ba283441b890d060626320d2c1df07c2200c2b08355069e15f40ec8b7b141a20dc4868593034915f6192853f019a1e7c3f9830b11aa17b45fb819103820dfc11280670af914fe130810514e2010c3ab43e19006158428e837100622d640e781d907c2033416381010c1620dc409852287c31e7c185824f0a7e2fb402d836887731a6428c41df873e0a44418857503be113c1d9855b0a0a2dcc01481cf03aa07740ec86a905361c1c1c888850a8d077e0ef882308fe109402383bd007e2c920efc47f03be0f84223429188fe10942b7838119aa072c1488939179e011c2da83b88a3320c4573861089a72dcc6a5841283571b940d58bfa88271c3c5fa826487a326bc2fd431995520afc458812318c909561e488b4844f0f442e986ca831727f4342868706fe176c269808682870c6410f40b5816a1b2200ac55b0a0a0d341a78b65012a2d52006c85d16de156c282869503162df4113829b028618a40e781d50a32104c20f80150d12132400640158ab62dbc28286950316089c0a1829b03aa073c28c84130b92179c4428544801b005c00a8c4b001a095439344138d2a104c34485fd099211f41bf44138c521a545be855b0cfe176c2098297038213f228cc4250aea17fc53c8218852f1e3c3ca82558a0a156c15682630fe9050e5b7855b0a0a050a113c5050ab60c940a1c34d069e2d9404a875702861fc20c5c6430baa12440c585fd085609543098591044e021c0a084cf0d120c941a6834f16ca0a5a12ac5d5031612442fe842b0c861bf4342422b8a3208ac2c8406980d2095217fc61b060a17c40af836c84eb0db4223426f84ea09bc03f4049809209b2008c2ff00210a7e14f80108c7319ac0084125824a0042316c8730021184642480108c1331fc0084601999e0042136cbd70021040608080108317062c0084237846e09b2087c237021d016e02d80108be334ac008415f82be004209ac135002105660ac801089331264008453d8a7a00422f6ca010021143e28780108a2b1454008454f8a9e0042035c06b0021178e5ba8010800f001c00845d3846e2efa2e3c7c9002117165528010810b08dc04245c3908a0042211c423002100d601a801085170a2c00845bd908e00422ddc9bd002116de34d80108b5f36dc00845ab949e00422c7c6a70021163647880108b0b32840084583903200422abc557002115fe61e8010896f12dc008457d8ec60042127c24f0021085610a80108af32fbc008456d940a00422b5ca0900210a6614c80108abb08dc48c4543975a004229fcbbd002114b650a80108a4f2b54008451790f2)) (q (ReplayFast.packedGroup 6 0x4a43e6806911da003c07a805b1006180409487cd11da003c156885d058e07740ea86d1049e2cca02dc1290f9a23b4007853b10ba02f4317830b049e073c1928ad30e7601945f6805a80d304a43e6864d055a20c458f82c5039e15c461380690fc2137c19989c10ae212dc14d83c90afe171442985f880d320c409487cd055a0b140e78571184e0b1c0128b1f054a1384110821900a208140e481df096e145c1e4857f01d201a2050c129123a1f32047c4390902111a03bc0db0f0900764768b6f001e067446a4019819a003a00bc1a3001d005634c886f053d003e00a82230f12003c3cf80190c62005c3cc808f0f2a007403b84750a761e3a03bc00f0f3e023c4888794803b003c3cf808f03d50056007879f002e1e6400a83030402090200cc0150f3a1a7433180150f3a1a7465e8d2c801f02843c480170f32003c03c855b0b9201dc3ca85050a8a08144ba8ca50bb6007400a86970cd20d1c1568209040e0a94144876b08ca25e433b8019010e050435b833503021bec07f80c70d55028600a8697068e07ec19d8248801f007403b80150d2e005c3cc86470676097434486170166003c17a878916f2090203bc015054a18a434b80770142030c33e86930f3a061c00b8799002a2dbc11b87888187005432383da814318a412e801480ef0cec00a402f8aea10a200ec0150676005415280c3003a12bc266879508ca117c0178ca508c100be34b847f084a2284017401d802a1a5c00b87990bae1a2443785c900f225d400e8795194a11fc126401d89ba096401d4017802a0d1c00b879d003a29bc48e8788803b005c3ce86410a3a29d43324017802a005c00e80770d3209141e481f302b2028203bc10f003a01dc00b80150d32048c329892f0f12181c317879f04260b1c162833b109e073c0eb81d10f2a0cdc3688c630f1d043e00e8017002a1a6409187890426043c32a8921038e1162087c0170b4216642c9801d00ee152c245848d0356043c3cf82c3041a1e3a087c0150d32043c323884f0c261e546d182c083570054192833b134a1e7a0cbc6990356065a109c01516e6215c3b54123803a084c4b6401d802a0d1c0fd8077002e00543c482710f3e048c1b883810f1e00ec2af84dd0f2a32942bd832307460e9c32c865513620f9c00e8cc704ca34141204123802a090400b801504e21e7c2a8878900ee2ce4323833b109e1e5409186530cb2181c16281cf089a112c19b889d0f1e32942ac83228247005c00a82710f3e1544323833b109e1e5459c878900ee164c2d081231242271c1624123802a15442a5848b091a048c356835908a61e3a138c077002e00544db827111ee1e5412087bf09161234356878f058715bc2034271802a09041c0878f136e01dc00b87bf09161234106c6ad03d70ac43ca4077802e0054106879f0c6201dc4db892f0b2609040f587be84270ae415d8c1b0e8d01de106879f0c62005c00a8077136e24bc3df859303d7122c33780390b9216fa03bc0770426188c21c843b03d6057c6104213841a1e7c02e8379002e01cc31282bf0e8e023c1c482ca80ef187430d864b00ed083600b80150676235a00bc0170792005c00a8241048a083412982250143091412d85b70ae21fa41d4852f01421a5c1e8420d802e07ca0f5c61f087210ec0f587470c12124c259879280ef0de402e803900ee1a843c94017802e1e54106879f083e10dc2ec8c870ed5083600b87950c8e00543148697086e0cec4fe868709a233ba00bcb39163e113c00b878f0732083449786530cb21e7c30184a3079a1d0c1ef851b0b822342106c44f002e0e643c78593002a023c3cf869707be318c3b585710425005e00a8347002e1e240fd88ac802f08c442e887b0ed5005617f80170f3208343cf801511ce1e74138864105861e24615859307490b0e00b8799041a1e7c161801485ff005c3cc80150f1609c4106879f08121e24161c8e713921e72106c20d002a005c3cc82710bba1e7431d8c57058630ac1848788841b08341618319002a005c3cc82710a0a156c29285230962074c1b883eb05fe23dc2a584ab0f2a1ca446886ab0b0210cc5564319802a005c3cc82710a0a156c3c580230a4a148c0ed82ff87d60ddc0d887030e522ce4256420d891e1224161820d0ca61e72106c68f04190b0e00a80170f32164c2ce8dbd0f390a5e292852303b6074c5b6420d91d616a44b041238d2a08340f482c10f2902c621c82fe802b073400b879904e214142ad878b0f12048c5be8297163e2fd422b86f701622484162801504d2197436684eb01321b1a058c0170f32134c3b58bf5163e104c138855b0162193c29d811f908200a2058c0170f322df442d82710a0a156c29284b10a46194c5ab837103621814058844d073e11dc08f8794852f005c3cc878902462df413885050ab60b0c14b85230cb20fac2a542978f12048c16180170f321e2c5be82710b26166c2a58457136e195437b879f10ba18bc00a869503aa0c944278291052d0b0e42d80170f3209c4282855b0c6a1954245848d0c1e0b0c46c802906e21ab4165c44d08e61e52091c46f0f11047e652845c802f0b2c3c4801703e6147413883c90ae216dc008885d10b614bc1c480250c3e144c1b780af0d4a0c6410383388007000c0694063857e0bcc17a82250246047c0438501098e018c12d42cb8596) (ReplayFast.packedGroup 6 0x4207dc2391921037e0ab87de81bb2f94091406d8382003a006c0dd00da003422587f308721b8c38040dd80da00341b883851706003409a818b00da037406f81ed003a0ac42a9882081bf0374036800d026a062c400855f056220841c783a701ba01b400681350316200402181251ac62dcc2af812901f603e406f82cd058e09240e8860b069609a43794129824a0374036800d026a062c4008d630abe152457a845d04ce18344bc8329025104d60928b731ac60972092c12501ba01b400689ef026a060c144834f064a191c1858527071207ac137413580da037413c8125967e003a06ec91d0019031e509801c80db031c5b98b1f04d6033c0ef8867064a2dc4007800d079201b42ac885d039e14d44df852f188a1864310813480db21740638b73163e09ac06781df001a073c228806d0c06143428586ab0de901b60638b7303062c7c13580cf03be00340e78451166a219c28e80dd0132334435284eb036a1514419866d0ca618cc03640dd818e2cd4433826106520372063c00d018e216a024c4c9003900360068b79001a2cfc007804903060d541a78b7304d6033c10b86e9105d0216192885080b70c8c32a4049801a0d1c02d882f0092021400e4049824a0034024828502d90496006804905060a1459f814d069d01260068c75060a0d52006cb3f001e0554006826d0616093c02481250e8109b60aa800d167e003c0c1886706aa0c94140830b049e3204136874103e20194185807f04b6162423e8c6a84db1914185824f190204d45f68c170e8100360aa8b3f001e0034136827b0616171a13dc18306aa0d3c19282810202003400786470a4e0c2c42e8065039e15e412d426d801a05540808b3f001e0c2c12785c704da1e94092c5e303820d040924155967e003c13d800d0512055413cc30b049e012413c87a482ab2cfc1448155001d0a261dd801c84f7007459f800f04f6060c1aa828106160404127882f125e01242c9858f0e8109ee59f800f0616093c024874104f301942f181ab038109c624984b306fd012615f804884df108c2f68d8c84cb034406487c484bf0f4c350425d95b22174370824911a50966170825f01150936347801c84932e9420b4243804a074419380c9048508de185800e84470c1c00741ed87be07b41cc41cb8c8e00720c4c325017905fe14d81fd0c7105b663a86b2829b05b40c440fd8d2a007207bc54d0b4618d439b86550d56123454b40c7819a031c067818b05620e640a6817f01fa03dc0e58223049208dc35581b5131508de0b6800d0e5e1ddc19682370ca61964302863504ca130c1f583e508b61fe42af83aa846f1cdc3978729046e130c126826509561952126c3ef0caa181422d87f90abe0fb211bc3c3046d092600682c5161e181c49087290e6e194c1f784ab046f0f2c2d1422388a20f7c0e7801d161e1acc18e41cb829a05b40e582ed0699072e0b6817f019a0c9c0c4414d86aa0d3c130814d0206024454380dc829b0d3c07a818b06aa09840a680dd01120a142db838900ae12e206ec0dd0ead062e0e5847f070210942b78cd512720e84350861f129d006623a8437035e04bc17d8353095e035c2748103081e272a006c4d3055a0b1c00c8b6f024e0b140c58631001a00720c5cb7d0caa194c2cd851f1282152a092c24f061604943238c810bbe178c0e084f509da08944fa8686801b0ab416380c7150e0b140e7822301ee0d541a78d4b04c20c941fb830b0c8e022429684430d2a00340c542238fe20c9c15682c503aa2a1c16380c7019e352c379877711e6040a026c4cd003900b6241804c800300b4000800f147a02a6152869901510006016819b054a302c5a483250d320004638881c805b00b400e416f819a05bc00740ad815a17da084ca39021104fe09f800e81270bdc13c80928427055c400419785fa065a035c22510de01aa106c50d1989055e0ab863f0cf6204402d40a385ee17e202dc67b0146007402d832b041a084c1fa420d811e055a02dc1570c7e19ec5f1847915c608343ed87b903b2016c2b087d108fe2322109c34f02ea030a095c7bd02561f1a106c67b0bd1055e33d842717c503c60ab82b101e1065624081948403158c36782350731055633d85aa815306a41b340a38402028c264841d1b79028e33d80a308561bf434485e511d5028e100863b0cf6083434386890c2a176c0518087015205544cc849b06fd02a633d84fc814719ec27e863b041a19ec34485db0bde02a405188eb0bc2050a106cdbd0c7619ec10085b906fe198c174875c840316a46de41eb8c42279429941c780261f2a0d5c1f10515068e37282f0818b167432b84a903d205a420c80c50a0a0a5a0cec1b10a45061e0b9832906aa2c74415824a82e728441a7896702d604320acc8af003905060ce800e825b012c1b54129840e1bca092c24f061604b4223836d00ca178c22681c1006609ba03bc317001d007600e807681431904186405b8b62197a00ec1290f9a0ab416281cf00b600744188481138234f200ec1290f9a028441b805b0039048e1c0832108762b7a087c27b0435028602d8a6d014220c432081290f9a2de4034c4790cbd016e02d883700d2028441840db80a205ca061cb21001d01a602d883702521f3415688710201016e09487cd00d223b4007805b0fc2066c04688030ac22dec092405b86a2)))) (q (q (q (ReplayFast.packedGroup 6 0x7d40fb843b196e20ba0b4c02302d21e0c103c00d038b07343e541698ab61414134839f0076008c28e80f502d225dc1c7832905be081c0e6845d0f9610cc42e8bd110b62d5c36883f712de10546904169806620840f5832908ee071407584af06a605a40be8237057603e43d2435386aa33443ab42bb864a0cac0e5856a85570aec5214267856e003419882bd0556187430b815704ce0c94195824d060a0b2c4b7826b00f20a0406a8d9500550aae00682ab06610bbe03281f1053601fc177813c86630afc15e874e855700343e583470c46187430b82ab064a071c195833106a608dc032813f088e13d427682cc86a700343e582ab06560cc41938a87068e071c192861d0c2e05d41aa80fd05960b3413582c1010e02243ab4331801a1f2c155832706562a1c0c18b1f166a0cc460d87c686632df45fa84950b4e1cb46688091164a1312171c07905950aae006862312ce0d3c43381691836111c3f987c708fe0dc40188387027e2d1c6b64267801a0aac4bc87c3069e060c15842238fae00343e140fb80f2091c16540f980ca04fa040c22505e500de08c82f4800b20bc019800500520ab43ef81d9048a07540e782c7006e1e0c06688090e1a0202054c0fb00c20194372856b0f4a0afc08c880e8103076407d82450102005c09f835d00c21b92040c1d901f609140e788010aea08641028081031e316c1ae4081840a20043c082110a0a151c0bd8390806f1fbc4004005855a0b140408005089e20bc0ee839f01521e0c5b981d50d6a1c341ca86a903b200cc3ef82c7019a03ec1ac87eb006e1ac4379855505c61fdc13380f90ce20e9c31b86fe800b02040548783105e20845b982ad10ba25e4070867703aa0cc44c58005193102a641780330fbe0ab4438824118e202a44104081873e20bc01987df055a21c416281cf044609043c180a9104210dc23b88c70102021c1458031089102a60bd80a8844720bc15682c503aa21c442d850517a200cc3ef8b73019a2d5c35786a901f6088c4108979071e038407286b0844703341568505073e113c1a986b100860d640c084151772026c111435988e6005c19d4353889e0ab42828bd10f2e010c15887f71772088e1b985088067088c01989050f9500ce111835306b211e4019842686b309cc1eb815684e71904139433b867611321a9c1570c82006c1eb8305860a198a1a1c43b0dd9016602c8664867b21840ab42239392088a19dc031027d088e195834f0676306442a822302fa120219dc33b069e05a43c18175067a112c0188223027d0cee19f833b08150d0646c89310b3e008219fc2b705a3088c168433d8c4610ec0fa8338867705a40ba808d0f05069e48781a70dc90ce611182d4866b01340f582e8829f053c356427d809a07ac0de427b84fa00f40a18051020d044600b821d06cd041e144827b010d03ce2ba84250d322292004c00900960444083847b01e50bf607e832102b208e417e43218472186410b81ed05fb0e8403e417182e208e434e81c100f20a5613682ca82e30c0c0b84163875a0ec449e415d82c60572051c295014505c60b8869d05f90bb615182ed025d0bf65748157180e199c33187b30b72186c222847502f6312a0b8c69d02e20c0c2f48a4682e31a742de869d02e20c8426d833505fa199c61a8662866b2cfc3ff877482e31a74571864d068e05c434e8ae3167e1ffc3bf432183b20c0c34e86410bea198218dc2a503360d9a0a9c1af085100ce019815284e70c1433241538656055c0a98861060a047418d894c82a7055c0bd89850f8500ce0a9805d0c82055c41483f900661d4c143807482a714742bb832102a607e428e838914f614d20a9c48907b21d542ae875d060a12bc0ab896f04e605f44d08283050a054c3f343338b0a07cc2bf85bb148a10e432583470b6e0f24008829b071201cc3aa83330b9217ec2fc82fb09de2892199c7cb065b0cac5e1432183ce144c28e852f0b2629ec49787ca863f01e41f441e1886e11cc0f5804d03c21d2218ec061001d0c6e018813c85f3018409f4229846e08a4094811d05f10c6623682ed82c60bb218bc5c905850c3e08e8138861b1d6459e430b892218b2183c26b059506b62e483f100f104ee21281e90aea13dc0ad80490eb2161c3d94127824e06b2007c13b001d04de09b800e827b04f400741398272003a0c8c191001d06860d0800e831b0634007418f831e003a030c061001d0196032800e833f067c00741998332003a0cdc19b001d0c16187800e86030c0400742ff863e003a17ec31b001d019e033800e823b04740074117822e003a099c133001d046e08d800e8233046400742fb8cd2137a176c66909b100f6334803c803b1a3400e42e98d060072166c68700390b2e342801c85871a2400e42c1899e0072153c55100390a7e1a0801c852f0d0c00e4289867e007213dc33d003909e6268801c84df135400e426d86760072135c5db003909762ea801c80f301e400e424f8d020072123c697003908e6123801c842f191400e41ed8c8600720f5c6290039078623a888c838318ec00e41b5890224420b6c2ad03c1057e28284b0808b0a14022415580ba0eba0a6c6230e01002e2b8800a826b192c431402f854e00ba094c2bd02bd04962b883c6800f0904003405f8536171201ac05f0069048e153893481630adc05840118792) (ReplayFast.packedGroup 6 0xb9c1c7820507d10af625782c10092117c3ac838f057908a6240818d00022de43dc8887197608a215ec23903fa01e42b383f314810a2e10281c8831b037c0e6818c8453120456582d2831b00043dc82a10f7200040c2877101fa06343e882b10fae0e640d682ad12f20b940708325040a0b0c63383e8806f08a411b81f10ea200dc3c64007839608a411b895f1602194447781cf03aa07741b883730c6a1f14057878d00ca1fcc01a828b000d0a8642d820d10ba03245ab8b1d16fa0ffa147c21703da0dfa04fc47f084a027c27b424388fe23243d9844c841b12a46c34195839608e40ac851502a6065452240ed841a11ec02681eb066a186c10b846b0af20dfc07683b8844f18b4101c579009213da04fc1e9084a056c0938049013e080c12e837f0f66057623e83fa815701340f0843708e61c94106837f042e057427d80ab024d08360f6825d0669080e18582a106fd06be1fa8782834f08dc0408095010e01840d1c1a1027d063607e81e9084a11fc0c881a109ee021c024826b061618b423e8a40830b050407e81e902df08dc0b74069839608a2025c1cb045204643a74007812a021a001c09501020d0409f4001800e01a4417804b147a000c0258069105e06143e3800716e21dfc00082a5048e09b44ab8881010e09ac0a982c30c2a07ac101822709ad00060c28069105e1f1c003804b16e200043bf40038fb6012c034882f06a206143e387db009601a4001882e82a7072c14f830681ef05f42538b1f16b619544d884eb0c0e18cc0688411058a077c07b8658826f091c0d7815307e607d2025c007030a1f1c0c6804b026e0a9424081a6831b2cfc3bf4001848200020c4c2450c21012e02587db030a1f1c152885b0fb60a9c00381850f8e03343bf88ab09020d94463810680972a640c287c7000e012c1248242809706143e3800d0efe1204025814585220154048c13b077d012e0e581850f8e001c3fe8091009607ac11c881d1a460e3c42e885b16b6009410686a480970b3416584af009a172403c881d06262342003c04b00d220bc00381850f8e0624118877e8097012c0c287c700d220bc00381890efe00343ed8017060226dc497814507de16641928aab0a9506260258069105e04dc1808000826f06143e389050fb5012e0c287c700d220bc003804b0efe08c40c287c70efe003403f87da82130a940fe80db854e0d3203fc017054e09b418083608097001c03f87db009601a41a8882e80970504240844d153207a41cd84fb00620e2c02681370096042203fc1850f8e066c12382a506ca0c9406d8106800f06143e38007120a001c0c287c7001a1dfc11b818903320634043829f051e01fa0c4c1cb04520af2048c18503121f1a003c0070fb601dc048835706b6067c0c78347010d02463ed807706ce0c3c122807718d6192411684910252095c04880610345001e3ed8007033e063c043828d00ee1b941a3c22505e2046409981ab09e61d0203fc1cb0ad6089404082f1057e04cc3f987a900fd0af611b8139027e04641ae416f89020cea003c0070fb501a60c287c7003601a40b787db030a055c326803303821f1c18282bd05060d1a124c0bd10b6217419480c901a209221a3cb5b15b21b8442e42bd82ae05bc3ed864d006607044b7830484870d5405e885b04862172034c1850f8e006c0b787db0c9a00cc0e0806882df1a740b74229857a08a20b7c347030a1f1c15687ff0efe05bc163436f84da0b32101c57515e201541014111854a04421b5c247100d093e12784fc8167072c16182cb03d602ca1b3c067027d0d760328740830b061421f87da822f203c08b808685cb0384172434d80f217fc1f9842b03e90c5e25783168497067c0434185867e092c3bf8175039a061441783d5030d06160c2832f849a17a2125c1cd0ece111c2408351139220ba0c2c033067e06143bf87671132111a0c2c033039a0cfc44889b7095212844b3832f049505b60ba8186816302c4223409583960a5c1b3408183960a7c0404091846e047408c8c6b0e8208b4032825680072b64001834d069e02541ac4003920a072c006877f064a000c044818506aa0264048816d1b760d7400e826b010e23f46dc823706ce15ac177874086cf08dc08b82f486bb1854225844706e2120c6918bb90ff905b603c82391b760072001cad9064e100c37386d310b62174012800d0d8e05b44b7800286b315541c9834c8683018404342d9920a1f6c16c83410fae1f7c0bd815685b3108448282d907a61f6c1a087df02ae16a400d81fd01590d065b7851484d317240ab87cb0c62223c3e185c90d3209a41a0835903521dbc03882ba86831a6417b886f09f509a63e185c90d3211fc240876f05760bdc43784fd0bd609a215dc7bd0abe0e3c0708af484d3055c3e5842b0d3209a431889c306c909a634c810706c906f61fe876e818311cc4c481bc812f0aec3e582690f7a157c1c7895d178619cc2e485cb0b9a12bc25f83410f8e1414060809709020d3c3dc81a906b31a6427d434181ea15c416f87b9021a16dc14d83c9191d0b7e5cf85be8577242c0ab40c1897e12ec4f684050b36118c0604269889e011c48586f883eb08e403c8107064203ea0c1c8010f0600343e58329064e07340fa8183066e20ba0c1c18306aa074e14284170e060d040e981db076e1f6408141f5839e)) (q (ReplayFast.packedGroup 6 0x401a800702fa02040138c730121009e0098001006a001c0be80230a0a156c095834f06aa01542ba832706520a041428417080610143818745004e073c0ed823d0436148c10283770a8a0f142e84027804605f449888d90b3e08fc05b8377093e009c0984081849a070419e832508120242034c7f30686112a027c5051262148c0e78371180900d601a81c1049a0c12025c183069d00de4b481be806b0004003833f00532de40e34007800e09342de401d929a1fcc660844a800f001c00e8207000e007400983d5001a099c0938069046e02540408061006a035414c8028806b018411b81fd0a8600a6025813c803b001c0098001003a0a6c3c18029006a07142ad85050f060ab442e885b017a073c0ee81d501920c9c0b486ab0d5e200439f86dd00aa15d410d82051316039c2a3854508aa06ec2e84035847207f403c8563006a1f2c0f785ad02fe1e9201ac23902fa25bc05e8261064a0ca40e580c706a500a614d87831a5e1f2c014885d10b602f40e781dd03aa05a43688801039201545b54029855a1e0c0fe82c710ba073c0ee81d500521b4200ec0070026000400e8035039a1dbc2ac829b0826216c42e81cf16ae0a2c10c40358ab61564076817d094e01e414d8145175d00a611c80790ac602bc0e48205063e04b410d401d806e007402780530112166c2ca8029082621043278034809f00dc027805382fa0d544308261094e2b6468b8756809f0074697804f00a6193c08f841280a70074697804f0b36165401ac921163e125405e86cd0d8e00d468b401d80a600743b781ef175e307200ec053175e0072029c9330cb2194c0ee84a3093a180c319819c806f00dc05d80a700a60222053c0bb1a5e029a05dc4a702fa25bc4308875178209840a88756814f00dc027805380ca2f042cd8595163e2b644358358806f2ebc01b805301131dbc0f78c1c80a72ebc0444037975e34bc32c804f16fa128c01b404f846e000c1778330806f27341e6874309961cc41ff86eb0daa1254499885b03aa0ab43668ad912b2077406980bd006a072413088b906a6082c46884c4806b0d2412c401d9a5e00d43de4007802600040e688c302461f7c3dc8b71000e15642b087d1003a072c3dc8221043e103401b40078f722dc446180070fa215d400e82ad0d8500760348053009e340404a40078f72001c032849d09460072032c64f0a75007607a82ad0cee0e7c5b88237039628340e7801d00ca11f4248837f0872047424d84af04f202ec3eb401d8396145403c81fd04720ab41108219040a08442aa82e517be0c943eb8507003a148c137827906e2021c5208061014e0572003c39f0f722dc40038593046e01a40e580f50f720ab433b815900ca07c43c682bf0232025444f82f480cb096c129806100ca03a43e04159839608e40fe80790bf6103c27284af003a0c9414b829f05c20944043414589d6164c562413b84b601944668b9105a9048e0e687df0f720a843b880ed846e000c1778750806b01a424184470c460db404a83830069038e3308ae914f9024611c82e2800702440014089817a196432983270652128c24e86030c66148c2d3837101121fcc04a40c5823a291205cc5030a0a08e4312409183320252009c15700260244153812301721e0c0628821009a038a062c2a701c20314071c2c301c603b2062c2a7095e0b0436b836509da0baa05cc2a70171011e12280468123048c0098001054a024408482a70292027c0c48715121e09ac161859d126207643b782a7095e01343e180e1037a116c1c78605018a1ef2091c26d002503b615389b281c709ac43740b9835226ca04fc01706020d8a048c5590ab6036a023c01700ee0d8a022c1cb06dd004e0ab8091017203d40008013013e03b40ba80fd01562084070804508fe15d421280e3008e21fc1de40459042038407e826710020e640d681cb008a0d2c19282cb0586319c11c404581fa0a04022815881db024405c8013001a0cfc3e5409f812202e41038013812202e404f816d0025038e21280fd00f20c3416084f680270244006809f067e004a04fc0f501da038c07e809e81db038c0ba8967150e0d5419381cd01c605d400680f50f7a1d5c07e80ab00862c943e140e384ce069a05cc0ed0f06000404880b90216071c071859d0cb20834329818702e61284319817902d621aa071c0fd01c610940f482430322097418640e38b3a1dd42b082db12b502e607680b9039a1dba05cc0ed0f06000415080fd017211fc148813b089902e60768091000203f43ba81230172217442d80bd035a07540ee83250da20b0c25780e281db1ae407681c702172de400040ed890200040a280fd0216061413e80ed007601e20c2c801104206b407e81cb030a0a7c14b80870856089a0c2c0fd179a0b2a0a2c0fd030a00040c681450f7a06541068505007609f43e1851b16fa2c7446882090525063600082a103090516240814482b3056411c807903fa159c1f98d92824f35ac2e14123846e1134565803103460252085c29b090a1094101829c812b08dc04a8081010d024607e810b04521dc400080ab057a11fc21281e909ee0b0409380530122048a085c0fd04521dc40c6800116f21ee415882bd08fe07a44648447089a2b2c0c881a108761d7c1c187b3010e042c13a42bd8fae03843e88399035a0af41618325164e) (ReplayFast.packedGroup 6 0x1b9404382250026095a015c01909f201540008505003201dc027855b048a00ac01b818f033e021c372822505e204cc2b6402b848a01dc1ee84910c9208b4015825304ae07c40308773057e232a027c055000e006403b8009033608540bd805b009e0ab441084ff08ee0c944f0405b98e21f0a027c0070c62000400c819b00ee0d9c28282ad0c1e10bc07c804f178901560b880550032091403b8515006e063c0cf80870dca0ed201bc367006e04e202ac019042a0024003817b00ce016c02a882080cf01543e1405b800e18c4004817b00020154027853b0ff1015600c819b00ee0024003847701260cea01bc11d18dd00c64db8006801f019c007402b8c9204a200ac13f06ce003e5c180a8801300640038001053600540078481001215d402a86f9077e0e341b8837d005600c416c88c9074100c60078009090201541df8019053615d400086f9071a0dc42c6802b06fa14544648a44805714142ad88d9039e32cc10d4009801e1204004802b10aa06d401b80070c6200c43e1832b012d00c600c8031000100de6cb800680630a840a0816e8057003c24080150012215402d400f8012001c00a80190536003c1cf84250aea00dc0158031039a0454111832b08e100de2ba8425073e006414d83b3005600c600380010ab614143188abb06562f0c2e485cb0bf6164c328852302be122c1f581b08057006405381cd0f71003e00a8009001e00c4035802a8063001c08a800100321414023800d039a00dc111400f80d6003c11a81fd086e11cc003863100b62aec19584af17861d242e480d712123554041400f88e600640588007022a00ec21b84730c62006402d8abb065612bc4b380c10e9208dc01880ef01e2003a02dc007000204843dc402b83fa0e640038115044600ac19585648057006400381150a1e07f414d87b9055a2cfc1728237040a0fa4015821f0bbe0bdc02b811900da0c72023c7d10fae0e3c46880e1008d00de000855b000e141431887b90f7a0e3c46885cb006e016a035c019039900de0ba80070002156c1a7820d163a0d543c880991ad1005600480150d320064003829b03520d9419284810c622a0c27d40158d32001c0048631002a11fc079868b00e1005601b81970ede065c00387bd002a0ac43e180e1071e0aec023c45f0cda2c9a00ac69900320a6c00381fd05621f0c1cc8565064a090400a806b11d100de0048699003200041508017808e01dc00b82f90dc9002600c80070066037c1228699006e12040d4839b09f60d940a5816500120e2c226403782ae006410a87cb0d3209143c182ad006e031c06a82b1104225e41728325040a0054035827e81ab00040ab87cb0f06001c40082ad0a0a0ac441080e1071e23444bc866d08bd031e59f8076806f055c00c82150f962cfc01b40a7800e0484000408d8632119a034c0190201016635889a4809f066c04640198002029c00c40378d32005c0f4402f8d32044200cc019006e001c019819701bd00660348019005e000200cc037087e001c01987df00d2031c0bb803702f61f5c21b804f00320c2415b864100b1013e000855b06120adc16a81cf009d031e01b8007018e03543c1876702f6321c41040d5862a0c442188b97112e0db41b482d702f6112423b8cb881a705ec065cc711041031e0038033006e025668e87de80d3025401b80690177087460c404f800224c40e1804e80d300dc00380330fbe001c000817b0fae0bfc4c2843700d21f441b88561009e08d4675404f8002013c45f88de806f001c00088e7000e042c01987b9006e1f2a05cca3d000d02de59f878281672cfc08a40a78b3a026e4978006812b001c473800081270bb409784970271024631281eb090d004e09982f0800f004c0038245048e09b4120835e811309ac2fc408181ae038415188208097072c14a401d80f208e407d82890dae04dc3ba82311001004e0098007048e09b40a44013803a001c0098001009602043e5802f006902065b78783037200d6152824704da072c180803506c6185c470819f05e602cc08b822f09e1012e000800716f200de34e8303148d00d612381cb04da0c040a98363059a056c1254023967e1dd200ec00706d6001c0098001003a091c5bc87cb005e0c0418d401d8c56001e00e8001000e00d401b804b0f72004c01780230fbd012e0dc8770806f004c00e8001006a001c07a802f0fbe2de41978674804f0ae41b44023849a070418480e2803b00740098001004e00d4003817d1392008c0fe8079006e164c2cf859706aa0a042fd81ff081e026a01bc0010026001c013801d13921d9c01b856103960adc05c87aa806f0d44400402380462004017c59d175d00761cf8013000200d4003817d003a0204044859f0b3a165c3c1804b00f200dc410802f1122127c141828516261f8c2744089873e05f40448079006e00bc25387831042224414288610652038456e84170206032c564402f847205f443084e7064a00ba044c17d175e012e1cf804a81030204013402f8396031a00ec1c1049a00bc3ad801c805f09340e08575047201e404882e9005e05940438037061a024c0b184d6803b14142ad85230cbe0dc42dc85a90039020624188548053247c0a14027800e000401481c10026000401a800702fa09340138b790ede224419e83250122008c1418a8703a5009e12681c10026))) (q (q (ReplayFast.packedGroup 6 0x1d46388631132602e40038301054a002400e8751014600a40cf8057119603a410f4029800e0c041528c0b027e00a404e86e480c3001c152800900ee00b404980ef04b600e4129806101d2015c10d406596b60abc163405d8906005400980f280a31b5c0448086805f1864310802f1b25002606b80150176112c025836c800708dc001400780ca01440ab800900a2001c06c8074800f0144003805d08ee08d421b8073010201aa03ccd39014101ae003805d08ee08d42b4808c80a30144032c1cb047201e40fe805d00fa001c06e80650ac601ac1cc4073887204d407b808107b101ae6b38286803b00e40b0400780e6001c00cc24d00d1001e03980190f06001c00687df021200643c18007001a1f7c039801d04720174123807903fa039c19080ad05d201f40358279073100761cf80d501b61e0c00687df00d6085c00e407380e6055c0398085013e05c408a409f839e05ec42e802100ba19043e1828704ce05c43dc4085816201ca00cc64d000e27940428051015208e402e81fd00ca029402a820f00820db41b4801907320d140f08321017e1892042c00713ca021204dc36d042e23241ec8487023609e424d4085800e014402e80a901f6217411881d7163e077c0fe8065015e1dcc03c820080a3001c0288105120a1f7a039c00700a2045400680a70fbd0146039800713ca0a9402e81fd00ca015410c82210466083c028854106d101ce0038105055a1e0c04d898700e61a64042407383fa0174081817b104210dc11a898517060a1c03982bf0f52058204dc007020a0ab43c1898700ba07f4062805501361a640038085854a1e0c1588821010a027a04dc039087201740bd8821046a026c1e04105800e029e4f2892f0b26029a07bc64b00e5036e00a80da8003220c0004005800a03da081c25f000104060c5800081ff270400040fb88a2000207cc8650001037606e800081e7095400040f1834a0002077c1f300010046008800081cf055400040df8afe0002050c0a10001036e29e800081b32474000407380e6000206bc1b3000103560b38000819b053400040c7836e0002005c00b0001031641380008183049400040bb866e0002037c06f000102e60028576816b00142e740b386f60002058c8290001017602e800081530e5c00040a788360002051cc790001026e554800080bf017c00040998b760002049c5b70001022e2d7800081071104000408199160002038cc45000101b64f7800080d71b8c000406995c60002033c0050a9901964a3800080b712e40004059800a21da02ac5310001013e0f38000809707e400040438a560002020c385000100e61c48000806f14bc00040338a6a0002018c513000100be2888000805b0f24000402b8ae20002012c5b3000100860fb8000802b0e0400040138ae60002007c85f00010026000805d0072251c0fb806f03ca08ea003c0070f96000402e8039128e07dc15582d2800f001c007801300020b3c00a800907310066000823900ba00e412f80790ace0bf200ac0010472017401c807900f9004e003800f11460002007c7b9038e000402e8039128e0ccc24c850f0e9e08e409a82708013000402e82b703960a1a003c00100ba00e412f8009000e01e412381f5055231a436f80da800f000400380390c6228f434c8655095212844978b390b26325c20d80a3095e21bc27d847303ee09a42df4009801208e403c824700950026000803900120ac4017826905bd0026000805d0072097c0bd80bb0f8610dc11a8001128e17cc1988a210c4a192c5224007896e0002002c51d000300040038033001e28f40044001802a000400980690fbd000600a80190c5600240038001001e00842ad80048043001c004817b001e1b640048007001e000401680210ac2001651e80048043003c0048007147a200200fca3d016d006600a800f000e02cc00a80690012001c0078019147a1e0a00cc019048a003c066800902ee001c07f80d900020ab433b8b710592075435786a916ee36cc1e786ab039e041401085050ab6183c2848637003d008601f81fd0102086c400820500861ac42aa401f803e129429183e309d5005600a801907c1007e004800f02ee001c5bb801903262a6c6df40158032004c3ef82150f95004e00780b90011003e0078019000e004c3268d3900661f9400d84790f72199430e81268027008400780150002007c2ad80070026001c00780150002166c2ca801f0c620024012832b0fee2e8c24a808b069d0096007859300321ee44618d6b03de04ea00fc01f0043003c04d8014803f003c00a80070b26007c0108013802626da010c0010a42217200fc00f002a001c00482fb0032153c69785c9065a1ee200ac00700661f7a007c00f003213e2009c00909461274003863100021654032811f07fd003e0008013003e1f2c003800f0ab60012007c013003201dc0078015027a063c0cf8119006e021a00fc0190429004e01580130042007c018402196fa000200fc009094612740008505000e05ec31884cb07fe12543818709009e015430782b3056a1aac00f83750082009446c401f8002156c003800902f60e4401082dd11b2007c0814013814e006404d859300ee14540098367027208540624055886a02d407f404f8012001c0c084e300b100960128104806f143c0d585de802701dc0c7819f051a) (ReplayFast.packedGroup 6 0xe0078053001e0034009801500460014016805d00b203bc01b86210005005601687c30056024c07780bd005200e401b83250e96186411b80628027001c002805d007600b40f5843708ee020407588c908920da4038825d03da08aa007c017001a1ee4015800f163e001c00b800501661f4400987d7071e217442d81d7198e077a009c007000a02cc01d81eb086e11dc04080eb1192217400081cf0189003e0028017000e02cc3e8855f005600b404980ef01be02640148039006e29043c686210912003c25389930cb218cc3aa806712e2051c25a400f81da0012006c0170c9a0bec00682770035003600b81130009002607a8005800e007400f8005035e003c00a810100761dd413e877b0012001c58e8b39030e28440b58179021a169c13184a90ca9002600f800c800b007c00280330f05001600e8009002a007c0be84a7000a1dd44c98b1f06aa13ac430863305060a1420885390b4d0016002800900421b7c009401f803a0014010826705a500560e6800480130024006c4010009002600e8267001205840078041051e0014010802b018200fc1bf8043087202444644005800a005400f800d0ede2d6c58e8b39004a12a403283ff01a23412012cb5b0caa26c432c80d108b1003600b8015003a0014326800d038d007e003801f000a00740078025001a040401d877504fa157c3bd838f16720c8c49089b1058a331c6854025800e001400f800f02022ce401d87bd04fa157c3e1838f0646195432c86050c6a16840a7401f802a00741a88005802e001c00f8025000a003c08080fd0eea02ac2af877b071e00c200fc017003a00940068005001e040407e87bd0156008c3e14005800a0056019801e802700540094033801e0062009c01300650016012801d07aa1dbc002808b0ee900c6049871100bd008e003855f0061007e00f8782803b001c00b8771001e008c080803b0fa209f43eb8007071e157c00e4023802e003c01e8771008a005c01187df14ce01a2011c02b0046129c4c980c1004218bc32c8b030b2612bc0418033019a00e403887550935011600b803d001e011c02287de808f299c0614045802e1dc419f8022807f003c04180330072026c038403d802e001c14d80ef005600940168771001e022c01b803b0fa2140c01f87df007a03f413e85f911ba1f5a01fc02d14ce2f8a01ec01716e212f43dc4025805a003c01580ef0126022c04c8029006e00e403886190c3e000404d811b0092126a007c025001e008400b811504ce0cac4b38338804b005c01281570fbe040400781150056001c00b8021125e164c01b85030562011a012c017022a0eec00b8025012a003a012c017022a003c01283d504ce0b42012c00f147a00840fd88ba8047005c11887b88037001c015802d00be024c077829b0116010407f85f9085a01ec01e400f802e0454007801f02ae005c08a800f003e006c195802510c209ca00dc0170c82031c3dc801b01c5007e00b87cb001a1f7a007c007002e045400781010046157c326801f04460e3c01881c7136e2ce459f83228063001c04988db00b5007e158800f802e193408a82fb003e003a011c0170f7a00343e8401f802e19342ec81c6803b03845958b2708be039410481510d6d005e21f801d003e005c0d482a7005600fc4d9401f800e0a9400e8017054e00ac0788031003e002401d802300fe09f4003855f10ba2cfc42d81cf03ae07443bd80c9071e1aa407f86bb18de314c649403f854a0a9c01f4023803a005c004802300fd00fe083842b049e17fa018c01d002e00b4153802b00be0044077842b020e014416082cd0c3200da00fc007003a005c15380090f7a1dbc2af801f0f860e3c0708b27037a2bd41928316803f0a9c02681eb0089005e00e8017006200fc01582a5003e243a01fc00702ae1f2c1528631121e0c9404b40318062005c003801d02ae002401582a5007e1f2c0d7821301c2157c1c782ad17a625e201fc6990c6200fc49785930bf2172433784bb125e168459c89b710ba216c0e882650a9500fe00380090f7a1dbc1c78b27037a19b415d4031848a00b400e8699001200ac049805f01de17e42158007007203fc02b810f0079005e00b801d0d32055c01f882100560a94018403f803a0ac2018c6310caa24bc59c83ef0b2617e42e4866f0ce2122c0a884c0802f001c00e8699005a091400b81a9005603bc2fc803106c9005e0308007002e0074035855f0d32024c02f8371081e0eac01f805a80d700240114017803a005a030c01d05621f0a01ac04f018900c607f827a802f1a6400b401d922a00c400e8007048e002401582a5006a0e741358764806b001c123800900560a941b2839d04ba09ea018c061003a00d401880b7094e2c7c5ad89b101a2077a018c00700121f2c3de876f006207ac4c987c30c0e098c4bc403580c2007401a4061803a091c007c02d001200ac077805f001e037c21640318f961dbc1238b03095e0112014c03103c600da00ec915003a00a451e80d2805300740148301054a00ac0cd8c0b003f0c942aa820513ca086200ec029003e00a40158061055a0074180806a803b00243c182c5125e073c0eb81d1058e164c3688037015e0074000406b855a00ac0308231058e001c004801d019e05843a880a308d2010417982f501d2046408e87a5150a013c56140298f96)) (q (ReplayFast.packedGroup 3 0x4047848101fe031403888b2800300040078009000e002c00187cb049225ba003c00701b200140038c710019001e0038005002e017401d800300da20040158011012603bc01b8041005e008c410847708790026004800f800a31c406c800d80ea0062004c0030012002c00787cb0056001c0018905017a217442d8ad9001a0c9c41086e1071e331a004c005000e002406e803b1002036405a400f800a037400180791002008c065400b802e000c3dc80d90fbd000e0018001800e0014037800b004200ac00080f9004e0152001c00f06a2000a006c007000a037401d81eb086e11dc04080eb11921124000803506d1) (ReplayFast.packedGroup 0 0x500021204001804f009609d2001c02b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469048 : (runProg 6 (evenMask 217) (s2469048,get4 s2469048 0) p2469048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h27 h28 h30 h33 h44 h56 h58 h59 h60 h64 h74 h84 h92 h93 h106 h110 h120 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2469048 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4112,(R u1 Z6 1),(R u1 Z6 1)⟩,Z910,(R u37 (R u7 Z1971 7) 37),(R u120 Z2911 120)⟩,⟨(R u71 Z330 71),Z1182,(R u106 Z2262 106),Z3257⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u93 Z1529 93),(R Z2487 u110 110),Z3632⟩,⟨Z776,(R u106 Z1752 106),(R u37 Z2714 37),Z3955⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4145,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u84 Z1022 84) u92 92),Z2052,(R u121 Z2943 121)⟩,⟨(R u71 Z364 71),(R u120 Z1224 120),Z2339,(R u120 Z3310 120)⟩,⟨(R u93 Z641 93),Z1546,Z2554,Z3701⟩,⟨Z799,Z1819,Z2773,Z3999⟩⟩,⟨⟨Z156,(R (R Z1097 u30 30) u150 150),(R u121 Z2109 121),(R u121 (R u93 Z3138 93) 121)⟩,⟨(R u65 Z430 65),Z1288,Z2404,Z3373⟩,⟨Z705,(R u93 Z1594 93),Z2613,Z3823⟩,⟨(R u65 Z843 65),(R u37 Z1873 37),Z2797,Z4024⟩⟩,⟨⟨Z287,(R u7 Z1137 7),Z2201,(R Z3206 u122 122)⟩,⟨(R u27 Z503 27),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2437,Z3446⟩,⟨(R u71 Z746 71),(R Z1655 u92 92),(R u60 Z2661 60),Z3926⟩,⟨(R Z887 u20 20),Z1905,(R u120 Z2886 120),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4119,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z935 27),(R u101 (R u71 Z1997 71) 101),(R u57 Z2926 57)⟩,⟨Z334,(R (R Z1205 u20 20) u56 56),Z2276,Z3261⟩,⟨(R Z594 u74 74),(R u93 Z1533 93),(R u57 Z2497 57),Z3645⟩,⟨Z780,(R u106 Z1758 106),(R u101 Z2736 101),Z3962⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4151,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1054 93),(R u120 Z2056 120),(R u121 Z3037 121)⟩,⟨(R u71 Z368 71),(R u120 Z1228 120),Z2349,Z3319⟩,⟨Z665,(R u27 Z1559 27),(R (R Z2566 u58 58) u178 178),Z3745⟩,⟨Z803,(R (R Z1843 u44 44) u164 164),(R u120 Z2781 120),Z4006⟩⟩,⟨⟨(R u84 Z179 84),Z1103,(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u121 (R u93 Z3149 93) 121)⟩,⟨Z446,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2411,Z3385⟩,⟨(R u7 Z716 7),Z1614,(R (R Z2620 u59 59) u179 179),Z3866⟩,⟨(R u65 Z854 65),(R u37 Z1880 37),Z2806,Z4029⟩⟩,⟨⟨(R Z295 u69 69),(R u7 Z1149 7),Z2218,Z3211⟩,⟨Z520,(R u93 Z1476 93),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3500⟩,⟨Z758,(R u101 (R u65 Z1692 65) 101),(R u120 Z2679 120),Z3938⟩,⟨Z895,(R u37 Z1909 37),(R u120 Z2893 120),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4123,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z950 84),Z2022,(R u121 Z2935 121)⟩,⟨(R u7 Z340 7),(R u84 Z1213 84),(R u37 Z2287 37),Z3293⟩,⟨(R (R Z598 u74 74) u92 92),Z1537,(R u121 Z2519 121),Z3663⟩,⟨Z788,(R (R Z1787 u3 3) u33 33),Z2748,Z3969⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4157,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1062,(R u57 Z2076 57),(R u57 Z3106 57)⟩,⟨(R u1 Z389 1),(R u57 Z1245 57),Z2383,Z3324⟩,⟨(R (R Z678 u30 30) u142 142),(R u27 Z1571 27),(R Z2591 u122 122),Z3754⟩,⟨Z809,Z1849,Z2788,Z4011⟩⟩,⟨⟨(R u84 Z184 84),Z1123,Z2181,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z457,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2420,Z3412⟩,⟨(R u7 Z725 7),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2643,Z3902⟩,⟨Z869,(R u101 Z1891 101),(R Z2830 u56 56),Z4067⟩⟩,⟨⟨(R u7 Z315 7),(R u71 Z1165 71),Z2222,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z544 u91 91),(R u93 Z1494 93),Z2471,Z3545⟩,⟨Z768,Z1712,(R u120 (R u84 Z2686 84) 120),Z3945⟩,⟨(R u84 Z902 84),(R u101 Z1932 101),(R u120 Z2900 120),Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4131,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R u84 Z1018 84) u92 92),(R Z2035 u56 56),(R u121 Z2939 121)⟩,⟨(R u7 Z344 7),(R u84 Z1220 84),(R u101 Z2320 101),Z3300⟩,⟨(R u93 Z631 93),Z1541,(R u121 Z2532 121),Z3670⟩,⟨Z795,Z1813,Z2762,Z3974⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1077,(R u121 (R u106 Z2096 106) 121),(R u57 Z3117 57)⟩,⟨(R u1 Z405 1),(R u121 Z1270 121),Z2392,Z3351⟩,⟨(R (R Z701 u74 74) u110 110),(R u93 Z1582 93),Z2600,Z3816⟩,⟨(R u1 Z823 1),Z1867,(R u120 Z2793 120),Z4019⟩⟩,⟨⟨(R Z269 u5 5),Z1127,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u27 Z496 27),(R u27 Z1352 27),Z2432,Z3420⟩,⟨(R u71 Z739 71),Z1646,Z2647,Z3916⟩,⟨Z882,(R u101 Z1898 101),(R u120 Z2839 120),Z4072⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1172 71),Z2254,Z3245⟩,⟨Z548,(R u93 Z1498 93),(R Z2483 u110 110),Z3608⟩,⟨Z772,(R (R Z1736 u33 33) u42 42),(R u37 Z2703 37),Z3950⟩,⟨(R u84 Z906 84),(R u101 Z1941 101),(R u120 Z2907 120),Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4113,(R u1 Z15 1),(R u1 Z15 1)⟩,Z915,(R u37 (R u7 Z1973 7) 37),(R u57 Z2923 57)⟩,⟨(R u71 Z331 71),Z1184,(R u106 Z2264 106),Z3258⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u93 Z1530 93),Z2488,Z3635⟩,⟨Z777,(R u106 Z1753 106),(R u37 Z2716 37),Z3958⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4146,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1049 u5 5) u29 29),(R u120 Z2053 120),(R u121 Z2944 121)⟩,⟨(R u71 Z365 71),(R u84 Z1225 84),Z2343,(R Z3313 u124 124)⟩,⟨(R u93 Z644 93),Z1552,(R (R Z2562 u58 58) u178 178),Z3703⟩,⟨Z800,(R (R Z1839 u44 44) u164 164),(R Z2776 u56 56),Z4002⟩⟩,⟨⟨Z159,(R (R Z1098 u30 30) u150 150),(R u106 Z2145 106),(R u121 Z3142 121)⟩,⟨(R Z436 u74 74),Z1296,Z2406,Z3375⟩,⟨(R u7 Z710 7),(R u93 Z1595 93),(R (R Z2615 u59 59) u179 179),Z3824⟩,⟨(R u65 Z847 65),(R u37 Z1875 37),Z2798,Z4026⟩⟩,⟨⟨Z289,(R u7 Z1139 7),Z2203,(R (R Z3207 u110 110) u122 122)⟩,⟨(R u27 Z509 27),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2439,Z3469⟩,⟨(R u71 Z749 71),Z1656,(R u120 Z2674 120),Z3928⟩,⟨(R u84 Z891 84),(R u37 Z1906 37),(R u120 Z2887 120),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4120,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z940 u3 3) u20 20),(R u101 (R u71 Z1999 71) 101),(R u57 Z2927 57)⟩,⟨(R u7 Z336 7),(R u84 Z1209 84),(R u37 Z2278 37),Z3262⟩,⟨(R (R Z595 u74 74) u92 92),(R u93 Z1534 93),(R u57 Z2499 57),Z3649⟩,⟨Z782,Z1761,(R u101 Z2738 101),Z3965⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4152,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1056,(R u120 Z2057 120),(R u121 Z3039 121)⟩,⟨(R u71 Z369 71),Z1235,(R Z2351 u42 42),Z3321⟩,⟨(R (R Z673 u30 30) u142 142),(R u27 Z1560 27),Z2573,Z3746⟩,⟨Z804,(R (R Z1844 u44 44) u164 164),(R u120 Z2783 120),Z4007⟩⟩,⟨⟨(R u84 Z181 84),Z1106,(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z451,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2412,Z3386⟩,⟨(R u7 Z720 7),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2639,Z3868⟩,⟨(R u65 Z856 65),(R u37 Z1885 37),Z2817,Z4032⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z1158 71),Z2219,Z3226⟩,⟨Z523,(R u93 Z1482 93),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3501⟩,⟨Z761,(R u101 (R u65 Z1698 65) 101),(R u120 (R u84 Z2680 84) 120),Z3939⟩,⟨Z897,(R u37 Z1910 37),(R u120 Z2895 120),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4128,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z969 u91 91),Z2026,(R u121 Z2936 121)⟩,⟨(R u7 Z341 7),(R u120 (R u84 Z1215 84) 120),(R u37 Z2290 37),Z3294⟩,⟨(R (R Z623 u5 5) u29 29),Z1538,(R u121 Z2523 121),Z3665⟩,⟨Z790,(R (R Z1788 u3 3) u33 33),Z2753,Z3970⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4160,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 Z1067 93),(R u57 Z2080 57),(R u57 Z3110 57)⟩,⟨(R u1 Z395 1),(R u57 (R u27 Z1250 27) 57),Z2385,Z3325⟩,⟨Z680,(R u27 Z1572 27),(R Z2592 u122 122),Z3756⟩,⟨Z811,Z1852,(R u120 Z2790 120),Z4012⟩⟩,⟨⟨(R u84 Z186 84),Z1124,Z2183,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z462 u42 42),(R (R (R Z1338 u74 74) u92 92) u122 122),Z2424,Z3413⟩,⟨(R Z728 u143 143),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2644,Z3904⟩,⟨Z871,(R u101 Z1892 101),(R u120 Z2833 120),Z4068⟩⟩,⟨⟨(R u7 Z316 7),(R u71 Z1167 71),(R u106 Z2250 106),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z545 u91 91),(R u93 Z1495 93),Z2479,Z3547⟩,⟨Z769,Z1724,(R u84 Z2689 84),Z3947⟩,⟨(R u84 Z903 84),(R u101 Z1934 101),(R u120 Z2902 120),Z4102⟩⟩⟩,⟨⟨⟨⟨Z35,Z4140,Z35,Z35⟩,(R u84 Z1019 84),(R u120 Z2049 120),(R u121 Z2940 121)⟩,⟨(R Z360 u136 136),(R u120 (R u84 Z1221 84) 120),(R Z2325 u110 110),(R u120 Z3304 120)⟩,⟨Z632,Z1542,Z2537,Z3689⟩,⟨Z796,Z1814,Z2770,Z3975⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1088,(R u121 (R u106 Z2100 106) 121),(R u121 Z3132 121)⟩,⟨(R Z410 u137 137),(R u121 Z1271 121),Z2394,Z3352⟩,⟨(R Z702 u110 110),(R u93 Z1583 93),Z2601,Z3818⟩,⟨(R u1 Z827 1),Z1868,(R u120 Z2794 120),Z4021⟩⟩,⟨⟨(R Z270 u5 5),Z1128,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3186⟩,⟨Z497,(R u27 Z1353 27),Z2433,Z3425⟩,⟨(R u71 Z740 71),Z1652,(R u60 Z2649 60),Z3919⟩,⟨Z883,(R u101 Z1899 101),(R u120 Z2841 120),Z4073⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1174 71),Z2256,Z3247⟩,⟨Z551,(R u93 Z1499 93),(R Z2484 u110 110),Z3609⟩,⟨Z773,(R (R Z1737 u33 33) u42 42),(R u37 Z2706 37),Z3952⟩,⟨Z907,(R Z1957 u110 110),(R u120 Z2908 120),Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4116,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z917,(R u37 (R u7 Z1974 7) 37),(R u57 Z2924 57)⟩,⟨(R u71 Z332 71),Z1196,Z2267,Z3259⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u93 Z1531 93),(R u57 Z2490 57),Z3641⟩,⟨Z778,(R u106 Z1755 106),(R Z2722 u181 181),Z3959⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4147,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u93 Z1051 93),(R u120 Z2054 120),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 Z366 71),(R u120 (R u84 Z1226 84) 120),Z2344,Z3317⟩,⟨(R Z647 u69 69),Z1553,(R (R Z2563 u58 58) u178 178),Z3706⟩,⟨Z801,(R (R Z1840 u44 44) u164 164),(R Z2777 u56 56),Z4004⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z1100 u30 30) u150 150),(R (R (R u106 Z2164 106) u110 110) u122 122),(R u121 Z3143 121)⟩,⟨Z441,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2408,Z3382⟩,⟨(R u7 Z713 7),(R Z1604 u91 91),(R (R Z2616 u59 59) u179 179),Z3825⟩,⟨(R u65 Z849 65),(R u37 Z1876 37),Z2799,Z4027⟩⟩,⟨⟨Z290,(R u7 Z1146 7),Z2207,(R (R Z3209 u110 110) u122 122)⟩,⟨(R u27 Z512 27),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3488⟩,⟨(R u71 Z751 71),(R Z1657 u92 92),Z2676,Z3930⟩,⟨(R u84 Z892 84),(R u37 Z1907 37),(R u120 Z2888 120),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4121,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z944 84),(R u101 (R u71 Z2000 71) 101),(R u57 Z2928 57)⟩,⟨(R u7 Z338 7),Z1210,(R u37 Z2281 37),Z3263⟩,⟨(R (R Z596 u74 74) u92 92),(R u93 Z1535 93),(R u57 Z2503 57),Z3651⟩,⟨Z785,Z1765,(R u101 Z2742 101),Z3967⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4153,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u93 Z1058 93),Z2059,(R (R Z3050 u91 91) u124 124)⟩,⟨(R u71 Z370 71),(R u57 (R u27 Z1239 27) 57),(R Z2354 u42 42),Z3322⟩,⟨(R (R Z675 u30 30) u142 142),Z1562,(R Z2588 u122 122),Z3752⟩,⟨Z805,Z1845,Z2784,Z4009⟩⟩,⟨⟨Z182,Z1109,(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),Z3158⟩,⟨Z452,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2414,Z3388⟩,⟨(R u7 Z722 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2641,Z3896⟩,⟨Z859,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2824,Z4033⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1161 71),Z2220,Z3231⟩,⟨Z526,(R u93 Z1487 93),Z2468,Z3505⟩,⟨Z764,(R u101 (R u65 Z1703 65) 101),(R u84 Z2683 84),Z3941⟩,⟨Z899,(R u37 Z1911 37),(R u120 Z2896 120),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4129,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z997 84),Z2029,(R u121 Z2937 121)⟩,⟨(R u7 Z342 7),(R u120 Z1217 120),(R u101 Z2313 101),(R u120 Z3298 120)⟩,⟨(R (R Z625 u5 5) u29 29),Z1539,(R u121 Z2525 121),Z3666⟩,⟨Z791,(R (R Z1791 u3 3) u33 33),Z2758,Z3972⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4161,(R Z87 u74 74),(R Z87 u74 74)⟩,(R Z1072 u69 69),(R (R Z2086 u33 33) u42 42),(R u57 Z3111 57)⟩,⟨(R u1 Z396 1),(R u57 (R u27 Z1251 27) 57),Z2388,Z3327⟩,⟨(R Z699 u74 74),(R Z1577 u29 29),(R Z2593 u122 122),Z3757⟩,⟨(R u1 Z814 1),Z1858,(R u120 Z2791 120),Z4015⟩⟩,⟨⟨(R u84 Z187 84),Z1125,Z2185,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z465 u42 42),(R (R Z1339 u74 74) u122 122),Z2427,Z3415⟩,⟨(R u71 Z733 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2645,Z3910⟩,⟨Z873,(R u101 Z1895 101),(R u120 Z2834 120),Z4069⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u71 Z1169 71),(R u106 Z2251 106),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z546,(R u93 Z1496 93),Z2480,Z3550⟩,⟨Z770,Z1728,(R u120 (R u84 Z2692 84) 120),Z3948⟩,⟨(R u84 Z904 84),(R u101 Z1937 101),(R u120 Z2904 120),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4141,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u84 Z1020 84) u92 92),Z2050,(R u121 Z2941 121)⟩,⟨(R u71 Z361 71),Z1222,Z2332,(R u120 Z3305 120)⟩,⟨(R u93 Z635 93),Z1543,Z2541,Z3690⟩,⟨Z797,Z1817,Z2771,Z3978⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1089,(R u121 Z2102 121),(R u121 Z3136 121)⟩,⟨(R u65 Z424 65),(R u121 (R u93 Z1279 93) 121),Z2395,Z3353⟩,⟨(R (R Z703 u74 74) u110 110),Z1588,Z2604,Z3820⟩,⟨(R u1 Z828 1),Z1869,(R u120 Z2795 120),Z4022⟩⟩,⟨⟨(R Z272 u5 5),Z1129,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3199⟩,⟨(R u27 Z499 27),(R u27 Z1355 27),Z2434,Z3427⟩,⟨(R u71 Z742 71),(R Z1653 u92 92),Z2650,Z3920⟩,⟨Z884,(R u101 Z1901 101),Z2843,Z4074⟩⟩,⟨⟨(R u71 Z327 71),(R u71 Z1175 71),Z2258,Z3251⟩,⟨Z557,(R u93 Z1527 93),(R Z2485 u110 110),Z3610⟩,⟨Z774,(R u106 Z1749 106),(R u37 Z2710 37),Z3953⟩,⟨Z908,Z1958,(R u120 Z2909 120),Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4118,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z932 27),(R u101 (R u71 Z1988 71) 101),(R u57 Z2925 57)⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1204 u20 20) u56 56),(R Z2274 u124 124),Z3260⟩,⟨(R (R Z593 u74 74) u92 92),(R u93 Z1532 93),(R u57 Z2493 57),Z3644⟩,⟨Z779,(R u106 Z1756 106),(R u101 Z2729 101),Z3961⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4148,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1053,Z2055,(R u121 Z3036 121)⟩,⟨(R u71 Z367 71),(R u120 (R u84 Z1227 84) 120),Z2345,Z3318⟩,⟨Z652,(R u27 Z1558 27),(R (R Z2565 u58 58) u178 178),Z3743⟩,⟨Z802,(R (R Z1842 u44 44) u164 164),(R u120 Z2780 120),Z4005⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z1102 u30 30) u150 150),(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z443,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2409,Z3384⟩,⟨(R u7 Z714 7),Z1606,(R (R Z2618 u59 59) u179 179),Z3854⟩,⟨(R u65 Z851 65),(R u37 Z1879 37),Z2804,Z4028⟩⟩,⟨⟨Z293,(R u7 Z1148 7),Z2217,(R (R Z3210 u110 110) u122 122)⟩,⟨(R Z515 u3 3),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3489⟩,⟨Z754,(R Z1658 u92 92),(R u84 Z2677 84),Z3936⟩,⟨(R u84 Z894 84),(R u37 Z1908 37),(R u120 Z2891 120),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4122,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z947 84),Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u7 Z339 7),(R u120 Z1212 120),(R u37 Z2284 37),(R u120 Z3292 120)⟩,⟨(R Z597 u92 92),(R u93 Z1536 93),(R u121 Z2516 121),Z3661⟩,⟨Z787,Z1773,(R u101 Z2745 101),Z3968⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4156,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u93 Z1060 93),Z2064,Z3105⟩,⟨Z387,(R u57 Z1244 57),Z2382,Z3323⟩,⟨(R (R Z676 u30 30) u142 142),Z1563,(R Z2589 u122 122),Z3753⟩,⟨Z808,Z1846,Z2786,Z4010⟩⟩,⟨⟨(R u84 Z183 84),Z1121,Z2170,Z3166⟩,⟨Z454,(R (R Z1336 u92 92) u122 122),Z2418,Z3390⟩,⟨(R u7 Z723 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2642,Z3898⟩,⟨Z864,(R u101 Z1889 101),(R Z2829 u56 56),Z4066⟩⟩,⟨⟨(R u7 Z306 7),(R u71 Z1163 71),Z2221,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z540 u91 91),(R u93 Z1490 93),Z2469,Z3519⟩,⟨Z765,(R u101 (R u65 Z1704 65) 101),(R u120 Z2685 120),Z3942⟩,⟨(R u84 Z901 84),(R u37 Z1913 37),(R u120 Z2899 120),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4130,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R u84 Z1017 84) u92 92),(R Z2034 u56 56),(R u121 Z2938 121)⟩,⟨(R u7 Z343 7),(R u84 Z1219 84),(R u101 Z2317 101),(R u120 Z3299 120)⟩,⟨(R u93 Z628 93),Z1540,(R u121 Z2529 121),Z3668⟩,⟨Z794,Z1799,Z2760,Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4167,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1076,(R u121 (R u106 Z2093 106) 121),(R u57 Z3116 57)⟩,⟨(R u1 Z402 1),(R u121 (R u93 Z1268 93) 121),Z2389,Z3328⟩,⟨(R (R Z700 u74 74) u110 110),(R u93 Z1581 93),Z2594,Z3813⟩,⟨(R u1 Z821 1),Z1865,(R u120 Z2792 120),Z4016⟩⟩,⟨⟨Z189,Z1126,Z2188,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z493,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2430,Z3417⟩,⟨(R u71 Z736 71),Z1642,Z2646,Z3914⟩,⟨Z881,(R u101 Z1896 101),(R u120 Z2837 120),Z4071⟩⟩,⟨⟨(R u71 Z319 71),(R u71 Z1171 71),(R u106 Z2253 106),Z3239⟩,⟨Z547,(R u93 Z1497 93),(R Z2482 u110 110),Z3551⟩,⟨Z771,(R (R Z1734 u33 33) u42 42),Z2700,Z3949⟩,⟨(R u84 Z905 84),(R u101 Z1938 101),(R u120 Z2906 120),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4142,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u84 Z1021 84) u92 92),(R u120 Z2051 120),(R u121 Z2942 121)⟩,⟨(R u71 Z362 71),(R u120 Z1223 120),Z2333,Z3306⟩,⟨(R u93 Z637 93),Z1545,Z2548,Z3696⟩,⟨Z798,Z1818,Z2772,Z3979⟩⟩,⟨⟨Z141,Z1092,(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨(R u65 Z427 65),(R u121 (R u93 Z1280 93) 121),Z2401,Z3372⟩,⟨(R (R Z704 u74 74) u110 110),Z1589,Z2606,Z3821⟩,⟨(R u65 Z840 65),Z1870,Z2796,Z4023⟩⟩,⟨⟨Z285,(R u7 Z1135 7),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3205 u110 110) u122 122)⟩,⟨Z500,(R u27 Z1358 27),Z2435,Z3443⟩,⟨(R u71 Z745 71),(R Z1654 u92 92),(R u60 Z2655 60),Z3924⟩,⟨(R Z885 u20 20),(R u101 (R Z1904 u69 69) 101),Z2858,Z4077⟩⟩,⟨⟨(R u71 Z328 71),Z1177,(R u106 Z2260 106),Z3254⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u93 Z1528 93),Z2486,Z3613⟩,⟨Z775,Z1750,(R u37 Z2712 37),Z3954⟩,⟨Z909,(R u37 (R u7 Z1962 7) 37),(R u120 Z2910 120),Z4109⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469048 ok2469048)
