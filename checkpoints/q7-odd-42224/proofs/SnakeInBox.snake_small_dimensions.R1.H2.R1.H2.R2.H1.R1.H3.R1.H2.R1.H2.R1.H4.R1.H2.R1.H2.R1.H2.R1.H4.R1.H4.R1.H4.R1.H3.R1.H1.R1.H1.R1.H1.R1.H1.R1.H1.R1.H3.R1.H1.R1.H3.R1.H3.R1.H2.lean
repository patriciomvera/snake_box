import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2487187 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139650057355316) (lf 286739) (lf 286739)) (lf 125906229436579) (lf 7315496973) (lf 8188166236)) (node (node (lf 1302673) (lf 139652204838996) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 136354006221012) (lf 3195173)) (node (lf 1237015) (lf 1396146124410372118) (lf 1876069) (lf 3440993)) (node (lf 4228112411) (lf 140200551833775) (lf 7315693645) (lf 15301640199))) (node (node (node (lf 2483134469) (lf 12482895930) (lf 2483134469) (lf 2483134469)) (lf 11745419427) (lf 14027440332) (lf 1148555359906676926)) (node (lf 11879456905) (lf 16040452263) (lf 761947) (lf 3359031)) (node (lf 118209782145171) (lf 11585104751532957843482) (lf 1062977070777794724) (lf 3285391)) (node (lf 35736342749213) (lf 1153027620231053472) (lf 140203773485287) (lf 10201194520))) (node (node (node (lf 73735) (lf 16644571200) (lf 73735) (lf 73735)) (lf 15637717129) (lf 1531274456545771588) (lf 3547567)) (node (lf 1220629) (lf 1466419) (lf 121510666272924) (lf 3547567)) (node (lf 88520954929289) (lf 105565599989932) (lf 1071983720075411622) (lf 3219847)) (node (lf 106113677893785) (lf 97926681115943859833552900) (lf 811091) (lf 116558702215196))) (node (node (node (lf 684626317392527492) (lf 14227767375) (lf 684626317392527492) (lf 684626317392527492)) (lf 102816082649251) (lf 1540282755446358086) (lf 3227925)) (node (lf 99516339626131) (lf 12282388627) (lf 23623090268) (lf 3391829)) (node (lf 120407194837147) (lf 69823216705591) (lf 15906726059) (lf 12080701492)) (node (lf 12013854883) (lf 1477237857080344584) (lf 140754200363224) (lf 125355869110316)))) (node (node (node (node (lf 1335429) (lf 13087719478) (lf 1335429) (lf 1335429)) (lf 12148056197) (lf 15906480325) (lf 1720444884832075838)) (node (node (lf 1433735) (lf 139652339056726) (lf 1433735) (lf 1433735)) (lf 3154468903) (lf 6376104027) (lf 3227943)) (node (lf 47830836387863) (lf 100617327796375) (lf 13134568226422340206628) (lf 3539297)) (node (lf 6375858207) (lf 1581121) (lf 130307900350637) (lf 2031623))) (node (node (node (lf 9463472261) (lf 125356808634426) (lf 9463472261) (lf 9463472261)) (lf 15503581351) (lf 5704933395) (lf 17249009856)) (node (lf 1543675923) (lf 3288719405) (lf 6241820749) (lf 3522871)) (node (lf 7896026205551422750854) (lf 9224227823600260169882) (lf 13208364209916567371846) (lf 3441009)) (node (lf 35736342732825) (lf 811075) (lf 1144045712696787118) (lf 126454038577176))) (node (node (node (lf 1122439) (lf 14227767363) (lf 1122439) (lf 1122439)) (lf 127554490237064) (lf 1531274456545656852) (lf 3195149)) (node (lf 29139004497941) (lf 3557187603) (lf 8523604059) (lf 3375433)) (node (lf 119307280490633) (lf 1564735) (lf 860263) (lf 3408255)) (node (lf 864779649745649816) (lf 125908377182341) (lf 2056419) (lf 16644276252))) (node (node (node (lf 9887797121271134789636) (lf 15301640271) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1053944579064422562) (lf 12617996332616565440534) (lf 3326231)) (node (lf 99516339658901) (lf 169328347856932) (lf 23623073824) (lf 3539285)) (node (lf 981886983952621714) (lf 96114251527134608588390430) (lf 16846250155) (lf 12483354682)) (node (lf 29140078338083) (lf 1695949) (lf 1007707) (lf 100067638165556)))) (node (node (node (node (lf 1335443) (lf 117659958689846) (lf 1335443) (lf 1335443)) (lf 125906229502117) (lf 1695823) (lf 141304358985967)) (node (node (lf 1187857) (lf 16644882534) (lf 1187857) (lf 1187857)) (lf 11879702699) (lf 14832853203) (lf 3391789)) (node (lf 84022336846697872777953286) (lf 104465887019158) (lf 128108474425541) (lf 3457381)) (node (lf 14966595743) (lf 175926223028256) (lf 7449960551) (lf 85772107743256))) (node (node (node (lf 10000375941) (lf 12885450816) (lf 10000375941) (lf 10000375941)) (lf 8486322024707295297670) (lf 14430150867) (lf 3227907)) (node (lf 10403094675) (lf 4362477585) (lf 6241755165) (lf 3326271)) (node (lf 18143619768329) (lf 12550840493) (lf 13208364209366475784230) (lf 3539313)) (node (lf 4362346525) (lf 1859779) (lf 202317522370664) (lf 98966515908636))) (node (node (node (lf 1122313) (lf 15301640259) (lf 1122313) (lf 1122313)) (lf 32438613270563) (lf 119311307415701) (lf 3244303)) (node (lf 29139004465157) (lf 3959840803) (lf 69825364451359) (lf 3490121)) (node (lf 972865490711134344) (lf 69823350956091) (lf 16712016103) (lf 3539327)) (node (lf 1335331) (lf 1630279) (lf 1859763) (lf 102266124582956))) (node (node (node (lf 112711552868493) (lf 2031695) (lf 112711552868493) (lf 112711552868493)) (lf 11068532859376786243596) (lf 999917878962176150) (lf 3473689)) (node (lf 117110136316053) (lf 169328347742228) (lf 6913024035) (lf 3473751)) (node (lf 10478164982626875768844) (lf 106115691372719) (lf 7315742765) (lf 1597575)) (node (lf 55528357404677) (lf 1794255) (lf 17114816731) (lf 13087703092)))) (node (node (node (node (lf 1089541) (lf 139650191573046) (lf 1089541) (lf 1089541)) (lf 56628540137507) (lf 1712335) (lf 1153061709118554334)) (node (lf 10035244966473436856328) (lf 11745452199) (lf 14967070875) (lf 3424565)) (node (lf 100615985504407) (lf 1531963) (lf 1062977070778040516) (lf 3424615)) (node (lf 12819095703) (lf 12953575585) (lf 8523735087) (lf 102264782405656))) (node (node (node (lf 13221666949) (lf 116561118134336) (lf 13221666949) (lf 13221666949)) (lf 11879637129) (lf 14430134419) (lf 3416479)) (node (lf 12013723795) (lf 12953460909) (lf 6241755165) (lf 3440961)) (node (lf 1261025489527668744) (lf 12953493661) (lf 1071984270166999238) (lf 3539315)) (node (lf 4362346513) (lf 6778691653) (lf 202317388120112) (lf 10469531676))) (node (node (node (lf 84122371432581) (lf 2031683) (lf 84122371432581) (lf 84122371432581)) (lf 102816082665643) (lf 972894631594852500) (lf 3457297)) (node (lf 83418980840616371454885892) (lf 12148170915) (lf 140202699579551) (lf 3244363)) (node (lf 32437539397651) (lf 69823350956079) (lf 7449976939) (lf 10470088732)) (node (lf 87650737709102135901454371) (lf 1035941177349128326) (lf 140754200363224) (lf 11543371820))) (node (node (node (lf 918828892453732493) (lf 117661971955796) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906250925) (lf 136903762043093) (lf 3522845)) (node (lf 117110136283269) (lf 1499191) (lf 15772475619) (lf 3318163)) (node (lf 8117288054694580748428) (lf 105015911309471) (lf 7315693645) (lf 14227767303)) (node (lf 12148056227) (lf 1925339) (lf 8255283293) (lf 117659824472116))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 102266795671606) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12148121765) (lf 14027432133) (lf 884828)) (node (node (lf 1433745) (lf 125358687682646) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 119311374647448) (lf 3227941)) (node (lf 30238247673875) (lf 1396149973036613654) (lf 59930430971973) (lf 3473761)) (node (lf 6375596059) (lf 140200551833759) (lf 7315693613) (lf 15301927012))) (node (node (node (lf 4630618117) (lf 13893058618) (lf 4630618117) (lf 4630618117)) (lf 12282290339) (lf 1728595) (lf 141304358969537)) (node (lf 11879587985) (lf 16040583343) (lf 6241869853) (lf 3424567)) (node (lf 118209782210711) (lf 11585104749883086422042) (lf 1892455) (lf 3309935)) (node (lf 35736342749209) (lf 565315) (lf 140203773485231) (lf 116558433779736))) (node (node (node (lf 188423) (lf 139650862661696) (lf 188423) (lf 188423)) (lf 15637815433) (lf 1531274456545771540) (lf 3383707)) (node (lf 29138736029715) (lf 3691421747) (lf 121510263619740) (lf 3227973)) (node (lf 119307817394327) (lf 105565599989916) (lf 1908841) (lf 3416479)) (node (lf 106113677893777) (lf 125908377247941) (lf 811059) (lf 117658213859356))) (node (node (node (lf 24740152582149) (lf 14228774996) (lf 24740152582149) (lf 24740152582149)) (lf 129205167022243) (lf 1540282755446358038) (lf 3211543)) (node (lf 117108525670547) (lf 12550824099) (lf 193520355475488) (lf 3424597)) (node (lf 102814874558611) (lf 69823216672815) (lf 16040943843) (lf 12214255623)) (node (lf 15235080355) (lf 180326886850568) (lf 2056315) (lf 126455380754476)))) (node (node (node (node (lf 1597573) (lf 12214460470) (lf 1597573) (lf 1597573)) (lf 15369412773) (lf 13758931085) (lf 1720444884831944766)) (node (node (lf 1433759) (lf 126459138850916) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 6241869851) (lf 3326247)) (node (lf 47832447000599) (lf 105015642742935) (lf 13134550210374361710628) (lf 3375461)) (node (lf 86441664369572614550798358) (lf 35738356162593) (lf 130307497500845) (lf 2031751))) (node (node (node (lf 10000343173) (lf 126456320278586) (lf 10000343173) (lf 10000343173)) (lf 15503646887) (lf 6107619411) (lf 3162371)) (node (lf 1812111379) (lf 4362477615) (lf 761941) (lf 3359035)) (node (lf 1253401) (lf 12953542837) (lf 13208364209916567371814) (lf 3457393)) (node (lf 2214830105) (lf 1614019) (lf 7449976937) (lf 16644243480))) (node (node (node (lf 1237127) (lf 14228676692) (lf 1237127) (lf 1237127)) (lf 127555161342088) (lf 119311307530437) (lf 3326221)) (node (lf 46731190542357) (lf 3959873587) (lf 8523604055) (lf 3408201)) (node (lf 720660063086346376) (lf 35738356244535) (lf 860261) (lf 3441023)) (node (lf 864779649745649808) (lf 1026937276964839618) (lf 2056403) (lf 139648446742556))) (node (node (node (lf 86321394720901) (lf 15302516836) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 122610110881943) (lf 3375385)) (node (lf 117108525703317) (lf 169328347856916) (lf 1859683) (lf 3359063)) (node (lf 1286173) (lf 96114251522628260181950494) (lf 1941613) (lf 12885426183)) (node (lf 55528894275619) (lf 1679555) (lf 1007675) (lf 102266661453876)))) (node (node (node (node (lf 1597587) (lf 125356540198966) (lf 1597587) (lf 1597587)) (lf 125906229436549) (lf 647239) (lf 141304358985951)) (node (node (lf 3288473613) (lf 139653412798566) (lf 3288473613) (lf 3288473613)) (lf 11879702695) (lf 14832853147) (lf 3178801)) (node (lf 84023517546408279781031942) (lf 100617260679318) (lf 130307497681093) (lf 3506533)) (node (lf 10671579287) (lf 1441187619047604256) (lf 8523735147) (lf 94568200896536))) (node (node (node (lf 11074117765) (lf 13087801408) (lf 11074117765) (lf 11074117765)) (lf 11879637157) (lf 14698586323) (lf 3252619)) (node (lf 12013707411) (lf 11215908654132681342992) (lf 761885) (lf 3350935)) (node (lf 10330320810210796666888) (lf 12550840477) (lf 131407277777063) (lf 3359091)) (node (lf 35736342700049) (lf 1613893) (lf 1657385143260479536) (lf 100066027552796))) (node (node (node (lf 1677795333) (lf 15302418532) (lf 1677795333) (lf 1677795333)) (lf 58827831877675) (lf 121510330671253) (lf 3260687)) (node (lf 46732801187861) (lf 3959840787) (lf 105785658223678075989245982) (lf 3539273)) (node (lf 972865490711117960) (lf 35738356211759) (lf 16712016101) (lf 10200743943)) (node (lf 2617548835) (lf 6912925767) (lf 1728691) (lf 105564659515436))) (node (node (node (lf 112710479093893) (lf 2031823) (lf 112710479093893) (lf 112710479093893)) (lf 11879686315) (lf 972895731106496662) (lf 3490073)) (node (lf 99516339626117) (lf 12148170901) (lf 15504023779) (lf 3490135)) (node (lf 10805813403) (lf 106115691372703) (lf 7315742821) (lf 1695751)) (node (lf 55528894275589) (lf 1925327) (lf 17114816699) (lf 12080242740)))) (node (node (node (node (lf 872488965) (lf 105565599039546) (lf 872488965) (lf 872488965)) (lf 56628540203047) (lf 1695943) (lf 1153061709118554302)) (node (lf 10805715085) (lf 12819226795) (lf 9224371956933029675162) (lf 3473717)) (node (lf 118208171548823) (lf 11584834533905444192282) (lf 1062977070778040484) (lf 3457383)) (node (lf 14966579351) (lf 17248559295) (lf 69826438324327) (lf 105563317338136))) (node (node (node (lf 13221798021) (lf 117660629778496) (lf 13221798021) (lf 13221798021)) (lf 15637815463) (lf 14698569875) (lf 3449251)) (node (lf 14161207443) (lf 11879686289) (lf 121510733455517) (lf 3473729)) (node (lf 88520954929301) (lf 12953428125) (lf 1071984270166999206) (lf 3252619)) (node (lf 88521357631641) (lf 5704818693) (lf 1007715) (lf 13087506460))) (node (node (node (lf 9731907717) (lf 2031811) (lf 9731907717) (lf 9731907717)) (lf 102815948431523) (lf 990909030104334484) (lf 3490065)) (node (lf 86321931657363) (lf 12148170899) (lf 1004422578034032798) (lf 3342667)) (node (lf 50031738724379) (lf 69823350956063) (lf 7315742763) (lf 11543085063)) (node (lf 11208532131) (lf 7047012421) (lf 17181909224) (lf 13892943916))) (node (node (node (lf 918828892453707908) (lf 125358553464916) (lf 918828892453707908) (lf 918828892453707908)) (lf 11611185293) (lf 119311441764505) (lf 3522847)) (node (lf 6641530511650192507012) (lf 34638307581975) (lf 15504007331) (lf 3342687)) (node (lf 1302559) (lf 140200551866551) (lf 7315693613) (lf 14228185172)) (node (lf 15369281699) (lf 1053962173398220994) (lf 8188166236) (lf 125356405981236))))) (node (node (node (node (node (lf 1106053) (lf 105565330604086) (lf 1106053) (lf 1106053)) (lf 11611185285) (lf 14832771277) (lf 2089087)) (node (node (lf 1695889) (lf 126458199326806) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 136354006220952) (lf 3326245)) (node (lf 47830433718291) (lf 105015642841255) (lf 59930430971941) (lf 3490145)) (node (lf 4228112407) (lf 7084410014100092207262) (lf 59930162339885) (lf 15435874311))) (node (node (node (lf 2483200005) (lf 116560715481146) (lf 2483200005) (lf 2483200005)) (lf 15503515811) (lf 5839167571) (lf 17249059064)) (node (lf 7674638256168252833928) (lf 1450033) (lf 6241869909) (lf 3473719)) (node (lf 6715326495144419672198) (lf 12819325099) (lf 57731273252903) (lf 3375473)) (node (lf 2214846489) (lf 581699) (lf 140203773452463) (lf 117657945423896))) (node (node (node (lf 319495) (lf 1695811) (lf 319495) (lf 319495)) (lf 96768164659336) (lf 1531270608053633044) (lf 3227913)) (node (lf 29139004465171) (lf 3959857203) (lf 1826911) (lf 3342661)) (node (lf 119307280507017) (lf 105565599924380) (lf 7047274597) (lf 3359103)) (node (lf 106113677861009) (lf 117111747289221) (lf 679987) (lf 125354795368476))) (node (node (node (lf 24740957888517) (lf 14362001487) (lf 24740957888517) (lf 24740957888517)) (lf 1053937981860438178) (lf 1540278906820018198) (lf 3227927)) (node (lf 117110136283283) (lf 12550824083) (lf 193520355475488) (lf 3473749)) (node (lf 120407060603027) (lf 69823216672799) (lf 16846282987) (lf 12214919222)) (node (lf 8338730055520019054755) (lf 180326886834184) (lf 1040507) (lf 16644407340)))) (node (node (node (node (lf 1204359) (lf 13893025846) (lf 1204359) (lf 1204359)) (lf 15369281669) (lf 15906611405) (lf 1720444884026638398)) (node (node (lf 1695919) (lf 16644866148) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 6376087579) (lf 3309867)) (node (lf 47832446984211) (lf 855784546461073558) (lf 13134568224772871192612) (lf 3391845)) (node (lf 10805829783) (lf 1441187619047604256) (lf 130307833036972) (lf 17046683655))) (node (node (node (lf 11074084997) (lf 16644522042) (lf 11074084997) (lf 11074084997)) (lf 127005875298467) (lf 5839151123) (lf 3187075)) (node (lf 1812127763) (lf 35737416605713) (lf 6241820701) (lf 3522875)) (node (lf 18143619768341) (lf 12953542829) (lf 13208337187768711561254) (lf 3482023)) (node (lf 35736342732817) (lf 1630403) (lf 7449976881) (lf 139648178307096))) (node (node (node (lf 1368199) (lf 14362001475) (lf 1368199) (lf 1368199)) (lf 127555161325704) (lf 117112149942421) (lf 3162383)) (node (lf 29138736029701) (lf 3691405347) (lf 6376054815) (lf 3424585)) (node (lf 972865490711134356) (lf 35738356244527) (lf 136904835916005) (lf 3473791)) (node (lf 864779649745617040) (lf 954875284410613892) (lf 2056371) (lf 98967589650476))) (node (node (node (lf 95117487743109) (lf 15435874383) (lf 95117487743109) (lf 95117487743109)) (lf 59926672416811) (lf 119311441649815) (lf 3408153)) (node (lf 99516071190661) (lf 1387137825643986964) (lf 6913040483) (lf 3408215)) (node (lf 51129237069845) (lf 106115691405495) (lf 7315742821) (lf 12886007872)) (node (lf 29140078338053) (lf 1794253) (lf 8523833403) (lf 105565196386356)))) (node (node (node (node (lf 1597603) (lf 126456051843126) (lf 1597603) (lf 1597603)) (lf 8412526040113556504708) (lf 778319) (lf 141304358887615)) (node (node (lf 3288473609) (lf 17047683198) (lf 3288473609) (lf 3288473609)) (lf 12819243183) (lf 14967070931) (lf 3375413)) (node (lf 100615582834835) (lf 104465886920854) (lf 125909316706469) (lf 3359079)) (node (lf 12819095707) (lf 1441187619047604256) (lf 8523735143) (lf 98966247473176))) (node (node (node (lf 13221601413) (lf 12885549120) (lf 13221601413) (lf 13221601413)) (lf 11208532105) (lf 14295916691) (lf 3326211)) (node (lf 14161191059) (lf 11879702701) (lf 6241820749) (lf 3375425)) (node (lf 1261025489527685140) (lf 12550774941) (lf 128108608413863) (lf 3391859)) (node (lf 2214797329) (lf 5704884293) (lf 202317522370608) (lf 102265050841116))) (node (node (node (lf 1677860873) (lf 15435874371) (lf 1677860873) (lf 1677860873)) (lf 10994736874783114616866) (lf 990910679573217476) (lf 3293455)) (node (lf 46732801122309) (lf 12282405043) (lf 140202699612375) (lf 3162443)) (node (lf 1269787) (lf 35738356211743) (lf 136355080093924) (lf 10201653272)) (node (lf 2885984291) (lf 98531217821735768159698950) (lf 137454121795762) (lf 11543273516))) (node (node (node (lf 112711552966797) (lf 17046683727) (lf 112711552966797) (lf 112711552966797)) (lf 11611234469) (lf 999917878962077846) (lf 3522841)) (node (lf 117108525670533) (lf 12148056213) (lf 15772459235) (lf 3539287)) (node (lf 14832378013) (lf 140200686117047) (lf 7315742765) (lf 1105999)) (node (lf 10773348923200854310916) (lf 1794243) (lf 16846250171) (lf 13893009460)))) (node (node (node (node (lf 2483101701) (lf 12482797626) (lf 2483101701) (lf 2483101701)) (lf 10846928735012479320070) (lf 1827023) (lf 1153061709118423230)) (node (lf 11879456909) (lf 16040452267) (lf 1810525) (lf 3506485)) (node (lf 118209782161559) (lf 11585104751532957909034) (lf 1044961022799544484) (lf 3506535)) (node (lf 14966841503) (lf 141300197744817) (lf 69826438291503) (lf 10201096216))) (node (node (node (lf 7231862348606289805445) (lf 125357211287616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15637733513) (lf 8043744303020015894674) (lf 3482023)) (node (lf 12013756563) (lf 12953460881) (lf 121510330736797) (lf 3506497)) (node (lf 84122774184073) (lf 12148121757) (lf 1044962122311188646) (lf 3449251)) (node (lf 106113677910169) (lf 6778560517) (lf 1007699) (lf 10469629980))) (node (node (node (lf 10268778629) (lf 17046683715) (lf 10268778629) (lf 10268778629)) (lf 129204227498147) (lf 990910679573102740) (lf 3178773)) (node (lf 99516071190675) (lf 12550856883) (lf 1144036915530023070) (lf 3227987)) (node (lf 10404368998033204142098) (lf 34638576148527) (lf 7181459499) (lf 11543830572)) (node (lf 15235063971) (lf 180326886850628) (lf 17181909208) (lf 116559775957036))) (node (node (node (lf 9961593105864873607174) (lf 126458065109076) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906218125) (lf 136903762043033) (lf 3359011)) (node (lf 7822122132367603810436) (lf 1396149973036711974) (lf 15772442787) (lf 3375457)) (node (lf 4228128799) (lf 140200551866543) (lf 893005) (lf 14362001415)) (node (lf 99517413499043) (lf 5167947789) (lf 999532) (lf 126455917625396))))) (node (node (node (node (node (lf 1204357) (lf 12214362166) (lf 1204357) (lf 1204357)) (lf 15369347237) (lf 14832738501) (lf 1720444884832075870)) (node (node (lf 1302663) (lf 16644751446) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 1794139) (lf 3211559)) (node (lf 30238650343447) (lf 105015642841239) (lf 13134568226422340206660) (lf 3514795)) (node (lf 6375596055) (lf 9371810785588751483038) (lf 7315497005) (lf 15436144742))) (node (node (node (lf 4630683653) (lf 117660227125306) (lf 4630683653) (lf 4630683653)) (lf 12282355879) (lf 6107603027) (lf 17249059008)) (node (lf 1204243) (lf 35737416622125) (lf 6241869853) (lf 3506487)) (node (lf 7895918115861830975622) (lf 16845889723) (lf 61029808136231) (lf 3408241)) (node (lf 4362346527) (lf 680003) (lf 1076488969238724782) (lf 125354526933016))) (node (node (node (lf 581639) (lf 1695939) (lf 581639) (lf 581639)) (lf 127555161342116) (lf 12544200348022960848916) (lf 3178765)) (node (lf 46732801122323) (lf 3557187619) (lf 6376087639) (lf 3227975)) (node (lf 119307817394325) (lf 102266662387868) (lf 7047274597) (lf 3383707)) (node (lf 725166411895472272) (lf 125907840311429) (lf 1666398938913718322) (lf 126454307012636))) (node (node (node (lf 9887797121270329483268) (lf 14362992726) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053944579064430763) (lf 1540282755446259734) (lf 3277079)) (node (lf 86321931657349) (lf 1482805) (lf 23623090208) (lf 3490133)) (node (lf 981886983952629915) (lf 96114251527134608856825886) (lf 16040943787) (lf 12482723847)) (node (lf 1351717) (lf 12175328519692063703106) (lf 1007723) (lf 139649520484396)))) (node (node (node (node (lf 1335431) (lf 116560447045686) (lf 1335431) (lf 1335431)) (lf 99517413499013) (lf 15906480269) (lf 14093884496544365527102)) (node (node (lf 927837191354318982) (lf 139653278580836) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449600047) (lf 14967087323) (lf 3326251)) (node (lf 47832447049751) (lf 104465887019174) (lf 13134568226422339960868) (lf 3424613)) (node (lf 12819112095) (lf 175926223028272) (lf 1957999) (lf 17046757502))) (node (node (node (lf 13221568645) (lf 139650460008506) (lf 13221568645) (lf 13221568645)) (lf 127005875364007) (lf 102157552558725185994768402) (lf 3195139)) (node (lf 10134659219) (lf 4362477613) (lf 761933) (lf 3277119)) (node (lf 13745439023113) (lf 12953542813) (lf 13208364209916567142438) (lf 3506545)) (node (lf 2214830097) (lf 1728707) (lf 7315726385) (lf 94568469331996))) (node (node (node (lf 1630343) (lf 14362894422) (lf 1630343) (lf 1630343)) (lf 32438747504683) (lf 121510599237829) (lf 3211535)) (node (lf 46732801155093) (lf 3691405331) (lf 8523603999) (lf 3457353)) (node (lf 972861642219094152) (lf 35738356244511) (lf 15638257893) (lf 3506559)) (node (lf 864779649611399312) (lf 1026932878448541828) (lf 1859795) (lf 100067101294636))) (node (node (node (lf 95118293082253) (lf 15436734566) (lf 95118293082253) (lf 95118293082253)) (lf 24741897609229) (lf 999917878962176198) (lf 3424537)) (node (lf 117108257235077) (lf 1387137825643986964) (lf 7181492323) (lf 3424599)) (node (lf 10478164982626875818004) (lf 140200686117051) (lf 893035) (lf 1105987)) (node (lf 55528894341157) (lf 1925325) (lf 17114816747) (lf 12080144436)))) (node (node (node (node (lf 873787397950718084) (lf 16644489270) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 909391) (lf 141304358756543)) (node (lf 3288604689) (lf 16040468655) (lf 16846151899) (lf 3391797)) (node (lf 118207768879251) (lf 855784546461073558) (lf 128108474179749) (lf 3408231)) (node (lf 14966579355) (lf 175926222913568) (lf 7449927727) (lf 100065759117336))) (node (node (node (lf 11074183301) (lf 13893107776) (lf 11074183301) (lf 11074183301)) (lf 15637733541) (lf 14698602707) (lf 3350935)) (node (lf 10403111059) (lf 12953460911) (lf 6241820701) (lf 3408193)) (node (lf 1261025489527685128) (lf 12953493677) (lf 131407143526599) (lf 3506547)) (node (lf 4362346521) (lf 6778626117) (lf 202317522337840) (lf 105563585773596))) (node (node (node (lf 9739988966106397196292) (lf 15436636262) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 96218878664867) (lf 990910679573217428) (lf 3326223)) (node (lf 83418980732527781374738436) (lf 12550840499) (lf 140202699612319) (lf 3195211)) (node (lf 32437673631771) (lf 69823350956087) (lf 1925227) (lf 10469212167)) (node (lf 6644129827) (lf 963883583311200390) (lf 141303956185305) (lf 13087637548))) (node (node (node (lf 918828891648401540) (lf 17047347326) (lf 918828891648401540) (lf 918828891648401540)) (lf 11611234445) (lf 999917328870719638) (lf 3326235)) (node (lf 117110136348821) (lf 99517749035156) (lf 15369789603) (lf 3211615)) (node (lf 14832345229) (lf 105015911309487) (lf 893029) (lf 1695879)) (node (lf 11611185315) (lf 1925315) (lf 16846119099) (lf 116560312827956)))) (node (node (node (node (lf 4630585349) (lf 13087752250) (lf 4630585349) (lf 4630585349)) (lf 10847144907794593103878) (lf 1958095) (lf 1153061708313116862)) (node (lf 10805715081) (lf 12819226791) (lf 6241869909) (lf 3522869)) (node (lf 100615985488019) (lf 11585104751532957909018) (lf 1062975421309026468) (lf 3539303)) (node (lf 1318945) (lf 141300197744801) (lf 110621361574202983892762670) (lf 13087473688))) (node (node (node (lf 1105927) (lf 126456722931776) (lf 1105927) (lf 1105927)) (lf 15637815461) (lf 1744981) (lf 3514795)) (node (lf 7748434236364146507923) (lf 864788446912544912) (lf 121510666338460) (lf 3522881)) (node (lf 119307280507029) (lf 864793395117523100) (lf 1071984270166769830) (lf 3187075)) (node (lf 88521223381137) (lf 55531042021381) (lf 1007667) (lf 13892812828))) (node (node (node (lf 10268844169) (lf 17047249022) (lf 10268844169) (lf 10268844169)) (lf 129205167038635) (lf 1761367) (lf 3195157)) (node (lf 117108257235091) (lf 12282388643) (lf 6376103969) (lf 3375445)) (node (lf 87421711769747) (lf 34638576148511) (lf 16040960235) (lf 12080021511)) (node (lf 11476983971) (lf 1477237857080344584) (lf 16712007896) (lf 117659287601196))) (node (node (node (lf 1187975) (lf 16644735060) (lf 1187975) (lf 1187975)) (lf 8707655931444491223180) (lf 136903762026649) (lf 3178789)) (node (lf 7822230220957683957892) (lf 1396149973036711958) (lf 8634112179769926238370) (lf 3408225)) (node (lf 2080595991) (lf 140200551866527) (lf 892973) (lf 14362402902)) (node (lf 125905692565667) (lf 7315628109) (lf 999516) (lf 16644472884))))))
set_option maxRecDepth 524288 in
private def p2487187 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x81c4b34a43805e1472520c41f083614fa4b8c311061e04644b84a3f844e0c3a248c491091e11ba51ec37306e2023a51dc04d009e14fa4a1c2bd128528e61c08383011d28de02f80a4946b13d428d4a338afe180a518c5ff0b7a1102517c42508c928b6017824494570a942dc44c389e614e225fc4c307da12fa514c769011d289e08084c508e12896106851a9447096c0f24a218856131c2304a1f8bca182a50ec73f0c56000a361c73b0d85286e08084648c8b1cec3224a1989f6175250bc54907a628561ee846114271bac36446ef89ca18ee31d86ee942311cc23a843709b9283e0698425141b0bac46cc8d908851c1627487050e0e1af41c84a0b88b611742188484941317ac36dc4b30bfd0f9e36d83e6940f189c2ee4a058ad6180a501c137117a0e5a386c7430e19280606789fd827219ce4fe867293ff033c17549fd8e0e1a7417549fb85860c024a3c31306220a7c4a349f9861a08d417b49f785aa0bda4fac2f70ba611624f9c5bf0c010eee2a483bb13e214b429482190b2222aa4f8c4ef09e222aa4f7c4ab088527b62de844293d7041c081863293a70ee44e949e98b8a110a4f3c4c508ed279608582fe93c7154c28e49e187a614b2326c22312250ace159864d00f9277e0d584e8921f15dc2fe466f8e7a19ba33ac5510bb1190632086748c9f193c03e46a185960d2c085890e8c871a8432186b5072127761e989db89da14a24ecc47f11290a46148826693af102c28f49d5921213a236cc6d907cd236e0d483908dc3236c37049d389da141a4e8c11d08e5273e1dc854b0a1d26e605b89b8939b034c4e54935877224d24e5c4ad077211224e4c9251129271e0db8390938b0d2418749c382020c424e0c121062525464a888b4937f04741884141828209124dec223061d26ee10b852c84d30a640ef82689373064c0b449b78e0e19ca1c6c135071a22f645e866e9367268410689b2936b0b5418949b38492146c28e8409005e0f324d8c11d062526be2bf88a6935b153c12349ab80860114180470d8e1a26a628485bb0bf91bae3a386ea934f071415e83a086d701f41b586af8ca61c8435749a58aa6083412449a38322028c047465d8006035c315873f0cb9268610683c90a39267e08c808e933b0d5c1c747458e8a1d1c34a499b845614f24ccc0ef08b11b5627d82250a7918b631686d507cd265e10d82190c65265615885b8839f17942fe41c9839202040e74197832e126426e4993884a118a4c8c4ed0a55263e2f6831c931b16fc305498b8b7616fc28586e791720ba2371c2a1052e092a31fc73d0dc5111e34e863f0dce111a4c4c5bf0bfd261e2ca85b08daf1b5c1f3498585960d2c18f4983858a0bba4c0c37d06fe023a4bfc1f7048925f6170831092f7132c305497986f60c424bbc22706ee0c324bac5cf08ad076e12581db0499247625584e88e2b247438a497386da0c424b8c227011d25be23f80eb029d25b6103824c92d707ec124496989e614624b3c4f30a3925961c1831092c708ac124469785e218e631c869692c3037417b49018be60ca231cc6391201257e2f2895d8b0617f24adc8c50a5925661a4832892af12dc4aac5eb0bfd111e22385bd0bfd1c4611182df062518f631e871092a70dd430d49519172142a4a7c7110e5a1b924a6c22712970dc418a4949852a251e0c7808e928b0adc113824a8c7b0bbc31e869a8cf3190433c4943856e023a4a0c50f127f1c9c49ec7430e1924ee38686390e4e16e249cc6ff09d124de21984568c7718ec3804935884a1112348c7430d21240e27489030dc124ce38686390d6e0e32498c6930d6d24be15c8244925b080c3f0484b9096005a495c77b10c6023a494c435017d1c3e39e870e903f207c3b48016924f154c2f049258aa6176a491c607124323c437e491f88f2177248ec7470e49246e35087470cd524662c8891780fa0f9c32787410dad24561fc84c092270c3c1898199024d24462e7844b0a39243e1c888c105fd24362a685da92171394484c6bd120f1c1c38245178bae145c22c490588fe177a481c7430dfd240635b839691ff10c423948fd8c0e23ee478872491f31824470c8e10e891c6639e87188d53190435448f78aa6146a47ac4ad11e706c427248f18e8e1d12477c4f30a9e14ea476c193016e0492475c74b0d471cf435148e985aa08ac187853d0a7e13e415185a891cf1d2c472c73d0ddd238e21985d491c31d1c35a469f8c821a7a46fc43108dd237634b88db8e8619b2282c56b0bf9140e2ff86030b7e141428182e908822366466869c91af037c21a845691ab12dc2ff47338e66171a469c425096e110a32bc49d0c0518de03e86370cad234625984e4919f07bc17448cd8c7e1b9a465c2c505d5232623f85dc918f082c17b443b88761752462c70b11871d1c38a48c18d6a22fe3a386a0917b1cf435c4633800601f431787410c9d18c600186330c6122ee28488b98d3622de3968710916b0b1417448b385860ba2458c2c305d522be374838d0d7f190435f48ad8e861b82455c00307ce18c439d86d891530b0c17486998c761a6231ac0030c6e18d2453c5eb0bf91a4e3a186968c9b193439f8692914b0b7c18848a3905220941dc844087ef0fdc00b48a18b860bf244fc21b0b2e14aa44ec10f099a0d5444dc4630b8a0bfa44cc4b109d1225e25184c709c9) (ReplayFast.packedGroup 6 0x11442ef4b218dba1c7258fc5d3086a0bdc58ec20903f2207a548c4e9152216e258bc67b0e052c2e585839693eb0bdc4fa82db05b22c5a58dc4f30a792c662e98456962f0f241d54b158bd6200a589c3551623069c1c84a01836e2802587c2af0afe0e4c586c5b916171b3c35d484f917e0bf234bc47911bd0a6614f82a10c3500760668697072e007442741df8532077a584c1f305d9077e0ef8264960f0b0c1ab82fe92e71aec36785b68c930b54187418185ba25ca033c16f02e2060403386490c9d2c1633e86a4933f115c01c83ce845f28f41878311045e267a581c42b085a22aa131c26303c92c0616f82e107552bfe16682cf00052bf619c87b491f7181c47d85b095f7132c3034aa58dd623c42308aa50c0d2be618f80ad15ef0c7418f855b02ba19dc1f349239246138257ac7b106761f32579c4ab0bf52bc616d82d90e7123ae0da891c86c30d841658a8f11d62792577c6230bb52bb625585fe95d703cc070873a85a70b4c214865886bf0b2c083835e95d317042964ae78eae1ee448b4ae58aea1f42571c2d9002d2b861b0860895bf06cc1cb4add86ea0c4256dc339066e1eba56cc17f063d2b5e25a8ad58afa17ea569c41509c12b4616d8736959f26ac3b14acd90d221443c0891695971bac2324ac989ee147a1afc35f05fd2b1e16a8375061d2b160d883909587010c020813695830ebc1d885d4957f10542734abd83460d3c1c84abb819e232a55cc417082a181a1d4c3a707521cca55bc5790db12ad61a8860a956706ac2568a8095630b54557c39b061d2ab6367869a95571654303498f91f616ca136c26d131d29d641b8a749553232c1a88aa69203002c48046398c72232a553c93107212a4e5498472954b0f442c7853895470d641ad8650954324f43654a9f8dca22dc2854a9d8bda0d444bd4a9b8abe169a54cc0af024d2a5e23186eb0cd52a5649f85b29527048c26e846e95032a042db4a91920e1cba547c5ed12f52a36279854d0a352a2e2f68a7c951314e429e82a10b512a1e30388e708c12a161dc850a9507127c25483e695031cbc53fc90709d129f62ca860894f71b343944a798d9a1d2a50ec00b1439217e005885e94ef1324267891683b3094427881d894df002c5374a75802a004c005873494e703cc0708738939f15ec4e74a718cf619c2537c013002a1b5a50ec0150026207a480c01500261c1a42fc01500261ce242dc2af0b71215e2a684f310a7147428d84090799213e45e81389097168429c4847832602dc09448338b96115a404c2ab0ade245a37dc6370df51fc627a85d48faf0b741bd89008f770b9417183f48f3f0b1c16486308ef7016c05247778c0617f425384b90bce1b623b8c5cb08b11d662e9845a8e8f0b0c17f474385860bf23a0c5d305c61cf61d5845a8cff2874318867f0db216040fa40178eaa005a39cc78b0e711cde3b287368e6b1db439a472d8ec21cb239dc77b10951cae3bf872a8e371e1c38d47078eb21c1a37cc7830df11bce3c786f28daf1d7436b43fb8eee0fea1d6c04f07590f5e20d83d687b3106c1ec46b38eee1aca1eac413074a0f521fdc77107f5005600a83fa8017002c1fd401380260fea00bc79f002d1ce642d80168e6f202400b47359066005a396c7f1002d1cae42780168e37215c00b47078f76005a37cc853002d1bce42f80168daf1f5c00b46b3908e005a1fac3f5002d0eb61d68016875f0ebc00b43eb87d6005a1d5c3ab002d0ec61d880168d631acc358468f8d661a3a345c6b30d151a1635986848cef1acc33b46698d6619a2325c6b30c9501f637c807c885f1cec21746898e761a22341c73b0d05199639d86648cc31cec33046c78e761b1a360c7410dad000e3a080028cbf1d0432f46498e8219220c5c6c103151b3639e86cc8cb31d0c32c46558e0e195236ec7070de51b4638386d081331cb404c46cf8e5a1caa33ec72d0e3519ee39686ce83b31d1c0ec45c78e6e171a32dc7390b8d196639a85c6885f1b7421741d98cfa07620c5c67b0315026632c80988cab196c04c407d8caa01f2328c65100f90eee1da83ba93d7010c4f549b3801626ca4f8c3a913e1299e16e831092ef0b744bb421d808a0872088c0430221087e022821e885f0e9c217459f882e167a269c41509a50f061d183c080af010402b43d5808e0f52089c0430225268e1bd8a66884310744d143cd87560f32030c04900c1106620c8420824f012c0934129809604a2092c04b0249169e20f85a68463013411844dd883a137221ec3af08790f2e1d583ca879f0eac1e745a9883e16a227fc3b109fd136e20e84da87af0eb41eb43d9875a0f620cbc41d032d23b602588ec932316544c84a6d93da17fa535c22b048d194e329807c94d3163c3104a678be61882532c4f30a3518be0858826800718bc0014a6380b60912356c6c10d591aae3a386aa9293028c4a44a6189ee079239fc121062118ae00181f50c561cfc33f47338e8e1cca52fc05d02a12976262846e94b7048c1884a598b9a18724f4c9e905d5295e08e8474861b28a404782dd061928a64118a28861b012c026830c94ab017c0a54721840e1482357c58f0b6d1a063a0868086cf0d9c357807c8ca71c843294a538996287a528c82f0996209a527c205049929360698a0c949717942ff4a4987661482523c5bd0bf5291608b847092cf)) (q (ReplayFast.packedGroup 6 0x8ac41585490b2e16da5d0c36b0d7a241c1cf8799036e139a5cfc36b0d7a241c5cd84a1073e1e640db8b9911fa1d9c40e882105622e545cec4cd09cd0dae5cd84b30f6a0e7c3cc81b7123223f417c876710420e5c15782b10fa20dac115833d10561fac2a483d316992e6e1cf8799036e2e6447e82f90ece207441085ff0c0616f42f48b9b0dfa1c2437586bf072e0ac4404836b0212118a5cdc39f0f3206dc2744b99895e2e5e2be8602972715bc5c94b958556202448b8b938bce17f21b5c39106d60e5a5c8c8fd123208ac415845f073e1e64311882f14a217942ca86070e9e241c0e788d10afe1ed419d87d086d70aac1b54aaf8b32164c48b49dd805600dc1244933805e00ec1244919926623f422f87691232206c311882f14a22e443a6867d07ae2abc2e882e105be14f440f882b136615244ee8828923324cc47e845f073e1e643b483890c4e24643f583d7172620ac5c6853d0c2a17441874b93836e0be43b3881d10420f4c2a48b4d1726174417082df103e26cc414857709da2e543814b9390461da41878313069228e40808391161e1ae43e8866f057604dc028824a926723f41cf879905f21d9c40e88210a8615442a9882b105213b41e985770cca20bc311881b036e2e543818b4d0fd6246616a893306251c0e26684c70e0613a42578b930b7216c4155891897271c9439888c30d7e14a45c98390972b01544ca8a7b17091c0e37e87090e06230c35f86cf0a520e444ca8b938b2e0daa5a6c4e7169a1bf438086eb0d9a119c09783e29723179450f8afb0692163c2ca830f105617442a8853a971f154c1038246930f15244c348d183562342524c57f066e1f42499c39f0f3223f422f8a4905aa0e243b48913061e047c057834913ee079c101820b0fa220a45c58b8d105613b42c182af0a8a06dc4998508971b154429f4b8b8c2a0a8c1c34a498ed20f5a47ec8fd1716209247ec8271492206c311882f0bca1da423c85df0a86154c2a8882910560f642bb859511be261c26288fc967f2cfc37f4b618afe1f442b5854916c12e2e4138a49103612ac3118b7894932e344148b8b073e1e642ef81b708f22094255891d0dfe22b430185ff0ad615fc2de87d10882081c5244b8d971615dc2ef847914f220925c5c39f0f32175c0db8b898aa220ac2a187690aa60f64414857709da2cd441288df0862131427386ff127a141c30183b3093a115259ac57713a624744838712954b2cd4332c577039d0e7e1cf847d0bae11fc413882509561094332881b0c4620bc52885e509c2248c37e86ff0b2a22b44158b2f09e62a92332c39f08fe2094255847d104e1da41eb85d702561d9c40e882115da16ec2f385e90cca1c0430184e109d215ac2bb857d0afe13340dc882907ce1f4431b880913362d865b0882a933715241e985971691199621284ab05f22074410863f11ca2cbc4f78441076a1b64332899b10560f4c2308465099a02a4088499b89e6266a5c2c54907a60f8a5bdc4ab16f3292c417494b920e13821cfc5df12960e7c2a887690c4e0f64599c11d13a211d42e9861706210e7e08e88230ed2188c5b88b790a6a0c4c18a82e105be0e7c51e881f00b205424a5c5df1666209c4a585e30b7616f42f285e70bd2177c2a183d3170a20945bd83dd07722cd25c3c63b08c12e161e9882f0bbe150c41187690ece20744108b850c06127425784b307ce1ed4075845d0766285c5b284c5099a163c2cb86210c6e024451c4b859702177a4a5c5df12962bb44128b830bfd252e2ff84ab104a127425987b501d611741d984230ba6150c411876912960f4c1ee86270d921bac232810112de0c440a6809f14712e0e24e84b308ae03ac3da49db8a8a16544ed49918a8a26425c0c577166927762ca89dc96ff154c2ef4b7d91661faa1b5c4cb099a0daa4a5c623129620bc2ca8101023a209c52883d315f6239c2334a798956180a4a5c52316f2209c2a188230ed20f4c53c819f037a07140e0808f0f6a252c259821709d21bf4461852d0b7617fa53cc52316f2209c1e9854314f211fc2eb882509562dec1f180510296030459d84c514a20dd452cca5906212dee41284ab084a1b2c4568553114529e61e985dd02a2188c028882f0b2a17941f18a7915f52de623e88230ed2177431183d916e12dde590846696eb11cc237819b015e04925a9c6a70d461b743a58b5296e724242734b7188ea11cc50885d3033a296a5a7ca8d169e14625b7c5510bbd2db6158839696d71afc1c74b69884a11825b3c3b3077220a42db85b1055e15ac39087d096cb0f742948b6391861b225b0c20715192ade2b68ab696bf10c422a4b5d9242139a5adc5c10a512d660858b5793ca17142314b55938e1ad437588f116a7118c2de897a96a30f442334b4f80760f325a6c4e70dfa1c24375869f08c2171417546738ce604d25a5c5510bb52d2659e85b6968f0e54460c8c10e8d2d1630c861b098a0d24273890907292d0e2628618968315ec2d94b3f915a110a59ec7150a511c66294871d0e321b743a584610b7a2bea59dc4250886118459cc8ad0dd92cde4a78440966b154c4144b338aa220aa370c1a908861b8409a4b318e661a52597c425087e228a542c4ed15092cb607280f9103d2cae1e98826952312b40d88a9096530b643264b27848e09240508060964b06ac09a4b238a42) (q (ReplayFast.packedGroup 6 0x209c5c1cb890bbd2a5e0968803170617140c28107034a133454b8136970704b44018185020e2d9c33581a5026d2d9e0968803030a041c45f86eb13ca0d541b28189103620bc3118b4b10560f4c2334b618bca1a9c35189b70dba241c3a5813708c62bec0da842b155e12bc2704b058dd6119a299c2eb0a6617fa2e1c10b07a6170c23285c50b820c04582852c8b871bd437886a90cfa0c042e1852c96af0b6416d881e965f12ac2724aa58bca18140968803030a042c22f8a5112f61d443a786a90dba2d5a4c7c5c508c92486305892109c91dde21884790d2e23fc5ba819b08ae123c26e43bb94f60f921b5ca7d0b2a263a0c2c799025a200c3b3881d104206143bb836b0c46206c58983bb104a11fc5bf85df1052150c2a88b8110562e445528827165e180a552c2ab0562194432284ed07a62a841db83bd00ae0f8c36486eb14422e52550c5070d0b2a841ee43bb8d0a1ddc3f5836b0c46206c09688030ed21d9c40e882109562364414855316fe11f441383d7084a0eec41584f30a7a085c55283b308821b7c31f88bf0e021d0c5c9860309c224741a9857d0372254a552c4f3140a14621ddc425025a200c25582c30ece2074410854907a62a944f78441004e031c1da8ba3077627c438b88c30cb21c942f3860316ce16b45a64aa587a6152421282c30dbe1ba437286eb11861a7c33d8a2108ca0bac1ee80a9077523662bb8a7886d7232441285db0bba0dac5a5855308fa1b944158829104e19ec46c46858eee1a1440d8aef163a292431185430aa2154c412836b105620a44a789d28d0b04b44018767103a20845898aa506a62d841cb82b10d0a2e042fe86030bd22dee2578b9496c304b440183530ece2074410838b03721a14595c54317022e42342cb930ece207441085df120a1a1423e88250d9a209c255870109c2180c2be8952963f24744124aa5871e0e4415781b10fa20cf43da47778eee177c552882e8eef11fc5bd41858f321ae436681850d0a1faa1b5c5dd124a0daa342c6850c0612ac412847f01e22c7c5c146858ad615dc414820b0aa62d842908a8d0bbe0ecc415847d16560f720c2c12d10060b0c35e89070d6e1a4c35a88bf0f321d9c40e88210d0a1d0c180818502022e7c5d0881b06a60ba417580a917261ddc255891d0bfe180c0dc85e90afa245a3bbc0250f321d9c40e8821104a11fc2ef8553105207ac2bb86310eee19725d0c6bd120e188c41785e517422bb44128ba70db61ed25d3c1c101d605325d0c47d08fe294441284ab09c12e7e49e88ad124a20a41b58b9f0bc11a16096880305861adc49e88ad0d261a1417580c1124a20a41b585e10a86154441584ed0aee141c30189d30766127422e882486d711f423f882706d620925cfc5430aa220ac2bb89d311922092342c12d10060b0c35b881d10422e7c40d8623105e179434982e905d6073c5c985ff004a074c2508684973f04b440182c30d6e1a4c3b3881d10420ba4175802503a62e7c1a9835517422e962508ba38bd217fa5d0cb9303a61aec36786850c0612bc36c89170d1226542a4821e8d0b15dc2bf857d03ea1a141f34b9f8d6a22fc09688030ece207441082ff015218c431a8b93173617a45cc83e6973717fc2fe83ff09421b625c8c5b90c0617f439884a1095e179c35f8b4c970f22b42204b7b96f620925bcc5e50bf52d361c7839716260d4c0dc8916965f12ac412843117052cb62a685de963b188c4644a139426119a587c6230bb929665c384e092a71334263891691fb19f43724703929e23f21b5c4ab165d04b609687eb06d62d2c41585db124a20a42bb85430e0620944e98713119a1c2c37583b905aa23f406089f7046e2c7418985fd020204842de882707a61192381c36b124a20a409687eb0bb6150c16a88c9123e1e64332882f0e0627dc11b8203061e1f441a4895306ea206a4a9c1b7161d1c0e3b48b2d01ca2ca2299c0c1093a115a178c2f105d203343cf43998c9e1944001879f01860baa096c12d10362e44412836b05f21d9c40e8821123e176c46488270a861e640db83990562154c5a58829105615dc27683d30e062d321ccc1b70a860e5c35d85530d9e20a40e1c5770b7104b61b581c3025a1f4419d87b509662de41ba82b9074104b60e18b91104a0dac48f882711921e642ed8543073220bc1ba83a1054a15fc2dc85fd0e4a1cc439785bf0bc616f4375869f120e187426284e708c604b417541c3873220bc1ba81c287330dac173caa50bb5071e4a9861f0be2136a0e1c36b0322071c5c88825123e0b9c4118769068e070c0ba808f073217342f8830f09b60a8430f4399923e23242ed89530c3a0a6426d85330629071e5c8882506d6247c46485db07320cec3da84b316f206440e380831736254c30e84db07f2123c2998a59062914ce21983f9024e004417080af061e238c22d85330a2213fa5cdc5cd0bde17c418784db0c3e296629985a6832306340c88a5897230dac451c8a3124a20a248cc67b1709228e2bb88a30b7a2bca451c3b90a9615dc280843f0956228c37288b70a0e16ec2fd48d98772151c1e983dc819f033c4c485ff13fe16f446c48fd895611221b5c36b1722206a1cfc35906b6245a1b5cb9b173212841cf8799123223f43b3881d10420dac35c86bb0d9a1b3c5c98b9f174213345d18917045620ac02a8b849747) (ReplayFast.packedGroup 6 0x91c050824887af08ac2a886e314760c3c18a85d100960f5c29e4a4781a603243d14a3b8aa228ec11582a3148214f4521c04f07ad29065a5822b148128ee1158551171a28ec1eb4a018bca1b6a4e0c4cb16a91b8e11586e311d30b844e046e38aa2177c5008b4b045623a4124824b0dc608ac520853d08da0c4c18a82df05ba0e741d68b8b040a020415f4a418ba213e418786150b5128061158551171a14ec23685d1062523e6279820d03f60eb429e48e98aa2177c23e847911d22d2c1158a4100a20124521846d06260c542e882c105be0b741a4853b075a033c2c78615136600b402d8247147a0a9447c87910f6e1f0450087b091f3291c0d883930d6e22b452485ed11f129264478881139a200247cca47036223e41c94a47907a1e6c41c854b1565290e024822b0aa229045c6853d0b92174427d8313061e2b040cc82a300b6023a474c5510bbe2d2c1158a4105aa0c4c1878a43148e11b45c6861511d1291e11582d50626012c2a885df122605141eb89630a7a08240fc85c91581290e2a8822b05aa0c4c0258a4116960484558830f015e27dc1018a4306f60d12521c3d711d124063df890093ff16f4303471987a6132c38c85bb0b822a1a4ebc29b053e0792207c40f13ad15ce2f385730bf927ce15e82b7147a023c4cec119062925b608e847b11fd129e2538ba2914716fc2fe482d823205420c6c153031a053a410c287050614aa40ec22b061d1da60f5863085cf033c41642cf803e0f020b0c161093506164568a47088104b60978131154e0baa067c2cf0c0a0b9c06785d7175a189a067c0cf00a21da4096881b0afe15dc3e88829057225b2096c2cf030a04b440183570ece0b3c096880306ae1da40678051117e2084152899d0d6e1a4c45688a3042e09240f3881d16f9228e0968803019e061418182fd021604bc2e2882713de2922410c12d1006033c028824d0496085c3a187eb103b082c1018b568ed3073c16747678d6a271a173c2e7059d1c0e10b8248859f20bc167881b0c461da43b387eb0bb62d2c2a18553170220ac414881d104a2a5c52183b90e05207609688030c46061448f882702160f4c2fe85b90b7a2b2c3924767859e206c31180cf030a04b44018767103a208416188a3104a247c5778b4b104e150c5c0882b00aa170c10d85b917422d9c39248a3825a200c16182cf1036188c0c289ff0d3622dc5d485da8ed320bc167881b0c461da4417881b0c46176c2a98829169620ac276812d10062e042a182a5019e01440c2810b0b860f4c10b824503ce142438586eb131e228a3b4c769104d228e45f80cf012a061409688030ece20845b389e5050a0d9a167c2cf054a033c028812d1006228c16187eb055e1f44101833d049a1ed45c084b313e5228e410881d0ece04b440182cf019e02540c281b714f6228c3178185036e04b4401839113ca1adc4138bb31706209253dc8bf0d6a18bc1c848a391460b3a528c43108f2115a451c185019e04bc04a812d10061d9c40e882105fe18be1aa862f09422dea404c5e70aea17f2317c5ff0c0617a440442cf830a18bc35e8907036e2c7c0c281b70c5e1af448386b90cde1ad437588bf019e04b44018767103a208421f88a308f2209c085889d00aa014c09a810b036e2e4c27384e9098e12cc25786d9122e19841a98b4713ca0b3c06c48a38bbe04b44018767103a2084595462f830a137e0db8396819f033c40d84df030a04b440181b7072e1ae4337862f019e206c0c281b709be228c41284791712061426f80cf1036228c524c82511a311e42ef48a3836e0e5c35e89071239033e067882f0c46137c3b4882715de150c2a88b8110560f4c1f18a7b0b711da60c2812b025a1da45d588a31049033e0c2812b025a1da40e788d1175620942558a49019d23460e78b810bca18140c2812d10061d9c40e8821104e29440858aa506ca0d8c5db866b0dfa04dc46885ff036a1ed425084af06762b9448b4bb7917e1bac478846308ce2bec2e283d10b1e0c0410b85270a7e20aa317c62f026d2ed6337870109cd033e06787ea9753154c4148a438a8615445c089d31055137e26f818514861fac5b0c4ab019d2d5e3e885831051290e26f82a5175203045b088d91052082c12682f70ba2290c5ab4b618aa62d825d4c18509be2ea440d8bb30cda06dc09c4bb3915a12ac5364ba9830a137c2558ba9027219b45d8c8ad14d92ea60c281ab15f92d8646c8828952f06140658afc89bf20943b4812d030a04ac5d4881b17560614413812d1006042c54b862315de2d2c5c0882b07a62e1436486d30dd61904233813709be180a54bc2a5030a209c3b483d7025a200c0858a9702561d9c40e8821105e29445528285176220ac2a88b611766118c2e28301042e091c125853d171a00b427c85a9010601825d9c5e511ca1d2c0e785ad15f52ec62f283d308ce1bd447286410e9604dc2ff8afb036a12845d7c4af0b36245a5d6cb7f0bba20a43118665105d2eae23c891f0bbe188c2a883d90eed2ea60c281b71752209c5c1c47917052ea60c281b7152e04b44018767103a208408581370cde1ae4380839106a60ac42738ba1098e2022470ca1f11c2271a5d0c5fd0c062e4c2f484af122d2e7e15888098afa202254bcb9f152e209c23c8825025a200c0c28107034a04dc337870112392e7e0c281a5152e)))) (q (q (ReplayFast.packedGroup 6 0x3a406e83450d66088c27b81e5062609cc09e82448ee730f448744118ee6208c2f58411108b243c4354411882221bc20d841f0a9e130a208c7731046255462488730ee610443b988a7104510464358553104617ac422841b082210742b5857f0fb6081c290851b09d62dfc25588630d2e11fc1e48867164e0f4c2a48b8b1375312e1e9846098931dcc618c8230feb17ac48747738fea1dcc43b8c310cca21aa618c3890c4e2494439480d8aa621ca23ac47d08e91dce20f841d134620343b98c49055e30c43ed463383a618ca618c41f083a268c4068c3107d20fc41f9839103620cd44804773901a1ad435b88bf0d2622cc4588c31004a2e4c422877308221d1c3a180a903a618c45cd85e917321b62624cc31071d311e2be84b98972180a603c3f307e20fa450e841d083e301c1b786208a2f03c423f890513ea145c1008213188b10d41d74c378a9a30da621c10108cd30c620e83e9083e30c2620c115062530fe23d88de92b713b41e9895b13a530f61f883f3083a0fa420f85eb0bca28744d1887698770ab448b4c398836023420f85d105aa0b6429c8230986f106c20f84c2986b01444e1813698670b0c1ab82fc98630d241a58c070c4130be07986b2917322e445a4acb984220ea47bc4f711ed24ee2a5893a952b16545f68acb152a30b65e687de95970e245e68aca97d72fac44546e7979e07bc3734a958af62a52615c62712492a565e78545152930a60fd8553174523de0fd88f694bb234452149a98c4e2d2a498c70f0e5216c245bc93111611a6e34d88b71351237646e813493b7230c47889db15560f4452e4c0b844a302a613c577111930964788a52983f162460f4c2385862792610c843179a20fa60fc58b0029307623e8a4298371a4c4c482ea922b0fbc48a4c1987921d6260bc3d908ed2b4616c8ad0851f182c14786068c0317ac3004a458872291260ac88f06ae204a609c581182312bc3014c0f8bca15cc0e785ff0b02128448b4c0d896606c426589208537066418781e505360e1a605c2e309f607dc511491b826e246c1814c098862237c5ba819b123a001c0924a0f895a283a0c2c2d503092e262a28b888dc3032c3704bf980aa2fe2581c00f1605098e27e8262980f17cc2f785f114392f462558a4a972b0ac45ca4b358a922cd2557c417155d254e20a895294ef105453b4b298b9e2f42049c00d01252c0e0088b2895cf0e9c58149478f7a2b9a47cc737128d19362a788f88707003c3264191870606420ecc2d103b11d06172874094c70aec53149d38a8e274a131c2e304c52bd656d8af495d703dc575484b89f2212a537c7db14dd28764118a1c90bf21cc42f43d9809e0f6247ec38f072e0d340dc86508dc312dc370444589da10941e983b90a5a23f42224c0587a6109427685470772142c38587130dd61b44466846507c2111408080510182053a601c0510491300606e86f297ff01744d28bfd849a0a4c1184bfb81da082417b4b87970e1b2a5fcc1b507c629c65388136825306340944bf7836213a2592c10b16492fd61e98bf38a920f72321c6430e852fc62bf8ba897df085c5934bed979a1fe25f5cbcd11052fa643f8431110d2d6e37588c316b611925f3c2e10e712f961158bdc97c703d439c4be186da0b741874a63840a298a5efc0f501c61cb25eec54f16352f6e2bb85fa97b317942bb84af09422abc47d4bd78ba60c2423b4bd58d3e1c22489c73712252d3e279853915120fbc2af8b4e97a728f452d808e86ef0b741138377061d2f4622a8457007202bc1d8446f8ba611ba5e7c1ef0af62a1a5e6c5490b2a1c625e5c2790abe16325e4c0090056277401c824d0a3a0a4c27982308a7713ec112853a8c9b00443264bc78872048423b4a858a8e2a1231dc63b08cd27862a384ed13c12f162b98b9a83330c4c0cc830e9787067423b4bc18bca181a4e5c8ad13952b961998ae48b8f119436e85c6977f12dc3004bbd8dba1c4a5a1c58f168518f62bd81ef0c7a2a1a5bbc3d302162ddc2944bbb85c2049a59ecb3d0b612ee621a8bb70ba60bda5dbc1f904120eba518c8ad14612d9e4d083c916ce13d425e84bb00152b9657285fc878b0f1401e4bad8cae115a48ec45908ae101c1e747378096013418941858ba20b6c16c851d0a361cdc1d983c90ad6203c255891d030a1bfa070c2db01c20bda5d4c4b30c052e8e12380a1057d2e861138381061d2e2e1e985490e3a1b442fe8b9317362e141ee857d0d860b3a590c5bb0b7a14b45908464971315dc276852d0e3a1b742fe85bd08c92e0e0288b849703091c016824a96fb08ac29f853d0b4a29025bdc2070fa5193616f864c96f30aec02d8a4e937b0b7c4de4b67934203d45aac5cf08b52ba657484648b671c542d94b478afe073a0c9c0b703252cfe115853b061e0c4c0cc8b8a96570d642ce8608963f08341264a6d836212b45364ae58bd6033a565c83b055e1f7a559c839055e1f72558c83f055e1f8a553c83d055e1f82552c45708aa03941d54a978aee2a1e27685450a1129b659f84e49297252c3a746f78aee2de2049c2e1147a024a0f0c1e105b61cd2049c093011d0a0627685450a55024e08f83108007105400186310dee134c1a8831d07260a040498650871706e41c5831d03aa0a0431941938326049a524c22d062528ee34e88cd14d91b8e16f83ac8143) (q (ReplayFast.packedGroup 6 0xebc39e4cad80be06fc0a54ab591e22ad2655c14b18db06ec636419785c2065a654c1e704912f2650c8bc90629329e16e8305070e0a54125429f887e120408e82a307b20a7c65385d305ba11dc26287ff0f920b9c1a88ca4994f0a8c14f843f090204741ec831106921ffc3e481b1095a034c65284c508ee108c595c903088529de3048b2b0b3629da652c4ad036224842de8c88853f10fc240811d053e036c0738a3d06262d761118738853f10fc240811d07b20a7c2e982e105be0b7423b84c50e720b9c02e85ed06a2052c305819f16b92ad62f68ab4978720ac38d805d0bda0d440a5819f12410a7e08e873706220c4c64b819704460a7c0a5805d00be0ebc5e1808e966f13b41dc8b370a151bbe1e981b1095a1bbc5b44a0f941e16fc57649e98d2622b44f44ca3910e11fc43c4ca187a61f1a64fc043008e119a09ec4ad02793276073872c835f06bc2734c9b86b62c425b4c4cb16d1324e0758c92989f137423b41a7834e0e3a151c2a305aa08ac52089b5181b045409f8a8f95f20bda524c0dd01da1ce24c9c5e518191a162658a8f11ce264a151c22b14822104151847b14862f74446866511290a8e52087ff05461f24520887f095a06c41158481023a0c4c5e9888d0a83240c4e642a3948221fc3c5822b1936047463f83131492174451e82df17a6313c02e8c69111a150c0a583b9037621dc04782450546079c10285410fca0f4434289ce99371204520c22b183a15445204c9991061f14648c4cb19212d3e2a68b4e992f050c6464c9581b6039c3954c9381b6039c39d4c91884a3222524c0db01ce28f45248738991f0f1c01e4c8d837e219a0cbc439024202fc0cb8bc695f307e4104873895b32b6457c4c8b85ee082448e422d802208b2626c0e501f22b025e9c5d1045631345e94c8981a629b2637c00b002a31ba643c22b189e2f74371831293330f244cc4c8584562522641c22b1292092a640c5f109aa188263fc22b062931f602f815098f707140de808e98f31164017891c98ef04740c046198be2135430c4c758d960f72639c20d03f61ce2638c58b0b12217a637c013002d20de1a9883698db06fc0474c6b89762db258dc54d163531a60df814b18cf039c06d873898cb1694618497f94c60aec4bf873898c7117c255887f17d211ec61c4c618be22db2534ca690b69317e047887314b5317639b887310d525ae111896a98b70834035803c98b32f7460e8b2c98af11f459985dc98ab020c0e549098692163c262861e871724241cb405980b2054a0d3c1a70715314e0df815298a3136c3104c4f80ba08ac18a8313185e277443b814a989b153c4d94c4980ba297c0a78877006e091261ec55107b1290629e853f0ba20c3c1518a4098731274259845701d61f2261bca3d0e7e1ce23b9c22b061e0b843b94c31948615025f1c0e317c513e62d084f90a8130be2e8822b0a7a2e043714c1f96ea1162604c5ef0fe1301e2a784f313422f4c2ea4be786f60b7418b4bd384561b8c5ee4bc9844e023a5bdc5f116da1472371c2e10dc52dc61d5851c96db0f241e183fb002600541d54b678786162c2904979897612f442f491385ba25e234dc69b05d108b6116891296a717cc16e85d4947b0b7c5f34a3990be12f41e1845a943b012c02784729433012c026831493770ecc4dd4a11842e0d2418a49f3855e137a4ddc49d08b9250e0608942935b06dc5b98390930310c4604847292e715ac2bf8b7b1519250e24e8a508ad315a40f2406180c2250a4b8c061183d252603089f281270184049493180c22f4a480c06116cd23e60308b70845f0184117400b80c2002a009c0610025005603080149177018451e487780c22522439c061147121be030898090d701844b8430d80c20c32433c06111f1218e0308a10811f0184047484591760ba241bc2ab071d208e2f982e31431203632689ac8ee7153c3b947db944e139a3dfc4550072115a3b9c4f30c9a26cc59346b396fe222a20ec88514a221f220dc3510721104616e831287e7154448243f189962d4a1f4c93113a50e564b98394846324f45e741e387662fd20a4c1b916d904f621280d3088501860308872811b15dc5794061811a20dc030886f186e1544435857703c501860468837027a21ac2a98aef10ee01840e7408588fa2dfa030c08d106e04f4435855315de21dc042856b0afe1f6c10382b90a420934017814900c1078e5778772827b023441b86650fea04f20a4c41b083a2f34433869708fa218c5bf84ab0dee21aa09ecc0710ed023609e85eb10461044046886b0aee2ea419987be827b2114046c08510e6154c09e841107e2082c5e485df011a09240a48060811b154c2ef820b179230dc04683e90462078c28e845107990fc620883f110d621cc105855305ee174416c82db187226cc35943f1986210441f883f307d22034435857706662ea4480480d8822107e16b88c6827b10441f983f107d204f450e83310fb615fc20f841d13461dce0e78876827b104418c877310d60b5410582f707e20fcc1f4813d0446203448089bb0d6603e44ab8862937730f420880e511aa218a406c0e1185d04f61c4813d05aa082c17b808d07e60c4c057880d067a03cc1338a610d65203616a820b05ee0e241a289bb101a27724ddc2d50416021435984f703ca09cc0308244827b0b5410582f701da) (ReplayFast.packedGroup 6 0x2f7461341b991220a5444381b914021f220dcc5c502022f4443f80eb09961e2c0dc815300ba017c51e886b07a60d2423388e714a506e62e2811902022f4443f84cb0bca1e2c0df85ff011e0ddc1738a9d0e9e1b740dc45c597a221fc3c580eb029e0534656805d10ce174c58084588abb1bf427345418456153c3268962864f08ac08e832711d231fc3888c49075912c651283cd0a3112a60778738870f012c02680870112286420883868947128c443449f8b7e16ec42244698dd6310c305443d979a1f1a1bccbcd10f10c9e08e88f8854712cc60d4295823a0f6447c409f823a053c0a6809f10cd06e661c842307a611a2056c1b909cd015e2e986e313a1000e15180031126015c4448295064e200405680dd01da04fc1bc40ad864e200423f8881084a27dc0f3820b111e151c59b80ad095a1f2a193c84308fe220419387cb015a04fc07380db06f31c4437940ad87a611fc44080ad0202051451786ed0de224f433d867d06f210f444784ed0a8e0ee44f0850b042e32a221ec1150f1e25ac37989a506160c244358c5b07770ecc5f943798aa6223c1dc8bf2864f109411ec1b101a612b459540ad8e220f4c23f88810f1e32b4056805100ba1bcc1708313042e089c11a823d011e057c05f85cf10a6223c2a383b913c22d8c1f040ad995a1c4423f88810f1e052c0568c8d096206ec2a1855305c2089c5e4888f0de621dc27683b9048a2a84102857b0fcd0a560018894832f074c296411183ee091415a82bb011d015e23e88948007065c151800300ae11fc5e6811080af11f402b80dd01da04fc388872a80af11f44fb820304161f7c4af88828007065c23e82a3000604fc3888057107e06be5e6883a80af11fc23e80570ffa21f44428425099632243e380e701b61c6a02bcbcd018211f465187f9192a1f0c0d884ad09d227a437f4003832e11f41518acb0006065c23f847d0546015c193847f08fa15045e681450232045423e8ca30f8606c42568379035e26f43958295049a0a942a4859515010de623e87c3036211fc2a9849f0951015e0cb847f0546015c088cbd110f9015e0018197179a051408c8115009611f46518111035e26f439580570612092414ac20506f1015e00c877d10ca04ac187886b042e02445bc806b06f2093401e82a5052a0ecc55185490b2a19142db805707750de61068a66852b0a942a485950b6e1c9446188f10a5616ec53e41af80960c2c1258295011e0aec5338c29134a1caa088c5430aa6220c2ca857707d1000e0cb847d0546000c56540ad829632b464681bb194e2f22001c19708fe11f4151800305c20c441a48111015a1ff443e8885087a1f1a056cbcd08fa11fc088854105c20c441a4800d0f8606c4056814b10ce21dc04881ae815b11f417083110626089c006800708fe014402f8235047a023c1bc8195019e02fc2f682c50b9e108c42980ac8a831fe43fb87b109961bba0d7c47f08fa06bc126855309522f3424fc47d19461f0c1d3c4ad0a8106be23e81e7179a328c3be884d0f86329406984ad1206112422183b50b8a16f4177874514ed0446170831106920c4c11380a7001a001c23f847d05f204ac65684b1011e052c0bd837902be014411a823d019e02fc2f685cf0846214c0d787fd10aa21b443e8885058a1a142658a9d02221d443a4894b0cd21ab432c8a830aba0c720d7c0cf08fa06bc1628bec835f17b405684cb153a1d3c36e8c4a815b328c44184ed0a8e0ee432c86cb07c9000e0cb871108fe11f415180ad035e017400183278ffa21f44428c910f8d06be396872b0e7632443834003815a065c388847f08fa0be40a58327019e0d445478311058225dc06785ed033e11fc23e812b003230ac25484ed0006132c54e87490e9e196436e8907074e109464f8abf0fee06bc3e0400388fa11fc25484ed019e17b465187f90efa213433187c30992133c06984ad093e27340f586df0dd21aac39986bf0cf210a40018170951f063c62a8386864f052c05681970e2211fc23e82a305ba1cdc1888867069221dc04d832712ef1cb4395873b0e0e10f62658ca4864f11fc23e8977007a09342a983cb07da0fbc21e84ff064e17524bbc47f08fa08341028a9509531fec64c887a893f11f465187f90f86220c2a383b9139a13b454f40ad832e1c4423f847d054625dc06785ed06a22a3c3fe878510aa21b443e88850e360b14212868509962a7400c8bc30ea21d24254849f0d5a196418f831d0aba075c05688aa951f065c4bb80cf0e2211fc23e8a8f00ba1cac39d8a9d07a61d3c36e8b68951f065c3888977195a11f40a58c9703762f241c38305052a09145478bcd0e552a3e102834094cf2a544414a11844e09124bbccad05ba25dc53383790e6e023a258ccad0961182e478860a853f009432e4197853e0b546068196924307e4104872a832f0a7c15183d9032e120407882d505ee199e105888d0406257c3f2419785aa1c445248197151d198e3318827156a1bf2331c87911ea1f0a329c8f1143d0a7e14f88408c171bac46184610b7a17043058a110a5914c602e80e7195512c60dd808e853f0a7c43f847b19460a8c251cbcd112106be0d884cb07a617b41a88a9d058a24843a8874f0e9a12c425186bf0d5a1b74483867d07260c7c2338461035e055c05685c10222198c33386c10ca6166c14185308e7b))) (q (ReplayFast.packedGroup 6 0x1aac4788693063e287c46581cf12aa060c24680c3148122de08588bf0dd622da43bc4c50d2d1bd60d480c910ed181e37a84568a07140c302838903720e1c3028665110626341c388830c0e0d241a882e705ba20745f5498f886a24721cfc6d9073e1e7c3188055018627f24c6cc150c0d23e608589c091c31bac62548b7931e27923ccc7bf15491c662738b1707c51bd622a87bf01c60eaa354c4791301194e23c84310d2e2a4c1f6848f133d181e26588e08a072f4436a44a98dde0f3c204827e88d3037c2544387815a22da147c03b0755043e22a85110ba904362e585f50bee2db422a405981de0162056cb07131a2c143ca8bd10f4611e43d284cb14861e843ce87530c0a0e242f28a010f22043c056838707061e9c4c9855317ca24043d4801707a6029c21a82e1023e2e94086879906ee058c04789290122040423386f511ca1afc3a58c9b14960a3c5d78606821b132c1a88a9d13aa194c3a88695021a0094465410f8f2a1e843ce87530f2e0d5c47c8a53021e1d4435f869f0d52140a056c605071202b44d487a8815b2f443d184790f4a132c3d0879d0ea60f4c2a384690e321ad437e859d193602b4607499381c603d400b498d960e26345e887a30f562c143cb835708f21e944c9879101ee0cf43c9895f0f4e082c2a9890105ee0384571498d931a2c1e3028389000526365e887a30f562634582cb7f0cca1e9a4c6c2d508f22c0c4c68aff118e1e9a57fc0f901ca005a520c3ff15ed26362f286db0f220cf44af8792920712b4481468780160054560460d94822dba0bfc8f1117e060c0bf898d05fd134630684d1030e0bfc18185bf059a182453e85930d0d0a6e0fd829a8237083408d429b85be0a6a3a1c54f0e850fa62a483e895a300146244acb8a9e321a4adc54712b514c600285308223003c088422d85be08b255dc05b18b5047e170811e92cf153c4b34a55838a295255ac04b165129160748a448ddf102c3774aa385aa2b4254fc05f04890b2616482ea952b012c091808e835b06b41cb4a8f95fe0bfa532c54f14c92a0e16b82f69503154c1058b2713ba09b44d947458e8a2aea4c5c21713211a1e3608687043d068e0d1898a8367110c2e0852a82bf06cc02a8a02823f047c0af80be94ef26f461b49dd93ba2c9a499cbfd126529ae02f815294cf0abc5a04a4581b63272513c5c909f62fec56044a5894a17fa222c547088902c605883288ddb0a9c376498b8366193a4bbc605071230aa4b0ca730f9122de1c48605116d239e473898c92970cc4173491b80860104022891a916f000c3d5485b8afa2aba3a1c4f317a62cfa376c8091875031e5e880c70c4e249436ac66510f5198e60d866c8c6712dc52541138002044a2c0c9030891140e458809711650a562a88a6a834f2dfc3d3410d858a069a06ac1b1095a22da063c87f00062d843d54003821a225414a810d112a000c4008881095617fc30185eb0ad620bc16b833117f61f9c2c1888f041623dc60082f6800704344408003103218cc16184ab01aa031c43a885d0f1a15cc2ff86030b7a17a42c0850307ce18d40f583b9131518ce08688951856223a054c5830c05025e01287470152025a29acb13021e133458286b488df154436a4097871e0e443a18097050618ca136c5d105ed046e004811a83970b6c4b0411b8aa62ffa086c85b021a21040dc883b07e63082086c85b0006043408d8295102e072c078878b177230e452541cb887e0d5c5008ca30f92294c199833d0ea20b9c3f286bf0d5a0b2c1c7826d039d046e078847b0862116422b8977080e05d4260848f148a289416b82d908de11c41a283ad0236072c1ec8a630a6a2de2086c85b052a04320dcc627123d043642d8003021a1ffc21f812b102e0d5c42c8789110e280452987510d3e1aa40dc88b2821b1ffc42d84310006043440b83570586252c2f282c30d2a14ca086c7ff08f610fc095881706ae0b0c376885919462804086464581e2198c3228435140d28963318644940f0bdc1058c8a92ef03c40a9814d00920174331811712ed20465e68810933f267c5af41b998662c1c45880a90371216e5e888390006203c1ab887f140e1fdc42d887913261f0419e87dd12be30ac43d4a0797a220e4001880f06ae21243bc812b058628045038879021b294c3a8869f0d5222c417482fd021a2c1a503cbd110fe216e23e8a06834f1afc34f86ad034d10f62a5857b10b510a621e87c2883701740a743bf8a96141a0d3c5ed0836069c45a40d581aa0efc2238a24818f031c2144a2581aa2c224f4caf105ed275645a87451539183620b84150c1924ee0f7857b055e24ec4e748b7855e22da4d5c79f03d20ba2270c2e50ba90a7e26584e0821b074c086829e92ef0b641d5494b917e23c417f8a27143d23e61f88746916f27541c9443b85ca10ea376c6ed0ef910a62148a0c90ef22dc1c8484581a622c2399c043008a0c0a377c035079d1bb602183f11355197648e803b08b106e601281d30cb9000e0018a0703711a16602888e837322540018a070371171616a86630b8a1912331c05d009203c417b81f90416311448e464581e2053c17b8bfb009607e45db83ab08b1182e0e581508537088c4de84f705360c940f245c581ba04540a743a78f8621e4193c1b1074d0a5631388c883732104001878b037208ac19381cf1486) (q (ReplayFast.packedGroup 6 0x27dc5d1822315d509462a185b881c3018c3f280e10ffe21644388789003907b636c85e91735038600d887f06660b5407b82e705ee17ac105895d1119019e45f876680c7018c3e7806701c21fa2081c58313e61adc2fe86930b7e233a070c7cf10161d8c403801d836e27cc2bf82af0d6e180c2fe801d0d2612bc25085bf0bce1b6417580c307e1019e199857f162a17f2031c063036e006c07080670fba1f34161810307221da435b810102161a4c3ef8479086207b423885330bf21bea081c06700c603843e687d90faa1d6c08187e10aee07a435b8693116222cc2b9890f0c060334061824f83d617a425788aa83db1a4c45889430c05040e1a582e700ce018c07087cd05861f643ea875b00361f7409585010aa6240408187df021607a435a86b7117e1a4c18088b11166033406181d30c5507a626f81490c5d040e2f984790862287412784bd097629bc3f882e505c60fda033c06301c206dc12883910d6a1adc45f869303d207b403381030586308c467888282071fec3fc85830ca9019e35a88bf0d7a241c23c843100ce1f6c3a3406788f210c450e86b710121ad445f8733127a1fcc3f787fb0b06180c2fe849d095e128442d85bb16be181c1f3810307660744033863483db07b423c8431054e287417385eb0bfa17fc2b5849d11ee181a0f6c1b707221ad445f8733055a308c432884d055e07b2156c6690ff10a9e0db83910d6a22fc095847908622874127849d13120bfc08086fb08e107a60db83910d6a22fc39986b70d26006c43088490fee1d1c45981ed020e07a415682a711b909461a582e70aea239c128810b06960b9c2f9834913e61ad435d857f055e1bac36785fd0b7a118c2628a6884a3219442687f90efa0942473c12b08f210c450e824f093a28ca2bac01b10c21de442487f704a309440f640e1836e006c2ba88e70fba0ccc1c882e70d6a0b2c2f588bf121e279407087e091cf0ccc411c9af05cd038607b85530416234448080e105ee0b6439545758696094e19982e680c706dc3c4887110b21f9440b80630ffe0b0c0f682ad054e29ec12882ff0722041c35b869311cd07b626f86b70d2622cc458880903d207b406186310c6a2e6c2f48575182222aa128c2ad0c5d093e21884570c0e2dd441183d880c70ccc173834b059606dc1c886b5117e17ac355831d049e094412986bb10b221c43c4857f055e180c25784a106be0bfc36c8917020618c402a8063013123b60f78a8691cf22cc0f488dd916607b41cc48c18b1e2dda2d5c5ab11611da6460839089af07cc3b4416189ae058218bc22707020c5a469c9710a3d22f621b84d508e1228e02d82050079216e35a88bf05fe200e2df890e8e0b22f41c846fb898a242c1c8462d8c5a0e42376c0cb11a51b8616182c510050d6621b84d506b112262f584888d8f0154029839e87c329c41f0468786f60c3a00dc01b036e12ac3824669855e15fc1c786b5117e195645189e48b330b5439b42a185420c3a04ac095094a1bb2269c6ff09c912d627380550df6134a14ec567053a169a1abc3fb00261a1a0b7c4ad02dd006e5b084ab12aa006c25a83490fd612ac16e83110202166451983568c8f1f5c0c989128c67020c5d08bbb179118b660d86b68c1324943fd44b5803618241aa835315da2d843f9875f0fde06dc25584e90e121afc26884b48c132d843f444b58bd2179c25a45ab821623722c3cc710fc915662f18aec8a1b243c44644b5922e2e5456f401b8036100614282e6853708244fb42858bd62bb200dc01b082a06dc19987bd0196156204ac4b50129006e0db801b03e315fc53c40958b0e180a033c1f10a19006e14d80670d6e006c142839680cf032c5d9401b853612dc065801b072e1adc45689ed11a9006e2cc8043096e032c46a860313da1ba43208679027205c404a801b0802019a2ccc8d50b7a1b822accbb30dfe2cba281c4a5172a134625a8b96894b17a425244a38bca2ae2110c22103c912261628b3111950fc64d5863087bf0034002801687ab0b544df439f85fa0bfc10d821913d50e1e4c482fe8347042c26581a286b71ad445f898913c90d5e14d87b1066a1f3214dc33306621eba0d1c3f113ca239c5ac418396061232089c2e50759008e2818113102e0d5c2f2838703062d1c22f829b0d6a23c43048a1f0d721b3445f86bd10e21e2442c81cf149615641ff84890c5a1b64360859909a229f42d6885b0b56191c36381a300aa19541ea8a0107be008c034435988ee23b424d429b938e0e1a0c1c5030226205c1ab838711f2221a089c50310e20e1c089829b0ffe0d641738183138d0d662818b4713810a6e28189d50c0a0e2410582d505ee0a6c53987c90c6621fc1a8c0f901ca1ce2089c2f913aa140c438878910b20e1c1a4835105ce0b74251845f17a221fc4d487ff14021f244cf81b706b60d640e78a4b1012294c1ff84a10cd21bb400e8a0302260e7a1acc35906b6015431b8a53839e292c25085749353082c4d48a768947140c4ea8a4317ca128a2bac5870aea0f9a520c5f50fe127562818665111927063f28a01066a1f224d4c0f905ed267e19a87e49327119c4bbc6eb0ab9140e4bb8502891b154c2ef820b13ee114407c80e5076214720c1c48d058a179435a83a9030526362fb8b6c89df13bc294448d835203245544183858a0d442f286b50d6e) (ReplayFast.packedGroup 6 0x1c0444e8603072e225c5cf403187120cc423c8761086217cc0188a5108b2101c19a87b1122a130426a8c8109261a5c61e80b10ba21eec4d0838481631754194853704b2169a018c33108f204ac3b084310be62dd461e83350f62072405880fb0f7e00e448a80310116136431085a712ce0e12018c0fb006210c43df8359024a023c45e82bb0ef6101426040b18be60cd43d8847905ca02bc05888bd04ea097c1ab8b67070b15d43fd4359886217cc15a8259016203ec09282050f7e00c445e84c1081a09fa058c2e50161073623c86750bb20f642a986a882c305840e6801b018204ac03181d50fee291c00d806303aa1fdc3e0833500360b9c1ac85eb00ea04ac487887b09062dfa1acc5eb00ea006c424877910c2018c13581b701560d2450c89bd03ae1cec1ac838518be2a5449585d3062a13641158c16870b2de42a9832286b3006c15a8227171e0c8e487887a83af0b8439f41d5840627da0e6c01b101e0584424877910c2018c13581cd03aa0b9c1a581b70155075600d880f003604ac0e68a47066a1f020e6c01b0fee0cc4173833d06961f040d488db02d31af42598a7e82c3006c424877910c2018c135816102d2073443c81b703aa0b9c489833502021f0409a84b30cc5075619180aa839b018c03a801b02c221243bc886104d606dc0e682e705ba0dec1bb891314b626f4186810102421cec5bc855310f604d4336869310060baa0e6c0ab069e060a0b4c0630036058440788b10d321ae4424877910c206dc0f4839082c3006c3fb833105ce0cf450487c0826715dc43d406780ce279205ec1d50c5501d603a83890c5101d60db806302c201d409987ff10b221c43c4826b01560b9c19a87c9019212cc3164075836e04cc3ff801b10fe2164438878904d601d444381cd0b96178c2f985f10bde0b9c42f834d069e02f406080c90f9212f40b441cd869204cc3ff861d098a075c0e687c886470d341a780bc839b03240e641d786921874262885910e21e2419a82e70bd60d341a785ff095e12840eb8b730291075e5c98916817b0b142f588cb12aa18e434a82b10d5601f45c985fd0d1a2e7c215848b09120c8c0eb825480eb04cc3ff80750f9203241ac85f305ce0d3c05e43598692187426281cd8966306c2694075803621fc21881330ffe01d42f185f30be217bc173885f069e12f405e80c102d3116c5b6850c817b21644388789030501d600d887f08620d2409987ff10b221c43c58789071204ac30d861d09aa136419a82e70bd60d3c0c180c100ea159c2af85a3011e01bc15d827f040e143203ac2e70bd61e2c42f84bd00ea02f404185a7180e143205ec08f039a05e44dc8169017a0c5a0c1c9550c7212bc2508b9481570b142f583910d6a1adc3558693063a0c7c46588b512aa17f40ea855b0156122c066867e8267006c43f82d504060cf417b87c9018203e407281a90e72088c38889bd033204041a4811100a21c140994161902e018c0b0888703061ffc08581b710b221c43c4876906aa0d643e480c911621a6435c8397094e2e7c25c8b9486b30d2c1738299866a018a0f9c3bd00a60f820b0c81700c6060c3ff8161111a309c0db82c310b221c43c4854b0d362e440f981eb05560ac41ac89eb0ed1058640b885910e21e240b087c901921bd4458869904a71ae40f44161902e018c103801b10fe1444218878b071204ac12985d1073e146c4808c710f762c9c25d816109aa0a641c2861c873f06dc031801b10fe081c28885430a9e22441cf84c309bd0e7e0db82c310b221c43c482b114f60d64363839f019a27f21acc2b110b221c43c4862e84a7144421887f10baa13dc2798be307b2094c5b3885f09760d62288c5c90be217bc63882ad96da147a129c7f10baa14444bc8a0a8307205c0c184b3035213a438486bf158a0d2c4a54183867a1f22031c06304a606dc0c182ad17e21f3425980c90a6713a41a0cc1b0dfd060e12983410256018c29986550b32060c2fc465588f22dfc2fcc2ad17e217e231ac2d5189a281a261c6bb0d9e130a2fcc7e10aeb15dc5d4453380c6006c3e08bf10fb9130e3578b44874b0b0c339434180c6094c15684b314661f3c2598a330fb21f543ad81b709d21c2435f81e915890ab600d87c10f5e15fc15789f30d761b3c21e85b90b6a1f142a185490b1e297426187c684a7018c128c7e517e21f220b2c5c916f5040e36785b881c307bc45c8bce80c70384031801b071204ac08181650fc215dc081812b0712006c03180e102ca1f843ee8ae50f9a094446887df055a094c16e8264855b0dec132c8a705cd094e188881d061e04043f1821707a62e22128c54b0fb21f543ad82f90aa21f8c27682510fbe0f4c5d28b3d1542165c2c883bd076e0f9c36c868b0f3e1a6c0f588ab043a04145c44251987a11e4218891f0d2e11cc5d68617024203d44de86d682cb1f742a982a7120223441c186d7086a0b845d08c0901c609940b284bd097629ba081c57f00c6038408182ad04a2290c129855116f909464f986bb0d9e0abc12888d0855b2b940704253836e094c4f986b90d7a19bc366890715862afc00e83a507462fcc42a42538ffa0abc4f985491619059621a845b16da05943eb83408207018c07082ad003621ec08185fd0fee17ac12942ad803621243bc886107120a9c00e87f6854f154c16a820b1742))))) (q (q (q (ReplayFast.packedGroup 6 0xbdc034803b04021454147843500dd00ee07b82d505ee00ec19980690dde0f3c1f68403008e0112037c45b181231842ea406985aa01a407b8737177101a619e833300de1274034406f867a12f425d833905aa10fc60482a710bd01a62ff86030bd62d5a031c4330976018a023c0f706720b541998ba10b320bdc19e817302ea31b45dc820903f2115c39e8929008e048424240638be2126a023c0cf008e018c3fa87a6808f1fd441e404585aa05e44dc831106261cdc4398233046a0292021c1870e8d010663d8002804f0584013806700d204b403a812b05ce018c135801b0bd606dc02080c1019a030c02280c907ae1ee43ab87bd0f861f1c0558ca10a92010c5d28501040e154c5bf89551716244424e84af08b627c41e48bef0a590116031826b05ce01d40958383036e17ac0378165008a010c4e380ab0d7219bc56140438bd601140b28a4306920d341a7813901b2010c0af4045921e21a2021c043008e01143c28b890f010596487885082bf06dc2f589550bfa243c5c984af09422e7c4458acd072e15241e980550d721b341f141398aa208ac40e85d10a7903664878882808306dc2f582c50c72232c4aa89fd0d2a1a7434c84af094201041d489070d722afc55e8b9480df081c2a98901164e013406c82070aa62d9c4808b7f00620494593891105c2047c009816504d2089c2ea84bb011e116c15d806f0a2609fa096c06902c2019c03a891f11a230f434b8617137a11e447f812108620b9c2f5812d0bfe127425987bf0e0d04b648f88d1187a1a5c30b89bd08f210c450e8607013312744aa406980ea05840338063071204ac18c82dd06f60ddc489881d00d20cd40c981c9036e1f5c12f827304ee169c4d184c503360c3426d83ed083202945da8c3480d30dec4de82dd103a244c23c843116fe2d4c55a84ff066a2452033c02700c609ac033812d05ce1b840af88070ec6202c58a81b7027202ac06480cd069a0d3c4aa8b930bfa12bc25083e7173e245c325839700d21aec02a809882bf06dc1a587690086042c432884d015504b601382990be6019c03a816100c606dc09681a90192033406187b90eae1ef43e187c50f6615dc161810b0ed207a435b869305d22e4c487824f0c0504b6521815f025a1ecc064818282bf154c103812512ce13cc29e8b6d11c601341e487ba825b04b406480cd01861ee43ab87bd0f8632843e3810b0a6a15242e1815f132d07362e985cf144506a60968356830b15dc3014183836e04b43d984b30a65057e158815e82b711646358456825b06dc16183a5116227f4021810b0d3204b4432884d04a504e60db82eb0d2a1a6445f86b9159e0e4455e834b100e202c0c141258b1228d206cc5eb0aa6038c01880b18a0a23da033c075025609640b04031840e24041d88b70804f01d40b08063025600c4033838301620b9c09c87f90bd606dc06c802707ae1ec43fe84b3024a2ea41e984e90ad615dc38087fb0d9a081c1dd852081b31d841c4834910e60e4415d86b90d9a243c3fd8207124a154c3a1824d17061ff2013c1b70bd60e240ad80d9135a133448787fb124a1d0c01387fd0556165c2a4839481b317ac0ad81b7069a0d3c0c2802797be05ac3b087f30ebe006c1c4812b040e24942a9874316fe244448087fd0e5a2c9c2a483d3014e0b8408f82270622023c08080910576193c126865f00a2036401383e082b706dc1c4815b030b243c3fd416d8b9a18820adcbdf0ec204ac10389250aa61d0c5bf891112021ff43968b2705c2047c1138311011e040415d8135049a19c40288918827316640ea833d091a03e407287070aea1be2058c12b06620b741bd8913066a064c3d881b70fae12cc13a8273024a13a412687090c8230d2033c4790862247c4688b7f143a30f434b88ff0c26185c09089bd0c6a1fec39685770f7e2ea424e87b10bf60cd42f582e68063058403a8063016200c4173832900ce080c19e80c105ee0b040db85eb02720d2c1c886b50d7a22fc355890713ca0c7c3e1816d09d104e61ab8553030900c603a816100c60cc401883350f621fe43f484b302720d6c56241398ff20d4c03a8063024a12cc0d487ef0ebe2ea4274856b0afa15dc2b787090ff61afc103851b151a0e5c0a484eb0ffa16b42d7895316ed04962a98384806304ac0928030816301d40b0860500c602c41a481cd05ce0ca40338203067a06dc0ad81390722175c35c86bd0cde241c0c2813502160bf20e6c34900ea018c095833106fa0dfc3f4875f0fe61fbc3b0808f012204943fc810b036e0e3409a866b0ce222fc37588b70d9e279444d889d06060b3426382830ca22e7c344821f0a4a149c2d8412586621fa41bf834908f210c40e6861708e2040409280af14a2127419a87b1158a1ad445f8386816301d40b0860500c602c4173832900ce080c19e81b702b604e42eb818506960b2c1c886b50d7a22fc48389e505fb1f0c144c4b309d106163d98357175215ac0c28b2305ed04e60db85eb16fe04e20adc1b70bd6249409cc35706960b2c48d83910d6a1ae435e88bf0d5619bc48389e506be0bf418f831d02722afc3e1828902b612d21abc7b30aea204a033c7e90ff20d2c1658066865304ac12cc47911a22dfc61e8980816301d40b0806306621fa43af87f30fde00c43fc83350f6206a459284b30cd619bc45f86eb0d72) (q (ReplayFast.packedGroup 6 0x15dc1f4437f961e1e2a1acc78b07da021c26d800f000a003458e873b011a0d6c1b7881f095617ac5ed408d8bc602321abc36f0be6186a144c78f0f16021c027804b09ba2f3423a877e84f70b0c5264111942a2d0c5b240d985121db4088876104f61dfc3b2804d001e0014025800d062a0dd43c7878b01b22f4439d4341924a1e0a06cc76d0eca012c026831506ea1e3c1a480d9058a17ac024876f0eea003c002800d140225ec26587070ea21d3c4b786ad0dba241c1ef831f0bfa17fc24583ff15b2118c2168af7034a139a144c00f000a003401186f30512009c1ef428981b20a243c5432583ce28ac12242898112021c03f8049001e0014025800d14120a14383896f125509ee007800d000a061439d828501b10616027804b11fe11e43c541118eca0014551873681b31d94044808700fe01340258411145102c60f780d8812b0ecc0944051889e114c0a9401d803a1274028895510550146028801d093a09ea028c0510f52025400e8359066a12fa04ac01d093a0614445405186ae02543fe801d093a01443e38097819206ac2994051803a1274144401d803a20ac04b888b0aee014441f80950ffa0b142ba854b0f8e1a6c0f780b0812f224404b892480a301441c8401d80a21ea41ab801d112201443d480950ffa2d8420e832f0f8e12cc06481ab0705025e44880970c46224c50087c70bca17f42bf80b186761f8a04bc051072901f6045863280a302543fe8325107e02c440a80231122044443e801d08fe11741d988d714a2107443688550f0a2414023854300a20f9436486d30d9a22fc37586bf0d3e1ca444e8149106e22cc4588b9300fa025c391859f0c5e16da058c11110fa224423f86b31122044443e801d08fe0c9422b80030ba615dc5d48c5d0162314c3e343259122044443e8b1d120a224c332838482230c9440a8111112212ac3c38bd11126188c1ba8925134e222c4358bdb05ba17ac4154325812a1ff4255811102861f1c144c33b04f728cc3f141dd8d722c4c28181dc83ff28ec458414381a628ec4224111812a1ff441f84ab02221f1c069834101f5044625582850c0620ac2bf8324821b0e2c27440b180be02c41708c5c81f706c414440f598f6050c4a640b18f0e017402f871b10e626f200ec01d10fa02543fe84ab01822bb42df85bd1419007600e882b01621fd444540b1912200744158a090f8e03d4071871b0bd602c200ec0950ffa03ec3f1810d0f5221b442a8785003a2fc441f832f0f8d043607d87e301d60dfa07dc891066a1f1c04a811104f603ec259847f0e360b8c3c38185111607fc19484f7021a1752088c3350f8e030407780390f5206ac2598891022222141ab8383812a1ff460d85ab0cda205409a836d05ba270a13dc0df0f520cb41ab403384f600cc10a437d80ba2c7a1a6c43108f6115a192c3350fc5025604a889083bb2e4c26884a51699025604a81dd10fa0e7c1be4095870620fc011889303ba21f41c682d706661f1c2f9886d10aa1e1406083310fc60d34212809514da0c94262829d0c410d363f18383107e0e340ee887d00361ea419987c7110a11f42ef8543156205562bf8a90812b06c4256842513de29b45d886e9099a1adc33c816f012a05544ac839283bb0e3416b81dd086a0d343d4847f14490e9628b88c8869b0e0c1ab41dd871a0e0c41f8023112617cc16b87870baa07741a684f7074a1e621a6c34d075212cc3e343a986660e321a6c88b01521f8c198838c83bb0ea41c682d7070620fc01188930be617541df81dd078e03c41a643c795060e321dfc2d70be6175427f833312290ea61c1883f0046224c5bf83a588fe0d321cfc41f071b1e1c4158891071a17ac1cf88c90a2e243c445439f87060e5641f839180460d34449438d90fa0a1441543878bd212842fd43858aa6222a1c1c3370fc60ce41bfcbf10f8d036606c89ce865310cc226832886af0d5c41f437d91b2222a1bbc2df04462a7c62e435f822a0b846568c5c86b7188c30e4359839222421abc023004e224a1a6c0270f510ca62e7843511a60eba178c4d705e10b260f38c0284db15dc1df40c381860b2208bc439022e11ca109c3c9042609b428f41e9923a116400381e8863327844628a86835b0b6c0728a06802b2e4c2538c47122e2e540d6401387f60054005801307560ebc22a430d8b0a09c41fe850e85fb006c01388811112247c44a42cd8c0a189a153c49f0bf90a662e9842314360c4a13bc5ed15c109d62c5858914e909ce1a48a8e826f01540da813684bf0324592425382161bac45b8b5b1212119a063c0c71085093e06587b6843f17d44c6420185b60b6439a41c988fe2dfa0d0c76d039220e44648517034107a601780468393068404281a10aa6290c0d081c9107e13cc29c81a109e610fc10588570a3a146c02e81d5878e2f2c12641c9907612ac1e9854903520ecc1058a050a4106a65188c74834320f42bb85fd0c0617ac259881b030f0ccc3db40cb835612dc0658bb11271060e13381e482eb132c23341738b2213ba0b2c4a7071e0e440d08b9482c30b14467415f96aa147a096c2d5118d04a62a987208243008c440801b0f59044623c8b5e81b3253c49a40ab8446044203ac2d50e7d01be23f891c80d300bc49940478252053a022c22918c900ee07b82d500d21cdc01d8bb908b500ee16a873701ee) (ReplayFast.packedGroup 6 0x31c01185470aee0a9c0f783350fcd031e42088430c4e031c2c2891f035d1616166844c8acf188c1ba83a08ac70aec15a804a82830e141138141129902562b580948ab70454489455780be31722aac0f105ed1546134827e8a9f0b84620454d838a29aa2a0c2d5129a29541c2808713f2052a29fc54907a62c8229ec2dd0d0d149e0e083a08a470fcc286c41d183a14320eac0850236154c02e89e3148614ec0ea839e8a2b0cac1734503851e28b2253c22b098e10d425344c9810e013a25fc5d3070a07141b8804e89730e344b6448d810e0e821cec39d133a0122241c53107ef0464025423184621c5a192c4790d2e0fdc587819b0ca61374192848f01e20d32210c3d3145e2ef44e943fb80aa0f8a1fbc47911a230f447f42618dd6230c57440a38146012a110c2e304c2088207ac4310ba9001600280f4874b00141d24329800a0ca2020c00500810fd60028c6c851f00141474031800a00c21f5c00509190fa60028514876300145dc43af800a1cf21d5c0050a050e160028c7a8707001425f437f800a12e21b5c00512910d660028930864b00145d5429d800a2c02117c005045d0a2600289f484a70014560424b800a1eea0eec0050e81061600283aa822300141d840d9800a0fd2047c00507ed023600283ae811300141f54087800a22ea03fc00510e50186002886e809f0014435404d800a1082025c005011d01260028060807f015c08e8a5e801f175c23a400d823a313a002c00d000a003c3c58049002e0d6439a803f009a2c3c379403f8f16003c0068005009200fc2a986f90a46036417c8089010e01fc027804b0c0a16545e6872b0eee0e0c495404b801e00340028049002e0d6439a852300960614129872a80971e2c01f800f001a00142a986f90aee003c002800d0de6012c3c5803f00fe0224043892b0aa61be41f485228097003c002800d0f1600fc2a986f900fe0224043892b0772012424185d7002e0d6439a852309da150c06c82890b1e18641ab83fb05ce17bc165861b0692012c4e98aa10e16149c427404b8f1600fc007800d000a154c2bb86f88093003c002800d0f1600fc29185530df213b42a18089010e01fc024847d08fe175c395892b179a0f4c1dc808d084a044437940498f16003c002800d007e154c37c85230112021c03f8049009605440cf804d0de60dfc1c28b35125501360078005001a148c043804f009618145e688630e5500fe291800f000a00343c58087009e012c0ee83250de600fc5e6829c807f003c0068005002e077402680490f16092c15c86d7064a1bcc2918595054a03641448089010e01fc3b78775007e17942bf8bcd0a92261c29e872b06d623ec39783fb11a20d941b184c9120e155c4958ad711d6245a29ec00f000a00342918595009e012c5e685490e5623ec21b89e683bb003c002800d03b9148e0078005001a1e2c044804f009a0f6423883a90ac616a419281dd8e6a07741ac8016853b1cac23e8862808b148c14e401d808a007229dca65003901a629180688a73148c54d45378a46305a09cc139003914ce33a801c8a4b14ec00e45178c1a007228aca270039144e40e801c8a232f9400e4295852a0072237c46f003910a629184288237148c08d450f8a820072286cb4f0039140e642801c845b08b400e44ff91de007227dcbd3003913e63b9801c89e725cc00e44ef985e007226acc7f0039134e27c801c89a3316400e44c7980e0072261c967003912fe641801c89732b2c00e44b5986200721f9c3f30039129e406801c894b2dbc00e449f9816007224dcbdd0039124e326801c8913215c00e43d787ae007223aca89003911ce4b4801c88e32e3400e445392c60072226cb4b00391076596801c845f08bc00e4411951a0072206c84b003908a6114801c844b089400e44078b4a00721ffc5a100390ff627d801c845708ac00e43e18a9a00721efc54f00390f662a8801c878f148c2d343bf8a7e00721d4c53d00390e7e29c801c872b13cc00e43918a4615521c6c52307b10e2e486801c84a70e2c3c1854b0f16003c002800d179a0f4c379862304a50e2e3c5800f000a00341c5801d179a1bcc2a9832487171e2c027804d16350a263c5800f000a0034144873506b21d540ee85530f0615dc1c28a790e750e163c5808700fe0124025847f12de182a0eec78b001e0034002873501b2022403f804d00921dbc3ba803f120a092c124873b057e079c1018761115207721acc00f000a00341a0c023004e1bca192caef0f150a261c2877f0f16003c1f7828907be0d043118925071a1e0c00e83d30a96094e3c589250f0615dc1c6801d01b2013402482530e161c941928a9686831e2c044804f009a1e3c2d48bcd06b10a261f783ed0f160224027804d068216a41448359971a1e1a1a0c3850f16188c1ac8340870b1e2c1c28623071a0e2c3aa847d06fd0e365a5878a87171e2c1c28623124a1e0c2a5800f001a001448f873b07720134024801d09da0e2c4e9850b0af6079c49786d6871703640078005001a1e2c1c2862301120fbc2d38357103e0b2c00e89250f06152c48f873b07721dbc3ba870b0e2622fc36883e50d8e0d24046861a870b1e2c0078005001a0fbc1f68089010e013c026804900961e3c2d484dd10c62e3434b801d0e7616541c285d704960ae45a3875c870b1e2c49287830707))) (q (ReplayFast.packedGroup 6 0xa72088c0c10ffe0ae4446863d0fc9020e02481bd007e04640a580c106d608ec15c82d505821744019808301de00e428e81111002223c31e87e682230b541b5821705720a9401981110ff61f342ca8545132215ec2d9411186d6085c15c811105ba1182088c0330b2a0b74160828109da1c7c38b869f127a2f3c3ad87d50fa21f742f682d30cb20bbc21384d70c5a274a041c36b0476085c15e82b905be0b8416a85d100660a7439686d7099214742ca86f904620a0201fc03f04720daa01fc14105c20b7c02e803f0de6159c51e403f85c20b7c02e8033179a1cac01f847d147900ce11583ab00660a54122805d00be28f41174033875600cc02f824109de08ba019c22b0886020c01982d50a26047c0fc820913620dd408840338066144c1ba838307b20a4c0f4888d0cca18bc487430785ce309c4534111811e04442d484b48067110c0e280810ba60b8416f8033023a13540a58375006e1b8c06c800c80670b7c17085d108860714041822b096a00cc1ba83070b52052c01b808e80670b8416f828f088607141c183d905260eac26a8033146e10140a9803701121062202c13f09021064202875888870e0c1ec822b045e021c2e885d305c20b7c26a828f0232047402584b5003a163c312844288c320a44d787e08887135408e838307b20eac0f483a10a4e04ec0028459112a1f24173887f110e17b426584ad12450a66122814100be12320afc20d0792057a09ac13504460f4c14c408d886a02320c3c4430656061a221cafd10350ade15b838486b304040a742fb842e0bec5a883be8373160c0dc42898556266a0f4c22b17c106e60f782a6826b08ac263846107be129c27d8199086a0a5c2b18493174502a6054820304161f9c4478583112a2b94054820b111e080c3f3858317521f2a054c0a9026a07a43d6801b110227dc07c80e506820e2444a81b9160509660438a3f06b102a605481358b76210a054c1e90f5a150414488811032225412c88890d4220bc19982d706621f2c3f380a908860e5a054c1e90f5a2064144888104b2222408585410d7219bc09a80c105ee082c25980a9111d15060f487ad0a821f2c19c81b7108515060f481ab0f590a260f487ad0036210c19c832b0f96255c41741e983d20a24192c88111b2223a0f4c1e907e622520f4c28901e20ec41c68895119207a419286268513082c2a0888101e227641444541912a0b2625582c8823f037408a854081b7045406d8cad023e012a264c63709910b261648801124a189c2ddc32b067220bc50487ca8593225404288890aa6148c2a483d30c721f2c09e80d30dbe1b9451d8aed118619ec2df85bb0a5a2e141778217059118e600186030afe0cec3f340e781ce036c379463785be0b84379450f894216b2149c37f022a143a051c39507be082c28e802f00720df431a8153031a0a4c051432390fe249443d83230fea2092191c3230fba15ec1998ba90f810d3e1a78b1086470cc4412887f0bd624941914635872a082c1ef89b310a518ce24c84dc8c5f17ac41745c18d86168a295c34d11ae011a221c023055e10b601387e684ef0f4c36886dd170a11942338053085a133431885a083db0b1406982ef0d2a1a7446188f1119a110c2e085950a5609dc53e8217138a2042063c0c703d918b60638ab6802b031c00a4165818e059230ec0c711550ace06382b28c33031c47e4613818e2f12306c0c717b1182e0638b948c0f031c5c84605818e2e6a1ccc0c7073117e60638b4c8beb031c56c45e3818e2b9a2d7c0c715ed0d9e06383668b5b031c48b45ab818e1b021f3c0c707cd169e06386368b4b031c32745a3818e1b622d0c0c70ca1167e0638b9e8947144411588e91485118611584fe882f03a419e879300361f4a20ac20b1259104e2cb82a90b6d031e0638870835f082c0e540c78b3e176c06388610b4211843d040c790e2168c2d385ab0bb606bc43287a1082a104c43884a308ce042c40580c70fe6169458183eb0a8e21a20d7c4150826168c43288710b4e1e842d585db0946119c20b83e302622afc2d281af0df916ae2cf88708b4f168c4328871018e1fcc20a841308fe03c448283a50a8607a42118a15137629620f4c0f108fe07a432e89f68b4721c423c859f0bbd1256247849508a906be20a8413035d003e311800e8b3f167c1ec407d870201f2020c08300811666103853a882f105420b86c90d9a23c43808bc10b462afa063c0c70b321e8422685a58b4a168443045a587b210542098a5d11a2219425184670202042c405822b062617441d444a38dd6239437e874b157e128c2d1c1b710ea188c41a45a1803612ac41a8ad30c461bf443a88f10945166606383d908c1031e43880c70b3221a42a9887108c311842ef4599882e104c27685770a8a2cf2230c415082611fc23e886110ca12ac2128a58818f1e842308835004e031a230c8710b3e11842cc88608b3f105c20985430aa621a42c5c5770b1516664688aef10ca2f3443a446190e2105420b84ab08c221a42a98aef10ea17944914461882e104c276854707722d920d7c6eb118611842e081ae8b1713b459e458991620ba401281f4835f104c20b8528818f031c01181af112a189c2264473873e11d42af8472835f189c0d74585895e13a20d7c0c7004606bc4e4888e835f031c01185750f9606bc3fa82e6835f) (q (ReplayFast.packedGroup 6 0x47c0028883107627dc0aa87f8806708ac01a826b01ce047c07f82e1022a156c09d8965014a0fb40b38071028221e40e580328283037c4944071846e050201ac0e7023e03fc00287df006a0b842ad854f0276317415d80a500e2080c1a140a5800e0f3a038c3ef081201c42a840358fbe039c07f80b3051e061401a824514c6158c03f899c806b1f7c07f80b301ce00d401c80b5023e08ac0b087c307ea120c0a982bb16f202941c8840308fe0f2a0b0c11f0aea220a0abc349096a163c5338b6b0e61051611585d105aa0b7425a87f9104e163c0b08aad14cd039e0a0811f110603fc002883b110e0f640a28c5d05aa0b8416f87f901661cac0aa87df040a02d4025848302321f0c19388791946039a0aac43d127e2f3a0a2c141110e0f6408f8883000a20ec0a287df0af6055438787290879055647689d30ff221e465185c4828b017c0408883000a20ec0558145040a01b401e80ed05a632541d387f8828b220c002883b0e56153c11b813b0f86051419381cb0ff10516395887919460b4c4c7413b827603fa0a0c11f1106221c48288d910f1047e08f8827110e07241428878827732541af411f81fe0b741bd855b18ba144c4de872b023e1f0c09d8887039221e209dc0051076221c2a9837d16f20a943ef854902a9047e07f855b06f626f439582dd18ba325455d83c910f2221c2a98b7903e21f7a07fc0051076008c44440e78e560b4c20d40b380ba017c059872a81b30b844d88439044e036a05ac2b51421023e022808e81670b7c62e408f8c42268c2f7826880f703b414d405180ba293a01fcb39027900ce3fc88270f86220c3ef80d3002500b65e887ca80270b1431e400d8dbe04f2002c03f03ce00cc1c680050972047463b894d01ce1c44173838502a2052c23e80c1006e21643c4887f1492319c51e873914ee1ffc3e48add04b202d45e3834906e60b1425688950122003426282ef0bda121c34a869d0d5623c4466831f0c1e11240ab859b0b3a0ed42d64005807e00cc0288115023201240098145000a31cc01687390722076a016c00500a2045401f8c73111a221c08c804903ce00cc10287e5072215ec5c08217063100160288013000a04640248115007e00cc2b3802d041a07ec15b872a805b014408c8013000a00cc024856708fe040401f81e7005a023c0a083d3145e2ef4542402d8026014408a803f03ce00cc651888312420ee427685470ff2142c38988cd139a1f0c19784008027014401f81e7006600b400984bf027601ec5bf85dd0cba188c059887911b2220a059c08f180a0502047cbcd111d01ee0168013038a021c028813b097e045401f81e70066221c02789bd147a0a3c106845900f62232016c03f005a017c12080870bbe28f4027407b980a21fa009c0510232012408a803f0066054c01b807b010e012c113894505ea047c2b38be1137a02cc009407b807e054c01b80510232012408a803300f61ce408f81da80f700fc0a98051023201240f3803316fe159c2ef823717c201ec07580b303ee023c44486851101023e332846080f7014408c8049007e00dc08a8013040607e4044807a80270b9c5bf803f006e014408a80ff002607dc3fa846080f7106403d8a368027023c06c80890982004a08fc73903f60e42028c94d070a039c0a88051007e25341c280e7029600dc51e8add112a0e0c443405181ce11fc02840e7807e08d402f8087062901464a68385029600fc01b894d070a039c38880330166047c10b805110f205065e68880823f0c4c4da82e101fd039e3118567047e176a028c0c103020b9c388803300a2222422282c9111d014601980b3010612b406085ed00a20f4c2658b3a8167039c5e68c94810710a43e54051895a00fc01b81e700661cac444811f016615240f687f8807f00cc028829502820a6410b8223058208e40a8814b01820af401f8c95110e328c3e189250106220c4e58716807f0b040a0823902a2052c06082990446085c14a803f006631dc12c847d137e0b9c44a823118d20d2454585950a921f243a4874d095a22b433e81b285a7037c077872a85830a64113805105810a66028836b05310b0608c830b134e012a15ec29500a200cc15e88c9124a2f3419242b7979a1bca0a0c2b702810af60198295179a225214ac051007e31741ba89a680a300fc0288295044e088c1c282bd05820b4c1cd8623149208c463387ff141e1f221cdc051052a088c11382bd073622540738b7f0f9615d4447439b80a20a541118227057a00fc1c282c105a60e0e5e6803285a7221c64a862316fe1f0c444888309661bda160c11d18fa096215ec3850a9a0fdc0a64295873a091411cc05f010e00fc02740518736001401f8033137e08e410b822704460a5408081150232051409f8049049a175c2408049049a150c2eb888707a62c842fe856b00a2309a14ac03f062108e61ce8315028a0912041c083111106f643d815f8aea1f02041c9911105014604180510a3e04442e484f50c4a0f1c3104111891e136a041c15f075d00fe01985d105aa0b7416f803f010609141268141044e0c2418283a102a2052c2eb82090222147c29c81bd046311a443f422f896e2ec20dec43f0c4a12046408c6718e20d1a088c5d7072200ca041c03f05aa0b042e8803300920dac0de81190476052c0418aef0412147408842098072) (ReplayFast.packedGroup 6 0xe442bd870312b500e602e8013007a00144208023112a317400c801d0a920f4c2e8807f0fca0abc28f840f0ad601e4241808b1792040451781030de1004e00288410046225462e82d505ba0b9c010801d0a92174400487e5055e0304633803900261f24446851f0ad62a42005c01908be0034521805d0fca0014420803f045614442298245111a150c04e800b07da013421f83cb00f600f401080c1016101362bd805d001200144208231053600f401083b303de250421e400b80ba00fc1158245013a00144208023112a006422f8a4309a60024005804d10fe08c41e2404d807e006422f8a430a222364446403f8032117c00687e5000a21041e9804d087e120401f819f037e1f24256807b09d2008437f88ad027900fe02e8009000a210400c815302a203b4633810100421f2401f8a2e809b0014420854900320f4c040809100ba00241578023112a1e2442c887f04620a6c0108155111a027c0198217013601ac0a587c9020206c413086b50dfa1c941c984e71132225c2dc8413031215c42d6400d80b202f439c800d00ba081405a83f50f92067c002884100320134446807b0042014443f89030279014602e80051082081405a800d00b2008c44a8469006601b4025862903210136280805d040a02d400680051082008c44a801900a20a9402682bb00e200742a2858f07a613b45a4405180ba08141228051072208aa05ec00d000a2104011889505c204542ad831705ce0fd4059ca090f91003602c80051082008c44a801908be0034170811518ba017c0a5815101be120202cc0051082008c44a82df0aae02f2006c73900ba02fc4bf821704560034524829a801b00641e9845f000a210405f8b790a860174010805910fe12040a881530202319c130800d0f91016600c83d316f2150c02e805908d2052c08080b304c21b2205fc05d040a02d400c845f00960464416814b01de120205ec01105be088c4bf8c5c803b08ac00c845f18ba01fc2e88315003a0fda059c0810156045409f873900da228c1d983dc814b087434583e6809f174c027402180421ffa04fc01908be017407783c9041a00cc122809d0096317414b8759022201c603f816d18b90086010875f0fde00641f9847f0392241401187fb0a86200427683d3051215dc5508ba9167a0ecc1db87b10b2203ac22e8459093a174c2118a5918ba02444a94021804201063fd88d90fed0086038805d0fee1ffc00c8021020226945bf8293042e0c2c09f80410a7e23543d840718fee1ffc5e888010042045439682df18ba017c038855312d501c601081150e5a1ffc3fb8bd110020b7c62e809102021d7c3f787fb003210941dc8517084213b450b856d0af20a244a94041804204544de872d0fee01043ff805d134a015e46c87fa80831fdc01081190202085c113822b009600641e98a2f0de219ec33e89e10ff60eec55d4021804202f448980570fd5008601088a5008225f4396404180ba0102019c3c9041a00f2010c03312261fac0108057850a1fda010c021044600cc03f805f00ae1cb4020c0ef0081015e019807f00be037c020c14f08fe1ffa01ac31b0b7e0c82019c0231001008601087110a9e1cb2010cad100120d24010807f14c600d43e687ff08fe03543fb4021800a000a00cc033023a1c4402080a500ae11f423d8019071a08ac1bf88e9136a008c1d6887f112a1ffc446807f1276298c3f24019813e00cc02b847b08fa02941a48041023a11dc262801905c223a406c822700e2030406e802310fe22543e487ff122606c425682e711ea1c2437f869f0cf222b44c18171004202ca05ec7f717a2200200cc033023a015c23e87110e7200cc08e809f08ee017400c80a5098a00cc02b847b08fa0d24020811d0e22008c43f8895122601fc1738c690f9206c447a86ff115a1c2403d80b390fe12b43c488590ffe034c4e689ed01a60b14256869f0d5a19e44c1817102de056418e826f0179027e019805708fa010408e87110ba6108c2e584391362094c1138bfb0a622fa43ff823d0f91015e0198057136208ac05980a5017e00cc02b809f023a219c0df80c1031e010426280db13a210dc26e8c5708462fa453687c881b700cc02b89b1071a08aa02bc0a5006604741828ad100ad02fe0528033023a054452f805f00ae26c4113822b00960674059c38d14ad029601980a508fa02fa052c03307aa047426a84b9014a010418a8227137e075c38887ff0e7221fc29887c9036212b41c689cd17ae18fc262870109c50296019811d09aa12e418a8227137e17342e881d707aa01043888005004602fc23e87ff0e72223443f8895071a0174298820d17ae1f2426c80d3036212b45e480a50296082428f85390c52186a052c20d00ba051c04d803d07661602020c033000a02940028033023a1c44059873500ba054405f8ad1031e089c115804b071a010459985dd108102fe08e89bf09aa174c1c689d08167001401988e9045610e41c689d1014b11f44204071823a10e406d80bf178e065424c86331226059a01ac7b1148a32b2019c11f01fe00cc11182df0d0e209c3fa88828067039c1d9811f110603fc002883b006a00cc2a780b3051e091412482a50a8601c40a28687061e209c0ab84eb07d21fe40f7895080e300cc2a780e7051e061401c80708067039c019818500720a3c1158071806a)))) (q (q (ReplayFast.packedGroup 6 0x1ebc57a85a3065e0a9c3cf87d103d6135c2f585e3020a171a010c0210051018e49287e480c300a4028c0210fa500e61ba835b0c3e17342f782a1078d00a63c987e500a200a42a185530fc200e42eb857711b21f7403088d90fba15dc2768bad08621f7c1e98aa10766016a030c0eb17521eba02dc65708b900a602d87e5120a00a202dc7e100a21f9404287df0faa1d6c48289250fba12ac21283d300b21f4c0018ba50a92296426284cd03520ecc1da86030ad615bc2cf851909d617241448b490bfe254c2c785eb0122188403082e680b3188c61687e680a31f9402887e100b6148c28b87cf0f9a0e541ec85df183a0e7c1f987dd010a1f7c21284d1044a08a41c584ab0c2209ec02c87af03fe29e42ea83f5018215ac20884b1041a08d404480bb0295016e28b839507e610540ea848880b30e541ec83f30fba02143ef84250a2e1f3c2688225045212ac13d87af03fe0fd40608a790ad61044258820d046a022405c814a80a31f941f98028807324943f088c9005323643ee4021804610b2006c45f179a08b2005c059007e00a4111800d06ea014401c80210102003401f802909b60cac1fc8269001500e6006803f0052089c111809300710086040800d007e00841ba80290446023c005805180ea00e657c803910fe0a1428a400b801a00fc16a8add00162a6432382e70bd6243c096888c807f00a4111800d0042002c028887f00b20dd4035803f00f2023c323807105ce016c19d80b280b71ffc3f2834717c6016c51e873915ba10d405b8c0900c628e2038c00b00420034014805900a221fc035803f00e201e6040811109b601e454c8485126d01e62198add147a12143df403f80160084006802900a221fc02c806b0446089c02580930e7200fc0cd8add122612142e982e701321efa01fc02100160034014805110fe01640358223044e024c39c8375011e01c410683c9007e2b742e885cd0a3e14e4310403f83261f5c17389af141200fa038c00b00420034014805900a221fc0358375011e309c03881930fae0992038c91304c901ae113843100d6012c54a84d90a6d01ae035833b065a1f24036ca0905cd01ae1ba8a770ffe088c3f2825100b7016c5f1832f00d600cc17380e1111901961ba81c680b3003402c832f0f920cb45f887e480b30b9c02c87c91402225202cc9af06761f92028c7ab16c21ffa024c3f9078d00fe02887e48053008400680490ffe00a443f800b007e0c3c3d5834906ea0db417388950e8a2a2a01fc03f05c20b7c51e8503004200a443f82dd05ce2e041c885d118e6147c2b584ab0c0101362b586008053003401f802100160134014836d0fca00ac2598050805725541734029809a1f9418a8be105ce17ac18785cd0ba628f41028245005600bc0148459090a11ac02c88950c420114282827e80b32804028c33b0f9101365f088228093003456388950cce003416a803f0016091402482f7007221fc56388950f5629cc4b0802b01fa23a40578887062a1bb41a48c250dbd0126006803f0042002c0048011048e0b545f0864916060dc419b83390722298413382f7009210c407e404989fa15a42ea403f8042003415c80490fca00fc3ff804d03320b74411404d85721f9402482a5042e08ec02685d105ba28f4173857f0bd6038444689a115e621fa026c37314b6221c1e985490afe073c44a8add0202098439285b8807f003402482b90fca01341118233007e21fc2bf832b13ee0b9c4b085eb177d013616a8198807f088c119803986a227da006c841001600343d5402180161eac0108037801a2102010c00b004207a41834021845613e41ef84a3010e31cc050400d8046009c44a400b801a1f9400288410046225400c800b03ce008416e855b0d0e31cc10b822b111a15ec18c4021801600343f2803905c231cc4468a3d006e0b7c147800510820b54010857b007e21fc32b8758807f001449d884080730034002884105ce002c01188950032317402f8039002204542a7831118d208ac1a4803f111a082c19f403f8022045463487c90a9e085c05380070fca079c157878910b214042bd8545042a29240a5819f07261ad435b86bd11860764348893d120e0a04138830d112e1644032861c807300340058c730fca2234009c57b04c9002e00680051082008c44a801908be002c51e8ba10072004c115854f1486013439c40138fca001442080130046225451e8c5d00be0abc00c803f0e72014408a8021062231a41a487c9036222bc09e403f807e223401c8013087e28f4002884100462254111837714c20a441f78561079a2b2201fc0190fca001442080130046225451e8c5d00be140401f405183961ce201cca3d000a210401188950ab62d743434013947a21fc009854f0e7200144208023112a2e8429e801908be317402f82491486013401c8390809b0ff426981828073006462e805f0a7a091414984f714c20f4c14885ef1812158409a851f0de20ecc33d8bf2802700144208023112a088c39c82310ab60d7c4fb833e801700340028841004622540058c5d00fe007416a82dd002621fc01c822709060cfa01cc05d04920c541c88119013d004e00288410046225400e854900320f4c62e85cd00fe01743f2843f084a004c01f80390766013412282bf052e18842628a14809b317400c845f061212040a7403f911a) (q (ReplayFast.packedGroup 6 0x9ac553414184d6077a09fc257004104f612e8020827709ac2c6413584fa0082093c2790041048e12d802080ef09ac03b411f84fe008208ec26b068904561028020822307dc010410f83fa0082083c20f0041040e15d802081ff080c01040fd866a0082073c33d0041038619b802081b70b9c06cc3310041035623d843116be235c3df81848087062402140cf82920d3c30c82ab0b41032e1088020817f12cc0d880ca812b02fc04a40cb8db613942de88e10df902563cd84b30f46032c5fb82af0dfe2ea40108095146102fe3cd80cb055e008425981b1017e11e42748ba90f4a1c042b586cd0252078c2cc40cb836205a41cb40bf8966180c2bb81a6817b16e414385b081770f8c16783dc8173223c05bc023107902ce2f9836f06b5018e0318020813f081c010407d91b21e9a031c3310132033a030c1a10f35016e266817d09cd015e00687fe808312bc56a400d80722004006879500822fb423e805a808300e400687950082018c23f87f70a1a015a020c00d0f2a0e2c4648040801b00e4400807d0bda01843d8800d0fee008c3f684ab0bf615fc049407d85ce00e440080230fda018419787b080c3003406587f6801b00e4400807d17da01843f4800d0899018603e87f900722004085836100c20b9a006c0391002008c2f2807d0ff2132c5f68a4302561fb400680630bae027c05987fb0a9615dc47d858f04560efa059c44b0bae0e541e4800f073e0a742b287f080c71074031407d88f202cc48f406180c200e44008bed0899018601c88010fde1d7c2f2807d0d921b4c36688f100c219043808137016e1fe40d18afb053e0d8c2c984af0a1d02de23c80b396fe018a03ec0391002179409582f90fde1d7c059807d094a11e43fc81a3099605d41b289930dd623940da86fd0e960a7c57d84af09422aba03ec03910022fb41c68bf3076601f2059c12b05f200e440083d101662fb423c8b7f0d5102ce01c880107a21fbc3af84a508de0f6423c87f90346132c1b280b7013e112c228844f01661fec1ca89a1043e07742ea40b38a961bdc1f280550c19027e01c80b30ff6152c04f40b787a200e41d983db013e1fec059c39508e502be2af839e813f00e440085e50aee1bdc47d849d0966163c3d8839f17be2d5203ec4790862307a032c5530572130c103824d005e122201cc0390f2a01943fb847f00b72dfc02d4065895601f40328a33004102762c7809e80fb00e43ca88d90ff6109404287f880cb01941d988d90ff612ac502812880cb00e43ca88d90ff612ac21f84410dca19ec36780850aa6081c3fc8a4317ea027c20884890b1e15ac1be82a50b690126311891e807300e4587809c807302743118609013a188c226854b015e0a9427688d90fee11e43fc83d300721a9c38e85291042163c3fc809d0c461fbc3af80490fd2042c032819f07420d241b782ff05961faa032c54b02162fe40f98993098a133430f82730b49012631185670322019201cc7f9013a188c09587ef0ebe02c43f4807d0072159c0c880650092136a058c3d30da20fec2e1810b0432086c13b40a187a605cc41080a0815f02743118925089a1fec2a281c3013a188c49287fb089a13b42a287ef0ebe1c9439486eb11861b3446c87f7123e1fe45c283d313c201545f981730a520a341db80a192a601ea04fc39507c20e7a04ec0270fd9026e196802080c71fec2bb805b0f2a23643fb80630fda188c04d40638712018a02dc7fb0bba027c31187ed00b6131404e87f50fd502763fd84a509da027437f8727087a008405083350f61028625988f2813b23643fb8577127a09b41d98603093a12cc04e845c80b7027c3fd88d90fee15dc2a5805b0bbe129461e84ed0d2e1fe41e98b3d17522a842c787b1076618840758770813f027c3fd409b9002179404d405b8ff6016c3f685dd0c46027e40085e50aee23643fb809b8136129204ec0eb0f61026e4c38bed0e4a10c44ed405b8ff6008c400854b0aee17742ef861711b21fdc2528c3d09da1a5c3fc83d317522a843d883b301d6016a035c83700d61ad2049c33b004102461ec8474811f1f14045c8d90f81021e3fa87c480ff0e8c2e083c080f70f4c6258467085604242d640798012140a03ac00b102d01860d2836500c101c625989de80d7230c45f889f04360d4c4504061820e05fc267818a80b313dc17185d480a3179c2f485a28053144c4c5830e8023004427b81fb0446098c5a9822117ce10c452181270a22066c1e389a280431f94014802100b2188c0284059804201643138adb00b200843138a090a29016601087e500c2188c02c87e714021eba031c0270c4d016603180290f9a008409587e500d61f7403a807100b20e3435440718042018c3e7802900d61f743f286230fce129423c807080eb00843f286230fce018c3e780290aa62344038c7df06c20cbc173406b96c200a2031c02900a2018c3ee806b00421f9431187e70bca01c448787e080e31f94010862300e201641c684790862234447f8697024613741fc8497092a12440ad8209021d01c61f08a5d0a2101ae3f280630fba00a43d784b3035613a437e88f107ae00843f286230fce179402c838d10ee2aaa031c0210fca188c5e887e68043018c3f0854b005215dc3f280210fa623643ee844d09da247c3ef83d315420edc1de8b3d0b221f543ad8575174a) (ReplayFast.packedGroup 6 0x12417389270fea21ea024c02310722d1c04d40478006011c36a8523010a0de2023c6270073000c5258005093a12cc01c88d7001203ac0e08ba714a21534023884700ba05e4049840b00ed011627685770bca261c393893d04da17ec1d98039893a12cc22e802d81d60022001c039005a000c2a5888e805b152401c40038006220444a802d0a461eb2001c0a9100200e42a1889500060b0c42e878d0a920fcc3d6804503ce0ba446880631111011601c88950a96223c2a18549072a1044022855f14ba0e7a022c895007215242a5888f0a860e5452e84748073225401c8881008a11fc23c87ad1112290c02480030152200442e878d00c622c406180cd00a1018e08582c30d2a1a7445f89b7120e27ec4f2813717262e945cc828b00b616b2028c895015220041ec8003058621743c682e903ce2e4c5cc80c707e2135c4478395024a0242024c0030072220444a804508fe1eb423c8889021602a4400885d0f1a0f4c05885c317f21a9c38e869d0432086c0b98ba51162030c0668631073218743028043095e16f452c404580921eb402281b70712225400180a9100221743c686270bb20bf4299855302160f4c05885c30a6a01ac44781f317f21a7410c8398808b2254054880110862dfc44781b90089012644a8b7f111e225401c88810152200400182c311920fcc31386e7008b1fd403140158d7220dc623801506aa059201fc093001100e601687ad112a236444784ab010a148c44483d30352180c1d9856b0afe04a2016c0a916c22002001c02d108600e4440801b00061eb201cc02d108602a4400881910ba1e3401c803f0c4e176c4648925089a247c2a187ad111e22240db80c300a20f4c17887170dfe2e940b985850b4500e601c87ad005a02a440c8627119200fa01cc02d10861a645d286b90d3a241c42e878d036e189c4e384df0b0a0bf402d860a805b206400287ad0152200401c802d001100e603880610dfd00b604989af17e220bc014c32f0011003e0e9861c800307d400080d680131f2400787c500521edc01187cb004e1e4400483f30115002601487b700461f2c0138791005a11fc00480390076191416b811c801300a43db8023005a003c3e287cb004e1e442bb890508fe1514276815500ca01143fa85070f6a1c3c2f98729070e180c2b98c130b7226542d880bd128e1274152858f02f6235c0248067001203bc02e807901aa24dc0a7852b06163142033c15702461c1a032c0290f6e008c3e580270f22003c08881150e0e023406f806e808b0edc1d981550aee151427680450c0601263dc8757093a12845af845d08aa1f0c077808d07a60a241bb8b3d0f6616442d586070a6a0ac42d2404582de08ec12186030bfa063424e85eb01be03bc22a87b502b21c1a016c00f011d00a600780870f6a1f142bb88d90f8200b43d9800507ae0db416e80450f9600a438a8986808b188c0248357008a191a016c00f0f8a23643e0854b010e1ed401687cb0c4602cc58e844d123e0d5c262879109da23043e1402d801e021c3e287b512be026a007c00f005a1f02007c0670aa62bbc03288d114ba020c1ca841d0716003c0578410805b019c2a98aef0059019e2a987b700461f2c0138791010a24143e187c1095628cc03383d30a9206a41d98a050251019e3db80230f96154c0138791120a1f0403284110ad629e2032c553013e01943db80230f96009c3c8890503e21f02032c55315de1f2c5a3809e80c7026c41740518d26030c34982f10c26304c028406181920a8a01dc03b00c20394191406180760184033812100d20384031806480d3018401d806702ce1e8a033c0610c4600ec0738067004e01a2033c7a3020e01f2030c067017200ec09580ed01ba2a8c07f80d901c20b9c03080230152036c142880e81b7317408183770e761564129406781b6057c05c803b01c203cc3d1841700cd03ce01d80f3017203a406e82850e76043c17c81bd09ee032a079c15f017200ec07980ed0f22255c3d1416797a21eb20afc03b02be03840958839004e01920afc01b01c2018a05cc0e10171041e04a8790817302e4072c0d90801032e2a981068173039405c80230076220443d80cb004e04b42a982f70f461744083c1d510a5039601d88d901ce057a05cc03b00c201a641c806381ce093a01dc03b01c2039c3db80630aea2ea441e856b01960bdc109820080c700ec07080f901ca1cd417a82f301ce1edc0318575175220f42b584f702ce30240bf818080c700ec07380e10c4e1edc4928575017100ee01180a9031205d416c82db0ba605f400b810701f20b5401d806316321d642eb806882fb03c423f817c82eb018c0c180f108fe155446b817508b906264648183804e0364073806d0f21060606582ac82ff17c4471406794121e4201dc06700760f5a033c06300ce036a00bc341002d019e504817f05b2043c073855500ce1e420bfc06702fe03c457f417f80ce060458c847f02fd0606033817f08fe039c17b88d7020e1c1a0bfc0e70f2105f6031845682eb043c1474065824220e2010c065004102d605a802082e309ac559416f8ac600820b6c599004105a6261802082cf0ca40104161893e0082094c1290041056e13a8020815702ac0104159839a0082018c03100410496092802082af12a4010415196ce00820a4ca630041051e5bc8020828b))) (q (ReplayFast.packedGroup 6 0xe540208043073d0156042801d08fe11e4521800f007a0f6424d83a9107a13ac2e7854b017a1c9c49e85070a120ecc0f389dd0cae116a029c44d045604e4166808b08e1010e2c782a90b6901060078085003a11e4521846f07b20e544d08735007a05b40ad88a70062206a01ec57709e620f201ac1090081003e0218085003a11e441d83d30a9211fc3cd88310ed600f4084810500b2003c41e803507f62e142d385a100a604c409786c50c6202ec0e8858507d61bf438487ed11861a7c163806505d900d602c8085003a11e441d804305f20f4c2a488310d921b3437588c30e5228840b980350b1e14a42d8852f09e215f40524035810a007423f879b0d9a1c04038854908f220ec1e986c9118605cc3758a210d560164082810900860be45e688310ed62e642d683e700aa06d433b868f0d621c640ae8369098a01ac40d85eb006a0c7c16889af04a901ae03d80870005003e08283d30a9213b42bb8aa1167a0edc1de859100d61b2436586eb118624f4510852d001e2a5a035c3d30a920fec5c28953026225dc0354059810a007423c883b07a615242cb80a10b160162050c5970d921b3446187290a5e0a0c2db4059907a021400e847910760f4c2a4847f0f362fd45c283b3003e04c402c87250e5e1bac4618907144205cc2c2807e80b3104c05e856b025100f6042801d08f220ec1e9854908fe1e6c020803d0b2e2d6c364872517ea104c05e83b30ad615dc094883c808306942668992807b021400e847f0f36152423c883b07a62fe4418876b0b4e1b1401e86d10dba119423385bd00b2230c39280410176254c2bb85910b610166042801d08f220ec1e9854910621dac0b9804112a500f63b585a70d8a021400e847910760f4c2a4847f0f3620c438e872f0e2605cc01e8b990176254c5094043810a007423c883b179a0f4c2a4847f0f3620c43b588050216170c0588bf9042e086410d86a70e3a1cbc34e871302e600f441e8a810fda1d1c02183670b4a26bc340805880871d1c021863b00b500f62a484ed0aee00f41368387076e02844a985ad0dd606942ae40b991e21bac08584cb0172118c2c789fe81731bac45f810b0996068c17d89fa810b030c04280b90f350216042883b084a0324063855309560f4c53c856b0a420ecc5c38bf2819307c404f40c789e629e205cc0b903e200ea061c8d9107902e65b087ec816b05ac08e40b382d61302004c179001102be0dd8008815b05dc00440ab837e0022054c0e30011029e0748008813b12f400440038c42000a04ac3ff0005024e1c0800281231364001408f880e000a045c6150005021e1bd80028103188c001407b8be6000a035cc9f00f501661618588808b0ec4503403d8a96070a01cc435035900c62fb843a805700ec01e4025963a00e200ec0631071005e45986950d5622fc161834b0bd625544c288a705fe122c2be85f4802312dc06988450d32111c1d180148003000400880090362154c482801d095a011449c40118002072400880fd03e20072008c2e700020a140e48062800300042bf82650aa601dc05680030be600042bf82af0102018c1c481070f3a1d4c4808017002213dc02c82e303f61e5c4f1817f08622db4521840d0a92181a00bc077015a000c2f980010afe0abc04080630712041c3ce8753002e02341728163148217541ca85490c0e01ac3cb400180ee0e2408380fd00ee0b9c2f582c50102018c1c48095020e1e743a985010aa6027c092815118de121c01584af00021b4c4538b930ad6031c0b688f70252146c01883b309d6029c5fa842f0cb5000616280770d7e1a7c06782eb05d219843418025000102062008077071207c407e810680f312b44228bd517ed01ce0f88063803a21fa028c6990029009e1998008803b014401d87f70046000c03c88490ef2009c04f85530f46021443c8081001200741e98ba5010e214c2e784f700c6324c05380fd06be0b9c370880f0bd60d2c29a80730d56229c2be85ae810f154c04f811b00ba051c05a8482803b027c1ca801d0195020604f8ba901f615ac380853b02521b340f140518afe0e240b88023000601e401387a316fe307402887270b7216d42a4809c80a301e40118003004e1e8c5bf857f183a021443c8693114e17f41738051101e144429e89130a920f4c10b81011641014603c80230006009c3d18b7f0afe2ea400480810fee30742a9838902e221243bc88b30c0e22c40f3854901821224206841100ba014409d4081841603a409688c70ba2032a03cc07910f60204041c1ef0af610f42a5870d0e4d020643f807910f615ec3fb857515ca002200ec22b003a153c040805f029202ac39d407d81fa002203cc1330bfa17ac17380fd037901de0118027000501ce2f586b5071e17fc45384a10b3d01be2bf888d00722c7453c887a80d714f40a087d6807b039c06c800905ce03fc3fa888d007a01ac4ab887e80d703c41e489e8807b00f407880e510fd00f606c82e70fea223407f82f70ba22bc428f805d026a00f2034c3390011019e25d800880cb13c40cb4063830a1cec649847f08b101460398c8e8093008c420404781ee0022022c0d3045d00e601c8bd1000500e600180230bca00e423f847d1072328c5e6850d10f604cc2fd84b30012257c0494039808e0124001802307e600e42f080450aa620f2024c0470006) (q (ReplayFast.packedGroup 6 0x14006800100ae1e24004800300290036007800c800307c4000400980220002001c28500030004007801c8003000c0078001009e0032001c003001e000401580f1004601bc17b80b515e2017403f80ad0065000e000800f00ae21043c4885900060304016807500a222c2001c00f0006000442088590f1210fc03a838d002e221c6318a330026002200bc00307a62e9429a80030a922e4c5cc860b0b4617e436186b90d9a0062004c00f0006000403c838d001210fc4438be908f60d3446f804508b200f404e811701220614039885f02de04f4056811e8027000421f888717d211ec0094001801e008400d8003002e1eac2a4800500420abc21f80010afe16e45d487250e52011c46186cd1732180c24e84a114a21e941e98b8517ea05cc00f806680430004003c007002f01dc0024001801e00140008036800b0014007c00f17e2003c04d806c80270d3461f8459091e009a007c03f0052208a001c0170006004c5f8800e802702045f88003802e000c009803b00d2006e0f8801c8027005c0068013168e005c00180210019005e005800310fe00bc024884100361eac0188025002d00c6001887f03e2000c43f8057102e12ac0ff80d3000621fc03e8400805f000c43f84ab00620cac017804d05cd00c602b800310fe12ac40b8031028600fa018c00303e221fa00bc05b00a6008c01a802f000601840318225030a019402e805f0902005c5fd82d7016a049a00bc053006a1024053801702962f2c236839e804b023c012402f80460152012c22900b1000e00188230006010403d805300b600e40188071012a00bc04685d504960b94021808902760092018c053073e00e429280831485009e01380b2800700c4173805300b6000c453403180a6016c01c807900d6058402580310309020e08980f4801f00ec006c00f000300040064037806e1eaa040c05300b6000c5d4803e80e3016c0298055006a157c013813a809700d4025804280832d1c0e7856b00e1000e020800280ff306400140018002000a03cc09f00050086010800280e7161c0014019803202ea038c16d000501be20f800280d705a40014067803201fa019c03300050196051800280c706bc00140618c6a000a02fc37d0005016e1ef800280b313fc00140558a76000a029c3950005013e1d280028097049400140459332000a021cb6d000500e64d08002806b1474001402f83f6000a013c3c30005009628c80028047082c00140198a02000a004c0230009000e0048019000600fa009c0810899000e5f88003003200a400940198032002600480030af62ea200cc0190012000c2bd802704c9006600280090006020c02b4017815602bc0254009800615d4004401580fa0b9a004c0030aee01f41324007807600ac3d54005801e2102001c0031402001c00184b300721fec44680091026001404b87a68013001c01c87fb0006020400487a700c22d84336887b04be247c441400980de0022003c88d107a01dc3d38003036212cc4288781000e204c00c845f14862ea408680530afa15bc15882ab12a602fa003c0390ff601dc3d3800310a21e0400a80790d321a8c43d88b1116611fc06080c501a2001c00b8bf10c55005e01c87fb058607440e986f9060201741ac40098006009404d887b12ae20a2001c02f111a00d443d883d00ee1e9c0168017000611fc482857f028a150c00485b9033e2c2a01ac1f10005005e00b80b7005f00a441489af0005005e40980390ff621443c080170f4e01dc41e8b61111a21ec040891f089a220c2a4810b0162170c1e9871d04362e9401a817317f22e642d64017902600bc4468017107a000c42887810afe0abc48285430c0d00be0018073107a005e03780028013001c0a68153023231e402f805d0482012c2e785d3009e275c37c40038086008c446804300ee1e9c004819f015602bc025807d1052011443d802d08fe00f402c88331632294426d801701260a84001401780721fec02180770f4e00b458c845d12ea235c42888130a560d2c00b802f0c86079c37c8217027e0792004c04300ee1e9c02a802d08fe00f403e814d1372016422e86ef0011016604c882880ab010c031804580fa0a144144043807e20f201cc03917e200e44d78027105100e601d888c800f001c4c7400f8072003c25240418ad615fc04f851a807b019c49b4039807220f40078b7e807315d401c87ed0aee15142fe85eb103606e403e4039801e00ec2bf8085003a00e401e85d305b21cd407c8bac807b003c5bf883d010a00740228575008d003e042801d08f211fc521883b0f36003c01e810b00a6201201ec00f010a007423f879b08f220ec521876b0082015401e883d0aee014c40280430fda06e445380590d4a1a9c36789b7120e16e409b82b3034a2e7202cc3d913f6308c10b84710b1e16c439287310e5e02e43208907026e016c1b34043807626bc5f88186807b021400e84791486003c1f083950752085c1cf858f00aa11fc3cd846f007a014c4d085b1100a1cd4392872f117e241c4fd807100ae02a40214055801e021400e8479148611bc2a5883d072a150c4d08735011a00f4453881b039e01ec270404383c2231a020c041010a007423c8a43001e014c402803d00aa085c4fd830300ae0d745d481868083003c01e83d9010a007423c8a430d4a1b3c05e854b107a) (ReplayFast.packedGroup 0 0x1000e0034005800d102e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2487187 : (runProg 6 (evenMask 217) (s2487187,get4 s2487187 0) p2487187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h36 h44 h48 h56 h58 h59 h60 h62 h64 h84 h92 h94 h100 h122 h123 h126 h190
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u190 := negOk (f:=f) (i:=190) (fun eq => h190 ((endpointIff z 61 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2487187 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4033,(R u1 Z15 1),(R u1 Z15 1)⟩,Z899,(R u37 Z1915 37),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨⟨(R u71 Z320 71),Z4139,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1132 7),(R (R Z2270 u100 100) u112 112),Z3489⟩,⟨Z493,(R (R Z1365 u28 28) u59 59),Z2541,Z3760⟩,⟨(R u7 Z719 7),Z1597,(R u62 Z2770 62),Z3927⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4054,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z944 84),(R (R (R Z2058 u100 100) u112 112) u120 120),(R Z3263 u123 123)⟩,⟨(R u71 Z366 71),(R u71 Z1174 71),(R u62 (R u48 Z2332 48) 62),Z3572⟩,⟨Z535,(R Z1471 u30 30),(R Z2593 u122 122),Z3823⟩,⟨Z761,(R Z1657 u92 92),Z2843,Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4076 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1012 84),(R (R Z2138 u44 44) u58 58),Z3339⟩,⟨Z440,Z1235,(R (R Z2379 u112 112) u126 126),Z3620⟩,⟨Z577,(R (R u94 Z1548 94) u126 126),(R Z2646 u123 123),Z3868⟩,⟨Z796,Z1737,(R u57 Z2926 57),Z3971⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4114,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1060,(R (R Z2191 u44 44) u59 59),Z3415⟩,⟨Z472,(R u121 Z1277 121),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3708⟩,⟨Z629,Z1566,(R u101 Z2736 101),Z3904⟩,⟨(R u65 Z851 65),(R (R u36 Z1842 36) u44 44),(R (R Z3104 u92 92) u122 122),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4037,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z904 84),(R u101 Z1937 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u71 Z328 71),Z4146,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1141 7),(R u37 Z2278 37),Z3501⟩,⟨Z500,Z1381,(R Z2563 u58 58),Z3764⟩,⟨(R u7 Z725 7),Z1606,Z2786,(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4059,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z950 84),(R u57 Z2074 57),(R (R (R Z3316 u112 112) u120 120) u126 126)⟩,⟨(R u1 Z389 1),(R u56 Z1186 56),(R u48 Z2340 48),Z3579⟩,⟨Z545,Z1499,(R Z2615 u59 59),Z3828⟩,⟨Z770,(R u37 (R u1 Z1678 1) 37),(R Z2856 u120 120),Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4085,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R u84 Z1020 84) u92 92),(R (R Z2143 u44 44) u58 58),Z3373⟩,⟨Z452,(R u57 Z1245 57),(R u48 Z2385 48),Z3652⟩,⟨Z587,Z1553,(R u56 (R u36 Z2653 36) 56),Z3882⟩,⟨(R Z807 u112 112),Z1758,(R u121 Z2939 121),(R Z3977 u60 60)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4120,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1075 u69 69),(R Z2196 u59 59),Z3430⟩,⟨Z478,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3715⟩,⟨(R Z651 u69 69),Z1578,(R u101 Z2746 101),Z3908⟩,⟨Z869,(R u101 Z1889 101),(R u62 (R u57 Z3111 57) 62),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,Z908,Z1958,Z3239⟩,⟨⟨Z334,(R Z4159 u60 60),Z334,Z334⟩,(R u71 Z1158 71),(R u101 Z2307 101),Z3528⟩,⟨Z514,(R (R Z1390 u92 92) u123 123),Z2570,Z3780⟩,⟨(R u71 Z740 71),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 Z2807 56),Z3939⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4065,(R u65 Z66 65),(R u65 Z66 65)⟩,Z969,(R u121 Z2093 121),Z3321⟩,⟨(R u65 Z418 65),(R u56 Z1202 56),(R u48 Z2344 48),Z3612⟩,⟨Z551,(R u94 Z1531 94),(R Z2620 u59 59),Z3832⟩,⟨(R u48 Z774 48),(R u101 (R u65 Z1704 65) 101),(R (R u56 (R Z2880 u40 40) 56) u64 64),Z3962⟩⟩,⟨⟨⟨Z141,Z4091,Z141,Z141⟩,Z1028,Z2158,Z3385⟩,⟨Z457,(R u57 Z1253 57),Z2398,Z3658⟩,⟨(R Z597 u92 92),Z1557,(R u84 Z2682 84),Z3886⟩,⟨Z811,Z1765,(R u121 Z2943 121),Z4001⟩⟩,⟨⟨⟨Z289,(R Z4126 u60 60),Z289,Z289⟩,(R Z1102 u30 30),(R Z2219 u123 123),Z3436⟩,⟨Z482,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 Z2503 57),Z3721⟩,⟨(R Z678 u30 30),Z1584,(R u56 Z2757 56),Z3914⟩,⟨Z883,(R u101 Z1895 101),(R u121 Z3143 121),Z4021⟩⟩⟩,⟨⟨⟨⟨Z35,Z4049,Z35,Z35⟩,Z932,(R u101 (R u71 Z1988 71) 101),(R Z3258 u123 123)⟩,⟨(R Z360 u40 40),(R u71 Z1167 71),(R u101 Z2317 101),Z3566⟩,⟨Z525,Z1447,(R Z2588 u122 122),Z3787⟩,⟨(R u71 Z748 71),(R u94 Z1635 94),(R u56 Z2815 56),Z3944⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4070,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1002 84),(R u121 Z2106 121),Z3331⟩,⟨(R u65 Z427 65),(R u84 Z1219 84),(R u62 Z2349 62),Z3616⟩,⟨(R (R Z572 u28 28) u44 44),(R u94 Z1538 94),(R Z2641 u123 123),Z3841⟩,⟨(R u48 Z778 48),(R u36 Z1726 36),(R (R u56 (R Z2885 u40 40) 56) u64 64),Z3966⟩⟩,⟨⟨⟨Z178,(R Z4097 u60 60),Z178,Z178⟩,Z1051,(R Z2167 u122 122),Z3395⟩,⟨Z465,(R u121 Z1270 121),Z2427,Z3665⟩,⟨Z605,Z1562,(R u37 Z2703 37),Z3898⟩,⟨Z833,(R Z1814 u100 100),(R (R Z3099 u122 122) u123 123),Z4006⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4132,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u94 Z1117 94),Z2252,Z3458⟩,⟨Z486,Z1341,(R u121 Z2525 121),Z3756⟩,⟨Z700,Z1591,(R u56 Z2765 56),Z3921⟩,⟨(R u84 Z892 84),(R u101 Z1901 101),(R u62 Z3166 62),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4034,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z901 84),(R u101 Z1932 101),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨⟨(R u71 Z321 71),Z4141,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1135 7),(R (R Z2271 u100 100) u112 112),Z3491⟩,⟨Z496,(R (R Z1366 u28 28) u59 59),Z2553,Z3761⟩,⟨(R u7 Z720 7),Z1598,(R u62 Z2771 62),Z3928⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4055,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z945 84),Z2064,Z3297⟩,⟨(R u71 Z368 71),(R u71 Z1175 71),(R u48 Z2333 48),Z3575⟩,⟨Z538,(R Z1472 u30 30),Z2594,Z3824⟩,⟨Z764,(R u37 (R u1 Z1666 1) 37),Z2847,Z3951⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4078,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z1015 84),(R (R Z2140 u44 44) u58 58),Z3341⟩,⟨Z443,(R u57 Z1239 57),(R (R Z2381 u112 112) u126 126),Z3635⟩,⟨Z579,(R (R u94 Z1549 94) u126 126),Z2647,Z3875⟩,⟨Z798,Z1755,(R u57 Z2927 57),Z3972⟩⟩,⟨⟨⟨Z259,Z4115,Z259,Z259⟩,Z1067,(R (R Z2193 u44 44) u59 59),Z3424⟩,⟨Z473,(R u121 Z1279 121),(R u48 (R (R Z2457 u40 40) u44 44) 48),Z3710⟩,⟨Z631,Z1571,(R u101 Z2738 101),Z3905⟩,⟨(R u65 Z853 65),(R (R (R u36 Z1843 36) u40 40) u44 44),Z3105,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4039,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z905 84),(R u101 Z1938 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u71 Z330 71),Z4153,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1146 7),(R u37 Z2285 37),Z3506⟩,⟨Z503,Z1384,(R Z2565 u58 58),Z3775⟩,⟨Z728,Z1614,Z2798,(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4060,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z952 84),(R u57 Z2076 57),Z3317⟩,⟨(R u1 Z392 1),(R u56 Z1191 56),(R u62 (R u48 Z2341 48) 62),Z3589⟩,⟨Z546,(R u94 Z1527 94),(R Z2616 u59 59),Z3829⟩,⟨(R u48 Z771 48),(R u101 (R u65 Z1692 65) 101),(R u56 Z2860 56),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4086,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R u84 Z1021 84) u92 92),Z2145,Z3380⟩,⟨Z453,(R u57 Z1248 57),(R u48 Z2388 48),Z3653⟩,⟨(R Z593 u92 92),Z1554,(R u56 (R u36 Z2659 36) 56),Z3883⟩,⟨(R Z808 u112 112),(R Z1759 u100 100),(R u121 Z2940 121),Z3979⟩⟩,⟨⟨⟨Z284,Z4121,Z284,Z284⟩,Z1076,Z2203,Z3432⟩,⟨Z479,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2488,Z3716⟩,⟨Z652,Z1579,Z2753,Z3909⟩,⟨Z873,(R u101 Z1890 101),(R u62 (R u57 Z3112 57) 62),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,Z910,(R u37 (R u7 Z1971 7) 37),Z3240⟩,⟨⟨(R u7 Z337 7),Z4161,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1161 71),(R u101 Z2311 101),Z3545⟩,⟨Z519,(R (R Z1391 u92 92) u123 123),Z2573,Z3782⟩,⟨(R u71 Z742 71),(R (R Z1630 u30 30) u64 64),(R u56 Z2808 56),Z3941⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4066,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z997 84),(R u121 Z2096 121),Z3322⟩,⟨(R u65 Z421 65),(R Z1203 u20 20),(R u62 (R u48 Z2345 48) 62),Z3613⟩,⟨(R Z567 u28 28),(R u94 Z1532 94),Z2627,Z3833⟩,⟨Z775,Z1712,(R (R u56 Z2881 56) u64 64),Z3963⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4092,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1032,Z2161,Z3386⟩,⟨Z459,(R u57 Z1254 57),Z2408,Z3660⟩,⟨(R Z598 u92 92),Z1558,(R u84 Z2688 84),Z3895⟩,⟨(R u1 Z814 1),(R u36 Z1773 36),(R u121 Z2944 121),Z4002⟩⟩,⟨⟨⟨Z291,(R Z4127 u60 60),Z291,Z291⟩,(R u94 Z1104 94),(R Z2220 u123 123),Z3437⟩,⟨Z483,(R u94 Z1320 94),(R u121 Z2516 121),Z3722⟩,⟨(R u94 Z681 94),Z1585,(R u62 Z2758 62),Z3918⟩,⟨Z884,(R u101 Z1896 101),(R u121 Z3144 121),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4050,(R u1 Z36 1),(R u1 Z36 1)⟩,Z935,(R u101 (R u71 Z1997 71) 101),(R Z3259 u123 123)⟩,⟨(R u71 Z362 71),(R u71 Z1169 71),Z2325,Z3568⟩,⟨Z526,(R Z1468 u30 30),(R Z2589 u122 122),Z3789⟩,⟨(R u71 Z749 71),(R u94 Z1636 94),Z2817,Z3945⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4071,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1003 84),(R u121 Z2109 121),Z3333⟩,⟨(R u65 Z428 65),(R u84 Z1220 84),Z2362,Z3617⟩,⟨Z573,(R u94 Z1540 94),(R Z2642 u123 123),Z3854⟩,⟨Z785,(R u36 Z1727 36),(R u57 Z2923 57),Z3967⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4098 u60 60),(R u84 Z179 84),(R u84 Z179 84)⟩,Z1054,(R Z2168 u122 122),Z3397⟩,⟨Z467,(R u121 Z1271 121),(R Z2430 u112 112),Z3670⟩,⟨Z609,Z1563,(R u37 Z2710 37),Z3901⟩,⟨(R u65 Z840 65),(R u36 Z1821 36),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4007⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4134,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u94 Z1119 94),Z2253,Z3467⟩,⟨Z487,Z1358,(R u121 Z2529 121),Z3757⟩,⟨Z705,Z1592,(R u56 Z2766 56),Z3922⟩,⟨(R u84 Z894 84),(R u101 (R Z1904 u69 69) 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4035,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z902 84),(R u101 Z1933 101),Z3211⟩,⟨⟨(R u71 Z322 71),Z4142,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1137 7),(R (R Z2274 u100 100) u112 112),Z3496⟩,⟨Z497,Z1378,Z2554,Z3762⟩,⟨(R u7 Z722 7),Z1600,Z2772,Z3929⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4056,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z947 84),(R u57 Z2067 57),(R (R (R Z3311 u112 112) u120 120) u126 126)⟩,⟨Z386,Z1182,(R u62 Z2335 62),Z3577⟩,⟨Z540,(R u94 Z1475 94),Z2604,Z3826⟩,⟨(R u48 Z765 48),(R u37 (R u1 Z1672 1) 37),Z2850,Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4082,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u84 Z1017 84) u92 92),(R (R Z2141 u44 44) u58 58),Z3353⟩,⟨Z446,(R u57 Z1242 57),Z2382,Z3641⟩,⟨Z581,(R (R u94 Z1550 94) u126 126),(R u56 Z2648 56),Z3880⟩,⟨Z801,Z1756,(R u57 Z2928 57),Z3974⟩⟩,⟨⟨⟨Z264,Z4116,Z264,Z264⟩,(R Z1072 u69 69),(R (R Z2194 u44 44) u59 59),Z3425⟩,⟨Z476,(R u121 Z1280 121),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3712⟩,⟨Z632,Z1572,(R u101 Z2740 101),Z3906⟩,⟨Z859,(R (R (R u36 Z1844 36) u40 40) u44 44),(R u62 (R u57 Z3106 57) 62),(R Z4014 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z906 84),(R u101 Z1939 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z332 71),(R Z4155 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1148 7),(R u37 Z2291 37),Z3524⟩,⟨Z509,(R Z1388 u92 92),(R Z2566 u58 58),Z3776⟩,⟨(R u71 Z736 71),(R (R Z1627 u28 28) u30 30),(R (R Z2803 u120 120) u126 126),Z3937⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4062 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,Z958,(R u57 Z2080 57),Z3318⟩,⟨(R u1 Z398 1),Z1196,(R u48 Z2342 48),Z3596⟩,⟨Z547,(R u94 Z1528 94),(R Z2618 u59 59),Z3830⟩,⟨Z772,(R u101 (R u65 Z1698 65) 101),(R u56 Z2863 56),Z3959⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4087,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R u84 Z1022 84) u92 92),Z2152,Z3382⟩,⟨Z454,(R u57 Z1250 57),(R u48 Z2389 48),Z3654⟩,⟨(R Z595 u92 92),Z1555,Z2675,Z3884⟩,⟨(R Z809 u112 112),(R Z1760 u100 100),(R u121 Z2941 121),Z3999⟩⟩,⟨⟨⟨Z285,Z4122,Z285,Z285⟩,Z1080,Z2205,Z3433⟩,⟨Z480,(R (R Z1312 u28 28) u58 58),(R u57 Z2490 57),Z3718⟩,⟨Z659,Z1580,(R u56 Z2754 56),Z3910⟩,⟨Z881,(R u101 Z1891 101),(R u57 Z3118 57),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4045,(R u65 Z33 65),(R u65 Z33 65)⟩,Z915,(R u37 (R u7 Z1973 7) 37),Z3246⟩,⟨⟨(R u7 Z340 7),(R Z4166 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1163 71),(R u101 Z2313 101),Z3563⟩,⟨Z522,(R (R Z1392 u92 92) u123 123),Z2577,Z3784⟩,⟨(R u71 Z745 71),(R (R Z1631 u28 28) u64 64),(R u56 Z2811 56),Z3942⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4068,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z999 84),(R u121 Z2100 121),Z3327⟩,⟨(R u65 Z422 65),(R u84 Z1209 84),(R u62 Z2346 62),Z3614⟩,⟨(R (R Z569 u28 28) u44 44),(R u94 Z1534 94),Z2630,Z3835⟩,⟨(R u48 Z776 48),(R u36 Z1723 36),(R (R u56 (R Z2883 u40 40) 56) u64 64),Z3964⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4093,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1046 u5 5),(R Z2164 u122 122),Z3388⟩,⟨Z460,(R u121 Z1265 121),Z2420,Z3661⟩,⟨Z599,Z1559,(R (R Z2694 u100 100) u120 120),Z3896⟩,⟨(R u1 Z817 1),Z1791,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4003⟩⟩,⟨⟨⟨Z293,Z4130,Z293,Z293⟩,(R u94 Z1107 94),(R Z2221 u123 123),Z3439⟩,⟨Z484,(R u94 Z1331 94),(R u121 Z2519 121),Z3724⟩,⟨(R u94 Z694 94),Z1586,(R u62 Z2762 62),Z3919⟩,⟨(R Z887 u20 20),(R u101 Z1898 101),(R u121 Z3149 121),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4051,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z938 u20 20),(R u101 (R u71 Z1999 71) 101),(R Z3260 u123 123)⟩,⟨(R u71 Z363 71),(R u71 Z1171 71),Z2329,Z3569⟩,⟨Z529,(R Z1469 u30 30),(R Z2591 u122 122),Z3791⟩,⟨(R u71 Z751 71),Z1641,Z2824,Z3946⟩⟩,⟨⟨⟨Z87,Z4073,Z87,Z87⟩,(R u84 Z1006 84),Z2112,Z3335⟩,⟨(R u65 Z430 65),(R u84 Z1225 84),Z2373,Z3618⟩,⟨Z574,(R u94 Z1543 94),(R Z2644 u123 123),Z3861⟩,⟨Z790,(R u36 Z1728 36),(R u57 Z2924 57),Z3969⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4101,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1056,(R Z2169 u122 122),Z3412⟩,⟨Z469,(R u121 Z1274 121),(R Z2432 u112 112),Z3701⟩,⟨(R Z621 u5 5),Z1564,(R u37 Z2719 37),Z3902⟩,⟨(R u65 Z847 65),(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4008⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4135,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u94 Z1122 94),Z2259,Z3477⟩,⟨Z488,(R (R Z1363 u28 28) u59 59),(R u121 Z2532 121),Z3758⟩,⟨(R u7 Z713 7),Z1594,(R u62 (R u56 Z2767 56) 62),Z3923⟩,⟨Z895,(R u37 Z1912 37),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4036,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z903 84),(R u101 Z1936 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u71 Z327 71),(R Z4144 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1139 7),Z2276,Z3500⟩,⟨Z499,Z1379,(R Z2562 u58 58),Z3763⟩,⟨(R u7 Z723 7),Z1603,(R u62 Z2773 62),Z3930⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4057,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z948 84),(R u57 Z2070 57),(R (R (R Z3314 u112 112) u120 120) u126 126)⟩,⟨Z387,Z1184,(R u62 Z2339 62),Z3578⟩,⟨Z541,(R u94 Z1477 94),Z2613,Z3827⟩,⟨(R u48 Z768 48),(R u37 (R u1 Z1677 1) 37),(R Z2855 u120 120),Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4084,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R u84 Z1018 84) u92 92),(R Z2142 u58 58),Z3372⟩,⟨Z450,(R u57 Z1244 57),(R u48 Z2383 48),Z3645⟩,⟨Z585,(R (R u94 Z1551 94) u126 126),(R u36 Z2650 36),Z3881⟩,⟨(R Z806 u112 112),Z1757,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3975⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4117,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1073 u69 69),(R (R Z2195 u44 44) u59 59),Z3427⟩,⟨Z477,Z1288,(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3713⟩,⟨(R Z649 u69 69),Z1577,(R u101 Z2742 101),Z3907⟩,⟨Z864,(R u37 (R Z1888 u5 5) 37),(R u62 (R u57 Z3110 57) 62),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4041,(R u65 Z26 65),(R u65 Z26 65)⟩,Z907,(R u101 Z1941 101),(R Z3237 u59 59)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4157,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1149 7),(R u101 Z2304 101),Z3525⟩,⟨Z512,(R (R Z1389 u92 92) u123 123),(R Z2567 u58 58),Z3778⟩,⟨(R u71 Z739 71),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2806,Z3938⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4064,(R u65 Z65 65),(R u65 Z65 65)⟩,Z961,Z2086,Z3319⟩,⟨(R u65 Z415 65),(R u56 Z1197 56),(R u62 (R u48 Z2343 48) 62),Z3610⟩,⟨Z548,(R u94 Z1529 94),(R Z2619 u59 59),Z3831⟩,⟨(R u48 Z773 48),(R u101 (R u65 Z1703 65) 101),(R u56 Z2872 56),Z3961⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4088,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1025,Z2154,Z3384⟩,⟨Z456,(R u57 Z1251 57),(R u48 Z2392 48),Z3656⟩,⟨(R Z596 u92 92),Z1556,(R u84 Z2677 84),Z3885⟩,⟨(R Z810 u112 112),(R Z1761 u100 100),(R u121 Z2942 121),Z4000⟩⟩,⟨⟨⟨Z287,Z4123,Z287,Z287⟩,Z1082,(R Z2217 u123 123),Z3434⟩,⟨Z481,(R (R Z1313 u30 30) u58 58),(R u57 Z2499 57),Z3719⟩,⟨(R Z675 u30 30),Z1583,(R u62 (R u56 Z2755 56) 62),Z3913⟩,⟨Z882,(R u101 Z1892 101),(R u121 Z3142 121),Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4047 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z917,(R u37 (R u7 Z1974 7) 37),Z3247⟩,⟨(R u7 Z342 7),(R u71 Z1165 71),(R u101 Z2316 101),Z3564⟩,⟨Z523,(R Z1393 u123 123),Z2583,Z3786⟩,⟨(R u71 Z746 71),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 Z2813 56),Z3943⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4069,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1000 84),(R u121 Z2102 121),Z3328⟩,⟨(R u65 Z424 65),(R u84 Z1213 84),(R u62 Z2348 62),Z3615⟩,⟨(R (R Z571 u28 28) u44 44),(R u94 Z1537 94),Z2632,Z3840⟩,⟨(R u48 Z777 48),(R u36 Z1724 36),(R (R u56 (R Z2884 u40 40) 56) u64 64),Z3965⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4094,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1050,(R Z2166 u122 122),Z3390⟩,⟨Z462,(R u121 Z1268 121),Z2424,Z3663⟩,⟨Z602,Z1560,Z2700,Z3897⟩,⟨(R u1 Z830 1),(R Z1813 u100 100),Z3095,Z4004⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4131,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u94 Z1110 94),(R Z2222 u123 123),Z3449⟩,⟨Z485,(R (R Z1338 u92 92) u122 122),(R u121 Z2523 121),Z3752⟩,⟨(R u94 Z698 94),Z1590,(R u62 (R u56 Z2764 56) 62),Z3920⟩,⟨(R u84 Z891 84),(R u101 Z1899 101),(R u121 Z3150 121),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4052,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z940 u20 20),(R u101 (R u71 Z2000 71) 101),(R Z3262 u123 123)⟩,⟨(R u71 Z365 71),(R u71 Z1172 71),(R u48 Z2330 48),Z3570⟩,⟨Z531,(R Z1470 u30 30),(R Z2592 u122 122),Z3792⟩,⟨Z758,Z1642,Z2832,Z3947⟩⟩,⟨⟨⟨Z88,Z4074,Z88,Z88⟩,(R u84 Z1009 84),Z2117,Z3337⟩,⟨Z436,(R Z1232 u120 120),(R (R Z2378 u112 112) u126 126),Z3619⟩,⟨Z576,(R u94 Z1547 94),(R Z2645 u123 123),Z3866⟩,⟨Z795,Z1732,(R u57 Z2925 57),Z3970⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4102,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1058,Z2170,Z3413⟩,⟨Z470,(R u121 Z1276 121),(R u48 Z2439 48),Z3707⟩,⟨Z626,Z1565,(R u101 Z2729 101),Z3903⟩,⟨(R u65 Z849 65),(R (R u36 Z1841 36) u40 40),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4009⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4137 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1125,Z2265,Z3488⟩,⟨Z491,(R (R Z1364 u28 28) u59 59),Z2537,Z3759⟩,⟨(R u7 Z716 7),Z1595,(R u62 (R u56 Z2768 56) 62),Z3924⟩,⟨Z897,(R u37 Z1913 37),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),(R Z4031 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487187 ok2487187)
