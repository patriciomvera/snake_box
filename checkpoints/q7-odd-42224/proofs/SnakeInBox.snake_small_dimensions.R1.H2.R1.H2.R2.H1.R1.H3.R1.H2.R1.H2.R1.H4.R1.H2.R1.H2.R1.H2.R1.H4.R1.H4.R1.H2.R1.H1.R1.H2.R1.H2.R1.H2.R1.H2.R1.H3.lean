import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3424627) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528357437477) (lf 1794253) (lf 59930162339885)) (node (node (lf 112711552966797) (lf 10201194520) (lf 112711552966797) (lf 112711552966797)) (lf 130304007577771) (lf 51132995510293) (lf 2105561)) (node (node (lf 954848893111279748) (lf 131953878499386) (lf 954848893111279748) (lf 954848893111279748)) (lf 4228177943) (lf 105181121531399715726917660) (lf 3482023)) (node (node (lf 4228128799) (lf 131956428636256) (lf 4228128799) (lf 4228128799)) (lf 869299194036617376) (lf 57731139018789) (lf 3408201))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (lf 1026913085091496068) (lf 14832771277) (lf 130307497500845)) (node (node (lf 1187857) (lf 10469629980) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 1540282755513466950) (lf 2072701)) (node (node (lf 10330573015638421454868) (lf 13423370312) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 104466155389082) (lf 139103053717661) (lf 3375385)) (node (lf 14966841503) (lf 55531042054213) (lf 57731273252903) (lf 3473749))) (node (node (node (lf 319495) (lf 12885426183) (lf 319495) (lf 319495)) (lf 22542605918217) (lf 1827023) (lf 69826438291503)) (node (node (lf 14027202705) (lf 13892911144) (lf 14027202705) (lf 14027202705)) (lf 62126769446959) (lf 123709622493385) (lf 14093889002893577273406)) (node (node (lf 7969822186296669536392) (lf 1597566) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1024029) (lf 123160269275294) (lf 3195179)) (node (lf 87045020344130017658339344) (lf 125908377182341) (lf 62129454227497) (lf 3408225))) (node (node (node (lf 79791760605864921497911300) (lf 835591) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034107016) (lf 123709085524113) (lf 111225898279994892218925104)) (node (node (lf 46730922074117) (lf 123156845821996) (lf 46730922074117) (lf 46730922074117)) (lf 132503030849705) (lf 14832853147) (lf 141304224686273)) (node (node (lf 88521223397525) (lf 835663) (lf 88521223397525) (lf 88521223397525)) (lf 106115691405471) (lf 123710025212065) (lf 3522871)) (node (lf 8264866511433774596240) (lf 99135754527527676485877768) (lf 109412288176133265261609002) (lf 3506535)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (lf 6778363941) (lf 1794243) (lf 132507057873069)) (node (node (lf 385055) (lf 125354526933016) (lf 385055) (lf 385055)) (lf 130303739076749) (lf 12544200349672429617172) (lf 1777849)) (node (node (lf 204823) (lf 13087801408) (lf 204823) (lf 204823)) (lf 170428463366166) (lf 123709890977949) (lf 3178761)) (node (node (lf 6375596055) (lf 131956697071716) (lf 6375596055) (lf 6375596055)) (lf 9445602264933327044768) (lf 13134550210374361710628) (lf 3539273))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (lf 25841275035683) (lf 15906480325) (lf 8855504637150434525356)) (node (node (lf 3288604689) (lf 125354795368476) (lf 3288604689) (lf 3288604689)) (lf 16040468655) (lf 1540282755110715414) (lf 14020102025499227553884)) (node (node (lf 88520954929289) (lf 14228676692) (lf 88520954929289) (lf 88520954929289)) (lf 4362559517) (lf 1826911) (lf 3490073)) (node (lf 53328528793629) (lf 55530505150469) (lf 13208364209916567371846) (lf 3408215))) (node (node (node (lf 1368199) (lf 1597575) (lf 1368199) (lf 1368199)) (lf 10920940892388331929636) (lf 62127843418185) (lf 131407344681134)) (node (node (lf 10109185061857406386195) (lf 11275124776) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 62125695672337) (lf 119311307448473) (lf 70927023841393)) (node (node (lf 87421711769747) (lf 123158724870216) (lf 87421711769747) (lf 87421711769747)) (lf 4362592315) (lf 53332690051105) (lf 3309873)) (node (lf 123705863954589) (lf 8412670170696942895236) (lf 132506789388489) (lf 3514795))) (node (node (node (lf 92919001391241) (lf 16912449543) (lf 92919001391241) (lf 92919001391241)) (lf 102815948431523) (lf 8855378520966094717072) (lf 141303419117745)) (node (node (lf 83418980732527781374738436) (lf 138550008840236) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030833321) (lf 53332555817045) (lf 17248821441)) (node (node (lf 121506572230805) (lf 16912449615) (lf 121506572230805) (lf 121506572230805)) (lf 4362592305) (lf 9445746397716005191888) (lf 3375425)) (node (lf 2617548835) (lf 119310502109321) (lf 1941613) (lf 3195245)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (lf 125905424130211) (lf 5436448837) (lf 139104396091621)) (node (node (lf 1433745) (lf 10201579544) (lf 1433745) (lf 1433745)) (lf 1062944631225090188) (lf 990910679573102740) (lf 15638143161)) (node (node (lf 83573018345606) (lf 116561118134336) (lf 83573018345606) (lf 83573018345606)) (lf 12416524441) (lf 123709890928845) (lf 3162383)) (node (node (lf 10805829783) (lf 16912449638) (lf 10805829783) (lf 10805829783)) (lf 581699) (lf 130307497435301) (lf 3260747))) (node (node (node (lf 13221601413) (lf 10469212167) (lf 13221601413) (lf 13221601413)) (lf 6912548903) (lf 8707854109071898083468) (lf 1957999)) (node (node (lf 10805715085) (lf 10470015004) (lf 10805715085) (lf 10805715085)) (lf 12819226791) (lf 5973385241) (lf 140754468831452)) (node (node (lf 119307817394325) (lf 15302418532) (lf 119307817394325) (lf 119307817394325)) (lf 8389091373) (lf 6510338079) (lf 3178789)) (node (lf 35736342732825) (lf 117111747322053) (lf 1908841) (lf 3539287))) (node (node (node (lf 22541666164741) (lf 1105999) (lf 22541666164741) (lf 22541666164741)) (lf 101716168319113) (lf 62127843385361) (lf 70926084202545)) (node (node (lf 84672462880915) (lf 102266124582956) (lf 84672462880915) (lf 84672462880915)) (lf 62126769446929) (lf 15101272217) (lf 70927023743041)) (node (node (lf 120409073868947) (lf 138551887888456) (lf 120409073868947) (lf 120409073868947)) (lf 69823350956079) (lf 53332555800657) (lf 3473717)) (node (lf 106113677893785) (lf 98531217785703672605851654) (lf 128108474212521) (lf 3424613))) (node (node (node (lf 6198790635083801870468) (lf 85772107743256) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167055019) (lf 5704933395) (lf 9445818464107209818288)) (node (node (lf 86321931657349) (lf 13087752250) (lf 86321931657349) (lf 86321931657349)) (lf 106114751733905) (lf 68725987057749) (lf 3187075)) (node (node (lf 720662262378037388) (lf 123159530176596) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115691389105) (lf 9445746396616225063072) (lf 3506497)) (node (lf 11476983971) (lf 7969930299079227113608) (lf 59930565189677) (lf 3408241)))) (node (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (lf 125905424130181) (lf 7315497029) (lf 139104396091565)) (node (node (lf 1433759) (lf 105563585773596) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 990910679573102740) (lf 8389615675)) (node (node (lf 18143619768341) (lf 131954281152576) (lf 18143619768341) (lf 18143619768341)) (lf 105015911211163) (lf 123709890863261) (lf 3293455)) (node (node (lf 12819095707) (lf 16912466044) (lf 12819095707) (lf 12819095707)) (lf 1630403) (lf 129757741613220) (lf 3342673))) (node (node (node (lf 7231862348606289805445) (lf 11543085063) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96218610196643) (lf 778319) (lf 62129856897071)) (node (node (lf 11879456905) (lf 11274838056) (lf 11879456905) (lf 11879456905)) (lf 1450033) (lf 53332287332425) (lf 69827243663455)) (node (node (lf 119309428072601) (lf 16107724912) (lf 119309428072601) (lf 119309428072601)) (lf 4362444829) (lf 8523603999) (lf 3424553)) (node (lf 35736342700049) (lf 125907571875973) (lf 62129454243913) (lf 3277149))) (node (node (node (lf 40133852274697) (lf 15033171975) (lf 40133852274697) (lf 40133852274697)) (lf 8560118009301034123428) (lf 132505178579145) (lf 111225898279995991999184976)) (node (node (lf 5704425491) (lf 109962706092076) (lf 5704425491) (lf 5704425491)) (lf 97318524526761) (lf 6376104027) (lf 70926084087873)) (node (node (lf 2214830107) (lf 15033172047) (lf 2214830107) (lf 2214830107)) (lf 8523341871) (lf 106390194929471084095537184) (lf 3408183)) (node (lf 123708011454621) (lf 40136939708425) (lf 15638012073) (lf 3359079))) (node (node (node (lf 95117487743109) (lf 105563317338136) (lf 95117487743109) (lf 95117487743109)) (lf 3288703019) (lf 51132995625029) (lf 1007699)) (node (node (lf 702645114753925252) (lf 116560715481146) (lf 702645114753925252) (lf 702645114753925252)) (lf 8855234388183685070992) (lf 68725987057693) (lf 3285391)) (node (node (lf 990878240020267148) (lf 138552693194836) (lf 990878240020267148) (lf 990878240020267148)) (lf 106115288670369) (lf 7181492323) (lf 3195205)) (node (lf 55528088969251) (lf 8560262142083443753096) (lf 68727060930637) (lf 3506545))))) (node (node (node (node (node (lf 1106053) (lf 3473779) (lf 1106053) (lf 1106053)) (lf 2751766533) (lf 1925325) (lf 110016824881924623630434348)) (node (node (lf 918820095555379332) (lf 13892780056) (lf 918820095555379332) (lf 918820095555379332)) (lf 130303739125925) (lf 12544200349672429731908) (lf 2105529)) (node (node (lf 1237015) (lf 138550948364346) (lf 1237015) (lf 1237015)) (lf 20804255782) (lf 105181121517887267174711324) (lf 3514795)) (node (node (lf 6375612447) (lf 138553498501216) (lf 6375612447) (lf 6375612447)) (lf 1153027620231119024) (lf 59930162274341) (lf 3424585))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (lf 1026915284114751620) (lf 15906513101) (lf 139104127393965)) (node (node (lf 2214731785) (lf 13892812828) (lf 2214731785) (lf 2214731785)) (lf 11879702699) (lf 1540282755513466902) (lf 8389615725)) (node (node (lf 10330573011789929414664) (lf 1695811) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12550750362) (lf 139103053652125) (lf 3408153)) (node (lf 8191210140627843104918) (lf 46734143692805) (lf 61029808365639) (lf 3490133))) (node (node (node (lf 581639) (lf 12886007872) (lf 581639) (lf 581639)) (lf 26940786663433) (lf 1958095) (lf 110620845065368920025317422)) (node (node (lf 7674638256168252833928) (lf 116559507521576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 15101272277) (lf 14093889002892771967038)) (node (node (lf 7969822190145161576584) (lf 13422420040) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8388976669) (lf 122610177917086) (lf 3244331)) (node (lf 87046201075363972919820304) (lf 8412670172896167502018) (lf 57731139051561) (lf 3440993))) (node (node (node (lf 92919001325701) (lf 1106022) (lf 92919001325701) (lf 92919001325701)) (lf 1400875) (lf 132505178546321) (lf 132507192107217)) (node (node (lf 5704458261) (lf 125355869110316) (lf 5704458261) (lf 5704458261)) (lf 132504104607919) (lf 14967070875) (lf 141304224555201)) (node (node (lf 88521223397517) (lf 1695846) (lf 88521223397517) (lf 88521223397517)) (lf 105565935485086) (lf 141302345490641) (lf 3195197)) (node (lf 8265006124671624773776) (lf 99135754527527676485861384) (lf 16040960235) (lf 3539303)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (lf 6778298373) (lf 1925315) (lf 139104127639781)) (node (node (lf 9961593105864873607174) (lf 10201382936) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 792728653582860428) (lf 121510599237829) (lf 17248887001)) (node (node (lf 2080563219) (lf 109964048269376) (lf 2080563219) (lf 2080563219)) (lf 106115288604825) (lf 139103053766869) (lf 3211529)) (node (node (lf 6375858207) (lf 138553766936676) (lf 6375858207) (lf 6375858207)) (lf 1153027619828400288) (lf 13134568224772871192612) (lf 3162443))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (lf 2751782947) (lf 13758931085) (lf 9298240007368015970476)) (node (node (lf 5436088337) (lf 10469818396) (lf 5436088337) (lf 5436088337)) (lf 11745452199) (lf 1777753) (lf 140754468831452)) (node (node (lf 119307817394327) (lf 15033172035) (lf 119307817394327) (lf 119307817394327)) (lf 483373) (lf 6510338139) (lf 3522841)) (node (lf 35736342749209) (lf 55531042021381) (lf 13208364209916567371814) (lf 3424599))) (node (node (node (lf 1630343) (lf 13422362631) (lf 1630343) (lf 1630343)) (lf 10920940888539839889416) (lf 62128917192781) (lf 1974385)) (node (node (lf 10134659219) (lf 131952670539816) (lf 10134659219) (lf 10134659219)) (lf 35737416572945) (lf 14564368537) (lf 70927023841377)) (node (node (lf 102815008792731) (lf 125357748158536) (lf 102815008792731) (lf 102815008792731)) (lf 69823350956091) (lf 53332690018385) (lf 3375413)) (node (lf 106113677910169) (lf 8412670172895966150788) (lf 132506789388457) (lf 3539297))) (node (node (node (lf 110511187435657) (lf 16912539772) (lf 110511187435657) (lf 110511187435657)) (lf 129204227498147) (lf 8855446076609906966672) (lf 9445818464107210014928)) (node (node (lf 86321931657363) (lf 11543756844) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766673) (lf 68725987057755) (lf 141303419248833)) (node (node (lf 121506572230797) (lf 16913129596) (lf 121506572230797) (lf 121506572230797)) (lf 4362592289) (lf 9445746397716005191840) (lf 3408193)) (node (lf 6644097059) (lf 119311039013001) (lf 62129722712165) (lf 3285391)))) (node (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (lf 125905692565667) (lf 6241787981) (lf 132507057823949)) (node (node (lf 1695889) (lf 92369446043676) (lf 1695889) (lf 1695889)) (lf 1062946280693858444) (lf 120960776315028) (lf 140753059381432)) (node (node (lf 86871620378758) (lf 123158187999296) (lf 86871620378758) (lf 86871620378758)) (lf 105565532782744) (lf 139103322218709) (lf 3211535)) (node (node (lf 12819112095) (lf 1032294) (lf 12819112095) (lf 12819112095)) (lf 680003) (lf 129757943210180) (lf 3342667))) (node (node (node (lf 11074183301) (lf 10470088732) (lf 11074183301) (lf 11074183301)) (lf 6912532515) (lf 1695823) (lf 62129856929895)) (node (node (lf 11879456909) (lf 94569274638376) (lf 11879456909) (lf 11879456909)) (lf 16040452263) (lf 6510288969) (lf 16980476124)) (node (node (lf 101715094446217) (lf 835651) (lf 101715094446217) (lf 101715094446217)) (lf 532525) (lf 69825498701855) (lf 3309863)) (node (lf 53328528777241) (lf 125907840344261) (lf 62129454243941) (lf 3359067))) (node (node (node (lf 40133852209157) (lf 1695879) (lf 40133852209157) (lf 40133852209157)) (lf 101716705222793) (lf 62128917192721) (lf 62129856716849)) (node (node (lf 1220629) (lf 105564659515436) (lf 1220629) (lf 1220629)) (lf 91880723694654925561987088) (lf 14564270233) (lf 70927023611969)) (node (node (lf 981871590655615122) (lf 13422805064) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228341807) (lf 53332555735073) (lf 3506485)) (node (lf 123705863938201) (lf 113263053914246) (lf 16175145161) (lf 3457381))) (node (node (node (lf 7379382255801213173892) (lf 92369177608216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167022243) (lf 745555) (lf 9445818464106941382832)) (node (node (lf 117108525703317) (lf 109963645616186) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607913) (lf 53332555767837) (lf 3195139)) (node (node (lf 8117288054694580748428) (lf 125358553464916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 141300197744825) (lf 6913040483) (lf 3522881)) (node (lf 93469629776035) (lf 8560226109437932765320) (lf 68727060930661) (lf 3441009)))) (node (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (lf 125905692565637) (lf 7315628109) (lf 132507057627309)) (node (node (lf 1695903) (lf 10469531676) (lf 1695903) (lf 1695903)) (lf 4228243499) (lf 5973270551) (lf 8523833451)) (node (node (lf 13745439023113) (lf 138551351017536) (lf 13745439023113) (lf 13745439023113)) (lf 104466155389082) (lf 139103322218653) (lf 3326223)) (node (lf 14966579355) (lf 1613893) (lf 1062977070777794724) (lf 3375445))) (node (node (node (lf 1105927) (lf 11543830572) (lf 1105927) (lf 1105927)) (lf 92370185240710) (lf 909391) (lf 69826572574767)) (node (node (lf 14026940553) (lf 13087604776) (lf 14026940553) (lf 14026940553)) (lf 26941189365801) (lf 53332287332377) (lf 69827243663423)) (node (node (lf 6789122479188201341064) (lf 16912449603) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8389140525) (lf 105785658228184424664121374) (lf 3457321)) (node (lf 53328528744465) (lf 125908377247941) (lf 62129454243881) (lf 3211615))) (node (node (node (lf 40134926016521) (lf 15033491552) (lf 40134926016521) (lf 40134926016521)) (lf 8560081976655523119240) (lf 132506252353741) (lf 111225898279995991999184944)) (node (node (lf 1946361877) (lf 11543371820) (lf 1946361877) (lf 1946361877)) (lf 106114751783085) (lf 6241869851) (lf 17249050865)) (node (node (lf 2214830101) (lf 15034081376) (lf 2214830101) (lf 2214830101)) (lf 8523341855) (lf 106390194929471084095471648) (lf 3424567)) (node (lf 106113677861009) (lf 44535120437257) (lf 1080992018976014504) (lf 3408231))) (node (node (node (lf 95118293082253) (lf 10201096216) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 51132995624981) (lf 811091)) (node (node (lf 954848893111279762) (lf 123157785346106) (lf 954848893111279762) (lf 954848893111279762)) (lf 8855301943827497320592) (lf 68725718556749) (lf 3326211)) (node (node (lf 990879889489035404) (lf 14228111444) (lf 990879889489035404) (lf 990879889489035404)) (lf 141300197695665) (lf 6913024035) (lf 3227973)) (node (lf 6778298403) (lf 12175328519692063703106) (lf 68727060930605) (lf 3539313))))) (node (node (node (node (node (lf 1204357) (lf 3506547) (lf 1204357) (lf 1204357)) (lf 6778331173) (lf 1794255) (lf 132507057873125)) (node (node (lf 918828891648401540) (lf 116558433779736) (lf 918828891648401540) (lf 918828891648401540)) (lf 130303739125901) (lf 12544200349672429731860) (lf 1908953)) (node (node (lf 1677910035) (lf 12483280954) (lf 1677910035) (lf 1677910035)) (lf 20804255766) (lf 123709890978005) (lf 3547567)) (node (node (lf 2080595991) (lf 15033417824) (lf 2080595991) (lf 2080595991)) (lf 1153027620231119008) (lf 13134568226422340206660) (lf 3457353))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (lf 1026915284316102788) (lf 14027432077) (lf 9298240007368016167116)) (node (node (lf 3288473609) (lf 116558702215196) (lf 3288473609) (lf 3288473609)) (lf 11879702695) (lf 1540279456575832086) (lf 8389615709)) (node (node (lf 10330573015638421454856) (lf 1695939) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 532539) (lf 9298167940976811344076) (lf 3424537)) (node (lf 1318945) (lf 55530236715013) (lf 56631493189671) (lf 3539285))) (node (node (node (lf 1122439) (lf 1597447) (lf 1122439) (lf 1122439)) (lf 26940786647049) (lf 1712209) (lf 131957436268750)) (node (node (lf 1204243) (lf 123156577386536) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 123709622493337) (lf 14093884496544365527102)) (node (node (lf 7969822190145161560200) (lf 13893173320) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11658900736126495326236) (lf 1843297) (lf 3178801)) (node (lf 88521357631641) (lf 7822338331541218279556) (lf 62129453998121) (lf 3473761))) (node (node (node (lf 110511187370117) (lf 16107044871) (lf 110511187370117) (lf 110511187370117)) (lf 10994520702001000833058) (lf 132506252353681) (lf 141303419347153)) (node (node (lf 5704491029) (lf 11543560236) (lf 5704491029) (lf 5704491029)) (lf 106114751766697) (lf 122060556427418) (lf 17248952545)) (node (node (lf 121506840682651) (lf 16107044943) (lf 121506840682651) (lf 121506840682651)) (lf 105015844126878) (lf 141302345474257) (lf 3277119)) (node (lf 8265006124671624741008) (lf 128107132035269) (lf 15906726059) (lf 3359083)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 88255274378863047984037892) (lf 1925339) (lf 130307900350637)) (node (node (lf 1187975) (lf 131951596797976) (lf 1187975) (lf 1187975)) (lf 1062946280693907620) (lf 121510330671253) (lf 17248886969)) (node (node (lf 188435) (lf 12885549120) (lf 188435) (lf 188435)) (lf 12953526441) (lf 121510733455517) (lf 3227913)) (node (node (lf 86441664369572614550798358) (lf 15301853284) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1597507) (lf 13134568226422339960868) (lf 3195211))) (node (node (node (lf 10000375941) (lf 10200743943) (lf 10000375941) (lf 10000375941)) (lf 3154452519) (lf 15906611405) (lf 9298226494919463764140)) (node (node (lf 5436219409) (lf 131951865233436) (lf 5436219409) (lf 5436219409)) (lf 12819226795) (lf 6510288981) (lf 17181941996)) (node (node (lf 101715094462601) (lf 15033983072) (lf 101715094462601) (lf 101715094462601)) (lf 483357) (lf 69825498701915) (lf 3522847)) (node (lf 53328528793625) (lf 97926090784102505085681668) (lf 13208337187768711561254) (lf 3473751))) (node (node (node (lf 1122313) (lf 13422878792) (lf 1122313) (lf 1122313)) (lf 10920940892388331929608) (lf 62128917192777) (lf 62129856946257)) (node (node (lf 10403094675) (lf 138549740404776) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 15101272265) (lf 70927023841345)) (node (node (lf 102814874558611) (lf 13422608456) (lf 102814874558611) (lf 102814874558611)) (lf 4362592287) (lf 53332690018337) (lf 3391797)) (node (lf 123708011454623) (lf 1630279) (lf 15638241481) (lf 3375461))) (node (node (node (lf 110512261177481) (lf 1032199) (lf 110512261177481) (lf 110512261177481)) (lf 129205167038635) (lf 696403) (lf 9445818464107210014896)) (node (node (lf 117108257235091) (lf 105565599039546) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607917) (lf 53332555816989) (lf 1157563658807279808)) (node (node (lf 88521223348365) (lf 1032271) (lf 88521223348365) (lf 88521223348365)) (lf 4362477601) (lf 9445746397716005126304) (lf 3440961)) (node (lf 11208532131) (lf 128107132035209) (lf 68727060930667) (lf 3309935)))) (node (node (node (node (lf 873787397950718084) (lf 3416479) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552453) (lf 7315529805) (lf 132507057823917)) (node (node (lf 1302663) (lf 94568469331996) (lf 1302663) (lf 1302663)) (lf 3288719399) (lf 118761551593620) (lf 8523849851)) (node (node (lf 86871553228934) (lf 125357211287616) (lf 86871553228934) (lf 86871553228934)) (lf 1531963) (lf 123709890928797) (lf 3244303)) (node (node (lf 14966595743) (lf 138554572243056) (lf 14966595743) (lf 14966595743)) (lf 811075) (lf 129757943210148) (lf 3391821))) (node (node (node (lf 13221666949) (lf 11274616839) (lf 13221666949) (lf 13221666949)) (lf 6912598055) (lf 663631) (lf 69826572574827)) (node (node (lf 14026940557) (lf 102265856147496) (lf 14026940557) (lf 14026940557)) (lf 16040583343) (lf 6510288921) (lf 70927023825007)) (node (node (lf 101715631349897) (lf 1597542) (lf 101715631349897) (lf 101715631349897)) (lf 532509) (lf 8523604059) (lf 3375401)) (node (lf 53328528777233) (lf 125908377215173) (lf 57731273498697) (lf 3391835))) (node (node (node (lf 40134925950981) (lf 14227767303) (lf 40134925950981) (lf 40134925950981)) (lf 128104984289417) (lf 101553310987325458780586000) (lf 62129722499121)) (node (node (lf 1677893651) (lf 11543273516) (lf 1677893651) (lf 1677893651)) (lf 91882494582086001678942224) (lf 1008925627771322520) (lf 70926889525345)) (node (node (lf 981886983952621714) (lf 14227767375) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228341791) (lf 53332287299617) (lf 3522869)) (node (lf 106113677893777) (lf 1646665) (lf 16175145129) (lf 3506533))) (node (node (node (lf 7379454313395251101828) (lf 94568200896536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053937981860438178) (lf 679955) (lf 9445818463007429755056)) (node (node (lf 117108257235077) (lf 12482895930) (lf 117108257235077) (lf 117108257235077)) (lf 132503030800529) (lf 68725987057741) (lf 3227907)) (node (node (lf 990879889489084564) (lf 14227914836) (lf 990879889489084564) (lf 990879889489084564)) (lf 141300197744817) (lf 7181475939) (lf 3547567)) (node (lf 1351717) (lf 8560262138234951729288) (lf 62129722662989) (lf 3457393)))) (node (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (lf 774711505958748292) (lf 100344827939109294114897932) (lf 139104127590605)) (node (node (lf 1695919) (lf 13087506460) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 5570617367) (lf 8523833435)) (node (node (lf 18143619751945) (lf 12885934144) (lf 18143619751945) (lf 18143619751945)) (lf 12752216234) (lf 139103053717709) (lf 3490067)) (node (lf 12819095703) (lf 46734412161093) (lf 61029942616135) (lf 3391829))) (node (node (node (lf 73735) (lf 12482723847) (lf 73735) (lf 73735)) (lf 95668720124038) (lf 1712335) (lf 69826438324327)) (node (node (lf 11879587985) (lf 109962437656616) (lf 11879587985) (lf 11879587985)) (lf 62125695688749) (lf 48933972287513) (lf 14093889002893577404510)) (node (node (lf 7969714099905612644488) (lf 16913031292) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 368669) (lf 123710025195679) (lf 3506473)) (node (lf 53330676293657) (lf 117111747289221) (lf 57731273269289) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 15301640199) (lf 40134926082057) (lf 40134926082057)) (lf 8560118005452542083208) (lf 132505178579089) (lf 111225344864161882050265136)) (node (node (lf 46731190542357) (lf 13892943916) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849709) (lf 104576584825608357357961242) (lf 17249050849)) (node (node (lf 6241394717) (lf 15301640271) (lf 6241394717) (lf 6241394717)) (lf 96114251527134608856825886) (lf 106390194929471083827036192) (lf 3473719)) (node (lf 123708011454617) (lf 99135754527527676485877828) (lf 1925227) (lf 3424615))) (node (node (node (lf 95118293049477) (lf 13087473688) (lf 95118293049477) (lf 95118293049477)) (lf 97318390292645) (lf 46734814781461) (lf 203417839222866)) (node (node (lf 954846693886673028) (lf 125356808634426) (lf 954846693886673028) (lf 954846693886673028)) (lf 303125) (lf 68725718556701) (lf 3350935)) (node (node (lf 1302559) (lf 125359358771296) (lf 1302559) (lf 1302559)) (lf 141300197695649) (lf 1876069) (lf 3342663)) (node (lf 3020234789) (lf 1695949) (lf 68726792429645) (lf 3359091))))) (node (node (node (node (node (lf 1335429) (lf 3539315) (lf 1335429) (lf 1335429)) (lf 55528088969221) (lf 1925327) (lf 139104396091627)) (node (node (lf 385031) (lf 123155503644696) (lf 385031) (lf 385031)) (lf 130304007577765) (lf 12544182333624451366932) (lf 1908921)) (node (node (lf 2080579607) (lf 12885450816) (lf 2080579607) (lf 2080579607)) (lf 20804059158) (lf 139103322218715) (lf 3383707)) (node (node (lf 4228112407) (lf 15301656676) (lf 4228112407) (lf 4228112407)) (lf 1153027620231053472) (lf 13134568226422340206628) (lf 3490121))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 14832738501) (lf 9298240007368016167084)) (node (node (lf 5435957257) (lf 123155772080156) (lf 5435957257) (lf 5435957257)) (lf 12819243183) (lf 1540282755513368598) (lf 8389501021)) (node (node (lf 10330573015638421438472) (lf 14227767363) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 4362559533) (lf 8265136760400524181660) (lf 3473689)) (node (lf 18144022470681) (lf 55531042086981) (lf 61029808136231) (lf 3359063))) (node (node (node (lf 1237127) (lf 1105987) (lf 1237127) (lf 1237127)) (lf 10920688686960707141640) (lf 53331750395977) (lf 131957436039342)) (node (node (lf 1543675923) (lf 125355600674856) (lf 1543675923) (lf 1543675923)) (lf 62126769446957) (lf 14564368585) (lf 2105473)) (node (node (lf 1269787) (lf 116561655005256) (lf 1269787) (lf 1269787)) (lf 1564735) (lf 53332690051153) (lf 3211569)) (node (lf 106113677910173) (lf 8412634141899923931268) (lf 16175145189) (lf 3490145))) (node (node (node (lf 110512261111941) (lf 16107233392) (lf 110512261111941) (lf 110512261111941)) (lf 102816082665643) (lf 8265082710607389065360) (lf 132506789224625)) (node (node (lf 5704425477) (lf 131952938975276) (lf 5704425477) (lf 5704425477)) (lf 97318390276241) (lf 1810525) (lf 17248952513)) (node (node (lf 86322065875085) (lf 16107823216) (lf 86322065875085) (lf 86322065875085)) (lf 1581121) (lf 141302345375905) (lf 3350935)) (node (lf 1335331) (lf 114912455598217) (lf 130857723322538) (lf 3391851)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 95119098552483) (lf 1053962173398220994) (lf 139104127639725)) (node (node (lf 1302673) (lf 138548666662936) (lf 1302673) (lf 1302673)) (lf 1062946280693907596) (lf 120960776315076) (lf 17248755897)) (node (node (lf 253975) (lf 13893107776) (lf 253975) (lf 253975)) (lf 12953526425) (lf 139103053766813) (lf 3326217)) (node (node (lf 10805829787) (lf 16107044966) (lf 10805829787) (lf 10805829787)) (lf 565315) (lf 130307766132933) (lf 3244363))) (node (node (node (lf 11074117765) (lf 10201653272) (lf 11074117765) (lf 11074117765)) (lf 56628003282983) (lf 14832738445) (lf 9298240007367613317292)) (node (node (lf 9731940489) (lf 138548935098396) (lf 9731940489) (lf 9731940489)) (lf 16040452267) (lf 5973385289) (lf 17181941980)) (node (node (lf 88520954912905) (lf 15301640259) (lf 88520954912905) (lf 88520954912905)) (lf 1024059) (lf 8523620447) (lf 3178785)) (node (lf 53330676293663) (lf 97926681079912863791333380) (lf 13208364209916567142438) (lf 3490135))) (node (node (node (lf 22541129293829) (lf 1695751) (lf 22541129293829) (lf 22541129293829)) (lf 10920940892388331913224) (lf 53331750363153) (lf 62129856946225)) (node (node (lf 10403111059) (lf 11275321384) (lf 10403111059) (lf 10403111059)) (lf 62125695639569) (lf 123709622395033) (lf 70927023743073)) (node (node (lf 120409073885339) (lf 131954818023496) (lf 120409073885339) (lf 120409073885339)) (lf 8523358271) (lf 53332689952801) (lf 3424565)) (node (lf 88521223381137) (lf 6912811079) (lf 15638241449) (lf 3391845))) (node (node (node (lf 110512261243017) (lf 1106046) (lf 110512261243017) (lf 110512261243017)) (lf 102816082649251) (lf 6107603027) (lf 8892402629997261095088)) (node (node (lf 117108525670547) (lf 12482797626) (lf 117108525670547) (lf 117108525670547)) (lf 132503030833297) (lf 53332555767885) (lf 3162371)) (node (node (lf 121506840682637) (lf 1695870) (lf 121506840682637) (lf 121506840682637)) (lf 11806492703664705503264) (lf 9445746397715736690848) (lf 3473729)) (node (lf 11476967587) (lf 8560262142083443769540) (lf 68726792478821) (lf 3375473)))) (node (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 6241755205) (lf 139104396091597)) (node (node (lf 1433735) (lf 102265050841116) (lf 1433735) (lf 1433735)) (lf 4228259887) (lf 120960574849172) (lf 8389615707)) (node (node (lf 1253401) (lf 12885737536) (lf 1253401) (lf 1253401)) (lf 8254906427) (lf 139103322218701) (lf 3260687)) (node (node (lf 10671579287) (lf 16107159664) (lf 10671579287) (lf 10671579287)) (lf 1614019) (lf 127558718357668) (lf 3178833))) (node (node (node (lf 13221798021) (lf 11275395112) (lf 13221798021) (lf 13221798021)) (lf 88859811084653856798556166) (lf 647239) (lf 69826572574823)) (node (node (lf 10805715081) (lf 105564391079976) (lf 10805715081) (lf 10805715081)) (lf 8781505959783715651750) (lf 5973286937) (lf 70927023726655)) (node (node (lf 119307817394313) (lf 16107044931) (lf 119307817394313) (lf 119307817394313)) (lf 1024065) (lf 6376087583) (lf 3408169)) (node (lf 53330676293661) (lf 117111478853765) (lf 57731273498665) (lf 3490139))) (node (node (node (lf 22541666230281) (lf 14228185172) (lf 22541666230281) (lf 22541666230281)) (lf 6789194545579406164104) (lf 101553901283135817486237712) (lf 62129454063665)) (node (node (lf 46730922074131) (lf 13087637548) (lf 46730922074131) (lf 46730922074131)) (lf 91882494649641645491191824) (lf 1794139) (lf 70926889525313)) (node (node (lf 1286173) (lf 14228774996) (lf 1286173) (lf 1286173)) (lf 8523341883) (lf 106390194929471084095537232) (lf 3359031)) (node (lf 123705863938193) (lf 44535120453701) (lf 132506789159081) (lf 3539301))) (node (node (node (lf 86321394720901) (lf 102264782405656) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 1744981) (lf 1007715)) (node (node (lf 117108525670533) (lf 13893058618) (lf 117108525670533) (lf 117108525670533)) (lf 132504104607889) (lf 53332555702301) (lf 3252619)) (node (node (lf 990879889489084556) (lf 131955623329876) (lf 990879889489084556) (lf 990879889489084556)) (lf 141300197744801) (lf 6778806307) (lf 3178821)) (node (lf 2751766563) (lf 8560262142083443769480) (lf 62129722662957) (lf 3482023)))) (node (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (lf 1026915284316102818) (lf 14027432133) (lf 139104127590573)) (node (node (lf 927837191354318982) (lf 109961632350236) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468967) (lf 6375923735) (lf 8523833403)) (node (node (lf 10330320810210796666888) (lf 13422362691) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12752216218) (lf 121510330736797) (lf 3178773)) (node (lf 14966579351) (lf 55530505183301) (lf 61029942616103) (lf 3424597))) (node (node (node (lf 188423) (lf 12483354682) (lf 188423) (lf 188423)) (lf 1384489) (lf 1695943) (lf 69826438324271)) (node (node (lf 14027071633) (lf 11274936360) (lf 14027071633) (lf 14027071633)) (lf 62125695688745) (lf 53332287234073) (lf 14093889002893577404478)) (node (node (lf 7969822190145161576596) (lf 1032259) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1024045) (lf 1008928926708908190) (lf 3522857)) (node (lf 53330676293649) (lf 125907840311429) (lf 62129454227529) (lf 3375457))) (node (node (node (lf 79791760533807327459983364) (lf 15301927012) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034123400) (lf 132506252353737) (lf 111225898279995991730552880)) (node (node (lf 1677893637) (lf 116559775957036) (lf 1677893637) (lf 1677893637)) (lf 106114751783081) (lf 14967087323) (lf 17249050817)) (node (node (lf 6241361941) (lf 15302516836) (lf 6241361941) (lf 6241361941)) (lf 106115691405487) (lf 106390194929469984315408416) (lf 3506487)) (node (lf 123708011454609) (lf 99135754527523827993837576) (lf 7449976939) (lf 3457383))) (node (node (node (lf 112710479093893) (lf 109961363914776) (lf 112710479093893) (lf 112710479093893)) (lf 97318390292621) (lf 48933972254741) (lf 2105577)) (node (node (lf 954848892909928580) (lf 12483084346) (lf 954848892909928580) (lf 954848892909928580)) (lf 20669825044) (lf 105180088500219139439820828) (lf 3449251)) (node (node (lf 2214846487) (lf 15033221216) (lf 2214846487) (lf 2214846487)) (lf 141300197630113) (lf 55531981545509) (lf 3375433)) (node (lf 24741763391493) (lf 1679555) (lf 68726792429613) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cf6026824a967717242c94b398432165259bc20f04d20a2a59ac4730a561282599c6950d961b02404c07b039e05ea377c80d0dde00023bdc8090ef51c36404870c9663134c2ec806f07f12cbe1ee84a1165b08943bf4b2b821206cc25187ab8ab21bfe37f87aa9653185c3554b2785ca0e0a097c0b7004e04bc0394b2593822042591c9c10e692c861e783e0963f175436d8692963b0e844c64b1b91620cd448e4793866e24721fdc79307f52c6610285c1049d1d3625d80e30e99278630a859a8e9b049c4f0874c95c315cc2db8ab715c2161a58bc5cd14d52c562f486b296270c345134b118a42124a587c44f07c12c363e1855e961711b425783a1090e29342c24b0989a6176403783f4960f16e41d18b050b5a16a4119863313652c162bc857b13652c0e27884849603174c57fc4cd0d252bf633c848495f7041c08286f695bf081417f4a4987422b7a3a6c74d05fd1cee524873a95f308144c64af58baa173c57a899695ef04241824af58be6263218dc14b06352bce2e7859695e30f3c2d64aef85d60b6c04f474585a61d140454a5d8b0a1f4e52e87d2959712fc572472b897e2b2a392c80b0e491c16382872a8e271c4c0454aed879e26ae2b985a88e0f1c1c08489aa8e031c0439d4aeb8c462b0a39cc80b0e712ba606e8aca95cf1b744c249bb849e0dbc4dd873895cb11342af4ae389ce12223c7c78f07f51e764f0879c95c31f3c39b4adf8ae6161256ec54902412b6e1d085bf0b192b6625d81bd02410556067815495af03942798ad095ab162433d848695a312e45684ad3874228ea568c3a109112b2e0d98aca959f0e6c2444acd897a2b2e02e812695931b7c3584ac781c6121a562c3b30b2507fe0ff824e8f231ee437cc3fb0df21e42561c081052505560cb81548e531f243944ac18772165a55fc26d05212af62e2844d07c12aee1b28388957300fc0208306956f16dc11882488f4f08c42de824a844b20843d3421f843e001c1124ab583b60bc418583888ecb1c5c3f587648e3f173c10c825c81d3000407486ef101a1c7a559c2190782165a558c9bd10210b86170809e955f18142c94aad81ea1252555c065076e0fd23c5c2f705c6027a378c6f10f160fea554c6370a5e1b0a553c5730b0d2a961828303021a08d411986f695470d3c4d14aa188da128a54fc3df014e0f7254ec2b30552097a54dc8170f3f202c3cf41e38322078a546c2e515192a661ab8304952f0b7c1c082b104bd2a5631b865895272904330478d8f1a0fea548c9150c222462547c35712392a361078256951709a41914a8984de0c72527c35f149d2a1e29786c094df0c7c191819314dd2a1616c809e95070c442ec8a2c9503146c35744998a420ed424c4a7f868e0c7a53ec333064a234253dc25f03da0982508c6d509e2157a3ecca110fb11e8e24387038e061e8a53ac4cb14e929e64ef848694ef0cdc4474a7581e60502539c333066e23a2538c2e9042e0982537c2ad013d29b602583d294d7187c2ca4a698c221652533c2e904c1299621484270d55298e2688a2894c3291c1fa83f7076611aa52fc9c30b59295e52b8a3c8cd31a4c33483f907ee0e5c1e941e38ace078a52ec7f71031296e3eb8a598eaa0bfa52bc3f707ea0ec42354a5583ba13440a14a53802a29461cb839907e91c0e17f87030ea5293e1b0809e949b1f4c3fb87a094970a9c0c9809e94931c043a84a47887a10fc1fb4a4589a6289a521c2df013d29063f887cf902a1f3a51fc6190d5928f61fb83f5083e0f2a37fc6ff0f8528ee2368486947315cc48b4a3789a6050a4fdc9fb0f3928d61878692946728cc17282e9123128ce46982f311cd28c630f86ac945f0ed42cb4741901e1d02516c4d30d2524a649480149457117c1fb4a298dba1a4a513c6df0d2528961da85929447215c4ab809e8fa3202c3e848f191e220fc00a4a21922a07744be4a1f899e07740a14a1d85e6097a50dc2f30ce5286635e8a17903e1efa50ac307142726f439a4a1190421fba507c3570d81283609087578eae20843904a0b8c7218cc504c08b07f61c4c407878c940f0e6c24a4a058986280e28a849293ff130c4ff4a018a421aba4ffc513092527f63b887c78f921f1a409c81313f720543e049f9938e1fc24fbc81f0fdd1f7640587dc8ec31c143b049f58c3e085c4f9c5cf0b2927c63e6881f9042207a4f7c7dd101620924f6c52f0ab127ae412875b90161d6a4f4c82513cf202c3d549e5833213923aac7050ea9278e3a689e1902a1c8a4efc9cb0ea52776076849293b707d413047fd8ffa19f2384c08b00c21c44406870893b3052c18f49d789ce1aa238dc07b05251bf604586fd0e35275603d809e93a707c411e49d18b8e27324e7c39b090d273630a859493971c0c3d149c9809a030a4e3c815102527162b982010462161c2d589c38f9a270641087d8937f1da44dec8210ead26ee405876c8def000404586f3101e1c4a37ac0010dee1bd24dcc5870ea226de3fb87d28ee71c143b949b5902a1e724d9c00107f61bd4404878e9363144c355474f8dfe1d3a4d7c46505ea19ca4d6c14f064526ae3ab8304935320543a647458e2220343a249a786320a3a0e4c1d70392027a4d2c8f311fa23e41d084828817102c00a49a384620c0a4d0c109096a12924cfc2350c7216aa4cec10f069a0c124cdc3b5091d) (ReplayFast.packedGroup 6 0x7f45b34bf58c221aaa5f9c03f007a048a5f8c61f0d552fbe3db875097db187c35947978ae616dc2c346f188ae1bc43cb4beb87be16245f4c7cf0f012f9e2fa866097cb08042c34be3837a06c44534be1844a1c825efca410cb51fe63e387f897bb12ec06e84f309092f6e34f8a8697b31a7c5e64bd7873616225eac0d901ce26ca5e9c6bd13d212825e8c4e909de0fea5e7c6350f192f3631b86be95bb042423684bb0e961d4c112872913962b723c1c7830fe52f2e1188bc98ae616b256ecaa915ba121256ac5c307422b525e3c5c70cd92e660048b98978b186435848d791ae0bfa5e1c52d0a6628225e0c0570376049a5dfc05d0b8a093a5dec45314112eee093812100ae2bea5dccbaf0d5d2ede028824a976b23744738617173700245cd4bb380221fd25d8c47109092ebe36f891c975b004c008800910012eae34f8ba997522bda3c4c73f0f112ea63ad8825150d2e9e116863b06062e964f586be97471b7c3574ba18e0e1d2a3f6c5f715b5190e04587ed0c852e7e3c28726973b112c5044b9b8022004c3f24b07937a268a574c1b309e612ec5838ae89733004c00888f0972f004c00887f69067004c4194b8f845a2e3a5cac6df0dba244a5c7c22b15f52d162fb89c4961b1d7c3d784a4960f11343928b0c86531ce43f9432786522254193889694a3165c2ca842907890ca6194833911a1250604782f8927b08b41814197917e22e437b40cf832e033c08a493980f60a2a49ac97d03f624ac4ac88590ded24c6172830b070124b61e080370c4a0a4a494cb81002124960a6831e92430bac484c4610185235e4d48758917710b42148496913b211418f42db85b60bac43eca4f06370c6c04f485789c20c8a429c115027521264498205115121160a88408906700444054821872e125a398c0310105083637786f50e621e3c2fe820c902b0a3c14586090c2a004c0048220901f243c1368009121e09a41368011100120365308a508cd3174c3344399887e0e6200ac8670029201e42d8806900b21ac4024803905e200a400c8431001202e42b89288fff218c3ff47f790661fda3fac85f0fe91fa643787e88fcf20dc3f347e590761f923e4c84d0f91103e429840e8ecf00ec3b3438d908e0e32155c04905550f4e21f83d28f7b214c3de43d1886e0e441e8440f9092103a009c013081d0026004840e80230044207401592720052403c92d0029201649e8014900721f400a4801921200523ffc93500291fde44e80148feb24c400a47e9928200523f3c8bb00291f9646b80148f93248400a47bd924a00523b3c845002910262048014871b0e3400a43ff87fe00521cbc397002900063b380008e1f1d9c387408b8f7a022a3c6c80f0f191bce40786f28ef3203c3f44775901e1de23b1c80f0ec51c464068710831b1dd40c6473f8eea1cfa3cac80b0f291e0e40587828e5b2054396471d902a1c7238ac8150e29107640a841c8e331f2438c40c98f9203223d7c7c90f5d1e1e3e487868fbf1fdc3fa47b78fee1f7a3c2c7f70f09178641085e089bb208426e467d900619f23dac8050cf91ece403867c8f2b200433e472d8ffe19f22f0c7e50bc11c763f385e089bb1ecc26e47198f6e137238ac7b509b910763ca841c831b1cb40c640c98e3a0322045c71901151c46388808a8df71c5404540018df6000252bc39d160d0f5e25983d694a3294452b4669948e19a23b2c2cd0ec92c165a18b4495f700fc57d4b01872a2c12574c4b915d128f65288a3c938b16dc4e24709807a1c22554c4b1171d29b63678aa887330e645364a45861e2912555c4c915552afe3078abe83c702fc0f14a718b9629c252ac30f14a908de020823688af10d422b43af871e0eba321c43b0c8514ee21c853a875b0e3c1d64061807a018202fc03d00bd0f4602183d088ab10d422a49d38dca2c021e2c397078901d6022807480e301140384073808a01ca234c43d08d1119e21e846688d710f42354115808e0452089c04702250aae15589d2847b012411e43c3872e0f0a1e3c397078d0f261cb83c88c8b110c32246478886191a2a1c4410a8514fe220853e8a8311042a043d387320f4a324c4430c9108ee024823a8223011c088412f808a04ba5c9c637172315cc2d54b8f88da042425147178e2e022a379c6f300012e360568744949708c4125426b84d60a3205ec0bd14952e2e21180c28ffb20843fe42dd85de0b7404f4b8981b21bda5c3c26906392e1618c828a970710b4217828e970309b418e4b7f90e608144444b7d840a26225bdc341065e225a5bccb6905192dde172838a96eb14e429a8a0896e711f4241472f8e5e022a1ebc55707ae12820e0c08b03821cbe388880d0e5d2dc6048808f06c92dbe071889096db110421e856e96d708c431b85ae8fd7013409e4765857e0b3c1aec35d0eca022a38bc7eb0e2d2da62f486a896cf08144714b65885a14925b1c4e1063d2d8647d852f12092d7e03d817096a71a543604b45968a2d4a1e5c39707952d76185838a8e770bfc39d824896b70e6c2cd4b5980fa0854148447d8cf611f42c44b5788da12125aac3cd16912d4e3398675085a178c2074b51868e18c435f4b4f833a027a5a6c42708420fba5a5c0f102892d261cd83ee968f08240fe88c6968b0e5c1cc83ee94870bc45214b43888610f43394b4188da129259fc40d0a49)) (q (ReplayFast.packedGroup 6 0x8142c442d7860e1d7c394875d0e023334125812501be07f40d681bb05ad2e6624c832711f623cc5cc830f061a21dc45a823100ba32ca666c3070eae048a659c4bf079e0424183875d0ebe1e1439487af07c204942a784a6973323cc36f8327144e2d841e78b98995313cc55d4b9989561abc35684e7173232cc47c80e508da225c250850f0f5232a44da8cc69967132c290887701b6225a5ccc4e709562aec47c84cb0a16329c43b8ca911a2042447e820905fe33742534abb88da121466284a08933126447f8b9911fa1b7c19388f30b7216f448088b50c220bcc5fa830d0cea10842338091011e02fc55d449989321b7c1938a4510ee32cc25584c711f211b43578b6109ce2aa42428cc5936a1ea2659c6df11fe2e6447e8b13116a16ec6594499973223f40698cc511e6291443b80e301b623e444b84c70931331647f8b9911fa1b7c2dc8cb3997624025cccb9911fd2f760718add15bd2e6636f832711f623dc2db85b50b6622d4479890116262a0c263887711f22d842368aa90f5226d45ee88970d5a1abc30b8607168b143c5cc4327864e32cc5a28a27099a33325a2c6dd19a2234466288fd1966241447f8ccd0bb2274c45a89010c6e2d12668c8f70d5e145c2838cd10d59333647f8cc511fa32c447c86dd11e63334670c5e90d59337e118873a99bb1ebc3a94cb38dba0c9c65888f9061e21dc18688b519661d4c4e580e319b71abc2738c629967038c56f8cb299ab272c3af4ccd8b6a3352659ccb311f90c9e66688ed0dba23dc35785170a36141c668832699ab15cc23684af19aa0e842738cd98b0a335e526848299ab12bc1e7846d0ae60e8458585850f9a1f541128787094a12841ee83df0a52111408d856909a221da669c5130d5d33463078b9897f3038c5fc4195832a150a667c5d51201333636e86ac99971214664c79d0241331e236847711e612bc4d24cc58dba32ca653c6ad0d5e183c6534cc389462f840904cc18b7608c431b8307192216aa65fc6110b25329e47b850b194d32f60d98120990f0f3c6434cbb8c221ab265cc4270b3526fe4d189bf06dd32de3d787e0996b27ac5e64cb38d5e1ab42838ca89963144c36e86ae995f2ff46394cad8d021aaa655c2130436102a654c8f70c1618745cc4ca78a3a2e62534c5cb14d1329619788ec9947037c3d181270e4626a44da82ff004a2b1a650c20b05fd1e8e00d801d0f450bd657b8c6b15510b8617a82e0993f0d3c1824c9b874215cc25e83cf161628ec3cd87a113821e142d4864d07b92fe61028bf90cf61e8a4dccc9f0b56081464d8adf0c9e26e264fc7e3193b1d5456f4c9b840a1cea5fcc20517f1326622f83f8992f145464ac0f30925324e11889a30b5e32463db875c991f123c2498c8d806a0f1a645c47308ea26ca29bc4a5094e11d437a878f0a6e1bea085ca090f1e14c437a810b1541322610082c50bee2b823bac3ad0eea1c2a643c5bd190e19ec4d18c6b0941321e1188c858b5a1f8c641c76113451eae25d87ab1551320635e8c7f93ee196263ec2050b0d31ee2b585710a5211142508b2d07c131e639287c298ef16f41e783df0736164a63ac2ed070d31ce29786bc98e3121c637c79d024531b6372845f099a15c257fc5cd15fd2c3625e846d079e0424586830698d71ebc3af4c6993ee197a50cca190aad319e23684b109e21aa440b879f18cb038c2424a3b896228ea62cc4bb09e231643544c6389622d5a630c4bb08a606ec5084a0b8cc2196c229844b14150466278846d0a5e2c0c25181190ab12eae1ab8baa98bf27ac57b4c5d89762c0a1aac357134627ac5ec435386aa0d4c37d4c5b867e234262cc8170f3e122262bc79f09051c6e175871a924301ec4904c5582fe06242ac4c538cf616b2628c78f0aee1bd2621c53914110b5e389808b0de61d2416b8c42989f06b408381248f2318d435f44ff8f2213fa27dc4fb189b17e43544c4b886a10e42ab4c4987260e3c2414c47886a10ec32c4c2b8aee30aa353c5e90d4e2b3c2cc41ff80a207fa5c7c303171e0c12622c07d0071310e12781e9049910c604084309827301460985f50f1931062fa85eb0b060fec000847101ae121a61fc96b002600240088804987b14a43604c3b859e1bea419c95710652ece61b8bb298732eb430b89188c3318643118c34986f184430e8c3592ce004c004801100292ece4c4895f0c2e004c0048bb2984f18646134c3391ce18444714c31915a18444544c2f858a0b344694c2d86b60d643894c2b83f2161a5e7c661179e114c3894c1998321214280cc210a0130a620984110911309e30f8988984b10d421c855c9847112c27785569843121420b84868a031be43dc8500983f0e4c1c78486983b23ac5f6898c983706ac0c48120983311bc26c848489bb11bc274852d09b91c4638887130eee1bcc2388485090e105c1d7472f8302060c36041c38e5e070a60bc43b08721af260ac393072a1ff25e7c6610cb6112c5e74c13980a16341d3878c98232304004801300221f9a1a5c34b17b1303e3fc865e981b0d1c35f4c0b8c6e1af2604c0cd01f9301e2ae86530d8530162f585750b0d300e23784e90909300632f854f0d852ffe31a85eb0cb52cee1d98b3a97fb27dc32d4bfb8c161aca419c00910652fe652d858897ef2fdc4bf4bad921e2eb25fbc46d17b92e5e0048b9696cf) (ReplayFast.packedGroup 6 0xc9c48184ab09a2132c47d88f909e211b43218d39090631562e7839b067e234410b85968c87132c47c846d064e240c26888fb09e224143658d5109561a5441e88f50f361e7c112881f102e1f0c55084a116661af43548d4d18aa0f3c1ac864d0bbe113c3214d55864e240c482869516a61afc6a986930dd22d826a9c5d511fe18dc4804d5189a22d826a7c1d101e604fa6a6c8fb064e240c25584cb16c223e4278855696ef0c441938b77120534e6193890309a2132c47d8d3911f12dde19b833f16f623b446881d116ed2cb65968877061e350a6a5c7db136a120a6a4c2310f4e0f642d64b2d965a21da6a3c347034a0e024fcc6a913f204026a2c2bf059e0ae419389030d2a20f447788f50bda17e45e186bd16f620ac0e8876107020d1c1814b2d965a23fa6a1c8ed1a7f0c9c19b89029a7b1b942e386929a4318dc6904b2d864e240c5968cc7866e23b2596ccc711f22cb40798d42965b16f41e78d3f198e23e469e8b6111f612cc6a181d1140e051409f804d02060f7c59684a69a7b34f428a8d43864e2dec4814d3d864e240c24980f316f5331e69f83cf0b7a08c4193890308da12bc69e88fb0dd2077466384e709fa31ec2b58897009a051452a80eb033e0452663c693095e11b41e783d5064e240c66388fd0b8e240448286950d9218dc5e985af0a521f6c3f0856f136a1e1c22284851642034c02681449a7b12bc23683cf0b7a08c41ea83271206151469e4d3f8956134447d84cb11f211b419389030b7a0f5411883cf1a7b13c466388fd1a7e120c1ce839b1a861eb469e4d4391f60f3c2de8231064e240c41e88ef11ea1e143db85ad0b5e19dc2bc8d431202171c2c9890516c217a436584a10d52271c3d44d43879e1b542268abd0c72016c6a08d1f9a3e155a6a0c5310a56282269fc46d079e1e6c1128d3d96c21282663c57d0ae6331c2d68d3b8f6e1e8269cc4f1198d2a9e2f98205154d34de33b86a882170e842da8573079e29242c48b35153e16a42d685fd0bde082c0fd829f02152fe61d08bf89a6b170410282489a6709942f04d3188e614d431b83cf17a534be2dd86390cbd23c619389030ab2344447984c709ce13e444b88f1092534b631d8635141134ae59683de9a5311b40718b029a4f00ac01b825c99a30c9c48185f30b62176447f88f30ae611341e78cd09a4b173c10b82589a4711342dc810091e303bc07b88f099c7338c3e0478380b6114459087830cbd34865e689ef0b5d2c862dc8b2087af1f1c1eb848290271aa440985569a3f1bfc2504d1d89ce13e424980f3112d26ae2d9863713552e4e2d98b9295db18dc5764d1b8be623f268cc5c70b2d345e1cd85849a2b32dc2534d13878a187421386b29a2311342ae4a0d941a0c124fbc6c313ee33a2687c54f0cbd34365e686770b5129f632989db0d361afa193ca7d0d060c9a685c76d0f861fcc412836f0d862a1c0d781bf0c7618d434e8a09179e276c20d855699e31d7c3ad87af104a33c2684c2fd049d341e4fd8558968b2d142c94c6982860514065811486a30d4431d82c118d21b0a682c4ef073a308c681c9fb0905168634d85a09a0311b42504cff87ba16a44e0877e99fb0d44160836e981f114c0df82d1181e157267dc637179a1b0c34d8bc28b431a7450444998cf616a2193c327093223b453e86db0b4133e607a8495005605025cec50b09252aae34e86bc93b7114c5ce45a1920a240436388fb11ee20fc1e9867f0d0223fc5b0834f14da20ac41187610f9e2a8c45a8af710ee168425684b311f223cc584806f15560e6c1da83f7101a23f406085b30ae6276c2c445a191f62404536882b0ec220a43d78af710ee209c3ef87b70c6e0c0c2d084a10cf611b42d488f90b7216cc47988fd19ef0ed458445a1844e0f3c2d088f300de0fdc12f84450572197a67ac67b0b1533ce2e38593083e0aa633a866b05521922395c0db0e551e5e102879699e3128c33c8a8697ab13a42778bd499df171c3088ced8b2616545328b45806e0f1254ac5b50ae62a5253ec49911da0cd453e88970d5a183c5a249fd93fa0dba675c5e30c8933a622685c50cbd339e28586ae968b23dc35786231689339627386ae99c726d42424c7d8f9e31f266ec1bd06dd334631b8101194f1f642d44a958f521eb43e787850f6e16241ef82410b59126624c85b1064e23ec4828b6111fe2a5445a85cf0baa176447e890111e615cc3678637079e12cc5f8cbf10b512a5624c85b1064e23ec1188a9511fa17342e388f312020f3c25986cf0c6e16bc5f8c7e10fba1ebc41284a1177b19e46394a95846212642d886df0ae62a5448085d311e60f3c2d687db0f9e338463e4a958ae608c424c85b10dbe0c9c47d883d11de23d43678637191216ac46887e113821f7465387c70fde209435688f914da31cc2f484ad06b20d6c34d869d0202308c5de41018d9e2a5207dc0fb000a04025ccc1d505e20e2a24cc8ff0dbe0c9c47d8b99148a21dc25a8109093222d4589830d098e23e45b080e308da0bd46618347034a0e1224ccb99148a21dc19383670dbe126416b88f901c608c447d810915ba0c1c17f8adf0eb207f447e89b511a2318c2738bf085af08c447d883f107a23bc47a84c707a624145b084b502120c1c3ac875d0ebe1f3c3db87af094619ec23a8cc10b56190416b804d07ea0e6c1da88fd1967))) (q (q (ReplayFast.packedGroup 6 0x34fe07280db1109340e1a0833512352e5e4518b96998f340c2ab4c5b8fba20943f087af094219e435e4bf1879e12cc2978bf10cee19ec5e94a1b8dc2286a61ec679187a139262ac2ad056207ca628c9a315ee222a620c0cd09c92ea66ad830696f32bf43544b61840a035417f4b5d890e19ec2c245838b063104237848693df0d1c1824903889a155a3bbc57518a113b6276852d0aad1bbe20c83ad8dde1ddc1d648f5828a06440a0429985320a542d548f383f61bd2478c2050b1923be29186170d6520f60ea883c907f0ba4561483d838e027a0a4c149085f05d40b8842f0109190e05280a70cc10c9e0e88b5c85af029c051855c834f314c250411d85ae22d419389031ac223bc33f832712060cdc47688ef0dd223ec4f786c7107e069c026832712060b5c45a833711da20f447988d1041e07d447786e911f627bc37389010d8e190c3a587bf05fe047407188f916c223c2479c327067e240a41ec32712060b5c45a833711da20f4130483f91f60c9c48189050d2a190c5b08109107d23be193890305ae22d419b88ed120a0cfc5bd88d105ca0e0c6a1834716f223ea0d3c3271206069c663483f937a089440f84a718e60c1c2d388fe834f0c9c48182d7116a069c41ec2e518b5069e482864305ae22d441f830d034e042447d88f3064e240c41e88ef11ea1a54365852f17520d1c1ac838307021b9c0d28901024a1c843928225103e1f0c2518c730aba11cc31a89da981b038c46b830296f31b2c5d449a5805201ca41fc8f305ae22d4186883f0c860c9c48186e91a860e0c1c58897068e069448289a511f2037427e81270e4626d463149a5864e240c34a82d7116a130c62a8d6511fe16c42ea89a5152e2402479c2d7116a190c25589ef11f635942ec84b711e527be25a8642907f0b5c45a8643064e240c15c89ef066e23b41868b7b1a8623ec25d8327120627bc15c82d7116a0cdc476830d16f6350c47d84f10c86038c41f86c70dce2414480869516f21e6c3d2879f103e1c1440b81270d5206943278c0c96f30ae4193890305ae22d419b88ed061a2dec6a188fb1a7e27ba41fc327120627bc15c82d7116a0cdc476830d16f6350c47d84f1067e234432180e311ee20fc1c1838b173206940e381270e9a027c482872303ea0ab434a86cb138e2de26a1c6e903b20e2a69fc643064e34a44814c0d981a0e024f7cd3f11f223ec2618c5505720b5c45a8327120624146a1833711da1ba46b283830b6217542e785d911fe0d1c48088fd11e635544f78aec9ac30c346634c5585ae22d41938903120a3154366830d11d934fe19389031a7e1b2c4824d3f9a8634fc4768643096a04242a282b9064e240c4828b610d2a2ea41a3838307021b9c0d28901024a1c84392881f0f8631cc329855c9a870b5c45a830d1a85069e32181071ac61c846b08d670246049406981ad034e060c47d889705ea281447c4d678c860b5c45a84ab096e12d447988fb0bb20b5c45a8d431acb0c3437486929ac7190c4de8af71ac30d6c48242d785ae23fa6afc22d04561bda6adc2410245356617686150b26165433a821b083e0f1216bc643064e240c1188d5905ae12ac26684c711f623e42cec1091a52335418342d79ab208c4321823f022e0c9c481883f05ae16c42dd890107a6241468d81090d2a23ec5b084b50d960c1c3af875b0f5e2094253859d0d790b5e6ad89011ab208c43218327120620fc1e98109060e1d644da87cf154e23f42e682d711f211b407184b1090e33346aec39b009a0fd216bc6431ab624046ac8d3f064e240c16b8905198215cc5bd88fd0a2a266a6adcd59046234fc321823f022e0c9c481883f0ba60f4c0848d1b060e23ec3ac84b5136a34a416b88f89ab308c432188f31aaf16f46a9c109096e35461e78d4d9a8a129433d8307192216b26a2c7b10ec20c1a69cccc518c5347625d84f10ab131f61188c7d1799346e26686e508be0fbc1fb802b00e202dc05c8c6d0ade137c5824ba9864e240c34a8643175223ea668c7051055285e3608a170ab131f64f5830897fb04241e78b4081c3035c07086f2952f2f3431b8bfc8c870c9c4818cc7120a2a5c45a864311e60c9c4818cd10b62174c2e6890111fa23fc2f982310c6e15cc2d58c7d0fb5334643b830f0c8623cc51686e911f61b9c48086c7064e240c34a8a97116a20f447788f511fe2d8411885bb0c6e31cc4158823104e1d8439f89c70f6e16ac2b9857911fa0c0c1ac835b19a217a42ca81f51a8a0922668c6950d52320427589da999f18dc6394a978c8623cc43b806f0bb20c44269832712060cdc19f8b7b11da23440e8893102862a5c0ce8364965b207c5e6464390ee2cb432188b497d316145f483dc821708944e08785136e042a4d2c327199e240a321c311120a190c62a8327120634fc47689a50f36207c19f8b7b11a2074449883471aa9333e2ea85cf1a3624025bbc22703ea09624d2c311120a190c62a832712061a544d288f916ee1a4c37386e9120223ec68e88ff16c2113431b84b314312dde48285d50b9e240447e8b770dd2334447d49a5862224143218c55064e240c34a8341112e07444d284e709e223ec37485710d2615ac22285b10baa173c6a98529120223f42f98c80934b12bc4d24c55864e240c36386c9199e1a4a4d2c46d08ee0f541938903090631544d2464387aa) (ReplayFast.packedGroup 6 0x2474192811d1c5a09a419181f3063a052c11c83629993385c34c80f311220424159898d01de1fa44a980d310de0f4c4c284b5199224740de8a0d02420d243908723023a26f44d4830705fe089c10481f304d223aa664c5d9098e25bc1868b131aee2e044cc864b101a0134666822704b20b94713469992a6131c159898d1c2e12542498a03084e1484286899919aa388c665869904120cbc19b88eb023a247413682e51991332e2908ccb1331388e70b8953098e124c2908999140607d434c8ccb8f262e061868e228d330acc4c68e17098e124c2908999092a109c2868cd514062614273899310de0f4c4b7864b0be61b546cc8e250f9a1f4444889bd102e04243548699067e0c1408e88eb068e2e02502c3b509290ace5028e170566085c4758cad95660cfc4cc4ab38a42125c249859119590ace50282b31c2e332c475833f13321484249868909962acc4484ccb940a173c2ca88bb1c2e187c306899919aa1434249868919952816159864b0b9e385c4c980f301de22443f48109042228bc55985950b2e254c341830d085212341e784b70b7224746a6822703e62814715c61f1c0928162f286af0c550ace2e78e17132e0acc07787e90422165453486151c4e2662159ce17140a265c71586890d02388c159891d05d238b619988ea9c57265c2e78e17092a124c21385210a1a266466a86050b2a38a610b8e27867e23aa70bce171161078e037814507ee078c0a04e25862217640378145101a02fc1fb4e23932e362417982b29c43183c3564e1f821212d465e42b38baa1a4c26384cb0565387622685b907b9386e26384cb12a638666ab88909c2f0cd41a0833d133223ac5d786af0d5a183c285851d19a938562ea86e50d25345e68b848e9aaf08c46ab4e138a260d044cc4e11811e01a4707c11502850e961d2820b0b1138360818109112203b409f8495028202dc1da80749c1718342ca4e0981de280a559c1170b9e2acc4c98a2f12a616e4703cd53044e37d26bacd751997332c3c94d75861a1e4a66ac96f002600443f44ccb842e0b9469282ab199321bc4b7832f06820a2c08e88b100f6293c18e4c0d9bda252a56cc6551ae90c6e18d886f12de038c56c81b3116230344cc86df0d5e37bc273834718c6335457b4c0d95b2069418d886f12de1764197833f023a23ac1728381068e293c0368d7704be07d41138c0c95b30c6c25d80e315b2266425d80e31a5204246644ad98dbe1abc273846d0212332a18dc86f12de12ec07185d9123a06f419b8335064a0ccc4cc88b1023a23ac0848add141a2b6417f83470e421c8c0fa89bd136a0c1c631822709ce09646aa86b305b20a0418d4e05866e2662701c76d06dd38062b985b50b0d367629782f482a305440078005081a22746ce83229bff0c7c191835f04e912662dc83cf044a270424c84a49aef0bc46bb4dfd8742121a63fcc7f0d8537ee4f48c729bf3182c3564813889a12fc36786950be614bc40949cf8cf6273c2cb458383f6160a6fbc5f71be229040804df59aaa01cc12e4df38a461ac26f8c2090bee364a6f7c383070a0b7c41e4ded8b7218dc3678bf0979316d45e44deb889e15726f4c14d02f1379e37f84a69bcb16d42b98af09bc7113c1f14de1873e0e944d94ddf8ae616d41d08bfd1ba616226eec3a10b11360e2978d73134b19e425042b3856619b4339842308ce198e0488d828567198c33a8ddd01220acc4d24ddd8c92100c2338d8381763642331c5e30cc619246c18091134b2a744d282589bb71a5436586bc9bb319b43398423017e119a4d7c073012226bc23286490bc619d26c0c6751b0219ca6ebc9c30b51375625287af0f69374e3d787d49a2b0f3c0848d150b51329e65386589ba312542498427078d373e12c8d5505f5373610a826098a7314c2524ab195621aa26e5c275135932be2d98637195d372631b888a99c7108c23541b7836e13cc6714dc7899a28a26e2c4ad09e214bc34a88170f86209435485570c9a31ca6e1c5d91b852cae2368b2a9b8713346b24bdb86ae2f6a6e0c39b147536fe4c186db130136f621483ca9b7725e436d89769b73244416388de9b6f245c16388e49b6b20f41c04db39b661b9c36f89949b67246436d891a9b63362448e4daf8dca1ba448c4dad922a1b9c4c44dab931e36a637389169b4f12ec2978d29198a2a826d2c381056e20f26d1c9110dbe25e26d0c8010dce00526cfcb951305367615682749b370114024825e9b3317cc6c94d97985a1c4c6cac5330d81364e2b985b30b0d338e67185589b23097c6c7ca7b047936363df88110aae1aa422285e90ce9362e36a86950a5e362c63986530c9e204a6c5c8231052271c3e386a90caa155a6bfc5f30d2a35fa6c4c6e7132d361e48986e71301361648886e712ed2c9659286a89aff35fc3544d838cea19cc1598d818bc61922595c4f3165535fe31b8811138235f25dec52f0c6e35f43f087dd0f5e20945de84a29afb15cc2d985aa9af735ec25884b512e135ee44284ad110d35e61fe843d087e359c1f74d7780da09826bac9db0ca617826b9c6d3150d35c607984c9092135be06f8053024d35b640c87df1022207c2d986370202152c35e4d6b80ea050a6b4c13f004e050a6b3c02b0795358e27e8c6297f312f42e18bf89ac326144c186c91301356e002800f0441355612c80b904b9)) (q (ReplayFast.packedGroup 6 0x2c2e2a28b0909a601bc1fb841f06222c2c5c0864b08d602fc7084b81932e095458f8e049617134c03783f7062225bc0028a3d1616192c5388e2d04a92c2e0028b09083e01bc269831108d6389405f8a9f8196050a085c3a511220c44089886f07aa042c4c6853b043208443f4821711d62a7c4cc8b0b0d0233b430e860b19aa0cac0a8811c96171a4c1998bae95671d2c3a9822513821e1c59a8a571c392a7e085898d022622441d283d51c5214ee188853a8217044c4bd83a511220c444c9896d10da24fc54f86810e3e2acc4cc810b130a1ba43c94af581a6039409f81d311612ace1d084af079e11b458f8a29132e261470e8781136a0bf42434a9f822625ec4c985b5095e0e94448831108da25b4436893f0d2613444c2810b151a2662085c3a1095e11b427884830f36042c3d043a591220c44089897b132625b4436893f0b6219fc34285d90b9e17544a9898d132e0f3c25785730e3e0e8410581fb153e266457a8a4916162fa43e683a501b211444e0810f0dea267c37d4a9f822625ec257846d13262a361d086ad0d5e17a42738cd7149129d64c6871f12a5281e2b9846d079e12bc1d085ad1a76121a4f7c1030f77069409f471f895e0f3c23685730b6a0e842c487cd0faa08943c389cb094a0f7c24386ef8206013406981408d331f8c39f82488a77165c2ca8429078a001c1b4c0630e3e0a9613082a504790d363e6858884ab265c6d882398baa1a4a07ac4cb01e9044e1b488cf04aa08e44c68113002e264c4b6886d127e0d3425586850d12131c26584c312a622444c283cf0b6a354c0848227046a08cc12e804d0a6e14ec3908123189e035437b453b937a089418284a7094a062c3774537889e06ec1f08b9f02490d361b488cf04722634089801710de0f4c4c980f5112204241a680d301ee00d401388b1091e14dc4de8225060a14ec4a985d907e914ee084896d10da24fc1e785b5096e354c11a8233094e12940c5847308ea1bcc3dd87130a76113c02c8e1f173e0f8229bc7211c3e384c4c2434d82260da446780f51122042412a8239131a005c4c9896d10da24fc24a839b076e00ac4a983cf0b6a12dc6a98227046a08cc34c86870d060c3412d891d0a6e1f343ea89bd044a1e1c18284a5153e0d34377c4750ded14de4c98239131a16d41b488cf0ae616242c282090bd223ac1748537132d1a664c98239131a16d46a98233044e12dc0848369119e09542b98113002e25b4436893f04ba19fc2ea8997074a16142f485378be611263568998874b0f3c3e687d5044a12643c384a50c660f742248c8a81eb001407a8063062233e447a811486d308e44c689930ae6044c11885b7040a386c1b4889101ea12541cd83b70b12254c3e683cf13822f221b4c9931c3608c411c898d022604246ab830712a61d641db89a9092a034c56f4255822600dc01984950996224408489930472263426389530b6a130c4c2868103ea25b4436893f1c36354c4678235046608544758537074a036c45842398226264c1e08239043200cc4678e1b092908e608983c113260acc2cb89530b9e1a14467849501ea3862089c9931c2e044c4678231047209544c68e1b0566254c1e78d570b7a22440798c97092a124c4c284270a421434259899919aa353408183690b2a1a1c53a813f0c0302dc03a43698c1a389a159c5cd145d095608988cf1c2e264c4b6886d04aa224426580f3092a124c1cd8521133216dc2b98231040a16243e687d7137a270439f8307060616ac124824b021e0a841b4832f014a0d7212ac9930226233c2db85730462042470d8205060e1d644d487cf15be16240698a068473264c08988cf046211dc11c898d0ae616dc12a88910212355c15945f184da0c8a159c8cf131a07d4436893f0442079c183875913521f3c56f8b610b12161c06f86ee84ab264c08988cf047226342db857303ea08c470b815708ee045c26580f3092a0e6c2c487cd0fae26f43aa873f04962634467886d127e088456f81e7060e031c00c80e8847308e44c98113119e08c470b82130fd203bc5598e1b1332382424a8985076a254c1e78d570b7a12cc4488d4d1c1a0c3c3c942398226233c43783d3132608e412a88911aae386c4a985cd076a0fbc1fa80bb00e1095611c88eb1c2e03cc6564239843e044e70b82b304720f542f882550c021a646e88681022614dc4754113841e1fa40a6892501a206740894537867e2e021d2c4b70b6a0f3c2b982ff0e961d4c3a882250e5226dc0908e01074a06ec29b46998c0207d412a8e17056608e41ea85f11122042406980ef0fd20bfc0f7874b063a26f44f7460184aa385c159823907aa17c44488993131a16d466480ef0fd2354c11381f304d223ac19f8333133214845dc42559c2e0acc11c83d50be222444c9898d0b6a241434c8cc901de1fa41928d53123a089c1868df50cfe0954546860084ab0954097807316e20e22664ce17056608e41ea85f11122264c4c685b51ba21a143448e068d33385c159823907aa1a643f480ef1ba21a041978b819402266234cc20f0c030cac47545f1899603cc6e845378be2180429b42398566263470b899312a61a6406980f301de22443f48109047207d40f7820f05fe23ac3a58751137a26dc1828df1068e0c744828349123a370c5c042399c2e1a6407787e912a617642638cc91aca) (q (ReplayFast.packedGroup 6 0x329226ec69d09b91cf63098b3a86971b441a547318c322ed2334c4c5192d194e6d78d868c33183c30c464d8c1630da24fcc2718650f4e3708bc4863723745cd426b88561cc2123c21304d5044e03d890882172fd430884e7159e164a012c11312f6042c0718247123a0c6c4678025022625ec085899309620bfc3a58add044a26145fe8dc312a50c6e012811312f6042c084831b13250d4e2dd82cd0491091e089897b021604240128993048e0c6e118831781c6235c183424782160094089897b09620424236899312da038c17f874b0ea626f41128729060e2aa45fe81210246306c11a80a30f461c22122caf700cf1d843d940258216044c4bd8993004a019c6ab820512a617344c6406792da233c1a985d90b9e2c744a940258216044c4bd80e303ea12c4084886f07a6264c4b68245119e0d4c1cd80250b2e263410483a111d6254c0338ccd009a0fd434484cd06362612033c9531326165c4c68573119e042c089897b01c612c4084846d10de0f4c1138235093e013403381230e421ff4383810b022625ec071886f12da0d1c1238c6309ce0c5c352811d13320c74359860f04d2188c44e8cd4893f0fd4344825c848f038c25881090f361e94112870515520484123812286a7038c258810908da31c4563801b0f361e944de82250e0a2bdc1838aa917fa048411a82478316028c38442458216044c4bd80e303ea04244c98231040a0c1c4c687590b2e26d46e0410b8216233c122824703ea08140fe898d13a223aa123c9930216233c12383531345091e3c48891048a192c39e810b119e264c24f85bd12a6134c3ec823110de1d7438082470c9a0cdc199804d0cd226644758683147d0d4e44882450c961cf408588cf1326127c2de895309a61f641a9865290db2c1c3a547d9923a36c451a449f893e1e2615c864c8e7b0914448811312f6264c34286870b8e174c53a464d848a192c448864d066e0ccc4cc88eb0cbb1b6c51f464d90de25bc48e8db1061e0e0c1c581d103b622c4527832d1209127e122864b1326042c4678231022625ec448873b0492039439a88b1137a268c1a38353123a36c4187844983a20e121a9c2450c960c9419b8333023a266453f88eb0db61ab4303814f0c31091608588cf11220914187891d0d0e0d4c0fa820503fa26344758e2b0b290d4e4c9810b119e265c2dd823111220914187891d059a1a0c1248737066e0ccc224899911d628c44c642459326042c46789970b7608c4089897b112221bc4b7896d10da24fc24f84ab09a613444a98985079e11346a68103021e043412283530c9a0bfc02680d301ca04ec45881a503a2073c0e2891d013e0b3436c8325066626fc08e88eb068e1946133831c848b264c255810b119e16ec118889109a6254c1e78d4d021a043c2688985022625ec4b6886d127e08140fb8203131a1bd40008244893f265c08588cf1122044c4bd8993093e254c3288af90216233c4c9811312f622444a98651040621b449f84af0b7608c41e78d4d021a07dc37a800103ea043c4b682450e7a2612122c4af079e16ec118846d048a1dfc3c08225138226d459a85af14ae18cc5e88482848b11340fa85bb1c3a2af41cd805b048a166437d85e90c7219743ec85ae8e7b264c089897b12a612bc08588cf04620f3c6a68103112211b439e813f028601340138a5100ea19fc04780bb18f615bc26f85428e7b07740e98b1a8ca70cd44584651895e16ec11883cf1a9a0434087810312da21b449f8651130a0d4c57a82fe86a716ec118874b0ea226f44e08701134616b4124824b0eca15ec16780550dea0d4a328c4af0b7608c41e78d4d021a040c226864d009a05040698ab305fd19363d3878907c1127e4cb89930216233c118811312f62244437896f143e261432886c70cfe194c4d489b50f9e298439a873d137a27043e383070206127c4c68a0b05fe034c072813f1162073c0e8891d0dda0c941998c1d023a0594537449f895a16ec1188573040a2b7c2c38d7d0b1216b43268481093e155a530c6530f9e265c32889930216233c2dd823114c226341028aa7049226641668bae94c3194c4da89a9132e194433f8a1f130a264c08588cf0b7608c4448886f07a6282c12582ff009a034c1fb8a61017e0512505c11312f612b408588cf08da07d40fe85970b2a23ac1cd861f090613c44cc4653932e194433f86c7143e26144c9810b119e16ec1188891022625ec43783d312da21b449f87590e6e1fc41838103021e0434329898d161607d40fb81fd0406165c2ca86f511d60ecc1dc85e90c1a335426b8a0b057e30ea585c9970492092c166804d123a050c0ed8a608ca708c43ac8307021e1f0439b87db095a16ec2b982051afa16b44cf82490c66127c3294651822625ec50f8985095a264c08588cf0b7608c44b6886d127e1a4c2e6898d0ae6081422487590fb61cdc3e083071afa16b44cf8249021e18cc24f86510ca70b3c32985570dfa2f4250fc9930216233c2dd823111222c2c33f85cd131a081422487590e6e0c1c124824b02060b340268a1f1239112608588cf040a264c2b985bb0f9e161c55385e908912c2e3498a290dd20e963c9899882172244089886f07a60c441d2810b12a6134c5418b0900de0fdc58589851b861b7470a84610ace26640a28143006a032c08a8a3d0fd202646ba82fb14f5) (ReplayFast.packedGroup 6 0x16344b08975126621844c9867707560e9c1d086c9129a35fc3ac87370fe2208c5c789c90d82222c67680e912fd008e3eb87550f9a2c1c4c98d2f0d2a008a69dc113001a2a2c00986090bd23274134832302962a145c383471a5a262448c88cb05b60a2c6b6898f03ea15cc69d858696df08144c34113866e07ca074c06b0225008e07480230d922dbc4bd40238b82034c0bd84e7051607d414785e90d5235fc40b87590fe2208c3e88c471a160e3c0118303171e0c1444880c70d82062455e40e98b82034c0b8814702f6139c14581f5051e17a40ab81171c121aa46bf881710361d643f887d1188e342c5be838f004619ec1818ab9060a031c0748001157a0e9c0c4871907f538263638e07861e0e2a702c8230d7d37d607184f11a931aa452c881c9a2b35244cb86a10daa358236bc3290cb50a1e36b86c9123907ce5998a8b04d232746968d150bd205ac4c581f3166e233418e8991068e34ec3cb41f3951609a464e8d2d1a2a05ac2f4828703e62334542814b06453786216817683e70ae44c589950b8209a410281f30e6e1f3c3cb89909bbf0d3c6c34dc193be2b7a68ac269001a327414782db063a0a9c68a832298031db43f98c0106dd361e55b8a13134507ce124822703e52726147828b0bd207d4330824f088a27226bfc9a9138e2b7c35480d309ce05ea6bcc51f02f5327664e8b86950b003459b82e715092df6147828b0bd207d42c34a9796fa232a3c9c7930d2a2f3454b8823059a1f3c6cc89149abf0cdc45b4d31922e245469d8a609a5f2b7c4c34d2d842631441484b3384d20c741918199193a003454582dd16662052694c8c5059a260268dc3870d1e0e02682c695150d33e63258d130b7e231a628c60d18a13276134800d1516020403d8013149e0c8c0cc836318aa0ad414485e6966709a4006820f12720c8c62a8199013d2756489891912162474123cded122d05ae311860f002502be134800d1516275418e83230986132c26386890d0a1a041a38199140234bc1238d1b015e2ccc40a816b02ce125a40ac28f0c362052599cb3313e102be0038a7b166e02bc03942478426091c2ca8c518c42004a599cd13166625244be888712fe04245954b33804a14bc64e8991166620ac3b08c50993b009464e895110fe253c34a8d491b0d32766f68d57111927c646288bd19f223224eac269001a2a2c4ea8d0500262e1c19183470332150c6948d2f1af234c414781f50c1e182459b8d79051e17a4696839b004a35b44f885151406034c0b0856b0dd2327445b8d41866e233264ecd41193a35fa4f8cd6d051e17a46af84e70926034c07989f11a821a546a48c9d130e26244448d87821231f264ec58d193a1f5a4f8cd6d13e135fe19b89149af305ac0b384929a5f0a9c6974d5f851e20542f48d5f1adb35b46ba89870b7626226bac5b70b82263a6b6c8c7119616cc4644d5f9abe27c646288c7119623242c689f114d9357e6a086951a921aa44088817137a1f442c689a3130d35263658d609a83262c4c8858d1a77301c4d14d3184d2003462a828b1a5f0b6c1b14d2d891e05a424a4d29876a34b24eac269001a2a2c5c38d290426315469683bb00261834191829103322752696c213091e166428f860d002534a65c38269000e374468d848f02d20c8a68dc269001a001c1e38429084e10ac14780bd054e0b6c0bb8d1583320d8a689cd130b8217144a54d139312170c4a74d0b8be61632682c3b10a3e123a1dbc3b701ee125267ec6ad085a1aba67dc05b161d33e64658ded119d33ce1ab8302967f100c59f4a8b829e2a2a2c1c0e31942160c17f40d781ae2ec2676c2cf057e29fa66ac35f0641332e31b8bde999319cc211866c995f09cc1914cad829e05da652c4f10911326e30386b0991701f41494c858d820a8435e427186be09c418e4c43861a310a63dc30f09a21a4a627c9d3061e24125bcc9b5138e2de2621c2f30715123624685929877099c1454c37829e0c7a619c5e50639309e0ea807702f5307e28786ae983b181c3564b4f808a0e2c1c282a701722d3a60dc20303ee1bd260cc6130c0a30fa607c573046216dc6424b2b840a15cc11883070eb21d743e787010f6e2cac2c44bef8b6e2fba603c7610fad2fbe2b9823115be2fbc2d64bfd8c36182461f4be9829e05e25e7c4d1062238525e4c14f09c92f0e3688bc294fb10d453e4b9b983e2e6a5c0c39117012ef63678bbc8f070b3c3c14bc58c2633ca08cc6cb023124b61de892c8a6f016429b462f8d9235fa0a8c00b02a1189e31384030c5d2f0e2978d0a94fb1b3c53e4711983e1c4256cc43515b12ed63678bce973f1b3c67d4b9b887230625c0c43918852dd63678d6c96771b3c6034b2b8b7a35223c1c5c50f05167625a859c823312b408c492d806224b229bc4bf0a6d2c761c78de0963712dc68a4b0b8d9e32ba57cc4bb16552bd668983c895db10ec69649db886a276a567c4391a812af60208d5e93ef1b3c4fb4ab3897234123d1c0e70f452a9e21c8b7494ff10e45e1480d948e203253ac4b71bbd29862dd8aa694af1b6460743ad871e0eb2524c69d1a61287e2dc8c9a832f20d40cb4a0b857e34ba4dfc5b315d924fe2578bfc907f186c41f43518da20d42490c6d119f9242625d8d28920b174c68d48d783be2482123c60d048d22762da8a488fb335e45234789866e))))) (q (q (q (ReplayFast.packedGroup 6 0x3332523c11712de08fc163843f012610f44b18d5702122514660857312be17341f78a47077201c24f1c12313c62b7a337c66f12b625bc16389631437268c4b3c9eb14d919fe16386719bda258a337c66b121e1014203843d08820ff419d888315ee04243ac875f13521ca43378945099a15bc0d281d9172e036c56f811f12be01342e68a468cdf19ac487833b110612dc02e8125024606940718b6d0986255a335c96f0b3b258c1a782c70da20b34202840707fa16ec31b833713460cd44b5875b172e30344128c0112b5110e2ce89628677134433f42c792ce0b1c19d890f0dce110c356896a8887259c221843d058e0cec48786e70cd617544608a1b12be19c417688dd0402258c15c85ff15c10cee1638967087a110c5ef85d50cde19ac17486db11ba0cec4b54bdf9182259c221843d058e0cdc4b586db0cd6258c5ef85d3128a286c4af8c0f879e303a50dc2c712ce10f422185c70cd61b9c36d8a1b12d5322e015807098ab35cc33b82ff090216225fec0a3035e1c3602f870d0df52f7e1a7896e968708546454b2d84661bca549c52f150e351c2ac467f83ba2db2163c967080a101c163895f1766185460c833f11b918b626584c7110616766ab8944858f0b1c2f489670b3a19fc2be840707fa18b436d88dd040217a421e84430ce60ae457089628b3b0b1c4b384050c322ff44b185e90b6e15cc118859d152625141e785ad15e31f6c3e78796952710fc21e85d3098e0fbc523839b009a16143eb873f0fb30814125459d8afa17a44ab8a5f128a174c3ec84d3099a220c2ce895a94bf15cc1e78a5f11390b1e4b3840511820b1c30c8bfd05d217545a186e714370cdc48742c7858e23024e4c06f148d179e1a78302858f23744b3840707fa27244b5862d0bce0cec16345e78bce0cec48749c992ce10f42218333121e175450d467f8b62258c2e989450f2e15cc3e689c104622bc22f3c5cb05e62d0a163c6e7121d07c64e482c7181a192c00680250c8e008c33f8913122e234c0f8834714da208c3e78df1122a08444f98c550c3a182c1b185e7175919fe18686df1509191e0128c0d07fa101c202890f12c6256c36f852f1bda280435789451066139c2ec8a451106038c69c8aa8858f27241b38025058e026c04e8363170e0ccc46e42c786ce192c0f882c7042227cc62a861d0c160d8c00985e78342143c5e441f180460c7c18e814f03de07c4139826f002633f4341867f1b9d0b1e011839906ce30343258007068e179c35986af0bd219fc3408647091e10a431482730646052c16346478bd21b441b3864b0c8e2a4c54546479b7a0fbc51e80bb19c5179e3258647068e008c1b38c0d0a46143c00982730646179c0a585e9058f0d8c62a81f517be2cb436886371b2616cc3e687d1103e1fcc361865b058e14bc4704c9d8422083c3144c0d8dba2a02323c2b50c8d2f7e19988e295272a4c2d9863717be0b1c6dc88d9113a1f443f988e1089a04025efc5b30cb61fc43e78a8911be227446c4a9391ca36dc4ba897f129a082456d85bf089a2a4a599c2c715112cb619988e49517261c606897c951317dc54449c992d6008c32589c9131608442e785950b2e10a4315827318660c8c62a814b06c625ac00689c9131608442e785950046192c2cb84290c5630cc62a82730646052c04f8991061a35dc521802512a2350c6f68982939325ac01188e9132200346f885730bee16cc3e687d11382207c3f98a8b12360c3454280250d8e18dc544899f13912a2e4b58023066623a2544cdf10b662f7a542cb99149e37ba4f9c21113e527264b5802311d2003415c82c91a86260c4e48a891b69272649d896910d20d1c4cc810108962e7a43ecadb0b7e1f443f9844d0cb11e4e0c3812088f7332c6c941ed92e6038c444411385ba186c14740238046100c0f980af001a001c5458269193a34b4007811305b62cdc147828b170617a430d842303ea19140f68347149e0754061817b01a603f4035847b1ada1e4c4c3886d90da0bfa3c9cadf0e961d444de89b7134616344ba83a1129907b61348c9d001a0b6c14581ed00460a3c2118b83015e001c0078da5056e21f441e80c302f604cc07e447b919e231c46188c911961a542b986c91b261f343eb87d10ffa1d5440b86a908f60bfa089c02303e600341348c9d02262e1c3c980bd1392083c5428291029637824e4c1f30226357a3c9cb371abd044e0898793170d044e089802303e609a464e828f0c360cdc48c4793822608fc0118a8b04d2327469682b90f260a442f4861b1312263c54b8ae08f270ae41a38113151609a464e8d2d03ea2ccc07442879aae253a0f3cd571215044e5458269193a34b40f98b87068e0cdc6984023801a2a2c1348c9d00262e1c191814b00460a3c2f382dd054e191a074c98f1b0e2622011cc9d04d20034545832302962a145c3834703e634b40898d3b0046231c45b82db0516233c46481f50d2a1b240748d9880473274134800d1516004c191814b150a182408982871a5a079c0114287951609a464e8d2d1ad9079e0fa828b05b6081448a40239a76044c2f48a8b170e0d1c0f98269193a34b40118917050e1e4a011cd3b001a2a2c00985e9193a09a45c383470bba07cc0578d2d03ce0b6c0118a4e81d32cb43e640238046261c4c689a30d2a1b2465a402383aa02840118d9316fa) (ReplayFast.packedGroup 6 0x361e15c838a9aff051424a802b1ba131160788c4494d7085c5354d5f8022200a6a3c0090022004c3fa43bb8a1a0eea573c89315ce22ca69dc4ad0966251a698c06b1a6134e6035809e9a63073c0a24d2f81d62002696ca7710f12c162828b048f7b1ef419a8325112d33c64bc8cd1865e23e2665c911196b0cdc4bc4c9d8a3a3142646c14f18a104be23b8119025d06460ba8179032202c40f24c5180220024009880698730cf451888de981b115c2ab43bb87820eec207c40f0022004c1cb4c018022004c00487fe97bf034c0914b8d97da234a5b6c0130f912d9e07b8496916b0c9445a4b4f9232181c61c441389e21b542094af993162fe44bc4ae58d5e183c28788328db31b645724aef92a228c446c4ae78a1e183c6084a85950a2472523c0d30736291a542c6e9130929be5738998813b12f404e4a658a3a2eb2527c513087d291e27384909487290c45e85b51191290e2e185b7129929065a38b671165156e273855a93f3163c355407380e62a12011c0730045044e0398112939301cc5a7496f80e6290a0b5c07302d525ae0398c50902b01cc40a496380e634b20f9c07303e502be03980ae92bf01cc6da495b80e637ba41ec07310790b8603982e0801301cc004401180e60042494c0731251255e0398aee85b701cc16d401380e6004a05ec07301790b7603982dc8f1701cc3c5494580e629ba491c073149d027e039809e839301cc0e4490f93220cdc48b48f7806605ea46eca7312360cfc4694789823a1e24192891a877f188410d83bf0b35228e68188af066e2262441c6af19fa1ab46068507172e183c44a47bd913219ae196811c8c8f123c01a8492887f123c2498a65191910f64db8584886717ac504441388863172203c0bb0182097a202c5d30d250ff65fc894c87d317042c342c7893e23a430a89948503127c29086ad0db622b213ac55908261572097c979115e147c2868c3e82331484285851d172d02761d08ac680e702744ad8073121e04644b58335181a228a04ec09d12c504a62978cf0813b01cc487896f08660b1c21f843d1bda25142ec809d110606f409484b512ae131c1fb804d02120d3c0928cd114d904a6163896f00e6243c6f68945013a220c297834f155227a4536409d8866176426989c881372274520865881271f3c6f8407380e623dc08c896b0dbe10cc1868093164e0cac46e409380e6027404d836480e704644b5843306ce0b1c42780930eb21f3c03986470c3e228c19e88dc81270fa408c896b0dbe10cc186884f12de027420389f90f9a01cc2e7861f04ea0c741a38af71106298c335895a80e7024c21982c7023225ac36f830d07fa213c1b386470502001404189230bd2258c325840712be18a42d985731b260b9459381f504b20e2c12b8b7d0bb204bc039831902520342140c433058e04644b586df061a213c1b3864707d2248c2f48963080a026c20387bd02a60c8c6ff8283050228c412c838b04ae257c2ec8685025e00ac4a28495113a255a4fcc3e9103e2704219830d023225ac4b1896f058e291c18e834713f229b44ad8a6315ee220a4fcc96312de10cc16385cf13f1291e08c896b0dbe10cc1868923109e258c4b782c7013a101c13a8283050228c412c89f992be17644df894487d304644b586df08660c3449183fd0d5e213c163864b080a026c203800f000e07c464e8153064609a431485cf0b2e2c4c12e848b07d22bd2491c11908660b1c202809d013608f4155800f03e2054c191484f8dbe1ab23bec0010ef911060e8893086770d6c5c64119866e243c21982c7087a11044b1896f0d2a1b2431b811912b61ba46e1833b128a220c25b8109093220444278957098635942b485cf09ce257c2f986a8909f0cdc487843312de04644ad8dc3128a1ba419d8883096e258c1638637021212644088721079e16e436486951246213c236893f09f62f4c3d687b70b5216bc2bc8235154e0164071812282330b1c36a8963086610fc21e86950c6e37b46398945104617643e7811912ae131c1f7839b076a257c2f985730b66161208cc695058e258c31b86d518e620a43e387af104626d46f68945086610f423684ad09e20464241888307362cc2460c44d0b7213c434a86d513f110ce21988c08ce30f3c250466b886623041638a830ce225122cec07d02f1057e1188b9282b7057c0ad8558886710cc335896b0dbe1672335c96308661b1c163896f0d2a19ac51bccb5134519ae57c87ef0e6a0cdc16384330d8e25bc31b8695046216ec523895b1246213c1ac835b0cd60c1c660875b0af22094605852d13b6040432f85f919d919ae1a3890f020619ac08488828cd7291c4ad866b08661b1c163830f03a20e0415c824d19d2013451b894495f30b1c219896f0c6e1a54523895b0d8e2a6e40f8c72948f10cc374859d92de1674487467f8cf2302a335c66b12d60ff4202840706822e5a337cc1b0f1d19ae21986df121e0ff42028407066a2e5a316c3a10be6120c221ca9b0d5110ce4b7866b121e10cc44182c70676256c187866f068e19fc4a28a2d0b6217344af89630ae618dc11885ab0fc60e0c39f82b91a6910ce337896f0cd6291c219895b099a110a219c357058e213c21986cf0c5a015c02e8c2d128a1d8c2638957021214bc0718af915ba369c17f81fd068918b64b18109095618b4118895701c6)) (q (ReplayFast.packedGroup 6 0x1d743db82310b761ae45e6434d8a5e0d324fbc2050462268c2db85730eb21d744d487cf0f6e2b7c35c847d0e5927c647280231cc61ffa1a6c34d13d30c9408e499d869e18dc361882b0ec22a8a1a6c3d1172212b41a786d31712197472f859d0f460d3449b899d07aa38944c7499d926e1b4c1a7859d1cbe344c4a78e5316dd1e8e075814d124a0c8c13682671cb605c40ba80810a1e00422cec437087638244f486c2869b19744f889f7059a0d3c369859d040a17043d1838f072a360c1a6459d804624bc3fa80170b3a1efc3e589bd0ee626741b781bf1c8d27de4a589431096247c10287a293e30b341a786d31a1217144f8844d13ee11b472f8b2f178606bc0df83510c6a2acc3ad879f1c8e28240738c0297130ccc52088d51072236c47187a311ce1b6c35786ad0a1e181c39847a388da0d3c36982cd0b8239645e187390e9e1d6c69a8b1915be2674116822b0f460b5c5c44b919cba0d3c3698b9100462fb473185230a1e399400a8e610ffd39960a685f100212e4672e86d3069e0ccc4738e6111c916765c884e70d661674311860f029e00225c8c06500fa03c42ac8557034a11140bd81450a46143c5c880089cc339844d14e6397da143c291807d04362afc0044e618c6e1d6c41286c297fb170416686d30ee62ff41b7855506a139463e789a90d8219dc72882fe97fb0b343b9873f06de2ff458c4e598da61efc3e587c1103e1dcc3e786c10d860dbc34e863b037e304c0d787129723183c55f86ad006e1a341fc4a7d84622e42240c20515be036407384810eee16223a4c23119e50b56056808b14fa1d2416a4e57947a00dc1fa4e45840e3912728c47f0b1138961a789a30eb21d7c4de875b136a1f1c3b488250a5e0b2a2cec0f10b3931160328c449c1b029c2af42cb8d821b0c33c869b0d3a190431b82cb035e39621e8c4cb07a132762858c9c93fb08c46f249f1859a27f468843d187a227c44898def866a229a4f8c3d1095627c444c84d30a5e242c4888ca9079e245a6efc0e505fe12142388c1a93e30f442558def07a227c262ac6d309563894457889f069e392a4f8c33509a612ac44f834f0a5e321c4554309807e010418443d189960f421ecc031078d0f461e8891309a625244628e5712fd0f4626984ab07a222dc461834f0da622f472588cd13e21b6c72843d189a60f4408b890b12222104483890d02ae12ac48b8e0d1ca50f4626984ab07a2332c1a7833712a2394c4c843d189a60d3c25583d1128e14bc643897487a311b41a786d309560ccc1ec8e5f18aa247c4a188d912961974102894f1a260b345e18ddf0e721d3c4f38b191a6a2b7c70487a3045603641e84c5589561b4c1a78e5f066611b42978c8711ca19746898d09165e315272fc03f02522ae2684c43b12ca0b344fb4b2f87220e3c49b844d165d31561a783330a5e12ac64388e50cba2dbe236852f0da6261c5b7898f0aee0e84166844d1786208c663874f0fa231521ecc34f06661a841ec884b123e250c577894d0db6268c4a7875b059a16ec5e143d9869e1b4c199846d0a5e321c430893312c2239432e8bed131e139c2e282cd089a2f0c68f8cc70e721e7c1ec8d09090939763088e1d8db61ab2697c5591c3a155a3bec0f11a5d0f463be83d09cb7064c1b14e59837e1bf42d08bd10aae10442414e57869e0f3c2de83371926260c31b8e5593020ccc32e88e09c2b053c70a4e0d86b20d6c2978231079e16f470487ad044a1e143db87bf19f616bc0e08c2d0d6e18f47064e53879e268c6358e089ca327c4727c6af19fa1ab4287860718212b96356862315c93936307801100121f22725c52f09e20f5c682443d8f4219dc21e4e49829a0342723c303060a043455e4db780fa36da722c3ab0b11390e47183a111b12b3e67d8ace988b0ee410d8c449c83270440f85ab0cee302a533c5d514cd38f62ea8e3c8cff19fc2514b338c6e2cca71fc3b50ba20fd271ec2e104bd38ee02281409c63175c7184e399bda1f2271bce2f11c919562bc8aa68ab717a432a855b0d652c460798b109c6b22ac4568ded113d38ce4e588289c63118c1fb4e2f91b237b44734a658a162992716c187094538660a58e188b93246448a8a910b9138ae2b98cb38b6e32ca2e4c5c9144938a608c88a49bc326fc33ec7b70cf906de29786d308da37840db8ded115932a60728ca895172a2c4c44e2781e238a20e2ce27038938a60758806838b071404f4e2780d2073c09d46b98cee1ae42d54cd78ae60e8466b85889c0b15e431e872d1c092a561d08a949c4b132c4524e23990a15642ab872f1c3b02ac0e04e1b86d6156270cc1c502e11bc61e7889e85970dbc13a855d05961bc269cc0451a712d7e005814d16be027a70bc333066a225270ac50f02e92d5e27980e516ad37ae0da8dea9c2718544be4e0d8ab209d4274878c9c1314bc6804d83903e08941c88d829b7b00fc0218b4097ab01f44054ad581e636f22bbc3a10f9e26d4102858916e62b542ba857717a92dce1d087cf136a2dcc5684dff835e1562481c6cf120537863698de1113d37be36988c3112637862978db887af11b44118829136a1ebc1eb4dcf81d603c44024dbd81d603c44054db988da06da6dbc17b0072148c1e141b781ca06da6dac51d1abf00240098d5e9b4f11141ee4aad87822ab22ccc21b0b3136960ed81cb013d) (q (ReplayFast.packedGroup 6 0x6dc1658311163e0e644ea806f0bb22c241fb841f080f11ac04880c11b1e101a09cc1b709a6242c236859d13a904ae0788d09025604e22cec6db1cba245c48a84338b6a2a320e7c41f08d6073c0a141b7895a06da1e1c4ab062234ec1cc859c836f0cd4165843305960c4458f81b7078627a20dbc399069e1b4c18888ab178606dc081806f0bb22c240a183f7017e107c23543c385960c4458f83990786167603785d916120fdc20f8c7f08d50f0e19983110b3a2c7c1a786d30d42169c3ac875f136a1f1c2978bc30786040c0f987a30bce27c22d3c59d0da61a8464f8103078607cc3d185a713e32ed43e445a78a5e0c4458f85a70f361efc2f3c5e701a603c456987f48bcf050409f8063034a344400a45a7844a38241e78bb50ffd16764fa83331a8110ce4f484d306660f0c219865d036e22aa219c34f0da62f0c08781030a5e16742368e5f09a61a841e181f30f4619742d387bf0bce04e41c687c9002a1fd42268ab31206344427481bf0865179e2e7861f042e398c57a859a8b4f1a840f9834f0da62f0c081852f09a626f4112881f0bce382436185a713e21ffc09cc0f102710f0e1a786d317860434297859d08da397c46c8d4111c6390c57588d50e961e6c3e683c30906139c27784e90d661abc3bb85e90db616142df88e69a83397471b4aeb844a38241e788e4846f182c2ca41e983d208da53cc36f15d6157a1d5c0e7075629e41e14d318a6637fa684c063042a36da4efc0e707560f0c4ef848895d70a5416a43c381ce328209cc21500c601f401c80031b6e04e40e283c305b22baa641c637151131fe0e78d3101d638425e5c52f095a36e25dac31100c603c459ec8f5022a05024cec2d91875172619b898285970b2c2e489830fa70cdc48945c98596244c2e486d11ca912361a7848c8b930b2c48988c5069e0ccc47085c912fd1ae63ac87cf0b1117263508c7f130236fc51f448d8d7226721e8c5f30b821aa43e988f0869b20a441381a78f5e1edc0d342cb869a22dc48b8231091a246c16583d10b920d1c1ab88ed0d6e12541cd8bb5122a2ab4057c8dd114602bc50dc92510011ade07988a28b931b2c6418d04891b0d341e882cb0b9222dc48b83990462286c069848d15be2fbc3a589bd0d6e2a4624e8306891b1a8448a8b3d123236cc54885c7091a2fd259ec9170a5e192c36785bb13aa1ad41da85cd05661cd41fa81f51679286e1a688b7122e08c41e882cb0b9212541cd8a1b122a2ed610285b70ae616243e689bd13821adc183849d1795286e249850b0a3a2eb424a83b50c1638744ea45c9916e14bc3508917073208c450d89a3123236cc3ac875d0ebe26a43e787b70f5e069c48585d30d261724069813315be0fd41da89148b9312542e4839b1c55069e25985bd079e069a481c52f0966240a35bc5b70ae627043fe86bb14f90d3635b834d1a811ade1a688a3069e0b2c1a683d10d6d2d5649d869518291ade19b878914e602bc079886b0a5e124c24a851f0a1a39941cb83b712a212cc6438990869b0d3416583d116220cd4449434d85960f445888e17066a197436988ad0a5e0d32240c31d16aa0c8a1e6c5cd14490b2e16588b7079a120436386cf0d961adc48c891b122e197472e86ad11a624542f489c489030b2c4888481123613c434a83cd06b20d6c420890d022e0d0429784ad08da34bc3df8225103e1ff47048ddb0b47168c48b448185961a842408b4f923236cc5a4c65d0d5e1ab44698b4f0a1e0cf444c4481859624441e688b706b20d6c08b8917095a14bc4208907121a08c42dd86b50e961efc3e687ef1692308c27384e9090224543598bed0bd230bc5da4b498f7e1e6c3a585571a5e114c6ef86fa8d6b18dc72043cd859624441e886b512361b2c27883cd123214bc256846d1a0a392c4118829121626d43d787c70ba62d221e6c2cb12221ad448d84f10d2a1b2c1e8852f095a11b46828e4b1b8a208c414890b0f3e279c4e387c709063824354855707360f342f98445122a17341f74c7f8d72398235ac2cb122231fc48b846d0d9e246445b89a30eb21d743db8e5d122a16dc2b98a7d0d6a1cb2641cc83105531fe2978d090596244407286a1116e31fc48c8db3122e2c1c3a58adf1976245263fc2cb18fd342616588990d420b2c2978c7f1b661abc356850f169d31fe45b8e61122d2f0e094830485970cd4165455b83ea364a165c2cb1a8214bc2ad4bb195da168435f455b8596224c2ad88c897231b0c360869d15d910ce57685bf06a210cc63f45a596760dba2adc2cb11860d3c41a88b9117e1b4c5c488cb0c6e1b0c415882310521dcc3b087cf0f5e1f1c2f382350ab606bc0df846d095a382461185a50b421cb245ac0d91761156e465833311660dbc45a855b00461e8c3f380f11cc601f44638d6d0ae622746c98585117a07d41cd806500712e2636d8e4e85970cd41654b558332054a165c52f05962d525b7c6db08092d563698337066622bc44a865d115a0d364ce88aa85970d3465a852f05951ae635c89a285970d341654b498aae120c704844516a92b962228b4885970cdc49d886912d22644256834f0da6321c4d18b070eb61da43cd87bf104a0b2a2bbc4b90aed0d36297834c95471abc67e86ad0a1e181c419434d869a1a845518dbb15ca2cbe19988de95470d341a786d31cc225d235cc75b104a) (ReplayFast.packedGroup 6 0x229c0d786d110b224ac4ac8109141a327c0d281b903561d7c394812304c6139c359860f18a2053c1b4826084c7006c0718485091219e423786bf0c762bb431f839d0e1109862878cac81b30d3c6ce80d883e70e9c24441e589de112c2af41e38a46143c6af41bf8db605b647786af0d5a143c3038d5e81b30d3c057833510e20ccc43a8325023a06bc11488890cba223406c82fd16fe199435786b3075e101c2f4860f02da05846af8d7b09ae0694102820b03f607d443a882d10f6220436981bf09de078c15c82d105820a2c13181f3104620a44da87cf0f8e0b540be853303ca34442ae80b7017e21fc32b85d916ba09841cd868f07f10b562d08a0915da15d438e41f385820b44416887b11022e7c44541e3834a1b4c1b787690ed61dbc40f89b50fbe30f424385811b92196a0dfc6d3037e24841b782d103c6208c41489b50f8e22d469886f683c7135c3698c3d090a1e7c3e1855f1a620b520dfc7690ed6207c4da8c3d090906be29181478c461aca06cc0d9015e0cd4438833310ea0c9408e82291112197444686a103e620b443d88810da6051c0d281af037e0db420384e70a46143c3328e6510e6200c2e0801703c612e42a6855517fa1fec41583c30cc1101e35986230c1e357c0a7817706d30a1419141e386da06fc0d7882d10f61b4c36087c10fe2208c1b4840717222bb46874147815e35ec0f140d9815e0cd4438833310ea0c9408e822911121974446882d10f6220436980d301ce0ebc33288730b8203640d781bf028e12e423f854d17fa1f5c415858d078717d45c840d9815e0cd4438833310ea0c9408e82291112197444680d3075e199443985c1059a0364073882d10f6220436981e306de11fc3b4876b103e1f3c728858d0b1214b42fa877684531a840f98bed1cc6148c2878e651005051e1b681bf035e0694350833510e20ccc43a81f3105a21ec44086d301a6039c06c83af1c2a139c29186651abe399443985dd1006398c03e888902e217040a383c30f7e1f1472c84dd0fbe153c5f3822887871704416887b11021b4c1b482290d3a14b4203846f0e3220a2114ca0907f61adc000882b04521cfc69a436986d2112c2fa866107861fca35bc6d30a5e2e420f1c0af066621d4192811d0cba2234416887b11021b4c0f182ff0e961d4c3a789bd103e272c3e3876d0606300c490836f059a0b4459d86b70a6613bc5d841e3866621d419a8871105a21ec44080d3075e139c33281e310e50ebe35986230c1e357c0a78e1502f201ec14281e503260c820f1c0d901ce1b4c16683af03c6114c3e5855e8d8326a417f43af8da60b341b787690ed61db43b8881f136a1ce43e384071a62157c36c844b15da1afc33c869b09061e343c7870b0ef6017c58c83ae8c7f006c071820500ae01740fb87108b4b1b4c3908725103e1db43e185a48a0719e434d8b9a8837106c28187b90df21a6c36086bf0a6618fc38b46b79a62312c53c46658d4207cc291850f1cca357c401860f04da2d6220dc69d0a5a1b0220bc393071e249c563887a8823105c20d858c880f1b4c34e852d1c361b021b4c3a7082222140de855e815f02bc012435384620d4a0f1c7730ec20dbc18181af037e2af2095c00703c502be05789130b9204ac057891309960cd458888a685c318dc4e0881f1a1904ae057891305c202bc165812b06222c7c4c086a112260cd419988a711c207c43d18bb5100d0b8619288fa825702bc48984d305960c9409588fa83c7173c1888368838b1a844c08dbf183904e63058b388257244c19a83330256229c3d188e082571a8419a8333064a229c47088fb03e6201c731812a815f0b2c09c81c513aa0c441cc84cb10861adc0578a8300de176420381e3028a23d41fb8e3d05c2199424988dd055605bc14740af827207144ea86b705960c44265891b0d2a1b2c48584b301ea124c27389ef068e0d5c05788ec93df14bc50b89ef178527560e281390596132c1888b1f0732101c4ea45a38c1e09b455f828d05ce020a0e2c1390596168c1a783990622132c3698337114623743c481c510d603cc08180cf178612cc4a8806f080e38c44a281448b4704e416584cb06222c7c1cc84070b45169e2658b108b47132c19a8b111c69101e18881b7899601bc2ec8b0907ee0ec42034139836e244409c8cb4836f12b41658139036e169c48d84f10d2a1b2c18881171a0623742d18a8300de17643768a7114ce0e6472b45a388da14bc420890d12160f5c63985a31c4527c601188008bcf0f0c40b45a7923613c434a86cb1082243408b84ab09a6242c297846d1c960f5c6ed8c851a060d6c69785a38f7e08943fe85a31c1106de2568335066e04e416581b7069e1b4c18888af064a04745e1810314e6071643581f31b9e050409f8063038a2014133814d06450f0e3e8879f19ea120a0dbc6d31796134c62a8337069e134c25586d3062225441928bc311ba047408181f31b9e0f0c0db8a67132a37b448741b79b9e018c0db43c383e608540dbce49100904e609c8911066a0b2c18881b709562c7c09c83c3114906de09c8911066a06da0e7c81f14d906de09c82cb062206dc58f897512ee24441a786d3114a0e645e18ded0206251c03785d91612073c1fb41b7922206dc2cec335114906de2698947036e37b44ba41b78d4225dc6dd8aa2827306dc2558138836f)))) (q (q (ReplayFast.packedGroup 6 0x23a410b853a8e871b641e284cd13a609442bf471d8b2a2944310860d0011091623c833904891c662ec8dc6848b1c7438c8337132211e4096846d179e223c2a28573069e0914281c34f0a060bd238cc7190e7b0cdc4ca471986ce1e2438c871d866e262a38cc5dd0e320cdc4c8834f0e3a0bd423c85450a07038c2588af7066a1d644da85028e3b317c5e64719825a1c641888a768e331774096847906ce0cdc44784d113222ccc47488a30046373c0e9814500c619bc4024717895e2b4a096c479067204b2387c61d06350b1e54082c68df300440048b6c8def23640b58e4c8d9b145c31186b0891b1b7467743398dba0cd41998882858f1ab43578cfd0c16141c5cb8339063504b623c848d025a1adc19b812d111e23344a881359aae2642096c33710d611e424686e508ee134416389d30ba6117c366839907ee1cf4099812d026a31b42b784df0a860ccc60c8c3f033623a42ca80d119550b1e23c848d066e2334268846d0c9615144a884af069e1bdc4c585c7132216f44d18231079e321c3ac875d192635344da87850c7a040c19a8333173622bc16380d303a61fac63b46f7866e23344a88991069e12bc4fb8c868db3100c5e246cd8732117c26685d313a60fbc1fb81351ace2d3463646b787322412338c38f072a16120e4c1c902ed19be0a6865702e9199602e824c8caf142428c8e64891b177419b88cd132a12344c845e780ca2d2a2f0c6730cea181c32445dd8d9a1b444ca45cb87960fc2152c2a51a4d16ae03481448b17172c65f457f8bae28aa2bac391072a16a22aac46d095e19c22a7c09f056a19ca280c5b5140d13a625783cf168232dc2d744dd840217dc23d447988ee0d9c0004191829a0644068403180620f121fdc5e70d510b5e29184dc85ab2d045f081228537140457e420d91962e2444941cf8e4a380a09cc4790b150366459865d119503162e18b72814f0abc3244001815e036443c890d120e2104489891101c604e448d88a311ba1e2419f82d503ea03141a381cf1232274448a820503f6082c45b8a33107e00042f4828d186e203a000c4f10d2a1b2c25d8c590d522de42bf83a71022205c39187c10ffa1e7c05382d708de11c40dd86f300021c4c1fd82a1053617820e7c0d9015e21e4489891102720b5448d86cb03ea1a540e788b7041a245423fc5f318cd0836488891310f2173c2a785e90b29073e27886cb1082241c486854f0bda17e40e7879f1b89073e25d80e309d1031648d81f511461e2446e8023067e2104483890d039e246423f88b7146620fc2a6891503f6082c2a785e90bde0a34149880f00fa135c40080c50419153e34a86cb18cd15362ea89cc88ff07d446e820513a224520e7c1f509e21a5436584bb01c611fc2f485ed0bf2073c2f988b7122a173c2cd891707362f347198488839f12ec0718841120e243448b81cf09d3300c06b866e88ff13c434a86cb0d52205c3cf8c6288af038c25d84f10d821f040dd8e0d0e990b5605782d51225106e37e8a7f0f32303216bc6cb0a66060468e42d590f2038c132cadd05fd04e606c813907b5098e14e85aa82730b5c13180af01b2153448986cf10f2244425d8841120e243418a8139113206cc27982d5083624540fd820b0412115c4d484bb01c626d460184850912035c2c186790cf60e9c37a87430f1e18d438e829b04c9106e20d88b688af1b3c3e089ec8837173c19e8a6b11a50b5644c81f51222244c10281fd15d224544698b17121504e61a386a1124a0b5445b813903e2245420d82090d66234c30786230a9d0b56421820503fa11fc48a88d3080e008c16a43698c462eb216bc6a101b22d3c06c8911015e244c22b84f31132139c131834709d222dc16b891510f2038c35985e905fe1d444db836889d30364488845704c6155448a80af10f2244c25d85c109d2038c4208907121a1b043918bc105fe1d444db8c131859155606c89111226115c279889909ce098c2aa88ed06562e322aacbfb068e1acc30e854f986e2eb222bc0d9015e115a1d7c3af0ea515361ab88ec85af04e4476832b11a6085c5f68237080d04e62e786a1124a07c44008139080e0b5c3594457922221e4071870308ad137630e86b288af318c43c43db8d422d3a053c4bb0912157c09380a718520f6c22b80610e1e1e6223fc20503fa2e3448a42d78c1618745d6814f17da0c8c16b82ad063d106e0fa85230a1e101c11b89150412234c55f8e6500fa200211bc5cf046d101e291850f1759073e0e7879a87872d2448c43af9396318a1b4cd93122d0b5e5fd861d1b962eb2131c0d9122202bc43c8d9d1225036606c8263199509d616b812484c703642e4834f015e03646ce8a7681b30d3c06c89710da602bc4428d7b04c304245e141af8ee21f1c3b4881f04ea106c2ac40d981b239541a780af01b2221c19a8333064a238408e82630ed61d644118d7b114e06bc64f8105020e0f0c0d281b9075e143c0a7826106d21aca1d7c02310b624ac4ac8c511cca0ebc20588c5002e2e3a1e1c6d10c96038c42c892b12b224841b78d2905a20ebc26b850f029e30f45d88bed1842328c49a8702875f008c42d8c511cca0ebc10a840a84c702bc6bd8262875f008c42d8c511cca2afc03e840a86db183c136828c85ab398c205426381b20ccc4708335064a0474057888718be038c4d482ff136a) (ReplayFast.packedGroup 6 0x1ce639189b50def03746b146d391b2188c37b46d192fa25245fc88c489df082456d41f389de07ca326c64d1766181c4c445c98b820804124445d803e0092177c45d05de27d22d2c4b11b7a2f845f9459d83021e4a24ec71703d733142aa40e181c207ac396445588da330a207c4371a0107ae0f58306869f14a4554434b9842282219ccc170d2a25a219bc17902ea01ec4a24031885600c2163cb450b29071601187fe8357002c0018802825312d44f6401f869e04a436981af003d04a60d58129058e32c435084c7003e25fc084834f060a1d6c41283371b7e071423c86ae866f216c199834b1bde238408e852113d10b1e00f87eb058e17220d7c109096a2f0a094c01f022e0d3c084849d067206bc6bd86d302510b1e36984b5140d08de26385cd046d0a6e323848f0762103a140c8e5004639943ff4251898e17341cc8237876a0fd41f780bb00e200a451741cf8566094471f41b9809a1f3c0d8cbd707e904a60948af68357073c0d5834f066e007c0dc82811cba0a6c52b833304c2042447081b1042e2fb411b81188503073c65883368373073c1a78337003e0b1c52b847703721b6c3b484550da60a044534455821209840d888a683730a6c52b8a8b0b3a11540dc459d94ae09844a444558536295c084826112fe0c14166cc91137d0b1e0e78a5f066d0a0608481b0839f167419b41b18362036c50641bd8bca0c8a0d5c34f066e007c0d581bd117a12dc14081cf11890a060968cb1118506f653382c714ae06f44a481cf8da609820dece5d037a15f419988e717da0cd414041bd858e073c0de8be30a422fb419988e0839f0a6c166805d14ae04240e742c78dba0b1a1cfc60b106506ae1a783370356007a1b7c51313990d466ab88aa835f04b44b841ab8b3a06ac36d86ad0d5e181c19a81188357167452f8a57035e280414d81ab066a227a14dc6d30da226020d5c1ab066a22b20d7c59d14be295c23b86a10d8e0a6c45e8943123e212c4a5894f1292344c16682050a5e06f466e83351376015c0d7429b8d8e06ac0dcc261130106ae22a81ab118e22fc45c88c50a5e06f422685a51a220d446b787bf0f961f04112881f0ee61f3c6b986c306de0a6c33b86790c9e161c25181fb15f506ae22a82cd00ba29dc29086b30bd21db40d581b9037a25f442c892b040a2c6439a87370e72207c3e787f311e2301432d839f0c762a9c5c8476d80ba0b343b64a7780ba0b3422a8be30edb0dbc4dd876d0e4a0bf4093459d86ce04b400086dd0b3929c63088bf50d2629a6245859294cf04b41b380010dba28c45974a4f8dba293a2cec36700022a042ce4a5f8dba130c5274a57896e12d44a44a499292355c4bf4a178af216a219bc01f066e1fac50b89508fd70cdc3f5849c93d3008c38c47eb93d2130c1b38335115e21ac3f588dc8e331c642494a17930612fc3698a07869e09824fbc0f702f527d630d867493df03bc07b880693ab088401b8b66839f073c09247eb804614545018719891e191c0778396893b0d9c0968cca8863116c30d843088a318dc2dc85a8883b00dc1cb43a98a261b745fa43098c6e1a544e087dd0fde209432d865f181617b42fc8451154d08a636e85130611007e19b801f04520d9c05781bf066a0ce464b88ae86131c6421f4229803e04b41b380af066e0ce44bc41bf89a202ba00fc337111e08a419b888f1112222c440887b105a0ce4443801f111a06fc4ea401f8a5e1b4c2b9834f0c6e16cc536882b1046209c3aa87610f9e1edc18289ab133e043c24d849d14ae1fac39683090d3a16841058ca1003e276c2fa8411075210724eac33510e108a61928333066a21dc43a822910e1273636d86ae926b03bc07b880280cf15cc03389a283230644490c51f0a1a399247ac53b0a5e0d32021c043008216b2477c14d063203f40198938910705343ff417f82fe0c120c2c9bd030a0c122d1cabf005a168a26ec2c509b91fae34d8e048f7316d466b412b843204aa3d1c4ad16ad18fe2568e088837312c20d403d807a18fa184c3091549091634a82448a9b085c2a645778b8615da1ebc4b307ad11ee2d9847a89bb16dc26e409b8b72026a3c7c04317011dee1ac8ba6858f28c416345a38806168a3bbc3950eed1dc62568ca88edf16d452f476b8b6637da3b4ca0115451d362db8a7c8e8710b4573473d840a2b822eec5bd1655162e3648dc48aff1b9c621453b8d963412281cdc3189d11e62898c9c88ab0f5467c44178d42345220ac6e918f50f6621583d885a3196c32f841508a90b0616c809e853706e4168836e848b1a6c34e8679053504b623c8339025a0cdc4c8412d848a04b423c847705821b941cc841714d2162c10c8742882f11e412282c1073204b45e78a77082e0cdc4a884cd13a615fc539825113a1105e1a78af718d624fa160c47906720b02170c31114c50b0616085dd08f21cf42a2834f066e317c2818bcc858304b41b382c1062234b2160c2c10e7a11e409682450b9e0e6423b8337111e254419284d1150601bc584811d07ee0ee42b38143028a032c40281f101fd0b0629d85dd069e1cf425e80e3022e04b412285cf08ee18dc2dc846d079e292417087210f361fbc5f98333158e105c610839b066e25a447482170b36273c2f485a90cb61f7462d82d10582209429c8bb08a77091409685cf07aa11dc19b888f0666)) (q (ReplayFast.packedGroup 6 0x94c1898133015d079e12989190622175434481e6824b01640dd812484a7094c12d887884a7246412985d5037e1a4a12dc25b1216246412985d50d2612ac08482e912220f0c48d846d1232009434a8917079e37542b982c312290ba6084825b1216246412985d50d2612ac2618913123a245c29783cf094e1ec411289e70e0a1d844128af7060e0d641ad82e91236280444c843181b6387a174c9190baa210448689071bb60ba42cf863d09d613d429b8a0884b7246412985d50d26274c263800084a710c448b89191216096c12985c7122a22dc10285bd1aae08c44fe88790caf0f6c3f1425b8d0a096a246c5bd1bca2c8c125425b922e096c45b4431922e22dc48c85d304b50da6307836887b71d543b0873f05fe0c1c377824a81c31b2c07042a988b20aa21a5c5bd0cc9096e12d8253037e242c6ab887884b70f6c129c1e704a604ce09983bd1232210c1e187891146096c01181d30cde200403e817b02e21464284814b175a203c16e8609051d094e05781e7826621e40f3890b04a6244c25f8025122e042429783cf1aae2bac45b87b1044a1c14000849309ce0ba448d8521043e2ce2174c3bd12321b2c34a8d8d05d2096a129c54503ce242c43c83bd026621044868917096e0424129891101c624fc58687b1046a1c143b0812302422bdc1e18d0300b206040e1425393fe280c45141e7877a1a4c099891903ce117c1a583990d6e0fdc249825316090f262b985b71bae1e5a1a5c91110f212c448c81e7122221e4071845f07320fdc1f7804d073604242368c7083cf0ef43498001004a0c4c0f383c31235079e43c891312321b2c1a08bab067e226447688d3146624b20ebc0b90122118c6c041c98f8604a2099c3bd1232079c48585d308621a4c0e4887902660e6451580ae83930f2408b843103ce242c0e483bd1232210c22f848d069603f407d80cd04b6195c2b881d7128912361de83c30f1110c60f3890b07b7131c266800083cf079c1e4c34b00010aee4f4889883cf034c48c82bb122a079c5e788b7043a245a0f3c3d503920aec0f383c9077a246407e80fb019a0f0c3c4825b0cae10c47328c3717920c8c1d4c1a104ce0d8a1a5c1c9077a0f0c3c488a304b603bc4f8425b877a0f0c46e41e78576245448c89170b6a130c0f7887907aa07241de81e71aa617541138a4f04b60ba446e425b935e096a15dc919057624440f783a913a2237215dc2bb077a24641e182c38a9a237215dc8b7123212bc23684770b8e0f540e480d3077a21044868907122e0f3c2de82311a9a043c012848d14a2246c36c81f50d2a0b1c17f873b0c2a18143a5875311a62eb43fe89cb05760b0c26b85790695072648c8033006a072468c89148393246401380351666244c59d890b07b600b4019884311ba1e2445180f101ee21e44888bf9116e1eac41f899d0c1200240a781c8967713342e98c9896672ccc1ed891a9673387c44c4b338d422cbc48880f711452cbe2a284770003000448e49e18b8e278239cc73914ed0ef66d78db1077a000258cc0cd063d0ef658c8daf123202bc36d87891146008c0c88aa5100201f44798b2f00120ef428f8496965f36bc48c80af10f22c6436d87891146008c0c888011656242c30489170f56355c45b4b2b898e0eda496c02303222a9449688008f5709dc5198b4281c313c434a852f08da06bc08487ab15520d6c1ac81bb0f621ea43898761136a038462e4b1992321b6c46e4a5d94ba1aa258bc02b16790afe16782bf14112bd6011887495d714bc2534ae995c21aba410c023010201ec03e892310422b9e61b892895c3142c6da4a178c66285a56dc92318652b4e13682db051d2ace41e826719a92a96011819101ee20020e4c509039129de06e8e1e86df09cc18e421f81c6036c4888521113108761e78bee83df29dc10e803303de087c1108d5b06de228c011878886df1a841b780af01f2083e6d98a0083df087448c81ef179e02ba0f7ca770066083c48e8879006607d440081ef01a60bfc3a589bd02122bdc54c8347063a23b253bc21d1232397453b464f8e9a193c55b4aa38d5e1ab467e850b0c162eb2111c6dd015d083e007820f04452a3636480249517173c3498917004a131c26186371216244c2dc8bf094fb37c4533c9c3137d087610e8033041e234c195833f067a23b444c80ef03e22002107c033041e200406680ef11461ef419182830d66142c28e880e843b00cc4218a6714fa0874290850b0a3a22643de8bad067a234c65589ad819a17c210ecbfb17da1acc469821d0c3a0cac19e81ef175a23b44d6889894fb29dc5334a798e96245c08489f494ef00cc45188dd01de084c4004a67916e24540698adf0e962704012815f122d297e200840d0c51079e45b88790d6e079c48b436f86de246252bc513091d172616285c8940f2e5435649f5937a27b611883068d871af436182970b4127a60778800832303bc0c849cd803e1b7c46942a580560a924ddc0471c750dae1b581c083130624182492d842a01f45a1883f11e6182400448f38a1a2fa201cc07d007224b4136828a877712541dd8492858317cc4b942599aaa0b0412c485b8a1a30d23f5c51f0a1a31423e5c2091c011e4e2b98b1a8ee7082c479423d856208f2398c179016205d230cc6190e62181c473476d821228322c3cd370b0d19de354867707d1) (q (ReplayFast.packedGroup 6 0x197e10a899c89ef1bec3b98a0889db113427689030a5e13dc2ae8deb03522bb4361865e8ee71dcc602427195da1b0c32d40fb929a03ec357899081f709c459c845d122e03ec4a68863065e0cfc47f88e502ce1df403d807d1246249407e416781f62d14066814b02ce03f44ab8033170a0e1a5a2c16115652d0e1c5838505d6248a59dc9751107029c441898e96732ce4357894d929a15141928b3993220716197833f068223fc47288ab01d603c40e2494d814e263c13889751116117448b86df1322220e4c9858b0f3e242223fc9930d2a029c4c7847f130d0c9636f80ae84e309c419288fe8baf1b3c4c94325864a0cbc2eb89168b1f1aac2c7848e84e3220c4728271125b2e8c4ff422384461aba441c9ff07d622ac1a085d7974626421f5c0f701de0712053c45d122e1b9c05342af8046218c490851f0a1a1ffc600807d15a50986011817513ee220a053c0a711fe098419688aa84c309844c88b4507d61aba130c0a7065e23fa089c1d11c0d029e05385d71192117448b8863125a0abc4a68a030226098463a88e5061e222c5fc8975140209c619f899084c3117448b8863125a280c1878347125a264c2eb88c9055e2534053888b097e2fe44ba8a0113221b2c130411390c6117448b892d0bae2324157894d014e074441e81c711162fe44ba8a01132209c419f88e51566099c0a7816302263002501c2e303aa20f44918a0285c70e1459c838a855f117448b8863125a2cec4918b4305c6174c1574b458c2e37ca5a1c45d122e218c4968b3b1246276404f4b3b81220bdc23185d31b012ce617b8922949f0c3c47a492d9156293c22e891705da24b2527c8ab014e175c464820508ba245c4318a4f070609541a3888b01b62c165d082fe949f293c445834113221abc67e86ad0c0e1e76600850b0f3a25d2527c45d061e245a2ebc45d122e15144318b050f55153e185825487d71ab42878a4e855f30dc18e8271055e3324600423d8bae0bcc1c1838b07d629ec11e825e87d7064c05b83eb0a9d1eae17985d5061a1a4c2bf83831672064c491809f05620ad471e867307d61eaa59cc091011e02dc6c78e3c966724840ba40a7930e117448b80a7162e2642053c45d122e218c1a0833f065e22ac47288ff0046029c591c07b00fa248c49287fe814f218c48b861505da192c569828f014e36ac5e34b1f907a2acc1338163051d2c5e30886e10d592c3629086110dc21ac2582c45d1b512bfe18784cb0d251a5e34b84eb0d512a8e01480c2941f1a7c5074a8b8a0e3002527c607180128e636781ae83ff0b140ff8b8e945f1a544c94a2b811e02e4707479d8a8a2fdc3ce8a7694070b8c1c1481386ce36ac36f84cb098e26444c9888b102625320e4c79f039127fe4c9801f122d19be4c8833f06820cbc48788e5115623fc0ec8515004627dc3ff80ef0cdd27de03e89f68efb2acc0bb42238dbe088a399c01f13251c2619f891a853b04cc2a280af043f17dc2e08a3917ca1f5c0fe88790eaa09dc46e82ff043e1abc48e86c709ba245a0f4c51f076235c2045c78911ba008c3be802302f605d403e814d1001006e08480e30f361e944de82250eaa1c1457b830716820bfc09181210b3a0a745d4801b01461c2404583cf0e6607a24f8c69f0ff927a611885bb0b5926be67d8a090e26111c379805507c109561c5838303b6248a074c30f04aa03a4373886d118623d44a389af12e6171c4ba8415004a25c436c82310a5e0b1c1a686110a7625e24e9cd691ad526be461830f0dce23d44a38c0f12e923d62e98a2c90db0c3c26586e70d26171c2e986b711ea22ac436865d125b0cf447248f58dce0c3c26580250d26171c2e986b70cd2034c49688f50cba26bc449833d116526be10e889f067a2362496c8c7129622a411889a30dde25f45278341131523d647a8951043a233247ac3411126087444f486d93220d0445546699ba212540028b1681d325dc465866901d215144c784cb073223d4069886d076a17342c983f507de01ac671486d91962a5c43648f59196263c4d188cb0cd203a44c7899709960c3c3ac875b0f9e209429d8995144e16c42e68989152e12542b98bd681d30c3c1b389810ca62bfc0ee8989040a361c0744669932e132c465830f129e19a436f8a27131e176c11889a30dde26044d8858f14ad1bbe29781a78eba069c3af4669929e265c4658995131e08c41a088ad0cd223d44c046b781e607446bf425586ce1adc377892d1b561b9c6d98daf0ca60d9c265830f04aa14ec1cc88290f5e06dc4a784b3079e2bac0818d4f107d24b6265830f15061a4c07a85d50b9e37444ca80f3107f0d0445646ef86ce36144bb830f15061bba35bc30f0dbe2a0c35b89770ddf0bcc2ea8bcf1b361bba3d5ccc91bb219cc1c48b7108cd1bbe1c1838b1b4a0ad46ec46b7861e1b7c54184cb16262c7c2e78b11087e22b4285833d0c321ab219bc14f066d0446065811084830da446941e9848207a233fc225103e19fa332c5450002131c123c247121508be31c822f0b5d167e02d83c3859e09320f7c1ef0dba2a8a0f7c1ef0b9a0ef20f7c1ef19620ef20f7c3b5144a28bc30581ef14ca12421dec90b123a244c123c24702650ba6310860d17590b0e0fe824882670ef4099425b8dba0002129c64b123a151437680af122e0004545825103cf37b4485413383ce) (ReplayFast.packedGroup 6 0xfc2366c2a9085210b4265848e8cdf0aa421184291662213419a88670d9a0faa154c00d0006002c154879c87d7003400580030f390aa600680030016202440383eb106e0aa4046804b008a211c428803b10a621342ec880d098e134c40581ab10de0384337485390120034001800b100e0aa4421c86710de37b4431481390ce1b36366886290130fac41b82a910ce0034001800b10121e742618511080202543748543091e107c2b4480990a200ec00680030016202c23687ff09561334268884d0356038c00d8717158e217c1cd85cf0b251ffe006800b0006202c022804708ba210c52a8dc31aca06ac42685cf014e217c0718a1e87d70034001800b07d61e764008733803e1fa207fc0450006011c00581431376074407f43eb8552219c1f5886310de01140068003008e002c31b82310e6620bc52a86cd100e21342e6885f17261f7429788251bb619ba399c86f064a217c2e68d57109919be427886a87d70aa4433800d014e19bc42683eb0d9b21bc022800d0006011c0058a550cef37b4403466f8552029c4378867158a217c192c23117261f6c3e7884f14c221aa154c04b008a0034001800b055216c419a883709c2213422c832509a60fcc26384cd03560ecc40588070c932f7442f4335801a000c00583351002175e00f886e89c316f443142a98c96025c04a808d001a000c005886f003e36842708a2305522134053886f003e210c19a88370016192c00680031b4201141fe8aff061e132c2e38b3d10be157e069821c87fb21bc00f8843066a20dc1fe80a689c3218c005864b001a000c437801f1b42210c20180970c920aa4426855f01a6038c417830f09c1157e19a8837046208742128bc710bd0aa620185d305511386437801f10860cd441b800b0c9600340018da1008a011c52a89bb100e12ac1e7863f152a1b6442f442585720bb441d81fd0e750ff600683eb9aae06aa19ac5d5009201141868a1c864b012c02285d307ed0abe2128468850f01745254275837609d2140c0df194107160dd855e836f034c072813b03a21fda07dc88d050e232a053c45d122e06dc053897f10c603ec4c881c5067e0d0419788e5115623fc4ea8e19061e255c6a140fb814e25fc22e89170dc61abc053897f08ba245c28d88ab067a03ec4724261861609541c282f1124507fe2e7869283cb0ad432440fb814e25fc37180a712fe388436680fa836f06dc4c881e503fe23243998917061a218c1a0832f115601cc47f41ff83ca06dc4c8888b014e25fc431866f06820cbc19f890f12ea22ac47f88e503b227540b385190a123004140826d15a60b6c30683870516261c491802911ae0ff20b3c17b02ce1df20f2c0a712fe1ba44ff41b7814e25fc36e81b719a625d20dbc0a712fe1b7444580e312c2218425880c281f72a2c35740c38036336a05ec399036d029e053888b017a243c4c881c501f60d0445581d1065e23fc19f88e513aa05c42708e19004605343ff80c310c6255c2168c0104da0a2c014830f10a5030e431895713aa03ec2a282af051e0a4c292826700521084061809e817b029c44580fb0a8a0c943568cfd017a07fc48b8c01066a143c45540bd8a8a0c9418780fb10c61ab467e80bd18023884472832b067a23fc4558255037a2b6c0e880cf02d202e409d40bd90c6143c455833d065a239447f8b4304aa02f45b140a7814e263c2eb81e513fe1b7c07d89ff10c626441a0832f067e22ac47f88e500462754130842d0cee25d428689211802179430682db130e0a2c20e83eb03ca03ec2738813092919de441899084c303ec4ff8991065e23fc19f88e5068222ac1578b3a83ff245c48783330c1e23920f2c26101f6139c053898f126621840f288ab03fe148428f850d1322243c600832f067e0c3447f88e511920abc14085e90c1a005c4c38d6d145e1aa4408881d102e20644de87550fa21f7c5b08c2b0de619dc3bbc453059e198233bc961126621845c78c2d132511fe40d87d50ced07fe0ff8b3b13210dfe4e58afc83ff09844ba845d122e0c3446480e30976079445580fb09ce029c4c789611266143c291837f1802239435681fd0c160bfc36089871ada1d4c3ac87230e6e277c2e489cb178207fc45a859d1579079613080fb09ce029c4c7896110c20d0419e833501b606cc4c888e5122e1ab4518830d0bd210b43078987119230041028adf09ae142c3a9875112ea272c3e389b7097622d40f289df0eee0fa2130c9ff08fe22ac19e88e504c2264407d884f19fa183c3ce447f84c2264407d88630a42143c291897518020dfc472832b11fe01cc464884f0c162f744c3437f81f6148c2878e211801098607d88630d42243c1a0832f067e22ac47f88e51686059455940fb84c2029c496899101f6218c4878341065e0cfc45588ff11ca008c4ea877d02f6063c0ea883d12ae248c1338b1f07060c3411d8ceb056d0986053898f125a264436a8809111603ec4a68341065e0cfc45588ff11ca09844ba89d506fe11fa4eac02310c62c8a1bfc02310c637a40bd87ff06fe20f410d8c3a84c3008c431826110420dfc41e8de904ce1ffc145821b042a275259cc4c709252536053892d0ddb151437648098a8a20244c883250d5d20264a680fb061e218c1a0832f067e22ac47f88e503a220240ba89230296255c1c0494d8a8a02ba3b9ca45015d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10a4216848e82a70d0419f88ad0046239a024c153001e01244ca8477063e0d1c3098199186a18ac1918285037a143441f41bd883a20fa0ccc42d085222ec24780d301de12ac26188ad0eda06cc4c0418f9202246403b81530bad012600a82a9019a01220a9c40d02a6186419e86171159054e0de899502a6053441f41538bca10344ca80150902008c19f88e680ef172c19189190b9601dc2068005082e1a84307840902a60264047818f033224646d98387070a0c3417c44098a4203dc20446178dbe280220bc5e9132a185c4cb8695000a189420484e70a2a260420b86a91022207c4ca8c330c4f0d1c29d4409984e1022312c40d0901185e206800501ee120203bc5cb1232175c18e803904c222b407b8077184e23cc2168c348c2703a444645cb923217942e585d7974614742858c348b9717942e585d7085a216a2ebc0f70bca125c1e084290c49172e456826186822652001c00304c1059e00181668b23000c5a2454f80062d0a281c00314050b8e00182e289c3000c2a7423d800608f221ec0030f5510960018b1e883b000c3be440b80062b4a204c00315b50cde001833687ff000c55943f3800620821f8c00308390956001825484b3000c12c43eb80061c621e5c0031b4901ce0018072872f000c4b743358006257a16ec00312b50b6e001883c8583000c65542a980062112114c00312ad06de00183968363000c20441ab8006294a07fc0030815027e00182da812f000c1ff409580060b72046c0030f15012e00189448073000c49140378006027a015c00301ee0f0401b802b0c4e255c01c4049917630d2023c2c112ed0116299872f0ab100ee2638494801b036c65e400b89e21b542df83a10be610f433c867b14b9000e006800300161fa400680030016011c01d85d90f92029c15482290ced00ee053804705520034001800b0452201c3f48e39007606ac114808d008e0cd4235804b008a134c1fb403b801a000c0058229100e011c15483eb0fd20124022830d04ba029c0d5808d066a11ac04b80950096211c428803b100637b43e483f707e6131c1e585911446213c0708804808f029c006800b00060fc400f88010452201c07f852f008e1f2426387e7011a012c0228231036206dc36f86e70c6e20144068ddb0b9a209c3fa83258f6e2e4a0d8c003001a002c3f3823107e2007c40080ff008e1f2426381b115fe0c3c52785b10b9a00543fa815f040a195a0d8c003001a002c3f3823107e203fc02387c9098e08a4403804b008a200c11b8109096a1fd418385730b6e2ef41028759002a1f3c2e981b082631ae41834047801a002c00187e9001a002c0018131002a0c9407f87e7008a011c00f88010c5a200c2658aff061e029c2e38141079e1fd40698bee87e3003400580030fd10c9609881b7801a000c00587331b4104c6001800d001606da07fc003001a002c07f81310f921e74006800300160d9c6d081b78fd20034001800b0452201c0d3cded014d04c60468097012a288c0068003001608a4403884710a200ec2eb88010dbe1b9c3f488050262134c0708802826306ac114808d08d6012c0228003101a17342e540ff801a000c00583f1100603fc187879c81ff0fac0068003001608a4403808d012e025451183f110060c943e484b90fce011402381b70fea029c07f8131027607443fb8341067a201451887e4826313841188d51021a043c1e7800d0006002c1148807108e214401d80d302620e2c1c282b9084a0d1c39d80150606324c0fb875d034e18e431987850a5626ba0dbc00d0006002c0468097012a288c19287c9008a00340018047001606dc6e08716864b06ac00184d3145a0c942e683ca88471e9c360873687e300340058003011a025c04a8a230452201c25d87e710a200ec2368bdd01c61fd400d8add1606319417f880509ce07f45f687e4864b08a40d5808d0096011434983f10ba611aa114c00d0006002c11484cd09a21f244018423001a002c001822909a2200c0468097012a130c51184cd0f9211b425588510076038c00d809d0fea029c2e7893f14a21ec40fa8a5884530034001800b0f3a0c9415481ab001a000c005830d1b8635943e485cf014e1fd41e387ff04521fa4402848f137e17cc34a86c909ce2c92192c00d0006002c1f5804b064a005428187c9008e011452a88030847185c3f34325801a002c0018047008a0fac52a88030fce0c943e483fd9aae029a192c3eb0006003400587e70fd20ff43fa8325014d0ff6001800d0016011c02283eb14aa200c04b8095011a012c428803b046e173451183f5096211b41cd801b158d0c96192815f0bd22bc2154c33510cd06ae309884d07fa0aa4428803b001a000c00584230956134426181ab1016038c00d871710be1874310886b067e20ea316c617106d108e006800300161e7404a840107fa0aa4211842d0dd2150c2b4461387fa0aa421184290096011426683f087fb0aa421184290096011400680030016201c30983fd109a0fc41f984c70bb217344058649106d0ff600680030016201c4218613022e0ff230bcd5710c5184e00680030016201c417866f106e1b344058809109a0fac2368613102510f61d084b90daa13c4316843d0905184e25c84e1055217a430b86130c3621ac42f883b09e20e841008483149a1632404c2a9084610a4025804509a6) (ReplayFast.packedGroup 6 0x2844a4897d0cbe087446240a192fa15cc32f88c50b6e030c0138981002e00942e984c70d2a007c3498205122618cc187823101a6221c01d8109073604c2013c0c30d42192c6b080268057139c5b440278c4a244c32580170cbe19bc06186a106820cbc45388fb004627bc144837300560884403802701421c32015c63913ee071c212802b092d0dce4c280c3065e23ec1a088a70c4a244c273865f118a0a244be85f30d2a0a3635488111382057c0534289802e19bc14487eb124209b430682c1013e0a32168c9ad0582382a144c0170cde008c4f783f302f61b3410d80a0802f005c4c24113813e0a2a050c1c705b608a461d40178dae23ec4b8866f025a244c00b82890e32229c385811301420b44212838085a309f404f40a18dae23ec4b8812d12261c643378017114e1c2c089828901422764114428981861cbc36b88fb12e204b448981570cde005c385811301861a8461b8b650c72194419a41138cde0dd432b40278cde020439d40178dae23ec3378971025a244c06186a10682229c011801706e60df41bd8113004e201c61b814d16ca24a4040841c804f1b5c47d866f0512030c350807d051609b41338027186e2d92013c66f00fa05ec20e80270296053c01b8b8b18a10a2633786d711f6008c06186a105060a24190814d029e201c5b288f6822725c40968913002e0dec1be83730d1e1a340618341114e0c3c44386d711f619bc32f80a1022601f4019821b005205ec39983f90da1044e3378023124a201a050c66f05262b0c39d401792e204b4489830f110e038c0618341114e1b5c47d866f014218e427383af014219bc4b88113130204b448980c30d921a541a088a70dae23ec114814b02fa0dc415c8017061e221c071865f118a1dec4ac892b10b20bfc10181f7014e16ec11882d100ae093439a89f50d6a040c29481a285a318dc2dd812d0dfa070c57d879913ea1c843f78acd05a1028600b8971022626040968913061e221c07180c30d921a541a088a70dae23ec337865f118a25644958387068e00e432480a109ce0de417f81f504061c6c5c785e915610de61a3865f118a1d2c4de8676802f19bc36b88fb0226260406186c90d2a25c40968341114e008c489830f110e038c32f88c50ef6256449581a506f20b6c1ff842504ce05340b185e9100e0a2c00b81f504360bfc4be87530ea2170439489b7185635ec5dd470b8a9e071c16d822906be0e0a36bc1131302261406186a11ac2197c462842986aa029a089c4290e3202bc325862d114e19bc17681128853029c337871912e2221c22e891305da229c325865f118a030c350862d01c61cc436b88fb0e16140c1c383470c92268c59f875903ca26a433684291c251cee337802300fa01ec403803915cd1cce337817108163232398c65f0ba6171c36842e7840a06f216cc2e705b200da397c341114d197e32f88a70e330d04061465f8cde189448982e502ae1b5c47d865f061a0e2c32b83808cbf19bc01182db07fe05340b1865f100d1c360a68b328e1719bc21283ff0c3618246464707861a0e2a36bc32f01851b363378023100e05344908731009605d235dc5d1158116ae0ed85aa8d731b5c16146a384e603fa213c30b03a20e221fcc42708420fe233ec39919ed19de4d180a68cdf030c19f88e08caf1b1c06189850d2a229c01c81d506c20d7c1a3802300f61924273865702e22d7c18c89a7100e24e42f48215118a1aa40538b071021195e32484e7114e008c36380c3130a1a5401c83471c4e221c32b871b0bd21aa438388108caf034c0fa8b048c93229c01c807b004607540bd841d1c4e27bc4774639813e08a413f814b083918ce2b9823115be2fbc3a589bd15221ff2316c6250ca518ae281811c888713f422186f68c4b007c4c2460384021fb22efc1a10709175e0e5808c8b1f1b84594448180720c7a161c2c5058511e60fa89ce8187260c23c897101862e540968a6e818711e44b880c3025a2612061c479130626144b884811226163c44380e310b225646bd80c28b1f1abc187846d12fa139c2c788e100ee047434f85d71292293c54180a7130223142b9867d02bd175e4be84e70b1e23841878077023a11b41d084af09061e6c4f88573014d163e23682090b1e252425787b9014d163e5278a83014e260464488c48903244c357884f146233f430588e118a2143c24044799306261400f8d9f08f11626265858f15fd11e600f89130b1211e45d145cb865604722c4ce2111c22804240c33d114d024e04987da88fb37c4053442992260c3456f88c488330c3420bc9190813007c4cb42a9879e2d046e9889c84f701645874153868236ca073c2251382314a052c32f02a6240202fc57d152e232c0de88cb1aea15cc2be8a9712ca219402f82ff043a1d2c3a889bd0e0226dc722828480bf232c6ba857d152e017c2b983a10b121f344e089fc80bf039c46582311aea15cc2be8a9712ca21941548701136e1edc55b87d9050a1e5c2c4847d0e9a09ec05287590bbe1064396805f0d461c2c3bc86028553039c4658d750ae615f454b896510ca1d744d182850e6a1cdc4e087cf0e9a11f43fe86bb132d0a1611883071346061c55b87d9052e029438641bd8462042418b40778a9e09540e58228809324040c78048801f003c13480230901012648c8077132a01240a980148333)) (q (ReplayFast.packedGroup 6 0x2c02261c00115f5096e36f825a898333cc183810910ed12a604c894082cf059c63a807b0071123622e88d288ff073401b446b86da077c00b4313866e0c4c1e443538d5e0ea41a985df0a85119e11086ae84e3311c13843098d920c22232c5f308fd0dae0c0836a82ff06040bf4461800215da143c5bd050d117e36f858884f712fc13d422f8b7608ba22dc5c50b3d049625f8124887b17dc277430b861616aa21dc6e7149d10e62868bc883c315140f044378a8a149a21ac5450a4910562a284d4881f151423343f98a8a11aa1f9c5450a7d0fae2a28540802f15bc00b43e18ada005a1edc56b002d0f262b48016877b15c400b41df83be005a0e6c1cd002d0ebe28480168753141c00b437d8a0a005a0eec1dd002d0dee267801686f3159400b437588ca005a1b9c567002d0db6230801686d3117c00b43538ac2005a19dc563002d0ce629e8016866f116c00b43138a22005a17ac519002d0b8628b80168597145400b41d383a6005a14ec51b002d0a26375801684d71b9400b4253898a005a110c513002d087e2688016843b1ba400b41f18986005a0ecc1d9002d057636e801682631b8c00b40cd8982005a05ec42d197102be37082f309c1020e26680168003029c04180cd015e22fc188800112ba173c22e890d017a1b9c47a821e817b25941888439087610dc20a801712da376c6f6882912861ebc05e863f12a90006041843b086e10d42b9800112ca17cc2d98ca70d9225b2000c0cd015e22fc5e78001179e005c2ea83110dce23d457f89431a7608844aa40af819a020c21d843712da007c486830f015e25741e485f30bfe259446d832f0dce01dc08e40af819a25b400f890d061e020c05789430b7a10ec21b8131104e1edc0f841318d4210e421d8ddb0672005c36484d11a7a2592057c0cd010608740578131002d02be041821d019a10e421d84370a8a25b40578ddb061e209c51687b70dce25942dd81f0819b020c44080cd02b9087621d84370ba617344b2895d0be60f220aec017087210ec21b80251bb612d408488290f5e2baa066c88102ba03340418439086e12ac26184cd12aa250c22e80e3043a243455d88bf09fa0c34450832f039f01cc08e40cd8dd203320aec0cd110210e421d815d1b8635942e789430b621e4c4ae415d910204241cc8439086e22fc1188d571a8a0c1c4a184a90eba241433d87b713d22592066c90d003e25b2041c0cd0106250c0ae84b7110105760ae81cf0263009420a8130839f05740418943019a12ac4b481cf095e25520e7c6dd0a26295c4fc843e82bb020c4a180cd0966005a041c969010603e445f80cd095610ec21b823102ba16c42e985cd0b5e25944ae87e3040a1cfc1ed8353061e24320aec025148a04c600f890c810703342558969110204c40418a29004a007c48684b1061a255445f8251039e2572041c6dd087610dc2d885d90b9a22fc4ae85730792081404185e90fc61d544d882ff01c62552098c0cd096a005a066c969087210dc098895502ba22fc06680f91102117448686df061a370c00b82f50ee20d1c16e88a081f317641708772819b25a4098895502ba22fc4a1822112ba173c07c845d121a1b7c1868a2709aa29ac06688da844310ec21b84350ae616d41d08cfe81f325a4098895502ba22fc18885cf14c603e4000821f9286173c20a8025002e37b421e896482bb10e421d8437081e1eb43db815d128616f40f8415d8872103c3d687b70f5226d4236815d121a087c4408c6509ce2e8a10fc43b086e29142d881f1846216ba0aec12d12d904c64b6896902621b1c0ae80170d9e00044b281f10996131c4408943043a10f445f421d887210dc21a805d0b7a0f843bf82251382128433d808283e307c445f81cf162e25720f8c5d51625073e21d8437079206462f4884e826325a4098801702bb25b4289801f17462432098c9690a8a057409887bf044a139c4b68439087610dc21a89a5143104c6098896882bb2e8c0004131887210d42ab8c250a8a03e4500815d114103e636f8000819b0cfc19e896915022282041c437087616a2017c02307d5000622e8017123a000409986cf005e020c48a8253019a22dc1de84c70732073a066c017005e04cc48e86cf0106245412980af047e0c4a041c02f026602bc04188a3043e234c3c48023000206444008b2b0779020e017891b026617cc48e8695015e21e419f80a7002e247409986cf1082243431b85b30a5e06bc5858c8106b20cea017c6a10266005c000891d005e0cac19e811d1132148433281ef122a0a7445b81f107d500be00b891d000202bc43c88d3005e020c08e80c3826602ce3678baa8107148455286b3066e0da2017c8d30002247405780170f7a00bc1b4850b0cca191c5ce80f91882033419183a9063d00be00086b30a3a142c532880f01660db4147802f010602440478363063902ce0008017015e247433281ef122a1acc53284e710f222640d980db02661b3c05982ff0ea61f1c09440b383ea081455f88b7016609ac2d18494814316746ca40278d7e1af41ac8aa6802f029c00b80270c59005e05080271302005c32f80c304a2009452782ca8187009c4c080a10b8e005c32f88c5004a007c4898a4915fe221a050c0170cbe2314061897d014225240988205046217740818d57091a221c02684cb02820c3c3e9413181a6) (ReplayFast.packedGroup 6 0x64643a8227064a23a4246843f001622cc47580a708ce08c432585b10d9e38bc1f085cd0f9a238c0c88796864b192c43a8227087e002c459868911a623ac05386950d9218dc11883e51c5e31cc2e68827064a238a1f2c0a711d60c3c2d884cb11aa20e40ee830911b21734471862f09ce0f9424743098c6e1b2434a83cf0b5e34841a3835907120ae4184443f95fe1232113c87511d61284473825d044e002c00f88d3043a1a5436384cb1166029c21f87cd14c2238c24a83b50d4510fe31b8a9a84bb23a44e688ea844f03cc0f5c3411129002e47580a70016173c47185d911b21754473801f11a638bc0ee821d03d6237c2b9800311a21a7c2368de083d7087410f83110cd203cc44a834111d202be110843e8017029c188868f001623ac4e6801f15061a4c46988d9099638bc05783cf11be11b467788d10c7e238c34f87af0ae61ed2005c3110d1e029c474867d0d12234c47586cb0d2a002c46f8aff09960e6437386a311ce14bc03785f30c6e16cc640844507ed002e475857d062213c400588e70876236472184b908da14bc0f58482801713c434a86cb001617cc31788d90d52089c037881704ba1f442ad467d91c6029c47483110d1e009400f86cb0d2a14bc469867d15062bfc46c8d3b1c5e237c2aa82f309e20f5c11287bf152519f6012852f0d960e6435186810cfa01bc58488df07ee0e6c278846d095a111466346a38dce1a4671788ea8d1f087c349868d843a1232344c01f11d51286373848c88ff04c4250847f071112860ef8131071111461e786370d8a20a441387af0f6e128433d84508bc719cc33a85e303c919de29480168cdf00d40a2461d8c3a182c008466580c63732129c1dd04a6051232fc5730b6a377232bc98d1bda2622328ce3511611926037837b028518e671c87e887c314bc35a41a188020cdc1f081a10a8518ce197888e8c5b0c2c01c44cf9836133a251c8ad11ce18e4480447588ea04342514629815607042ac44a78046129a312c87710e22bd449a42df85be0f2a0adc4f10f361efc58180ab0ab2056c0e044c98992266a303c2190d7502ae05585588bff221444686e10d5a1abc3038ae08bbf1eec2ac45dd80de13240a240ab8156155a2a2c1210a8a048a2d5c20301be0bfa12bc21d0ac502c62a782e5164e00e405880b705160aac12b45a982ca0ffa1bfc6d506fd168e03d848088cb12ec27880e31bea1c0c57e437f897613c407182050be611941bf8df4840f081c5db43c380ae0f0a2d0c34713450bc61cb82f1029612022cfc2210d55093e1fb841f07e9013e167804f049d0f961f283bc8b3b18dc60586590b1314a422283c88adb00e418e456b838e0d841c344a587520b8441944378bb2020c349440d8c52103421b43e7832615aa014c56d061a230c0538231061e221437384a5005212ac08483070ebe1ca400688a507ce237c19f876912f10f9e4bd856d061a230c05384a5005214bc118830f110a0424183875d0f6e1d6c41286e70d220f9c31887590f9e0bb433685e90c2a1e5c4b943e78e9a376c4b98e5d12f100a6252856d061a230c0538231061e221437383990d0e04246ab894703ae118c1f383f5009a01c4014859712e616dc2b843e78dce15b4187830d014e0e6434388851186355c4a381d712f614bc08484b504620c1c3af87af094619ec3ac87cf07360f9c2c483b9196625ca2c4c56d014e0c3c442830d1186355c4a386e707321a1c0eb8459021212d411883070ebe1ca400688a50eb620944bd8a3d0b1214ec65d89788b130d1c1ab88f9186e249418e86a310651296053856d061a230c18788850dce12941cc86871aae251c2c1c36903af0fbc1fb81d71915129604184a48aff07641c34571942a1f622b6c0a70dce192c2b680e9068e0e0c373856d0c9603a41a3808d03960e122b6c56d068e25ec373835711f2140c452833d11be0bb41c1456d8dce15b446185d50d2608f4373856d118617543498571114a10542bbc1d90afd15c6373856d1186175434984ab110a34fc3b681a50afd15b6442897b0dce15b42e98693010606bc4d186cb0ebe25e4394865d0862237c45285030adf0cac47c456d910a251c2b68973050f0814143456d8dce171c34984150ad90a1e118828714260c0a2b6c56901061294442456b855a00da2b4c21f0d2608742b3c911003e25ea2b2c3670aca0d0461c89788acb0d046d145638a9e0e0c0ef80388a830b943398cc9081e02fc2bf44a795aa008c0ba817b029a2f521f9c4e307e501863ba8060894b355c4a34407880e244434481ee80a70f3c22687870f5e2c8425284a700a611d429886f5099d101e20385410c3e0cf4469440788ee096c2a0860b080d151605181c2880f226420386ae8a8315142a0456188da12bc242454583de1a3c3488a690d55150612d86ac850b1b3c674400180020a12276c00109d913de00084f681c30004070401b8002006a15fc001057d0dae000836a8a7f0004361453d800226ca122c001048900f6000803c8a4f00042d041c180020702292c0010b05146e00087448a33000458e451780022f4228ac0011b2d144e0008b9e8a23000455e435d80020d720e1c001038514260008b8e8a0f00043884505800230b227fc001141113f600084fe89df00043c644d580021bf2268c0010e25133e00086fa899b00043b244c58002))) (q (q (ReplayFast.packedGroup 6 0x2e4a12ec1d7094238dc01e423996c217043e7825d0b1a30ac14083ac83af002c0eb803d018e0a34474422789760c920ebc8df03ae23641a582271165075e005834b0472239c06388e9007a045c2e984c711d60e64365834103ae22545d581af08b2118c1db811d068e01c461b831d124a06ac139831a869708e447380c711d200f4005868911a60c3401286cb06822eac31588948473031c474803d001620e425a81090472237c192c01b121108e634488d3064a0c34459823911b2031c474800b022e094405388e3046229846038306864b08e446c834b11c6173419243c98d2a362c585434b869622cc01e800b096a029c012810904622ef21a5c23911b21764192c693098e237c154c0c711d200f4005828d91aa20e407088ea84bb17cc2e286d513521f3c4e38b61185623c460286970a3108e61ea864b07be00f20fcc3cf014d031e24681f9112a031c350825d061a0b744758347007a002c6ce8238818f07e444a800b018e238c350825d007a22cc5ee82399402237a0fcc00b018e238c01e80db03f222cc56f87530e5210c20fcc30d0016036c01e81b306ce1a8412e84b508621db439283470f860e0c3578a3309ce23ac3678128818f1a8412e803d0016031c44a81b30472173c0128b130956042406d8a0d068e0d5c08e8ba3109e2d8c0fc423980161a8412e80c7112a00f408b883901b608e41288565097613cc00d8c62847322cc11c800b01b600f446a88d90e561c8439389bd0e021e1405384bf00ba15f42de823113461e9c666834b052e07d40fb820309860f0c6f1849f16b508e600580db007a235441c85b10b9a029c2e388d90462239c02e84bf0e5633343908727020e04144de870113461e9c1e1834b052e133a063c6ad0d5e143c0fc403d814e00f4474848d043a002c41c80c7095607c446f846d04721aac273801b18c908e62f480c703e2237c04188d9095600f4474848d043a002c08482a9051a238a063c03d11d2123410e800b004a042411c85e9064a238c2b983c911be12c415488d9018e2dbc21b88e7198222ca1e4c03d11d212341b4c21d08cd0c96246803d11d2087411c828d83f20ea43574239807a23a42468367140d07e6305870e818f123418688b3040a00f4474821d001606f423388de807b123410e80c7007a07e4349823911b217642e680a71166238c10e8324847300f4246821d03f21a4c2d880c70016089c45985cf014e238c2f98573004a1a543648637137e0f3c6538b1b0fb6111429489c713ae0f22113c3fd001507e6063808311b2123405385b9079e07c446f846d09560d9c0058839004a1a54364863702122f4c24c84e901c614e439082350682151204ec01b013900f6246800b061a22cc01e808307fa23620c8c41f077900f601e80a7091a0c344598d57001500f6246830d1166031c00581171072236405382310322094401288df0d2a1b2408484b101c631f43bd8317199a006c1ad803c8323123410e830d014e22cc06388e3044e0092086c30d0471031e473848d043a031c459830d0baa10dc46c810d014e123410e869303e2237c49f800a821b1754246821d061a1a4c0f888df00161ea44da86f70aee2252063c00b07fa239c063848d043a2364041836911b208fc473800b022e0e640eb40c78016029c2e98d5711b1002e063868d018e1284473825d0322237c086800b11c6029c46988eb09e21b1c0fc85e90d4613c42e6859308da12b42c5839b18ad07e631b86950d522a6c408400b818e0974475869510ea064446f84f10942239c363800b116617cc146410d818e097425086a106ce1bb2063c025021a031c0c888750016007c469830f03f2029c1f28e2f0b9a28b21f2c30f11ea33ba0fcc8df19ca12b418788b307ca103405388f503f110365d1884f085a10321f2c8e3061e22cc0e8838b05721ab42f4873d014d043643a80c7021a239c053819111be002c459823111d6007c469843b0d5a23642f4876f093d04364758875043e064446f800b1166007c469830f03ba1a4c05385b10c6e08c408688e30b9a23641e784e90b5e057e08187e113a6050c3d780bb0cee1552086c5b10c9622cc41c857d0ae6057c2ed87e30fb60f543b0873f0f9e39142be8a410001031e05380c7021a238a192c8eb044f08c42f985c10d2a1b240af862f13821f7427387ef104a1672063c875044e087c06388e9001622cc46a8839014e16ec34488d3061e077434985cd004a08c418488d8844f089c47183250b9a031c053864b0d210c96063864b10ea0c9451683df8d22029a192c875061e1232113c0a7021b21d4063810d061e29cc469410d91d217cc00588b30e7a0cbc15c8c2f04aa0472063c875018e134c46c88e90322237c10f84f10956239c00588b311aa20e40538231079e16f40fc805507360e8c1ce80e7102204342e388eb0d2a2da42c9410d8d9623aa073c2251382039c59a85ad021a131202ac5bd079e08c423684830f361e8411289c101ce1e1459a85ad021a0f741ef857b0af2111c02a853c83f311b446c88e31c86352c4fe40c791ce23a40c888df10ea002c459848d014e08c446a8839061e10ec34988d90b8e009425783cf11c62a54280876f0e3e15545a08021018e17f42f781f90a6a14f20c8c875001622cc2658227087e064447380a70ba6171c46c88e30d12234c187855f0cd1) (ReplayFast.packedGroup 6 0x5a14fc409068226546d9829e85431e943aa845d123211dc06d825b0542262419e832d0016047456f82ff119607d420c80b085431b7c14fca310a55024e0498b9284cf099c005428b89e614bc243400380061382126c29f05420c0a0c4c18b03110706145800a81531a6c3c8402f805e002a052c0a50029028e0e080a3015209322adc10910e10d261a48a8e8197050c0658144805f0b2c017400184621d3410287e30eaa1d8439f800115bd0066308859e8003006400045418bd2187c2a0865a8a9b0f2c1c44541858a002a29cce2115d114c636f85308a6b024404c81e08a6321e400f88908a5b0574357452582ba1abc0ae829d0a4a21c4710852b867a002a292c3a905c2357a28ccbed001511ae30a800a86f7262c2e788cc85b70dec2354113804616a416d83ff0b22099c0a6816302260fc424b45118752351a091c1090962048a280c98d09a3007c48a44cf83a61e240458023075e0bd4732880083c7078c43844c9868e0e0a262c1d9075e053c2d18176894325dc2e289468427084c00544278212038c25882d4878b233409ac135076325442638117119a042412880a713160e6411882010b6e15cc1d889950ba60b7c0dcc57103721d621d8c23113ea1cd42e44329858a07f401e82310d310a161948284868b07c4165849284f30bcc0e7888f08ee02fc4a882790a5e0c341e785550f521eb43e787b7068a262c09586d90ee20f1421f88af155e19cc0f28426868b37945bb865e84f3029c2ea8ded1329073e23b852f017e254408b8aa9082a1eb40ff810d0f6e262c4ca89bf014d02fe18685d915061a4c44784ab098e04244bc80250a5e2a843d887050ec229dc54c81cf115d00ee1cc8367127621a436386e7043a36cc4cc8ded0a5e254405f824f111e042413a84b50cfe25e439084c71c7e0ed40268bdf007509d60d7835906b604242978637095a2aa433f89e70e421efc4128c2304ea149c16b424f8bb2134c584806f07660fdc1fc81db1c222a7c18540bf92a217644c5827912f20d14269806f017e0fdc12783f8868b0d14447427992a20ec413c888e8763131c2ec8b0900de0ec41fb83f903b63844076830a890f341c3d14345927621a4138c0e30a5e11b425d86cf14720424554801b15ba0d6c66187ad13ce0bfc2438c210a4a300c0dd87df104a1604138427992a217644c58367127621a426380a70d261b1c10e84b5175628e4084852f06b60d6433f87210f7e09d42688763001a09e41a2449f81c622d40828c6e891b25442e3894f014e16c436f80250462254436786370d5a2bbc2f482c50d7104b6096890b12a21b7c11886b50e6a0b0c577447d8256294422fc33f042f085c00543c98be60f2222cc631088b19cc664843e883f103444286e7021a131c43f80a7083e22242a6833f001510fe331840e883f175437386cb0b6a0cfc5f8800b0c621502206c36709e221e4186834110e21034256846d065e0cfc08e800b00e6085c373888d0b161e7c241839b15e5103644488910d2a1b2c278830d081a22342f986a91022206c40f87c7067e002c17284ad1525103618686e7080b140c0d8c32f0239025e04b81b108690fce29881810ab90f962988e2c87bf13d462643c3879e2a5431f41ff861a07fa1dbc59900150e7e34f83570e9227ac362434b8442117a19ac4f10d5109ee1ad8511060d014e1e7878704f6354c0848233046a014a192c9e100150bb6176800a860314742c7420786020f0c10384c286371a5440b87f3104a1aa432c86bd09ce16220e5c3eb033f023c0e5819f13a5025604a8814817f0fdc51e83f5017e19ba177c2ef00150bc63d8876113d90b7e08489ec805713240158a2485af1b3c63942398dce101208cc21d047102ce45488b1065e22bc05980a70d3e15cc36f89bf0fb61f3c3968df108da002c08c88a481671b7c186889f01f210dc43880b300490aa62d980a682331abc7108118851b24544c48973131622a43708a0084c714b4555425d8542098a0a0c13f0c0205020d6c25d035a002c14686171082241c485813310f2029c26381ef123a245450086c704f2057214dc4c7053509e631b8c831be215cc3b582c9057a09e43e687d70896207c083853f0a4e14ac56c428d8b4e0976488825d051300a44bb402d805a03f212ec00b051a029c12e897305123224461428d8dbe24420d6c1ad00160a2446189110d42368c014897704ba25cc14687f10f9e11f2146c00b005225dc4b985f7058a17145d1829d089a1984367897a851324443508da3061a01cc2b7425d8d5e0b5c356850f073d06b630b81ad0016097448a852102662ee4137c44d0ed6029a12ec5210d5e1a040f741ad82ba2802001c2df000506362a38658820f06b41ad8106830b0dec0ee8144820f041c0c285330319092e0cd83f28043186435840198032008412540ad8cb602b432c423983b20e2a0f5c5050a11075e0fa86a6839b0a241c28383039a0232056c0ad0a35031e2f982388017031c474848d03d6075c341800a807b16ec5b5400b83ae00f412e88b300161a8c053400b818e23a4005803d107209bc11388de84df075c47584a111ce1b1c01e800b098e0edc51c8bab068e0474492831d05e21f94137833484bb23ac0058117047e0aa446f828d073208dc12e428d83ae128447388eb018e23a44718281814e09ce1188a611386)) (q (ReplayFast.packedGroup 6 0x272c56b40e980ce192c22e81330dce05b443882390956131c442846d01ca13cc6e08484811b192c22e8133014e023411c84c705ce0a22046c45d011a25442e2833d113e2f740d640ab898e08e2046c3d50c96117409986e700ce2fe401480a7011a1804304408d97f20f5411f83c5035a0cf41a840678c9619f403385c70c961b9c21d830f15fe0a24053869319de12ac10f80250db20b1c30280e9026e02340be80ab119a2544434893b187e16f4118852f079e135c2aa87ad0f0a1edc67d85af0c8218f426a84ff0a2e0e7402a40ab80ce171c373843b061e1a4c10f86d915fe0b1c2f4856f004a12ac3258289022e1b2c34a84f10d52204440d8225103e1f1c6de84f10d2a1b2c2978a870ab202ac642834306d504de033830f0b8e1b9c21d86d90d26087c09b840f0122023c0ed854d05c60d9209bc0670b8e1b9c21d830f0db22bfc16386050ce607941c140e985e610fc2f18673079604dc54e406780ce1754188864b004a007c09986e708760434179821f01d215341e582f31b22178c034840f0806079466440e980ce1b9c086821f05e610ec2ea831101d20e2409b8a9d088903a603386e7021a087c179843b0baa0c4415a844480cf192c033843b0cf9019e32580670dce1b6c099801f0749019e32586670d12019c17b811d0bae0cbc4a888cd13320d5c07483c3014d175e197898a85ef1a2418785d704aa0bdc01c40678d120c3c033886d004a0d1c1ab85d70239019e344830f014e199c325828900ce26344a588c704620f3c377898d0a5e1dc4679862b1151019e325868905120c3c0538a430d1a19744a9846d00ce04742818077067a227a033c3570d3e019a32ec30f0cb91a36521830f117a0f7406ccb4701b1199e325867d043e0c3c0ee86930cce0e2a345c00500ea032a333c1dd011a199c0cf80168d13192c33ec45d0265175e1c285d704a90f0e25983c28cef084c2cf43f18b8e11ac2cf83f10b2519be2a3894a800316dc00046658a4a223a331c5c70baa231a32ec20507b918be41a8873044e2332311c5b705ce20b400045479aae22221eec65f0faa1e1c3e6822507420f3c38f84af08da155410f83dd0a8e1ee204ec4b708da02722a6c30f0a9906f643f81bd1179188636580248bc7178c1c4461f80e6232a30dc6af19fa37e41d48bac8c2f30543cd8c4883930724631461592161b7c4a8460f8b9a2b02306c1b3025231e470f46098c12223a1a8c89f06a221c2304cd5712a1165604182388b1f1b241aa44438d9217cc22145398b1e1652005c5390015044e089800a899f133c00544c5898a002a04ac095001509de13b8a5e835b09dc0d644a7894e002a0a3c1470015095e12b800a8ac7158c00540b18162002a300ca3f001512a613b84a885a30b44005416782ce002a03bc0770015003e007800a85b30b6400545f18e1a002a2e4ce2100151096212800a8a9f153c005441d883a002a205c40b00150ba6174800a87ff0ffc00544418882002a2e2c65d001516b64ce800a84b3096400545a98be2002a2d1c71d0015167e4e8800a8b3b3114005459996be002a2c8c27711b9008e011800a877f0efc005416b82d6002a2c7c96b001516365be800a8b132e1c005457b92c6002a0a8c27702a115de593800a8ae33494005456f9ab2002a160c2c10015159663a800a8abf1c6c005455d901e002a295c929001508a6114800a87a70f4c005409f813e002a270cb830015106659b800a80f701ec005407980f2002a13ec27d001509fe13f800a84db09b400544178c1e002a1cbc60d00150a0e141800a80fb01f4005426984d2002a172c2e50015021613b808485f309dc17c42fb84ee0bea148c29100150a3e147800a8103020400542eb8c42002a16ec62300150a4e149800a84c3269c005421b8c12002a10ac61b0015083e10a800a82a7086c005414985d6002a03fc0f700fe35e2039c41706ce054c039888d0292121c456407382a601cc1308989041e0b744ca82a185421e8a16ec34100e5098614f8072841f054c03984e1083210dc4a784bd0742098407182a115c62e8a039c419115a083c10e8073023a0cac1b3855c841f054c1b38419041e36cc16e8997068e3672107c1b102a60d9c20c886500e6089c6d9415386ce1064144820f023a0e5c3638db31b1208740a981af06820d1c456833f06ce002c51981130701054e1cb83670292054c4564397841e047420c8073115a0a241b38049109e0982107c20f065a22b2107c28906ce0cbc1078994829322341b381491b6614aa0a4c39702922234197811d067e10640398367001628cc0118441002a00e407886650d160c2a295c367083201cc193811d065628ca217c21f002e0f6c2108468872f22340e884190512184c07984cb068e0c2c09f81451262033c031842e8293001420c852b1732157c446832703a203ac1728149072d157e20c852b05ba0d1c039811d132e0d9c6ce832b0abb28cc08c452b86ce36cc19f83671466002c6d9821d08322194197811d029a0ffc1c0836106be2d7c07582271119138622e8152890f24640a984098812265c3d180e50f361e94112875506822654297848711962b7c19e8989093b28c400544879506029c2aa894e8813102414f898888130874187821f0d2616c40ee80e5014e017c541894f07421c5c24e84af079e1e8429487851b4e) (q (ReplayFast.packedGroup 6 0x15e02c830d00ce0064325828910e6038c3178add005f036417f40198032174c09c80aa803304a434482ed027209ac033802f0b8e00642358677014e037433a837500ae0cbc1a083f1023a0d440a6848080af00bc2e381290d120bb4135846b0cea0dd40338139014e006406e832f068204740e48892805f04643258689005e0a2407181390b4a015c463809d1179015e08c81290d12192c017828901c616940de846d09620d9c0ca8bf9040a247c2e282ff0212278c0e6874b0ea60eac18b8057068226f4394822d0a120d6c2a2419582320ff44a5402f80ce04e405381290b8a09ac06e81f1005e06541658341112500be0338139014e04a42e280dd03e20cbc1a0811d005e0d42094c64b0cfa04e409485d301570e640554129814e04e40948b4706ce0cfc08c806701ba076c46388bd14ea077e0d6833d1125076e0338139014e0cfc06e8129168e0d9c08c81db12960cf417381ad06a1076e08c80670b7a01742a384b7079e15cc5fc8beb00520e6c0f88221091d07364a8809d1315072601c857e837b263404e895282730164325830d0cf904a602c80670c96171c22e8133061a029c1cc80ab00320cfc06e40198b8e09ac325845d026601641868399015618445fa801905c20b1a055c26b00ce02aa08cc0670a4a223c19f806702322214292888f065e0d04312834510e1046602c864b00ce224400f8133061a1494447826b08ee0464176832f06820474438856b03b21594262816700720bd403d80959abe09b404a411980ce02fe292833f111d02ae0418582811b04e43d94059814e0094033811900b202fc365808d015621cc297864b08ba04cc3738231069a14ec5ed811d0a0621c41a182ed099102ae325845d026604640338059004a107c373812910e2140c08e8331015504a61a080588233192c22e8133014e023402c81bd067e0bb43738383068e0a1c325845d0266029c0468059004a02fc365833f05da1b9c1c581a50232072444984f902510726325845d0266016405f833f05da1b9c1c5806702320e0c0c981e1016e02442ea8d90837b06f40534129897e0f3c08481290dfe2baa0dec1bd0cc6009402c80bf0d961a54046864b08ba04cc3738119068212fc1ea8893079e0424179844515d618c46fd41198c96117409986e7017e009402c86cb023106f604680670a8e06f419f8058837b192c22e81330dce171c04685bd004a016405f86cb05da11ac336863117e106562478647078e100419b8313032a0ef205fc0590c96117409986e7065e073408e803903be0b8a046c02500b2192c22e8133011a08e42638289017e13c437386cb037a038c197811d0392069417141bd8c96117409980590d421b9c0338633068204742818870834320c444d80e0811b254c02c808d0d96019c43f864b08ba04cc3738341113e0466281810d97560472046c0590c96117409986e7080a0232055c64b08ba04cc1768118811b192c22e8133113e0164373834305da158c5bd40598c96117409986e7011a02fc02c89510156227c02c808d017e05f44a840ab83b20a7460f81cd1936068437c4059811a02fc325845d02661b9c03380ab021a029c02c80dd8c12233202cc64b08ba04cc37380ab014e01642be808d017e019c29280af051212f406e417d867a1712092c609014d02ae053864b08ba04cc046805901560234325845d026607c414484ab00b21b9c06ec46d086502ae32581f10512019c44788690139016604680bf0c96117409986e700ce029c05585c70d26009425581f10ade0a24677888f10d2254449f83cf02121ec4382876101c6109c182812100b20d6c1ac833d038502ae04680bf1296192c22e8133014e1b9c4c580e9115202ac0338546817f192c22e8595026502ae325845d0266029c03388890dce231c331810d05e610dc25581f112960a24084893f079e03743d882d50e0a0134090825f1b2206941588388811b192c22e81330dce019c012808d01560a2405f8e5d111212ec07488a903660374084852f08a903a660f864d0d5902fe325845d026602ac1448025014e1b9c033888f09760424297827915420bc446640ab8c961174099808d014e009437380670156223c4c588691276171c25a8693098e1b6408489510c120f3c4668aeb05e610fc3d885e30e0a1d8418281a5024a048418385051ade035459640ab8c96117409986e7011a029c03381bd015602fc3498b6f0b8e19ba05fc08d0c96117409986e7140202fc1e986ab067a30c205fc4c7011a06f4055864b014e019c285848b0c9a1a142c9866e8157192c22e81330dce231c3318a70811b0094325845d02660234074817d005202fc055864b08ba04cc01481bd014e22f41e781cf896a042457587b10e0a1b9c5008431112506f6325845d02661b9c03385d5021a0bcc2638a01060210fc2f185350bc102fe325845d0266029c2b986e701d2023401288cd0baa0bcc05f852f12a216d422c8b1a82fb03a404680250c96117409986e702fa073c466417d81d202342e280a70c961174099820902fa11dc3738067082a043453a81bc82fb192c22e81330dce08e419e823d041904de3a989cb0f4503a6046864b08ba04cc3738067111e21cc08680e908ee08f420a40e980ce192c2ff408d8c96117409986e700ce0234447816d014e1714438820101d221fc2ff865f0faa) (ReplayFast.packedGroup 6 0x22a401782731125025600588ad014e22c431b86c90d2a007c04a8117005e224c2dd883104621dec06286510a5e31cc1f085cd1056209c3df88110ec21edc01589ed007a229424d810f09e218a2062c02f112608c400f8899001622b42dd80b3113620c410f821d03ba1a4c18485cd113d025603f802f1126025406285cd06a1031610e80b3005e224c349808306a1025601780c5114a094404a40c59162068443840b3811a0c3c03f408d805e224c1a888b1014e002c456802f112602344578273115217341188871106209442ad88a50962006c660831701c611e2046c02f112608c400588ad0c6e007c44c88710dbe023405988a904a21274452855b03fa0c5a059c6df07aa00bc449862308ce2292046c01f11321b7c1ea800b115a18dc0178893109e2e8c2f4808d1152188c4e285c91c51023600588ad0d9e21c4017889b10620944046406793521f3c4e382ff11e2291c354402f805e0c3403f402f80fe029c03388a9001622b40598897005e02ac2fb88b1043a10dc44f89bf0fb61f3c3e540ab85ca095a04ac095116100be01788b0812b002c71a402f801622b401781a7113d00be053800b115a019c45480950be6176445886950c6e00bc16b82b91046209c3e787b71b262ddc5c940958bb2019c00588ad0166225c44d8831115e289c36f8003004a131c05388710d9e023613a88a480cf002c456889b1062173c033807f1162001c367808d012a229445780a70ca2291413a8870800f0c342e7821d086e07fc0f88af314a2001c152409580fe0c341978897067e0b942b8807f061a173c033800b055619446bb856c811b019c00582b30ca101fe44c801f1161019e10b88b10b96084410c87f7042e007c44c805908be22ba02cc84f02a21872017c6950be62c2a014c33f00ee2dea00cc205018d002e325867d004a002c04680d9003214841e9401980320164014800b02ae0d9c0468477005e192c146820500ce0424062812480b3002c0338119111d006600580d905da019c02c80190dce0c3404681570d9602ac197811d0c4a008c089856b0be20fac401843900fa01fc04a40ab8016036400c86e7011a06bc5d580aa81b30cfc005808d08ee0d9c0d6806700b200a41868135111d00be373808d00b20c34033825100162c342e3802900320364448887f111e14bc34a86cb014e08c4377834d005e130206cc025011a0164186806704a2002c5868029024a042437385c7001600a400c86950d962eac08e80a713da1d6c412802f867e11ac09c400b811a00a402c830d00ce002c1288351001600a400c802f020e029a017c08d00b20c34033825108ee00a432580a70bfe0d04304400b811a1b9c03380d9021600bc19e800a821700a40538019020f0424218875713d90366033805900520c3445488490ab60d44062c08d0052174c26380a70ae608c44f683990b6e06e2046c0290032019c3258289011a031443880d917ba22a206cc08d018a22c403388710c9600641448e5d034222ba062c0d90c96006401482890dce0314071810704ca07d40fe855f05da00e42128386820f192c1448019018a12ec07180290bd2041c2d2846d17ba006c56e8a3b18ca0bfc1cd84e703ea07f45d183251315041e32582890032031425d80e3005213c419f80250252041c34a86cb00ba2fe46fa861716f2127c42e81f704061d6439186f3178207aa083c0190c960a2427880c50976038c014802502521a543658df50c2e1aa45bc820503ee080c408881d102e1d64391885d020e1e7c5e0850906b2141a062c0d90c960a24373801900ce224408c888f0d2a13c4365833f018a21fc2e9810b0bd2086c10a86a91abe20440a7881f07fe189c2b2410b85da109433a856508c600e2062c0670232223c19f81291112042c176801911221b2c325828909e21a5406c80290dce12e41d080c50eb20fec2f484250aca1684053413985da10943368b510ac904a617680d90dce019c2e3846b084a19d42b281670072108423182c6821701640338119111e0cfc18681f50b3e2dfa06cc067023a042c06c863302331b9c033816c81b3009408e80190c960364144410b80ce00643258289011a21c445880d986ae3672046c01900ce192c144817d005e1ce432582890032019c0be802f00af12ec434801b0f4500be1a0888e8053016418686e7005200bc65d88cc805f0d0401485c700ae1b9c017833f0add00be19f8059061a224c01485c70dce11ac0d882ed0226159401c807b05de0984205841d0a1a3042014c059061a019c43988cf0dce00640178029011a23343658341067e06bc5d5889301570bb4055408d80b20c34017802900ae019c4398019117a233c0fc81ce805f016418688c700ce21cc00c8057117a12fc37380e301b2233401787530ea21d544e589b715a237f427386790cf60f4c5a386b10bd20232017c059061a231c06c88cd00ce21cc071864b005d036602c830d00ae22f41d0806710e6038c00c84bf119e1b9c19f86950d960d0465282ed18b20cbc44987a50bd204743aa842505fe15940fa855f0071015e02b85d300b20c3441a806710e61b9c00c864b04a20a2425880e30c5e006c085405787aa0164186806710e60d9c02b847701b20cfc0ef83b081b30164186806710e6233c373801905da171446686cb068206bc5d5889301570d1c08e8113070d))))) (q (q (q (ReplayFast.packedGroup 6 0x34c33440af89661b3c3a587530ea2207c3e387df09d902b607a857d007e0f5404f802b047e0094265801f0016029c2ed80ad0d060c3c09a80ae815b029c265801f015a289c09ac155026503d604f84cb005203d409c86df026a042c24e4139807e0f5404f84cb005608fc01480f500ea002c01281a7132900fe04f84cb005600a4005803f01ea0c3c09c895113160ed42e683cd07321a4c0cc83ef07ea059c10e4139861e132c36f8a27026a0d2c2e6848c826b042c2e486af19fa142c6a340f5804a007c48d81ef0a0100fe01f80a681e7033c191403f813e00ac0148025022e15cc0798637198200fc00040f3803e002c48c8613132a0d5c0c7884e813f00ac0148025003e002c08b885512f225dc488809f07aa291405385cd0c6e00044b9409f8052009400f8da312f200ac053800b0942251c00f8911061e25dc11f8ded079e15a42ed8329093900ae0148025003e002c30f802b12f2368c48888c3061e029c07c89471bda087c0ee81ff12e626fc3ed87cf013e03b6172838a8057002c30f8029004a007c265802b123622dc0f780a701f20554056c4cb02ba02ba015c025005200ac017800b0c3e0c3c07688cd015a029c0798a8305ca25441c58ded03b903b618784cb0016187c36f80a706d233f435786ad0a1604d407c81ff01ea000c334811d01da0cac0b58638826b304419e84168253195c4a540f3814e0c3c014803a815b2334053830f00762334053800b0c3e2bfc541837b14fa2542042ca8312a100ae0148025003e00ac48d85a7122100ae00f802b0996021458888cc810b03cc26581d1061e007c05385dd010a06b405681ff0cd102b6187803a810b074418780a705ca0e2c36f803a805725e46d188c3035a0b941934029804a002c01484d30996087c4a381a712ed00a6012801f005600a4488808505963252042c6a11145011e0c580ac805300ac187821d008e00a407a8a8303fe02146e84047808e00ac461832f023a0cfc055404780560874187869303ba0094023823f005204a40538947124e215418786930b6208c41844129804a029c2e6827312e500a610e830f0d26077403a812907da0ef4165802882530614042c0f3005101d610e830f0d26077400585db155a0214076807502860454047819f085d01d603a808f01760ef400b837d0a8502160ee8253092601d41be808f0176150c00b4047803e002c08b89190ca60212015c025003e002c08b804702a200ac48c80858c260c3c1ab8139023900ae05380850c42009434a801f026a04a41878915116e16ec118868702aa00ac1f088108253009431081350d260564094850082b3009431081350b9a04a40aac01f03cd02163108025003e0c4405380850d2604d42e7891482a3011c350802519e2007c488830f02730cfc03b409f801625dc0ff80a71be225ca023c6a1004a007c00586ed061e027c6c2832f023a055402380a70732093c09c4047803e361411f88550016188434a8973008e054440888171032270440f87d10fbe029c31b85b30ae6302c6f8899f0a6602b20aac0250d42002c376809f003e3614197811d1186029c1878341005e07442dd86210d2a01fc51b823110560d1c39f8381063e0b0c0a5822882a31a541a086a9067e00bc27381d1094d05061ab8a36827337b44a3409f8d42002c37681170272184c1a381410362002c19f809f04960d042d4802f03d230dc61a4141868e1a8400586ed010a0c3c01281cb06ae047404fc00b061e0cfc1a0802f03a2325421c851f070230d4136809e827304e43108025026a029a09cc6a100161bb40428139061e188401281290c3e24dc4328989014e0544017815f07820ed44a784b3079e0554575810302b205020b3c0bb07f1057e0058aad092a056607680a482ab16f45f8863d0c820f3c259852f0d2a1ea43d6822513ce1e143df882519f615642ab8045088e13fc23981590e29054618780a7001603cc0e88d4f028a040c02684950c3e0e6c1da894f0b7a12cc1e78d2b15d504a609c8155004a1a540a8812882ab0d040aa802e82a318840a8802482ab0c3c2fd85e901e607446a784930a3e14340af807d001205c4205815482bf06c401185f101fe0eec3fa41519022207c03f80a68273139c27c8c95005d04a631086a8810b002c0128073010a04a42fd8341065e00bc08e844101e618b2094c6210d2a1aa4053800b00e61884408881f00fd021618784e709f204a44ee802f01e607446a7830b167a04540678063033a05cc220842b010904d631b86950be615cc2d981350b0a1f343e8881f102e1fcc35e818d0d5104d62f98695073604a43548b75079104a627384f9092203cc01740ab861a02aa08cc1bb0c86049a085c3330215044e500802e82170cf40d6802e820f002c30f40d1859600ba063c1d9005d02ce170814680970534492804b06460344133819d0b31025657b888e811b093432d8295052e0c0a03fc695199d00be00588ad11620234367801f1132029c31b802f112616ec03f8095115e08c406383e111521fbc2a0884e811b22c400f8899012a22bc0468369114902360598095115e22c400f8899001622b40538637005e224c2dd807f011a087c0ee8a270462031c45485cd113e1bc406cc4e902be00f2063c2311afa3384578407f812a22bc36f807e818b1b2426e4095814e002c45688b1012a) (ReplayFast.packedGroup 6 0x26ac2ba878f13b6144c0c384ad1541008e2b98027104a11b43ca4005852e196a000c0030052009400f80050d9e000434a85f3066a204440b88191382207c3e887df014e15cc2d986371be229840218c0b179a040432d853304ba114c28d4001804a001400080a70076008c2ec802a8077134c0154023803e246c187803b0d250006012800300460f544668869022e029c31b80008047233449d8869000a0094014800312a211843c085c109720e8422683e300b61f043ac80230c7618d403184d50a2e240a031c6cf031205fc688402388c21e042e084b9074211341f188230fe21d6410286cf10fa33a413185eb0bea090c15f835b060500160128003003e002c10f800512360c3c10e86930046029c46688690afa045c31b85db07aa0002011c025003e001448d8023061e08740ee80ec800b008c012802900060014031821d00ee06c2031c0250052000c01180050d921a5410f801f1146074c267808b01e2179c27381451216018c1d083d1116d00163648695043e007c188830f116e0d04017878903a6133c03e808b000a03c470c84e707a20e844858065022a04f2011c33f004501ae0e9802e8047008c053405995be034c0a289c9027d008e012801f12360c3c10f821d0d2616c40018029041217dc31b89c507ba02144664003804606fc10f84d3095600a4012801f0016045c0018865129e121c05383cf0a5e00bc31f822513ce1efc412803f132a1a5431084f1190a0114314403f8dbe03a2001c0030052008c0df821f09a612ac00580250d9e00fc36f80591296344c226852f00d6047419585c9141e0cb41eb802f09ce307c35882dd1a8d01ae36f830f109e2e8c03b85e909ce0b1433087f90aad016610f80250052134c05385bb0d421b3c6f6852f025900fe00180290046087c2698025014e00fc10f84d3005613c436784ab003e045c01388290f5e1f1c6de8341146e0d641ad852f0c5100fe01286950055009e31b82d68007008c10f84d30016000c02c894a8007087c012800b0c3e00a40df84d308ee029c04f85cf02561a0452882170006172a011c02908ee009400f800b004e00fc28085cd009601ac3768683014e0e6401188b7025601bc1fb837906e60cec1b68649019604540678801013213944f98a7b05f60ba2011c025003e04cc01484770096246c36486950e1228dc1a4834111da00bc2ce81d300462004075814d02ea0c8c1d7807e80d7009400f8133005211dc025891b0d921a5454180a7116e0d041aa8709146e00bc47683470b3a008c50d404b8b9a096c2038a2c807f009c0058025061e012c10e8a2d086e173401f898b00d207741c2838b06a60a9c25482db006d01a62e480b30a221aba01fc03f061e087451680a70b9a10dc46381dd0159012e0128029004e00fc025892f10ba0c3c053806b023a01d401781d100d101d629784ad0c6e1b3c3d1828b036a1e6c3cf81a9103e1f0c16b8a6d18460d64293406b814e0094367869f0bae0d5c51b80f9118d01a6034836106be34e4634404b8d9e0c3c00585cd014e0e645228637049e012c466852f046216ec1cf86b5023a1cd43cd82c30f4600bc0e8859d004601a46e7880506c20d7c2cc404b8c6e012a034c925070228ac240856d02960a8c01b404b89e21a54367858b08da12b4297879f14322b94241403f861e007c00589890b9a28b46d9832f067e0d0408e802f03a2167405280cb01d601ac02540278052009400f800b00ea009c30f80731232253c329830f03ba1a4c05385b1011e08c425783cf033e150c6a684df02060ef40a180bb13a5009e0538025007e1b2403a8695005218dc013801f122a002c187821d0d26176c510894b08da12bc1e78bd30a5210bc03480cb1c21009e01480af095e009a057c025003e242c18781dd043a07fc05688bc804f00940148477003e02bc4838841004e22dc2e7847c804f0f3c31b86c90f06009a057c00b061e077410e81ff011e067c2a1840109be0ef423480c10715023e10e81dd061e002c2178017011e02ec63440ad8d921a5451b83470709009e23686370d921a5401e87db0fba271c396882509f615e4013407f85ea157203ac025003e091c0538029007e009418784f10016188434a8477003e045c69d807500fe187c43285bd08da14bc1e78bf11a020f5c32082250f7e01140ad407f801618841878ded00eb11dc69d84f1129e162c236852f00fe1e7c4f38b0310522a8406987c70206177a02cc657014d00fe014800b004a00fc02c8075061e289c05380af02521b7c0ff80ac815f1b7c187800b0c3e253c11886ef0812268c0178347089102b604f8ded0919027e6f688bc80eb0164012801f048d016601f8025003e057402c861b0a01016601f815d0052002c01281dd014e0164039800303fe04744a5869f06ae12bc2288529085e2dc455a4059861e0774513815d0016176c24e8075013e0454065868b00b2024405c8b7108fd027e04c819d095211fa03ac1dd13a6050c05c838a807f00a4012801f0016265448d898b12a20c3c05385b90c6e00fc10e81dd0d2607fc1bd83cf0462036201fc02500162654053802b9bda2542014c09f0052009401f80f50afa02b4015801f12360c3c1ea84cb0d6d00ae017803f07aa027c265802b047e009400f8029015a246c03a830f0016265449d886901ea170c057857d15be)) (q (ReplayFast.packedGroup 6 0x16e422680311236188426588790956241c42081091aa6014c29b82350ebe0c1405d83050312379c1f94031802e159c0998025014e012c01884c703cd00c605380170ace07bc012804b122a000443c8031041204cc36780b5015e28e44768347007a0c7c18e8087022a1572025c0170ace05742334031802e042c02a8baf0d8e005c2b3804b116e000443c81331bda12d42978109121619fc39087cd006201346c9404b8266012c3638c8900ab015412086ac80ab005c67385668097081402a804b1352000443c80db05fd015602a87970fae1d5400b85670256081435980650d5e09043408b9d01a60bfa032c133002e159c09584dd1771015600b8567009b04ac58a404b826601343ed874c807b005c2b384c7007a000443c80170ace04cc0128493096a14bc06981091c3e011633f8720807b139c012800110f200d606d860c806303e42188878802f011448a8017165e00d200bc04b121604cc01888b7014e16ec0228915120e210448d8231002e188427884b9089a00f44d189ed030e01ac23683cf00aa347c1ce83a3065e019407384cd00de1cd417e824880d7113425c84f10462230431b86950ef617e42f68a1914fe33b4142845a807b13c42dd87590eba1d7c1a0806f0e021f7c3e380e31416155c50881830145005e48d804b007a271c48580a7006222dc0998907108211b41e784af002e18dc34a86c90ef61e0c5e984fb0caa1cb200bc90b095e0d0401888b7014e355c43c806b026616ec11883cf1a9a043c081803d136a2104542801702ae1ec43d687610e7e1edc4d1845b045e02ee197835c802f087c00b80c307b602ec273813d01a6158201ec0a7006222dc48581330fb60f3c01e802480df26d45bc81d70d8101961e785bb0fb61e0450b822f159d012e0328591008a24542e680a708ee04cc4838841080e096c02580250d2621e4067808280cb011448a847700de246c03288ed014e00c445b81330b1e0092032c045122a11dc032812300df096c24e4065808a245406085cd00ca01bc08a832304d22002032c045122a17340538031116e04cc07485a901ae009418f8323068e0ab44d1896700c9035e1748ac5175903060a9860e80df0ba4059806f1001027607485a8809b18dc012404582b600c445b820501c629e417f4031808a242c0188915108202740ad4045804a013401889150266241c4208045123603e41388878808b013409986cf00622454005890710821a8427885f30d2a1bb43548a831022207440b8819103621e44de881f0eaa1e7c3e887df0f8e038c25d82ff008a300c6308c5903e6035c2c0808d09ed01960a3806506c501360188915000221e402680e3026621040a780250036318c06084e70d5e246a0a7c47704b6048e1a0891a809b020c000887901c617640188915120e210423684b100362b1c1cd80a70ae60e641fa804d02461c843fe8245004900c642085cf02b2000443c8b2f006a246c018808301c611b4258801b07322b1c63189cf07361a943fe83f50e4201340914031965e00040ac85cf006a16440188878806b057430d403188ee165c52885a3073600c401a814e82b305640adc00110f105660538133004a18dc10b81f5120e210407184b10212033c17f833f0e96246c24c815d080e10dc485414f9216246c1a08133097a038c3c48115029e00bc2738147034a122431089fb1595055e294855482ab055c0f0402f82e200ba0a8c177005d053e0bc802e829b05d4017414b85ea00ba0a3c3af005d05160e3802e80f701ec017414382de00ba03ec07d005d04fe0b4802e81e303c401740f781ee00ba09cc161005d04d60ea802e825b0744017412b8a4200ba075c0eb005d03be077802e8103020401741298a3e00ba08bc523005d04560a7802e8203059401740fb829600ba07ac163005d03a60a6802e80cf081403340d98d920c6a02ac4b300a900661bf8018819f1b3c13a4069826201a2065c4ad0515030e005842e81831a54221401b8962006a05ac155004902ce109853880c31b541ef401d803a0182039c2ed0945017e039805e815f030c01240ad80e603ea052c45d1b45027e1448566813302d415740938016253a047c26d0641022e00588648113002c49b40878a3a051a042c17b005d00fe005857d007e0a7c017407f8a1e00ba03bc50d005d01d6172838080df0ee41db406586722792031c2210949016e005888c80830b6410781c08077083c2d640298e7a2332001c01f116d000601480030002002c039805f014d000600080a6804700bc14e86ae800300ec08e80010046010414e832d005d010600080230a5900ee000802302ba009400f803b0d5e0a7419e802e8077057411186ad07520904013c30f00ed008e0128637000616cc2b98001005211dc00f86cf00461a6c34e825b19c2009c11184e70076081410581fb00821f6c4e087dd136a1f3c3f788250ce21614080865b074e114c277874705a6021c044853d0a7e152c45a40418006009400f802908ee0004011869b0d3a096c670822309ce19e42d986370aea15cc021803b03f6082c29784ad19b20e9c29e88b50f36089423a403b8d9e18dc2d985731b2611ec3e687d50fa2270440f87c70fe6010c2ba82990202276c229844b0a66144c0c084ad0ab1009e36786370b6637c40498a890ed61f3402082bd0592112c11289c1103e) (q (ReplayFast.packedGroup 6 0x1a5400f85730b6618dc00ec047003a1fbc40f82d6800b012c2f980250d961a5420683350976038c408881d102e20642328c590826207c38287d10fbe16041c783a708de11c45f980a102322bb427b80050d7d023625d84f10d961a5422b86c10e461f0441180a10835017e0008025003e005c014805f020e233446188730d9e1b7c07381b30195017e05381070002017c4bc888f004a24ec43482710095017e01286cf003e005c18680290dbe15dc07685c9034a064c02f88850d5e139c0488155011a2b2c3e287df19c2348a046c025003e0232048c11701d5017e012801f002e0c3401486df0aee03b40c986370d9e012c02f8155011a3384226809a811b0c3401486df01da02dc048857703260b946c883650bb2213c01880af0da5017e18680290dbe03b42bb8347009616cc2b980250d9e0b940998135023a0f9c5ec88230f9e16340a186ae80b300dc133832080530094085805f00960314012801f002e04ec10e805f02160b1402582010052192c02c800103e2199409c833d177e031c0688737077a26a404c808d15bd0166012801f002e04ec10e810b00be012c09c813d15f225e4332860303ba087c18787d70eaa016209ec13b027d04e609d8029027e2542085c33f004a007c00b813902160874233804b041200a4012805f0bee25440538a671b25042e012805f0052012c085826f12a1042e09c8477021504e602582090052017c2fb8139027a04fc4bc843d0f9a27040538025009626fc02f413f867a009400f8023002d04f64a889470002029c2928d9301c6296a09cc33d00be0094025826f00be009400f80170052043c45e830d027100a619e8028818b03140534029867e009400f80170276008c012801f002e01a4053805f0096233416285f70051008e10e80228277009402f86cf0096029c3b586370ae616cc6418df108a6112c15e87cd1382207c02185750a2614bc1ad853e8273029c0258209004a017c367801f002e17dc3b586370ae6364c641845308961f3415c82bd044a270440f80430aea144c29782d70a7e19e434f83e5023a12b4052813387160e0c09a803880bf0cf419f805e825b087410f8a3480bf012c096800b00be029a096c025003e030c6d9811282430424090412781ea0c82091c6d50be6170410287ef0ff61fc44de875502062ae427a8018821f0aa4025407780ee30d2081c9c70f9e161a080c30f061a21ca07cc5730eb21d743e787010f6e193c1f440f3846215cc2e089b881e3223c434807880bf017c4bb40eb80fe20ca043c145010d02e616e80b881cf1ab43a186ae81af1ab4357807f0c31030e00589948183014c60480848177031c1c340b9882e304205ac08102a1025e22e8016811b034c0424069843a0c3421b404b80d2262c1a0804b00d20cfc4c5404b88ba0004444804b012e23f2025c04b018624540468377026a051401b82670642040409c868109250236061804d0182030c48a80a3016a023405d814d06de04546a340b58186028c03b8d4704da0c740008889009636b401280b9068e28e2025c0d711fa2454025812d0169035e48a804b026a051401b8025018602e401c82670642040409c84930016131c4c481a71295012e02588fd000202d64448097804a02e406b8baa80972454025854f061a02d4463404b922a0e1c04b822904d2012a05ac00b131201a44c580250d2a02e405a80d780d218844c54097818624541c3808d00ee04a41148d4701f6023a036c07b010a00bc08a80e9086a13840368096818700044448973018602e204bc269012d030e034898b10ba089a046c08d018303bc07b87f4817702ec01c403d81f600f2046c14d010a03a404640bb80f6014c042811501d203dc00787f4817302e4012821d09a102e605c88fd00d2175a05cc45d122a01a44c5800b1312009436486950156231c03780b5868e28dc053406f818e0e1c037822880d3140436f8069000222241b3885d021600c4058c4e700f3038c05a406980d20c34356841705ba351c03c86af015e0cb447e40af81620a0c42b406980161ab41b3885d00d2172c0858277067a00c423b84e7022e351c2f280f3015e22240f680b58036318a057c00b061e04b412a8385054e0be405c813b01e203ac09f8caf01fd01a635685c905ba351c673806900f225cc072832d0f4604743d287550e0a0bfc53b802716fd028e09480810109023603e87f4810f04d401b40798d5a1abc67e841700fe351a037c0fb063d01b603c842d08422a8c149406b80f601f401c8589100a03a4240406581d22012030c19b0a8500c65d1803080a701ec0a8403d82a209fc1904017814e00c400b85671a061e242c880610062340c0298915007a005c2b38133140a124c05a80d080c303bc07b804d100101561fa83ef00da0fe2029c053004900762f986a900c21a5c19785b3067e15cc32c84530aa2154c02a87210f9a36642c282fd003a049a02ac5b30cb615cc4de89c1011a35f416982330e8e1d0469984ee80a704cc2d980311236014c546833f047e17cc2b988410d2a011c197805511d9011e31b88111032270440f87df133e302c0238bcc80ab00c448d8695002e159c0998a8d007a1aa468184e7009a191c15d849280a704cc018891b116e09cc012404d84d2003c08a8322809703ec190403d814e005c2b381f10266131c4858ded079e) (ReplayFast.packedGroup 6 0x188436780c2807f04540a84003807e000a003c007000501ce10b800280d70b0400140678a82000a032c49d0005017e2bd800280a302cc001404d8a32000a025c1ff000501266fc8002808f0b4400140458c0e000a021c0bd000501061288002807708dc0014037877e000a01ac9cf000500c61cb80028053182c001402785d6000a010c59b000500761d9800280330ed400140178ba2000a002c5cd0007005c00c800500062212002c017000a00940148341014a0314013866a8007005c00c8005004a000c1a08979014a1abc273809f0d9e00d200cc0a7004a0314014800b0002007401886df0042339c2e48d5f003230d2018c00500960d04061888f01b603ca00ec025018a00040148107003a1b7c67385c9004200646af4021804a031401482dd0a3a2b2200ec005003a0d04028401d820e006601280030d9e001400ac4b50a5e10c40848044800b00940628017000a249c000801510f60094001839507260e4449d86950e5a1ea44d04005800a00c400ac12b174500160238003004a001400a801d01862334367810d061a00a4172806b0266106405b8019028a04d41bb803704ce00ec0328320803300a41728419061a00641c0802f025e0d840748319008203fa00ec047002a0d9c0538107009615cc2d9801d15723244021401d804a18dc02585b30be615cc00186cb0d2a005c01480af0039005602380250096005406180a70ae604246604015808e0014053804b004a00a4139832f023a002c01080f701de013400a4021805200940258047065e0d9c139800b0092014c010802904da000c01286cb035e0d1c18e4053828a04d41148039006e099c093828e8043002c0148019014601da00cc0290142021426383d9092d001600b8003004a012c42a8979013e001434a86cb0be608142e081230ef61ddc02984eb09ea017c00c85ab15be2d843ac873710460084284827b0456046c3ec405f80060094025874b0ea2207c4db8515180a13ba029c003004a1b2c34a877b0096170410285f300ce1aa408180d501be205c3ac87370fa2142413d8c2b040d011e02980a706ce017c000888f000600943658695009620b42b9802900b609cc2f985b3008e1aa419784e70c4a37b459c887e80bf005c4bc801700060094025809f04e60012029c031000214c408940318d42005c01480a50d5e1724048401f80f600e200bc031004a007c00180290016005c4ca8db301ae0004150805a802f11dc00b80e50006012c018805f026e2b7a00bc0170096000c23b803117ba017a00bc029004a11dc00f801700a601cc00186cf006210a402f40738dbe172408e86af004e078a029c03100a300044474031804a000c02586950d9600c4102805306fe038c5fc84650d82022404580510bde208c046852f1909018e282893c80a7012c0188003004a1b2c34a800100b617cc19a88170fa229840534051800600943658695009617f41d38c58806311dc002800380520094001801f002e00c410e805112f21abc2e4806280a300c40018029004a007c00b8051118602ac6684051800600c404c809e806300040128003003e014400b821d005200c4063804f00e600cc27380530132022c03c805a8133012c140802480a721cc41a80788067031c2a7809506e200e403d80530182021418c803303810256063803d017501ce0d8805080cf009434a804b0d9217cc6a4403d807a08a2028c6650052009400f801701c600c4063804b043a013c0288bf915be1d2c112802312a203c404184e7069e0f6a028c0e71199013e172870680630d0402586650cd600c417380a68063009400f80170052013c05588cd01720ea4018404f804a007c00b80290156213c4664021804a012c29e86f301522ffc16785048007009406280010052008404a80cd013203440638003043a0ef41b681b1062a00e4039838680070264063802901a2025406683d500420d9c197811d0142034c3128003004a1b2402585f30b82081434a86a108ee2b7c033877b0e961d4c3a8874f0eb21c8c39b882316aa26dc40b8ab9180a342c1f48c2b0d5219ec20884fd09b613645a9835b040e03241d6804f00a2070c08f40958132031c068821d03e2025204cc341004300a400580210cca000c0258205014e03e416f40218042265204ac48f0322323a010c1310442339c0104003804a025404c8002814301340504099820e012c04a8029019623342f980250132033410e80a7021e15cc31b834101b203443e88d168133025401480cb119a041c325821d03e20d04030c0d1018e0ef41ed809902a2138c03040cb8262088467380b90d6102560128095018b007c00b409580d20252050c0850922053403e80e9036d02560008025003e041c050801706d200a4055811d004a012c4a880a706ae0b3404a40b781de03dc40240a1802e00a419780ab0239026e13382b6800b0094025800100be1a543658005020e22e441a88c310e617cc19a84bb01c6204440e881908ca3164209881f0e0a1f7c10581fb0b020e9c23784710142046429e819701520a5c5ff4005820e0094000801f002e017c002888510aa026c05380af897e113402585bf0be600943658695005215cc31b8d23008e32043fd87f10d521c143e785491b320bf4090409b820e0094000801f002e017c0028885014e041c0128029124e215402585f30d96)))) (q (q (ReplayFast.packedGroup 5 0x42004c0a7001600140568015014e001400580ad1bda029c0048005001602b41b3833f005618540894009814e001400580ad001200566f680a70d9e005443f4009814e001400580ad009a00ac34a8ded014e1b3c31b800510fe06bc0848bab18e60d1c08e882b0ec227b445e8009006d004e053849912a1004622781c4801301cc043805901ea16b2002c0090dbe0194002800d867a008a002c025014e003400486df0732001452280170032019431b86cf0022004c0fe82c50b76006c69f8cdf014d006e05380090dbe001452280190b7601940fe800d0d5a1abc0248cfd00ce01fc6af87f101c61b02009c0a710e620d445c80ce8023002436f8019001a019419e80a7001201140028a450dbe1abc0248cfd00fe004c0088d5f071a1d9c067400d804a029c0028009148a0e6400b8885096a042400c852f0d9e19fc390800d109e2e8c01480908033000c004c0a7001200640028069025a00940208d3f068221a406188cd111e25e42588109003608c400f40198002002400e888f0032015c4bc401d8682002200cc399002f00ec2638019000a002c02a8b4d091d002600080a7000a00240418069004a010400b801d10d2223c4668979046212c400d810901c6007e660831703ea00d200ec33f000a020c10e806900821a4c00b8025003a029c3648695005a28dc08e834700dd007610e8101106a230c03c84e7006606c200bc0a707320014005809f020e016c43280e3046212c400d8109199a357451d4009804a029c00488691276030c4478399002e033c4bc4009867e002200bc00500160064263803b00aa100420181290535002605380090186223c00b8979127621a406740098012021c005801f065e0474029805904ce00c408a80f500be191411d801c803f05141148005061a01cc12c82ab038203d402c81b0801300bc00b807700120d1c0538695146e00e2004c02f065e047411f8021002e00141cc801f00122d345b184348013005c002803d008e009c00480fd0a5603a405a40279632009a01ec06d029a0214074811500fa014403881aa8043029c34a801700ee001401c8d1b003e050408e401f845200f407d801f0642044413e81a309be008201cc00b013e016c432893701c100be00b80390c5e230a00fc02f003e020421a4039800a0c3403980371aee00e40d84017800a002c00c84c7073200ec00b8054806f0c3403a402d8b1e029a013c115007e00b40a6401d826a051404380390452026a00bc073002e009c00e4009806e0022021c13100c900f60a480390079007e08a831f003e00ba010c0430869007600e802080b304d40a2803900b10136095804c80ef) (ReplayFast.packedGroup 3 0xa42005c0a70016000c10e81f1002a012c02180050682037200ac00500c10046053800b000a02b2004c0050006002419f800d12a100260028003008625441a080a7000a000c43f8009128e024c02189510d92212c10e80c7009e22f41aa811d016200ca004c0a7000a024c02189510d921a5410e81f1009622f41aa8a37023a0d1c1a080d10129000e05380031bda000c004800510fe029c002891f1096033c4a340038012002c002809f020e22344a784bb01c6000c03b80c309e20044053800301861a54083800b000a253c02e80e3126e21941188423199a080c0fb81050de6130c2828641174a018a008cbc118f2)) (q (ReplayFast.packedGroup 2 0x2c021800500120372005c073000d00261a080a70022000c10e80c7009e002433288730d2a1b2451b8355068e047405d80950452052c0a380fb011e357a004c0a700060874063804f0086001406e800b07fa0022005c003043a031c027800b065e0474019814b028e3044018800f013a09b43f3806b00fa) (q (ReplayFast.packedGroup 1 0x40018009017e029c008863700060024005800d000a049410e8005119a001c02581f5095607c44bc810901c6004c3a582fe80170cfc004c0a70006) (ReplayFast.packedGroup 0 0x97004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h28 h30 h43 h58 h90 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3837,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z877,(R u101 Z1891 101),Z2772⟩,⟨⟨Z293,Z3949,Z293,Z293⟩,Z1106,Z2135,(R u124 (R u123 Z3084 123) 124)⟩,⟨⟨(R Z492 u90 90),Z4061,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u27 Z1358 27),Z2353,Z3335⟩,⟨⟨(R u7 Z713 7),Z4149,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1653 u94 94),Z2557,Z3653⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z914 u90 90),(R u101 Z1933 101),Z2798⟩,⟨⟨Z334,Z3969,Z334,Z334⟩,(R u7 Z1149 7),(R (R u43 Z2191 43) u59 59),Z3158⟩,⟨⟨(R Z569 u28 28),Z4080,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R Z1497 u94 94) u125 125),Z2374,Z3432⟩,⟨(R u71 Z751 71),Z1726,Z2604,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3909,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z973,(R u101 (R u71 Z1999 71) 101),Z2824⟩,⟨⟨(R u71 Z370 71),Z3989,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1191,Z2260,(R Z3234 u59 59)⟩,⟨⟨Z596,(R Z4102 u127 127),Z596,Z596⟩,(R u30 (R u26 Z1519 26) 30),(R (R Z2433 u107 107) u127 127),Z3519⟩,⟨Z779,Z1758,Z2660,Z3759⟩⟩,⟨⟨⟨Z164,(R Z3929 u115 115),Z164,Z164⟩,Z1022,Z2055,Z2885⟩,⟨⟨Z455,Z4010,Z455,Z455⟩,Z1215,(R u101 Z2311 101),Z3305⟩,⟨⟨Z679,(R Z4122 u115 115),Z679,Z679⟩,Z1582,Z2465,Z3579⟩,⟨Z806,Z1843,Z2722,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u26 Z882 26),(R u101 Z1898 101),Z2783⟩,⟨⟨(R u7 Z314 7),Z3954,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1121,(R Z2143 u58 58),(R u124 (R u123 Z3088 123) 124)⟩,⟨⟨(R u43 (R u27 Z503 27) 43),Z4066,(R u43 (R u27 Z503 27) 43),(R u43 (R u27 Z503 27) 43)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2359,Z3351⟩,⟨⟨(R u7 Z723 7),Z4154,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1657,(R Z2565 u58 58),Z3660⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,Z918,(R u101 Z1937 101),Z2802⟩,⟨⟨(R u7 Z342 7),Z3974,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1165 71),(R (R u43 Z2196 43) u59 59),(R Z3179 u58 58)⟩,⟨⟨Z577,Z4086,Z577,Z577⟩,(R u30 Z1503 30),Z2382,Z3437⟩,⟨Z762,Z1731,(R Z2615 u59 59),Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3914,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z992 u28 28),Z2023,(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R Z410 u25 25),(R Z3994 u115 115),(R Z410 u25 25),(R Z410 u25 25)⟩,Z1198,Z2264,Z3266⟩,⟨⟨Z626,Z4107,Z626,Z626⟩,(R u27 Z1554 27),Z2439,Z3550⟩,⟨Z788,Z1762,Z2685,Z3763⟩⟩,⟨⟨⟨Z184,Z3935,Z184,Z184⟩,Z1054,Z2060,Z2905⟩,⟨⟨Z462,Z4015,Z462,Z462⟩,Z1221,Z2330,(R u124 Z3309 124)⟩,⟨⟨Z685,Z4128,Z685,Z685⟩,(R u30 Z1608 30),Z2482,Z3614⟩,⟨(R u1 Z814 1),Z1859,Z2753,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,Z894,(R u37 Z1906 37),Z2790⟩,⟨⟨(R u71 Z321 71),(R Z3959 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1127 u94 94),(R Z2165 u105 105),(R u124 Z3098 124)⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4070,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,(R u124 Z1440 124),Z2366,Z3382⟩,⟨⟨(R u71 Z736 71),(R Z4160 u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2586,Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3897,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u27 Z926 27),Z1957,Z2806⟩,⟨⟨(R u71 Z362 71),(R Z3979 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1172 71),(R u43 Z2227 43),(R (R Z3208 u94 94) u125 125)⟩,⟨⟨Z585,Z4092,Z585,Z585⟩,(R u30 Z1509 30),(R u43 Z2389 43),Z3488⟩,⟨Z770,Z1749,Z2647,Z3724⟩⟩,⟨⟨⟨Z155,Z3919,Z155,Z155⟩,Z1010,Z2030,Z2868⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4001,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1202,(R u124 Z2268 124),Z3273⟩,⟨⟨Z644,Z4112,Z644,Z644⟩,Z1562,Z2446,Z3568⟩,⟨Z796,Z1788,Z2689,Z3778⟩⟩,⟨⟨⟨Z188,Z3939,Z188,Z188⟩,Z1064,(R u57 Z2074 57),Z2909⟩,⟨⟨Z477,Z4052,Z477,Z477⟩,Z1225,Z2341,Z3318⟩,⟨⟨(R Z699 u94 94),Z4133,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1637,Z2487,Z3618⟩,⟨(R u65 Z849 65),Z1866,Z2760,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,Z906,(R u37 Z1911 37),Z2794⟩,⟨⟨(R u71 Z330 71),Z3965,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1139 7),(R Z2169 u122 122),(R u57 Z3112 57)⟩,⟨⟨Z547,Z4075,Z547,Z547⟩,Z1487,Z2370,Z3388⟩,⟨⟨(R u71 Z745 71),(R Z4167 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2592 u113 113) u122 122),Z3696⟩⟩,⟨⟨⟨Z87,Z3901,Z87,Z87⟩,Z944,(R u37 (R u7 Z1973 7) 37),Z2813⟩,⟨⟨(R u71 Z366 71),Z3985,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1182,Z2234,Z3225⟩,⟨⟨Z591,Z4096,Z591,Z591⟩,(R u30 Z1514 30),(R u43 Z2401 43),Z3510⟩,⟨Z775,Z1754,Z2653,Z3746⟩⟩,⟨⟨⟨Z159,Z3925,Z159,Z159⟩,Z1018,Z2049,Z2880⟩,⟨⟨(R u26 Z450 26),Z4005,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1209,(R u37 Z2278 37),Z3284⟩,⟨⟨(R u30 Z655 30),Z4118,(R u30 Z655 30),(R u30 Z655 30)⟩,(R u27 Z1571 27),Z2458,Z3574⟩,⟨Z800,Z1822,(R u124 Z2693 124),Z3784⟩⟩,⟨⟨⟨Z285,Z3945,Z285,Z285⟩,(R u30 Z1078 30),Z2122,(R u57 Z2924 57)⟩,⟨⟨(R Z487 u90 90),Z4056,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1231,Z2345,Z3324⟩,⟨⟨(R Z703 u94 94),Z4138,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1649,(R u57 Z2499 57),Z3633⟩,⟨Z868,Z1870,Z2767,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3839,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u26 Z878 26),(R u101 Z1892 101),Z2777⟩,⟨⟨(R Z295 u69 69),Z3950,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1109,(R Z2138 u58 58),(R u124 (R u123 Z3085 123) 124)⟩,⟨⟨Z493,Z4063,Z493,Z493⟩,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z2354,Z3337⟩,⟨⟨(R u7 Z714 7),Z4151,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1654 u94 94),Z2560,Z3654⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z915 u90 90),(R u101 Z1934 101),Z2799⟩,⟨⟨(R u7 Z339 7),Z3970,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1158 71),(R (R u43 Z2193 43) u59 59),(R u30 Z3167 30)⟩,⟨⟨(R Z570 u28 28),Z4082,(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2375,Z3433⟩,⟨Z754,Z1727,Z2606,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3910,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z976,(R u101 (R u71 Z2000 71) 101),Z2829⟩,⟨⟨Z386,Z3990,Z386,Z386⟩,Z1194,(R u124 Z2261 124),(R Z3236 u59 59)⟩,⟨⟨Z597,Z4103,Z597,Z597⟩,(R u30 Z1520 30),(R (R Z2434 u107 107) u127 127),Z3521⟩,⟨Z782,Z1759,Z2663,Z3760⟩⟩,⟨⟨⟨Z181,(R Z3930 u115 115),Z181,Z181⟩,Z1023,Z2056,Z2888⟩,⟨⟨(R u26 Z456 26),Z4011,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1217,(R u101 Z2317 101),Z3306⟩,⟨⟨Z680,(R Z4123 u115 115),Z680,Z680⟩,(R (R Z1604 u91 91) u127 127),Z2469,Z3599⟩,⟨Z808,Z1844,(R u101 Z2729 101),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 Z884 26),(R u101 Z1899 101),Z2784⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3955 u115 115),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1123 u94 94),Z2154,(R u124 Z3095 124)⟩,⟨⟨(R u43 Z506 43),Z4067,(R u43 Z506 43),(R u43 Z506 43)⟩,Z1437,Z2361,Z3352⟩,⟨⟨(R u7 Z725 7),Z4156,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1658 u94 94),(R Z2566 u58 58),Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z919 27),(R u101 Z1938 101),Z2803⟩,⟨⟨(R u7 Z343 7),(R Z3975 u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1167 71),Z2223,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z579,Z4089,Z579,Z579⟩,(R u30 (R u26 Z1505 26) 30),(R u43 Z2383 43),Z3439⟩,⟨Z764,Z1732,(R Z2616 u59 59),Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3915,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z994 u28 28),Z2025,Z2859⟩,⟨⟨(R u65 Z415 65),Z3995,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1199,(R u124 Z2265 124),Z3267⟩,⟨⟨Z628,Z4108,Z628,Z628⟩,Z1557,Z2440,Z3563⟩,⟨Z790,Z1763,Z2686,Z3764⟩⟩,⟨⟨⟨Z185,Z3936,Z185,Z185⟩,Z1056,Z2061,Z2906⟩,⟨⟨Z467,(R Z4016 u127 127),Z467,Z467⟩,Z1222,Z2332,Z3310⟩,⟨⟨Z687,Z4129,Z687,Z687⟩,(R u30 Z1609 30),Z2484,Z3615⟩,⟨(R u1 Z827 1),Z1862,Z2754,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,Z897,(R u37 Z1907 37),Z2791⟩,⟨⟨(R u71 Z322 71),Z3960,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1128 u94 94),(R (R Z2166 u105 105) u122 122),(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4072,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,(R (R Z1441 u90 90) u91 91),Z2367,Z3384⟩,⟨⟨(R u71 Z739 71),(R (R Z4161 u115 115) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2588 u113 113) u122 122),Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3898,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u27 Z932 27),Z1958,Z2807⟩,⟨⟨(R u71 Z363 71),Z3980,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1174 71),(R u43 Z2228 43),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z586,(R Z4093 u115 115),Z586,Z586⟩,(R u30 (R u26 Z1511 26) 30),Z2392,Z3505⟩,⟨Z771,Z1750,Z2648,Z3733⟩⟩,⟨⟨⟨Z156,Z3920,Z156,Z156⟩,Z1013,Z2031,Z2869⟩,⟨⟨Z440,Z4002,Z440,Z440⟩,Z1203,(R u124 Z2269 124),Z3274⟩,⟨⟨(R Z647 u69 69),(R Z4113 u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u27 Z1564 27),Z2450,Z3569⟩,⟨Z797,(R (R Z1817 u107 107) u115 115),(R u124 Z2690 124),Z3780⟩⟩,⟨⟨⟨Z189,Z3940,Z189,Z189⟩,Z1067,(R u57 (R u43 Z2076 43) 57),Z2910⟩,⟨⟨Z479,Z4053,Z479,Z479⟩,Z1226,Z2342,Z3319⟩,⟨⟨Z700,Z4134,Z700,Z700⟩,Z1639,(R u57 Z2490 57),Z3619⟩,⟨(R (R Z859 u89 89) u113 113),Z1867,Z2764,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,Z909,(R u37 Z1913 37),Z2795⟩,⟨⟨(R u71 Z331 71),Z3966,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1143 7),(R u43 Z2179 43),(R u57 Z3116 57)⟩,⟨⟨Z548,Z4077,Z548,Z548⟩,(R (R Z1494 u89 89) u94 94),Z2371,Z3390⟩,⟨(R u71 Z746 71),Z1712,(R Z2593 u122 122),Z3707⟩⟩,⟨⟨⟨Z88,Z3902,Z88,Z88⟩,(R (R Z967 u91 91) u115 115),(R u37 (R u7 Z1974 7) 37),Z2815⟩,⟨⟨(R u71 Z367 71),Z3986,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1183,Z2236,Z3226⟩,⟨⟨Z593,Z4099,Z593,Z593⟩,(R u30 Z1515 30),Z2406,Z3512⟩,⟨Z776,Z1755,Z2654,Z3752⟩⟩,⟨⟨⟨Z160,Z3926,Z160,Z160⟩,Z1019,Z2051,Z2881⟩,⟨⟨(R u26 Z452 26),Z4006,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1210,(R u37 Z2285 37),(R u124 Z3301 124)⟩,⟨⟨(R u30 Z664 30),Z4119,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u27 Z1572 27),Z2459,Z3575⟩,⟨Z801,Z1831,(R Z2696 u115 115),Z3786⟩⟩,⟨⟨⟨Z287,Z3946,Z287,Z287⟩,(R u30 Z1091 30),Z2124,(R u57 Z2926 57)⟩,⟨⟨(R Z489 u90 90),Z4058,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1232,Z2346,Z3327⟩,⟨⟨(R Z704 u94 94),(R Z4139 u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1650,(R u57 Z2503 57),Z3635⟩,⟨(R u26 Z873 26),(R u37 (R Z1888 u5 5) 37),Z2768,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3840,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z879 26),(R u101 Z1895 101),Z2780⟩,⟨⟨(R Z296 u69 69),Z3951,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1112,(R Z2140 u58 58),(R u124 (R u123 Z3086 123) 124)⟩,⟨⟨(R u27 Z496 27),(R Z4064 u127 127),(R u27 Z496 27),(R u27 Z496 27)⟩,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z2356,Z3339⟩,⟨⟨(R u7 Z716 7),(R Z4152 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1655 u94 94),(R Z2562 u58 58),Z3656⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z916 u90 90),(R u101 Z1935 101),Z2800⟩,⟨⟨(R u7 Z340 7),Z3971,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1161 71),(R (R u43 Z2194 43) u59 59),(R u30 Z3168 30)⟩,⟨⟨(R Z571 u28 28),Z4084,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u30 (R u26 Z1501 26) 30),Z2376,Z3434⟩,⟨Z758,Z1728,Z2610,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3912,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z982,Z2011,(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z387,Z3992,Z387,Z387⟩,Z1195,Z2262,(R Z3237 u59 59)⟩,⟨⟨Z598,Z4104,Z598,Z598⟩,(R u30 Z1524 30),Z2435,Z3545⟩,⟨Z785,Z1760,Z2666,Z3761⟩⟩,⟨⟨⟨Z182,Z3931,Z182,Z182⟩,(R Z1044 u5 5),Z2057,Z2899⟩,⟨⟨(R u26 Z459 26),(R Z4012 u115 115),(R u26 Z459 26),(R u26 Z459 26)⟩,Z1219,(R (R Z2325 u105 105) u125 125),(R u124 Z3307 124)⟩,⟨⟨Z682,Z4124,Z682,Z682⟩,(R (R Z1605 u91 91) u127 127),Z2475,Z3610⟩,⟨Z809,Z1856,(R u101 Z2736 101),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,Z887,(R u101 Z1901 101),Z2786⟩,⟨⟨(R u71 Z319 71),Z3956,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1124 u94 94),Z2161,(R u124 Z3096 124)⟩,⟨⟨(R u43 (R u27 Z509 27) 43),Z4068,(R u43 (R u27 Z509 27) 43),(R u43 (R u27 Z509 27) 43)⟩,(R u124 Z1438 124),Z2362,Z3353⟩,⟨⟨Z728,(R Z4157 u127 127),Z728,Z728⟩,Z1659,(R Z2567 u58 58),Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3895,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u27 Z922 27),(R u101 Z1939 101),Z2804⟩,⟨⟨(R u7 Z344 7),Z3976,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1169 71),(R u43 Z2224 43),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z580,Z4090,Z580,Z580⟩,(R u30 (R u26 Z1506 26) 30),Z2385,Z3467⟩,⟨Z765,Z1734,(R Z2618 u59 59),Z3721⟩⟩,⟨⟨⟨Z141,Z3916,Z141,Z141⟩,(R Z995 u28 28),Z2028,Z2862⟩,⟨⟨(R u65 Z418 65),Z3997,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1200,(R u124 Z2266 124),Z3268⟩,⟨⟨Z631,(R Z4109 u115 115),Z631,Z631⟩,(R u27 Z1559 27),Z2442,Z3564⟩,⟨Z794,Z1765,(R u124 Z2687 124),Z3775⟩⟩,⟨⟨⟨Z186,(R Z3937 u127 127),Z186,Z186⟩,Z1058,(R u57 (R u43 Z2067 43) 57),Z2907⟩,⟨⟨Z470,Z4050,Z470,Z470⟩,Z1223,Z2333,(R Z3314 u127 127)⟩,⟨⟨Z689,(R Z4130 u127 127),Z689,Z689⟩,(R u30 Z1620 30),Z2485,Z3616⟩,⟨(R u65 Z840 65),Z1863,Z2755,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3875,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z902,(R u37 Z1908 37),Z2792⟩,⟨⟨(R u71 Z327 71),Z3961,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1135 7),(R (R Z2167 u105 105) u122 122),(R u57 Z3106 57)⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4073,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,Z1447,Z2368,Z3385⟩,⟨⟨(R u71 Z740 71),Z4163,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2589 u113 113) u122 122),Z3672⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3899,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u27 Z935 27),(R u37 (R u7 Z1962 7) 37),Z2808⟩,⟨⟨(R u71 Z364 71),Z3983,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1175 71),(R u43 Z2230 43),Z3213⟩,⟨⟨Z589,(R Z4094 u115 115),Z589,Z589⟩,(R u30 (R u26 Z1512 26) 30),(R u43 Z2394 43),Z3508⟩,⟨Z773,Z1752,Z2650,Z3735⟩⟩,⟨⟨⟨Z157,Z3921,Z157,Z157⟩,Z1015,Z2033,Z2875⟩,⟨⟨(R u26 Z443 26),Z4003,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1205,(R Z2271 u107 107),Z3278⟩,⟨⟨(R Z651 u69 69),Z4114,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u27 Z1565 27),Z2453,Z3570⟩,⟨Z798,Z1818,(R u124 Z2691 124),Z3782⟩⟩,⟨⟨⟨Z190,Z3941,Z190,Z190⟩,(R Z1072 u69 69),(R u57 (R u43 Z2080 43) 57),Z2911⟩,⟨⟨Z481,Z4054,Z481,Z481⟩,Z1227,Z2343,Z3321⟩,⟨⟨(R Z701 u94 94),(R Z4135 u115 115),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1641,(R u57 Z2493 57),Z3620⟩,⟨Z864,Z1868,Z2765,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z911 u90 90),Z1931,Z2796⟩,⟨⟨(R u71 Z332 71),Z3967,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1146 7),(R u43 Z2185 43),(R u57 Z3117 57)⟩,⟨⟨Z557,(R Z4078 u127 127),Z557,Z557⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2372,Z3408⟩,⟨(R u71 Z748 71),Z1723,Z2600,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3907,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z969 u91 91) u115 115),(R u101 (R u71 Z1988 71) 101),Z2817⟩,⟨⟨(R u71 Z368 71),Z3987,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1186,Z2238,(R Z3232 u59 59)⟩,⟨⟨Z594,Z4100,Z594,Z594⟩,(R u30 (R u26 Z1517 26) 30),Z2412,Z3514⟩,⟨Z777,Z1756,Z2657,Z3756⟩⟩,⟨⟨⟨Z161,Z3927,Z161,Z161⟩,Z1020,Z2053,Z2882⟩,⟨⟨Z453,Z4007,Z453,Z453⟩,Z1212,Z2299,(R u124 Z3302 124)⟩,⟨⟨(R u30 Z668 30),Z4120,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1577,Z2460,Z3577⟩,⟨Z803,Z1839,Z2700,Z3787⟩⟩,⟨⟨⟨Z290,Z3947,Z290,Z290⟩,Z1103,Z2126,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨(R Z490 u90 90),Z4059,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u30 (R u26 Z1305 26) 30),Z2348,Z3328⟩,⟨⟨Z705,Z4147,Z705,Z705⟩,Z1651,Z2541,Z3651⟩,⟨(R u26 Z875 26),(R u101 Z1889 101),Z2770,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3841,(R u65 Z22 65),(R u65 Z22 65)⟩,Z880,(R u101 Z1896 101),Z2781⟩,⟨⟨(R u7 Z312 7),Z3953,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1115,(R Z2141 u58 58),(R u124 (R u123 Z3087 123) 124)⟩,⟨⟨(R u27 Z499 27),Z4065,(R u27 Z499 27),(R u27 Z499 27)⟩,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2358,Z3341⟩,⟨⟨(R u7 Z722 7),(R Z4153 u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1656 u94 94),(R Z2563 u58 58),Z3658⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,Z917,(R u101 Z1936 101),Z2801⟩,⟨⟨(R u7 Z341 7),Z3973,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1163 71),(R (R u43 Z2195 43) u59 59),(R u30 Z3178 30)⟩,⟨⟨(R Z572 u28 28),Z4085,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u30 Z1502 30),Z2377,Z3436⟩,⟨Z759,Z1729,Z2613,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3913,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z991 u28 28),Z2022,(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R u1 Z389 1),Z3993,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1197,(R u124 Z2263 124),Z3264⟩,⟨⟨Z599,Z4105,Z599,Z599⟩,Z1553,Z2437,Z3546⟩,⟨Z787,Z1761,(R u124 Z2684 124),Z3762⟩⟩,⟨⟨⟨Z183,Z3932,Z183,Z183⟩,Z1051,Z2059,Z2904⟩,⟨⟨(R u26 Z460 26),Z4013,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1220,Z2329,(R u124 Z3308 124)⟩,⟨⟨Z683,Z4125,Z683,Z683⟩,Z1606,Z2481,Z3613⟩,⟨Z811,Z1857,(R (R Z2748 u113 113) u125 125),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,Z891,(R u101 (R Z1904 u69 69) 101),Z2788⟩,⟨⟨(R u71 Z320 71),Z3958,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1126 u94 94),(R (R Z2164 u105 105) u122 122),(R u124 Z3097 124)⟩,⟨⟨(R u43 (R u27 Z512 27) 43),Z4069,(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,(R u124 Z1439 124),Z2365,Z3359⟩,⟨⟨(R u71 Z733 71),(R Z4158 u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2579,Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3896,(R u65 Z67 65),(R u65 Z67 65)⟩,Z924,(R u101 Z1940 101),Z2805⟩,⟨⟨(R u71 Z361 71),Z3978,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1171 71),(R u43 Z2225 43),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨Z583,Z4091,Z583,Z583⟩,(R u30 (R u26 Z1507 26) 30),(R u43 Z2388 43),Z3469⟩,⟨Z768,Z1735,(R Z2619 u59 59),Z3722⟩⟩,⟨⟨⟨Z153,Z3918,Z153,Z153⟩,(R Z996 u28 28),Z2029,Z2863⟩,⟨⟨(R u65 Z424 65),(R Z3998 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1201,Z2267,Z3272⟩,⟨⟨Z635,Z4110,Z635,Z635⟩,(R u27 Z1560 27),Z2444,Z3566⟩,⟨Z795,(R u43 Z1773 43),(R u124 Z2688 124),Z3776⟩⟩,⟨⟨⟨Z187,(R Z3938 u127 127),Z187,Z187⟩,Z1060,(R u57 Z2070 57),Z2908⟩,⟨⟨Z473,Z4051,Z473,Z473⟩,Z1224,Z2340,Z3317⟩,⟨⟨Z693,(R Z4131 u127 127),Z693,Z693⟩,(R Z1631 u28 28),Z2486,Z3617⟩,⟨(R u65 Z843 65),Z1865,Z2758,Z3826⟩⟩⟩,⟨⟨⟨⟨Z35,Z3876,Z35,Z35⟩,Z903,(R u37 Z1910 37),Z2793⟩,⟨⟨(R u71 Z328 71),Z3964,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1137 7),(R (R Z2168 u105 105) u122 122),(R u57 Z3111 57)⟩,⟨⟨Z546,(R Z4074 u115 115),Z546,Z546⟩,(R u30 Z1451 30),Z2369,Z3386⟩,⟨⟨(R u71 Z742 71),(R Z4164 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2591 u113 113) u122 122),Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3900,(R u65 Z71 65),(R u65 Z71 65)⟩,Z940,(R u37 (R u7 Z1971 7) 37),Z2811⟩,⟨⟨(R u71 Z365 71),Z3984,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1177,(R u43 Z2232 43),Z3220⟩,⟨⟨Z590,Z4095,Z590,Z590⟩,(R u30 (R u26 Z1513 26) 30),(R u43 Z2395 43),Z3509⟩,⟨Z774,Z1753,Z2651,Z3739⟩⟩,⟨⟨⟨Z158,Z3922,Z158,Z158⟩,Z1017,Z2034,Z2878⟩,⟨⟨Z444,Z4004,Z444,Z444⟩,Z1206,Z2276,Z3279⟩,⟨⟨Z652,Z4115,Z652,Z652⟩,(R u27 Z1566 27),Z2456,Z3572⟩,⟨Z799,Z1819,Z2692,Z3783⟩⟩,⟨⟨⟨Z284,Z3944,Z284,Z284⟩,Z1076,Z2117,(R u57 Z2923 57)⟩,⟨⟨Z484,Z4055,Z484,Z484⟩,Z1228,Z2344,Z3322⟩,⟨⟨(R Z702 u94 94),Z4136,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1642,(R u57 Z2497 57),Z3632⟩,⟨(R u26 Z866 26),Z1869,Z2766,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z912 u90 90),(R u101 Z1932 101),Z2797⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3968,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1148 7),(R u43 Z2188 43),(R u57 Z3118 57)⟩,⟨⟨(R Z567 u28 28),Z4079,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2373,Z3412⟩,⟨(R u71 Z749 71),Z1724,Z2601,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3908,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z970,(R u101 (R u71 Z1997 71) 101),Z2821⟩,⟨⟨(R u71 Z369 71),Z3988,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1189,Z2241,(R Z3233 u59 59)⟩,⟨⟨Z595,(R Z4101 u127 127),Z595,Z595⟩,(R u30 (R u26 Z1518 26) 30),(R Z2430 u107 107),Z3515⟩,⟨Z778,Z1757,Z2659,Z3758⟩⟩,⟨⟨⟨Z163,Z3928,Z163,Z163⟩,Z1021,Z2054,Z2884⟩,⟨⟨(R u26 Z454 26),Z4008,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1213,(R u101 Z2304 101),(R u124 Z3303 124)⟩,⟨⟨(R u30 Z671 30),Z4121,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1581,Z2461,Z3578⟩,⟨Z804,Z1842,(R u37 Z2703 37),Z3789⟩⟩,⟨⟨⟨Z291,Z3948,Z291,Z291⟩,Z1105,Z2132,(R u124 (R u123 Z3083 123) 124)⟩,⟨⟨(R Z491 u90 90),(R Z4060 u115 115),(R Z491 u90 90),(R Z491 u90 90)⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2351,Z3333⟩,⟨⟨(R u7 Z710 7),(R Z4148 u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1652,Z2551,Z3652⟩,⟨Z876,(R u101 Z1890 101),Z2771,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
