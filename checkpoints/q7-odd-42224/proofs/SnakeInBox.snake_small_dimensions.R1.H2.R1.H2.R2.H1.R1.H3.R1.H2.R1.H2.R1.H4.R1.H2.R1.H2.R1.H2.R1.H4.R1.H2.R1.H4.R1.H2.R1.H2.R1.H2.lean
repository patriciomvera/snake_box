import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2217803 : Store4 := (node (node (node (node (node (lf 286727) (lf 123709622493385) (lf 3490135) (lf 286727)) (node (lf 85837127663781805736280084) (lf 13134604257418382426180) (lf 442392) (lf 85837127663781805736280084)) (node (lf 35738356211759) (lf 1007715) (lf 139650460008506) (lf 35738356211759)) (node (lf 909391) (lf 8389599345) (lf 15033368672) (lf 909391))) (node (node (lf 40133852274697) (lf 139103322218715) (lf 3506535) (lf 40133852274697)) (node (lf 35736342732825) (lf 66527500755017) (lf 13087506460) (lf 35736342732825)) (node (lf 1859779) (lf 8389566565) (lf 1597519) (lf 1859779)) (node (lf 6107603027) (lf 3547567) (lf 6107603027) (lf 6107603027))) (node (node (lf 5435957257) (lf 52232909938719) (lf 3187075) (lf 5435957257)) (node (lf 16040452267) (lf 59930162339885) (lf 13422362668) (lf 16040452267)) (node (lf 8486466157489704943750) (lf 17114833147) (lf 13422592072) (lf 8486466157489704943750)) (node (lf 990910679573217476) (lf 3440925) (lf 990910679573217476) (lf 990910679573217476))) (node (node (lf 30238650343447) (lf 1013431976714764496) (lf 1105999) (lf 30238650343447)) (node (lf 1531963) (lf 140203773452463) (lf 15033172022) (lf 1531963)) (node (lf 1794253) (lf 140204578824383) (lf 17047347326) (lf 1794253)) (node (lf 66526426882133) (lf 3211591) (lf 66526426882133) (lf 66526426882133)))) (node (node (node (lf 1597587) (lf 6376087579) (lf 3277151) (lf 1597587)) (node (lf 120957017759884) (lf 57731273252903) (lf 647192) (lf 120957017759884)) (node (lf 105015844126878) (lf 811059) (lf 647232) (lf 105015844126878)) (node (lf 1958095) (lf 8389402689) (lf 16107044964) (lf 1958095))) (node (node (lf 13691388045) (lf 123709890928845) (lf 3309935) (lf 13691388045)) (node (lf 88521290514576) (lf 7449960491) (lf 117658213859356) (lf 88521290514576)) (node (lf 55530236715013) (lf 8121147479) (lf 15033983072) (lf 55530236715013)) (node (lf 14430150867) (lf 3162383) (lf 14430150867) (lf 14430150867))) (node (node (lf 10403111059) (lf 140202833862871) (lf 3416479) (lf 10403111059)) (node (lf 62126769446957) (lf 131957302051020) (lf 15033172012) (lf 62126769446957)) (node (lf 99135754527527676485877768) (lf 17114816747) (lf 14228774996) (lf 99135754527527676485877768)) (node (lf 1761367) (lf 3178801) (lf 1761367) (lf 1761367))) (node (node (lf 117658348609670) (lf 1013430876934635680) (lf 14362402902) (lf 117658348609670)) (node (lf 137451705688218) (lf 132507124990160) (lf 983094) (lf 137451705688218)) (node (lf 1925339) (lf 1148555360443678942) (lf 131955623329876) (lf 1925339)) (node (lf 66526426882073) (lf 3195211) (lf 66526426882073) (lf 66526426882073)))) (node (node (node (lf 9592613174099549683717) (lf 14967070875) (lf 3375461) (lf 9592613174099549683717)) (node (lf 10671579287) (lf 108203214782563297027211302) (lf 16107044888) (lf 10671579287)) (node (lf 11806208975238779502624) (lf 2023651) (lf 15033172032) (lf 11806208975238779502624)) (node (lf 132506252353737) (lf 7584096321) (lf 15436021862) (lf 132506252353737))) (node (node (lf 647215) (lf 123709890863261) (lf 3252619) (lf 647215)) (node (lf 10699552943005631823907) (lf 16846266603) (lf 131951865233436) (lf 10699552943005631823907)) (node (lf 112163609419970) (lf 7986667575) (lf 983107) (lf 112163609419970)) (node (lf 14430134419) (lf 3293455) (lf 14430134419) (lf 14430134419))) (node (node (lf 46731190509587) (lf 8265145767599913156766) (lf 10470088732) (lf 46731190509587)) (node (lf 3691405331) (lf 62129856897071) (lf 16912449580) (lf 3691405331)) (node (lf 114362699792580) (lf 16846119099) (lf 1695844) (lf 114362699792580)) (node (lf 103367511432038939215052822) (lf 3506487) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 10330573015638421438472) (lf 6778806307) (lf 16107233392) (lf 10330573015638421438472)) (node (lf 68723839311931) (lf 16175169744) (lf 13087752250) (lf 68723839311931)) (node (lf 15906513101) (lf 1148553160883421374) (lf 123159664394326) (lf 15906513101)) (node (lf 66526426865737) (lf 3375445) (lf 66526426865737) (lf 66526426865737)))) (node (node (node (lf 581639) (lf 53332555767837) (lf 3539301) (lf 581639)) (node (lf 14966841503) (lf 135255904018630) (lf 10469343260) (lf 14966841503)) (node (lf 811075) (lf 137455464104146) (lf 983104) (lf 811075)) (node (lf 8265082710607389065360) (lf 3260675) (lf 139654083887216) (lf 8265082710607389065360))) (node (node (lf 927837191354318982) (lf 139103053652125) (lf 3449251) (lf 927837191354318982)) (node (lf 58827831877675) (lf 1941613) (lf 442412) (lf 58827831877675)) (node (lf 98530627489893313900199942) (lf 13872496543863466164312) (lf 17047249022) (lf 98530627489893313900199942)) (node (lf 102762089264516544363790356) (lf 3424537) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 10182981046450943836164) (lf 123710025212113) (lf 524295) (lf 10182981046450943836164)) (node (lf 11437512784544503578662) (lf 140203907735783) (lf 647222) (lf 11437512784544503578662)) (node (lf 745551) (lf 16980590828) (lf 1695864) (lf 745551)) (node (lf 9076798002144061472918) (lf 3408193) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 102815008792731) (lf 107598678076773038304280644) (lf 16912539772) (lf 102815008792731)) (node (lf 68723839311901) (lf 958515) (lf 126456320278586) (lf 68723839311901)) (node (lf 14832738445) (lf 8523817057) (lf 138552827412566) (lf 14832738445)) (node (lf 66526426767385) (lf 3539285) (lf 66526426767385) (lf 66526426767385))))) (node (node (node (node (lf 286739) (lf 119311374647496) (lf 3539287) (lf 286739)) (node (lf 85837127663781805736230924) (lf 13134604257418583777348) (lf 524312) (lf 85837127663781805736230924)) (node (lf 35738356211743) (lf 1007699) (lf 548928) (lf 35738356211743)) (node (lf 1712335) (lf 8389599329) (lf 138553498501216) (lf 1712335))) (node (node (lf 9739988966106397196292) (lf 123709890977949) (lf 3162479) (lf 9739988966106397196292)) (node (lf 53328528777241) (lf 66528037642341) (lf 109961632350236) (lf 53328528777241)) (node (lf 1613893) (lf 8389566549) (lf 14228676692) (lf 1613893)) (node (lf 5704933395) (lf 3178761) (lf 5704933395) (lf 5704933395))) (node (node (lf 10805715085) (lf 105785658228184424664121374) (lf 3219847) (lf 10805715085)) (node (lf 16040583343) (lf 139104396091627) (lf 1695788) (lf 16040583343)) (node (lf 1646665) (lf 16980599019) (lf 13422755912) (lf 1646665)) (node (lf 120960776315090) (lf 3522845) (lf 120960776315090) (lf 120960776315090))) (node (node (lf 47830836387863) (lf 1013431976714764448) (lf 1695879) (lf 47830836387863)) (node (lf 94905178124558541550665770) (lf 8855513644349823500462) (lf 819254) (lf 94905178124558541550665770)) (node (lf 1925325) (lf 140204310388927) (lf 117661971955796) (lf 1925325)) (node (lf 48934106603545) (lf 3375433) (lf 48934106603545) (lf 48934106603545)))) (node (node (node (lf 13020315782) (lf 14967087323) (lf 3318163) (lf 13020315782)) (node (lf 6375596059) (lf 108203214782563847118798918) (lf 14362001432) (lf 6375596059)) (node (lf 4362592317) (lf 679987) (lf 1695808) (lf 4362592317)) (node (lf 101553901350691461298487312) (lf 8121098337) (lf 983140) (lf 101553901350691461298487312))) (node (node (lf 13691486349) (lf 139103322218709) (lf 3482023) (lf 13691486349)) (node (lf 123156108132508) (lf 7181459499) (lf 123155772080156) (lf 123156108132508)) (node (lf 55531042086981) (lf 8121147447) (lf 819267) (lf 55531042086981)) (node (lf 14698586323) (lf 3211535) (lf 14698586323) (lf 14698586323))) (node (node (lf 115459056910483) (lf 140202833862815) (lf 3441021) (lf 115459056910483)) (node (lf 11216124826914795126800) (lf 138554371817676) (lf 819244) (lf 11216124826914795126800)) (node (lf 114912455614661) (lf 17114816731) (lf 14362001487) (lf 114912455614661)) (node (lf 103367511432038939215151174) (lf 3359031) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 10330573015638421454868) (lf 1859683) (lf 15033491552) (lf 10330573015638421454868)) (node (lf 137451504222362) (lf 16175186156) (lf 16912449590) (lf 137451504222362)) (node (lf 1053962173398220994) (lf 1148555360443678910) (lf 14228062292) (lf 1053962173398220994)) (node (lf 53332287332425) (lf 3244363) (lf 53332287332425) (lf 53332287332425)))) (node (node (node (lf 73735) (lf 9224371956933029675162) (lf 3391845) (lf 73735)) (node (lf 12819095707) (lf 1108016365720846534) (lf 983064) (lf 12819095707)) (node (lf 565315) (lf 2023635) (lf 819264) (lf 565315)) (node (lf 123709085524113) (lf 3195139) (lf 138553901154406) (lf 123709085524113))) (node (node (lf 9961593105864873607174) (lf 139103322218653) (lf 3375481) (lf 9961593105864873607174)) (node (lf 56628540137507) (lf 15906726059) (lf 10469965852) (lf 56628540137507)) (node (lf 116561924366530) (lf 17114783975) (lf 1597560) (lf 116561924366530)) (node (lf 1744981) (lf 3277077) (lf 1744981) (lf 1744981))) (node (node (lf 15944596496389) (lf 1843297) (lf 1105964) (lf 15944596496389)) (node (lf 34638307680295) (lf 110621361578709332567638062) (lf 17046683692) (lf 34638307680295)) (node (lf 118761216090310) (lf 2072701) (lf 16107044943) (lf 118761216090310)) (node (lf 9076798002144061571270) (lf 3522871) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 1269787) (lf 7181492323) (lf 983047) (lf 1269787)) (node (lf 33539064438813) (lf 1007733) (lf 13893058618) (lf 33539064438813)) (node (lf 14832738501) (lf 8523849849) (lf 126458199326806) (lf 14832738501)) (node (lf 48933972287513) (lf 3391829) (lf 48933972287513) (lf 48933972287513)))) (node (node (node (lf 1237127) (lf 68725718556701) (lf 3359079) (lf 1237127)) (node (lf 1318945) (lf 66527500755045) (lf 10469425180) (lf 1318945)) (node (lf 1614019) (lf 8389599349) (lf 16912449600) (lf 1614019)) (node (lf 8855378520966094717072) (lf 3285391) (lf 16912449656) (lf 8855378520966094717072))) (node (node (lf 1187857) (lf 9298167940976811344076) (lf 3473785) (lf 1187857)) (node (lf 15704899755) (lf 59930565189677) (lf 12482723884) (lf 15704899755)) (node (lf 127008023060679) (lf 2056315) (lf 13422420040) (lf 127008023060679)) (node (lf 102762974726248130400632852) (lf 3490073) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 1237015) (lf 123709890961617) (lf 1105984) (lf 1237015)) (node (lf 11437512784544503578646) (lf 132507192058031) (lf 1695798) (lf 11437512784544503578646)) (node (lf 876623) (lf 16980590812) (lf 16912449615) (lf 876623)) (node (lf 9076798001593970114710) (lf 3440961) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 102814874558611) (lf 13134604257418583777378) (lf 17046757502) (lf 102814874558611)) (node (lf 68723570745373) (lf 974947) (lf 131953878499386) (lf 68723570745373)) (node (lf 663631) (lf 8523817025) (lf 15033204832) (lf 663631)) (node (lf 123709622509781) (lf 3359063) (lf 123709622509781) (lf 123709622509781))))) (node (node (node (node (lf 9518817198302440767492) (lf 6376104027) (lf 3277149) (lf 9518817198302440767492)) (node (lf 120957017759898) (lf 1892455) (lf 1597464) (lf 120957017759898)) (node (lf 140200551866543) (lf 1007667) (lf 1597504) (lf 140200551866543)) (node (lf 1695943) (lf 8389599297) (lf 139653010145376) (lf 1695943))) (node (node (lf 9740205138888510980100) (lf 139103053766869) (lf 3211631) (lf 9740205138888510980100)) (node (lf 123705863954589) (lf 66527500738633) (lf 13892812828) (lf 123705863954589)) (node (lf 55530505183301) (lf 7852564565) (lf 14362001475) (lf 55530505183301)) (node (lf 6107619411) (lf 3211529) (lf 6107619411) (lf 6107619411))) (node (node (lf 14027071633) (lf 105785658223678075989245982) (lf 3375485) (lf 14027071633)) (node (lf 35737416622125) (lf 139104396091597) (lf 14227767340) (lf 35737416622125)) (node (lf 57729259986953) (lf 16980599003) (lf 138551887888456) (lf 57729259986953)) (node (lf 120960574963908) (lf 3457315) (lf 120960574963908) (lf 120960574963908))) (node (node (lf 47832447000599) (lf 1013431976714698912) (lf 14228185172) (lf 47832447000599)) (node (lf 94905178124558541550665754) (lf 1974385) (lf 15435874358) (lf 94905178124558541550665754)) (node (lf 1794243) (lf 140204310257855) (lf 123159530176596) (lf 1794243)) (node (lf 66526426882121) (lf 3408201) (lf 66526426882121) (lf 66526426882121)))) (node (node (node (lf 872488965) (lf 16846135515) (lf 3490145) (lf 872488965)) (node (lf 12819112095) (lf 108203214782563847118798886) (lf 15033171992) (lf 12819112095)) (node (lf 4362592289) (lf 111830139851395718072385586) (lf 14227767360) (lf 4362592289)) (node (lf 123709085556937) (lf 8121098305) (lf 16912449636) (lf 123709085556937))) (node (node (lf 647185) (lf 123709890928797) (lf 3506547) (lf 647185)) (node (lf 123156108116112) (lf 16040960235) (lf 10469802012) (lf 123156108116112)) (node (lf 55531042021381) (lf 7986798679) (lf 1597540) (lf 55531042021381)) (node (lf 14295916691) (lf 3244303) (lf 14295916691) (lf 14295916691))) (node (node (lf 15944596496403) (lf 140202699612375) (lf 3383707) (lf 15944596496403)) (node (lf 3959873587) (lf 138554573168844) (lf 16107044908) (lf 3959873587)) (node (lf 119311039013063) (lf 17114816699) (lf 15033172047) (lf 119311039013063)) (node (lf 103367511432038939215151126) (lf 3408183) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 10330573011789929414664) (lf 6913040483) (lf 819207) (lf 10330573011789929414664)) (node (lf 35738222026797) (lf 132507124990160) (lf 17046683702) (lf 35738222026797)) (node (lf 6241755205) (lf 1148555360443547838) (lf 138552693194836) (lf 6241755205)) (node (lf 66526963769429) (lf 3260747) (lf 66526963769429) (lf 66526963769429)))) (node (node (node (lf 188423) (lf 1810525) (lf 3424613) (lf 188423)) (node (lf 12819095703) (lf 135255904018658) (lf 16912449560) (lf 12819095703)) (node (lf 581699) (lf 2056419) (lf 15435874368) (lf 581699)) (node (lf 132505178546321) (lf 3227907) (lf 16107110512) (lf 132505178546321))) (node (node (lf 1302673) (lf 139103053717709) (lf 3408249) (lf 1302673)) (node (lf 56628540203047) (lf 16040943787) (lf 138548935098396) (lf 56628540203047)) (node (lf 1630279) (lf 17114783959) (lf 16912449603) (lf 1630279)) (node (lf 46734814781461) (lf 3375385) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 46731190542357) (lf 106389051217826615441096736) (lf 1105974) (lf 46731190542357)) (node (lf 30239992635415) (lf 132507192090855) (lf 524342) (lf 30239992635415)) (node (lf 118761216090308) (lf 114852565098911132447113276) (lf 16107823216) (lf 118761216090308)) (node (lf 8191327264458147414166) (lf 3391803) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 32437673631771) (lf 6913024035) (lf 1106040) (lf 32437673631771)) (node (lf 35738221912093) (lf 958563) (lf 117660227125306) (lf 35738221912093)) (node (lf 15906480325) (lf 8523849793) (lf 131955757547606) (lf 15906480325)) (node (lf 66526426865689) (lf 3424597) (lf 66526426865689) (lf 66526426865689)))) (node (node (node (lf 1630343) (lf 105180088500219139439820828) (lf 3408231) (lf 1630343)) (node (lf 18144022470681) (lf 57731273498697) (lf 102265050841116) (lf 18144022470681)) (node (lf 1630403) (lf 8121131109) (lf 17046683712) (lf 1630403)) (node (lf 1728595) (lf 3293443) (lf 17046683768) (lf 1728595))) (node (node (lf 1140957193) (lf 8265136760400524181660) (lf 3506553) (lf 1140957193)) (node (lf 3288719399) (lf 62129722662957) (lf 524332) (lf 3288719399)) (node (lf 7896134315035445444742) (lf 8389615707) (lf 116561655005256) (lf 7896134315035445444742)) (node (lf 102762974708232082422267924) (lf 3522841) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 30238247673875) (lf 123709890961569) (lf 1597575) (lf 30238247673875)) (node (lf 11437512780695877238806) (lf 140203907735727) (lf 14227767350) (lf 11437512780695877238806)) (node (lf 12175328519692063703106) (lf 16980476124) (lf 16913129596) (lf 12175328519692063703106)) (node (lf 1777753) (lf 3522881) (lf 1777753) (lf 1777753))) (node (node (lf 120409073885339) (lf 13134568226422340206660) (lf 10469212184) (lf 120409073885339)) (node (lf 1564735) (lf 974931) (lf 12483231802) (lf 1564735)) (node (lf 647239) (lf 8523751489) (lf 126458870415456) (lf 647239)) (node (lf 119311441764553) (lf 3408215) (lf 119311441764553) (lf 119311441764553))))) (node (node (node (node (lf 1204359) (lf 6241869851) (lf 3211615) (lf 1204359)) (node (lf 120956816408716) (lf 57731273482311) (lf 13422362648) (lf 120956816408716)) (node (lf 140200551866527) (lf 811091) (lf 13422362688) (lf 140200551866527)) (node (lf 1827023) (lf 8389533761) (lf 15435874404) (lf 1827023))) (node (node (lf 24740957888517) (lf 139103053766813) (lf 3285391) (lf 24740957888517)) (node (lf 123705863938193) (lf 1925227) (lf 116558702215196) (lf 123705863938193)) (node (lf 55531042054213) (lf 8121147495) (lf 14362894422) (lf 55531042054213)) (node (lf 5839151123) (lf 3227913) (lf 5839151123) (lf 5839151123))) (node (node (lf 114359947894924) (lf 140202833862875) (lf 3391869) (lf 114359947894924)) (node (lf 35737416605713) (lf 138554573168874) (lf 14362001452) (lf 35737416605713)) (node (lf 99135754527527676485877828) (lf 16980598971) (lf 14227767375) (lf 99135754527527676485877828)) (node (lf 120960776315076) (lf 3211559) (lf 120960776315076) (lf 120960776315076))) (node (node (lf 86871553228934) (lf 1013431976446263456) (lf 14362001415) (lf 86871553228934)) (node (lf 137451705688234) (lf 132507192107217) (lf 16107044918) (lf 137451705688234)) (node (lf 1925315) (lf 140203773386943) (lf 126458065109076) (lf 1925315)) (node (lf 48934106505241) (lf 3490121) (lf 48934106505241) (lf 48934106505241)))) (node (node (node (lf 1409359877) (lf 14832853147) (lf 3514795) (lf 1409359877)) (node (lf 14966595743) (lf 108203214755541699262988326) (lf 15435874328) (lf 14966595743)) (node (lf 4362575905) (lf 2056439) (lf 14362001472) (lf 4362575905)) (node (lf 132506252353741) (lf 8120967233) (lf 131956831289446) (lf 132506252353741))) (node (node (lf 647199) (lf 139103322218701) (lf 3539315) (lf 647199)) (node (lf 6644129827) (lf 15906726115) (lf 126454307012636) (lf 6644129827)) (node (lf 117111747322053) (lf 7986798647) (lf 16107724912) (lf 117111747322053)) (node (lf 14698602707) (lf 3260687) (lf 14698602707) (lf 14698602707))) (node (node (lf 46730922074131) (lf 140202699579551) (lf 1105944) (lf 46730922074131)) (node (lf 3691405347) (lf 1957999) (lf 983084) (lf 3691405347)) (node (lf 972891882211819716) (lf 16846250171) (lf 819279) (lf 972891882211819716)) (node (lf 103367511405016791359471638) (lf 3473719) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 10330573015638421454856) (lf 7181475939) (lf 1106020) (lf 10330573015638421454856)) (node (lf 35738222026781) (lf 16175186128) (lf 12482773050) (lf 35738222026781)) (node (lf 14832771277) (lf 1148555359906676926) (lf 139652204838996) (lf 14832771277)) (node (lf 53332287332377) (lf 3178833) (lf 53332287332377) (lf 53332287332377)))) (node (node (node (lf 319495) (lf 53332555817045) (lf 3457381) (lf 319495)) (node (lf 14966579351) (lf 130857387704518) (lf 17046683672) (lf 14966579351)) (node (lf 680003) (lf 2056403) (lf 16107044928) (lf 680003)) (node (lf 132506252353681) (lf 3252619) (lf 138554572243056) (lf 132506252353681))) (node (node (lf 1433745) (lf 139103053717661) (lf 3424633) (lf 1433745)) (node (lf 10847144907794593103878) (lf 9224444023324234498218) (lf 139648446742556) (lf 10847144907794593103878)) (node (lf 56630687899719) (lf 16577781975) (lf 16913031292) (lf 56630687899719)) (node (lf 102762974726248130400632900) (lf 3408153) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 46730922074117) (lf 123710025212121) (lf 12483354682) (lf 46730922074117)) (node (lf 11437260579116744491030) (lf 140203907735787) (lf 1597494) (lf 11437260579116744491030)) (node (lf 647245) (lf 139105000063196) (lf 983119) (lf 647245)) (node (lf 9076798002144061571222) (lf 3375425) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 32437539397651) (lf 15772475619) (lf 16912449543) (lf 32437539397651)) (node (lf 68723839311917) (lf 958547) (lf 123157785346106) (lf 68723839311917)) (node (lf 15906611405) (lf 8523817073) (lf 14362280022) (lf 15906611405)) (node (lf 66526963769369) (lf 3473749) (lf 66526963769369) (lf 66526963769369)))) (node (node (node (lf 40133852209157) (lf 123709890978005) (lf 3457383) (lf 40133852209157)) (node (lf 18143888220177) (lf 66528037642343) (lf 10469507100) (lf 18143888220177)) (node (lf 1728707) (lf 8121131093) (lf 13423370312) (lf 1728707)) (node (lf 5839167571) (lf 3522821) (lf 139654889193596) (lf 5839167571))) (node (node (lf 3288473609) (lf 1826911) (lf 3539321) (lf 3288473609)) (node (lf 12819226795) (lf 68726792429613) (lf 1597484) (lf 12819226795)) (node (lf 8486430125394151096454) (lf 8389615675) (lf 117661166649416) (lf 8486430125394151096454)) (node (lf 102762974726248130400518164) (lf 3391773) (lf 102762974726248130400518164) (lf 102762974726248130400518164))) (node (node (lf 47830433718291) (lf 123709622460577) (lf 13422878792) (lf 47830433718291)) (node (lf 11437512784544503480342) (lf 140203773485287) (lf 14362001462) (lf 11437512784544503480342)) (node (lf 1679555) (lf 2089087) (lf 17046683727) (lf 1679555)) (node (lf 48934106603593) (lf 3547567) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 1286173) (lf 13134604255219359170628) (lf 360472) (lf 1286173)) (node (lf 35738356244535) (lf 974899) (lf 138550948364346) (lf 35738356244535)) (node (lf 778319) (lf 8523620417) (lf 131956428636256) (lf 778319)) (node (lf 123709622509769) (lf 3473751) (lf 123709622509769) (lf 123709622509769))))))
set_option maxRecDepth 524288 in
private def p2217803 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf7c231c1bb02da06f208bc117022606f2102c1a1040a06ea10bc1a1042e06ea221c55906ba0d6c16182c5068a03ba036c50b0885004e00a801300d911860f683e48833106413f440b89b60024205445d87f60ed222bc1ef00aa08640dd445389861334162844088a300241f34449834606ea221c009080911060048184885f002422b442d80121142077c009081d03b6077849901da1272077c0ef01ea12ea15bc2df04ee0ada215c42b0b76121a215c1e503f2122a188c1d503ae0cdc09c4297852e0c4414c442780121002211c11b03890fae18f83ea85c70cc4171400b88e2002a20fc46b083d105e23c8416881f11d4207440b88aa135a202c45b08151006232852287d311a420243e788de10020c2c45307d105ae231816a828311841f3411d803a047209fc185028104f60c2813c8273061409f411582fa045409c416b88ba05aa004c00902d5002e297800a883f14a400544178a6e002a207c5330015102e282800a880b149c00544018a5a002a1f4c4bf00150f9e290800a82cb0594005411d823a002a08fc11f0015057e0af800a8237046c00541218242002a019c40b00650016205800481e7109c07943df88860fa21c9c44307250f56220842280230f7c00843c588920f521d8c40f08010eb620783e6816310ac058439f8856107a186c42d06190e76217830c81630f140584033876200ca1ccc3ad006500461cf8010800b0e7400240f38732001203ac0f300e9053e2f9814e80bb005402e41bf863e06fa139c11904e50fae0f083ea8747004c1d142e383c618120dac2f703690b4619782d085c30ccc17040ab853602aa169c31f0809094618e8416816f005c05b424583020b4a121c17f0489066e0bf8242804b004c01240238026008a09cc0190271062e0bd818a8307060c0cd419983060662033c01b00cd01a600d8068831306241714131823604c20c3c18704a1050608e8140827b047409e413f823a04fa218c0c10861012600d80488327064c01c4605833e01940e643af875e00ca1c9c3930009180e21d85b10505180618a82948bff09240c881ff04c10d3e1a780e68bfb05bc0bb82ec8beb0a9419c41d9830e060c13341d583aa0c4c0ec43af884e0eba107c2d90bea17aa106c20d041e03a21b8c3290656137a0a7c14f06e104ce08d81328bbb0cd412481ff0bba0db20dac307036a09fa2fbc19f03750dc617782f102ee0ab40b5414f823604740a7436f86e20c3c1b745f38312060c17745f1833e073a11dc16904750b86170829488630ad405d43a788620e9a2f5c33305b20a4a2eac30f058a0d5a2e0c4b701ea134a1cbc2ad05dd09d61d481ba84e709cc13a85a686070c0c0dd405d80c201741cb45ad81ee134a29cc32306aa17ac0dd444d88f614e4005443980ca0cc406d43bd826e0a3a1dcc43907710e861d083bc87570eac01943f3868216741a0851d0a7215842ea83f30b320b1422685a3871e16121f9c341071a14721f5c329033e0ce42e081ba82bb0fac0ae43a987520fca0f5c21903d6049c0dc4405864e07c41f6c2a106710e6e202815d07360fb21ddc40f07750c061aa830104f511361ae8359068616b21fdc44d07f502b6056831d095902b605685f1015a17dc05685a3095606442f945fb85ae17ea2f9c2ef0be60b642f745fb85860ba22fcc2d504ee0a4a2fbc5f709611286123836888a31284228800a835706ac0e045f7854612b22fac31506d517ce257829b095917c625682a5094502b6056832b093517361a085cc815b02b42f7c4b706f6127a056c339015a12a40f4847c8b530e3425840ad815a12ac2d1c38f093d02b619a8249015a12c41c6849e815b077425284a108a2127c1c284b506820da41b682dd05ae16b41318261011a168a055c31d0b5100d60558035015917b616e82ee8bd7112c1fac43907e917a60ce81d687d30fa40ae45e781da13fa2f2c38f0b05178e07b849889af135c00545e1820a041c01c45df84920cd41b645dd862e075a2edc1a9038517661a3834d0b3d12161a0835a889f113c242800a8baf0e242cd45d586860d140b545d3871e0e342bf43bf88920efa2e8c2b9042a0d5a047c26104d2023c054417382ea05cc1ab45cf86820d5a2e6c2d906d5170e1fa84390781105e136829b04fd104e20b842b07ed0f0e1d083c287930f2420941ed8892104a0dfc1ed0b8606fa2e5c1ab038517260cf81bc8b8f09242e2c33503ad06fe10c81ed037d170e19c85c18b5e10d2291c523001513c60c88152882b10e420a445789e2115c00543cb879611341da451f806605741d5844307d1117e22f851f00151036207840c87a70e841e94437887210da2dfc41b08650126048804900cd16f60d481d68b7707a429f45b981ee141a2dbc1a903a50ea622483b6874700cc01283a908820e8a223c449088d16d60cb82648b6701dc219441b889a106a03bc44d079501d60418081004e01dc03a8397800a00cc1c9844307550e560028397072916c6215841687bb0e841ee45af88920fca2d6c221045e05aa2a0c29b0a8116ae01a8037021116a6136827a8b4f00140ae839508620faa2d2c19705dd168e0cb80388793112421a40cb8066032c1d484410791168605380a50071059e0b3800a837306e417b81be85a302d4168828c8b1f073418580da8b0f163c2c3829f0b11163e151829b0b1d) (ReplayFast.packedGroup 6 0x16542bb84b3003603ba08ac291051a051408a45e7833e0c3e03281cc803709241b785dd05b2006c18745dd831e08c41b7826505ba16822e1c5a1046216d2187c249061e0c5c2ee860880e70e14039408186da0dac125863880e701cc27e80ff09d101ce33a83850bce0e1433a859d021a042c1c4838501fa19e40748073064612cc2c080550436198c04085c30a4519e607e86778cea187603f861c8ccb0d341b5843101cd198e2ef85768c3b179c33184b28bcf0d342ce44af896e12ac25884af0c7a12a220cc549082d00fe01f85550c390d1e1a3835906b608ec20c8664830b03dc0c240f181e203dc2f346658586199233ac37b06f916ee2dd843280bb036406d80b501660172336c66d096519ce0ee81ff079601942bb466d81ea133a1bfc3890b0104be0e0811b825e046a1bec37f06fa19b21bfc37f0b010df632f837c8ce3033421c404983b60124109466f8b4a00e2308c06500ee0fec30884388ca3087c328466d86ea166a1e5c3cb0cd1014e0ff81388023014c00842ff854a0bfa1cec33107390046094801085ff0c7417f4283864a0a0a137c11904dd180619a860089770c7c25d43bd865a0ef211ac22b0469194e19a86528cd714bc06d466981420154035466787d20b0c11080088ccb088419b4419846619721bec37d0b290046013801f00221062331c549081d198611783568cbf110c117822101de0a6422e4123824609e225dc19f03c206ea181c35b068e12ea179c2f3060508e611c822700d919761a3835a8b930d6c11d820d04790fd6161844c850710541fa85c9036d09f613e82f5050503c626880f10975196e1618426846b089411a445f8012117a2a0c4cb024e1302233c29b0b190c6e18d831d0b19108e15085408033047c2114015802a00642f884668cb303dc26745e5870a179232bc385071a165a32ac34d0a91194e1a5824d06d110a6004844e87cf00241f34005800a10a2328c22901dd193e07e864d859e08fc1b7460185b218021cdc1f50735191e10f86468c970b6414b4649870e1652300c601085d08d611a86408c8f08a40fd8009023a16da322c1ff04cd190e00483e88c83002420f411b82d6002408d463f86b608ec11280ee8c7b0b64217463b83220b64174446f8a2e0b0c237463985ba00e20c9c5a1032518de2b28233094d18d62be832f09c118ce1a083688c630d2424c40df865e0cb426f406781be019a004c0df0011178606f85e08073037c01c45a181be1682317c4d5065e1452316c4eb066215e2301c0df041a00240b584688be7089411a80ee82e705cc0e0455983e6150a11bc56b096608dc2cd450b846e089411a8336876707d419c40df8ab2037c1c6850a8247048c0a840f3826e072a02cc0f3076601622aac12704a10bfe0f881270c060ce20d8c3350361037e2f9855481af037c17f80d6839f067c03281ce88930c2417d80d884770d640bb835a82c7058c11d404f809e1122315c2330c330fcc1ad460f85de05c417546098272076a2fbc12703e206f22d3c2d706dd00ce019842886a30d4403e80e8869f0acc1a7458f85860d621e5c3cb01b50ea61a684fc859b01541d442c7858e058c16643a986460ea22b0c1130b4d13ce0f38608837b0c940de41d98662163a0aec17f02b9064e0ec819289870cb42fb444183be183a217c3350c310ade1a482b687a7130c220413f89e610ba077c55901dd007600e813e8273007409c439d88720f4c1ce43a984360ea2226c56100121132314c56b035215da13dc26d053a09ea2fbc3fb083617dc0e7460b8572182a09ec01d027907ae02a81ea877b0a7413683bc8b4f049409485a684ff049c192827e861b073c1d8830c8c130cbc09b80650c120a2a313c223042518960d6811e8c470d1c0744621842a0d6a30fc151026705d4099461d825a0e8a2e6c1e30a1d1296123834b06d910b61c483910b2d0cde252842c8533156416282c301dd09c619b813b0531019e0b58009023e04741f48249066a019c0ed41bd837a0c1c13c426f84de09c216ac249066a074a14ac3330b9909de16a82770529186e2798227047210ba30cc24906d1185e16c833306d202641b5461589fa0e14277461381560f261e483388a6704dc0e8428f880e066a0eac32f00ca079c09b81d5039e0c2c18380dd0a660a3a0eac32f08060ffc1e9839f01ba0c2414741b18492074c0ea83170362019c04a836c8c230c2c0e7460f865e019409b85f080af013c02b839288c309e423081468c1b16bc0db460b824609e2107c333041d18262a881d08c0f067c0e543e3828e0a2c20d83e28c0b06a40e045f7860e0a2a2e4c307050116ee20d828a8abb0d14112835a88bb0d0c1ac441384f2104c0db43a9814206ec1d4806a839b073422e806a8aa30ec4210417382e604c22a4c07b01d114a621c852905c514de07a84d08a670e7c1e7419384c609a4125819282bb057412083988a5f033c06883928a5b09242db452b84f20c1c0db452987620f42293c1e30b91148e0f185f68a430b5c1a4836884e3057413883948a0b0924282439b83f214f210ec39b0439004e00981170a3d11b62a7852b08da147a282c1ff04c5136e16c859289af099425fc1910a8912662ae8009082d109e2a4842688df01b4162851688d7063c132400b8aaa002400544518b121544162845088d3047c090831888cb)) (q (ReplayFast.packedGroup 6 0x3405a805d0892045429783e0804f086c02a832303760fc403b832f007614c42ab80e90a720c14013805c82e316441978249066a01cc0ce830b01820f2c09c805b0ce61712060c073033a0c2c0ed805b079502b619a85df049202b4046863301860422056c3350bbe092428285ab0c66099417380ac809306bc1268048815b05c40c1401b815a006c255838f0965006e05680c1003619d41f9820986b6089c1c6867507e608ec1ac838f03631904161857e828b11441618588818302b406041198662184206dc08d0211030600d867507e619f42c080b187221652056c675003618ac2598675003618ac2d48675003618ac24d832b015a10d40f684330836094c1f982e5016212a4257842f059e12b4136829b051604d40d881ff0aaa128a058c6750c5602b42198077063e07d4039819f00ca10e413a80cd093902be15281270bee17440dc409384e60a3415480b081170644124864481130e1432440578042007c02e401586620c8c00a4029869a0da41b682dd0bc216840144015867e078c0cf81c900ca033406d8529073a0f341e8817f02320f142d783b101c6039400a805680f30a6c26d85a4805311ac11185b4803701cc33a801b0392067c0f1807908f212d42cd84eb0c5a0c7c03285e50cae022c27f80cd0a5210e411f83d100ee0eec1d884330be20ce409a8093015e0e7419d80290136168403780c3028a12fc17740298b5611342cd80290b1a022414d82230b260ccc23540af826a09ac14385eb0b25024e23c85dd06de083c16b82dd0b2612642d084410446135a045c4b508f2176404581050bc2168407085b5089a088c24c82d70b49022e20c84b480f3006c0f1819f00e619d419183850712155c298847309d201e427e833f019a14a421c839d079a0f142d780e501c6015e104808b055602bc0cd840700ae119203cc385070e16541c4858109d212cc23a8073069a01e406081050bc2168426782b5060a14a411f8092856b0c8c07085b5042a0d54074c2bf0b1503861b385a481830e1433b84b280f30d342748475088a0fec171823f00f204142f085a1012716d4111846b06c6169203cc34d01d2039c1a8807908ea0db41b78333056a030407781890b8600e200dc37f01c213b425a859b0af2179432b801b01260d2c1a4836109f61262049c01b04920cd423c836901860b5c08485a1012611341fa849880370cd42ef84a5003618c2276c38909da0e142c044ed89da0d2c1a484f706c20e141c380ef0b2a13ee0c782ee89ef13b41c283870c1113b61bf80e1069f0d3c1c2838708ea12cc2bb8595049210bc16b80c302121684049844d01de0fd60d7862686ff0dfc1a686150c710dfe1bf83f483df07d40f7858087eb185427f437f869e041408383f5070a179432b8479096a15e421785e104920dfa235c36905ae11a4226c23108d50fd608281070b3611d425985770bc20e241c385810b2a0924217837f8b4216d411185c305ae019a1a7c34f0af20e142bb434f8bbe13dc09fc37f0b3501f61f9835906b608ec1c7838d0b0a166411083f480e719d409f84ed01fe1404039859f07e603f40d9844d0c46172403e823b069e0d62226c675027e13b407f850100e6167c1f980fd06b608ec1ac8221069f0d3c2264337858a0cda27bc5df0bc9119e02a821907d510c625580f5099110b62c0865f0b2908463018442841b0d3407841878a6e12d209fc42d08ce083433a83f3039203f409f867901fe08441c68186842319d41f981b30b9208420c3c35b06b2061c27d82c30c35061e1ad82270c46039c03c818708620dba108c38f09ed04fe106838d042219d4106831f07e603f430f813f080708841ad413f81fe19d41f980fd027e13ec073823b06b20acc164413f80ca03fc33a862b03c6067c07e85d504ea100c09f823f0b4d09d61a3848500aa19a410a82748c3f0724199801d0366139c2ea867b0442091c1ab836f05ce098430f82028cf7139c33d836f08160b0c2e782590bf5175611785d4842319d4315820d07e603f41b6836b094a08fc1088403071a19ea201c1e301fe0194171849d08060e84334467b89ce0b5c33d840a8d0308ec1ac82ad01dd083633a83f301fa13a407f84fd01ce08ec1ad8359041a0acc07742118c46039c108823b056a11a60b584688cfb1214301c359044e0a62233c42d0cfa01cc275806506520c7c0f186030666164c340846709691a0603984eb0cff03fc27f80fd0ca919f6039859a8c0701cc07f84ff01fa1992216c42d01fe180c26f467b858a08bc2e746038c0619ec21641a1834206ea33dc0fd01fe19ec2744469801211a233dc67507e6177c33cc38f09c1199e1c8858088cf19a41dd843d08ce0ce2301c42d01fe01cc275442d8cce10b41c684fc885b199c33c842d072215c2216c667085a03f40398639066a180a216c67905ca01cc21685828cf301cc31c80fd0bbe15e411d835906b6039c15986788c07039c1b5823b0c05199e07e80730cce19ec33e460386b60ad4301467d8ba6165233dc0fd00e619ec33e46558caa105a33ec6390af213d4242823b06b2083416186428cf703f403986670c7201cc07e833506d60b5c1b6824d0cf60e3c2cd823b01dd19ee19a858306da0dac11d824d05ae1902333c6390bbe15e42ba823b06b2199c24246798442190a31cc341069a13fa304c3490696) (ReplayFast.packedGroup 6 0x2a014c00b0052011c07640298052011c015800b071e10c2014c029008e19d41f9802b00160d6c1ac8221071a00fc07a83470961011e33a802907e600ac31582088053002c106800b0052061c00580f90bc500a6005802901e1010e19c85b3087100a6014800b008e06cc025807b0a9203ac08285e1007a058c05d403d810e010c0424029801600a41898335007a012e0c28416805300ac32b800b0cca011c2f080e10051011e003818508f100fe22982c3099900ae005866d0cea00ac315858107e60844058403d80f61524025810700d100ae2cd86590015009e1c2859e8017002c33a802b0b3e01f40134035863e0a9419c84350b5e07b4057402b870a009e33a800b0b39006e2df8338802b13ac08c8578801b0654178400b801a0e3400581ef003600541ed83b90cd200341c785d30bca00ac27082d900ca15c432982eb0c1e06c200ac00d003602841c7800b03de174c33a85e507e6015403f81b3004e138414a833305b20cac1b4823f002a173c16281b10ca6179c2b8402b8016003418f81ef004e0f6c21b838f0c6a15f419c829b0af5009e33a801b001600342f283f303de02840398111071e18d42be84e1004e0d6200ac36704160052013c54d063e015405082b9099215ec062829b067210fc21a83a10b5e07b43348071037a018401f400d80161604058801b001604fc029867507e601fc0d9835b001a0b6432980158bfa08f2006c4e90036002c2c082190a62155c0f78055014201cc2c8832f002a04441eb83d907b601dc1df85af0772020c038800d007a017417c830b08ad005600d800b027e014c19a8591002a148401380ef035e19d41f9836905ba0b3c1b684e9065e160410c85310aae11cc0f78055014201cc01584fd021202540ed81d7026a04e40a682f10572133c2c580c5018e09b401a83cd079e0efc1cf807501660a4201ac0cd065e015406c805d016604b403a8283078100ae00d800b027e014c19a8015004e19d41f9836906da01fc23a80350bc2015c173802b008d015e005813f0cea0fcc1ac4027801604fc33a83f30475005600d807f001604fc33a83f300a60d6c0d9824d049e0a6411e816f02f200541b382ec802b0cd433a813f07e611d41b582dd007201fc01a80468017006c0058015004e0e34029c67507e6015403984e90aee078c0328331079619a417c83b70b5e1884291402780160e340058015066a0924319867507e6100c3404015871a0e1c2cd400b8036015433a801503ea002c01383f300a6139c2ba80650cd20edc2d786210975014e33a801b06e2009c1f9808d00ce014c26f805709ca0a5419982d90c2e0da40848247017e022c205405789b20c7c0fa801b00aa028403984e3053612e419c843f086a0f741d085af03da044433480710a4e0314031803e80a7006c0508371004e19d41f9808d03ea0154029829506660b6430b86330212091c05f805701170b0c15b4053863e07d400d807300a6033427c84f500ca19a41da83bb00ee046421e80d705120ce2033c67500360dc401383f300ce100c22a808d081619ec2f081970bf5019e33a83f3011a07d400d80550142019c19982d90c66091c2c7805780ae067c32140678cea0fcc046831f03ea014c1ac835b05860884185864300ca09d202bc23f048e0c3c32140538cea0fcc04681f5003601540508073079601942a585250ae6014c29f81910bf6100c3214027870a0dc418f81f500e615e432b84eb00ca19a41da83bb00ee046421e80d7026a0ce4144864b0b25002e00a801b0cea0cd4124805707e6177c31980c30116019c0848095004e0b7c056822f0442002a056c0ad0b9d009e33a83f30116139c19585df04920cd431980c3063e07d402a8189004e0ab41ab8215037616bc21a85870671019e2ef8249066a18cc0e481070182100c11d806681830ab41ac408b8bbe092419a86330186148431e808d0182036c084808b012a04e40ed81af08d103060468335049214842ef81c9020e100c033408d858a198202bc01500ae02242cb40578036015c0468335049214840fa8055014201cc195838509fe03341e5805b01820c5c1a581db03ae12640ff80e90271030627f80cd0a6a156c2ef842f0c7a0b742c980db00a6022c2a2405780ae02361c284ea80af006c1c2834d0bbe11e42f081970c7a164c21782cf0366015c046854503fe032a046c309065607d416982a1086610fc20d83a1051a035433440578a6a156c195824903ea015405080730796016c02985450bfe07fc2e281af029d014e19581f505a610cc21f80770742015a013c19d0182014c0eb401584a610b42cd859509d2094c00d80730cea009c27e80150aee0cd404681dd03e6150c0c8808b0bfe17b406d84a5029d02362bb83350b2a092429084e909fa0334039808d062e0d2c07780e90b2205c419782cd00b6076c2e28673027103a616c860e811b15dc27484fd019a086c19185950a62155c02a80a100e6198c217863d05ba16440b88109065e06ec04683f107f2022c03b83a10a86015e02b8070804f1654274801b0366009c0ee81f30a860644065c2f102660552013c0270aee067c03282cc804f0d3410d83230b2a14c42ab847508e6015405080730392177c217863d0bc20b3c2c8803b065e05c416681bb00c20fc41fc807708360f741d083c3022201c404180270196))) (q (q (ReplayFast.packedGroup 6 0x14ec06e80e5019e0bd417b80d281b30cb40bf817d01b103960f48488819f0d0401e832d02fe05f4067841d084207b41d886070396151c0ce8307012a03a41ab81c10c16153a06ec03d053e0a6c2a98145025e0bc2067c03d02b605640ab8031005e00b4067826d08d9035e01e854b065a056c0ac8157006200bc01680d707fe0e7c06e40d7807a0a842a581e501ae10cc0bf80f305ee02c206ec0dd08d9035e196817f07f6106c06b80f2807b155c0c4855f068200f429d817d02f608ec1ac835b05720854072854703e20c7c2a782a5024e051c23083e5060e1832072c0e9044a0e2c07282c30aa506262ab818786f6142201ec509007a155a0c2c16301c9060e0878368830303a41ad4093863a11b2001c00301250176197805c8097079c025406f864201ba05fc095017d03ce19680f281630cb4058401b853a006a0bcc0e90c6d05c612981988183099c060416f84ca03020b6c263018105ae13080c082cf09a406040a5814a03020b2c2230181058e11080c082c3087c060415f84ba03020a0c1fb018104fe0ff80c08277096c060413984be0302099c197018104be0c880c082430964060411f8496030208ac2470181043e12480c0821b063c060410b84520302081c2310181040611780c081f3063406040f1845a0302053c0a7018103b611980c081d7095c06040e98456030204ac201018100f607180c106f60e342af8553012a00f416182c501cb00240a040e3871e1422068c0d1091103860c0817d02f609b414e812707c50376136829d019d03661fd841b0396035e18380ce81a7033c2a881ca81a3002c2a340cf82fa06041454053888e16bc07d821b00a5001e00381c28183160406083530bca1442060c0c10b01032e03d8368818303041c6851081831234288800b0aca160c1bd83f30b0616142428359047608940d840bf846a04ba003c0070c4902f600381208177001c08f40b9800e0c4205bc0070bc100e60038038816307941f640af863e0eca00cc00702be05940b380af082e006407740af870a103a00cc0070016100400c800702ce002c200838f0469014e1798354800f001c23a403d807a014a056c5eb00a502762fc8052812b18ec029408f850a18ba046c27100a5022e13b8052811304ec029408785b6014a042c2df00a5020e199805281030a5c029407d8526014a03dc2d900a50076142801c80f30a1409c400780f201ec1a18007080a0e342c7847080f7001c03e807b044208bc0b5407d890a11ec1bd845a80f7107c1c7845a80f311e41c2845a807b0ccc16c803c80930cd40244073857e0bfa029c5910a2a01cc2be80530ace002c24740538a2a0e142c9837b00a50186030809d00d501d618e803280e70e3c28a404b864e0a8409b804a80df07b4223830080d30a9428c402b888600ac1a185f280a70fcc029402980521672033c23f0a65016624f82c30471012e03283fb0232130c32781d0808f0654177403d86961282019c1f90be900860b081690595006e0f28327063a006c1de4015830200cc122400f805217940258029070a134401483850cae011c2bc81e909d6019419584770a6a002c01e8021067210cc21f801500ee0e8407a810f021601bc0358439001e0344067805880430c6c014401580520e1432b80470af207a4275806508f210cc03b83fb002a026c050810d096a10e40ec822d019a08fc27f85b50bc2195200ac43f07420f742198077005215e40f484eb00ca0cac23b853500de01ac0078021002a10e406b81110cd6033c05e80c7074a0f1c05b8137004900860078029065611e42ad80fd01fe0404081867f0c7212d40268021028608041d184f1007600741998080804315e403284770a6a156c2a2813d00420e641d583950a5e0374059820f0b2500f623c80670402064401e85ed0b1a01e414d808f0072164c114821f04960ccc290849880cf1514152858c80af033407f8438808f092419a80470a42191c2ff86010271012e014800b070a15b201ec191040208b401e40298052012c333800b0ad60d04029c22b06b5012e1a0800b0ad61654015c58f0c7d00a62cd83870b36162c267802907121654274800b0ad611d42c0802b0b220b642d2804b0c9604f40c882010bda023c01c86510692185a025c2d906660924329852101d203ba015c4b30b021654005856b050a00ac2a1820100960074278404b866a09242ff85210ca100ae13682850016160419082bf02860a7409c80110096014c07f83a90055014e09b81e7065e1844208827a809715ac2bb862903f60b52015c32f00161604015835f014214c42ab847301fa0404081866303ce04dc0ea80d30166012c010806f076a0fec261864d03a1012e1d7839908120e5402681a7061a073419e819a805300a4005807f06a608dc24240298bae00a2023c1fb0a5900a626780290b36022400585810ad608b403f858b008e0c5c1a58349038a03bc0c7817505e1011e2cd8321057e13a4044800b0b0213f419f80cd01fe03dc298855708ea0d3c21c83cd078a07b422380e301ca0d5405c8207043a05b4140826b04da164416c861705c219ba014c00b005100f62f68192805715ac02d80650aee18a40fd85c6805315ac1af8581045a11d430e840f0bc201ec01e400b8052002c33a85c1005219d401585a3005219d4023862b0b3d011e33a80290b5a) (ReplayFast.packedGroup 6 0x240584049822a009a022c385071a0e3c2c680090b11010e08780268077021c0404023844e003a004c009068a058c1ad401b825e0bba004c009004e006c04982c501c20d7200dc2c308b90026004801b0202173a00dc0ab0036007e00c806c803700240b185ce8013002401d82988013008c162801f01560d04021804501a6006c0b180e50012078406c833507d1011608781150012190c05d81e1017e109a021c2c50156010c08781150c86079422f4043803e0d04069839b0189008e01182b9008600b614d802c80870b1405583e70077058c242402d864e0c743094023858a02ac1a0802d022a002405e811d0159007e05582e5003e045401182c5003211ba011c01f01d6173a00fc341003e04ec09c803b059e0324011403b8682007c09d802d025e01e408680ab00761464289806d0a0e023c136831d02ae0124287403b868200b400f812f00f204ec08680ab0032012400f8341027604e4011c18102f9007e0ee8341003e038c1b78023015600ec0b7818d0202006201dc15f0909008e1678341005a007406f80ab0a3203a4289850f063a173c136829b05720ce40ab84350a0e07b4091401f868202ac0218037016e03a40b7809b008a007c0c0850c803f003c0318519068200b4289829b04da0c741938503007603f40ee81b300aa034419c8433087e01dc20d83a100d601c403280230a1e0b3c09f828d0a0e035400f805c816f02dc1a080f080870d0402180f18302032a021c043016f002c0624043816e03f41a0802d03ba02ac28c84ef09aa0c7c0668513053603a40b7817f066a143c02180c481d3058c080806c804706cc1a080c90046143a06cc0bb023a07740f0814507d1035e1be851881170364013404b81e2003a00bc4950af219c427f400f893e12cc007837b096d003e24f84b3071e12cc256831d001e127c06b84a7070a0e3425a84b102f20d042e78017011612a408a80d3012a11f4251804b0935005e0c28141002e01e2045c5cf05860cda007c49f01d203cc23e808b024a12d40078112824b035c25384b30a1612142f740e981d2127a089c375096d03ce25980830bdd03a6258838d0965035e24f800b08f9017e02f804d00d5010e195804280a3068c02881ba81a3135426e800b090100660048019089d032619a81828163165428b838f0b2a145c058837b0b3102c62ca8657068206042b4800b0921012e02580b0818b03142488493071a120a062c063092e19d42414063890a018c055c2c305ae0baa031c163020210a202bc0090239008e245800b0ac5006e097816a802f03a43028335021e16dc0a5816a802b0314064813703ca09b4193831d054a015c08981250252035c1bd83390036055c2198435087a005c1fd81ed075a02ac0a482bb02ba091400a8023084a018c120814680c704dc07981d1034a018c068415d8576049408983a5074e051c0ae81a501e5015e0f28327063a015a06bc0c5019207941c7826d064e0c74152812503160fbc1ea837b0672055c21a80d70489056e0a085b6828f0aec16080ce81af07b415d80aa808b02940a34033806612f201fc33d01ad00ce2678191099e0e3c019821502c6040407483d30cea134c022815b099a00fc16b817a82b70e342674045898a133c26081f1063e12e419584cb0a820a9419c815b086900ce01984d306f6133a019c4cf071a0d0426685cf007e045402284c50066034c04a84c080af0a6c1e4825080670c0c23f84b9099e0cac265831d006610cc03b8057098e064c0b940578972015c25e41938326133a025c04b0865064e1c784bc800f02540034191870a13420c3c1eb07ee16c40c3418f844a06aa048c0910425063608a816302dd06262318205019e0a3a0c3c26d053a09fa0c2c14103520cd40a2417f86d20db405b80c301b505f60b7816d025e080a0b3c095025e059a0bdc12f05d104c60e181c5012a04c20b9c1410bb5009e28e80270b3a0e1430c859e804f14742ce81730ade009c1c780e882e7125c005851c82ab04bc0aa415b8b5e07b40db81b5037105662d781ed0a55055e15080b1026e16ea0a3c0a70071036608a802c8197032c28683850ad5032e2b68147019603642b540cb85ca032a072c1630202109a06cc38f0a19032e0658343068a039406c8426828f15ac2b4838d0a19051608781d281cb0b1432d40cb8ad20d641ad823b0586032a071c335021e0db2070c1630202024a065c163084d00b604180ca800700b4001405d805a017206ec02d04dd035e016856081a300b428f4013805a004a067c02d07bd024e33a806c808b11fc00584bc807b10cc057402d8aae00b42ad83850a1100c6086810b02d500be0b6804502d500b62ab8509019e024c06e8553005a038433a855f066a043c290402d8a12033c049802d021e0dec2af402d81a2024c2ed80cf01ba154c068816b025e14ec01e832702b605640ab8031005e00b42a381f101ad034628480cf0126050406840e1819e04040c240dd871a142206cc10106b9033e284838f0aad024e2ab80e30a96033c049850881af038423640938aae034404980d681a703a4069816a81af03a40b5837b071a157c1f985530b9e034e09782e702e60c4c1b44093807a056c0ac8157006200bc01681dd012a14ec15080d90866024c05840cf8aae033c0c3855e819f155c08a803d0a960cb40bf817d01ae)) (q (ReplayFast.packedGroup 6 0x952005c003071e000c2eb8003072202c4080802b01950016001800f0016004c1c580048027002c1c780028017003c00185190722002a007c003001e0e3c007800300230e0c28d400f8006175c28c400d86b21574237400b87e60d6c1ac8023053202c2004c083002100161f9851706b601641ac4003800a006c0018009071a02c2001c003001a13aa001c0050036007401f800b001a00cc00c80f50142195c00180130af201940f4832b0cae151409e807500de10cc21f807707f60f7400b80ab001e044407e80d901aa019c041400f802a003a00cc00b000a003400d804b071a02c400f8545012a006409781c7017a0294174401f807e0014005801b001a012c0b9838d016215e403784170c1e018a006c00d0035007600d8005070a125200dc0050052124a009c013025e001a009c12f012a00740a9400f8116020c03d809d0c1e11a2005c0050196002c02f83850016124a006c3850009001e03d82ee800b00141f98181001d0016003800f09aa120c01f851b0172145c001801b012a04bc002816702d6034c03f80450019001608581610009001e007804b0c32003c02584d5090600fc009851702e6001c00dc50f00ca14640f4832b0a0e04f403a806f08660fec00d80d501fa046409b8080803708fc02481d1026e00ba009c0b90a35003e065801b001202c4009800e803700fc25e84830a32135419580cb0062141c0fa851b057e003c02a805307020ff421a8517015e04bc14d808301d60224010809d02a205d40364013807e120c02a85190546135419580af086a16bc25e82bd03ea07b40de812d025610fc1d0806108660fec00483f30062141c18e80130a1e01940cf82e307d601ac11f8093042a026c1538357003e05ba009c3f309aa02b4021813f005a037c06180130cba036c0b64013808602b402a851903ea0cac15180af087e0e8403084350b5e10cc20d831d08b20854074804f0342016c153808501ba027c1688012801f015c01f84bd0906146426a832b019600c4283851b006a143c05c8517025e006c01e817d001e029c05482ee807b03840718005800a01b405e82e880371464195823f05c60fec00d803c806b1464021813f0702145c097816b01c2053a018c51900e6146c1f9803500aa0132017c08300f60274307806c8037146414d806900f6006c2834019812a02fc00c811b0216071a00fc0f90591000e0218003035205040188079003e02ec0b0809102da00bc03f4079816e02f4016406f863a021a02dc43f086a0e842d7806b0376016c2f4405f818a125202bc3f3009b03941ad4045814a055201fc513008a162a002c005058d005e00b84ff01fe146a008c07b01b100160048011000a19d428d4005800a0dcc008c0f30036004400280450a25004600281770022108c03d805701e10046004801102ee00cc002831b009a01e402f80f3005a14fc1948339086a085415c803f0b7201ba03cc1050a79017e05d80b708bd0136004800500220c6c02681f10195013600282b9042a013419c843500be049c065405f83da03b2026c2fb05fa032c093808e807f0c6c2a2858d0ada0a940f8812702b210d419c82fb05fa023a016c043015a009a008c033000a0024008858d070a144a008c00902ee0b2c15682b1002200b40788079007e143a016c04b001205dc16582b1055a00b407880050652072407d8009042a108c08182b900de10d2016c005057200240164011801205dc16582ad0562001415c8011005b15140788079007e15e40f2802c807f010c056815a80230e14002c17700120b942cd853108e601f426780ef054e0ac415682af0b160c8406b851909d204342a1803f004e08fc02185770662017c0258319033a03c414e826d0926028400881e700ca075427981cd016602d4122804d0009017e080856a807f04342a1817700fa03bc15880d7020e13a4004859b099e146407b858b05660a9c23982b9042a020c056829d04da15dc07380fd019203440638039026600fc2b58127033e077c047403f826e09b414e8321042a012c02f81dd0926028401f405f826e09b414e83210182026c24981e7007f075408c80b3076a1044222805f04f200fc1aa410789fa041c086c12f00fa05dc1cb80ee820f0ae410a80090b3601f42c58321099e146407b833f06aa112c20a80d702ee03bc15682b10a8609ec078407d82d201f2082c1050ab2124a082c39b03e2121a081c31b08560ce2080c49300161462079c2ad00f903c6041802702420bba03ec00902ee0b2a02bc083062a02ec05b805700f9025e0a5814d031d024604b809081db0ae413e40b987021462001c1a9028202b40218003017103ae28c838106e6145c03d817a817f05842e540898112173409a8089039e143a043c2cf00f609b404340a9817e00e2052c12f02d601241cb811a80ff01fc054400f814a003a053c0a7001d0396076800e81c7040c00740e182ca003a013c369004d037e1b6802681b30dac01340d586de009a069c11f004d0216042802681a3041401340c9820e009a063c365004d02fe16e8026817b0b5c013407b80f6009a041c083004d02ee1a58026816f0d2401340ad866a009a055c34d004d000e0fe85bc800300040014093822e062201ac1f10069023e1928412802b031c00a4087865a055a029c32300a5018e0d6813080530df4014405d8a36) (q (ReplayFast.packedGroup 3 0x40028011016201ec04183f30012009c04c800705d6183c0b8846f006e082c32e8108800b002c01f80050002141c00185190706146c241818701960fcc006400180161464001838b00161464001848300020044058807b01060fcc0048047004e03f404c823f00720bbc17580d1007611bc26a84ef011a025c066850f0a52032a000c00b0a32000c008800b07e6000400680ca8003002c01f80050286120c00180550432116428c81f7064e0a6c051831d0a060ce423381bf09aa10cc21f8435087a10ec095812d08360e842d7840d00e2018402881bb042e0c2c0078393019e02cc000400f874a101c01282430082) (ReplayFast.packedGroup 1 0x600141bb8000800b000406b8373000a000433a805c800b00041bc800381ae0006001800b0a320e2c001800b0a32)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2217803 : (runProg 5 (evenMask 217) (s2217803,get4 s2217803 0) p2217803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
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
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h64 h82 h84 h90 h92
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u84 (R u82 Z998 82) 84) 92)
  have u88 := (R u92 (R u84 (R u82 Z1007 82) 84) 92)
  have u68 := (R u92 (R u84 (R u82 Z1010 82) 84) 92)
  have u116 := (R u92 (R u84 (R u82 Z1011 82) 84) 92)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u82 Z1316 82) 90) 92)
  have u94 := (R u92 (R u90 (R u82 Z1325 82) 90) 92)
  have u74 := (R u92 (R u90 (R u82 Z1328 82) 90) 92)
  have u122 := (R u92 (R u90 (R u82 Z1329 82) 90) 92)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2217803 := ⟨⟨⟨⟨⟨(R u1 Z10 1),Z2260,Z3722,(R u1 Z10 1)⟩,⟨Z675,(R Z2566 u18 18),(R (R Z3943 u76 76) u91 91),Z675⟩,⟨Z1558,(R u57 Z2923 57),Z4064,Z1558⟩,⟨(R u37 (R u7 Z1974 7) 37),(R u64 Z3275 64),(R Z4150 u124 124),(R u37 (R u7 Z1974 7) 37)⟩⟩,⟨⟨Z159,Z2358,Z3791,Z159⟩,⟨Z770,Z2655,Z3967,Z770⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u57 Z2951 57),Z4083,(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2070 57),Z3339,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨(R u7 Z341 7),Z2395,Z3866,(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),Z2772,(R Z4005 u86 86),(R u71 Z1171 71)⟩,⟨Z1817,(R u121 Z3132 121),(R Z4108 u114 114),Z1817⟩,⟨(R Z2164 u122 122),Z3454,(R Z2164 u122 122),(R Z2164 u122 122)⟩⟩,⟨⟨Z499,(R Z2482 u128 128),Z3919,Z499⟩,⟨Z1447,Z2850,(R Z4043 u91 91),Z1447⟩,⟨(R u101 Z1891 101),Z3252,Z4131,(R u101 Z1891 101)⟩,⟨Z2226,Z3644,Z2226,Z2226⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 Z2291 37),Z3754,(R u65 Z32 65)⟩,⟨(R (R Z704 u74 74) u94 94),Z2604,(R Z3949 u76 76),(R (R Z704 u74 74) u94 94)⟩,⟨(R (R Z1600 u91 91) u96 96),(R u57 Z2927 57),(R Z4068 u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R u64 Z3280 64),(R Z4154 u114 114),(R u101 (R u71 Z2000 71) 101)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z2366,Z3824,(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨(R (R Z805 u76 76) u96 96),(R u37 Z2716 37),Z3972,(R (R Z805 u76 76) u96 96)⟩,⟨Z1728,(R u57 Z3002 57),Z4090,Z1728⟩,⟨(R u121 Z2093 121),Z3382,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨(R u65 Z424 65),Z2414,Z3875,(R u65 Z424 65)⟩,⟨Z1197,(R (R Z2802 u86 86) u114 114),(R Z4010 u86 86),Z1197⟩,⟨Z1843,(R u121 Z3142 121),Z4115,Z1843⟩,⟨Z2170,Z3545,Z2170,Z2170⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z2487 u128 128),Z3924,(R (R Z544 u76 76) u91 91)⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R Z2906 u116 116) u128 128),(R (R Z4047 u91 91) u124 124),(R (R Z1496 u89 89) u94 94)⟩,⟨(R u101 Z1901 101),(R Z3258 u128 128),Z4136,(R u101 Z1901 101)⟩,⟨Z2233,Z3663,Z2233,Z2233⟩⟩⟩,⟨⟨⟨(R Z61 u18 18),(R u101 Z2317 101),Z3775,(R Z61 u18 18)⟩,⟨(R u71 Z742 71),Z2620,(R Z3956 u76 76),(R u71 Z742 71)⟩,⟨(R Z1627 u28 28),(R u121 Z2936 121),(R Z4072 u96 96),(R Z1627 u28 28)⟩,⟨Z2054,(R u64 Z3284 64),(R Z4159 u124 124),Z2054⟩⟩,⟨⟨(R u7 Z316 7),Z2370,Z3854,(R u7 Z316 7)⟩,⟨(R Z833 u18 18),(R u101 Z2734 101),Z3976,(R Z833 u18 18)⟩,⟨(R (R Z1761 u66 66) u114 114),(R u57 Z3015 57),(R Z4097 u124 124),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u121 Z2106 121),Z3388,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨Z447,Z2430,Z3898,Z447⟩,⟨(R u57 Z1251 57),Z2813,(R Z4015 u86 86),(R u57 Z1251 57)⟩,⟨(R (R Z1867 u68 68) u116 116),(R u121 Z3150 121),(R Z4121 u114 114),(R (R Z1867 u68 68) u116 116)⟩,⟨Z2195,Z3578,Z2195,Z2195⟩⟩,⟨⟨(R Z572 u28 28),(R u57 Z2497 57),Z3932,(R Z572 u28 28)⟩,⟨Z1504,(R (R (R Z2911 u88 88) u116 116) u128 128),Z4052,Z1504⟩,⟨(R u101 Z1934 101),(R Z3262 u128 128),Z4140,(R u101 Z1934 101)⟩,⟨Z2237,Z3707,Z2237,Z2237⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2342,Z3783,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z751 71),(R (R Z2645 u83 83) u116 116),(R Z3961 u86 86),(R u71 Z751 71)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R u121 (R Z2945 u89 89) 121) u122 122),(R (R Z4076 u96 96) u124 124),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2059,Z3323,Z4164,Z2059⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2375,Z3861,(R u71 (R Z333 u69 69) 71)⟩,⟨Z1032,Z2753,(R (R Z4000 u86 86) u91 91),Z1032⟩,⟨Z1787,(R Z3076 u28 28),Z4102,Z1787⟩,⟨Z2139,Z3434,Z2139,Z2139⟩⟩,⟨⟨(R Z465 u26 26),Z2463,(R Z3909 u96 96),(R Z465 u26 26)⟩,⟨(R Z1363 u28 28),Z2837,(R Z4039 u91 91),(R Z1363 u28 28)⟩,⟨(R u37 Z1879 37),(R (R (R Z3206 u94 94) u122 122) u128 128),(R Z4127 u124 124),(R u37 Z1879 37)⟩,⟨Z2221,Z3615,Z2221,Z2221⟩⟩,⟨⟨Z628,Z2562,Z3936,Z628⟩,⟨Z1516,(R u57 Z2918 57),Z4060,Z1516⟩,⟨(R u101 Z1940 101),(R u64 Z3270 64),Z4145,(R u101 Z1940 101)⟩,⟨Z2243,Z3715,Z2243,Z2243⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2273 u76 76) u124 124),Z3724,(R u1 Z15 1)⟩,⟨Z678,(R Z2567 u18 18),(R (R Z3945 u76 76) u96 96),Z678⟩,⟨Z1559,(R u57 Z2924 57),(R Z4065 u96 96),Z1559⟩,⟨(R u101 (R u71 Z1988 71) 101),(R u64 Z3276 64),Z4151,(R u101 (R u71 Z1988 71) 101)⟩⟩,⟨⟨(R Z162 u20 20),Z2359,Z3818,(R Z162 u20 20)⟩,⟨Z771,Z2658,Z3968,Z771⟩,⟨Z1712,(R u57 Z2952 57),Z4086,Z1712⟩,⟨(R u57 Z2074 57),Z3351,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨(R u71 Z362 71),Z2406,Z3868,(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z2781,(R Z4007 u86 86),(R u71 Z1175 71)⟩,⟨Z1818,(R u121 Z3136 121),(R Z4111 u124 124),Z1818⟩,⟨(R (R Z2166 u74 74) u122 122),Z3458,(R (R Z2166 u74 74) u122 122),(R (R Z2166 u74 74) u122 122)⟩⟩,⟨⟨Z500,(R Z2484 u128 128),Z3920,Z500⟩,⟨Z1469,Z2855,(R (R Z4044 u91 91) u114 114),Z1469⟩,⟨(R u101 Z1892 101),Z3255,Z4132,(R u101 Z1892 101)⟩,⟨Z2227,Z3652,Z2227,Z2227⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R u101 Z2304 101),Z3756,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u7 Z720 7),Z2615,(R Z3952 u76 76),(R u7 Z720 7)⟩,⟨(R u64 Z1610 64),(R u57 Z2928 57),(R Z4069 u96 96),(R u64 Z1610 64)⟩,⟨Z2035,(R u64 Z3281 64),(R (R Z4155 u114 114) u124 124),Z2035⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z2367,Z3830,(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨(R (R Z807 u76 76) u96 96),(R u37 Z2719 37),Z3973,(R (R Z807 u76 76) u96 96)⟩,⟨Z1729,(R u57 Z3003 57),(R Z4091 u114 114),Z1729⟩,⟨(R u121 Z2096 121),Z3384,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z2418,Z3876,(R (R Z436 u74 74) u89 89)⟩,⟨(R Z1205 u20 20),(R (R Z2804 u86 86) u114 114),(R (R Z4011 u86 86) u114 114),(R Z1205 u20 20)⟩,⟨Z1845,(R u121 Z3143 121),Z4116,Z1845⟩,⟨Z2191,Z3572,Z2191,Z2191⟩⟩,⟨⟨(R Z569 u28 28),Z2488,Z3926,(R Z569 u28 28)⟩,⟨(R (R Z1498 u89 89) u94 94),(R (R (R Z2907 u88 88) u116 116) u128 128),(R Z4048 u91 91),(R (R Z1498 u89 89) u94 94)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z3259 u128 128),(R Z4137 u124 124),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2234,Z3665,Z2234,Z2234⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2325,Z3776,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z745 71),(R Z2641 u116 116),(R (R Z3957 u76 76) u124 124),(R u71 Z745 71)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u121 Z2937 121),(R (R Z4073 u96 96) u114 114),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2055,Z3319,Z4160,Z2055⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2371,Z3858,(R u7 (R Z317 u5 5) 7)⟩,⟨Z932,(R u101 Z2736 101),(R Z3977 u124 124),Z932⟩,⟨(R (R Z1763 u66 66) u114 114),(R u121 Z3036 121),(R Z4098 u124 124),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2117,Z3417,Z2117,Z2117⟩⟩,⟨⟨Z451,Z2435,(R Z3902 u86 86),Z451⟩,⟨Z1352,Z2830,(R Z4016 u86 86),Z1352⟩,⟨(R (R Z1869 u68 68) u116 116),Z3158,Z4124,(R (R Z1869 u68 68) u116 116)⟩,⟨Z2217,Z3579,Z2217,Z2217⟩⟩,⟨⟨Z599,(R u57 Z2499 57),(R Z3933 u124 124),Z599⟩,⟨Z1508,(R u57 Z2915 57),Z4055,Z1508⟩,⟨(R u101 Z1936 101),(R u64 Z3265 64),Z4142,(R u101 Z1936 101)⟩,⟨Z2238,Z3708,Z2238,Z2238⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2348,Z3784,(R u71 (R u65 Z125 65) 71)⟩,⟨Z758,Z2649,(R Z3963 u91 91),Z758⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u57 Z2947 57),(R Z4077 u96 96),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2060,Z3324,(R Z4165 u124 124),Z2060⟩⟩,⟨⟨Z334,Z2376,Z3862,Z334⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2760,(R Z4001 u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨Z1799,Z3105,Z4103,Z1799⟩,⟨Z2140,Z3437,Z2140,Z2140⟩⟩,⟨⟨Z493,Z2472,(R Z3910 u96 96),Z493⟩,⟨(R Z1364 u28 28),Z2839,(R Z4040 u91 91),(R Z1364 u28 28)⟩,⟨(R u37 Z1880 37),(R (R (R Z3207 u94 94) u122 122) u128 128),Z4128,(R u37 Z1880 37)⟩,⟨Z2222,Z3616,Z2222,Z2222⟩⟩,⟨⟨Z631,(R Z2563 u18 18),Z3938,Z631⟩,⟨Z1520,(R u57 Z2920 57),Z4061,Z1520⟩,⟨(R u37 (R u7 Z1962 7) 37),(R u64 Z3271 64),(R Z4147 u114 114),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2250,Z3716,Z2250,Z2250⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 Z2278 37),Z3746,(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z701 u74 74) u94 94),Z2594,(R Z3947 u76 76),(R (R Z701 u74 74) u94 94)⟩,⟨Z1594,(R u57 Z2925 57),(R Z4066 u96 96),Z1594⟩,⟨(R u101 (R u71 Z1997 71) 101),(R u64 Z3277 64),Z4152,(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨(R Z164 u20 20),Z2361,Z3820,(R Z164 u20 20)⟩,⟨Z788,Z2661,Z3970,Z788⟩,⟨Z1724,(R u57 Z2954 57),Z4087,Z1724⟩,⟨(R u57 Z2076 57),Z3352,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨(R u71 Z369 71),Z2408,Z3873,(R u71 Z369 71)⟩,⟨Z1184,Z2793,(R Z4008 u86 86),Z1184⟩,⟨Z1828,(R u121 Z3137 121),Z4112,Z1828⟩,⟨(R (R Z2168 u74 74) u122 122),Z3483,(R (R Z2168 u74 74) u122 122),(R (R Z2168 u74 74) u122 122)⟩⟩,⟨⟨Z503,(R Z2485 u128 128),Z3922,Z503⟩,⟨Z1470,Z2859,(R Z4045 u91 91),Z1470⟩,⟨(R u101 Z1898 101),Z3256,Z4133,(R u101 Z1898 101)⟩,⟨Z2231,Z3653,Z2231,Z2231⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u101 Z2310 101),Z3762,(R u1 Z36 1)⟩,⟨(R u71 Z739 71),Z2616,(R Z3953 u76 76),(R u71 Z739 71)⟩,⟨(R u64 Z1616 64),(R u57 Z2929 57),(R Z4070 u96 96),(R u64 Z1616 64)⟩,⟨Z2048,(R u64 Z3282 64),(R Z4156 u114 114),Z2048⟩⟩,⟨⟨(R u7 Z306 7),Z2368,Z3840,(R u7 Z306 7)⟩,⟨(R (R Z810 u76 76) u96 96),(R u101 Z2729 101),(R Z3974 u114 114),(R (R Z810 u76 76) u96 96)⟩,⟨Z1732,(R u57 Z3013 57),(R Z4092 u114 114),Z1732⟩,⟨(R u121 Z2100 121),Z3385,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩,⟨⟨Z441,Z2420,Z3881,Z441⟩,⟨(R u57 Z1248 57),(R (R Z2805 u86 86) u114 114),(R Z4013 u86 86),(R u57 Z1248 57)⟩,⟨Z1849,(R u121 Z3144 121),Z4118,Z1849⟩,⟨Z2193,Z3574,Z2193,Z2193⟩⟩,⟨⟨(R Z570 u28 28),(R u57 Z2490 57),(R Z3927 u114 114),(R Z570 u28 28)⟩,⟨Z1502,(R (R Z2909 u88 88) u128 128),(R Z4049 u91 91),Z1502⟩,⟨(R u37 Z1910 37),(R Z3260 u128 128),Z4138,(R u37 Z1910 37)⟩,⟨Z2235,Z3666,Z2235,Z2235⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2329,Z3778,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z748 71),(R (R Z2642 u83 83) u116 116),(R Z3958 u76 76),(R u71 Z748 71)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u121 Z2939 121),(R Z4074 u96 96),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2056,Z3321,(R Z4162 u124 124),Z2056⟩⟩,⟨⟨(R u71 Z320 71),Z2372,Z3859,(R u71 Z320 71)⟩,⟨Z935,(R u101 Z2742 101),Z3978,Z935⟩,⟨Z1765,(R u121 Z3037 121),Z4099,Z1765⟩,⟨Z2126,Z3432,Z2126,Z2126⟩⟩,⟨⟨Z453,Z2457,(R Z3906 u91 91),Z453⟩,⟨Z1355,Z2833,(R (R Z4035 u91 91) u96 96),Z1355⟩,⟨(R (R Z1870 u68 68) u116 116),Z3183,Z4125,(R (R Z1870 u68 68) u116 116)⟩,⟨Z2218,Z3591,Z2218,Z2218⟩⟩,⟨⟨Z602,(R u57 Z2503 57),(R Z3934 u124 124),Z602⟩,⟨Z1514,(R u57 Z2916 57),Z4057,Z1514⟩,⟨(R u101 Z1937 101),(R u64 Z3268 64),Z4143,(R u101 Z1937 101)⟩,⟨Z2239,Z3710,Z2239,Z2239⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2351,Z3786,(R u71 (R u65 Z127 65) 71)⟩,⟨Z759,Z2650,Z3964,Z759⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u57 Z2948 57),(R Z4078 u96 96),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2064,Z3325,(R Z4166 u124 124),Z2064⟩⟩,⟨⟨(R u7 Z335 7),Z2377,Z3863,(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z2766,(R (R Z4002 u86 86) u96 96),(R u7 Z1135 7)⟩,⟨Z1813,(R u57 Z3111 57),Z4105,Z1813⟩,⟨Z2141,Z3439,Z2141,Z2141⟩⟩,⟨⟨Z496,Z2474,Z3914,Z496⟩,⟨(R Z1365 u28 28),Z2841,(R Z4041 u91 91),(R Z1365 u28 28)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4129,(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2223,Z3619,Z2223,Z2223⟩⟩,⟨⟨Z635,(R Z2564 u18 18),(R Z3939 u76 76),Z635⟩,⟨Z1553,(R u57 Z2921 57),(R Z4062 u124 124),Z1553⟩,⟨(R u37 (R u7 Z1971 7) 37),(R u64 Z3273 64),Z4148,(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2251,Z3718,Z2251,Z2251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u37 Z2285 37),Z3752,(R u65 Z25 65)⟩,⟨(R (R Z703 u74 74) u94 94),Z2597,(R Z3948 u76 76),(R (R Z703 u74 74) u94 94)⟩,⟨Z1595,(R u57 Z2926 57),(R Z4067 u96 96),Z1595⟩,⟨(R u101 (R u71 Z1999 71) 101),(R u64 Z3279 64),(R Z4153 u114 114),(R u101 (R u71 Z1999 71) 101)⟩⟩,⟨⟨Z264,Z2365,Z3823,Z264⟩,⟨Z799,Z2700,Z3971,Z799⟩,⟨Z1726,(R u57 Z3001 57),Z4088,Z1726⟩,⟨(R u57 Z2080 57),Z3353,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),Z2411,Z3874,(R (R Z386 u68 68) u88 88)⟩,⟨Z1196,(R (R Z2801 u86 86) u114 114),(R Z4009 u86 86),Z1196⟩,⟨Z1839,(R u121 Z3138 121),Z4114,Z1839⟩,⟨(R (R Z2169 u74 74) u122 122),Z3500,(R (R Z2169 u74 74) u122 122),(R (R Z2169 u74 74) u122 122)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z2486 u128 128),Z3923,(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1495 u89 89) u94 94),Z2888,(R Z4046 u91 91),(R (R Z1495 u89 89) u94 94)⟩,⟨(R u101 Z1899 101),Z3257,Z4135,(R u101 Z1899 101)⟩,⟨Z2232,Z3658,Z2232,Z2232⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 Z2311 101),Z3763,(R u1 Z37 1)⟩,⟨(R u71 Z740 71),Z2618,(R Z3955 u76 76),(R u71 Z740 71)⟩,⟨(R u64 Z1622 64),(R u121 Z2935 121),(R Z4071 u96 96),(R u64 Z1622 64)⟩,⟨Z2051,(R u64 Z3283 64),Z4158,Z2051⟩⟩,⟨⟨(R u7 Z315 7),Z2369,Z3841,(R u7 Z315 7)⟩,⟨(R u1 Z830 1),(R u101 Z2732 101),Z3975,(R u1 Z830 1)⟩,⟨Z1749,(R u57 Z3014 57),Z4096,Z1749⟩,⟨(R u121 Z2102 121),Z3386,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨Z444,Z2427,(R Z3896 u76 76),Z444⟩,⟨(R u57 Z1250 57),Z2806,(R (R Z4014 u86 86) u124 124),(R u57 Z1250 57)⟩,⟨(R Z1865 u116 116),(R u121 Z3149 121),(R Z4120 u114 114),(R Z1865 u116 116)⟩,⟨Z2194,Z3577,Z2194,Z2194⟩⟩,⟨⟨(R Z571 u28 28),(R u57 Z2493 57),(R Z3928 u114 114),(R Z571 u28 28)⟩,⟨Z1503,(R (R (R Z2910 u88 88) u116 116) u128 128),(R Z4050 u96 96),Z1503⟩,⟨(R u101 Z1933 101),(R Z3261 u128 128),Z4139,(R u101 Z1933 101)⟩,⟨Z2236,Z3689,Z2236,Z2236⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2330,Z3780,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z749 71),(R (R Z2643 u83 83) u116 116),(R Z3959 u76 76),(R u71 Z749 71)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u121 Z2940 121),(R Z4075 u96 96),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2057,Z3322,Z4163,Z2057⟩⟩,⟨⟨(R u71 Z321 71),Z2374,Z3860,(R u71 Z321 71)⟩,⟨(R Z940 u20 20),Z2748,Z3979,(R Z940 u20 20)⟩,⟨Z1773,(R u121 Z3039 121),Z4100,Z1773⟩,⟨Z2138,Z3433,Z2138,Z2138⟩⟩,⟨⟨Z455,Z2462,Z3908,Z455⟩,⟨(R Z1362 u28 28),Z2834,(R Z4037 u91 91),(R Z1362 u28 28)⟩,⟨(R u37 Z1873 37),(R (R Z3205 u122 122) u128 128),(R Z4126 u124 124),(R u37 Z1873 37)⟩,⟨Z2219,Z3614,Z2219,Z2219⟩⟩,⟨⟨Z605,(R u121 Z2525 121),Z3935,Z605⟩,⟨Z1515,(R u57 Z2917 57),Z4058,Z1515⟩,⟨(R u101 Z1939 101),(R u64 Z3269 64),(R Z4144 u124 124),(R u101 Z1939 101)⟩,⟨Z2242,Z3712,Z2242,Z2242⟩⟩⟩,⟨⟨⟨Z156,Z2356,Z3789,Z156⟩,⟨Z769,Z2652,(R Z3965 u96 96),Z769⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u57 Z2949 57),Z4080,(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2067 57),Z3338,Z4167,(R u57 Z2067 57)⟩⟩,⟨⟨(R u7 Z340 7),Z2382,Z3864,(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),Z2771,(R Z4004 u86 86),(R u71 Z1169 71)⟩,⟨Z1814,(R u57 Z3112 57),Z4106,Z1814⟩,⟨Z2143,Z3452,Z2143,Z2143⟩⟩,⟨⟨Z497,Z2479,Z3916,Z497⟩,⟨(R Z1366 u28 28),Z2843,(R Z4042 u91 91),(R Z1366 u28 28)⟩,⟨(R u101 Z1890 101),Z3211,Z4130,(R u101 Z1890 101)⟩,⟨Z2225,Z3620,Z2225,Z2225⟩⟩,⟨⟨Z652,(R Z2565 u18 18),(R (R Z3941 u76 76) u86 86),Z652⟩,⟨Z1554,(R u57 Z2922 57),Z4063,Z1554⟩,⟨(R u37 (R u7 Z1973 7) 37),(R u64 Z3274 64),Z4149,(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2254,Z3721,Z2254,Z2254⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2217803 ok2217803)
