import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s2262228 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3490133) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 1015892) (lf 6644129827) (lf 6644129827)) (lf 140200686117051) (lf 131407277777063)) (node (node (lf 9887797121270329483268) (lf 3383707) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128104447385737) (lf 99135754527523827993837576) (lf 61030076833839)) (node (node (lf 702645114753925252) (lf 109961632350236) (lf 702645114753925252) (lf 702645114753925252)) (lf 8781505959783715651750) (lf 5839151123) (lf 8389500989)) (node (node (lf 51131384569877) (lf 117660227125306) (lf 51131384569877) (lf 51131384569877)) (lf 4362543159) (lf 53332555767885) (lf 3178785))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 11342749859) (lf 17046683748) (lf 11342749859) (lf 11342749859)) (lf 9371810785588483047582) (lf 7584161893)) (node (node (lf 1187975) (lf 12886007872) (lf 1187975) (lf 1187975)) (lf 129205167055019) (lf 1925325) (lf 62129856946257)) (node (node (lf 118209782161559) (lf 109962437656616) (lf 118209782161559) (lf 118209782161559)) (lf 97318390276241) (lf 122610110881943) (lf 1040481)) (node (node (lf 8117288054694580748428) (lf 126456722931776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115288604825) (lf 105785658223678075989245982) (lf 3162411))) (node (node (node (lf 319495) (lf 3309933) (lf 319495) (lf 319495)) (lf 88859811084653856798556166) (lf 869299194305052832) (lf 7315742763)) (node (node (lf 11879456909) (lf 15436144742) (lf 11879456909) (lf 11879456909)) (lf 103915460059301) (lf 13758931085) (lf 1085497268139327664)) (node (node (lf 84628054252200188107194376) (lf 109962706092076) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3959840787) (lf 53332287332425) (lf 3285391)) (node (node (lf 10671579287) (lf 15436636262) (lf 10671579287) (lf 10671579287)) (lf 35738222026797) (lf 123710025179345) (lf 3244349))) (node (node (node (lf 79791760533807327459983364) (lf 3375481) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 22542605918217) (lf 55531042021381) (lf 62129722662957)) (node (node (lf 84672462880915) (lf 10201194520) (lf 84672462880915) (lf 84672462880915)) (lf 4228259887) (lf 101553901350691461298487312) (lf 8523800631)) (node (node (lf 32437673631771) (lf 13893025846) (lf 32437673631771) (lf 32437673631771)) (lf 93696104730989123407855654) (lf 123159866572952) (lf 3244303)) (node (node (lf 123705863954589) (lf 688207) (lf 123705863954589) (lf 123705863954589)) (lf 103916399599773) (lf 6913024035) (lf 3490121)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 126458199326806) (lf 11476983971) (lf 11476983971)) (lf 140200686117039) (lf 127558852591782)) (node (node (lf 112710479126669) (lf 10200743943) (lf 112710479126669) (lf 112710479126669)) (lf 8560118009301034123400) (lf 128107668971721) (lf 140203907735787)) (node (node (lf 30238650343447) (lf 123155772080156) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605737) (lf 12544200349672429731908) (lf 8523735135)) (node (node (lf 88521223397525) (lf 131953878499386) (lf 88521223397525) (lf 88521223397525)) (lf 4362543145) (lf 68725718556749) (lf 3522851))) (node (node (node (lf 10000343173) (lf 3424613) (lf 10000343173) (lf 10000343173)) (node (lf 11611185285) (lf 16107143280) (lf 11611185285) (lf 11611185285)) (lf 4362543153) (lf 57731139051561)) (node (node (lf 1433735) (lf 13422878792) (lf 1433735) (lf 1433735)) (lf 1417261) (lf 1053962173398220994) (lf 132507192107217)) (node (node (lf 6715326495144419672198) (lf 117659019165736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 132503030833297) (lf 122060287959190) (lf 1024097)) (node (node (lf 8117414157133615890572) (lf 13422362691) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 94905178124558541550665770) (lf 140202833862871) (lf 3211569))) (node (node (node (lf 1368199) (lf 3260783) (lf 1368199) (lf 1368199)) (lf 100617059377319) (lf 581699) (lf 109412288176133265261609002)) (node (node (lf 14026940553) (lf 1106044) (lf 14026940553) (lf 14026940553)) (lf 130304812884133) (lf 8707854109071898083468) (lf 1007715)) (node (node (lf 119307280507017) (lf 123156845821996) (lf 119307280507017) (lf 119307280507017)) (lf 1515669) (lf 48933972287513) (lf 3416479)) (node (node (lf 14966579351) (lf 1597564) (lf 14966579351) (lf 14966579351)) (lf 68723570860077) (lf 123709890961569) (lf 3440961))) (node (node (node (lf 92919001325701) (lf 3473785) (lf 92919001325701) (lf 92919001325701)) (lf 89464347826477860678582308) (lf 56630687899719) (lf 59930162339885)) (node (node (lf 46731190509587) (lf 10201366552) (lf 46731190509587) (lf 46731190509587)) (lf 7449468967) (lf 123709085556881) (lf 729145)) (node (node (lf 10404368998033204142098) (lf 12214632502) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 93696104730988573316399126) (lf 6376087635) (lf 3358995)) (node (node (lf 106113677893785) (lf 819279) (lf 106113677893785) (lf 106113677893785)) (lf 12684992669) (lf 13134568226422340206660) (lf 3260747)))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 15033204832) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866551) (lf 7047274597)) (node (node (lf 918820095555379332) (lf 11274616839) (lf 918820095555379332) (lf 918820095555379332)) (lf 58827026571307) (lf 8560226109437932765320) (lf 140203907735727)) (node (node (lf 47832447049751) (lf 10469998620) (lf 47832447049751) (lf 47832447049751)) (lf 91882494649641645491191824) (lf 12544200349672429617172) (lf 17114710238)) (node (node (lf 121506572230797) (lf 13087801408) (lf 121506572230797) (lf 121506572230797)) (lf 12416639145) (lf 105181121531399715726917660) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3359079) (lf 11074117765) (lf 11074117765)) (lf 56627600613411) (lf 106115691421857) (lf 132506789404873)) (node (node (lf 1187857) (lf 1106004) (lf 1187857) (lf 1187857)) (lf 59926403915789) (lf 7315497029) (lf 132507191877809)) (node (node (lf 1253401) (lf 131952670539816) (lf 1253401) (lf 1253401)) (lf 132504104607889) (lf 48934106603593) (lf 925761)) (node (node (lf 6375596059) (lf 1597524) (lf 6375596059) (lf 6375596059)) (lf 94905178124557991190806554) (lf 140202699612319) (lf 3424567))) (node (node (node (lf 22541666164741) (lf 3457393) (lf 22541666164741) (lf 22541666164741)) (lf 127005338427555) (lf 1630403) (lf 130857723322538)) (node (node (lf 7674638256168252833928) (lf 92369177608216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488486564) (lf 909391) (lf 811059)) (node (node (lf 119307817394313) (lf 11543740460) (lf 119307817394313) (lf 119307817394313)) (lf 1351829) (lf 6510288921) (lf 3547567)) (node (node (lf 18144022470681) (lf 13422461000) (lf 18144022470681) (lf 18144022470681)) (lf 68723839311901) (lf 1013431976714764448) (lf 3227973))) (node (node (node (lf 110512261177481) (lf 3219847) (lf 110512261177481) (lf 110512261177481)) (lf 89464347826477860678565896) (lf 127008023060679) (lf 132507057873069)) (node (node (lf 46731190509573) (lf 139648178307096) (lf 46731190509573) (lf 46731190509573)) (lf 12819243183) (lf 132505178546321) (lf 8389615707)) (node (node (lf 981871590655615122) (lf 139650191573046) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954168998) (lf 14832853147) (lf 3277079)) (node (node (lf 123708011454621) (lf 1695868) (lf 123708011454621) (lf 123708011454621)) (lf 34638576148511) (lf 13134568226422339960868) (lf 3178833)))) (node (node (node (node (lf 873787397950718084) (lf 3211615) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528088969221) (lf 139653010145376) (lf 55528088969221) (lf 55528088969221)) (lf 140200551833759) (lf 62129454243913)) (node (node (lf 647185) (lf 12214919222) (lf 647185) (lf 647185)) (lf 96218878664867) (lf 745551) (lf 8855513644349823500462)) (node (node (lf 100615582834835) (lf 102265856147496) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783081) (lf 103367511432038939215151126) (lf 140203706269886)) (node (node (lf 121506572181645) (lf 12885590080) (lf 121506572181645) (lf 121506572181645)) (lf 101717107875993) (lf 121510666272924) (lf 3424553))) (node (node (node (lf 13221798021) (lf 3539303) (lf 13221798021) (lf 13221798021)) (lf 56628003266595) (lf 106115557105825) (lf 131957033582792)) (node (node (lf 5436088337) (lf 15033491552) (lf 5436088337) (lf 5436088337)) (lf 90673421238057828838834188) (lf 15906513101) (lf 1085498367919587536)) (node (node (lf 84628054144109948558278664) (lf 102266124582956) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3959873587) (lf 53332287348761) (lf 3195139)) (node (node (lf 10805829787) (lf 15033983072) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 106389051217826615441096736) (lf 3359035))) (node (node (node (lf 40133852274697) (lf 3424627) (lf 40133852274697) (lf 40133852274697)) (lf 8486285992611741450374) (lf 55531042054213) (lf 59930565189677)) (node (node (lf 82814444134824463330082835) (lf 105563317338136) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707709976289488437388) (lf 1958095) (lf 974951)) (node (node (lf 7969822186296669536392) (lf 12214362166) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638307680279) (lf 119311441666201) (lf 3326217)) (node (node (lf 53328528777241) (lf 126457259802696) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187757) (lf 6913040483) (lf 3342663))) (node (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (lf 97318121824393) (lf 1646665) (lf 130307833036972)) (node (node (lf 86321931657349) (lf 102265050841116) (lf 86321931657349) (lf 86321931657349)) (lf 16040452267) (lf 5839167571) (lf 8255135803)) (node (node (lf 15944730714125) (lf 109963645616186) (lf 15944730714125) (lf 15944730714125)) (lf 104465886920854) (lf 53332555817045) (lf 3490073)) (node (node (lf 123708011454609) (lf 15033172052) (lf 123708011454609) (lf 123708011454609)) (lf 96114251527134608856825886) (lf 108203214782563847118798918) (lf 3375445))))) (node (node (node (node (node (lf 286739) (lf 3539285) (lf 286739) (lf 286739)) (node (lf 87650737709102135901454371) (lf 17046683732) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691372719) (lf 130857454854342)) (node (node (lf 86321394720901) (lf 3408255) (lf 86321394720901) (lf 86321394720901)) (lf 6789194545579406164104) (lf 99135754527527676485877768) (lf 110621361578709332567638062)) (node (node (lf 1237015) (lf 13892812828) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 51132995625029) (lf 68726792364093)) (node (node (lf 85837127663781805736280084) (lf 123157785346106) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 31339772715033) (lf 68725987057749) (lf 3359011))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 11611185315) (lf 131956831289446) (lf 11611185315) (lf 11611185315)) (lf 9371806279240076607646) (lf 62129454227529)) (node (node (lf 1302673) (lf 1105987) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 1794243) (lf 7584211025)) (node (node (lf 100615985488019) (lf 11274936360) (lf 100615985488019) (lf 100615985488019)) (lf 132503030833321) (lf 122609976533143) (lf 1040449)) (node (node (lf 8117414157133615939732) (lf 131954281152576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 864792845495894168) (lf 123710025195735) (lf 3244331))) (node (node (node (lf 581639) (lf 3162479) (lf 581639) (lf 581639)) (lf 96218610196643) (lf 869299194036617376) (lf 7449960547)) (node (node (lf 14026940557) (lf 16107044871) (lf 14026940557) (lf 14026940557)) (lf 95119232770189) (lf 15906611405) (lf 974947)) (node (node (lf 88520954929301) (lf 13892943916) (lf 88520954929301) (lf 88520954929301)) (lf 1548473) (lf 6510288981) (lf 3293443)) (node (node (lf 12819095707) (lf 16107044931) (lf 12819095707) (lf 12819095707)) (lf 35738222026781) (lf 123710025179297) (lf 3211583))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26940786663433) (lf 97926090784102505085681668) (lf 68727060930605)) (node (node (lf 1220629) (lf 10201235480) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 123709085556937) (lf 7986798679)) (node (node (lf 32437539397651) (lf 12214501430) (lf 32437539397651) (lf 32437539397651)) (lf 93696104730989123407855638) (lf 1794139) (lf 3260687)) (node (node (lf 106113677910169) (lf 1695828) (lf 106113677910169) (lf 106113677910169)) (lf 12953559213) (lf 59930430972003) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 1335429) (lf 1335429)) (node (lf 93469629776035) (lf 131955757547606) (lf 93469629776035) (lf 93469629776035)) (lf 140200686117023) (lf 130857387475110)) (node (node (lf 112711552868493) (lf 10201653272) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034107016) (lf 128107668906121) (lf 132507192090799)) (node (node (lf 47830836387863) (lf 10469802012) (lf 47830836387863) (lf 47830836387863)) (lf 26941055115281) (lf 12544200349672429731860) (lf 69826438225983)) (node (node (lf 88521223397517) (lf 12483264570) (lf 88521223397517) (lf 88521223397517)) (lf 4362543129) (lf 51132995575837) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3457381) (lf 11074084997) (lf 11074084997)) (node (lf 774711505958748292) (lf 139654083887216) (lf 774711505958748292) (lf 774711505958748292)) (lf 96716463925156082222497824) (lf 7584161865)) (node (node (lf 1433759) (lf 1105999) (lf 1433759) (lf 1433759)) (lf 59926672416811) (lf 1679437) (lf 132507192107185)) (node (node (lf 7895918115861830975622) (lf 123156577386536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751733905) (lf 118761685827734) (lf 1024065)) (node (node (lf 4228128799) (lf 13423370312) (lf 4228128799) (lf 4228128799)) (lf 94905178124558541550665754) (lf 123710025162911) (lf 3309873))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (lf 127005338443943) (lf 680003) (lf 16040960235)) (node (node (lf 11879587985) (lf 17046683655) (lf 11879587985) (lf 11879587985)) (lf 130303739076749) (lf 663631) (lf 1007699)) (node (node (lf 88520954912905) (lf 11543543852) (lf 88520954912905) (lf 88520954912905)) (lf 12684927125) (lf 5973385241) (lf 3482023)) (node (node (lf 14966841503) (lf 17046683715) (lf 14966841503) (lf 14966841503)) (lf 68723570860061) (lf 123709890896033) (lf 3522881))) (node (node (node (lf 110512261111941) (lf 3506553) (lf 110512261111941) (lf 110512261111941)) (lf 89464347790445215167578120) (lf 98530627489893313900199942) (lf 68726792233005)) (node (node (lf 15944596496389) (lf 126454038577176) (lf 15944596496389) (lf 15944596496389)) (lf 7449600047) (lf 132505178579089) (lf 1693418338057388088)) (node (node (lf 102815008792731) (lf 126456051843126) (lf 102815008792731) (lf 102815008792731)) (lf 105015777091751) (lf 6376087579) (lf 3522835)) (node (node (lf 123705863938201) (lf 15435874383) (lf 123705863938201) (lf 123705863938201)) (lf 1564735) (lf 13134568226422340206628) (lf 3293515)))) (node (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 55528357404707) (lf 126458870415456) (lf 55528357404707) (lf 55528357404707)) (lf 140200551866543) (lf 57731273498697)) (node (node (lf 918828891648401540) (lf 11275395112) (lf 918828891648401540) (lf 918828891648401540)) (lf 32438613270563) (lf 8560262142083443769480) (lf 140203773485287)) (node (node (lf 84022336846697872777953286) (lf 139648446742556) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 97318524526761) (lf 1761367) (lf 17114710206)) (node (node (lf 121508719730843) (lf 109964048269376) (lf 121508719730843) (lf 121508719730843)) (lf 12416639129) (lf 123709890977949) (lf 3326247))) (node (node (node (lf 13221601413) (lf 3408231) (lf 13221601413) (lf 13221601413)) (lf 30239724216359) (lf 106115691389105) (lf 132506789404841)) (node (node (lf 3288473609) (lf 14362001415) (lf 3288473609) (lf 3288473609)) (lf 90671650296583557193433100) (lf 7315628109) (lf 132507057856721)) (node (node (lf 18143619768341) (lf 11275305000) (lf 18143619768341) (lf 18143619768341)) (lf 7084346957107568115856) (lf 5973401685) (lf 794689)) (node (node (lf 4228112407) (lf 14362001475) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 9371950412022486253726) (lf 3473719))) (node (node (node (lf 40133852209157) (lf 3482023) (lf 40133852209157) (lf 40133852209157)) (lf 127005875298467) (lf 1613893) (lf 1941613)) (node (node (lf 1543675923) (lf 94568200896536) (lf 1543675923) (lf 1543675923)) (lf 8707655931444491223180) (lf 1712335) (lf 679987)) (node (node (lf 6789122479188201341064) (lf 139649520484396) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366442385556) (lf 5973286937) (lf 3178761)) (node (node (lf 35736342749209) (lf 117661166649416) (lf 35736342749209) (lf 35736342749209)) (lf 68723570745373) (lf 1013431976714698912) (lf 3211591))) (node (node (node (lf 110512261243017) (lf 3375485) (lf 110512261243017) (lf 110512261243017)) (lf 97318121824421) (lf 7896134315035445444742) (lf 132507057627309)) (node (node (lf 10182728842672787832836) (lf 92369446043676) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16040468655) (lf 132506252353681) (lf 8389615675)) (node (node (lf 981886983952629915) (lf 105565599039546) (lf 981886983952629915) (lf 981886983952629915)) (lf 104465954168982) (lf 14967070875) (lf 3375385)) (node (node (lf 106113677861009) (lf 17046683727) (lf 106113677861009) (lf 106113677861009)) (lf 69823216705591) (lf 1892455) (lf 3211601)))) (node (node (node (node (lf 872488965) (lf 3244383) (lf 872488965) (lf 872488965)) (node (lf 55528357404677) (lf 15435874404) (lf 55528357404677) (lf 55528357404677)) (lf 7084410014100092207262) (lf 7047274569)) (node (node (lf 647199) (lf 12482723847) (lf 647199) (lf 647199)) (lf 102816082665643) (lf 876623) (lf 9372026984762365821102)) (node (node (lf 118207768879251) (lf 105564391079976) (lf 118207768879251) (lf 118207768879251)) (lf 132503030849705) (lf 103367511405016791359471638) (lf 1040509)) (node (node (lf 121508719730837) (lf 117660629778496) (lf 121508719730837) (lf 121508719730837)) (lf 12953526441) (lf 1826911) (lf 3457321))) (node (node (node (lf 1105927) (lf 3441003) (lf 1105927) (lf 1105927)) (lf 56628540137507) (lf 7121298999747529801888) (lf 128108541313192)) (node (node (lf 5436219409) (lf 819207) (lf 5436219409) (lf 5436219409)) (lf 90673421238059478307602444) (lf 14027432077) (lf 1085498367919587504)) (node (node (lf 84628054252200188107210772) (lf 105564659515436) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3691405347) (lf 5973401673) (lf 3227907)) (node (node (lf 10805829783) (lf 819267) (lf 10805829783) (lf 10805829783)) (lf 103366643761306) (lf 123710025212121) (lf 3391803))) (node (node (node (lf 40134926016521) (lf 3506547) (lf 40134926016521) (lf 40134926016521)) (lf 8486322024707362447494) (lf 46734143692805) (lf 68726792478765)) (node (node (lf 10134659219) (lf 10201096216) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 1712209) (lf 974935)) (node (node (lf 7969822190145161576584) (lf 13087719478) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 30239992635415) (lf 123709622395033) (lf 3178765)) (node (node (lf 35736342700049) (lf 131954818023496) (lf 35736342700049) (lf 35736342700049)) (lf 106115557187741) (lf 7181475939) (lf 3375433))) (node (node (node (lf 24740957921293) (lf 3473789) (lf 24740957921293) (lf 24740957921293)) (lf 101716168335497) (lf 57729259970569) (lf 131957301805228)) (node (node (lf 10537345173) (lf 105563585773596) (lf 10537345173) (lf 10537345173)) (lf 12819226791) (lf 6107603027) (lf 8389615725)) (node (node (lf 51129237069845) (lf 12482895930) (lf 51129237069845) (lf 51129237069845)) (lf 1515577) (lf 68725718605909) (lf 3522841)) (node (node (lf 1335331) (lf 819284) (lf 1335331) (lf 1335331)) (lf 106115691405495) (lf 108203214782563847118798886) (lf 3391829))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11208532131) (lf 123159664394326) (lf 11208532131) (lf 11208532131)) (lf 106115691372703) (lf 130857454854310)) (node (node (lf 95117487743109) (lf 3441023) (lf 95117487743109) (lf 95117487743109)) (lf 8560118009301034123428) (lf 99135754527527676485861384) (lf 110621361574202983892762670)) (node (node (lf 30238247673875) (lf 10469670940) (lf 30238247673875) (lf 30238247673875)) (lf 26941189365801) (lf 46734814781461) (lf 14020088513050138345532)) (node (node (lf 85837127663780156267462668) (lf 12483067962) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 3825655849) (lf 53332555767837) (lf 3391779))) (node (node (node (lf 4630683653) (lf 3375461) (lf 4630683653) (lf 4630683653)) (node (lf 11611218085) (lf 15436054630) (lf 11611218085) (lf 11611218085)) (lf 1581121) (lf 7047258185)) (node (node (lf 1433745) (lf 1597575) (lf 1433745) (lf 1433745)) (lf 1053944579064430763) (lf 1925315) (lf 111225344864161882050265136)) (node (node (lf 118209782145171) (lf 13892911144) (lf 118209782145171) (lf 118209782145171)) (lf 106114751766673) (lf 122060287959238) (lf 8523751521)) (node (node (lf 8117414157133615939724) (lf 12885917760) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1531963) (lf 140202833862875) (lf 3309867))) (node (node (node (lf 1122439) (lf 3211631) (lf 1122439) (lf 1122439)) (lf 100616656707747) (lf 869298094524989600) (lf 7449960491)) (node (node (lf 10805715081) (lf 16107233392) (lf 10805715081) (lf 10805715081)) (lf 130303739125925) (lf 14832738445) (lf 974931)) (node (node (lf 88520954929289) (lf 11543412780) (lf 88520954929289) (lf 88520954929289)) (lf 12416491669) (lf 53332287332377) (lf 3326211)) (node (node (lf 14966579355) (lf 16107724912) (lf 14966579355) (lf 14966579355)) (lf 68723839311931) (lf 123710025113761) (lf 3244351))) (node (node (node (lf 92918464454789) (lf 3424633) (lf 92918464454789) (lf 92918464454789)) (lf 57727112241161) (lf 112163408068740) (lf 68726792429645)) (node (node (lf 15944596496403) (lf 117657945423896) (lf 15944596496403) (lf 15944596496403)) (lf 3154468903) (lf 132505178579145) (lf 7986798647)) (node (node (lf 50031738724379) (lf 117659958689846) (lf 50031738724379) (lf 50031738724379)) (lf 93696104703966975552176150) (lf 6376104027) (lf 3293455)) (node (node (lf 123705863954585) (lf 14362001487) (lf 123705863954585) (lf 123705863954585)) (lf 12953559197) (lf 55531981545509) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 14362312790) (lf 1351717) (lf 1351717)) (lf 105015911309487) (lf 1908841)) (node (node (lf 95118293049477) (lf 10469212167) (lf 95118293049477) (lf 95118293049477)) (lf 1400875) (lf 8560262142083443769540) (lf 140203907735783)) (node (node (lf 47832447000599) (lf 126454307012636) (lf 47832447000599) (lf 47832447000599)) (lf 62125695672361) (lf 12544182333624451366932) (lf 115457101795695841518534718)) (node (node (lf 121506840682651) (lf 139650460008506) (lf 121506840682651) (lf 121506840682651)) (lf 3825541145) (lf 68725718556701) (lf 3211559))) (node (node (node (lf 13221568645) (lf 3506533) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 17046683772) (lf 1368103) (lf 1368103)) (lf 106115691421881) (lf 7584161833)) (node (node (lf 1695903) (lf 1695879) (lf 1695903) (lf 1695903)) (lf 59926403964965) (lf 7315529805) (lf 132507192074449)) (node (node (lf 7896026205551489900678) (lf 11275108392) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 132504104607913) (lf 122060220711062) (lf 8389533793)) (node (node (lf 6375612447) (lf 1597519) (lf 6375612447) (lf 6375612447)) (lf 94905178124558541550600218) (lf 140202833862815) (lf 3359031))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (lf 127005875314855) (lf 811075) (lf 15906726059)) (node (node (lf 14027071633) (lf 17046757502) (lf 14027071633) (lf 14027071633)) (lf 130304812884109) (lf 647239) (lf 1007667)) (node (node (lf 119307280490633) (lf 126455380754476) (lf 119307280490633) (lf 119307280490633)) (lf 1548453) (lf 6510288969) (lf 3514795)) (node (node (lf 8191210140627843104918) (lf 17047249022) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738221912093) (lf 1013431976714764496) (lf 3547567))) (node (node (node (lf 92919001391241) (lf 3539321) (lf 92919001391241) (lf 92919001391241)) (lf 89464347826474012186542088) (lf 98531217785703672605851654) (lf 110016382146554406048989228)) (node (node (lf 46731190542357) (lf 131951596797976) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 132506252353737) (lf 8523849851)) (node (node (lf 102814874558611) (lf 131953610063926) (lf 102814874558611) (lf 102814874558611)) (lf 105015642742935) (lf 104576584825608357357961242) (lf 3277077)) (node (node (lf 106113677893777) (lf 16107044943) (lf 106113677893777) (lf 106113677893777)) (lf 35738356244535) (lf 13134550210374361710628) (lf 3342667)))) (node (node (node (node (lf 1597587) (lf 3277149) (lf 1597587) (lf 1597587)) (node (lf 24741763391493) (lf 131956428636256) (lf 24741763391493) (lf 24741763391493)) (lf 140200551866527) (lf 57731273498665)) (node (node (lf 918828892453707908) (lf 11543085063) (lf 918828892453707908) (lf 918828892453707908)) (lf 58827831877675) (lf 8560262142083443753096) (lf 140203773485231)) (node (node (lf 84023517546408279781031942) (lf 94569274638376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106114751783085) (lf 48934106488855) (lf 17114579134)) (node (node (lf 88521223348365) (lf 12885549120) (lf 88521223348365) (lf 88521223348365)) (lf 106115288719529) (lf 123709890863261) (lf 3375401))) (node (node (node (lf 11074183301) (lf 3457383) (lf 11074183301) (lf 11074183301)) (lf 56628003282983) (lf 106115691389089) (lf 128108608430249)) (node (node (lf 5435957257) (lf 14362402902) (lf 5435957257) (lf 5435957257)) (lf 90673421238059478307651620) (lf 100344827939109294114897932) (lf 132507057856689)) (node (node (lf 18143619768329) (lf 139649252048936) (lf 18143619768329) (lf 18143619768329)) (lf 8855234388183685070992) (lf 48934106603545) (lf 3162371)) (node (node (lf 6375596055) (lf 14362894422) (lf 6375596055) (lf 6375596055)) (lf 104466222637226) (lf 1843297) (lf 3506487))) (node (node (node (lf 40134925950981) (lf 3359091) (lf 40134925950981) (lf 40134925950981)) (lf 127005875364007) (lf 46734412161093) (lf 62129722712165)) (node (node (lf 1812127763) (lf 100065759117336) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488486540) (lf 1695943) (lf 13651140118577370775602)) (node (node (lf 7969714099905612644488) (lf 102266795671606) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1499191) (lf 123709622509769) (lf 3211529)) (node (node (lf 18143888220177) (lf 123158724870216) (lf 18143888220177) (lf 18143888220177)) (lf 11658630518499585654812) (lf 1013431976446263456) (lf 3227975))) (node (node (node (lf 7379382255801213173892) (lf 3391869) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 92919941079177) (lf 8486430125394151096454) (lf 131957302051020)) (node (node (lf 10268876947) (lf 94568469331996) (lf 10268876947) (lf 10268876947)) (lf 11745452199) (lf 8265082710607389065360) (lf 8523833403)) (node (node (lf 981886983952621714) (lf 12482797626) (lf 981886983952621714) (lf 981886983952621714)) (lf 101167352037526) (lf 122060556427418) (lf 3408153)) (node (node (lf 123705863905425) (lf 17047347326) (lf 123705863905425) (lf 123705863905425)) (lf 69823216672815) (lf 57731273482311) (lf 3244369)))) (node (node (node (node (lf 1409359877) (lf 3277151) (lf 1409359877) (lf 1409359877)) (node (lf 10773096719422698307588) (lf 16107044964) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 9371810785588751548590) (lf 7047274537)) (node (node (lf 647215) (lf 12483354682) (lf 647215) (lf 647215)) (lf 102815948431523) (lf 12175328519692063703106) (lf 9372022478413690945710)) (node (node (lf 100615985504407) (lf 11274838056) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607919) (lf 103367511432038939215052822) (lf 8523849841)) (node (node (lf 121508719730829) (lf 123158187999296) (lf 121508719730829) (lf 121508719730829)) (lf 12953526425) (lf 105784551419033653416149022) (lf 3506473))) (node (node (node (lf 73735) (lf 3178861) (lf 73735) (lf 73735)) (lf 56628540203047) (lf 869299194305118384) (lf 1925227)) (node (node (lf 9731940489) (lf 1106020) (lf 9731940489) (lf 9731940489)) (lf 97318390292645) (lf 14832738501) (lf 1085498367919390896)) (node (node (lf 84628054252196339615170568) (lf 11543273516) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 3691405331) (lf 48934106505241) (lf 3252619)) (node (node (lf 12819112095) (lf 1597540) (lf 12819112095) (lf 12819112095)) (lf 104466155389082) (lf 123710025212113) (lf 3440955))) (node (node (node (lf 40134926082057) (lf 3539315) (lf 40134926082057) (lf 40134926082057)) (lf 8486322024707295297670) (lf 55530236715013) (lf 68727060930661)) (node (node (lf 10403094675) (lf 13087473688) (lf 10403094675) (lf 10403094675)) (lf 3288719403) (lf 53331750395977) (lf 974903)) (node (node (lf 7969822190145161560200) (lf 109963377180726) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638307581975) (lf 123159866687688) (lf 3162383)) (node (node (lf 87046201075363972919820304) (lf 13422788680) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12685107373) (lf 6778806307) (lf 3408201))) (node (node (node (lf 24740957888517) (lf 3539325) (lf 24740957888517) (lf 24740957888517)) (lf 128104447402121) (lf 99135754527527676485877828) (lf 1957999)) (node (node (lf 10268876933) (lf 10469531676) (lf 10268876933) (lf 10268876933)) (lf 16040452263) (lf 5704933395) (lf 68727732019293)) (node (node (lf 51129505521685) (lf 13893058618) (lf 51129505521685) (lf 51129505521685)) (lf 35737953558569) (lf 51133398294557) (lf 3277083)) (node (node (lf 2617548835) (lf 15435874388) (lf 2617548835) (lf 2617548835)) (lf 106115691405487) (lf 108203214755541699262988326) (lf 3424597))))) (node (node (node (node (node (lf 1106053) (lf 3408215) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 14362116182) (lf 11476967587) (lf 11476967587)) (lf 140200686117047) (lf 1071984270166769830)) (node (node (lf 95118293082253) (lf 3506559) (lf 95118293082253) (lf 95118293082253)) (lf 8560118005452542083208) (lf 128107668906181) (lf 132507192090855)) (node (node (lf 47830433718291) (lf 117658213859356) (lf 47830433718291) (lf 47830433718291)) (lf 35737416622125) (lf 51132995510293) (lf 2089087)) (node (node (lf 85837127663781805736230924) (lf 126456320278586) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 3825655833) (lf 68725987057693) (lf 3457315))) (node (node (node (lf 78582687194285503361908741) (lf 3391845) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 11342749829) (lf 139653412798566) (lf 11342749829) (lf 11342749829)) (lf 4362575929) (lf 7047258153)) (node (node (lf 1302663) (lf 13422362631) (lf 1302663) (lf 1302663)) (lf 1053944579064422562) (lf 1925339) (lf 132507192107241)) (node (node (lf 118209782210711) (lf 11274977320) (lf 118209782210711) (lf 118209782210711)) (lf 132504104607917) (lf 999917878962077846) (lf 1024113)) (node (node (lf 8117414155484147122316) (lf 139650862661696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 94902964506261946789871642) (lf 123710025195679) (lf 3522861))) (node (node (node (lf 1237127) (lf 3244399) (lf 1237127) (lf 1237127)) (lf 127004935774371) (lf 565315) (lf 7181459499)) (node (node (lf 11879456905) (lf 1015815) (lf 11879456905) (lf 11879456905)) (lf 130303739125901) (lf 15906480269) (lf 974899)) (node (node (lf 119307817394327) (lf 117659287601196) (lf 119307817394327) (lf 119307817394327)) (lf 1515685) (lf 5973385289) (lf 3350935)) (node (node (lf 12819095703) (lf 1015875) (lf 12819095703) (lf 12819095703)) (lf 33539064438813) (lf 123709890961617) (lf 3350935))) (node (node (node (lf 110510650499205) (lf 3449251) (lf 110510650499205) (lf 110510650499205)) (lf 26940786647049) (lf 1630279) (lf 68726792429613)) (node (node (lf 46730922074131) (lf 123155503644696) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 132506252353741) (lf 7986667575)) (node (node (lf 10404224882845128286226) (lf 123157516910646) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 93696104730989123407757334) (lf 6241869851) (lf 3326223)) (node (node (lf 123708011454623) (lf 15033172047) (lf 123708011454623) (lf 123708011454623)) (lf 106115557073053) (lf 59930162274341) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (node (lf 24741763391523) (lf 139652339056726) (lf 24741763391523) (lf 24741763391523)) (lf 105015911309471) (lf 62129454243941)) (node (node (lf 112711552966797) (lf 10470088732) (lf 112711552966797) (lf 112711552966797)) (lf 32438747504683) (lf 7969930299079227113608) (lf 132507192058031)) (node (node (lf 47832446984211) (lf 131951865233436) (lf 47832446984211) (lf 47832446984211)) (lf 35737416572945) (lf 12544200348022960848916) (lf 140203773386943)) (node (node (lf 121506572230805) (lf 12885450816) (lf 121506572230805) (lf 121506572230805)) (lf 12953526455) (lf 68725718491165) (lf 3227943))) (node (node (node (lf 10000375941) (lf 3539301) (lf 10000375941) (lf 10000375941)) (lf 30239321546787) (lf 106115691421873) (lf 7047028777)) (node (node (lf 927837191354318982) (lf 688135) (lf 927837191354318982) (lf 927837191354318982)) (lf 59927477723173) (lf 6241755205) (lf 132507192074417)) (node (node (lf 7896026205551422750854) (lf 126455112319016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132503030800529) (lf 1777753) (lf 925793)) (node (node (lf 2080595991) (lf 688195) (lf 2080595991) (lf 2080595991)) (lf 94905178115550791936065562) (lf 140202699612375) (lf 3408183))) (node (node (node (lf 22541129293829) (lf 3342703) (lf 22541129293829) (lf 22541129293829)) (lf 100617059360931) (lf 1614019) (lf 16040943787)) (node (node (lf 14027202705) (lf 85772107743256) (lf 14027202705) (lf 14027202705)) (lf 6936768500368374268044) (lf 778319) (lf 811091)) (node (node (lf 119309428007061) (lf 131952938975276) (lf 119309428007061) (lf 119309428007061)) (lf 1548437) (lf 53332287234073) (lf 3522821)) (node (node (lf 1318945) (lf 13422420040) (lf 1318945) (lf 1318945)) (lf 68723839311917) (lf 8302034753247350751392) (lf 3178821))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (lf 89464347826477860678582280) (lf 98531217821735768159698950) (lf 110016824881924623630434348)) (node (node (lf 46730922074117) (lf 10201563160) (lf 46730922074117) (lf 46730922074117)) (lf 11879702695) (lf 123709085524113) (lf 8389615723)) (node (node (lf 120409073885339) (lf 12214829110) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552431766) (lf 14967087323) (lf 3227927)) (node (node (lf 123705863938193) (lf 1015887) (lf 123705863938193) (lf 123705863938193)) (lf 34638576148527) (lf 13134568224772871192612) (lf 3440973)))) (node (node (node (node (lf 1597603) (lf 3162463) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 15033401440) (lf 55528357437477) (lf 55528357437477)) (lf 140200551833775) (lf 7584161895)) (node (node (lf 385041) (lf 11543830572) (lf 385041) (lf 385041)) (lf 10994736874783114616866) (lf 647245) (lf 140203773452463)) (node (node (lf 87421443301523) (lf 100066832859176) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849709) (lf 103367511432038939215151174) (lf 140203706269886)) (node (node (lf 121506840682645) (lf 13893107776) (lf 121506840682645) (lf 121506840682645)) (lf 106115288719513) (lf 123160135155916) (lf 3408169))) (node (node (node (lf 13221666949) (lf 3506535) (lf 13221666949) (lf 13221666949)) (lf 56628540153895) (lf 106115557171377) (lf 132506789159081)) (node (node (lf 3288604689) (lf 15033171975) (lf 3288604689) (lf 3288604689)) (lf 90673421238059478307651596) (lf 14832771277) (lf 132507057660081)) (node (node (lf 48929945346057) (lf 100067101294636) (lf 48929945346057) (lf 48929945346057)) (lf 8855301943827497287824) (lf 6510288983) (lf 3187075)) (node (node (lf 6375858207) (lf 15033172035) (lf 6375858207) (lf 6375858207)) (lf 104466222637210) (lf 53332690051105) (lf 3522871))) (node (node (node (lf 22541666230281) (lf 3391859) (lf 22541666230281) (lf 22541666230281)) (lf 6715398561535624495238) (lf 55530505183301) (lf 68726792478821)) (node (node (lf 5570224147) (lf 102264782405656) (lf 5570224147) (lf 5570224147)) (lf 8707709974640019669132) (lf 1827023) (lf 1040503)) (node (node (lf 7969822190145161576596) (lf 105565330604086) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772698647) (lf 123709622509721) (lf 3293449)) (node (node (lf 35736342732825) (lf 13422592072) (lf 35736342732825) (lf 35736342732825)) (lf 12953559227) (lf 1013430876934635680) (lf 3260743))) (node (node (node (lf 7379454313395251101828) (lf 3416479) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104447402149) (lf 8486466157489704943750) (lf 131957302050988)) (node (node (lf 10537312403) (lf 100066027552796) (lf 10537312403) (lf 10537312403)) (lf 12819226795) (lf 8855378520966094717072) (lf 8255266875)) (node (node (lf 1286173) (lf 13087752250) (lf 1286173) (lf 1286173)) (lf 855785096552431766) (lf 1810525) (lf 3473689)) (node (node (lf 123708011454617) (lf 14362001492) (lf 123708011454617) (lf 123708011454617)) (lf 69823216672799) (lf 56631493189671) (lf 3342673)))) (node (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 95119098552483) (lf 1015908) (lf 95119098552483) (lf 95119098552483)) (lf 9371810785588751548574) (lf 57731273269289)) (node (node (lf 9961593105864873607174) (lf 12885426183) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167038635) (lf 1794253) (lf 1974385)) (node (node (lf 118208171548823) (lf 13087604776) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766697) (lf 122610110881991) (lf 1040497)) (node (node (lf 6936696433977169445004) (lf 12885721152) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12416524441) (lf 105785658228184424664121374) (lf 3522857))) (node (node (node (lf 188423) (lf 3244397) (lf 188423) (lf 188423)) (lf 88858040197222780681601030) (lf 869299194305118368) (lf 7449976939)) (node (node (lf 10805715085) (lf 15435874311) (lf 10805715085) (lf 10805715085)) (lf 97318390292621) (lf 15906480325) (lf 1085498367650955440)) (node (node (lf 84628054252200188107210760) (lf 13087637548) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3959840803) (lf 5973401625) (lf 3260675)) (node (node (lf 14966595743) (lf 15435874371) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 123710025212065) (lf 3522875))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1384489) (lf 55531042086981) (lf 62129722662989)) (node (node (lf 10403111059) (lf 109961363914776) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 53331750363153) (lf 8523800679)) (node (node (lf 1269787) (lf 12214460470) (lf 1269787) (lf 1269787)) (lf 93694038668630720082395158) (lf 119311374549144) (lf 3211535)) (node (node (lf 106113677910173) (lf 139651399532616) (lf 106113677910173) (lf 106113677910173)) (lf 12685107357) (lf 7181492323) (lf 3457353))) (node (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (lf 97318121808009) (lf 99135754491495030974873608) (lf 69826438324327)) (node (node (lf 10537312389) (lf 13087506460) (lf 10537312389) (lf 10537312389)) (lf 16040583343) (lf 6107619411) (lf 8389501021)) (node (node (lf 51129237020685) (lf 12482936890) (lf 51129237020685) (lf 51129237020685)) (lf 35737953558553) (lf 68725718605853) (lf 3522845)) (node (node (lf 2886000675) (lf 16107044948) (lf 2886000675) (lf 2886000675)) (lf 106115691405471) (lf 108203214782563847118569510) (lf 3473749))))))
set_option maxRecDepth 524288 in
private def p2262228 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x198c50e4bb5894e165a5d9c24b0d2e18125d8c89d015d2ebe32782a2975b087c14e82ce97570a741054ba984961a3c3024ba7865e2e9603882888e6b21bc39a80048fa3217c3e84ba387d60d825d0c07305112e7e082813c951f2a3c2844b9d88ce145a5cdc68d0c052ad61ca8ab497330314014814b00e92e5e1cd83528fdb1fb424e4b958a96280a5c9c5d90c2a2cbc5b585ea95630dd41b982fb15612e461248370971f0f941a94b8d8d9a1b44382877b0bd52e2e27c853108b2143455b85e89713177c2f08a48970f1b2c2854b858212041439e4a8d88b22a325c1c6d30a152e063828b030a152dfe08686e706c52d6623485fc90f70c9418a80ae905719f435e477b90f620aa2a7c54f16b11d463a8877a8ebf1d7c04f4b7d8bb217e2561c1c502e91e6e561879a8e971d2c3cd4b7b82360382272c4e50d812de652d86ea96ef21843754b7585da0a925b9c24d06e12dc636d84f916df1bac547850a8f33219c3cc4b6d81da2d623fdc79504dd1d263fd874910c61bac36186c50bda2adc28648278dba25c23f3c7e709391fee3fd882716c12dae554879696d313e42844a8d8bb217a242ac5d909f21b8c2868a8d0ff2220442a4b67824214aa2dbc5b702752d9622c86230be12d8e2c28b5c96c317b4367850c96bb15045ae4b5f88b22a825aec4590a212d6e090837296b307645aa4b578a922d5602e814096a71b645134b5182422d3e1cc8372969b023c0d44b4b8db2151c5a4c61b0dd52d1e19686c0968b05141414b438c6e1b025a0c24506e11fa610a82708e8312743a087e8967f023c16c4b3d84660fbc1b04b3b85ea08241534b3982762cde435877990461de259ac7050d9217aa599c12106e92cc6372823706c12cbe30a823704d12016440880496430fec1db4b1d8ae205c256fc1f306560e842214a45837e032c0574903948a2c7456f8909148a1834481888f12221c9c38d872b121e244c47d84ed16422cb634686bf16572c4c2058b298b5a1c5a562c1e703f22b12593c6870c052c9608e80ae964716943884b21921a18444854b1f863602ba58ec9010c4a242a58dc68d162b11c43014a45948a2b7c4844a45948a1b6c48386d9121a1b5c4898b150b52243c3468710948b29144898b198e362442522c6eb148a241c299890496270cc418e80ae948b29145898908962f13c40574a458b52291458a890e948b291456ecadd11f529162978903111e1c4438a8691081629140574b158e4e24423f1c0cb05e602ba39bc7370fc61272589c54312092c462ec85ea8c8711dc31a84728c7f18fc32185e8961f13e428c4b0d890202d423e4b0b8dea0ea2584c69106361afa583c1e903d62672582c2fd05e60a22581c8790ffb219c3fe4b018dc20fcc1b14aff881a02bc57ec16b081e0eda206c29b08192bee0f8844295f30bec14447e58fca127257bc3dd076d103620683b495eb0f044c54af3942e0f3c4a44ae7884a2b9a578c413082a02ba577c5a90e292bb614e83ba95730ff455c41b983722b3e1db83bb037a2b3a575c313015d2ba6208837295cf2b84572c73315c71ca44d24ae1933a1cac50b4adf8e52244256ec72b12212b6e276855b0bad2b66204840b015d2b5e144820505152b561fd837295a709240574ad186360a22567c2f7015d2b36395893295970894191828a959310641b94ac7849a0a1a562c691015d1f5e42587d695871d2c4344ac190d2293455e487b90a621ea55fc24506e92af62ec86110bd92aee203871295730ffc0574ab79056214c3ff4ab584922aba559c2f1156306f40574aaf88060dba556c31904920a223bfc7510efd28f651e882695570c640574aa990ee209a54dc54315362a72553c401076d2a961e983c713152a8e2998aa189f2143254fc4ed0d812a762c285430a212a6e54786ea95330c7c1128a9787360a0a54aca95063e0c8c4d14a9592760cb44a74a9390c61baa548c50d151f292c43149b193620062546c4f90da92a2e45889e3015d20a64338828951325dc44e8018950f199c5004a85933e07dc5084a83923607dc4954a81873a0e7c48d4a7f865a1afa3caca530f2929f60e281708f5b1eb4440877294f7027c24e875f10e21f92410c82310411ede3a887b690ff220443f486590ce219253cc83110c11ec643387b09013219c4044a77846e17ea53ac5950b2612a2539c53f13a529c61e789929487101c5214a6f90aa1b52532c39d14ca110a536c32d03c6110a535c16b076d29a637285fb0da20d92533c08705b11d9e3ec8747813e1d1c3b34a6583c607cc0574a6383ce07e40574a618b26174a521c3a108160cb4057806d14852006229850c8e9b1d344004a5f85b20b5410382a690eb21dc43a4a5d89e6174a52dca5310c129661cd843c94af1b942ec8217046e17ac2fd8a55904a20c6440883094a722043d64a518012004c1154a4f830e060c03e816302c21cf6002809f0e7221c43af473b800a1cf439d4a4d90a620aa3e5c7510f95292e43b87fa9493001424e873b10be1f9a523c4a70b31291627981f90ba9290e144828b040a0972520c4f3065e1afa51fc875147b21dc4314a3b87c20ecc16a41e183de07840574a398c6609341444a3792f226144bf8a3588b21422519c207054612962528018946314643698362945f27dc29b89f88c2f28bc50d8617143928be31086111445) (q (ReplayFast.packedGroup 6 0xd8257fc017002a2a22438c01710e1272611989c894e72dfc42d83eb1487166c38a49cd851e1cf24e4c22f16e1271622d851093831ed43f7851a937b08bc107826c937313343b3846e936b028c19a49b1842e09c24d6c6e106c126ae349860293232844313892a92b7070406f812e927f13cc360427b82aa09ec0ab491f8d26194247fc3270881237660980149163214c29f8842915b22b453988de915b14ec2a988e4914b01bc27880d0881f05ac20783b8911f10441da406580ca0342440c3d9062a0c9443bcab9015e05ac1dc4871802a2122437c4091485219e1f08bf890bf25f45e7485d87c22bfa056c0a70159216e3738ba88033231400c48599172216242bc8c910ad214e445885290a32264428484b9142212a424c8b11361210e45a8848907723044214835911e20ea411c8bd1069207e4668822902f224c40f4813912e205a321c8a91025135626a8642895322b425447c791561f1a228c04b08a111de26a847688e71354239447589aa11d2237c4cd08dd11b6266846c88d71334235446f889211ba236c44908d911ae224846a895322942544017802e12a2006c00d0951005600a84a88033271400c48599372006242bc9c90031214e46e801890a3256c00c484b93220062424c9b50031210e4e08018907723fc00c4835937a0062411c9cd0031207e48f8018902f24fc00c4813935600623e3c9ad0031128e251801888a3114400c444f889e00623a2c7c70e891e4e3e387928eb31f1c3ac449d903e127204fc81f013d001640f80048eaf207c3ab473f90961cfa408c84b10911e3e42f878e8f17217c3c5476f90be1dba3eac85f0fa91f9643887e48e7321c439c474f90de1d3a406c86f10851e8643787a08f9b21bc40b42038f9a080a06cc7cd01b1009e3e680268f3f1f343cf47a78f9a1e9a3c2c8670f091e0e43b87828ec321dc3b047bb90ee1eea3b5c8230ed51fbe411880c8fc3208c3f0476590a61d923f5c85310a11f7e42988348f13214c3ef456d910215b23b4c8810ed11d76440875c8dab216c36a478790ba1b523c2c8590da91e0e42b86d48c9320ec324456d902215b23b5c8130ad912d63f784b4893b1fac24e42038f12080a3b4c78304051d963c382028ec31e1410140d98ed603623aec76901b1027e3b2809e8e9f1d7404f47438ec2027a013c74f004d00163a180048e7f1cfc00247458e8a0012527c3c7149d2b4e1cc8ad2971313b45e14b8597722f2a5b8c03f17092db62268b888a8315045b641b98a662dc2056c0ad0371295e30a8a56975314d46224a6d874229b25d3c637174d2b6e0fb8ada92ef25f44bb4b118c222c42321c4510c852c0619c8b00955b0e54556423f808208fa089c03f0225090602082408d071344341468589a21a122d0c4cf0b411676267859c8b3f133c2cf4463888e118a031c03d00c5018601e806080bf00f402f446f808611ba236c04308d911ae021846a89c3132c2704115807e0452522c63317511f8e26c87e289ef135c5224077808a01da03ac04500e9134e26984f689eb134c27a412b808e04aa097c047025d04a60238128825b011c096425b8092096a12cc04904b11a6626c869884af012412b425d80920972517cbfb145d1a6e26c869a8b67135c2d9447788a211da239c45108e51a7626c869c88eb114423a4baf85f22eba5ccc0451731312e2ec85fa9893261c30d8978988f101c2214c4589f2043428c47638ec6027a621c10d06c91ce639c8004988301941414c3f88b2120261ec23704d930ee313862d143930e633e85fa986f21a452685f08f7f1f343df47b991021ee2559c0cb156530d643c8704986704941b94c318c5e1baa617c5a909da15542e64c2d8b5a174c615c6b10e2d29be4408a6e862f0ca418b80ae883f0a741da441d883e02ac20e4c2980da2eec0ae84c5184f00bc04a4c258a66152c4724c23824e0dca610c3710492298a60fc4c3098a0b5260ec04700920de260dc7270e3628aa60cc1210a4d305e023804906dd2ec64be8bb0982b01cc0ae4c13853e0ed2608c4b709861af25e6cbcd0e2e2b64607c33109e61af253ac6250dd529ae1ed8a6b14e930360b883b6947f1bac51f87049817194c35e4c0997c61422535c40107b629ac5894c078d1a1aea601cc03013d30162a3854313a9300e3ae886f0f01300605280a308452ffe3498712979f22745e789808ec7212c3b148278dae209a5fec5430a96239a5fdc5430a6628125fcc571076d2fde36d86dd12c92f6633986bc97972f2c5ec4465889e11925fac3eb08812fce1ec8a75880211024bbc97714ea23e25f8c6310d1a1afa5f7c1770b312fb634486710d792f3e2aa8bce97d716fc0fc8a6315b21a4438b4be9874211125f3cad9015e0c542204be582060d925f1c6cf0a0a17b25f0c29507512f7e27c850a97bb13e45c04ad386e60dc408e8ad297b704640a94bd98d7e1b04261864b09512f5e0e380ae97ab15bc2924b538dae2d4a5e9c4bd096e12325e8c405080602ba5e7c5a90baa13bc5de4bcd8b7a16b458986bc97932f24317861b125d2f2e227845109192f26490861d13b12f1e56c8b28978b224c31788a8978707dc2ad85d50b5a2c4c022804b09252aae1958aaa9783105c20c80ae977f04840ad4bbd95b21c525ddc06d01a1291e2508a469773136426986be976f13e428d46638cce) (ReplayFast.packedGroup 6 0x156c0dc80ed11ad2bee1988b130d5e2f1a51bc72913061c9c4c4872b12e6151c57d88d7073a07dc306871b131a111462389550dba0f9447c858d146e24641c286eb1656218a51bc54708f218343198985130e2a3441688290e9a21e46108a369657151c648845913092bee57d837b0a8e18343958973071e0e6c4aa89190dba1bac4318a4b15522cac4c24c9190ea292c2848c218d961c12595c5470e36263439589730e4e2624394898312fa227422c8cd70be215dc2c6821711f224e465281f119212bee39489830e4e262439589730e36263461089190c1a25f444e8d490d1a2614595838d0e36263439589730e4e262439489831a962bec38b88f90b52163407681b91301352e1c6854712fa2274203840912aa298c36e844519b61bac1f2893910c623e410b8a4b155203b462f4d498e52260c39389890e5625cc38d898d184211e431d4ac588862b1438b4c218c1a25f444e832d0c6626144c38a8d1552218c5a5838712aa101c6104d4786461aea3bbca4d0eed1cf6119822f0e793516372810d0a7a11a46a2851b0da61b3c1b28ced0bf93516372880f10161edc3ef83650da217f268bc3831a2d350e369851a9a83195c1088a489a7f1b940868469176d34f609e8d3b81ce03bc39c4d3981ca1cea69bc67315fd316e2f48c5b08f934d64198d3394961422698c7df0ffd34be0dd83729a5307b40ef8bd11a5134b60168039050d044e06981129a571a343054d2990f610f2693c52b0a4a072406d81289a4b12f42324d2382ba036c0974d2189f2145a68fc47d0bf220c43ed4cf18bda01346784d1d8d9e17e268dc8310bf1346636086b905e61a7268bc6d30d8a325a689c6130bb2344a68ac4690bf1344e403880b15521e243ef85ed090209842fe4d1183da343e19584449a1713e42858d0b0a2d34362858d0b9496201a621c237188534262f48ab7956e1422683c4f912f214c451b454f90da1d442a74d058a321dcc09d4d0383b204ea680c7c9085533fe4aa86f312dd0ef61de83b507b605c267ec78510f133ee17d82fd0e2533e636284f909fa17f467bc7390fa611aa679c2f519e533d60b683b699a72dfc669885a99e708241514b1f865e2c7a610cc21088533c6229848e8ecf17ec2fc82350ece11aa677c1bb025133b63ef87b299d701440758140964b0e5c5e8837106e609545924cc58cb23312674c39306e9339e27f85011491339608581070e79338e10b830d0cc22e4a670c33b067a1ce266fc10d0a7e2de41b34bd9865213ac5ec46958d2a1c4a66ec32707ce110266dc32707c6111266cc6670f99335e22c862919ab17a4367850899870f8c6614cd38fde1ed2668c94907ce2422550c53515412f7e29a8bde999f05840e88182999b0fc41f78742999728644ef8a0f09da15542eb4cc993aa11c45024a67864a299a663c9390cce2612662c5db0f990e8e1d18352998710fc222832515b13306028813c997f03fc07b8848997b0cfc2ee87828cdb27a43364cbb868213f43c14cb985d20b8c1344c9191fe102456c8c9114b932de2ed85e8967b0ce459e465f8672042432f4cb58d121c42659c7e70bba1cea658c63104a61812657caa91496118410c8b60995b16a42924cab86722cc23d5c7ab062119b6336849d108132a627d8508994f154c4e84ca587ca0f8c47a4ca3921203dc07f88589943112c2238508993f06cc0d783b098f7177463d4c9d8cba27ea400c0e31001326e4f489bb117629ea633c38f088a319c21f47e999321cec02887e8985b11046168b129933083c1178268992f0d844e48362992b101c1c7843e992716a42e94c918b5a169405780871785323e028821904e132363138a1e991709c40fe826e98d3023c264465f87e20d8a32ac65518d2197c3f24c89871e101c1b84c87880e0dca4f1c9f1002e003400a885690e3278c4384c85861609c2641c4e70ba5320602b81d5028131fe36d8b0e98fb13b42e943f78a32040c1b943f587ee0fd43af4c7b842217aa3a0c7410b2131e6134801f04dd31de07b80ff10a531c602e826c92b331c419c895898eb17842fe4c038962144240ac7e50e83142c257850c8b231d0440a85908adb13ec0b2857d180615b2639c44b088e1432601c4fb0aca142a0eecc0303b931c6225844d14dd31be19f82110bba2f8c5374c6d8a1a118439c4c698caa17c422f87e4924b24946344c6b84520d4a634c00d002e005440b4c67880a2c4a32ac6550bb617aa632c4fb0af2142a631c269045a181219bc0ab01460cda438c00d10e1318633e87128eb7058c1d747378e6e1d6a5e7c22d02060de24cbc997179d317e2a48c50807b00fc01e813c98af13843a287f68a8303b42c28c570a81317624085ed18b72aa43ee4c59905e17b262bc77514962d723e6c2170bd51e064b08017001a00544284773900a1dca34cc2f30d3106b608684f90a6a0e0c3d787b514961de43f7850b027a04ec42d856500ae06b40ee859f0f9a1e0262ac7430faa11b2629c6e5046e18542ec85fc98a318a422c8b6095ff003457f4c4f8706050409d805716e1313614985e10ed13116028826c8ebb13f4082875c987f0c2c03d82ba977300345dc4bfb89fa142a5e7c017002a00344254b658cc22d925e5c629187d001600287a5052d2f0e0d481a501ee05d25dcc015002e204a5d4c3f30dc20ce41c18b011392))) (q (q (ReplayFast.packedGroup 6 0x2ee226ac04b09a911de025847688eb012c23a4dc187c206a40d1808d02da207a264c9f5001a13226dfc20904b136062c68d809b7b2dfc3c3c7b70f0d36ee2b785b29b73176427c84690a6211642fe8d310a1936de298846909f2176430984590bda209441688050fc21d3428d84810a1a040c02680e302b136d63cf82689b670a2c177825c9b630a7c1dd4d038cb21a0a183c30714f514e608685391a051dee3bd87049a8b08dc6a24daf814601b4097815a9a8b187c6a244c993ea005c00a881e858b176430985ea85830214004803900560b0415e82c5076e0344264818d02e114862918521091d347640288311a3a146a6d6c32b1ad931061958c409b5711642864da987f60dc26d3cda31a222f42239c04b08e536965e88c23015d368e21e843f06322e226d0c0ed16c5367e12386049b3b21d43824d9b824a14b20d3c3e102da069a5acc6130bb22d6226fc4df090936661ab85fc88af115c22e8a489b2f0dd40e383709b2b1aec35f84b9019a13d26c9c3390bb21b9411d8293042617f43b088329b23146c3f786d49b1f111421e84091711363627c858d01da2e026c5c70510f21ff44148cd48a3f2e6c34684730a3e1c426c4c5930ae91a8e22c85d9151a209462d88310d4617e26c3c04700920dd26c2c249082e0dc26c1c28500560a226c0c6f3170135fe12683748383037c0e04d7d897e1b026bdc221044e207a6bccbaf0e3135de25f84649aeb0fec21e4d7388122992307c65d0bb2183c2f5412397a2048a26cc3e906a5048e09180ae89af136426b87109ae3192c34e412382460dca6b7c073051535b6038828a82d31d8c3be8a7b02d21bdc1d541c1838204aa6b5c6870c1535a603b815a9acf055c014815a9acb00b42324d638b1a2f7a6b0c98d0796244a6afc2f705f6082a6aec3c70755356e251884308a2011c2964d59802a005c22888430b5214b429285570251355e203843c9aab143436785e89a971b1c3688d4b0dd5354e11682829967176c6594d5187420cac18c8bd1015e0dde08e8376965b2fc434684f11659353e1348d4d8f361baa3e7c4590a8e1d2239ac7350f9e118a6a5ca3d0bd5352634b84090e252b1e1cc8ac69a6f0e6408e815a998f05740dd815885bf0b8c16f85fa88ff121423f853b08dd0a9e16c82cf0ce20a9a5c4c1ed171131263438b1498430cb41cd8284978f1a1c3024b8983be02ba596cad90e252c5e27686be95ff2fc444e8b16958b07a45f44a37880e10fc21e8d2f0fc525f62d48710913b1a3438881cb0e25217e395872913061c9c4c4871b131a217c4b9889d064e331a44eca3712e622744be8653158a11044c2866707c624e2562ca630d221af42e28716946f194c4b9897d113a0fac203840b08122b644aa8b1314c613cc49f86dd0d7a183433e868d0e1e261c2ea852f15fe1bac4308a53106228dc48c839b15892bfe4be889d06f62b166618cc6946f2cc411b86d10bf5217e42f897e92f72c444bbca3d0dd5217e38d898d0e5625cc39389890e52260c4be889d146e0cc456c885f15de260242fc72913061c9c4c4872b12e61c6c4c6897b146e25f444e8b1303ce16b41988ad90e2e1ac42e9832d12321a344c3861d0d1225dc42f89790aee1b642ea867d0a2611a42af839d158a2d2c1c28955159304745644ac590c2218c41888750bf21b24382485f8aee25f444e8b1303ce0cb448c8b8910be235c1c680ed037128de4bd871b131a1cac4b9872713121ca44c1897d113a28dc2d685a50b52260436d8533158a13b45f886bf0d82261c23b86890d221c3c5e38aff14c602bc2218939097e0dec248898500e218442ec891918421baa562c5a9130213e429986db0b5a166c4be889d12f22b1459686bf130e1a44387846914c6110c28b837b100a2ef64308b4a958b25f444e84f315b202bc532c6910e2528de4bd871b131a1cac4b9872713121ca44c1897d113a28dc53284f3177929964bc871b131a1cac4b9872713121ca44c1897d113a2cb435f8987189211d433e86890d221b6453185d30baa15dc4bb8a6507d6101c4aa8ac510de155c48c8981070a08dc595c46916962bee53c85fe958b1b644bc854711ae157c07683870a5a2d2c081886110c6294c5258b8306c529965328aef0abd28de4bd871b131a1cac4b9872713121ca44c1897d113a13b45f886bf130e1a243488a6318fa17542bb885f12ee14bc2ad84f911ae03b45ef8b810ff21b345298805146e2cac562861d0736246251bc40712aa0e1c539497b8e36263439589730e4e2624394898312fa22743068afb146e25e431b84ed17e224644c389850db217644bd83eb080e10244aa8a63070a08dc69b85d510be14bc2ad86eb11ae21840868a5306cd34de38d898d0e5625cc2038955070a1c9c4c48729130616942d4870f13021af42998bc70dd624e4610c863155233624bdc727131222744be872913061cac4b9871b131a2bec51b8979130a13b45f889870bb21b6431b89190c1a2cac2cd85ad0b4a16a44c0853312f61af45e3893919b22aa443186eb06f60e3422181f711ad2f1e4be8bed1a6d25ee29985d90db222744be8afb0c1a226c4ba897b0cfa1a4453180af088602c41bd839d0dd6235c4308863100a20c45548c7f0bf631ec588823504323392595c4ed12fa2274562871706f61a243488a6318fa17542bb885f12ee) (ReplayFast.packedGroup 6 0x37e600a800d002e21626fbc62f0c4e275a55dc68d157537d600a8017001a20ea6f9c68d12f937c634686310d712e6e3188b9a963718c458d4def802e190a316c62f0c5a276a6f6c691015d379e23a8524946f28dc55d4ddb94222a345094dd9836604fa6ebca250dca25ba16bc6e5122d0b2e16b82ca8ee30b5c3b84aab85ae2aaa6c7c2d71b1d2f7616b8bdc9aa30b5c6a84da385ae368a6acc2d71ab12cb616b8b2c82470b5c0914da585ae36926d3c2d71b4d34a616b8d2895ff0b5c57f4b8985ae2e22661c2d719852c9616b8b24963f0b5c58f4c2d85ae30b2633c2d718cd003616b800c802b0b5c00a48dd85ae237243dc2d710f5220616b888090ef0b5c43b401785ae005a5e8c2d717a12ace16b8ab297830b5c5e04af185ae2bc256cc2d715b12fae16b8bea94d70b5c5354ad385ae2b4a18bc2d7062d2ac616b8ab096270b5c5894a6385ae298a567c2d7159d2ae616b8ab890df0b5c43740af85ae02ba0f0c2d703c1374e0cf81a90ae205d260fc08f059e307c01a81a89abf29342f44c378b2615d25d6c1cf02752eae1c38b7e8fb31d143ec4aed88d2145a575c73d06c927d607d8b8e93e3082412b49ad846e0d7a447c225172d1e7619c89ac8e3b0aa433c46c78a8e116461b86ea89af1afc193867888432aa4546440f81a60d9219bc33d020a0d9216bc9f10e36135c4fa42cb9bb20f84008829d0596374c38e82d7076a1054575879d0e56268a16bc40f1bda37645d5871d07c20a741658223059e0b5c105867305de0cdc210440f87c2004414e82cb0e3a1b1c207888f15d70c5c33982d4911f0f8414e86c7111e306c6e946c78e3a374c1f08011053a0b2c6af8dd70d8e2acc576821f15d60b5c0b58de68d8f0a745d682d50ce61b1a6ebc3e1083d357e12f8aed87c20a741658223059e082c177825a8e3b0f8414e82cb1bb61c743cec7271ba51c7638e801115da005c33883e105960a746eb89a28e3b1cac6e946c784460a741058d5f04b6223c38e43678e9a1e721afc3670d8e0d7a210c421083d37b614e82530446082a6f5c9270c4e27ea6f4c45912b9379e26181a49bc31b4436183609ba70a741f08de11ba628a26f0c2cb053a2bb41f08dc51bb7088c16b4dd987c2004414e82cb1baf220411182ce9ba71cc438f89a517ae28b2165c3e10596107a5d5c24717552bae0088bad06422baa42ec2d5059e194c10685ea8e3b24c438e893485970a740088aed07c2023c043801715722bc41dd81c310ba10846af82ff0596194267fc65d0be126b61f989ac976b12845da4aed87c205bc5764c0f81de32ba5fdc0e717f52f9e018896d0e4e25ba5ebc40107692ca61fe83b885330a6416749618d7e12e435d4031806225bc0f88bd6806333fc47f8b2919fe0c9c018889912c22ae404381a5147605bc33986710f012ca667f803112de22644b08b2917ce06940438c0e97cf33fc018896f113225840e18dd317ce375a6e9c087178615cc52e8bd699ff00c444c8961126e376c1988de10352068c04480c302be378c4b88dd914d611041bd895507d625bc67f83c91ba61e0434486bd0d7e25a4329860d073a0e6c46a8917042e1c444b1854b0e52352c4b383ab0b521ef45fb8de590ca1baa6e9cddb006237840d480c3034615cc2e98dd29bc71c6c4b74de19bb60cc41a484449bbf18946eec4590a8e35526edc96f12c222645948c0f95b2375a594c96f006222644b0871b0e52259c616897090a3160c28841978d121c5a018c89912c2065c6e9859503e221446078b13064e0cc40188ddb0d122ca26edcdd712dd303e4b78dd712c6374c0f88445073a23542a5839b122e0dec220885112de15dc44c896114d61a2456c896912aa33fc4be8c0f0c4e2fdc32986710dd624dc43183c91b3937666c78bdd03be2c4a6eac057027d213604f884c85430ff415083b497bb111421f833115b100c621981c306a6067c0188092979b199c5bac4591b1521462c985950f010a961968444832f2f744288197113225844b78dd714d60a9425084a70c9a193c5e68596854b0a945ba82f708812f764288937031e03ec46a896f1baa2f742ca8bd697bb1e044b7896301c615dc25383bb0b2e255467f83c90a962f746ebc71b12e12f76344865112fa194c5ee896490a3214426186710f0237562c98dd392ce1ca44b7485181fe0c9c0cc82d505b2081c07b88509ba30a6c1674dcf82de0eda6e6c64d0769020e0f6808303512f5e39489668ee30114222843f05e2031c5eb41158ec61dc408a4dcb8bb225dc3e64dc9872e0dca680c5a90aae17423d6c7ad06c51e663cc8d009b8f088c11488569757087c5d549b18c5226c26e2c6730ce2278a6e1c29f0ce21a1c328457582de15d267cc3a100da054a64bc44b192d337e1c38cde8ebb039c3ae467b8092012c30346778cee128433d4c978d9e33e23f4c3830fd11a8e1c18c968c3318643514db78dc636da22bc44708ad34a61f38d2894631b9c518473d80821cf268bc44b1a2d337e3738cde99cb00fc672456d8df215b268ec6e31a39048e00781229b4f0e546d34735888e1cd2673c44b19cd21de1ed88769563361c5584d3f8a6234fa6a2c4191a5d313619f8c4c8ebb0cf43ae4c7f87063512546c6131519299e1f38a6698ef14cc63f49b9808626e2056c0a3015931263188c48977303ec63b49439286)) (q (ReplayFast.packedGroup 6 0x78410b8ec69d6f0fb44b74b779d6e1cc429a872b07d628a450f8ed30db61c54389859b0d1a2ddc5874ed38e56287c5148ed306aa1b6c29a83eb02060dcc1bc8e77045a189c375886110621c4c33e868d1896289276bcc8d12653b563138d4e9da71cc43958a1f12de0fac5148ed18db614d438a87130b361a3442d8b77944a20143088b769d9f13ec2854ecd841e08c46264ec99222165450b4eb787d61cac75b8733142d3ade5778a0c9bff13ac1948eb684c7098c2fd4ded899e33ca3b9c5350a2638a43b9803c916727944594db5821a341230ac6151c7e085c6da882e94bb07842ca8a5c99e7133469089e497871c5438985ad1bd902262ca8089178529f62b98a7c9367038c07f8e7f1085193e1df83b71d92144c0e083b5126e37fc3278712916726cc4598a7a8c9f193c679476b8de215ec3b54ecb8b36216a764c95312922bbc4a34ec7969a254274dccb30bd9397619f8293161535061c88db2959f32a465985ed1a8217a20d3c00f01ee069c5678e9a95eb39741e78af49d8b14cc2a389d29d7f0e7c31b8ebe995315ec6544ec38c6e1afa760c00f000e214a75fc07315953af61c98b5a9a37346c4304ebb86c20d8c11e823b16e13ae61ef83dd11e90f0602e83c08f3319341dd43c187821e624d8c33916fd1e66184879913611fc6335865b0fd91d3e3a787f109c1350e0868a53100a350a75bc6730d81350e6a18b7e9d6b18dc58f8ad69d6700e4227405b80aa016a3c3c5d90f0e2cc2741c2271d053ac602180410bf91e4e3c9884e9d5f19942f44ead941a04844774eab835e035401f4d7f87222dca3d6c3911afd0dfe1bf87ad1d413aa6702848e8ed713ec3b542c1893e0b02013c0eb004d2ade3098ab68d8f18943634dcb8db2372a72cc6e51cb10b0605182c08f071b8c3c14dbd8dce36f2013c45d004d3a3612f8e8c9b2f361c6cb4dcb8c2a372a720c6e31c8132ce2268cb29c4f071c7134dc18596370274dc3e11d35396630a8e58843f004410f4e0b8732382a6dcc6e31b7131661f08c589d0f1b8c7434c55808631525acc6e316b1390e1c98e429b630f846d84be787ca2f9a67cc1f319f1399e2da8e66911f0f8c44749f5873a27d24f8c2f513e13a9e03682828a1f1b3c2874ea5808e049c0574ea399c20d8a750c1d701da04ea74bc0fd01ea215a60bc103176d13661cf84d895a70e6460b8ad28e831b2c3a04b4d92220f7c1658c131cea3a5c2ca8b4c9d3f2f3c09f4e319c62070457b4e7b8ca61ae20e9c1d31cf52d7e2988b5e9bdf00540068dee9d3b040c4d64e75922203dc73a424183fe090274dc16d18b2068a74cc05d04dd3a5e6e789e29d2b142c36785fa959f021c5674c598b2616546d8402780fa086c029802718b136ce31b8b1f1ada09241424d6d8c6e2c7c6b680ae9a5b36cc6964e93870225ba748c38111a93a3e036815c9d1b083473e8e730cc22c42745c58b08be142226cc22509b13a26224844d0bf13a1e27c853115d936e63098db89d0b33cc606c4a718193a0e11088569d03176430a87cc9cff13e4299850a9cfb39f41128221044e204a73ec9150452088c40b4e7b83b61d7a73cc6711bf139d673a89109cef25bc1c88932822b0e2c477403f807e0452735c0ef1cd539d607f885685f30be452f47418e822e1a739c22704420062738ca4f00f6061a6cbcd97163e0a0a737c0f701fe00625aec62916b939b618489b08fef0be434e42e785ce17ea3acc7590fed39ae02881409cd313f45374e4f8eaa018a257c4af1c9d399e2a88bfd11c5136607d84d89ccb03d407e881e9b3336445db405b80b61cf26c8c7d308d91e0e23486130bb21e0c6c888331b31398e312863e9cc301a41454b7d8c222df236ac74d0da9397e55e89a09cb70ed472d83ba9cbb25441e289389cb7070c0b84c6b81fa31aa293c11f0a4d36c60b68db10029396611b8c4a8f3b08dc3ce4e4b8432392a72bc71b142d395601f804106bd394e1c4838512ad39463ec846c9c9f12cc2f84d5f8ffe1b246af4e4d8e5224ca725c4610bd939264a5845912812b065a584591581391e22c8abc9c8b1e244344e4381ea04640ac4e41961e147423489d09c7f176430a8cd89c7b0484190c15902ae0314558431388ea2d9a10fc21f05060c4c19080ae9c77088411388588f1b1ce43c6823e9c73088411388489c6f184450f4e358c3618444eb4ab78bb2116455b85ec9a2711646894dbf85ea36fa719c03f00861472702c0451c0938c61bc83b505ea0962717c0f501fa212a716c58d13f138ae573899d0e42269a62ac4cd18a938a601f8043176e22ca604c22d1a9d2d7622c8aa9149630245ae4e27814606f40a9802b805601da712c24d0c661822711c229103d3886026815280bf1204586805e9c3f25441f389109c23003400b8e109c3b1cac3988a289c370e64126836e9c3313c45f84d51849a354261ac58d18691c6619886c08b5f16bc38c4e1783e6078c0574e158cba252a6a3c6331a8d384e2d787109c2300544294e0f82ae057408f806d015d219e0068015002e208a2bac8670ae935660068d589c1b164c4f14e0b9b0e2f045694e0987d619f4703c59b0e2d381603780ae994f152c65344d58c1613543024e038d26182a315c62b143a18944ed4e0182de37e26ffc41106f118ae315862113ad37f60d481a107b605d26fdc5550ba9) (ReplayFast.packedGroup 6 0x205c40986671b9515e61968c4703f220522b4c20506e111260fa8e171c55106e36d84690c3617f2206c38f06e106ae0d58dd8879f14ec36c893f16b10f16268884d0d050e8e224844b0a350bd602982df8e5628020edc2950526115a0e9c51b0a3a15a42cf405380a61c8c09940ff81fe03dc40f40538716014a044ca5f010e02ba02cc3391755014e02980590112074c4c583c31221074e1e883c511f102260298059077e04c43958911079a25440ed81d30e6228a40448ae683a7104457b813107222ba473b81c08113104420f8aef0e261a34718405980a60efc02c8af503a61cac4648ae71c3a205405181ef065213cc0448bed13c6169453042018b0215e42838e9a83a7074c57341e18c42287a0ebc6eb14b62eaa0e9c059084a1cac3988e1d03a6106c514405980b22b9a0d3c52d116901660bb8053077e01640eb81a7081a104460e81e10e562d320d3c053077e069c165842502620b7c1d1872b1b8d075e02c85b50a96014c1df87230262075c1aa84110c9e1c541e785a91266287c50683090db60bd202cc053077e04c410081a700b20e44574841115fa39dc09543c18b2a164c254405980b20dfe39588c885bf05dc3958e7484cb35b433a420180a60efc09881d707222ba42088afd19ea2d0409585a90401075e02981d700b108066bc83b480b31cac70e81d300b239da0fecc0f1a2e142a0ebc00f000e004446483cf1025016657884130b52297402c41358cfa3962029c72300a604ce3958a2c80a70e2c029410b8ac2379a029ce1d15ce11ec13284f903b6152c5bb872b00a62894085868d0e26104420b87110b4a227436d88c9131620542798201020604cc3d6837f12661af457f8dc513ba0f044a8410b8d1a1c442cd87130db613e446488150402040c3d68933191a1bac4308863100a292c6908b5f08ce2e6c4ee405388f6099409a80ef01da076c36d84f90a9618442ec86eb10c22e2c208841700a620147148ded10da1f2c41888630e561a7c5bb87230262271c464898b1222205405881d7040204cc08582df0855075e46481e1196a362452e8e0c82172aa42ec86110db613e40858ce50e8e1d7c65e884f0dee1be43f2868308be17ec0fe8abc826b099423d86db0a961844375886314962a8c2308e7f0aee2d7c63981db09f217644308b8b0822105c02988051bda21b43cf87cb106217cc23b872b0e662ddc09888c91316277440a80b103ae24443a081e1197a3624100870f19ca3b4c16f8933085604d45a1447b8e56287a132c053047b1cac50641db95ce014c3958e1d03a7287c50684f917ee152c5bb88c912de043476881db01de074c512868d113a1c442cd820119a6299419c898a83a7043446489c713de231c2a58b770c221bac430886d14a620143a88b7f06be26b47518d3f067208f43aa898b03a62bc4323813e83b704342a5813103b6166c388868d144a18440dc86eb0aee21b46c487511759076e3b9810d09f2152c5bb85191a0a334c4078807100a076c19e833b0ea21edc5258861027a0d7c5518c730dd6008439c847b04ca393a5c5c7150e26166c33e8805106214645e785fa96db34c41834b43991609bc11a8ce494cb02bc5788a6480a738743958a1f00a62b9c2a588c90b5237cc4be8815196a289433e869109e61b642ec86110dd6218443688310ea217e4233852d02063a8448881ef14ba38342e9405380a6387253cc4610bd124fe53c86ea86b73a74294405395ce37cc4be893f0cfa1cac4b78dd7143e28942a585d90c221bac430886d06b6014a49fc4250b5225f457786910e56244420d88c900b2297457847c994960c1e0768d6284c713c45a141d781da152c3958a0d09e62ddc0eb86db01460dfc131893f09f215dc2be858b16da1c3c18386bf085618346f287c896db13cc50686db0a9604c43888d890b9a1a9c062855f0922114c5518a4b10c638dc375430781621b6c4e389ef118e169410089e31b8a042c31e830712a124fe32984bf0ce6287c4a885d90c22372c5c5893313ba18dc2d8426389e61cac50686db13de231c2a580ed03ae2ddc098893f0d7a183433e870f0dd606e4430886d10c615dc2be858b10621f2c3a88a4b0b9a10ac75081411542157c08380210c6e2db4131893286ff23241818b1f085624cc3e48c8d1bc90d6e41887510bf60d6c7504053938e27bc36e85a90a9603b40eb8b7706fe040c02989dd0aaa14a2029c6dd0a962d2c430886d14a61d4402981408e831bdc37c8740978337a44b447658dce350a322cb6d0bf619143b245b180e21242240c5b10e291156240848308aa1d3a520c4ed0b5237ea40acbc1178501662d48513186e2bbc4be84151ab1014e02c80531d75191e0588062834f05b462c81a683631b9c0d8444d88220dc20d8c6f30a6a13e4289810d06720d8c6698dbd0f5e1ed4267844d0f76292c3f783a9075638a40d8456b9a7631b2044c49f011108062cd870f0a32201443086eb0c1a290476b41b18ad606c432382010b3e206469d88149da718dc5204d8998fa157c2e8441b95de16a4464871105fe1a2420d81e10386320c6c489e2990716546414d598d1235625bbc7230e562ddc5164ec78c4a1bac51e8ddc96732ce43754e7795de2b9a5bbc1310e5604545bb437981da16140dc42f592de05dc46483b5076e07041b983791cee08b417a86271a9e)))) (q (q (q (ReplayFast.packedGroup 6 0x25ac0bd839b073a23ac3938a2303b600fc504845511820f940f88441185a0c7458985930b2a2d0c6fa41fd86721b740fe892e88ab1b74497837b07d61c6c5138401130e0ce40fecb7f14a621843758627143500fe01f823319c900fe0b8896b130e00fc1f583f303f900fe0b8896b130e0ce428981db0e4e288c0bd85b50dba0e6c497839d11d60dec4f588c1117e1c6c513858f13b22f2402e8c3113fa21844358a530fc2197c59e836306c204145778ad9016200fc22a476183aa37522bcc10903a204ea0edc17b073a076c475423388022bba0fecaef144d076e2a589fc82f7289440a8a25118205ec4758579142607dc0fe8a090aae33942d481da83fb15e4509817b11d607f41eb8987144a1bcc1f1894d07ca24341df88c1143627f438d858d0a66289c11989d90c4a2f32119c1f70ab62b6c0ed85ad1626110c2048ad90e1e38144528c11184e05720bdca250e52284c0bd8a1a83b717542798ad91856110a0bdc17112d60e1c36e81fd07ae261c512833907c625341f2890d077e27ac46088bf03b61c6c513858f13b205ec119458f94822fac61742338cce27642a98a7510c6292c76389fc83b707f41f1894d144a199c1eb89870de60f9448683bf141214fc6c689fc82f703ac07286670de6189453a886110c61ee455488750e0a163c2bf817b19660ebc0ed85e883fb286c51289fd03fa24341198ce5118210245c48bdd102907f63b4854b02e225ac1c386dd04660fac4f5858d01da20ec49786270ec21bac058886110c6294c52581fc90771da4076858d0a9605c44b583870dba08cc1f5883b0ec21bac430886314a6292c28585110da611641b089d9045a2e9c40a483b9182183430b8625065a27643948a13162e111417f8a628ed308cc4758a250ed207dc2228761066220563938a228ec3230456c8ce48467286c11988c1087e10f455581e714260cb43978a22846710fc4608233129a1d844758e17062a10f23b0c43f0ec224340f887248ed31ca4509476193fa24bc0b8896b0706189c2a586dd0dd6218c607886d0f3e1d4421f81cf13d626fc0768c81027627243b08269060610f23b0c0ed0a96189c0b8896b07061b743758863181e21b43a881cf13d626fc4608211189e0b6c5318725942615e63948a24846724bc4fe843f039e05c44b589eb137e230439288eb0466284c53181f105b624340768383042e1b742a586270dd61d24436886308c21d443cf8aa9190204ec62789c90bba0cec3b08c7b05563262119c92f0e4a23ac10b857913fa15140b8896b070610fc0e789eb137e230421e8303063a2e2448686dd0c4e1bac59b862701da15141c18d4f153608cc1178461189d15e6154843f144610f4065857906691c9621f88c11c2e07dc5098569144610f42bcc2f30e261c945134569863a10f2189c5dd045e0a4c3b4417182e22892132c445087e1014555424f8b1a39fa0fdca1b0c4e24ba0b8c17113420e3c460871b0e521c9c5138a131446101c2bc840d06e607ec1278a6308860cc440a424f81560bbc09581f7188d07ee0098cfb04b105c64d0838f19de10346198171069a15a441d822704b20bbc21e417193420e3c6778373081a05c41278ea503f624341f281ed087d07ee5128cef143626842068c8d1b7e0c4c49781711916261c0fd800b11d60e3c6118c3313fa27ac4df88c1117e05dc076858d02021c6c3938353144e288c1f18b13188e25340e78217149d05c664689a119de1034512825905fa1c6c3898a2682170dcc7528c23155610ec0fc8b4118662c841da8c0d02e229f4151849f0216099416c4c8d991a2892677ca251342101c672c71b144d32364d0838f11821c6c3948727144e284c2bc8a22862726846368a270626155c3908a1286272684460838f16b62f440f9812102b601bc18949a193421cac5124bdb81ea2f6a645c3d707692cd61ca8b40960b0f8457e81a4958701342424151865a21bc5368adf088602bc0fb8151160a365228bc5190a2e041c7284765870e1b6430d84690ec926e65548875166900fe4dc8237007d0a1e0398635050d15ce1078215149113062b98ac2806700cc260846498db101c75e477b8ef638fa62cc445087a07cc55c49cd8dea0eac585816102c62732628cd671ad130fe0f984448ef7199c3bd4c378a0213fc67384571d5d050e0a180db19dd30764cd891b11b226844cf853f179f0e346e54bc38c9a082a5d6c2f70ca12e6e2c4850896bb043427c8861100a146c42d886d0ea2294c1b28b7f045e08dc11981b718aa11b402b8d3d0fa52bae19c865f15d508063148c0f1552292c5ae8c5101ce08024e2c0ef13892e2e30f8e9896ef1bcc5e64a6595e2299438a81c5076d1d9608688050eca3474704851c96d733f43824b4d89e21afa5a1c0a30b5a065c19a48dd9b9e2372594cab91b992bf61f08b8905362ca257bc62119fd2bd60768cce8a7303b429c4ae98aa21baa53ac55314e9298638d89a4949f0f1c33386f30e0a21f43bf87a7187e293c14783050569297e24f84a70cf1297608b80f502a5213e29984f918ee145c0878e50843f091410f484d801200bc0978cf8805b00b46964817933e24ec10b891a8ee70fb4655475f96d617c23a0caf5134a24ec1e489728def20ec33ac6111045193e327891b071a2362327c38b07122342323ce5f133d160641d882310ae) (ReplayFast.packedGroup 6 0x2a6464872911720044003800f0e36207c025852f195a22c2050c8c90e4e231439588a10092011411580a111260cb414140a18152004444b849f054614dc01f83c114be028229bc8c90e4e23140088007001e1c6c40f804b009234aa1e0c25f077a225c464872911720044003800f0e36207c02585f30c3a22f42c08e3f0a5e32b41e0422b8022001c29b825f045514de10683bd0152004444b849f0546194c4648727118a1ca445c8007001e1c6c40f872b114201240228893065a22f452f809305120284353863312fa00fc1e08b10877b232439388c50e5222e439588a111320114023837b0779127e003800f002223243298727118a1ca445c871b103e1cac45088990dba012c0248045008e129c70186890c9a00fc4be88bd012622d4248882514a602844fe83c1077b0e1c1c2888b112607dc1968a2702a60d2c22240a18022001c00788c90e36207c39588a1113202a405380a106722ec420083bc8923232439388c50e562284024804516223a041068893065a2a5a1e0c8b511921cac45088990dba0044003800f104a2aa4529886313fa14dc375419794de2182049c011000e003c3068092829f012c022860d09221b041968bc480770044003800f0076216439488c881271bdc346867a8077226436e804b00920044003800f00760f0446488490e561c6c450881f13b2380c76083870a96024c37b86ea812700ec2ca80a1000e0f04464872b11420044007871b103e1c9c462884913b23b040a780930d1225f445a83e503e215dc44c80a710c2218c4028a4b10b626cc2cd8dd30802065a1bfc54b070e1d945de414f8d1225f445a804b0092380c01f8899008a0c9c5f68a9909da284a01dc03b118a1c9c464403b801e127c00380110076288c40f85a51ab6144c4b585d106fe22844c388cd064e11140a78d88893f127c01d837f1142261c4b580a70022001c00784a9011e23240d2871b0e4e05d440f88c5080223fa24fc03b06fe22844c3896b11321b7402580490022001c00788c90e361c9c40f88c51c0623fc193867117da1a2401f8401088a13b44be890d15120dec45488b5067214ec50d403b930e25ac05380a1000e003c2b9849f02ea00ec0d284a10125127e4648727118a0044003800f0e36207c39588a1112e15cc54483c90de6261c4b580a1093e169404985d31ab606940af857b07d630ac220457b91320ce41d587bd0f622eac4ec888a8077232439388c50022001c007871b103e1cac45088970ae62a241e48899130e25ac2da80a7095205d42738c83034a324c26388b500760fac38786bd065a2534449403b92d6175c29788c90e5622840088007001e1c6c40f8c93116a1c9c46288990ae62a2419c8987119a1b740258049114600ec21f84411a560dec0a7832d007e3b044498c7f0c3a32fc5ae86ea8ae7232444b898712d6233407185b502ee226436e80a90096012445188ab00760044003800f0e561c6c39388a1103e23141198401116a10fc2208d2b06f60c0c196803f112608dc30e89d9197e2f5c5dc88b1035a06e41518d4f13fa16242bd863d067a15ca4c3c8c90e560f94450496b8152029c0508011000e003c0f581f112d63b02466c8c9119a129c25080a701420044003800f0e561c6c39388a1103e23144c380931bf9261e053800f07ce23fc0d1840102e9233644c86dd014e0044003800f119a261c544833906fe22841f381a3098205d42e8852f11921c6c393881f118a356c1938c7d144a1114454803f06f6186c50dc6eb10c2294c4fe48cd8022001c00788cd06fe212a466c007001e233405380a11436024c1f28dd2944f0124022832d07420a0a512c68d1645286e00780a7093e05d41f281a2919b02a400882a306fe228450d88cd14471c6c4644a1b87b62f5a4c3c3e1130d284e4548c7f112528262bd8ece93fb2264008837b073a0e6c7608c43112527ae02280470aae07dc1ce815a87ab1cec1ea41a78096011c27c81a693b307a4022804701f626fe1ce81529343353c059826c930f06a40d1808f02de12a23e0c05d18790f563e083d48b6f216c08685b68a6f22c402280470a5e14dc0ad81f71171226644c80a9014e02840248011000e011c0078ce91b0e3b041c7896b9096014c545494d834632fc5dc8383036124be3898715125e2ebc1da492f802629f41db490d8c1a1aec35c832309da2f22475c2ff0d3922fe026828290770fec1da41479c2e051c55a481580e60e8414547698ab22efa0c4c18915f90c96222843f064a2ae23aec3fb166915a61ed872503da2e2455c85688e4b10fc22283311571163e27880a50c6e1afc6b8826288ab2b7c70543f197122bf414d818b05a90fbe27c8a3483fb199c36341fb87d60d8a0edc9b910c500fe4d0803f0e49074e200871482f7189c574403f807e28920b8c1630eb900fe38d8a270e4e288c6b981d3130e0f5c513817112d605ec1cd839d11d61c9c51181db007e282422a88c114c611041988a6483a7289c0b8896b02f60e74475803f141204340ed85b50dba0e6c497837b084a27ac4df88bf03fa0fbc1f881fb0dd621844368a53100a1d442c781d300ba04fc09e81dd01ca03ac575458f82e225ac0bd839b073a23ac3938a2303b600fc5048455021a24bc1bd80570ec204fc48681cf19ba163a0e9c76318aa20740e941fb82f60e6c0fd458f82e2)) (q (ReplayFast.packedGroup 6 0x33e44f583729683288c4d94b37849a0e545d389eb11692cd61d081e908852cb634a869112c237e2594c3a117412c9e0508712964b18c44b086789647220443d82bf02d62a6a58fc11d18a10bce1798334963b285c1df83e507c624244a4858d0ef52c6e2c68bcc962f085c5b24b1595de2c4e0f189aa95232a443754b0581421c42580c477045512064df8481015d148e291815a929b39744a64aff948a056a0eac141027a07545b84afd930e0eda578c60d0c2218c2577cabb15b710f42018a4495b322d403689ea958f27ac2214455880e115255dc397087e111419889ea957304740574ab3821a2c02555c66314512a9e1fd8d75019710fc17781bb019602ba54fc32b177519de009829d0596396a132c2a90ced001e0038264828f001c0a34189800e0622192c007064915a600385688e4b001c39243f1800e0fc2085c00702152a6e0038b0482a3001c0a84449800e112254bc00716512a2e0038afc94fb001c7594a6b800e3162044c007011129960038d4094c7001c75a4a4f800e36ca455c007115529160038e169483001c7074a37800e28da51ec007155528ee0038d8e9473001c5ee4a35800e368a34bc0070d2d147e003851e9467001c6d24a27800e369a512c0071a511a3e003868e9447001c5c44a1b800e330a31ac0070c69284e0038b1e93fb001c633487b800e21ea227c007089d128e00384a2894b001c2524881800e220243bc00710ed27ae0038bd093b3001c55949cd800e2bc24dfc00715b126ce0038a6a862f001c18b47e3800e1f8a4d5c007162513de00384f6930f001c55c449f800e127a057c007015d25f60038a3292d714ec5a4494d878e273248fc385042e1b1a486c54b0dd523fe2358c7487c3292c6078a0917f62922160cc9d13fd063600383e1096e130c046816b031a21ec60f82d914760a6c16080ae8063255c47b803112d9212602988488b6318dc27885b091d7166c38648cd8d22102438b48c9970e1c12462c6cd0da62e022f9c5f311d5163e2f9858e8d3317cc34c47f78be61fda085c5f3021505462f98150850f17cc60e403f850e00fa323c5f30c8d00b62f9802c91832c9c01f48bd9b3e00fa3d6c7ad007d22e66bf803e916b2dcc01f48b19c4a00fa455cd51007d22a62f98dda9147386401f48a19a8e00fa44ec5f316a5226670d803e912f2ffc01f48939be200fa445cb1b007d21be55d803e89ab135401f48138be636fa3e4cdc3007d1bde6b5803e8d3b352401f4697965a00fa28fc51f007d1a4e2f98d188d1f2bfc01f468d962a00fa343cc49007d19ee5e3803e8c772b1c01f4639913a00fa31acb25007d18ce664803e8c63301c01f4617996200fa30acc63007d182e48f803e8c1326ac01f4607948a00fa302c5f31791180e5d9803e8c032fc401f425184a200fa12ac255007d092e125803e848f091c01f425384a600fa238c471007d1606347803e8af7180401f45738d2e00fa29bc693007d12a6343803e849b093401f449f8be621ba23bc633007d11d631a803e878317cc31d43bd8c6200fa12dc5f304b509662f9825884bb17cc12e42338c1600fa115c607007d069e302803e829f182401f40a98c0600fa053c5f30c2d0286346803e812717cc23b40498be61a72023c5f30c7101162f98474807728e401f40119abe1422007c4010e25001e44c8011000e003c36e88c90e561c6c39487271142207c45c88c5077a01242bb803b008e12a425b84bd098621240a78045037222d44f585a90152069c5b74047812601244648727118a1ca445c8011000e003c38d881f0d12011c35e85bd1969011e4648727118a19c424f8896807714dc01f80a70076003c0248b1d0aee0ef44648011000e1c6c40f872b114220d42b788491ab6069c299804b15121bcc1e5804503722e0432983c0808b2324395872911722284003800f002200ec41a8045008e038c076888b03ee26fa049c8c90e4e231439588a1064e0c0c29b803f065a224c44b8899077a08dc30a88bc80970f5c5534049877a232439388c50e5222e40088007001e1c6c40f872b1142012c02480a10126204c193822b1c061a3451286bd09ce12a2115c0450092003c0088007077a024c40988c90e56228411588990dba15cc3758a99112621844188a530e4e231419380a10e5222e401f8237046622d42bd86d10bf6106c33e88a909da1af22bdc3bd119208ac44c86dd0ae61bac4308a53008a01240078011000e024c409872b11422a644498233116a00fc1f18727118a0c9c59889fd07d610f22b9c8c90e4e231439588a1001e004400383bd0126204c19380a10e36207c30683c1180e2302049c22b0a6e024a115c8c90e4e231439488b90022001c007871b103e1cac45080a915b607dc4548d010455024e049803e846700fc464872911720044003800f0e36207c39588a1113208cc5778a8909230fac65543c191921c9c462872911721cac450860d0c3a186c44988a9065a2a7a049c8c90e4e23140088007001e1c6c40f88990dba22f404986670dd628f424840a18142232439388c50e5222e40088007001e1c6c40f872b114200ec41a88990dba012402286710ce612a445e80930b4a28946ad803f077a2a644498237079e22a456d8ec101521bac43187c9109108ae29d88b4814323240088007001e1cac45083bd01420e6c1ce85370b02) (ReplayFast.packedGroup 6 0x1ac18f83d90736285c38d8a19080210f214cc06b07ce0fc454586730ce23802089c06b15ce26741f38113073628d2104c7b914a60ce41b083a9045a0a34180411382262b9c4ce806b07ce0c7c17b8a2307361112089c06b15ce26741f3831f0736089444781771946044c21d8a17059e021c4df8b5282270f9c51181950531037664f8112810718dc6b7406b8106239c035899d00a627e2035c06b069203741048371080e20ea104c0dd0412040450b871b1432028431c832d08ee19ec59240dd81ba260c104806b01c6020c47389f90a96040450b89490c66259c38d8339143218e4196844d08ee328c31886530d2e1ebc2f546398202259c36e820913f2252450b892b0c721a7450889ab0d1e199c48f89d48c67285c104886e81bb040450b83d701ba0fec40a8b5281bb18cc06e83d7142e27c45eb8b528c6703746d4896710ee1b7449582090106239c4fc854b0202252450b89b7116e28444c88667042e247c3c289d50c660ef40a748778106239c495838d13f2152c36e89910dd50376104806b01c6020c47389f90a96040450b8949089a11dc6518a1107a6163433388c50d2e1ebc2f58c211c7603740258b528bd7285c08082090106239c116824d12ce1b741c383610e360fac5938a18841301ac071808311ce27e42a58101142e2524454839b142221f433386110bb2260c497886314962aa434b8ddd0bd6242465189d5041a18dc6d68c210412090c43b492f90fa260c5088611125e22a41cd8101065a1b6404188e713f224341c38d7512cd21f64a48a1707921bcc454806b13f22844333887d145e08341108b11194620a461a4a2f925e22a41cd8101065a01ac1418c210c6e2e64222487d8c22285c4a4892f11520e6c03580e30106239c4fc854b020222dc116887d1212328c72b82431432288c51c487d8bb2199c1e486f30b1a1a5c6c58bcd17021c14462883308c221f464b82930426080a50ac22d184124be1a7806a91531b6404188e713f2152c495861d142e0e34375886312922aa471f8a108d2f21d452583d302471634464406b8106239c4fc854b1292285c5088667142a01ac5e7892a80d7285434b8967071e285c4a48a110cce27e4080832d125e22a458889d5041a18dc5278c21051636b4055824500d6048c42c492f94221a5c4b3838f142e252433389f9105221e44978d5716a5285650b869712ce21be43781008d2f285c4a48a110cce020c47389f90a9604044db88b70dba0e1c50a86971256264410b891f0dd61e144ea8a0511162d4a34bca15142e2844080832d0c0e1a5c31289d50d1e2d4a34bc101065a285404188e7070e1b7450b89491422199c4fc854b0dd6218c43a892f172e083436389d50e361a5c50c492f942e0efc1f2892e942b020c47383870dba285c4a48a110cce27e42a586111b961bac495886307362aa443a8b11041a0d4c5c783bf125f24242c68a2e8fd31fa413780570e8520566b98b41125d1e1636e838d1a96247c5ae444d8442091c23b8c2085db094c64441518a4a1c5c02280a08203081c50b40138016004c0808b968107284450b820705da285c4a4866702a227e407d89090b1a03f407a885901c6020c41d844d12ce1e144958ae713220e1410b899d037226e450287af1116295c4be8c608f0b285c1cf80730c6e2b5c1968b6485db285c4a4866702a227e407d89090b1a038c041844d12ce1b744ea8c05123e1164495851116062bba0a8c949142e2844333808305da0544577883b073e2b8458e8a1682a320ec176839f15c22054041844d12ce1b7450b894913ce26dc45b887d10f21dfc414872702a228545b98b6f065a26fc2ec8b1115e629b459a84430bd2084c4c180af1212073c19c86f305b61e144fc85050b1a39c25b9c1f31d1d205630686110c4a18844ea8a1500e60cb414488a3049626fc53680ae82a321e44148ae105da0e7c41d8a170e4e28545b98b11041a054431b89d5151a27e20a8c32d102a05425b9ca170e4e28541968477164e26fc451851e96df285c3938a15065a2c1c23b80a1164e1afc4df8431019205725b2c72b13392c763938a15065a2c1c1f28e2d12112c1e51c843d03e626fa579c3d714d52bbe1cf8a170e0a28bc37987270e56260c50a899d065a29aa517ca170e0a1bcc395898307ae2672176c083142e252449582ed121228444c88667042e28bc3d78e2d137128be50b89491422199c3938a1515ce26742268967125620ec36e8a2f15de26fc19888a313aa247c4fc4aef942e1c9c50a883b164e28be4a4892b1422085c50b866713222b9c4ce839d089a259c1c2883b0dba08dc71f8b931b9625f441783030a5e1e7c21e826d07ae01344c1815906722f924bec3eb08022cc419c898285db2b8441d8a17073a07a41f28a39040f1c9c50a40839076252450b83bf07920f4c5798983121226742008b0713ea03ec1ce89b317ae33d421d82ed040e0a8c71d897d066a2ed4041483b96a6285a226cae10726285c5b28119023a2dbc51786f30dda260c50c83fb07ae1134742883a945f252450b8b6f12120f4c5b28121140a04741c989f9145e28442c684f90e4e199c3828b81142a21e407189ab0ffa142422c89d515de0d4c532892b163a21be4378b5295df0e4c1a68aee96df109450b8b0707ca1c9c4fe8a1496cb285c1c98c8716a71c6c50c4b438726))) (q (q (ReplayFast.packedGroup 6 0xef4276888b0926359425e84bf0b92171c35c86c10b561f8a180c30109970f444f94301899627a43e089cf0c4a278422c84cd08fa1f6c402886f060221dc27380a109a121be4f084cf13ca1b6c67944d18b2a384c65a84d08f830c0446e89ee8603231418087c113d227844f784cd0996189422c847d0fb61f84395871b100a21ac4ca89f310de028453f892286031f044f489e1099a132c36186d7060227cc4e780a10c4a116473d8c5a8f8327a44f084cd099618341de8477139e248c22c847d10ee1f6c3ee87e1100a292c435886f0d861b1436b87c118b614244f986530aee02842e686bd13b21c5a437c9ef13c221bc6188ded07a21cac470838513e62654636895e91cf16542e444f789ee172246ec72909d9231646289ce86030ef424d8499092e027404d80990dae1b6c4f983011165222e1de89e10936126424b809d013602642998543111622ca462c87709da27bc1e8872b13e6265405086011356102c45bc5a90e2d22a623885550919222e238855509da1232440c6ff0a1121f603585a9135521de39489ee83c718442ec81e290df1334265838d09051f0624d8499092e027404d80990dae1b6c3e089f290b30e345aa484f89e626fa41dc5cb019a172240ac59519691f1e27686c08f831654459478d8b92171c0df81f90f0f02bc4d585810d7d19162ad81f70b8d000e00186448f0b0f1c4a6476587062d7239bc38315d51b96373884e8d3b1b9475d46958dca1e1a29ec53d0ec91a3630f87c08627084c189404180821e32103c3a1040d00ee1d0803a8c67100440a45eb872e2c522ebc6e315d91756371896a879f184c1e743498c6e0d222e9c1bd1a5d17461d08b728b6b07cc54f4007872a001a224c0a5089115762da855c8b2f16d42cb406b8baa01aa2e7c5cf00d517362e9806a8b97174403545c98b9a01aa2e3c5d700d507d60fa806a83f307e403541e583ca01aa0f3c1e700d5168e2d1806a8b27164c03545c58b9201aa0fbc1f700d5170e2e1806a8aaf155c03545558aaa01aa2adc55b00d517062e0806a8b7f172c03545bd8b8e01aa274c4e900d513ce279806a8b77171403544ef89de01aa276c4ed00d516be2df806a8b5b16f403545ab8b5601aa2d4c5ad00d5169e2d3806a8b4b169403545958b5201aa273c4e700d515862ca806a89c7138c03541eb83d601aa0f7c1ef00d5154e2dd806a83e307c403544f5936635cc51144d1802e005400687c6829f11c40a7448981c6342a241c62f0aa601742418e450dd5121e2ff8ced06c90f8626884cd0996176430984591a3d0f4638d89ee86930cb459442bd8aa62d2214cc53b15d9078e26684d10bf1044e1ec8881059d04061ec81df144621ec6e840c3857a220203cc79f0c2901ae08080c3069201e44fc88e700a626744848a1700d6288c5a980530d3a2672035c9f917fa0a644c1834900d60aa403c88e700a62674668832703c6044c49589e7136e395c50c844107d6101c4df89670162228c36e833913aa28444c88c3110c2218c5298c0f0d450a664fc88e700a60a621a4c34910750a6603582a900f22674668832712120b2c14c8ca307a20f840cf81a902de165a1f0c06b059602340438859130e23721e8c06b059619cc0478b3f033e08a40b68858869327e4473806b055201e4029899d19a20c9c4848a3b07c2259c1a483d087c3014c1c7899c87a327e44738053133a078c089892b0c3a1b64486886110622014529806b064e01e4484897d046e33742fe85fb14460a64233867d119a260c2cd833910b60d9450281030b5e14ac34a8b2d1bf2158424484870ce6304463443498bb2284203cca1713f2078c089892b00d6163403c83bf07960f444c1899d064e395c50c80810802239c5fe8b27087a03b436c861d071e24344b3886110c608dc0078831149619f474a407993f201e406188e6860302843464081864e0202061ca170e3628640358a170e56267419383e301030e745834079942e163403580ed00a6152c4ce871b064e0f8c50c83010c1a2844040820d00f20ef405089d5001e11644c186f31b16194c06182d880f302041068a170b1a03b4180860d00d6014c4ce83e3064e152c0f186d907c21bac03c886305b2292c43a8653119102065088a170b1a078c07683010c1a06e4502854b0e362864029899d022624ac03582a913ce26dc3a4845f08c211644ea888b0db20f84375886d10c61d4452589b91902282432b87370101030e3068a170e362864035832700f20f841de80a10d7a030c1a443e183c6285c38d8a1900d60f8c193811312561b64375886110da294c3bf8187039e27f4220897d12cd0c062a58053133a078c50b871b143201ac19381131256279c4db88b7142226440dc8a05060202843188e1312c239e2180c6d90bb21bac43088631062292c43a8511119212c4329865707c21aec1188c3883c70dec089892b00d60e341c4838511ce26744b383e3060221ec0f18405087d0c064ce806b07c62b6c2224207948a09245a28ab480772b6401d4113942e081c035822515ce26741cd84f5014a17ac41d8ae7133a0c04089806b063e18cc1f18a1b002618e605f82a68c670c7c58381f300da0b3414586b301a117ae41d8ae7133a01ac18f84f507c60e6c16c80bf143513d641d8ae7133a01ac4df84bb863e0f8c52c4349897613d2180cae7133a) (ReplayFast.packedGroup 6 0x2ec22e848493c3022416080890ca60c9c27283bd194e238c1ce8a1119b51396318889c81230224329860d13c227fc27280911bd51fde0f381f910f626fc21e47e98cfa3472168c927044a12ec18f8195088902265008a3f0fee28043f481c512fe0f8c52489ff064e024449387290e36280c04088e3071a27b42038409137e102c4b181f909e60ce436e82d117da1b0452980890c1a2184452c8a50dd527b619384410fa227c2168c3eb137e2cc427980a10d79065616c82d1017e27b2048c32707c608941cd888f05b2336c01780bf032a02423fbca010e4e1fda31cc52f0c7127b60de89ee8fef1fdc50088e787c628fa3fbc9ff14021fa447387f70d7a1ca427347f78942071450087e905f2023c045890513da27cc1688a050fee28fc39489f8940b281450049f3838a25fc50083cb0de608344fd89f3140b028444e49f380922c443958829133221e44fc85870e0927b6348889c85f30be416a48e793fe0c9c51f44e593f618946f589d1064613923f4ca0113da1fa231cce6711cd100e1268b3280270c8c11283e3099a27f425d801313d6100c31c449987d20e3c24c49ed8e36280c39489f30b4a27b43958999140a27e2570c47117a92b6e2aa85c895b3280c567c71b1401071650081c511392aee4ff8a498e4e28020e2c1c514921c5254fc61113f529ee51f8a0094db0c5c35e4a5783ce07e405741c59402227452b870f07ba0edc0e28a01147e0f7443d8bd717e60a6c0578a598e5207e252bc713149328042008a3f8e56266251ac9bf11391bb63948a008cff13b424940d7808a0e1430e86d91402035c44e8a350dd5035e4fd85d904be0f044e88385046e187436c88af10c2218c52988311552396466c867d128a0c9c35d865313e631ec2f485631c26280c376867f08ae0cf453780d706c928d64e8852f0a9a28be2ca8524944b13cc0354a19873a110c5088a00942f08dc02e868d171626f410a830506160962508c72903ed1e560f88440870708dc19c83830d1a1e541b04a0583f2281448285cd140215dc035852f0ca60c9c4fd8a110e36280c5f98b0512fe1b6430883cb0de628fa508c37b19b528160f885930b9927e619389bf13e20f8c22049f38ce619c443849f1864e079c0578691119a16942dd8bed0d7a19cc43848a589e614bc03585c70b2a16944fb85990a7e14ec04588e3114a27424f7c2f7015d27b635487108f8f18dc3e349e98b2a1c524f3ca130d7d0c961ec8325087a07e44c349e18c4227ea4eac53f13ed26ce0518b1e8faf1f5c394898311e2288431389b30e56269c0fb8c1b099a0efc1f183d707ca254c4c689130de627844ea89b509da171c03585770ade16cc3bd80a30c6927564ea8a2093cb2c6c50149e18ab627565018b1b13bd26ce3eb8729130623c429789b3140614cc50789b5139f1cac4d349b582420e5c0fb815b00de27ac5ad49b3936a277a3ebc729130625c41c2872713661f5c3958a21139e277c5a58a02939f23c451584ed1406269c0fb852f0b8e15dc0358533141e16ac1ce89ab15e6336c222898d12a627261df89b78de61dea4d9c82712e20e144d989df186226d62a38a029367209c4b883850e4e28ac394898311e213b42ad83bd0e56269c0fb85c700d615bc5c289ab0b56283c51086270dd614cc501498398360e344c1871b0fae280c02989a71442189c48686c50db6209c3948a0f071e26544ef8459133a244c2c680ed0a121d2440182170ea2254c5ab81cf19b526761f281f113f9265627683bd0aaa11c43c388a90b8e124c5e98d6493230954206478783f2079c3c349838a96227638d8a028faf187444e86ea8b3f03b4086885b176e15e42cf846d0fae20723e8c1f906621102231c4630fa21f9a4bec827102a2fda3f4c72713fd026604c87e88f0b02643c241d5813207524b5c099186d1cde04c873684030264100459181321642001c0990005259e04c8ace8fe302643f8495f813229223a7c0990e9d253604c8e9a8d3b026434e494981323aaa02dc09900b524be04c8cb288af026422b4169813205a239ec0990e7924ae04c8d1692470264673476781321d9a484c0991999077604c81dc8d47026435143f581320fd2470c09914f5195604c8654893b026424e47e581321f923f6c0990fd91d1e04c87468ec702643b1409f8132027a462c09913911f9e04c87e68e8702643a148b38132313a445c0991751096604c8b70840b081412c487789ce171a3cec387037117de0fc89ea8bd71b5c1c28b79070a1e722a7c0ab1369133e076838d0a9e2432266c5eb1575132e277848e8937021c4c341238796048a24cca25092f10fc222840510f50f862ca8b0487a31c9c4d14301900a294c36e854b09f20434537851b0bee0d920f1c72b11dd027646980531275026643b80988137079c057409986021b6426684cf13c20f444f285331a42126c04c809d092e126404d81e310150f461e8859509950f46180849b0132027424b84990136278436c83d1139e151c1f08c9a87a327bc1e8872b13290f462aa87c107a226fc26541e38fbe078c64d43d187a21c544f9486f8aaa01cc0fb815b0886047c51e47db946627ac124840c8f8313bc0fc806a89a30e3c1f18a36897b20c4430890c860327bc180872713d90c064f0849b0932125c04e809b01320c0429785330a86151c45989cf08e2)) (q (ReplayFast.packedGroup 6 0xf5c4c686f3077e27d4489839b0b1a1c1443c88290a3e28ac29189df00e61564508815c8a47188c2a38b1a8a3f35ec1cd808313be2a3422684771cc2207a275c0f502322d0a272c61b0baa11a468d44b78d3222dc51e409b8aaa026a22ec5770b990b7e1c783d713fa35d42e989aa81ab16945824005940228fc500889d01aa0b7c50080d715760014050845d1356102c38b87290b51117605088e313f62514394838308ba16547098cb50e2e21c451a84eb182207e42e64383870618c222ec9f70a7e1b6c050860d08ee0ef4375892713a211cc436821700ba1e7c136841b845a08ca1c1c0a112c21afc33c84f3137e225a06aca0101ae2aec00280d508ee0cb438d8a03014218c44b08679196a1824301868f08e61ca42ca40d5800a251455d8a01073a106c16f89fb0cce035c4d789271bd6085c1c189630dba1c6c50180a1090625fc3798a11067228e439484b714320fac51a80b1114613cc4e886bd09ca16544fb853b0dd621844318a530f722aa41b18361075617c408880d508ba1cf2272ccb50b9a130c33c44b7935610bc45b448387ae18ca20dc3d3079224142b4897e87070e7450080d708362aea16fca0101ae2aec1bd82df11c60e0c493838512c6106e31a833103e6311c44e4383800a2aec06b8a0105be238c1bd8477065a1c6c50180a1160e18c44b08679196a182444b8603137e10c4347806d0a3e148c23942df870e0e344b189271172101c44e412798121bda06bca7b024e238c06b89d115760b7c297853f1cce27dc04d8ad885eb079c2d5806a813713b42ca87c1119a026c03542df824e238c16f838d13f600144a28a871b950b7e09388e3124e2b6417a838313320e6c16f838712c6311c6c28d45015e296450042df81ae274455d82df0dda13b216fc38313320bd456c8abb01ae27444938637024e238c4fd86110db21b0435f82df0ca619f41e78ae90dd614bc29f89f70b2a18e43e0848117090f3e30885d90db221844318831155217ec588820d14290e0e093838285eb249c09388e315760cb417a899885cb0cbc2c741278dda049a16fc6371611049e0938a7a858b21b4431879f155233c41384127940227ec55d80d713a2156c27681f70b8e01ac2b78127124e15dc16289ab0b522272162c39d000a25145798445139225fa093c637065a2e1206bcabb08f20b944fb812712c60b7c4cc80d7124e0cb41cd82c514021bb42ab81f708860f3c03584f314690f3e2ca889c858b28043948005128a27ec093896311c60e1c36c8a7510c62aa45008667058a086c106886114a60b7c4cc8abb08f20b944fb80d7124e0e6c1968045135e050c1eb871b12fe280c19c89e9137e0fac1e74143888a0d4c69381430b8614b21e7c0b10d390e0e17a88e286d312dc03541278db227ec0028945024e0dec1c783910726266449388e300ba29d43cd8e6c824f049c53d43578e661652093c2e513ee2aec56c8c87024e26ac6238a010e5216540fc88cd14650b9623c89fb0bb214ec1728acf14060b7c4cc838f190e101c081840d045a106c41b87ef14863902172cad913f6258c172892708d214ec1b4822d06ae175443088630a7a2aa4471838314f50ec610d845d0bd90e0e1cf89fb157600144a2832d1402199c1628a19041a3a9c51a4357845a258c28989fb0c222aec002894506f60e041c383571332238c1968a01160e199c1f2872903ee110c4df840b09e601b42da8283109a083404a8b11098e20943f486bc86d327ec172892708d214ec30885d9157600144a288af079e106c1bd8381070e20e4419899911c61efc554832d14022c1c57986670e520efc4bf82c503ee1bcc19c8d930436110c3c183eb17c225aa172c385046e0f3a056c39b087a10fc0568a3c85ab0f5c20080ba85a30fac218842f02b60574081834b1aa60da2160c40b137e28f4120c1f9088907164f581f9000d04d60b1816512bd02ee1cd843d087e079c51e4089992a101c4c88a22800b28040448005147e0f8c1c7849705820c9c21e8a5913d5024623980a880b708941c8824d08ee0c8c142404f8b521c52002c8e712c602241608005153e28fc02d83eb009d016e02d889c809f0c9c0278091000a1b740e2897f06720224329819519b60e6c1ce892711c61c6c5988a0314a626fc4308a6715d22292048c0050dba07144bf83390112194c106822513f60b0449383850e561c6c4cc8a0307c60c9c04088e300b60fac4df8383166227443d984f10fbe04d435e405b8e5227b2002c1c512fe1cac4cc804f000a0fac1f98a0301122c9c160404f87c60224329837b070a0b42002c089193a07144bf80050796241419c86dd135e0224395899901222784375886114a60d843dc83e30de6194c15489ff064e27ec27286650cae11dc4938b3d045e013c1d8828d052e0b543d2808f093a158c438871b0c16280a027c1c512fe0ce436e89af115e0224395899901222784375886114a60d844ff8653064e139423b8927045e0ef44e889fb06c621ac3f083e3035e035402d871b1406028404086bd11c6136c5d58483090a11bc22e87d8800b07144bf83390dba26bc45780890e56266404889e10dd62184529836106c621ac3f0886d0f3e1ee4379865305520ea41d581af01aa07fc1728641000a0a5c3d187a50f1e027c120804f0e4e27fc19389fb09ca08641de827113a2) (ReplayFast.packedGroup 6 0x134e289820703a20e6426989eb00da15740ad44d3969e081e1dc8249040d0ee60e8800707320ee451e842f06ed081e08e836d15be02ba0e8c1d1040d126e390881e80770e6412688ab00760a0c0368634807722ac01d824d073218d405288b909d608841138b33080e126a25cc71f0cf1126e252869b09a90fc639783cf8e4228aa1dcc3990506081c1c8c06d158d0d660fa81e5015d0c660fa84ef00d50b2e2e685cb0ab6134a0a7c247029d0b0e0de80ae857f17342e584ed0abd0a961ce80fb087e11140d181c313550a7e27685c684531e1c2e641fd8ab630520eac4ed0d71043e280810f0a31074618c8a44838b2a0446c839b11a1063636983590a31062e0fb844283130e5419681c50879044e5f388f682031a1435240ff821a04243a182590faa23fa06fc22f03aa2314072813f03a21cf2061cce11d460d84082822f0e7100b607884610a1e392a014c2cb00521284253829f1b62207c0468229022500a61ec802d1646030c0c48029099205bc54d808715f900a6165808f034a05b40b5881f006a307c01482d9053612e406880ae818700b41658dc11516062c0b68e23020100b61ec818d151600b426184c90ade030c2ba849b033d030e16580fe805b063454582cb07b2030c533898703fa0ee415f802c8187109406f818d07b20ee416180c2831b05bc0c684c881870f6406183f1054a10ea0c6c2cb02da063440f42a5868a067a0fec2cb05b2023467a881e83831f5c516410b8432311206fc2cb134e261c04383fd14460ffc43d83d901be0ecc0b6816f103e307c26440df8596269c1ec802d81fe067a009c02d11e2004c017c0531405004e0fe89a700260f945134013934e28b400981fd07220fec45a83d7005a2c843ae837104922b540e080df1af6207c085802f06a5004e4d38913131a358439486f303fa1c9c5158013054a0f3c4ef8953144218944f243cf865a07f41c88637166e13b43e386bf0c9617cc5c88048854b00b45ca88f083fb280c01688f10a96288401688f100a6269c1cd897103fa11644ef8a2d104e0e1c1e788070eea218c15287290dd6244c60d86110a1a265443c8a0f0ffa0c1a1e7c971005a23c40fe8459070e209c51689df0e4e28ac28f8611079e243228fca4b005a23c402989a70a3e244c1838a0f0e52265228fc32d07360f9422286071445112637983c90e090f3e0fe845913be28b401688f100a611241e786530cce197454a8a2b0e521f1a1e7c02d11e2014c4d3872714560cb41e7867d11ba1afa224c637183507f6516872903fa218c152891308921ff443c8775100e00b44788053134e0e6c286c58d00a6269c4b88387104e1bac53a8c1b0c1a18444ef832d09da26543c387c7141e1114329859f077e1bc438242a5805a23c402989a707360a92224c1fd10c600b44788053134e0e6c4b88a2d089203b448982a587ca1ca460d81f105491126516802d11e2014c4d3850d0a222a843628583141e0e1c3758a75183618444ca89de83fb00b44788a4b03fa147c22489128a3f2aa4525802d11e2014c4d3839b11960f945168ca90a3e038c07780e706a6223c10689530cce17bc3678b9b125d147e5258511154615dc2c181f10a3e332c515451f9552292c310865d1aa907f6525802d11e225c42248913104e0e1c0fe444981da147a0fec02d11e2014c4d3839b07ca28b422480e306a6223c10681fd12a511263128aa91496377428886670cba160c4a98a2b03e2336a0acc4690bb21164430886310d620144188aa90fc23a1c5db8b590bf22a34586847d036a0ba431f86a1078900b6501839f0c16277c03981590a5e14cc2a18a0f0cf218dc37684ed092611c4301800b0072112401646039aee1194250869282b3182c4ef81590ffe292c52688630c72180c31986eb0cf2162c75f89530c6601cc510839f0dda114c34c863700e617c42f4820d0bb2020c31d832d12e20e044d341598c16277c039815908a61a3c2c586790ddb18dc276849488931da4090844915611a3e30589df0c73156c2c5c7291459056630589df14060564319858b145918ce1cf80730c1a28843088621145618cc31c82471cca331c0ae8449015d18e65108621145618443068073073e00fc1448d7b142603d4663463384962b422c5c55b0ab2160c5b48a0e82b3182c4ef807302b2244c26c80fb073e0f945c781e9158a35ec52e8a3c89b304cc4d341598c16277c26c8a211406272c46581590bd2162c6aa41598c16277c3018a031552218c375815901c6147e319851082b3280c0ac8a0f09f218cc284415980e60e7c0ac44d980e6180c501839f09b2244c31c868f0a12144455484f901c6218c50786eb02b315640ac8cc70242046c4b88381134e28f428f44d9944213644a986998cce28b2347ca211406272c46586390a12144427d84fd17c603c42e189531d7e19e651587271459170e33486590b8518e650186338b1a28b2311c5470c4a11642f48ddd0b1717c465b86cf0bba008c07485090e8a15f42c587ec8c17280c2a38a210c4a0e7c09989a7145a306c394832d03ee2bcc2228cdb131a0efc1f289530de62c6c489460988ee093433d4603873e1b6436d8827049a2ccc50745d394962aa4284851109f613f40788be30b87084c4af456994962aa466a45238bd203c4074892e8a3f28845018d7b145a223c4a98667172e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x100c49b832d0136233452b81ad06f60e1c22188d3137e155c2798198835b250405c832d080624dc36e81230dd62d2c30680a11c2625844a141239282007c20189370dba218c52586068173007c20189370dba24541c28727129e1cac38d893b12a602e447a84d30dd6218c52588750246120c49c40b98e36254c395893b0e521c9c4a78403126e24541c286dd02ee07c427a89390672329451c839d11a602e42bb85610b26250c40a8947021a06b40dc83650c1a1874116867a8173100c49b833912760e1436e88950a3e2504317805d18622184436886b14a61d443f08b3d0cbe21640ee80b91c92121228fc403126e13b404d851f128e166c2d48cd313562fd2303cec71295132e181826e854b07ac152401f9c2a132c00f46038dba187449f85e38dba187453b421d89da156c0354143867a39a200fc71b003d02763128940803f1ca44a98143013a007c37e8b86803f24f44a98143013a28242f9866d129e007c469821d127214f42dbc72b127514f60fb839d07ae28e210ec143003e234c329821d080624dc19c894f0dba13b444986110bb21cac375893b10c2026c53784f9128d08764a08e490c4a1d24288872b041a163449d815193ea23d20a1c94f003e234c3298403126e0dec1c28381122a24ec54a82d503ee1f1c2218939137e0ce437984f30d8206644a58e4908ee155c42a8946813b292c43187f9129e007c4698403126e1b7439586eb0df624ec0fb839d14720f5c49c8339013a29bc27c89470aae165404d806b109e054204ec5e31295007e3298403126e1b7402983870996007c5048a4b10c6243438d87290e4e18344a9894f0c06250427686071125007e38d860b026202742018937070e1b7449e8953003e38544a7866d0c4e1bac4318a4b0e521bfc73f8511128e026c724401f92a6007c70a894e803f2454305893d0fce04c404e86530d3e0cb4336801f08ee18c200fc403126e1b741c38131013a24541968af10dd6218c5548a4b10c2007c31b89411c92011429e8e470a2221444a3820d0b1a0e6c6528142803f176420189370dba0e1c375886b0fc2218c554886d0ea2218441888050262027448a832d0f161f5435d86c10cfa136c2fd85f9047616dc22c8e47090a007c10e45b7880624dc1c3894108d613b42db81b88c1719944a546078d82187454a89148c0718344a78403126e0e1c36e862f057a245454a86308997195c4a5440389960e3c20145f38b12300a2f7c727129d167e203859e8b1f18bc1c68c708abb10fc2c7843c88ab13e42ad80a500de0c84400815c8807100c4a284cb0a5e152c2a184548807157420140cb819610f22c7c1e71355100e4a8858f09961c6c201458f899625442c788d30e361c9c3948953129e167e0c58ac91355163e1b984cb12a2040c2c7837104aa1c6c4a98727129e167c39483ac8b3f02844d581c90e2d163e4a284cb194a03b44a8858d0e4e253c2c7832d13562454611838d0c3a06e44a3458f899625444a28ca50db203b423a8953188e073c2ba8915071a187459c45758e5236141d6455d8996101c4a984758e3625421abc24d08ea0d5a256c4b1095a12122acca3d0759147e4668a570b99143e1168c4b049908fe2fc85fd05d208fa275c4ed0b91053e23a814e840f156c10344d38c4e252a265c93b09371cac4a844558a66151c4698947136a2502201ca3712a50f3e08e8dc887731a4452b83ad137e1c3c51243ad94ae110a172c2e513d50e9e29a86671b190e462a48b1a86af0e5420289eb147a2e920e8c63703a10d46239823286970e4c2ab8e3c864302bc70281f50996056c2338c16840f0db417d80af1c0a081a11ec393064106660fa806d01a2057426981990b8d0746039855b0cfd052e0b2816111c1051e36886c9075505161d386cd075904861cc8145029615640908045080504860a381450e46048429683570025052e0a28b67047a05141cc81d1024238f40a58abf1c86114211ec145073203f471e41d183a20514090839902b601cc0368b330492093405781cb008a3062103c1f502b507465a88144828f05141cc8121157e001c7178e3d15c6155a0a2c007047a266a01dc00713261cac4ee400783a2001c13f8399040e05141c8400787320d445998007028e00ec1e7811903a21154113849a869313cc2e3403b83a208840e88007073207dc0ae8035079e046401d809306a20ddc51e850f041a29f442188231b6e190c24784ef0695001e0a384eb000d051e11081d0800f051c1a8850f00761b640e8820d04be147c42184f91cfa208c33a85d90692209400383bf07ae0f945448e83106a199c379858d171a29ba1a4c823041a3a3472383490c850d460e88399049209cc522835106da110a1a8c3b906a2074228fc22703a10dde2028376879f0e641e7450f83a213ac71c44d39852171a1e7cab515fd0ee61cc8ab5148a054a1a5c9eb069610ea103c1d1073209d403689eb06dd074622a80130e420e640e8820709a6056c1dc85570e3628321dcc1d1040e0e64269815301c60ee4116845500760f3c1f880050a1e277c6dc8a208a1f0014269839903a200ec1dc820702a60f3c1f880e3045a13546dc850d8e36277226ac71b143d134e1dc81d1073201b413c8ac687e301cc2ad815a879f00ec0e8800708aa0e6439784d307e2110c19683ce87e327ac217858f07e1) (ReplayFast.packedGroup 6 0xe1436e86ea8ab320c472c8a1e8137141c393871b0e561ca404d85050a96001209bc13704d9026e11b861d070a1b7436885d9143a28844cf809b10c2294c6f0836507d604344f48a068a3f2e2c63c8cf681371bac15e853f13ae026c503450791de141c39588d88a0f23a447785d90a0a1c9c38d872911da23c44718c250a8e026c46f4505870a180a27ac72311b10b0616080ba86af13b41de878685cb0b941ab44d3892a1554049449b97b20072241c5550b2a1f0223ac6d916f90b7627682dc85231a041488648854b15dc2c6890b07ca0a921ecc10d1a763662193c32707b211021a8c59306a1114608685350279112e27c810d16fe14d44e0442989da1912213c7bb11061c321fac7870d8217342d389aa87ab005c006801508a10ec602988e88747239402989f687072b5c12e43519d92278a174c4ed10f90b761ac806a85770ce41f98b0a852f0b7414b405f8e7a0d7c02f8364836718a42a4845914962aa460781b30a110ad62d485588567136c2e6423f864e007211cc3d9003907fe6ff801c836b38fc00e405f99c20fd202ac4ed077a22a200dc43f088a102c51e400188d214ec2ec86d90c4a017c000821b076210a462e80b9104a20bc02a801b070220c43d3823f16b217e4398878f05d21c8c213884705660aec320868280bf11a429d85d90db218940da84290bda02e4412882f105a0e041c4838b10621e9c3f0835100be2d642fc873103fe1d4c11c8723084e0ad44068d02836b11a429d85d90db2189410b8213070606d440588050f1221842ea838107160d421c1c4690a761ccc2ec8625106620dc4188aa90fc221842f4847d161a17543988669071613843ac805e836b084c10b84690a76176436c862516b217e417481b5161a1f743f08aa910d6398c2ea87310e460e043418793047d06d65ac84690c4a1b642ec85f905d2084c10b853b0e6606d41c086eb10c60e0c55486610bd106d623486d90bf20ba4758853b047e0f543c8844b0746027c0da85d6870711a429d85d90db21894430886310d620144188aa90fc23ac42fc85e908fa398c334892307061d3a214c53b0db210a405c440f8bb221844188eb10e460562201c6590cd21f921d8c62507610f5636c84690bf20ba4758823f00821e44280809f0707146c0da829885cf0bac1734351847e017c3ab8790862319a432c8a4b0c4a116465085d285e718742f542bf89f615f4284418588b2151c28888030ffe1dfc5268e47151a086c1098669056204d40c2425384a6185c1a840df98ca257a00fc5550b2a27a43e089be803b251424d893b12a2007c00e80df128214bc2a5853311a6251c1ce81f708ea254c04d85950f8226fc437844305e61c5a0eec55b03ee05720c6ccdf14a620140c68364835b07642a883870dba05ec430886d14a620c43a8879f19d6054631383870dba08dc72c8c53066e11ac3e980c30e723384175821106ca268407f40eb99d622ca06fc543003902e63088977157902764368751027e04f44308a530672197c59e836503ba03ac06f401f8a8e00764a585b7084a100c49b809d122a0e1400f80e30dba24f444a86270dd621844318875003a08340118211057e141c282845f0bca179c0a8873b035a0d4c1ce88d301da0c4453780b90e090c4637786f10fcd054607380e902a2234a15fc01f003a008c1068403126e1b7404e8915070a189c37588631552292c2db893d112a06cc28485890b1a259c47a80e713ea234a0d9c6cf09fa0dfa00ec403126e1b7404e8915070a189c37588631552292c2db801f112a2f8c00e8ca90a122bdc2bb85890b0616344a788f5194a0a9446980ef01ce253200ec403126e1b7404e8915070a189c375886d0f3e00742db8e490e36254c3948727129e0ef405083830606185200ec5b7084a100c49b809d122a0e1400f86dd127a225411b861d0dd62184436886314a620c43cf8a4b15520afc00e894b0bb239641bf850508be06cc3078b2f1622268465c865706221ea43f28ce10de229ba1bfceaf12cd06ce20189370dba007c04e8915070a08dc30e86eb10c2294c15f893d10da1e7c00e88951296084439d87c51062396433e85d90b6e1094282871b12a60dfc598836514de06cc17586f307f10dfe20189370672003c49c401d803a008c13642bf867a103a0d6c3bf07ae1c143798938828716242ec85e91c961bf40a18966813b02742db40b9880624dc49e889506720cec1ea409d92960e6c212801f01c6100c49b87290e361c9c4a9894f152a02e416a893906721bcc15f80ed11a607dc0d681fd01390afe47a8ca5147506b64a9894b003e038c20189370dba22540fb8b07031607f465289bf128239242c684f30ba2362c2ab8653128e1b0427c84770f0605642ea401f8e52007c2f74123947a09fc52e40b987360efc16a80bb127226fc1e58d1111e9007e00f871b12a5007e20189370dba06b44a384f90b6e007c0e78a5703ee2334469859b070e36d200fc0b90b6e0cb40d6894709f2007c091837b0886111420083bf194a360449c41238b6e06b44a380b9080624dc36e812311a60dfc37581b910c215dc4028ecb057d0dfe469832d0c1a0dfc27686010c22252a1bfc947080624dc4a0837f0705048e05c85b7065a100c49b86dd0742110c4df84f30332156c4a081230dd62d2c3068382835b16dc40a85950172)) (q (ReplayFast.packedGroup 6 0x2646f0835f0bfa04342354099841e08dc19b82150e720bac0d5836502120964185809883570bac3e187d300a61b4419c85fd08d6216c38581b707f1048e11b805d0d1a285c5c589bd042a26b418583050e7606ac3a1403f807e06d2053c6dd003224c450e8663123d00fe4ff801912620e34091886114a620140538a0b10b6166c02989a3007e29ca053c9ff0a960064498838d014e048c4368751121e091c4ed805d060218b443587e110c6292c3cf886114a6014c4d183e505c207c42ca82e908b62714242857705650c060738b9e85d3014c4d18595007e0064498805d0dba0e342a589c305d202c44df89e885d31a8c1f581ab08821cf4265403f867200fa170c019126227fc091824713b6218c4e188c30b0606cc50e424780a6268c36e801912620e342a589c3118611e40b18a0b03a71ca400f416390da1d444308805021a1d945db833b067a11b41ec87d308a2014439c41238dba0064498838d18762432053c6dd003224c41c689ff0a9603b43948c1b014e1fe4430824f1862282c12389da814f27fc60d87290b1a03b436e805313460064498838d0a96270c4618a53143a30ec167890d141621b443185950ea21e7c5258875195e029c2bc8c810a162fec288892b0e7a23242f3866305c1029e1e5803f83a6262200cca2900321cac3948c1b05aa268a00dc5570b9500660b1801911da0e1c00d890f13fe0aac091829b0736029c36e8989143a00fc4ed8a290de61c6c51582c107c600741d38a0b048f11c42aa8a2e807f006c48780ed0a9629d422c8863149614442c68a2880330aac091829b0736029c4ff898914521bcc18080f501fa39cc00c8247007e0ba400e83e3058206d2180ca2903ee0e6c4ff888f03fa0074174c9db0a8e006c4878a1d0c562c6a091c1231311029e05381b4856b13e429986dd070e112c1808dbd10c217d437540a78556029c15a42cb870e0c1c18087f8856b27fc00d890f145216344c486f307960a6c0b1833907360ad44f48a0b059e23b40fb818b15be28f425b85a90942291c16542cf81da1e7215ac39b05820f8c00e89ff0036243c4df82b51416120c4ed85471636287215ac01b121e163436e84f9143a2aac2ec8b6a82c70a6c4b681b514521ca41ca84071b0a0ad438a41238036243c1e58a28803706d41678163024623b44ff805313460f9400d41639452058c4d1872903e1058e091816311d90b3e1cd812311da268c0b1c05313fd048e1cf8163134607a41f289f51ce6048c56242ab8e5228a214dc9a302c71cac51440d98682058c072850101b2203c28d414785360072023c283050a01cc02340d7859e007204dc30d06160f12025c7170b2a16a443d804b07ce1e52025c8cf021a241a021c09b01ae012c2ab8385008616540a38e5910721edc4f483eb06b5051e50f80d70096010c04d861d070a1b74155872b028d0aae2ca8557046e0ce429485250206119c243426f87921bcc19c823716621ebc3d987bb10ea1d2c1d48705055a0aac134414781ae012c02185950136155c0a381f700d627a44df840109e61c9c4c4414781ae012c02185950136155c4b989e9082627341ac872700d613cc4d140438086051c0e0c72314c1051e26c80438136035c02585570a2608dc30e83850dba07dc1ce82e90f5e1ecc52987b10f761d2c3ef8861110a3a242f18e590bfe1b4436485e1008609bc221844515e60fac1df83e307ca00744818505028e0ea40b2816302c20a3c283859d0e1a0702283c81b103a1cec3b1830b18f1141642f898a84df0e74181826f009a056c08f89ab0a0d0ba602580d701360e1417485050a0f306c50f4505873a07dc2ab825f0a0a141c19889ab023e3142283c39d03ee097c1aa818b15e60fac60089ad02063142282c39d0aae13b417a89ab03162bcc1f58cab13090ba62ec8505000a151c174850d13bd0ba604d850701ae07dc025855705d201ac27681b48a0f1a7c25c42e981ae012c2d58e5910662aa404d839d03ee0e140da8cdb135600740c58af31c7e0fac655898a836b306c51440db82b6036c0ae404b8a2a06d438f873105d21a7c06b809b046e18741c2825f0dba0d5450689a5145a07dc2d3839d0b6e1744283810312b604bc02580f51316057419c804d0ff60d92283c6dd070a187411b809b01ae0ba450685d1036a1cc44d2839d03ee14540ad804d140209bc29985068ba3156c5008b2b13b916de055840b0a9e0eb22d3c09b01ae06d439882e9134a07dc38f8a2d0ab30e7450d4515836a1cc417489a5036a0c3418180d7013607dc1dc839d08890ee61f1801c85d31c9c0dac5d10bca06d439585a7133d06d604d80d703ee17441748a1d073a39644198c1b1552286c0da42e981ae026c0fb86dd070a187411b85d10bca16dc1ce85590bc639642ff86c913ae156c214857705d221cc43c8a5310ca29a428a86ea85d30ba438d8a2085d313b451c82e9077e0ee460587048ab31b741c2861d106221842ac86ea8bcb174406b809b1416281c72c88330e562aa44cd8e3f0bab07dc1ce85d399b600722e8ca0d140214cc28285d9143d16de2348afb0ba9169e2ec85050ab314cc00240d78ab2150c06b42e184d22684170809e8ab3169c43088311cb21ca450f409f813e1eaa283c61d070a1b746a6409b8a0e18741c286dd0136218448680048137026c2ac45a78c3a) (ReplayFast.packedGroup 6 0xe3c196857482c724441bd838d070e23cc47b832d080e15d209dc9110e4e243c29e839d11f2167c37988f7067204ec1c286e911e60cb4485818b137e127c2798637033224042ab890702a313e43c1413b8a7a23e41ce859f11ee0ce448886f30792240c017c90b10c621d455488610db218442ec86670bd229bc2818704800717644318aa91c96292c430883110d232f46378c7b067e08c410884fb16c212c462680030cde127442040298b1600a45168013126a00bc4d3898310c6292c436879f10c220c45298a210c4e073c4e588cb02c615dc501854b181e06cc4ef813b12260b641838971141e05444ca433b842e199c1e989b885b3189c1c782df0ba6358410b86671371058e0b18913140600a45168013126a260c4318a4b1442073c4e588cb0b1a0c1c0d98cca82c728b40098935005e269c4c1886d0ea2218c5108627071a272c465899d104e25c4501816308f211640d9805d0b12329c5548a4b181e0c044b3424f8aaa0bd209dc013126a2674413816312e1042e313838d02a208dc08540e581ca04ea014c58b0051015614a87e48053004c49a838d1406014c2a589a7145a260c430886d14a61d443cf8e6b00aa244c4ce81f1104e25c401481630c5e017409f8301021a093c19d89bd045e2e8c16c424f802624d402e8a2d130621ac3f0854b1396232c39c87d308de2f2c510416380a6269c0f88029145a260c2a5838d1396232c4ef81631996283c2b085930d0e1322014ca2d130621845298053134e0e344e588cb00a200a416c8491131901560098935145a260c4318aa9149621b43bf875110c220c42a5838d01da16341278b571902050409d850b0a22283c4ef804d0d8a1b3c229855509da0154247861d08ce28842fe8c53046a09844a48b110e02060a241c7470fe111c64c381f90e490e461e9839088db0bec221445187ae11445358331130d11ae09e892488b7002403b80da88a310fc5898a6a889708ec1188916883f23bc0298a0087f3187c68a438393b21af2144c38305110816409820503690fa600c893087cf255c4aa823900610c9e00b8326806f00dc69241d78dba0e1c0eb43e389fa03a428543dd92ae258c02988d48763194c63d404b809627ea077c46101de2d82193c015001a2124429404b8762267a00ec04b00390aa6193801c83330aa40cc43d98fee0072014c02900390f16536801c864b0c9400e42f985f2007202dc05b003906560ca801c86b70aa42a7433798d6007219ac67700390cce24b801c8103020400e432989760072191c7c900390c86450801c863f0aa452f43178552294210fc21f00390c56154874086170aa440b43059d7e0072176c88f00390bae6e2801c85d3217400e42e1883e0072153c2a700390b6666e801c85a7286c00e42cd90f60072164c31700390b1e609801c85672b2c00e42a395320072043c08700390216042801c853b0b1c00e429b86520072136c315003902561548094848f0b3400e408d811a0072112c29d0039088e18f801c842b0aa4199420f85520cd20dbc2a9054506d6169801c811f023c00e408b811600720d5c2d90039050e338801c827b19cc00e412385920072084c3dd003903fe111801c81830c8c00e40b7844a0072053c3e9003900fe1fd8da915aa0f5c065401f93fe00fc15580a70a8e14cc4ed8a0b1c3a268c00f81b4814f0a6c47682ab0182218c5548a4b10c2201451481b5003224c461d8a1d03ee0e744e188c3016e15642db896d003a1b740538663042e38fc4ed8c7b0be2007c2ad845308c2282c22a83210dca26fc2b98e06818328a400c8931183638744d180b712da0e1436e8c3b0dd502de1ce801903ee15642db801d18da101c6448c951416062c17783bf07ca0f5c48789890b1a1bcc36d80191262287461d8663042e2f346c589b913b6114c403855b064102665258aa90a161b3c3e6403f807e28a2044c057190900fe4ff805313460064498803f12da0e3c04c8089003a0f8c05b8a37130502de00c893113fe014c4d18a1d1386230c4318a4b016e243c2c683070366282c4ed81d3036902de4ff8053134600fc4b680990112126400e408980a6268c04480ed121e0f94394871b03e2325451540898552014c4d1838f003224c41c6854b016e260c2038c8719120bb4081825501fe02243ba813d027601740e789db0182243c2c681d9003e282c61d81b881830e3c00c83e51cde10ec5c783350182153c5288dd281ff32241c78c8707ae2a9a05bc8630113152c044890f0cc61a5a044c05313460f940448c1a813327fc00c8931071a187436c890d10c62aa404c8e3f1439026600e89ff00a6268c01f896d09a2306a01fc9ff003224c41c6854b1386230c36e803f0c3a24344308863013228745548a4b036611640a140999186270c00c893100a20e3436e82370c3a24344308a53066e21b43cf87511062010c2a58099166237841af833b0bfa0434084846b0a3e1f4c17180b70e71026646189c3003224c4028838d0dba08dc30e890d10c2294c436879f0ea220c440280430a960bac04c810d021202dc0a88a1c816f014c7358c79016e027a04cc237066e0d9419d81ab1a76330439c4051871a1b7411b861d121a2184529833710da1e7c3a88831100a010c2a58123013209b44d08cb900a203fc4d6836519c206aa04cc237066e085410787390fa6))) (q (q (ReplayFast.packedGroup 6 0x1c5400945a58e26004a2d1c7170025167e2d480128a6f14dc00944138826004a20ac4150025102e2058012881310240094417882e004a20cc419002515ce2b98012880310040094407880e004a2cec6910025166634480128143028400945958e1e004a208c411002506161e3818482970f1c0a544838792120a017c359005d0b4621682d08a2f38cc28b45838dce1d922a2ceb10ecd103e371840e8187395406141598dc605620c6c6e7031904ce3568132854b160c15242e387a62c6a100c5450401076e2a38ec683af14fc0eb41078dba076a06cc10701b1026e171809a89cb1b8c27244cf8c5e133a2c5c6dd123d14d629a8d8c8aeb001c42644b98b0a12e21f6c33907d90fe637183f880530e640144463888e118a148c5df05210b762ad82dc85cb101c172420786d6081a14cc6db05310af636c82bc82f70e340bd4313867e0c4a06bc0b701ad008e1cf8022807f0e3c01f4559865a1f1a087c6e7021d02b61eb80ac8a93156c4da43198ab60c621bec37d0ee506564ec8194865f15244e24263865e098a1bbc39706ed0e2e1c585588adb0e245664559870e255a23ec6bd0d72284c1e04391934a266c4cf899309f238d4299845908d20e4423e87dd0dfe34ca0c6c53f021a06320c3c5a50025060e0c1818700fa04d2065c38f081a032c1b9454f89ce35f229ec75f04d112e607681d9030d0fb61f68360816702cc26f43df87be003a1f0c59500250f6619683e086831b5c36d86dd0026281c636896881af0ee411180d6852b1d0c470873b052a0d043ad42d387721cb425c83d905a5147e22c853110a901be2ad806e835306a4007406f80de07d40ae4451873a114228dc58105f608aa217c9eb085e13cc36045158aaa168c035450d871e27f42fb855c83e313c438c413b83e2003a00ec9db0a1a004c6fb851512f2097c00e88df01da04ea00ec9dd1bee163436e81770baa07dc00e89d30a661bac431833b13ad14564ee858d080227a44e982cf0a7a237a26cc3d702c504ee49089d70c4e0e1436e81771352229c4ee86f30e5216341e5871b0372004c4e98595119a295c00e88df0a962434430886d10c6294c3a88a4b10ea2cf432f8c810ada232426c813a8a0f0a8c1118b3b01ad140e1ca87da8a03107c4d244f792c6259418388d48037168c00d44d98b12199438244d18b462b6a265c54b13a901661f98058899326145038ab312d105fe27c84590a8e17c4417882d0f4e1d345518e8b0a1203c4074817f05720a4e149829512bd12ee27384f710ed0c462a38a4b15520c4225bc21b0b8512c61a5899a893f0d642ab8a40893b1c8c4cf44998c2218744964497842e2b020cbc1970dd512460768bde89031a2c5d643e183ee2fa215dc7b905750e9e076856c851f21dc2e384ed1bdd052e1d48d5d051e052a0d9c1b303150e8e30886d912f50e462ec861308b2316a1a8c3a3133507c60bb835083a707c448d404f924e24cc39583bf12360ee41f283d71266003c48c86f3009e074c1d3892c83a724a424081d30e521204494872707d20e4430283e08723248437983911259123e4af852d04762f92027c9330e520714468891b12662a0c02784818e36004a22ac9ab0315013e49983d712320f9400783b90902167c48b801d08aa110c02789aa88ab24a427c853306721b742c683bf112224741f5840b137e02c424187fd1012142422a892108b224b2241c6f30f7a21e41d483ab0e0a0a3c0b28161090500762ca855700d6172c46684f309ce0072240c47112650c46188862288e31c9c1f44133814204ca16acb27002507c6029892681ab035400941eb83d6003a06dc06d01b636ba099c5c71b7601aa014c35902ba055c0368ab8802728b44e78013126a28b409989df1442280c16a8971104e076c0f8865d145600a447887290ba907c609989df1406288422c8013126a1f5c4318aa91496189c4e588cb0c4617c4007820d13ea11c20edc667123d04ce50181f1001e28840998481145a004c49a82170c4e199c3eb83d30b1a076a0f8c133145a269c394847103e20f941ce80fb090f156c0ee877102ad12064d38a2d08e20e7439481f70ba6306a238c8f10052306a16cc1f1001d0b5651687d710c6306c3948029133a23c400781f70b1a0b6451042c191de28344d8898a83671094540400f801e24120b1c4710ab904ee32b88e0803b12042cc400f92221c9c56e801d121e003c479847712220cb458c891301421afc59389bf0e5213ca011c0fd00d20572007c90f12220074007837b07120e341c288fb119e23dc31a833103e6311c38d8912801f242c56e890f12220074394871b12262c9c00e80a1001e23e4313890310c62aa4525886114a6244444683eb080e102c4df88f71356228c27986dd0672240435e83630a8e11643298ca91aaa335c36385e901a61624011892e803b0074488408187262f6a017c863149621844028455015d007600e872b11f50076488871b1222244c39489110e4e243c0178ca5010208fc467816312062184402813b0aba11041c78a5711ee2334348859b0b2a007463b89068277240c4308a5307d610044df840711f207e447b83390ba62cc41cd88f2805f2444393890f11fa223409d88cf02c6240c0d988f700a223cc1cd82d5058223e41df86f3067200ba0d9c90310c62aa448881b311e638fc48541b3880e) (ReplayFast.packedGroup 6 0xf8423940558832169a01cc7270e361ca44d1800500aa004c2d3859d014200e4022807109b613cc05781c70a5a0e42038c0050072264c2a3871b0e4e268c02a80130142167433e872900e223641ac806b0b9a155c2bb899b09f211a44cf847508b234d2038c71b0e4e268c02a8013014200e402285990b3a169c3948071133614b40e380af011607bc0d085cd0ac2265a045c0b102621c6c39389a300aa004c05080391326186c00285470db2169c1f5867d0e52263c2c680ed133e11642ec85110ff21ffc52587b910621e2452688630bf6191c2f48b4b045a083432987010cce199432b837b0c9e0e2c6cb8a950822013405e8973090a06d4270828d0fe605140b287e480e304c401c89930e361c9c4d18055002602842ce867d0b4e0014394851308d2157c03581bd015e267c0f78b6d08e900e638d87271346015400980a10b32167433e85a7000a1ca423c84ed05ba23642a58177015e02c40458997034216340d5826300e2194c01c899b012613e42d88453133e18442ec8d08807318dc27685550a52172424a8d25001200e4532812883572364076858d0a961b6448d864f0c3a010c375895710c221b4431841110621dfc5258973060e0f2c667850b0d9e15120d0c1ef0b261732045c71b0e52001402a85a70e4e268c00980a109da167416e88d902ee022c0af891a82ef0fac20c8415037a255c4b9806b06721bcc2aa82b51335057e31b84ed015e284c0af80710a9e134a045c0050e4e268c38d80550026167439482dd11b2152c05086d90b3219f42d3861d00860e344ab86eb08221064430886d10c602bc418877f016225cc3798aa90cfa00144c7889f133e17646078e3f197617ec164813d011608d411882f90e760efc05387430b1a2bd202ac0050e4e268c394871b030e167c1f0899b0db614cc0bb899709ce01540d083bd01421ae435f81a70b4a16cc09e84c306060bc4116899f1236085c25d86271a9e156c32741a180aa1ca439389a30e36061c0bb899709ce00141f0899b09f2167c0d085a50b660fac4cf891b0356104c20b897312ae394c37983390d2906ae4cb84e70b66246c4cf809308f2266c27c8533015e126c33382870ab60d641c18577051d0686394871b07c2024c02a818702ee265c002899b0a661b6c2cf859b0e4e268c33e859d0b2a02bc0af891b0c3a010c4ab81a1104a2aa44028863161e1bac081837b06e5068633e87290e4e268c38d859f030e05dc4cb805507c2024c2ce80af02be246c02189570b2a068435386af133e38fc045820506e20d0c1a381aa83431ca439389a30e36167c0c38177132e01541f0809302be246c2db81fe82bf284c31b854f0b610156394872713461c6c0c38177132e139c00283e1133613e4299859f0b36264c02a85d708d2201c40585c315521f7c48d8a1302be19f423a899e82bf174435e40558e521c6c1f084731326061c0bb8997095600144cd84f90a661b6c2cf87271346263c44f80a1046602a42d282fb0c1a11dc1f580af1236267c058849b08b20c2c33381070be21b1c4ab8825105a0dec327841104a60db43dc87e10e9a0d644b983151c5e1424654815302fe15dc02680bd090a0684270815f0fe601540a24177800a1ca438d83e1133613e429986db0b3e1c9c4d1898f113e18f42cc85a5040e0a644c9847302ee1bdc05482fb0c1a11dc057891b133e02c4279845909ca0c2c33381070be21b1c4ab882d06f61044129836d0fc21d344b983150a1232a40bf85890fce1f943ea87f309c2193c71781ef1c4211fa0bbc59907c2266c27c85330b3e166c2eb88071552170c48d8a130ba21af42e081768ba3194c546899e8b8711a429986db1a26267a14cc2070e361c9c4d185990b4a0fac39483e11336167c00284ed0b66139448d82990ab6171c542835903d627643138413082e163435f897312ae394c13783bc8533246c39389a30e5213b438d8599000a14cc36d864f053218743758863155216de71f899e8533246c1de86bf034e267c1858303045a3b52103c72713461c6c2cc84a1000a1ca41f0899b09f214cc36d859f030e166c2bb85530b5e16b45f7899f0532264c2728667040e16cc48d864f050e189c37583bd10c223044028b9c8b67284c76142078e4e268c394871b0b3e16642d684e5000a166c1f0899b0aee154c2d784a1030e2fbc4cf82991326169427c85330db6081c04981d10706246a272c14307890e0e30885d90cce34246e584531ca6105c7544207933e0ef435c8b85034e050c1818a13045a081c185891b0c4e394c6a7429989f214cc36d84790c4a116423985090ff2292c402886305322c3c37580a902060dec23b864f01f6055a17bc59d0b490b0e33e80a10bb213920cfc0131076169c2e5859d058505de2cc86510b4a0bdc05784f30706171a04ac177012905ce0bb8172801f067c00741a5834a003a0d0c1a1001d068e0d1800e814f029c00741ef83de003a2b0c561001d164e2c9800e83bf077c0074087810e003a0cec19d001d0236046800e831f063c00740f981f2003a0cdc19b001d07b60f6800e83d307a400743db87b6003a1f2c3e5001d03de07b800e81f703ec007408f811e003a0b7c16f001d064e0c9800e83230644007416b82d6003a0b6c16d001d108e383842280931c1c024441d8e0e10722d4c7070b65004e38880128b4f)) (q (ReplayFast.packedGroup 6 0x2da01dc0090052130c0e0803b032315bc009411b801200a40b1837b0986046c196819d14ae16fc35f81910e3a0bec194419d8e3a174a004c02902c60dec26184a70012046c1968bef006b0b641f284448013130c25381cd09860dec0b184a70012019401a819d17de03ec0ae828106a500d62618163094e00a401a8143001218343598065033a01ac1df84c30aee00145f781c107be0f8476281890e5614144cf8b771325062674989a481f3102c20480ae8013058c25384c3001201960c783d8801300242d681888013058c03280090c9a1afc50980f9033b154c0c4c1c1002503e61bd806b0392055c0ad80f504f209fc10584a4806b0dec31b80370236019401a40378c6e13b453f40358ab601cc0fe80370dd9002600484a70052058c1bd84c3006a046c0348189033a154c2ab81c117de168c07c8153038e04ba0cec023023506260e6811a806b00d435a84a7098606245f782d883130dec0e88444822f05740a98557025d00d600580350052058c1bd8117065a1afc6c185bf08da097208bc4a70052058c1bd84c3023601a408b85c50b7a154c0e086bf0b462fbc50980f9038e054a08dc38b1d22236208bc02300cb07942df89e6806b0194253816308ee00a41bd84c3022a062435b85bf09e616f42768035031e111201ac8bd06f60e2c27a8117094a01a40ae80350515045e1bd80f502ae045c08d80af08e6092c115418988ee1afc19681c0822b11dc00985a50b5a072c4f3406582c611dc261806502c6130c38e80c108ee0dec08a828504960704095ca570ba5045605b816280cb0354102403b8f020e044cb4029805200ec03280758e5600e2032c115134900ee01d802902c60dec261832d0312074c03a89eb080a10c417284f300ca079c022819d0ade154c2d4812b024a14aa0f3c477049a0a120cec16303120dec014803b00ea10c44f584f300d60194172832d03a6130c022812b1b36157a095c12b048a079a032c32d098601940ce82a3048d079e38d885682570dec620871b10ae174c5e1871c80eb0cb422183ad03f2079c1248aaf149e0a0c03a80090a0604aa0e9c40708860eb42d781238b3a168a01dc1630076062409184c30e3a058c01d818903a3130c253818f97de0f9202dc327132d00ee106802902c60dec2618653000a02dc38e804b0c12192c5888825100a0704009859b0b5a0f842cf803b0b6630941ba81031c820d4201dc27704e61afa014c16306f6130c0e98029016e0884113871d063e12945f780f5023207ac0ab402983a6063c0b184c30aee0014014805b0c121c72014c1210a661b6c289800706f6024c0e8803b08d2070420b82750052166c24441d3831e058c0908513000e0dec26185770a5e154c2ad800508e613e4458803b03a6070413ac417083202bc509806d05161a9c00941d3800a083405b8ab70e3a12743258012831f058c0c780070382169a0e6cbef03d5063e1bd8163031e284c00384c30ade16b42a981cd03322b4a0e6c14305d6064e3958996831f058c09086db06f615dc05581e5023a0dbc44c83f1007611a429d81d3000a063c0e6859b0aa6342c0718028831f0dec0c9818f02a609d41a941d3823a0794261827d0aa6074c0e6427d82c60dec08e889906de07942618d3704fa09e40e981cd015616b42cf86bf0c9601220b1c37b02c60cd417c42a1854201aa0cdc4cd03ee101c4f5840509e601ac2b785a91c7a2fbc0cd433589861754151812c85f315b4176c03913490ad626182a3863e2fba150c56f17dd04b60fb83e50aba111418e812d13550a760e6819303a715c45f74163836e074c0b1864f11aa143418f83b88533101c2d341d389862fbc0b1864f051e044a0dbc38d03a6058c0db428f87ca1432128c4ed077a12520dbc38d122e013c28641918c6e1c741768b9905450166033855d0a1a1364002869f084a00c416c8445065a0c744d5812d00b2058e1c2838711a104b60e582dd01f6389c1a94067800a058c1eb8067094e0a846e68a9714ae0ffc27985a9025a01aa0b1c39d07360e3c1bd8577084a058c1f2805882c71c6c14680ed11dd016634f80310dc21c6c26a88ef1266262c506862700b2296c486412d873a157c2de85c509860f5c03384a70c96373454b879917de10cc0c886bf09160342033c4c30aee0f5c0b1839b06f6114416f82070ade15c45fc83bb15fa00141fe8433086a0ffc279806b025a157c14782510016019c0db829d01a10a3e07080e3051b1c6c4998a1f141a189c0dc425189461c7411242078e36278a048c6bf03aa081c2b7825109da16fc27985bd012211041a184428123261c17d8423038e14a404842518e420752103c6bf040e095c17d8bef0b2e0f942df8440840f1afc12880a9040e165c27685bf09e616f423980af17de0f942208253838e14a20eac0a103aa07fc60886bf002615bc103c5970b5908161ea80a883ff02840ff41d58142075460881ff9356102c2d241ef8f2e09a20eac3bd0c1a02842bb822d0d3e10942d2801307d6100420584090ade26ac12b8017000a2fbc2cb82d907ca0f84222803106f60e744be8c250dd621844318a5314960d8419c8d07130106d622c82170e9106ae2468d650925068623b8b4682ef0ef45a6416f814205961de81d48253104c2088256817b10442d2408b9d72089419a816f077501c629b80130466) (ReplayFast.packedGroup 6 0x130c38e800d0d6a005403383b90246110200ac4c30326278a006c017002a003422783d509da1afc246823f0ab6016a08ac029029227ec4eb85770ca600240ba81150a8e00240948a070db61bac430880502ce3a1c2cd801282cf1cac02c899e822b052471a8df7022a24b20a4c1491c6a18946fb80a1022a24820a4c4c30416129c5f781430c7a00240ff8149005204a44e986db0dd6218c43a886b10c215dc4e881370372194c0ba8167074626e402c8a7082cf201422f80250252274c27c88a71352084c009859b0a32034c4af873f0de21dac3be8705035e0f240b3420b83fe130c01481911bdd052626189d10a6605244e981290d4e192c35586a90b3a089a0ffc1ff0a8e00120ffc0090ca615dc0ff86eb10c6082c22c80048417194c2bb8569000907fe36186c5000a1164684417593ba287c50086250a8e11642b488630dd61b0c3628d08826f1b6c27c8a8f0dd504a61f08012801713b41de86bf002616940d382ef0aa604a410a800b018e119412841238b5e048c52b4067805200dc02c81370932019a09bc4c3040a143418f818e80cf00a401b806702ea13641f5800500b204dc2ea812b08121c6c0eac8ef12de262c2a582f2826f13640028029006e0164212800909860c7c5f783e5025a07fc09b4175809e075420580f913560902033c3eb000a00a401b80590012194c1c7839d086610d421680670816100407c8409016205d416b88d1123a245c48c892d121a0ce42ec886110c6294c5548a790d3905d61ce838f000a13b402c80090aee05d4477896f026e164c28a82cf141905d60338029073a0e3c0028059084a002426181ff028606440ba42078db21bac430886314a6292c27b823717060d820bacbef002e005404382a702ea0d1400741ff898615dc34f831f17de00c4137897511ae226c0284067873a0e3c014803709da0164004806703aa145438d81378ca623bc50f82eb12de372c10b8e81046e20944178a530f3e04dc1af41d58e3624ca0e8c33903ad06c64778a1f141a14fc6e5416389da0e740fb855b054204b2048c091073a0cd42ea839d09860cb415180348123001402c8e350292016436f80090ca61bac38d886303a2287a02cc4250986194c34f800500b2024423b816303aa129c0a18bef07ca14340d841d582c6130c103800500b20244261871d0baa05240b18653040a00246f186e10c1a164c38d81cd91de287c4ee86eb01da218c52581da82c7016404884770052130c0b1871d040a075406a81c587aa08ca0b1c059012211dc35a80290986129c0388bef0b4a07541b5803480b300a426184ed077a1afc11f8995063e2fbc1f2805903fd0526653854711bd024601481c502c60e3c0a484c30122069a0e2c163005210cc2d28653000a052411f8163071e109421b869f09860c7c5f781b1836200c20b1c149000a109401484c30ca61a7c0b186bf047e0cc418f8bef07ca1434018855d01f206c638d819d9266287c2c589dc82c7130c35b85bf006a0a8c2e941498052130c1cd832d006a1afc5f785bf094e067208dc39d0315042645686ea8053046c014810907360e3c325867d098605243c081cd124905260028593023600a4084839d07360e3c21286a90d5619f400486530aee058c36c81490a9603b438d859d14ae06c448b861d121a06e44318965149614545e085108363152c38d80ed0db2010c027844107d6100448c83cb0362082c49488630a2a18144864149838a010c46a411b805204241ce839b071e1aa4355864b0d4e19f400484c30ca623bc4f1896f007624cc2c986dd01421e1c0028067029203b428a89dd1862218c52581db143d0426014867d04420e4c1cf8109134a00ec08d4109805208841cf83930c9619f426181630212164c3c08043124904261108029073e0e4c35480090986194c5f7856f0e3616741ac810900d5089e1ac8148844301d4280420b949621d4464404b89ea014c53040298c96130c38e8029009608161dc850c80970bb4014804b0d521aac32586a70012130c32980050e46167405083590db205243958a1f05d618442b786eb05ba218c0e8c42113b90526297854700d615bc5c28dee8097192c00484c30ca615dc02d856f0b260014025815911b2269438d80a10b4e1b643088411121a25cc43183cb0de63672014c6ab0c961a9c00484c3005205240a6822d05fa04ac00283dd00961b740ac867d11b2269438d80a10bb2184425e85fa829300a433e814902560f740ac891b134a073602181638e3602820acc72b083d052633e858102921672014c6ab0c961a9c33e84c300520bf42c0859d029a052638d803a80531aac32586a709860d640148149029b073414241498baa1aa4325867d0012130c329810900d615bc3c08925132e010c08dc7230141042633e852f0aae156c0028bf70382028430286eb10c2218c4028aa91c520424021895d151a25a2084c92d12520564490403b9266010c4b740298baa00a412d81c1014100a611683590baa1aa432586a709860734159830500da02bc0148353093e04245fb803b0aa6072413d403b8d5219f400484c300d614bc0a4829d07d610740508e350dd6218452988310bf617646f08968805303ec0a682a0801300241bd86a70d56058c261864b039a0a1417e80290e3a04ac03a81888013130c004811b00761c742ea41cd8e3a)))) (q (q (q (ReplayFast.packedGroup 6 0x25bc0fb8407007e103406583730886262c17783bf07720f940818ead041e033c03789dd028e287c330821708b20afc0bf41478ffe2934091cb17143d01be27c855b00de0c642e380e30b3615dc6868c76822b1b5c36d84071d7a2832079c1470769024e70f8087011a261c170885702da2bf2033c5d901260b12032c115001215644ee80650a8e2802032c067143e20cc09187dd0f5e00242ac89dd0c4a001c4b786dd03ee0e84196844307b21754228806513162804079833908b2136c099cac305a1019e50f8833024600242ac83a100cd048e004855913ba0cb42de85570d7a0684506867d08d211d208aca1f001215644ee857714960454297855714020fbc5064115943e0e840048559022a019e03380650ba904560fb83a1065a110c08a81cb04a5045600381f707420cb422180090ab203cc2d684f3015e0bfc35d8477008a1492079c455135607dc004806b0d7a0f8417f80af08460c940cc8049143d019e0fb89ab088602442738067033625ba048c00900d61af42b785a90b29019e1aa81f709e6019c628845b025d019e4d581f7088613cc05782ff01f2261c4c586f506720bec5068473088a15dc58085d5143e277429d86db138e231c1f28a0102a20162032c1f700920cb41d08443000e25bc004855913ba072c20583ff038e01ac4c581571ace139c19c86f501c6019407a84a3140214a4226851f141901262bb89330c4e085c04881f700920dec1c2896f00ce13b42ad854900d6283407981cb03920ddc08d815702b608b41818a0101c6013413583671cfd03ce2b789ab0b52074a033c09112660124228898b06f604b41c2896f0a1a085c31389c7118e15dc4ee80670a5e155c5008a0d08b213e455b85090c6a1fe43ff80b101460cc43dc8a4d08aa074c2f68cc50be20fac37a86d10cd2052a033c1f7001226cc4d58455033610bc60883c10af62ccc09940499266012c0248066812323bc0db804911de06dc025893300cf277424b8a0080932804016c04b138e231c004802d0942129c5f780490ab61404477855912660144147896e809300b425084a717de13b4025800900ce024404980f30ab20122033c4ed0c6e019c049804901e72694280872303d60f8403540678c6e24cc27685d90c221b6403389a5009324cc10b86110db2012414786bd12de0c0c4d5823705ea353c2998a0c80cf085c27687230612019c16286ea809319f42cc803b0e460a3c4d2402d89da012c2ec86110db200242bb813b0092019c375886110c620c4525802d0cfa11d423380f3012218dc35789330076085c1628309134a0e3c0e940f38ab615544778491141902465e981aa805b15dc004804900ce04ec02586d90c221bac4318a4b07c62aa4430883109da17644e388c70d3e1ae435e8637060624cc10b8dcb005a33146a78669046208d44af87391d9e2114076868311de11d42ad84670589019e276854b0a6623bc50683e105ba167435e82f10b45012609d84ed009600242bb8723134a1564024852f0a9614cc4778a0d03ee14542a482f513c600ec4d5867d1821012649982170e46269430886d9138e231c6e580b90dd61964334846110c221b4431879f14960f8c02486bd060626ac5978d4f12de08b4118837705be257c47783a71315012639189a50cfa012401d82fd05fe1032025c9c7118e00242bb8a010096028425486d70e46269409d805913ba13b41de89950ab21b045068933060614cc31382170dd606e443680e301da1e7c477839d04e201340ee40598c4a151c1888a92809728044e388c7001215dc02586d702ca27740ba86250a8e1164375886314962aa4284851109f613f425b8be280972804004857702ca2774312854708b2005e09b81291419002600580250012005639189a48013005c2618015004a278c32580370012058c4774009804a280400a82eb143e130c4f1864b002e00dc49980090ca6152c6e58058802b009400a800b0e4615bc4d2801703ee0872012c71b0015005e005871b0012194c2bb8174802b002c00a8acf0122012a00ac0050016012c00a871b11dd00562768593094e002c00484c30ca615dc0768029006e135c2a5871b1266231c27684790dae18341de86eb143e0a34430886d10c60e8c28a88310ea2292c6078211039e05042858261192d002e01481290322002c50680150e56266a00ac11500ce0054006c5a30b3e26aa005c11509da003400b86bf00160cc44d580f90b3e168a005c11509da050c31e80090ca6059c0058093004a287c0d889a50246156c009805b0926167c70240258c3a097c329872b050e0ad4012400b822a13b435f8303034e004c11682ef0aa6167c05780c704a2114c005862701e5002e0a180090ca6002c50f82170a79002e12f8143022a002426186530aee063c0058314831f097c395899f061626e40f74167822a13b40b385b30b3e004a0b3c93302931cac48d4017801a050c08a80090ca60ef431b801702920a1c566872b0361052608a83bd0c6e1834006863d09862fbc0124123842e1cac1848b9312dd03ce23d899e804b04542ad813101261b6c27680090aee1a7c0f5800500d614cc0dc859b0b3e1bac09b802510c2114c223880510623aa47148c7705b6034c02d80f30eda204439f86830bc2112c2fd405b882e169200bc6b5002b045426180670246063c220400d822a) (ReplayFast.packedGroup 6 0x255c004859f03560f12069c0a701f6246c31381eb132611642a380d303b6255c1c9834b066e0d4c4cd80ff026e212c2bb80810352021c03b41db9326151c22c891b0c4e263c44f86dd1862218c52581db110105562e5815507c2256a069c1fb113e034c4ab839306960d4c4cd820d0db61b1a069c54708b21b740d58c3110c6292c6488ca90b12034a0fdc54708b2189c4c7889f03f6255c1c9834b06a6266c10686db026e1c0c36341fb8a8e116431386dd035630c44318a4b1952076c28485890e06034a0edcaa914961b3c27e8e4b06fd034e2a386dd1862218c5548a4b10c2294c22c86270d8e076c2f482190da224bc06981fb0b4904661c9823d066e0d4c08c80ff1095083e17f8415015d082e20982f682ef05dc07e41f3880e0e545c88a56804b13b41de8165004a1e320f4c59f05b905be221816f14790786196847703b906c6222843f08160b3204ec09d143d03de07b81a883370ccc2fb81b0833326ac61f409d813a066a015c0c7005505b60fb8486812302442e3409d8e360274474816d0e5206620d0c39d07ca07a421f8445081626aa0ccc47b133e0e740d080f903320cc401a41a188f6267c1ce818b03721154196867d014224b402183cf12d1066623d899f03ee17541ce840701f2102c4b4833109e60e144968bbb0332155c2ba8095098e131435e85950b9905b623d899f013a23a42288985073a26ec45d81e112d20ce40b6892d065a082c1f580f9081602c40f985d3088a0f9439484f3177606642ab855b13f615d44eb82a5012a120c263886516960682105c47b133e07844b4816d125a0cb404e88e9073a1ca40c541e188f6267c04e88e9073a101c6e4811d0e5211520b6c25f08f6267c04e88e908a226141ce8341137622ec19c81ab0e5217540fb812d03720fac07c80b1066213cc0b686bd004a171c29786eb13f6219415284828373168c2cf8454813b1ca423d899f013a0e6c0f0892d04161c6c0dc420b987610cc38d816c83c31c6c394809d08f6267c0f0843508660fac1cd892d071e25a420080f9130a0ce40eb8a0707c21c9c50e81ff835613cc0f7c5cd004a1af20f2c3e10b4507860cd847b133e02741c78969073624b438d81ae83a711042dd86bc835f16940d5c67d008602820a5c2d90fa2110418e814a82df167c2d3415f87ca03cc0a782cd015e07b4220414b95fa05ac057409d88f6267c0d783bf07720f5c1f287290356057c0cd81e10ca6196c335809d0296074c26a80a10251052e2768555132a0bd402189ab105502764c2819b06720e1c36e86f308f6267c4dd88bb140e14fc086809d02de1ebc3da8a530f761de443087610dd61c6c0a583eb037105be503810d130a0ce41aa84c906ca08dc0b7409d940e043429f83870dba04c423d89bb1176275c6fb810900ba21b404e87510ec107864c283870dba1bcc0f089d7194e30c443188750e0a16344fd41e1833626ec45d81e100a227ea0f0c6f308f6267c4ca8a070a6a27ea0afc92d03361ca423d899f065a057c23b84d503bb028435f84f301f9057e23d899f03561ca40d783e507ae0ee41df815f03a727ec1c389d7057a218c43a8a4b10c2294c0228ca7130a0ce436e86f3137622ec26a858d01da0b2c1978171074e1c142f98a070cb60f84247415f88f6267c4c286f309da00dc2ac864b0ca60c7c43389fb09aa14d42ce8a07049e057a0d5c1ab0a9627ea0d5c9690e361ca423d899f080e10340d5892d0492295c08a832d033506ae23d899f080e0dcc0818729071a06e40d586d90dd6218440281d30b360f845038c7713f5074e23d8299133d06ae23d899f080e103412a8a57022a06ac2d180a1033506ae23d899f0b3e06aa0dccc3b0c3a05b4050800c835f1ca40d740cb880e032a0dac1ed015d06be23d899f035e06c40da85d305a628720dac47b133e295c38d8408836310f421f826d14ad06be23d899f035e02ec21e843f0aba0d6c3f18a1d0e3e16920d7c47b133e1c6c07c840b03f211140d5c9ab0335069e0fc8d0e83371c9c50e40f785b203dc2e684c10349064e20b8370831f1664272416d84be18346fb849909da028435f414f882a053a079c41301e5053e75c816b076d04be0fb806a823f13c435e40fd81f20b52023c62f036900ce019816d145100ce0c9818f134a03d41cf8a0101c607843978033141a14cc0dc86eb0aee218c525804713ba2d7c50f404783ee001c2ad83f1025e07242e540338326063c4d280f51d0603f442b80fb02da007c0cd855703ee0e7c03983f1029e047c51e8047048602bc27785b5012a00cc26285210b9d05b60c9818f134a0e7c196816c833728044ee85470326038c0f086eb10c6292c50f866103b5064e36d86dd024225ba0c7c723073e1ccc0c78e1c8323155c2cf8526831f280407d80e302da284c18d859f03ca0b744ee8a1f0a8e271c463805908b218942bb8a910b9613e42ab8a0c82db03d47418a0101f6038c4e388c70106277450f854700b21164312857d0e921bac548886309fa292c25b81da82cf150c002416390da1e7c3a8886114a6085c59e8313011203ac3518d391211056e004826482af3adc4c54151872e18d40f984070246051e3978a2882470cc42214115880e110a037c0071266045403788631552048a037c25f03c21a7c4e388c70e621bac4d2837b071a0e1438f872f11de)) (q (ReplayFast.packedGroup 6 0x3400084070056009403c872712d90096297855b000a00444ae401d801a000400e805511a9008616c8ca5088100760408000801b0004006893311de009400e8a2903560e740dc401d800200940068933070a027403a8ce3010a198418688ef011607dc4e388c714020674010855b003a28345708bef07c20da2012c00d11de24cc03a8001013a102c07c8025145201240d589ab09e610a435e89dd1402194c2c54025801a000407c8a0100ea0274330800d12660c34477808b070a271c463819d00420c641f08a0c803b07dc2ad86450b96138c0c389e2801b000400688d103ee0e74027843f088a102c4d58470801b027403a800d004a00744718627070a1b742c6833b0e4e218c47686eb03560794612401d800207dc04e83850cce00141ce858b08861c9c00e801f009626aa012c00d013a01d410b8627070a199c36e80010802102c07c81f9004a222446b872711da06ac4d584f30d7a07bc0ad859b07c2171c472852f0dd6372c430886302ee20141898aa90676237c0878cc50be215fc22b4025813a00940004079881626ac03c4025870a189c1f580f907a6085c33380050b1a162c19d8727171a00743d7855b06322cc42ca8025003d003603a8001011a022c16c83e508821c9c47681ab0019023600082d9013a085c31383850cce1b741f58401081603e4058808b11b6222446b872706720f2437988ed035613cc4d581ef0b360f8447280910a5e1bac430886314a61ee44028aa913722cf41b183ab021e12bc088856702d1022e0008355005501d60008075010223ba042c5370b4901d600083b90102234439388ed035608fc03a8a570812168c0e98187028604f47084075847e1104205807501f102061dc81f7073a06c203cc1f7081603e4279807907c2024203ac4f3093613940f781871c2101561dc80ca808b167c14c403387ca10040a5402b87ca0b6407d839d06a600d40b6843f062e389c0158116805f10040af40178a62116427c8a4b15522d7c15f8e8b0a4500061768159008a0014176802f013a000428983e10aae048403a8189002e277470e802d09d5005e28981210312155c1f0862508b2151c1cf8033093e1cc400c859d002e067a000c09d05da00bc03a8a0d00aa0e6401c8359000227742ad80730046390c69b885714c63872000c47908b211cc00088b11c3901560c4839f006601544ee855b00e607f466383590e620064276859d0b650156506847908b211cc000873100320b0c23b80a880a701cc2ad8d2307e10116176800500a6078c04e802f05da0154395855707c21cc400c808b025201e42ce80a1015e01140c8407983ea289202ac159000a01e41cc872b0e620064060803906b20154057806d09e62eec040821f010a215a02ac59f00a901e65fb872b0312283429987310032022c4ee862500f1022e060855b09da022c3e340798dd614cc161840f0642035417540678a8e11a430c406187c204a410785a6802316341e982e30d96004201cc249032500be0178933029200be176800500a6078c1768389000a0bb401c80750e62007c01781290aae0f8433e859d014200ec60c82dd008900be04e8627141a1b6c29986eb10da1e7c03c89dd0ab613b4025802f011a085c1848d4f04e208b4026806700c1023604583c4805f14cc36d81ab0b3a25bc1c9802e8117002c17581870b9101e631380790a6613e436d86eb10c6292c745886b0fc22aa443687cb138e231c22c8b5f058604dc15f80e901e205f44a682110e761fd4046842b061e099c270848480f30efc1e683c3131603cc1ac808f13ba13b40258e0505ba01e405782c9030e022c06884c513c5023e29986db0dd6218c525845916be060409b408d87d61692030c0a1077a094433d8165097e1c72008c66708b200445e640218cc2085c31386db0a661bac3638dcb10da218c434879f14962aa43f58271198a17c463d802100c2195439c857d01d23b3a030c755108a018404b80b50201022e2cc859f0b5a1392025c0ab03d100e6025856d134a012c2b6803880f3156c14f4077860601e4436404b80960882038c6db0c4e0e8c63d85168097034c499807101a607ac04e80ff134a0c24002804b0ab613b401685c68097085c31389dd092e151c02580a100ee155c50684730db6106c6a740778b9621dc1f08187141a11cc4f186db024d01c6069893301a607ac4d2800501fe01c42ad84ed0b8e01ac09d859f031d01c605380fb013a189c0f589dd08b2151c03b820d06a60e4c4b786dd035630c405e801710c2262c0ab81a914a60df419c8361011e03541168071038901de4ee854708b2029c07d89c70d3e189c0f5813115821d24050808b1316005c0d481a3010e023403b81070aae283423986db026e30c436384b310c221b44318a530f7220143cf8aa90bda1b4436485db0bba08cc2c8866f045a159441f883d07da09a463b876f0f420a5c06e410782ba0e4c0aa40178aee005a07fc0d31c3a2692069c72b01a502f604580ff078213cc14d86be8117028405380f3011602f419180ff04ae035424d81c481ff029c079814f015d034e48d80d30616001404e866703d60f4407f89930ab613b42e3806b0b26158400483e1132e266c2cc85331b96059207fc667020e1b1c4ab86db01f612c2069c91b03d6027407d80a7000a1c9c4d180d30ab613b408c85c700d6) (ReplayFast.packedGroup 6 0x15dc1888a00801b03e40d383b9009e0efc2058a3d003a25bc200898b067207e41f586dd141a075c477806d00a600344ee8a01002e00ac274801309e60062009ca0d138e231c3308067002614dc4f1856302fe0834141857b051500ae0fc85b50b9a15d42628094802f283450084f90a5e0ee42058a3d003a03e40fc88c70b3616542e080810d7a00643308017100e1464081834f19f10076310806f00310046005800100220e540f98115065a1c9c00c4011803a002c000809d0e4e006419681e100de02b4030855d075a062c22183bf0b3a00ac16c85a307c216ec45686bd0ca60ca400888ad0b46166c04e86d9021221844318a4b00d6012c183800480972604379804a80d7235c3798831100a239446a88df041211a45ac835d0a39007604e800b00021004203840b01f228f40fc808500f2007433383d30e4e00640f0806f09e607bc36c85d900d6173433e852f0aee056c2ac85050de61c144398879106220a443285fb16221bac116820d06f60a0c0368011800a004446f838712b9021600080f903f2002c2058a3d07c2165403c801d0e4e006427980370d7a02442af8081947a2eec2ba84c70129007600080f90016018400e40798002002c030804e80eb0b6403a406180020e6c005404f881628f401a404b93ee274c2c68b748057167401b401d8772069a006c3a101b5002e000809d001a002c00e8299126600ac4b7401d803a00340058933071a027431389c7118e00042cd83e1141a14fc36d86eb10c22014019896f080e0e3c1b98103007f2c3c50040338c4e1b6c1c6853f0dd6218c5548cc510c2201410b810d021e063428e8519045e08dc36784ff0f9a17b420184571b2100760008055001a002c499809d0c4e00044b7801d0057169c36e838d0c4e271c1f5840101f2262c058802506721bac430886314a6292c55486a3043203bc500401d92de1b74499838d138e166c2cf83e1059a283429f810d0dd621844368a53100a1d44518810f07d6008400e803f0ec2073c4c58ceb0e6d002e0068001001600ac0198917009e032a019c09d0cce000436e8387009611c403c85a30b3a028452b8499009e110435885cd00d615dc29786eb10c621d40198449123100ce36e8387009611c42d180a10bb2199c2ce8a57009e1104358806b0a5e1bac4318aa90bd221d41d1821b0b9a15dc3e88599006601845fc83d31252249438282c3059e12ac37886ef08c501e6000840b135601e2025c3870dba166c2cf83e1125214fc39383e91356012c037c60d0c220772025c6eb10c2201442d89268057002c006800100de0a64006800b00de0274000802b0e4e0e34333859b07c20204042804b001902061c68627141614fc36d86eb10c2218c4028aa919b21b3c1c783f680df000404e802b0b4e027400087270b360f84037802b071a199c04089650a7e02166e582d48103000404e802b035d01be5fb838d0c4e25b4505853f021a1bac4308863100a2aa428c86cf19b100ae393838d0cce102c07c81f9005600946e5801f09e602844d581ee8057102c203840107d61c9c31383e1005626ac4c4896d03a2282a015c40707c22fdc2ca80f903f2102c1f58727071a085c31386670056372c3758d4b10c221b44318a530f3e2aa466c806f02ee11cc119822d0b1e37844ae406f92da2dfc505400b801a0004005872707d208fc03780790b46167452b801c80f300041f58401080e03e448c891703f213cc19c85cd00d607bc00480a10d8212641e081d70aaa24a2037c0010e4e0fa411f806f003a061c2cf8a570b7616741e284e508d501be0c3859f01f21654279849b09ca249202dc5550f81002e00680010e4e015404e80010016169c2cf8187059a007452b85bb00b625b42ce83c509ca04f43c0405b8b3e0b3400e8a5705b6073c01083e117ee0e3431383b900961bac43688630ea2292c554838d0c4e001400f858d01da06ac0e98ca1076203aa025c3e1099500fe00e8a57047203ca00ec3b90881002e1c6809d0c4e04c400083eb0802102c07c82cd03f2002c00e896d09e600fc01281ef00d61734050857700121b0400283c101da1554103403f89e6061c2ca849b09ca1e0200ec0f903f202c420582cd08020fac1c68627084a1b7400e80250dd621844368a530f3e39540ff89890672197c59e809f191e270c351401d8dba0fac1c6862707c200ac375886110da294c402879f1caa007419c86f30cbe2cf404f8c8f12b21a8a015c52f0a7e329c50584ed0121002e00081f9084a32940438031003e06ac27983c5001603da012c52f0f82329a00ec59b07c2260429f810d14610036000809d001a007401288ef12de07dc2038397088600fc5148049005500fe203839703ee110c499869f0cc20d6c2068ebd1b920bbc5068103015e033c063804b00d6166c01f404b8a5e156c500806f13b900fe31385c702ba15dc0718a010a6631dc04c8806804b00740068001013a009446888d5080e1c9c476838f019600fc1df88d70de6012c52b859d00b5012e22189ab0b3e168c05086b108ba1dea012c00d000207dc0128917080e0e5c027843e805711540dc859f0d621732012c001003a003404e8627009600ac3938025072e372408e8455003d00964b68025073a046c22a81b90b3e1ac4097402b8096007400081f700560e3c03ac3e5087d012e04e801d0c4e))) (q (q (ReplayFast.packedGroup 6 0x40068723134a23bc228898b0dea0e740fb86d7013a001c0248933025a10a410b8015003225bc31a8013014a028c27983310a260eb42e683eb0b3616a418f83f50d7a19f42bd870d06ea221c08187ef18ed006604e89dd08b2151c4998627042e271c46380010dae0e140ce86eb0e920164334886301e203a42be8aa9129900564ee8547013a24cc00085d905e6391c4b78825100a20c40098e870e120fe2009c8ef141a3ab42ab834918a1001e000845113161bd41ce81f70dae027412f83d900ca0cb400383e5085206cc00a8477089a0064239851b0846071c0e18e97002601a407088568033155c00d85cb004616ac42b817301ea2dea00ac065085227742a3862508a2262c003896f0672176400a8a0d09f21e0c0cb401580ca10a44ee84590a8e1894228898b000e25bc19c825f065a06cc1ec81f70aae006c2e388770b96136c27989e30b5602bc00a8a8d0ca6120200ac825105a294c3f0813280231c6c000400d8e420002005c01500030004394800d0016000404e8019003a004402a896e802300441aa8024802328041c686dd0c4e271c46384cf06f227740d68011028d00960a3802f131625bc00283390dba05ec43587e110da1e7c3a888611062294c431838d0aa2189c4e388c7004a27742c1810b002100966078b3d08b2080402e82110602137c12c8736803b0034005800111de0e741dc8025028d0066006800b126602dc111839b07720ca4222840101f2065405f80c501ae19342834011814208fc0bb400d80021cbc000872914522804008800d00160074477838d118e027410b80010032194c01589dd0a8208041f28863019605ec36e896e80330044006800b003a23bc1c680a1000200644b7840701960e3c1b985a307ca07242c289ab02ee05d200ec00d0016271c4638011000202740d0815112de1b741c2801d0ca600ac4ee8a010b0a0162015c3bd03e203f200ec00d001600040a8896f1402006600883850dba0034050800b013a189c10b825f0002150c0ce86eb077a01dc0bb401180023934000803f00160e6c00680a108ee0cb435f80fd019a0324222834d051500360058001013a004400c8729028e007446388ef138e00344c5840105be06bc4b7400d871a07642a886d902f621b43a88ceb10c6292c3cf8dcb0cb219a44308217017218441d28ecd009600ac02d8407071e0dcc006810301ca1cd2015c33902c5007600e8729028d00761f284250d3e032c0188729046e010c1c282170db2184446388ef0aa205ec6e58d4f10c219641818a530136007432f898a8033000404e800b002200fc02780610e5224cc015896f0032014c4c5402b865a0e6c3088729080e10341b98039088606ec05780cd0056098c3298044805727740158004808b1b643088a4f0b66083433e8b1114aa143a00cc04f00c21ca44e388c714020e1c36c85510c221bac4308a530cbe21ac4108863149621b43bf8751078e161407684b90032144403e83a304260112030c72911dd013e72683e50736013c1958a3d01f2077c21f4053880202b2027c3e5087a11140f680f88097161407683e301bd00660ec85851b4214e40768a9d074e05042308403003101161e38863149621b43bf88610f7221940ec8585097203b422f83a703062e1c03d82910529007620083db041611042d381bf0369004604e800b00020044027804b0e5e1ca446389c714520684228898b008a007402d404f80023934000803f0016001c04e801100020684228804b0e52231c4e3896f1316007600e800480971ca44ee402580a610f4589843e803b0ce41e3854d0db218442ec858508b20c4401288330fba00743348659030a03a407884b712be0a4c723823b040620ba008c0010e5e002c000809d009e004415584510096016c022c407008a169202dc96f00b62552025c1ab00c2194c02585a480c30e1410b8167074500460088e4d0001016e1e38587136d014e205819901f1013e00581a1003d01162ce80448097102c07c89ab023d01161cb8407148a048c1e780ae8023000412f8011007f1cbc1f44011801601cc1d08007065a18dc008800b065a0e8421e834d010500ae2ec8da108b2200c3ff877f149a391c2f482b1055e12e2012c4fb057e1be436a401d88b216142ec8a8d1a122094417882d10521b2c27d84fd0f721e9c3a68b6301e2009414983af075200740bc816105ce084c15b80b30529009603f84dd0969007615c8179075d00663aa881900c6168405a85b88027071c0de815280232be4144400d80ba3a7c2c7400b95ca0006000800b001a0e540f98115008a28f2006c09d0002002c008896f00c200340098075004a23bc00c8a0d07c2169a00cc0bb070e1b7429f810d0056168c01f81cf14ae10e42b9859d05fa007400c86eb0cc221b41d18751041a22fc09f403f8dba0e1c086802b0b4619f429f844306060cb400c86210cc21bac43487eb0d4a136c2e68577059e2802015c53f0b36167c51e801d0dd62184402803e804b07dc0b74013801a0004194800a801b018404e8001001600444b786dd07d6100420580f9131628f40d38339003a013c1dc800d07c2004c4778387004a1bac430886314a6292c1b1810514020e9c02d801791de280407689c7118e02744ee81cd096e1f3a009c3b903f225bc36e89c7118e0274036855706320b442e589dd0f5e) (ReplayFast.packedGroup 5 0x15c2378bcb13b9005e16c8ca507f60b1c09d838f0876024c166816b03490056000872314c2000438d8003001224cc111839b006900260008acf0022027400c862704be005c00a80010dae000c477854b01da0e34375886d10c61d445258c0f007a3204639801b08f2001c00f823f040a13b44b78579003a0bac011800909a22832011c86114a6160c086833d00bd007636086bd077a19f401d401b802e23bc076854b013a006431380010dae0e343758863149631cc4368751190200f443587e1181e2aa44ee845900ba317c6ef8dab090a12b4108800709fa315a00cc011002a000c00b800111de00641c3871f07d208144b74019802a000c1dc80191266001c1cd83e90aba04ac17f80368033005c47780ed0a96005400183b900021b5c04e89dd000e18943e783e9041a24cc0e683290736194c0ca85d2802f005400180010baa1c7c00f401583820002009c9870551000e00180078e3e0002001c011003e280404e800d002624cc3138217000e04c40db89c7118e000436b854b121a21b4431886b0f3e292c55487e10112000c4ee805d08b2011c36384850bda039c5f1866909c217742b587f28007000c003854b013a003400989330c4e04c40db80010dae24344318c0f1552218440282170e46269402489c7118e11e42768995077a08a4506859b09f200cc63b807112de040c329838f0a1a10bc1b94003801a004c499809d0c4e001c09881b700021b5c4868863155233142a58c0f1496218410b89c7118e1c8c4d285d900a20e8c4b7866905be0a3c4c586f500060e9c65d895e8027280400680010e4626941cd84d9065a00d4552898b000e04c40098477002a005c4b7850d116a093430487ad03ce10c4217814d1d06002443b81250abd005e04e89dd08b21894076854b0262000436b8387121a1d240e68861055a0aea00ac39b09b20cb42768357006e156459b8443005216042e681cb0845004e00680010e4626941cd832d006a001c076854b09b2262c37a8aa504be271c46386d7013a1764308801312de00544ee8027002e140c4f58a0d075a11a428f8db905b6036419f8040802f027422c86110bb202c405280a303f213cc1d683eb003217a400b86590b3611740c2401980020274412882d0f721d343c286d31b55005e04e86110bb2000437a86d70bd22af432986690cb2084c156847d026a19f42138144802b0e6c196803501da152c2ac863705ca194c1d6844301562ad455681cf14ca040c026820d02721ddc5884013813a18442ec854b00021bd409886d7070e0ce41f9890d03ae2184506887f02e229bc27d801709da00dc01685550cfa23ac2e440079402)) (q (ReplayFast.packedGroup 2 0x1c8c477854b0dd621844318a531552303c4e38a29003208fc1d280170126008400983e707d602c435186d105d208941d98e75001d006604e80150c4e23bc2a580010dae1bac43587e110c6303c4308a53000e002416c8003194a1c8c4e3898b145208fc01089fd07d600c40ea82c10186222c0e889950fa6) (ReplayFast.packedGroup 1 0x3400280010e36002c00a800700060024652837b070a066c08940078022003c00380030baa28a2007c00700120b640018ca5013a005431380010dae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2262228 : (runProg 6 (evenMask 217) (s2262228,get4 s2262228 0) p2262228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h60 h64 h90 h122
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2262228 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z830 1),(R (R Z4138 u106 106) u126 126),(R u1 Z830 1),(R u1 Z830 1)⟩,Z1583,Z2627⟩,⟨⟨(R Z270 u5 5),Z3881,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1012,Z1842,Z2819⟩,⟨⟨(R Z488 u106 106),Z3968,(R Z488 u106 106),(R Z488 u106 106)⟩,Z1177,(R u57 Z2080 57),(R u64 Z3173 64)⟩,⟨⟨Z671,Z4057,Z671,Z671⟩,(R u60 Z1401 60),Z2340,Z3469⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z892 90),(R Z4157 u114 114),(R u90 Z892 90),(R u90 Z892 90)⟩,Z1604,(R u60 Z2658 60)⟩,⟨⟨(R u71 Z319 71),Z3910,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1064,(R u101 Z1892 101),Z2862⟩,⟨⟨Z529,Z3987,Z529,Z529⟩,Z1220,Z2203,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z700,Z4074,Z700,Z700⟩,Z1437,Z2408,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3816,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z940,(R Z1656 u128 128),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z363 71),Z3930,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1107,(R u101 Z1938 101),(R Z2911 u128 128)⟩,⟨⟨Z572,Z4005,Z572,Z572⟩,(R u57 Z1254 57),Z2234,Z3324⟩,⟨⟨(R u71 Z742 71),Z4094,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1502,Z2466,Z3601⟩⟩,⟨⟨⟨Z163,Z3858,Z163,Z163⟩,Z973,Z1732,Z2766⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3949,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u7 Z1137 7),Z2035,(R u57 Z3012 57)⟩,⟨⟨Z602,Z4040,Z602,Z602⟩,Z1363,(R (R Z2275 u106 106) u124 124),Z3385⟩,⟨⟨Z788,(R Z4114 u106 106),Z788,Z788⟩,Z1534,(R u57 Z2503 57),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4142,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1588,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z288,Z3895,Z288,Z288⟩,Z1021,Z1861,Z2834⟩,⟨⟨Z499,Z3973,Z499,Z499⟩,Z1193,(R Z2138 u58 58),(R u64 Z3219 64)⟩,⟨⟨Z679,Z4061,Z679,Z679⟩,(R u60 Z1412 60),Z2346,Z3486⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z907 90),(R Z4163 u126 126),(R u90 Z907 90),(R u90 Z907 90)⟩,(R u64 Z1624 64),Z2663⟩,⟨⟨(R u71 Z328 71),Z3916,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1076,(R u101 (R Z1904 u69 69) 101),Z2888⟩,⟨⟨Z540,Z3991,Z540,Z540⟩,Z1224,(R (R Z2219 u105 105) u123 123),(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z704,Z4079,Z704,Z704⟩,Z1469,Z2414,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3822,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z948,(R u37 (R u1 Z1672 1) 37),Z2722⟩,⟨⟨(R u71 Z367 71),(R Z3936 u126 126),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1120,Z1957,(R u57 Z2923 57)⟩,⟨⟨Z581,Z4010,Z581,Z581⟩,(R u122 (R u90 Z1330 90) 122),Z2238,Z3331⟩,⟨⟨(R u71 Z749 71),(R Z4100 u126 126),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1509,Z2474,Z3616⟩⟩,⟨⟨⟨Z181,Z3862,Z181,Z181⟩,Z992,Z1773,Z2772⟩,⟨⟨Z447,(R Z3954 u114 114),Z447,Z447⟩,(R u7 Z1148 7),Z2052,(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨(R Z621 u5 5),(R Z4044 u114 114),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1367,(R u37 Z2287 37),Z3401⟩,⟨⟨Z796,(R Z4120 u114 114),Z796,Z796⟩,(R u90 Z1543 90),(R Z2562 u58 58),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,(R Z4147 u114 114),Z868,Z868⟩,Z1592,(R u60 Z2649 60)⟩,⟨⟨(R Z295 u69 69),Z3899,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1027,Z1867,Z2841⟩,⟨⟨Z512,(R Z3978 u126 126),Z512,Z512⟩,Z1206,(R Z2143 u58 58),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z687,Z4066,Z687,Z687⟩,(R u90 Z1422 90),Z2353,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3784,(R u65 Z67 65),(R u65 Z67 65)⟩,Z921,Z1635,Z2679⟩,⟨⟨Z334,(R Z3922 u106 106),Z334,Z334⟩,Z1095,(R u37 Z1911 37),Z2895⟩,⟨⟨Z546,Z3995,Z546,Z546⟩,Z1228,Z2225,(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨(R u7 Z720 7),(R Z4086 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1473,Z2424,Z3575⟩⟩,⟨⟨⟨Z155,Z3829,Z155,Z155⟩,Z956,(R u101 (R u65 Z1698 65) 101),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z386,Z3940,Z386,Z386⟩,Z1124,(R u37 (R u7 Z1974 7) 37),(R u57 Z2927 57)⟩,⟨⟨Z590,(R Z4015 u126 126),Z590,Z590⟩,(R u122 (R u90 Z1334 90) 122),(R u60 Z2242 60),Z3339⟩,⟨⟨Z759,(R Z4105 u106 106),Z759,Z759⟩,Z1516,(R Z2484 u128 128),Z3635⟩⟩,⟨⟨⟨Z186,Z3868,Z186,Z186⟩,Z996,Z1799,Z2783⟩,⟨⟨Z458,Z3959,Z458,Z458⟩,(R u71 Z1163 71),Z2056,(R u57 Z3111 57)⟩,⟨⟨(R Z647 u69 69),Z4049,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1389 u89 89) u123 123),(R u101 Z2311 101),Z3427⟩,⟨⟨Z800,(R Z4129 u126 126),Z800,Z800⟩,Z1565,(R Z2567 u58 58),Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3752,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z4152,Z880,Z880⟩,Z1598,Z2653⟩,⟨⟨(R u7 Z306 7),Z3906,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1050,(R u37 Z1879 37),Z2855⟩,⟨⟨Z522,Z3983,Z522,Z522⟩,Z1213,Z2193,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z696,(R Z4070 u106 106),Z696,Z696⟩,Z1428,(R (R Z2380 u106 106) u126 126),Z3510⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3792,(R u65 Z71 65),(R u65 Z71 65)⟩,Z930,Z1646,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R u7 Z343 7),Z3926,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1101,(R u101 Z1934 101),(R Z2906 u128 128)⟩,⟨⟨Z568,Z4001,Z568,Z568⟩,(R u57 Z1248 57),Z2230,Z3319⟩,⟨⟨(R u71 Z733 71),Z4090,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1497 u125 125),Z2457,Z3589⟩⟩,⟨⟨⟨Z159,Z3837,Z159,Z159⟩,Z966,Z1726,Z2760⟩,⟨⟨Z410,Z3945,Z410,Z410⟩,Z1128,(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z596,Z4036,Z596,Z596⟩,Z1353,Z2258,Z3359⟩,⟨⟨Z771,Z4109,Z771,Z771⟩,Z1528,(R u57 Z2490 57),Z3651⟩⟩,⟨⟨⟨Z247,Z3876,Z247,Z247⟩,Z1002,Z1818,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z477,Z3964,Z477,Z477⟩,(R u71 Z1171 71),(R u57 Z2067 57),(R u57 Z3124 57)⟩,⟨⟨Z657,Z4053,Z657,Z657⟩,(R (R Z1393 u89 89) u123 123),Z2330,Z3437⟩,⟨⟨Z804,(R Z4133 u106 106),Z804,Z804⟩,Z1577,Z2615,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3715,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z833,(R Z4139 u106 106),Z833,Z833⟩,Z1584,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z284,Z3882,Z284,Z284⟩,Z1017,Z1843,Z2830⟩,⟨⟨Z493,Z3970,Z493,Z493⟩,Z1182,Z2122,Z3178⟩,⟨⟨Z675,Z4058,Z675,Z675⟩,Z1402,Z2341,Z3477⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z895 90),Z4158,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1605,Z2659⟩,⟨⟨(R u71 Z320 71),Z3913,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1072 u69 69),(R u101 Z1898 101),(R u64 Z2867 64)⟩,⟨⟨Z531,Z3988,Z531,Z531⟩,Z1221,Z2214,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z701,Z4075,Z701,Z701⟩,(R Z1445 u124 124),Z2409,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3818,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z944,(R Z1657 u128 128),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z364 71),Z3931,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1108,(R u101 Z1939 101),(R u57 Z2920 57)⟩,⟨⟨Z573,Z4007,Z573,Z573⟩,(R u122 (R u90 Z1327 90) 122),(R u60 Z2235 60),Z3325⟩,⟨⟨(R u71 Z745 71),Z4095,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1503,Z2468,Z3608⟩⟩,⟨⟨⟨Z164,Z3859,Z164,Z164⟩,Z976,Z1734,Z2768⟩,⟨⟨Z440,(R Z3951 u106 106),Z440,Z440⟩,(R u7 Z1139 7),Z2048,(R u57 Z3013 57)⟩,⟨⟨Z605,(R Z4041 u106 106),Z605,Z605⟩,Z1364,Z2276,Z3386⟩,⟨⟨Z790,(R Z4115 u106 106),Z790,Z790⟩,(R u90 Z1537 90),Z2542,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z859 u89 89) u113 113),Z4143,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1589,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z289,Z3896,Z289,Z289⟩,Z1022,Z1864,Z2836⟩,⟨⟨Z500,(R Z3974 u114 114),Z500,Z500⟩,Z1194,(R Z2140 u58 58),Z3231⟩,⟨⟨Z680,(R Z4063 u126 126),Z680,Z680⟩,(R u60 Z1413 60),Z2347,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z913 u114 114),Z4164,(R Z913 u114 114),(R Z913 u114 114)⟩,Z1627,(R u60 Z2664 60)⟩,⟨⟨(R u71 Z330 71),Z3919,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1080,Z1905,Z2889⟩,⟨⟨Z541,Z3992,Z541,Z541⟩,Z1225,(R (R Z2220 u105 105) u123 123),(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨(R u7 Z713 7),Z4080,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1470,Z2415,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z950,(R u37 (R u1 Z1677 1) 37),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z368 71),Z3937,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1121,(R u37 (R u7 Z1962 7) 37),(R u57 Z2924 57)⟩,⟨⟨Z583,(R Z4011 u114 114),Z583,Z583⟩,(R u90 Z1331 90),(R u60 Z2239 60),Z3335⟩,⟨⟨(R u71 Z751 71),Z4101,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1510,Z2476,Z3619⟩⟩,⟨⟨⟨Z183,Z3863,Z183,Z183⟩,Z993,Z1787,Z2773⟩,⟨⟨Z451,Z3955,Z451,Z451⟩,(R u7 Z1149 7),Z2053,(R u60 (R Z3076 u58 58) 60)⟩,⟨⟨Z628,Z4045,Z628,Z628⟩,Z1372,(R u37 Z2291 37),Z3410⟩,⟨⟨Z797,Z4122,Z797,Z797⟩,Z1553,(R Z2563 u58 58),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z871,Z4148,Z871,Z871⟩,Z1594,Z2650⟩,⟨⟨(R Z296 u69 69),Z3900,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1028,Z1869,Z2843⟩,⟨⟨Z514,Z3979,Z514,Z514⟩,Z1209,Z2170,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z688,Z4067,Z688,Z688⟩,(R u90 Z1423 90),Z2359,Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3786,(R u65 Z68 65),(R u65 Z68 65)⟩,Z922,Z1637,Z2680⟩,⟨⟨(R u7 Z340 7),Z3923,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1097,(R u37 Z1913 37),Z2897⟩,⟨⟨Z547,(R Z3997 u126 126),Z547,Z547⟩,Z1229,(R u60 Z2226 60),(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨(R u7 Z722 7),Z4087,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1487,Z2434,Z3577⟩⟩,⟨⟨⟨Z156,Z3830,Z156,Z156⟩,Z958,Z1712,Z2753⟩,⟨⟨(R u1 Z389 1),Z3941,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1125,(R u101 (R u71 Z1988 71) 101),(R u57 Z2928 57)⟩,⟨⟨Z593,Z4016,Z593,Z593⟩,(R u90 (R Z1335 u89 89) 90),(R u60 Z2243 60),Z3351⟩,⟨⟨Z764,Z4106,Z764,Z764⟩,Z1520,(R Z2485 u128 128),Z3644⟩⟩,⟨⟨⟨Z187,Z3873,Z187,Z187⟩,Z997,Z1813,Z2795⟩,⟨⟨(R Z461 u26 26),Z3960,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u71 Z1165 71),Z2057,(R u57 Z3112 57)⟩,⟨⟨(R Z649 u69 69),Z4050,(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R Z1390 u89 89) u123 123),(R u101 Z2317 101),Z3432⟩,⟨⟨Z801,Z4130,Z801,Z801⟩,Z1566,Z2594,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3753,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z883,(R Z4153 u114 114),Z883,Z883⟩,Z1600,(R u60 Z2655 60)⟩,⟨⟨(R u7 Z315 7),Z3907,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1051,(R u37 Z1880 37),Z2856⟩,⟨⟨Z523,Z3984,Z523,Z523⟩,Z1215,Z2194,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z697,Z4071,Z697,Z697⟩,(R u90 Z1431 90),Z2382,Z3512⟩⟩,⟨⟨⟨Z88,Z3805,Z88,Z88⟩,Z932,Z1653,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R u7 Z344 7),(R Z3927 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1102,(R u101 Z1935 101),(R Z2907 u128 128)⟩,⟨⟨Z569,Z4002,Z569,Z569⟩,(R u57 Z1250 57),(R u60 Z2231 60),Z3321⟩,⟨⟨(R u71 Z736 71),(R Z4091 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1498 u89 89) u125 125),Z2462,Z3591⟩⟩,⟨⟨⟨Z160,Z3840,Z160,Z160⟩,Z968,Z1727,Z2762⟩,⟨⟨(R u65 Z415 65),Z3946,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1129,Z2011,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z597,Z4037,Z597,Z597⟩,Z1355,Z2267,Z3372⟩,⟨⟨Z775,Z4110,Z775,Z775⟩,Z1529,(R u57 Z2493 57),Z3652⟩⟩,⟨⟨⟨Z261,Z3877,Z261,Z261⟩,Z1004,Z1834,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u90 Z478 90),Z3965,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u71 Z1172 71),(R u57 Z2070 57),(R u64 Z3160 64)⟩,⟨⟨Z659,Z4054,Z659,Z659⟩,Z1394,Z2335,Z3439⟩,⟨⟨Z811,(R (R Z4134 u106 106) u114 114),Z811,Z811⟩,Z1580,Z2616,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3716,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z840 65),Z4140,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1585,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z285,Z3883,Z285,Z285⟩,Z1018,Z1844,Z2832⟩,⟨⟨Z496,(R Z3971 u106 106),Z496,Z496⟩,Z1183,Z2126,(R Z3183 u58 58)⟩,⟨⟨Z677,(R Z4059 u114 114),Z677,Z677⟩,(R u60 Z1403 60),Z2342,Z3479⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z901 90),(R Z4160 u126 126),(R u90 Z901 90),(R u90 Z901 90)⟩,Z1606,(R u60 Z2661 60)⟩,⟨⟨(R u71 Z321 71),Z3914,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1073 u69 69),(R u101 Z1899 101),Z2882⟩,⟨⟨Z535,Z3989,Z535,Z535⟩,Z1222,(R (R Z2217 u105 105) u123 123),(R u64 Z3272 64)⟩,⟨⟨Z702,(R Z4077 u126 126),Z702,Z702⟩,Z1447,Z2411,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3820,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z945,(R Z1658 u128 128),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z365 71),Z3932,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1109,(R u101 Z1940 101),(R u57 Z2921 57)⟩,⟨⟨Z577,(R Z4008 u106 106),Z577,Z577⟩,(R u90 Z1328 90),Z2236,Z3327⟩,⟨⟨(R u71 Z746 71),Z4096,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1504,Z2470,Z3609⟩⟩,⟨⟨⟨Z179,Z3860,Z179,Z179⟩,Z980,(R (R Z1763 u106 106) u114 114),Z2770⟩,⟨⟨Z441,Z3952,Z441,Z441⟩,(R u7 Z1141 7),Z2049,(R u57 Z3014 57)⟩,⟨⟨Z609,Z4042,Z609,Z609⟩,Z1365,(R u37 Z2278 37),Z3388⟩,⟨⟨Z791,Z4116,Z791,Z791⟩,(R u90 Z1538 90),Z2551,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R Z4145 u126 126),Z864,Z864⟩,Z1590,Z2647⟩,⟨⟨Z290,Z3897,Z290,Z290⟩,Z1023,Z1865,Z2837⟩,⟨⟨Z503,Z3975,Z503,Z503⟩,Z1195,(R Z2141 u58 58),Z3237⟩,⟨⟨Z682,Z4064,Z682,Z682⟩,(R u60 Z1414 60),Z2348,Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3782,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,(R Z4167 u126 126),Z917,Z917⟩,Z1633,(R u60 Z2665 60)⟩,⟨⟨(R u71 Z331 71),Z3920,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1083,(R u37 Z1908 37),Z2891⟩,⟨⟨Z544,(R Z3993 u114 114),Z544,Z544⟩,Z1226,(R (R Z2222 u105 105) u123 123),(R u64 Z3278 64)⟩,⟨⟨(R u7 Z714 7),Z4083,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1471,Z2418,Z3572⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,Z952,(R u37 (R u1 Z1678 1) 37),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z369 71),Z3938,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1122,(R u37 (R u7 Z1971 7) 37),(R u57 Z2925 57)⟩,⟨⟨Z587,Z4012,Z587,Z587⟩,(R u122 (R u90 Z1332 90) 122),(R u60 Z2240 60),Z3337⟩,⟨⟨Z754,Z4102,Z754,Z754⟩,Z1514,(R Z2482 u128 128),Z3620⟩⟩,⟨⟨⟨Z184,Z3864,Z184,Z184⟩,Z994,Z1788,Z2776⟩,⟨⟨Z453,Z3956,Z453,Z453⟩,(R u71 Z1158 71),Z2054,(R u57 Z3106 57)⟩,⟨⟨Z631,Z4046,Z631,Z631⟩,Z1384,Z2299,Z3417⟩,⟨⟨Z798,Z4124,Z798,Z798⟩,Z1554,(R Z2565 u58 58),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3746,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z4149,Z876,Z876⟩,Z1595,Z2651⟩,⟨⟨(R Z298 u69 69),Z3901,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1032,Z1870,Z2847⟩,⟨⟨Z519,Z3980,Z519,Z519⟩,Z1210,Z2179,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z689,Z4068,Z689,Z689⟩,Z1425,Z2370,Z3508⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R u65 Z69 65),(R u65 Z69 65)⟩,Z924,Z1638,Z2683⟩,⟨⟨(R u7 Z341 7),Z3924,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1098,Z1931,Z2898⟩,⟨⟨Z551,Z3998,Z551,Z551⟩,Z1231,Z2227,Z3317⟩,⟨⟨(R u7 Z723 7),Z4088,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1495 u89 89) u125 125),Z2435,Z3578⟩⟩,⟨⟨⟨Z157,Z3833,Z157,Z157⟩,Z961,Z1723,Z2754⟩,⟨⟨(R u1 Z398 1),Z3943,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1126,(R u101 (R u71 Z1997 71) 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z594,Z4034,Z594,Z594⟩,Z1341,Z2254,Z3352⟩,⟨⟨Z769,Z4107,Z769,Z769⟩,(R Z1521 u26 26),(R Z2486 u128 128),Z3645⟩⟩,⟨⟨⟨Z189,Z3874,Z189,Z189⟩,Z999,Z1814,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u90 Z469 90),Z3961,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u71 Z1167 71),Z2059,(R u57 Z3118 57)⟩,⟨⟨(R Z651 u69 69),Z4051,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1391 u89 89) u123 123),(R (R Z2325 u105 105) u125 125),Z3433⟩,⟨⟨Z802,Z4131,Z802,Z802⟩,Z1571,Z2597,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3754,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z885 u26 26),(R Z4154 u114 114),(R Z885 u26 26),(R Z885 u26 26)⟩,Z1601,(R u60 Z2656 60)⟩,⟨⟨(R u7 Z316 7),Z3908,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1054,(R u37 (R Z1888 u5 5) 37),Z2858⟩,⟨⟨Z525,Z3985,Z525,Z525⟩,Z1217,Z2195,(R u64 Z3266 64)⟩,⟨⟨Z698,Z4072,Z698,Z698⟩,(R u90 Z1432 90),Z2404,Z3514⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3810,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z935,(R Z1654 u128 128),Z2700⟩,⟨⟨(R u71 Z361 71),(R Z3928 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1103,(R u101 Z1936 101),(R Z2909 u128 128)⟩,⟨⟨Z570,Z4003,Z570,Z570⟩,(R u57 Z1251 57),Z2232,Z3322⟩,⟨⟨(R u71 Z739 71),(R Z4092 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1499 u89 89) u125 125),Z2463,Z3593⟩⟩,⟨⟨⟨Z161,Z3841,Z161,Z161⟩,Z969,Z1728,Z2764⟩,⟨⟨(R u65 Z418 65),Z3947,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1132 7),Z2022,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z598,Z4038,Z598,Z598⟩,Z1358,(R (R Z2270 u106 106) u124 124),Z3382⟩,⟨⟨Z782,(R Z4112 u126 126),Z782,Z782⟩,(R u90 Z1531 90),(R u57 Z2497 57),Z3653⟩⟩,⟨⟨⟨Z264,Z3879,Z264,Z264⟩,Z1006,Z1839,Z2806⟩,⟨⟨(R u90 Z480 90),Z3966,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u71 Z1174 71),(R u57 Z2074 57),Z3166⟩,⟨⟨Z665,Z4055,Z665,Z665⟩,Z1399,Z2336,Z3446⟩,⟨⟨(R u1 Z814 1),(R Z4135 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1581,Z2618,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R Z4141 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1586,(R Z2643 u113 113)⟩,⟨⟨Z287,Z3885,Z287,Z287⟩,Z1020,Z1858,Z2833⟩,⟨⟨Z497,Z3972,Z497,Z497⟩,Z1184,Z2135,Z3211⟩,⟨⟨Z678,Z4060,Z678,Z678⟩,(R u60 Z1404 60),Z2345,Z3483⟩⟩,⟨⟨⟨Z61,Z3776,Z61,Z61⟩,⟨(R u90 Z904 90),Z4161,(R u90 Z904 90),(R u90 Z904 90)⟩,(R u64 Z1619 64),(R u60 Z2662 60)⟩,⟨⟨(R u71 Z327 71),Z3915,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1075 u69 69),(R u101 Z1901 101),Z2886⟩,⟨⟨Z538,(R Z3990 u106 106),Z538,Z538⟩,Z1223,(R Z2218 u105 105),(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨Z703,Z4078,Z703,Z703⟩,Z1468,Z2412,Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3821,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z947,(R u37 (R u1 Z1666 1) 37),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z366 71),(R Z3935 u126 126),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1112,(R u101 Z1941 101),(R u57 Z2922 57)⟩,⟨⟨Z579,Z4009,Z579,Z579⟩,(R u122 (R u90 Z1329 90) 122),(R u60 Z2237 60),Z3328⟩,⟨⟨(R u71 Z748 71),(R Z4099 u126 126),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1508,Z2472,Z3613⟩⟩,⟨⟨⟨Z180,Z3861,Z180,Z180⟩,Z982,Z1765,Z2771⟩,⟨⟨Z444,Z3953,Z444,Z444⟩,(R u7 Z1146 7),Z2051,(R u57 Z3015 57)⟩,⟨⟨(R Z620 u5 5),Z4043,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1366,(R u37 Z2285 37),Z3390⟩,⟨⟨Z794,Z4118,Z794,Z794⟩,Z1540,Z2560,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z865,Z4146,Z865,Z865⟩,Z1591,Z2648⟩,⟨⟨Z293,Z3898,Z293,Z293⟩,Z1025,Z1866,Z2839⟩,⟨⟨Z509,Z3976,Z509,Z509⟩,Z1199,(R Z2142 u58 58),Z3257⟩,⟨⟨Z685,Z4065,Z685,Z685⟩,(R u90 Z1421 90),Z2349,Z3501⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3783,(R u65 Z66 65),(R u65 Z66 65)⟩,Z919,Z1634,(R u60 Z2667 60)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3921 u106 106),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1094,(R u37 Z1910 37),Z2892⟩,⟨⟨Z545,Z3994,Z545,Z545⟩,Z1227,Z2223,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨(R u7 Z716 7),(R Z4085 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1472,Z2420,Z3574⟩⟩,⟨⟨⟨Z153,Z3825,Z153,Z153⟩,Z954,(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z370 71),Z3939,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1123,(R u37 (R u7 Z1973 7) 37),(R u57 Z2926 57)⟩,⟨⟨Z588,Z4013,Z588,Z588⟩,(R u122 (R u90 Z1333 90) 122),Z2241,Z3338⟩,⟨⟨Z758,Z4103,Z758,Z758⟩,Z1515,Z2483,Z3632⟩⟩,⟨⟨⟨Z185,Z3866,Z185,Z185⟩,Z995,Z1791,Z2777⟩,⟨⟨Z455,(R Z3958 u126 126),Z455,Z455⟩,(R u71 Z1161 71),Z2055,(R u57 Z3110 57)⟩,⟨⟨Z635,(R Z4048 u126 126),Z635,Z635⟩,(R Z1388 u89 89),(R u101 Z2304 101),Z3425⟩,⟨⟨Z799,(R Z4128 u126 126),Z799,Z799⟩,Z1564,(R Z2566 u58 58),Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3750,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z877,(R Z4151 u126 126),Z877,Z877⟩,Z1597,(R u60 Z2652 60)⟩,⟨⟨(R u7 Z305 7),Z3902,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1046 u5 5),(R u37 Z1873 37),Z2850⟩,⟨⟨Z520,Z3982,Z520,Z520⟩,Z1212,Z2191,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z691,Z4069,Z691,Z691⟩,Z1426,(R (R Z2376 u106 106) u126 126),Z3509⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3791,(R u65 Z70 65),(R u65 Z70 65)⟩,Z926,Z1643,Z2692⟩,⟨⟨(R u7 Z342 7),Z3925,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1100,(R u101 Z1933 101),Z2901⟩,⟨⟨Z555,Z4000,Z555,Z555⟩,Z1233,(R u60 Z2229 60),Z3318⟩,⟨⟨(R u7 Z725 7),Z4089,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1496 u89 89) u125 125),Z2439,Z3579⟩⟩,⟨⟨⟨Z158,Z3835,Z158,Z158⟩,Z964,Z1724,Z2758⟩,⟨⟨(R u1 Z402 1),Z3944,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1127,(R u101 (R u71 Z1999 71) 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z595,Z4035,Z595,Z595⟩,Z1349,Z2256,Z3357⟩,⟨⟨Z770,(R Z4108 u114 114),Z770,Z770⟩,(R u90 Z1527 90),(R Z2487 u128 128),Z3647⟩⟩,⟨⟨⟨Z190,Z3875,Z190,Z190⟩,Z1000,Z1817,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u90 Z472 90),Z3963,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u71 Z1169 71),Z2060,(R u57 Z3123 57)⟩,⟨⟨Z652,Z4052,Z652,Z652⟩,(R Z1392 u123 123),Z2329,Z3436⟩,⟨⟨Z803,(R Z4132 u106 106),Z803,Z803⟩,Z1572,Z2610,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z891,(R (R Z4156 u114 114) u126 126),Z891,Z891⟩,Z1602,Z2657⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3909,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1058,(R u101 Z1891 101),Z2859⟩,⟨⟨Z526,Z3986,Z526,Z526⟩,Z1219,Z2201,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z699,(R Z4073 u114 114),Z699,Z699⟩,(R u90 Z1434 90),Z2406,Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3813,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z938,(R Z1655 u128 128),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z362 71),Z3929,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1105,(R u101 Z1937 101),(R Z2910 u128 128)⟩,⟨⟨Z571,Z4004,Z571,Z571⟩,(R u57 Z1253 57),(R u60 Z2233 60),Z3323⟩,⟨⟨(R u71 Z740 71),Z4093,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1500,Z2465,Z3596⟩⟩,⟨⟨⟨Z162,Z3854,Z162,Z162⟩,Z970,Z1729,Z2765⟩,⟨⟨(R u65 Z424 65),Z3948,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1135 7),Z2029,(R u57 Z3010 57)⟩,⟨⟨Z599,Z4039,Z599,Z599⟩,Z1362,(R (R Z2273 u106 106) u124 124),Z3384⟩,⟨⟨Z787,Z4113,Z787,Z787⟩,(R u90 Z1532 90),(R u57 Z2499 57),Z3656⟩⟩,⟨⟨⟨Z267,Z3880,Z267,Z267⟩,Z1008,Z1841,Z2817⟩,⟨⟨(R u90 Z483 90),Z3967,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u71 Z1175 71),(R u57 Z2076 57),(R u64 Z3172 64)⟩,⟨⟨Z670,(R Z4056 u106 106),Z670,Z670⟩,Z1400,Z2339,Z3458⟩,⟨⟨(R u1 Z823 1),(R Z4136 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1582,Z2619,Z3712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2262228 ok2262228)
