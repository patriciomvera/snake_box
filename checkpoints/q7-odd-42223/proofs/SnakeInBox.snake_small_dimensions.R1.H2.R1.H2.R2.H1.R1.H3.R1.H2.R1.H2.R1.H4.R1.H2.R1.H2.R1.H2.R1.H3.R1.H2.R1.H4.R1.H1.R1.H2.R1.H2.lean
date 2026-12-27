import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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
private def s2272159 : Store4 := (node (node (node (node (node (lf 1161964990027055108) (lf 869299194305052832) (lf 8389599345) (lf 819284)) (node (lf 13745439023113) (lf 1712209) (lf 3522881) (lf 13745439023113)) (node (lf 1351717) (lf 140202833862875) (lf 3219847) (lf 1351717)) (node (lf 1548473) (lf 132507057873069) (lf 11543412780) (lf 1548473))) (node (node (lf 1155085) (lf 98530627489893313900199942) (lf 3326211) (lf 15033401440)) (node (lf 1270064574955225115) (lf 12544200349672429617172) (lf 3244369) (lf 1270064574955225115)) (node (lf 26940786663433) (lf 1013431976446263456) (lf 1015815) (lf 26940786663433)) (node (lf 1581241) (lf 132507192074449) (lf 126456320278586) (lf 1581241))) (node (node (lf 113261375897744) (lf 8560226109437932765320) (lf 3375385) (lf 113261375897744)) (node (lf 4228112407) (lf 66526426882073) (lf 3514795) (lf 4228112407)) (node (lf 90673421238059478307651620) (lf 131407277777063) (lf 139648178307096) (lf 90673421238059478307651620)) (node (lf 68723570860077) (lf 679987) (lf 12885917760) (lf 68723570860077))) (node (node (lf 46730922074117) (lf 14832771277) (lf 3457321) (lf 46730922074117)) (node (lf 106113677910173) (lf 14967087323) (lf 3211631) (lf 106113677910173)) (node (lf 12819226791) (lf 66527500509225) (lf 11543085096) (lf 12819226791)) (node (lf 106115691405471) (lf 14020088513050138345532) (lf 13422788680) (lf 106115691405471)))) (node (node (node (lf 2483200005) (lf 581699) (lf 8389533761) (lf 1015892)) (node (lf 84628054252196339615170568) (lf 132506252353737) (lf 3342663) (lf 84628054252196339615170568)) (node (lf 24741763391493) (lf 140202833862815) (lf 3473789) (lf 24741763391493)) (node (lf 12819308711) (lf 110621361578709332567638062) (lf 11543707692) (lf 12819308711))) (node (node (lf 9887797121270329483268) (lf 117661570236615) (lf 3514795) (lf 1015908)) (node (lf 51129237020685) (lf 103367511432038939215151126) (lf 3473749) (lf 51129237020685)) (node (lf 89464347790445215167578120) (lf 6778806307) (lf 94568200896536) (lf 89464347790445215167578120)) (node (lf 94902964506261946789871642) (lf 1085498367919587536) (lf 139650460008506) (lf 94902964506261946789871642))) (node (node (lf 11879456909) (lf 745551) (lf 3490073) (lf 11879456909)) (node (lf 12819095703) (lf 66526426865737) (lf 3457381) (lf 12819095703)) (node (lf 8707709976289488486540) (lf 1908841) (lf 105563585773596) (lf 8707709976289488486540)) (node (lf 68723839311901) (lf 8121147479) (lf 15033172035) (lf 68723839311901))) (node (node (lf 10537345173) (lf 15906480325) (lf 3244331) (lf 10537345173)) (node (lf 123708011454623) (lf 68725718605909) (lf 3482023) (lf 123708011454623)) (node (lf 35737416622125) (lf 7449960491) (lf 647208) (lf 35737416622125)) (node (lf 17114341567) (lf 140203773386943) (lf 14362001487) (lf 17114341567)))) (node (node (node (lf 581639) (lf 55531042054213) (lf 8120967233) (lf 126458199326806)) (node (lf 7969822190145161576596) (lf 8265082710607389065360) (lf 3490121) (lf 7969822190145161576596)) (node (lf 1409189) (lf 1843297) (lf 12482723847) (lf 1409189)) (node (lf 12752191638) (lf 140203907735783) (lf 12482797626) (lf 12752191638))) (node (node (lf 112161730035853) (lf 99135754527527676485877828) (lf 3244301) (lf 139653412798566)) (node (lf 121508719730843) (lf 122060287959190) (lf 3408215) (lf 121508719730843)) (node (lf 32438747504683) (lf 13134568226422340206628) (lf 10201194520) (lf 32438747504683)) (node (lf 94905178124557991190806554) (lf 1085497268139327664) (lf 13893107776) (lf 94905178124557991190806554))) (node (node (lf 11879587985) (lf 1925325) (lf 3522845) (lf 11879587985)) (node (lf 1318945) (lf 66526426767385) (lf 3408231) (lf 1318945)) (node (lf 7449485359) (lf 66527500755017) (lf 117658213859356) (lf 7449485359)) (node (lf 12685107357) (lf 8523849851) (lf 17046683715) (lf 12685107357))) (node (node (lf 1252047977422446598) (lf 663631) (lf 3522861) (lf 1252047977422446598)) (node (lf 123705863938193) (lf 68725718556749) (lf 3375481) (lf 123705863938193)) (node (lf 106114751783085) (lf 68726792478821) (lf 819240) (lf 106114751783085)) (node (lf 140200551866543) (lf 140203706269886) (lf 983119) (lf 140200551866543)))) (node (node (node (lf 40134926016521) (lf 97926681079912863791333380) (lf 3227907) (lf 139652339056726)) (node (lf 1269787) (lf 12544200349672429731908) (lf 3260747) (lf 1269787)) (node (lf 10847144907794593103878) (lf 123710025113761) (lf 14362001415) (lf 10847144907794593103878)) (node (lf 35737953443865) (lf 9372022478413690945710) (lf 12482936890) (lf 35737953443865))) (node (node (lf 9961593105864873607174) (lf 99135754527527676485861384) (lf 3293455) (lf 1015928)) (node (lf 8117414157133615890572) (lf 48934106603593) (lf 3359067) (lf 8117414157133615890572)) (node (lf 10994736874783114616866) (lf 108203214782563847118798918) (lf 126454038577176) (lf 10994736874783114616866)) (node (lf 35738222026797) (lf 1007699) (lf 12885721152) (lf 35738222026797))) (node (node (lf 1269911) (lf 6241755205) (lf 3227943) (lf 1269911)) (node (lf 35736342732825) (lf 123159866687688) (lf 3391851) (lf 35736342732825)) (node (lf 12819243183) (lf 66527500738633) (lf 131951865233436) (lf 12819243183)) (node (lf 12684992669) (lf 8255266875) (lf 123158724870216) (lf 12684992669))) (node (node (lf 1761431) (lf 1712335) (lf 3350935) (lf 1761431)) (node (lf 123708011454617) (lf 123709890977949) (lf 3473785) (lf 123708011454617)) (node (lf 132504104607917) (lf 68726792429645) (lf 17046683688) (lf 132504104607917)) (node (lf 96716463925156082222497824) (lf 8523849793) (lf 17046683727) (lf 96716463925156082222497824))))) (node (node (node (node (lf 872488965) (lf 869299194036617376) (lf 8389599329) (lf 15435874388)) (node (lf 18143619768329) (lf 101553901350691461298487312) (lf 3547567) (lf 18143619768329)) (node (lf 24741763391523) (lf 123710025195679) (lf 3391869) (lf 24741763391523)) (node (lf 1515685) (lf 132507057627309) (lf 117659287601196) (lf 1515685))) (node (node (lf 24740957921293) (lf 98531217785703672605851654) (lf 3350935) (lf 139653010145376)) (node (lf 12550643867) (lf 1761367) (lf 3375445) (lf 12550643867)) (node (lf 26940786647049) (lf 1013430876934635680) (lf 17046683655) (lf 26940786647049)) (node (lf 1515673) (lf 132507192074417) (lf 131953878499386) (lf 1515673))) (node (node (lf 1187857) (lf 8560262142083443769480) (lf 3408153) (lf 1187857)) (node (lf 10805829783) (lf 53332287332425) (lf 3375461) (lf 10805829783)) (node (lf 90673421238059478307651596) (lf 130857454854342) (lf 10469310492) (lf 90673421238059478307651596)) (node (lf 68723570860061) (lf 13651140118577370775602) (lf 139650862661696) (lf 68723570860061))) (node (node (lf 46731190509573) (lf 15906513101) (lf 3506473) (lf 46731190509573)) (node (lf 123705863954589) (lf 14832853147) (lf 3285391) (lf 123705863954589)) (node (lf 16040452263) (lf 132506789404873) (lf 12482723880) (lf 16040452263)) (node (lf 140200686117051) (lf 2089087) (lf 139651399532616) (lf 140200686117051)))) (node (node (node (lf 4630683653) (lf 680003) (lf 8389402689) (lf 17046683732)) (node (lf 84628054252200188107210760) (lf 123709085524113) (lf 3375433) (lf 84628054252200188107210760)) (node (lf 55528357437477) (lf 140202699612375) (lf 3539325) (lf 55528357437477)) (node (lf 12819161239) (lf 110621361578709332299202606) (lf 11543740460) (lf 12819161239))) (node (node (lf 95118293082253) (lf 126457663258823) (lf 3547567) (lf 17046683748)) (node (lf 51131384569877) (lf 103367511405016791359471638) (lf 3490133) (lf 51131384569877)) (node (lf 89464347826474012186542088) (lf 7181492323) (lf 102264782405656) (lf 89464347826474012186542088)) (node (lf 94905178124558541550665770) (lf 1085498367919587504) (lf 12885450816) (lf 94905178124558541550665770))) (node (node (lf 14026940557) (lf 876623) (lf 3522841) (lf 14026940557)) (node (lf 14966579351) (lf 48933972287513) (lf 3506533) (lf 14966579351)) (node (lf 8707709976289488437388) (lf 66527500755045) (lf 109961632350236) (lf 8707709976289488437388)) (node (lf 68723570745373) (lf 8523800679) (lf 16107044931) (lf 68723570745373))) (node (node (lf 1237015) (lf 13758931085) (lf 3375405) (lf 1237015)) (node (lf 106113677893785) (lf 51133398294557) (lf 3359091) (lf 106113677893785)) (node (lf 35737416605737) (lf 109412288176133265261609002) (lf 688168) (lf 35737416605737)) (node (lf 140200686117039) (lf 17114710238) (lf 15033172047) (lf 140200686117039)))) (node (node (node (lf 1122313) (lf 55531042086981) (lf 3162371) (lf 131955757547606)) (node (lf 7969822186296669536392) (lf 5839167571) (lf 3162443) (lf 7969822186296669536392)) (node (lf 1368103) (lf 123710025212121) (lf 12885426183) (lf 1368103)) (node (lf 12349390998) (lf 132507192058031) (lf 109963645616186) (lf 12349390998))) (node (node (lf 647185) (lf 99135754491495030974873608) (lf 3211535) (lf 16107110512)) (node (lf 121508719730837) (lf 999917878962077846) (lf 3473751) (lf 121508719730837)) (node (lf 32438613270563) (lf 13134550210374361710628) (lf 10201235480) (lf 32438613270563)) (node (lf 104466222637226) (lf 974947) (lf 12885590080) (lf 104466222637226))) (node (node (lf 7674638256168252833928) (lf 1925339) (lf 3277089) (lf 7674638256168252833928)) (node (lf 18144022470681) (lf 123709622509769) (lf 3457383) (lf 18144022470681)) (node (lf 7449468971) (lf 66527500754985) (lf 123155772080156) (lf 7449468971)) (node (lf 12953559213) (lf 8389615707) (lf 13422420040) (lf 12953559213))) (node (node (lf 1253527) (lf 647239) (lf 3359035) (lf 1253527)) (node (lf 123708011454621) (lf 51132995575837) (lf 3408249) (lf 123708011454621)) (node (lf 132503030849709) (lf 59930565189677) (lf 16107044904) (lf 132503030849709)) (node (lf 17114325167) (lf 8523849849) (lf 1695864) (lf 17114325167)))) (node (node (node (lf 40134926082057) (lf 1671365) (lf 3252619) (lf 15033204832)) (node (lf 32437673631771) (lf 12544200349672429731860) (lf 3293515) (lf 32437673631771)) (node (lf 15503581351) (lf 1013431976714764496) (lf 15033171975) (lf 15503581351)) (node (lf 66524816023593) (lf 1974385) (lf 117660227125306) (lf 66524816023593))) (node (node (lf 1302673) (lf 119311039013063) (lf 3326223) (lf 17046683768)) (node (lf 1302559) (lf 66526426882133) (lf 3490139) (lf 1302559)) (node (lf 102816082665643) (lf 108203214782563847118798886) (lf 131951596797976) (lf 102816082665643)) (node (lf 35738222026781) (lf 1007667) (lf 126456722931776) (lf 35738222026781))) (node (node (lf 1220629) (lf 7315497029) (lf 3375401) (lf 1220629)) (node (lf 53328528777241) (lf 119311374549144) (lf 3178861) (lf 53328528777241)) (node (lf 16040468655) (lf 66527500738601) (lf 10469965852) (lf 16040468655)) (node (lf 1564735) (lf 8255135803) (lf 13422592072) (lf 1564735))) (node (node (lf 14429708439) (lf 1695943) (lf 3375425) (lf 14429708439)) (node (lf 123708011454609) (lf 123709890863261) (lf 3506553) (lf 123708011454609)) (node (lf 132503030833297) (lf 68726792429613) (lf 102266124582956) (lf 132503030833297)) (node (lf 106115691421873) (lf 8523817073) (lf 17047347326) (lf 106115691421873))))) (node (node (node (node (lf 4630585349) (lf 869298094524989600) (lf 8389599297) (lf 16107044948)) (node (lf 18143619751945) (lf 132506252353741) (lf 3178821) (lf 18143619751945)) (node (lf 55528088969251) (lf 140202833862871) (lf 3416479) (lf 55528088969251)) (node (lf 12684927125) (lf 130307833036972) (lf 123156845821996) (lf 12684927125))) (node (node (lf 24740957888517) (lf 98531217821735768159698950) (lf 3416479) (lf 16107044964)) (node (lf 1286173) (lf 103367511432038939215151174) (lf 3391829) (lf 1286173)) (node (lf 89462576903014139050622984) (lf 6913040483) (lf 85772107743256) (lf 89462576903014139050622984)) (node (lf 12953526425) (lf 132507191877809) (lf 12483231802) (lf 12953526425))) (node (node (lf 5435957261) (lf 8560262142083443753096) (lf 3424537) (lf 5435957261)) (node (lf 12819112095) (lf 66526963769429) (lf 3391845) (lf 12819112095)) (node (lf 90673421238057828838834188) (lf 130857454854310) (lf 94568469331996) (lf 90673421238057828838834188)) (node (lf 35738221912093) (lf 8523817079) (lf 13422362691) (lf 35738221912093))) (node (node (lf 1253525) (lf 14027432077) (lf 3522857) (lf 1253525)) (node (lf 106113677910169) (lf 1810525) (lf 3309935) (lf 106113677910169)) (node (lf 16040583343) (lf 15638249672) (lf 12885426216) (lf 16040583343)) (node (lf 12953575599) (lf 8523735135) (lf 688207) (lf 12953575599)))) (node (node (node (lf 188423) (lf 811075) (lf 8121098337) (lf 123159664394326)) (node (lf 84628054252200188107194376) (lf 132505178546321) (lf 3408201) (lf 84628054252200188107194376)) (node (lf 55528088969221) (lf 140202699579551) (lf 3383707) (lf 55528088969221)) (node (lf 104465954029718) (lf 132507192090855) (lf 139649520484396) (lf 104465954029718))) (node (node (lf 112710479126669) (lf 126458200178887) (lf 3178765) (lf 15436021862)) (node (lf 85837127663781805736280084) (lf 103367511432038939215052822) (lf 3539285) (lf 85837127663781805736280084)) (node (lf 89464347826477860678582280) (lf 6913024035) (lf 105563317338136) (lf 89464347826477860678582280)) (node (lf 94905178124558541550665754) (lf 1085498367919390896) (lf 109964048269376) (lf 94905178124558541550665754))) (node (node (lf 10805715081) (lf 12175328519692063703106) (lf 3244315) (lf 10805715081)) (node (lf 14966841503) (lf 66526426865689) (lf 3539301) (lf 14966841503)) (node (lf 3288719403) (lf 57731273498697) (lf 13892812828) (lf 3288719403)) (node (lf 12953559227) (lf 7986798679) (lf 983107) (lf 12953559227))) (node (node (lf 47830836387863) (lf 15906611405) (lf 3391789) (lf 47830836387863)) (node (lf 123705863938201) (lf 68725987057749) (lf 3391859) (lf 123705863938201)) (node (lf 26941055115281) (lf 16040960235) (lf 14362001448) (lf 26941055115281)) (node (lf 140200686117023) (lf 17114710206) (lf 819279) (lf 140200686117023)))) (node (node (node (lf 22541666164741) (lf 55531042021381) (lf 3187075) (lf 14362280022)) (node (lf 7969822190145161576584) (lf 6107603027) (lf 3195211) (lf 7969822190145161576584)) (node (lf 56627600613411) (lf 123710025212113) (lf 13422362631) (lf 56627600613411)) (node (lf 12752044182) (lf 140203907735727) (lf 12482895930) (lf 12752044182))) (node (node (lf 647199) (lf 99135754527523827993837576) (lf 3244303) (lf 16107143280)) (node (lf 8117288054694580748428) (lf 122060220711062) (lf 3490135) (lf 8117288054694580748428)) (node (lf 58827831877675) (lf 13134568226422339960868) (lf 123155503644696) (lf 58827831877675)) (node (lf 104466222637210) (lf 974931) (lf 117660629778496) (lf 104466222637210))) (node (node (lf 1237141) (lf 128657491869900) (lf 3359011) (lf 1237141)) (node (lf 35736342749209) (lf 123709622509721) (lf 3506535) (lf 35736342749209)) (node (lf 7449468967) (lf 57731273269289) (lf 10469802012) (lf 7449468967)) (node (lf 12953559197) (lf 8389615675) (lf 13422461000) (lf 12953559197))) (node (node (lf 10671562903) (lf 778319) (lf 3391803) (lf 10671562903)) (node (lf 106113677861009) (lf 68725718556701) (lf 3424633) (lf 106113677861009)) (node (lf 132504104607919) (lf 68727060930661) (lf 983080) (lf 132504104607919)) (node (lf 17114325151) (lf 8523849841) (lf 1015887) (lf 17114325151)))) (node (node (node (lf 110511187435657) (lf 1630279) (lf 3260675) (lf 131956428636256)) (node (lf 50031738724379) (lf 12544182333624451366932) (lf 3342667) (lf 50031738724379)) (node (lf 15436464295) (lf 1013431976714764448) (lf 16107044871) (lf 15436464295)) (node (lf 66524816023577) (lf 132507192107241) (lf 123157785346106) (lf 66524816023577))) (node (node (lf 1433745) (lf 8560262142083443769540) (lf 3227927) (lf 17046683772)) (node (lf 2080595991) (lf 48934106603545) (lf 3277149) (lf 2080595991)) (node (lf 128655344124075) (lf 108203214755541699262988326) (lf 10201530392) (lf 128655344124075)) (node (lf 68723839311931) (lf 811091) (lf 131954281152576) (lf 68723839311931))) (node (node (lf 15944596496389) (lf 5167947789) (lf 3408169) (lf 15944596496389)) (node (lf 35736342700049) (lf 6376104027) (lf 3244397) (lf 35736342700049)) (node (lf 11745452199) (lf 57731139051561) (lf 10469998620) (lf 11745452199)) (node (lf 12953575611) (lf 8389501021) (lf 131954818023496) (lf 12953575611))) (node (node (lf 1253401) (lf 1827023) (lf 3408193) (lf 1253401)) (node (lf 2617548835) (lf 121510666272924) (lf 3539321) (lf 2617548835)) (node (lf 132504104607889) (lf 59930162339885) (lf 105564659515436) (lf 132504104607889)) (node (lf 869299194305118384) (lf 8523817057) (lf 14362001492) (lf 869299194305118384))))) (node (node (node (node (lf 1409392645) (lf 565315) (lf 8389533793) (lf 983124)) (node (lf 84628054252200188107210772) (lf 132505178579089) (lf 3227975) (lf 84628054252200188107210772)) (node (lf 55528357404707) (lf 123710025162911) (lf 3441021) (lf 55528357404707)) (node (lf 103366442385556) (lf 1957999) (lf 131952938975276) (lf 103366442385556))) (node (node (lf 9887797112474236461060) (lf 127008023060679) (lf 3482023) (lf 983140)) (node (lf 51129505521685) (lf 103366625961301253300994070) (lf 3424597) (lf 51129505521685)) (node (lf 89464347826477860678582308) (lf 7181475939) (lf 10200875032) (lf 89464347826477860678582308)) (node (lf 12953526425) (lf 132507057856689) (lf 12483264570) (lf 12953526425))) (node (node (lf 9731940489) (lf 647245) (lf 3473689) (lf 9731940489)) (node (lf 14966595743) (lf 53332287332377) (lf 3424613) (lf 14966595743)) (node (lf 90673421238059478307602444) (lf 130857387475110) (lf 102265050841116) (lf 90673421238059478307602444)) (node (lf 68723839311917) (lf 8121147495) (lf 14362001475) (lf 68723839311917))) (node (node (lf 1286293) (lf 14832738501) (lf 3162411) (lf 1286293)) (node (lf 123705863954585) (lf 53332555817045) (lf 3342703) (lf 123705863954585)) (node (lf 1450033) (lf 1925227) (lf 13422362664) (lf 1450033)) (node (lf 12953575583) (lf 115457101795695841518534718) (lf 1695828) (lf 12953575583)))) (node (node (node (lf 319495) (lf 1613893) (lf 8121098305) (lf 14362116182)) (node (lf 6789122479188201341064) (lf 132506252353681) (lf 3457353) (lf 6789122479188201341064)) (node (lf 55528357404677) (lf 9371950412022486253726) (lf 3506559) (lf 55528357404677)) (node (lf 12752191654) (lf 140203907735787) (lf 105565599039546) (lf 12752191654))) (node (node (lf 112711552868493) (lf 1646665) (lf 3195149) (lf 15436054630)) (node (lf 85837127663781805736230924) (lf 122060287959238) (lf 3359063) (lf 85837127663781805736230924)) (node (lf 89464347826477860678565896) (lf 13134568226422340206660) (lf 109961363914776) (lf 89464347826477860678565896)) (node (lf 94905178124558541550600218) (lf 1085498367650955440) (lf 12885549120) (lf 94905178124558541550600218))) (node (node (lf 11879456905) (lf 1794253) (lf 3277083) (lf 11879456905)) (node (lf 8191210140627843104918) (lf 66526963769369) (lf 3359079) (lf 8191210140627843104918)) (node (lf 3288719399) (lf 57731273498665) (lf 10469670940) (lf 3288719399)) (node (lf 12685107373) (lf 13872496543862660726840) (lf 1015875) (lf 12685107373))) (node (node (lf 1252017190694215686) (lf 14832738445) (lf 3440941) (lf 1252017190694215686)) (node (lf 106113677893777) (lf 68725987057693) (lf 3252619) (lf 106113677893777)) (node (lf 35737416572945) (lf 1941613) (lf 15033172008) (lf 35737416572945)) (node (lf 17114325179) (lf 17114579134) (lf 16107044943) (lf 17114325179)))) (node (node (node (lf 22541666230281) (lf 97926090784102505085681668) (lf 3195139) (lf 14362312790)) (node (lf 7969822190145161560200) (lf 46734814781461) (lf 3244363) (lf 7969822190145161560200)) (node (lf 56628003282983) (lf 123710025212065) (lf 688135) (lf 56628003282983)) (node (lf 1515577) (lf 140203773485287) (lf 13893058618) (lf 1515577))) (node (node (lf 647215) (lf 99135754527527676485877768) (lf 3260687) (lf 139654083887216)) (node (lf 8117414157133615939724) (lf 1777753) (lf 3539287) (lf 8117414157133615939724)) (node (lf 58827831894059) (lf 1892455) (lf 10201366552) (lf 58827831894059)) (node (lf 1548349) (lf 1007715) (lf 123158187999296) (lf 1548349))) (node (node (lf 1269909) (lf 1679437) (lf 3457315) (lf 1269909)) (node (lf 18143888220177) (lf 123709622395033) (lf 3359083) (lf 18143888220177)) (node (lf 11879702695) (lf 62129454227497) (lf 126454307012636) (lf 11879702695)) (node (lf 106115557073053) (lf 8523833403) (lf 117661166649416) (lf 106115557073053))) (node (node (lf 14429659287) (lf 909391) (lf 3522875) (lf 14429659287)) (node (lf 123705863905425) (lf 105181121531399715726917660) (lf 3449251) (lf 123705863905425)) (node (lf 106114751766673) (lf 68727060930605) (lf 1015848) (lf 106114751766673)) (node (lf 4362592313) (lf 8523849825) (lf 1695868) (lf 4362592313)))) (node (node (node (lf 13422952585) (lf 56630687899719) (lf 3285391) (lf 15033368672)) (node (lf 1270046982769180699) (lf 12544200348022960848916) (lf 3211601) (lf 1270046982769180699)) (node (lf 22542605918217) (lf 1013431976714698912) (lf 983047) (lf 22542605918217)) (node (lf 66524279021593) (lf 132507192107217) (lf 12483067962) (lf 66524279021593))) (node (node (lf 1433759) (lf 7969930299079227113608) (lf 3277079) (lf 1433759)) (node (lf 6375596059) (lf 66526426882121) (lf 3318163) (lf 6375596059)) (node (lf 1417261) (lf 108203214782563847118569510) (lf 10201563160) (lf 1417261)) (node (lf 33539064438813) (lf 811059) (lf 12885884992) (lf 33539064438813))) (node (node (lf 46731190542357) (lf 7315628109) (lf 3424553) (lf 46731190542357)) (node (lf 87046201075363972919787536) (lf 104576584825608357357961242) (lf 3309933) (lf 87046201075363972919787536)) (node (lf 16040452267) (lf 66528037642281) (lf 139648446742556) (lf 16040452267)) (node (lf 106115691405487) (lf 8389500989) (lf 13422755912) (lf 106115691405487))) (node (node (lf 18143619768341) (lf 1958095) (lf 3440961) (lf 18143619768341)) (node (lf 87650737709102135901454371) (lf 1826911) (lf 3187075) (lf 87650737709102135901454371)) (node (lf 3959840803) (lf 110016824881924623630434348) (lf 109962706092076) (lf 3959840803)) (node (lf 869299194305118368) (lf 8523817025) (lf 15033172052) (lf 869299194305118368))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38e07880e30081 0xc8231fc50509e5 0x125a320c28f01f6 0x4126841909de) (w 0x191628284a48c87 0x1202323c3530acd 0x13a426444818856 0x106620d84188c93)) (q (w 0x10c6218841b8002 0x10ca325c0af0052 0x401c84170a02 0x2b4012809b0c9b) (w 0x14342674025815e 0x193e147831e899f 0x522281c5050a05 0x10a4255413d827a))) (q (q (w 0x12ae107829c8853 0x102328c2f9063d 0x102329c0e901f6 0x10ea32ac0e501ea) (w 0x1224211c0390846 0x69c32a82028877 0x13ae27583c28cab 0x16b232bc5050885)) (q (w 0xbe412a4659838e 0x133c278465b85f6 0x13d627b84f48cbb 0x125232fc06b0321) (w 0xe412684330a02 0x6440b0811c8cc3 0x69c2b246638326 0x131e27b84c68ccb)))) (q (q (q (w 0x1914279466788de 0x19ae27983ce8cd3 0xa72236c50508d9 0x19be15d866d8526) (w 0xdec0a386670669 0x19c628284c48ccf 0x114231fc63f0989 0x31402044518856)) (q (w 0x12a233ac1590ce7 0x10233bc4c909d2 0x7a41f641e183c2 0xc941a583328cf3) (w 0x142627485088cf7 0x102213c42709f1 0x7d40c8467d872a 0x1a060ee81908cff))) (q (q (w 0x1a0e0f581ed0081 0x782342c1ef0321 0xc141f741df83be 0x1a1e0dc85a683c3) (w 0x932344c1cf0369 0x3cc1014495892a 0x129e27b84a68d17 0xa4c154468d8a0e)) (q (w 0x1a4619283308d1f 0x105620a84930499 0x56e028815b0081 0x102249c4010ab9) (w 0xfbc1ca81ed0c82 0x190615b854d07d6 0x1524349c4050ab9 0x124c2ac46418c82))))) (q (q (q (q (w 0x102320c3050c82 0xb142a74695851a 0x102320c6410aa6 0x153a34bc17d02ea) (w 0xf3c32085510576 0x157c1f9855c8c83 0xe441f546418c82 0x157c24983050ab2)) (q (w 0x15441e38557078a 0x1572249c6410792 0x124c2a985518806 0x155c1a985428927) (w 0x152c1b085428aaf 0x190603a80408a97 0x19f234cc38d0685 0xfc233ec0e901f6))) (q (q (w 0x1a5c0f6869b8612 0x1a7e1c883af0d3b 0x157c2a482890aae 0x10041f984050ab2) (w 0x124c1a4854d0aba 0x124c2a585510aa6 0x31c02880408927 0x12be28684ae818f)) (q (w 0xcc22a5c0770325 0x11222a6c3e1076e 0x112604384fb0982 0x107e126841f0931) (w 0xb2424cc351079d 0xf1c3184551878e 0xb2c00d808c8aaf 0x1a8e03b81908d43)))) (q (q (q (w 0xa72352c2110cd9 0xcba353c333077a 0x19c422e46a9864a 0x195e32b84a48d57) (w 0x111e23084e9088d 0x129625284c50d4d 0xa7224bc4970499 0xecc1da83330cee)) (q (w 0x129421284f3079e 0x1296039808e884b 0xa6a22fc4f708bd 0xf2414983cf0cd2) (w 0x1ab627883ce898b 0x2e2213c42708c1 0xce202bc0b700ae 0x10cc01c40b7864a))) (q (q (w 0x10ae215844a8867 0x1322222c4f70889 0x5c4020444b8a12 0x87c19e417182ee) (w 0xf84346829a88c3 0x13de10886a88993 0x190a284c3b90535 0x61a195c32b065a)) (q (w 0x584339468d83aa 0x642339c1930322 0x127412646a9832e 0x1abe1c88342893b) (w 0xa62358c21d0549 0x104c00046698cd2 0xddc312441389fe 0xa4c155437786f6)))))) (q (q (q (q (q (w 0x9fc13c83ae8d67 0x1ade34183ee8d6b 0x1ae60f981f50081 0xb5c19083090d2d) (w 0x1a0c34d46bb81f2 0xc8414586b68d37 0x79402046bd860a 0x98411e46bf83ce)) (q (w 0xf142ab46c184ce 0x9b41b682548aaf 0xa6a361c3af0762 0xa5c19946c58526) (w 0xb4c35e4297877a 0xe3c1c083ac8d7b 0xbf605282fc8d8f 0x1b261b18391075d))) (q (q (w 0xeb232dc65b0a8d 0xb3429a46cb8706 0x138c21b46cd858a 0x1af635e859a886f) (w 0xeaa367c39707d9 0xd641e746d18722 0x98413683ac8da7 0xace03b82b284c3)) (q (w 0x100436ac3f30c6d 0x1b6603d81908daf 0x28400084190899 0x5ec0b980408143) (w 0x106628684ea82e7 0x642226c361079d 0x14433a44eb80f2 0x11ce28684728ceb)))) (q (q (q (w 0xcd223bc48308ed 0xcea36dc4f90c92 0xd7c31246dd870e 0x105c000435f86b6) (w 0x10de21b8038882f 0x80a36fc3250675 0x9fc1cc46e183d2 0xc3e13e830e8733)) (q (w 0x31a13cc2790521 0x9fc0ad40c784fa 0x1c6006807082b7 0x882141c2710505) (w 0x4411142218022 0x89600882248447 0x86210bc207042d 0x9dc1c44219840e))) (q (q (w 0x1be006806e8523 0xe2a08cc00f0231 0xd2c348438984ee 0x196e2cb865a8717) (w 0xcaa262c2bb0989 0x1ad4361432b841a 0x1ad614486ba8d23 0x2012c1bf0049)) (q (w 0x107400044218842 0x107621a80388003 0x3fa01cc4390071 0x115407f443588ae) (w 0x93624d824c81ff 0xb7a21cc4bb05bd 0x13641b542df8972 0xdae26b836a88ab))))) (q (q (q (q (w 0x3fa1e1c4ed0785 0x143416f40ff8a1a 0xdae286836a85bf 0x134a22bc4e9091d) (w 0x13a421a448f89d2 0x12462608490886b 0x10e224dc4c10969 0x141423a44398982)) (q (w 0x1156282845488eb 0x11c21e1c5050785 0x120c23244718906 0x119e27f846688cb) (w 0x105a217c501085d 0x140424a44178a02 0x121e27784868907 0x116221ec4ef0879))) (q (q (w 0x138c000445989de 0xe625f80388003 0x1082126c4bf0499 0x824110442188f2) (w 0x88e10482228443 0x882104c2090449 0x9cc111422184e6 0x82613982088447)) (q (w 0x8a2112c27b0455 0x9ec116422984f6 0x8b62cb86bc8457 0x14a13dc3290831) (w 0xec223cc01d051a 0xa3c1914495851e 0x186c1ad856e896b 0x12ee085812e8973)))) (q (q (q (w 0x51a25fc5b104a9 0x3fa011c16d0046 0x88a07fc133065a 0x472196c41d090e) (w 0x12bc22044c1866e 0x135e085833089a7 0x65226cc6710919 0x10b2271c11300d6)) (q (w 0x9c09a842d882a 0xd120a3c1470282 0xa6a274c1270226 0x1a5a173c29505ce) (w 0x85420b44ed83ce 0xa5c20c44ef853a 0x1c227fc1050652 0x13fa038c437087e))) (q (q (w 0xb7414d443f82fe 0x81c14e44ff852a 0x13fc16f45018416 0xb7e14a809d05d6) (w 0xbde20f84bd05ed 0x96614d82590539 0x12140bf827b0431 0x86624e84150842)) (q (w 0xbda13dc01b0255 0x414198441584b2 0x107e32f82a88663 0x1a3a25ec289063d) (w 0x35c04644ff8792 0xa1418f40d7802e 0x5b60b6812e8a0b 0x952286c5e704a9))))))) (q (q (q (q (q (q (w 0x7a40c845e78bee 0x6840f4818e8cbf 0x9a35ec1130d77 0x1b0e0a081430212) (w 0x4b2371c3690271 0x4ba372c12f01fa 0xfc2373c015021a 0x1ba6182864f0d72)) (q (w 0x7fa375c0dd0839 0x7fa376c1e90342 0x13b60d0820509da 0x12aa377c1e907e1) (w 0xca419844ab80b6 0x30405e81b08663 0x82c10382988183 0x7540e985448363))) (q (q (w 0x1bc616885d48417 0x1a9a379c2950531 0x19c43228215021a 0x125c194841a8deb) (w 0x1be61c783ea8def 0xf0a37dc327065d 0x135a1e1c17f0652 0xb4c19146fd864e)) (q (w 0x188c2f186190512 0x141c25382a08dff 0x26c06980ac8e03 0x1b1615e86c481a7) (w 0x154a336c2bd0cd9 0xa62381c58503ae 0xd74382c32f077a 0xdec26b47078422)))) (q (q (q (w 0x5e40e982048e13 0x5ec14386ca8e17 0x1936036864c8d97 0x190237ec3730df9) (w 0x1afc0c781910236 0x1740464641834a 0x10ec110405d802a 0x88619d8339022e)) (q (w 0x6d221dc20f047d 0x58c1f640a38146 0x111c04541b582c2 0x1c3623f81f8888f) (w 0x134e15484d3010d 0x36414d8657010d 0x19de33b82988e1f 0x19142584711865e))) (q (q (w 0x8d408f833c8e27 0x19c422b848f0666 0xce211ac4b10966 0xc9411a4715843e) (w 0x133c19c4235869a 0xccc009843a8e2f 0x1c6614982a48877 0x38435f817103f9)) (q (w 0x30c0c8471b81de 0x1c7e24784a88e3b 0x1344390c6450531 0xcbc26c823089a3) (w 0x1c8e1c1825489b3 0x190a392c061082d 0xfc2393c371020a 0xd9233ec2030cfa))))) (q (q (q (q (w 0x13142cd4729845e 0x151c18282f500be 0x16740f4868b07e2 0x16a4202858f0806) (w 0x1a742d2819f07e6 0xd242cb87290722 0x163c1f985a90ac6 0x167420085a3080a)) (q (w 0xf82345c5a50806 0x6842c7469d8772 0x1a2e34585a5080a 0x3e41f986e10b51) (w 0x163c345852b034a 0x1694201859d080a 0x1a5c1d1869a8d17 0x17c295469b82fa))) (q (q (w 0x8b432d82d7098a 0x194c25e832105ca 0xfc40cb838f072a 0xa242d285970cfa) (w 0x45c086864c8cfb 0x13fc19d83310716 0x13cc25784cf0ce2 0x6941e7852b09e2)) (q (w 0x1041018043032e 0x16541c383950ca6 0x1a6c1a485110b22 0xaec19283c70b2e) (w 0x1b1c39145118b4a 0x3e429545918b2e 0xf3c0cb819f0406 0x15ec384867109e6)))) (q (q (q (w 0xaec28883ad0b22 0xc2418083050b36 0x158c1a4867d05fe 0x1b242d08325078e) (w 0x1a2c2c9859f0512 0x163c1f985a90d36 0x165c201859d080a 0x14462d284010b46)) (q (w 0x165627986710e11 0x10142c781e90a21 0x14462d283f30b52 0x7a433e83530ac5) (w 0x167414486c90b42 0x163c20085a30806 0x16941f985a9080a 0x19540f082da8cfb))) (q (q (w 0xe54329832103d2 0x100c2ce8597075e 0x10142c784010b46 0x19562d283f30b52) (w 0x19f432a828f0d6d 0x168c201859d0b2e 0x16a4202858f0802 0x195628885a507e6)) (q (w 0x1a0c020839507d9 0x154233ec597051e 0xa940cb84af09e2 0xfa410f86530406) (w 0x1a7c1d785a1072a 0xbfc2cb85930cfa 0x169415d83c90612 0x164e182859b0526)))))) (q (q (q (q (q (w 0xc942b18595079d 0x15ec0cb859f0696 0xfa42c886530406 0xebc1d885a1072a) (w 0xaec2c982890d92 0xc04182859b0792 0x100c2ce85970caa 0x10142c784010b46)) (q (w 0x14442d283f30b52 0x67c02f84c48a23 0x169435a822d0a56 0x165c34b80e90ac6) (w 0x1d433f422d85ca 0xa8c16d81a70b23 0xe3c32d822d0642 0x158c1c885a106a6))) (q (q (w 0x1a0c1f883a5063e 0x1a5c074830902fa 0xfcc2d485110b2e 0x10042d184050b1e) (w 0x8b62d284030b3a 0x1a0c11681e10b35 0x16742cb851102fa 0x163c20085a30806)) (q (w 0x16941f985a9080a 0x144631f83ce845b 0x8b42cc45938716 0x16560f4858e845b) (w 0xe541d6831907e1 0x74c2bd43198ca6 0xc64100859f06f6 0x16542c7859706de)))) (q (q (q (w 0x15ec1bd859e8403 0x8b42c7820102f2 0x10042d183f30b52 0x169420284030b3a) (w 0xfac06683ec8403 0xc141f5422d8722 0x7f438e815a8633 0x1a522cac1e903fe)) (q (w 0x102116c6c9045a 0xe341a240e181c2 0x38607780e08b2f 0x822077c3910631) (w 0x82611c8233057e 0x53e0a8814f0675 0x5462098485042d 0x85e0938427079d))) (q (q (w 0xcba119c3270ded 0x6b2209c29d077a 0x70c2af4485837e 0xbd4362459b8b52) (w 0x168600f80948b3f 0xfba2d1c38d068d 0x4dc20e46538602 0x86c11e4655892e)) (q (w 0x19f60ee81fc8cb7 0x1c1233fc0550321 0xf8428384a7098e 0xbd402f84c88d17) (w 0x7ac07046958526 0xcca34dc20503fa 0xc94230469f8422 0x1e415a4461869a))))) (q (q (q (q (w 0x1ade28183e08d6b 0x1bde35f86d90081 0xa72391c1dd031d 0x112c1f0429d8422) (w 0x5a60b486608897 0x1c3a394c2e1061d 0x17cc12a470f85ea 0x13fe15d84fe8e57)) (q (w 0x3fa27bc34d09ed 0x81c0a840ff82fe 0xb7e1ed82de82a3 0x1c6a326c00d0c99) (w 0x81c10c41d783ae 0x86602f870e840f 0x1c3e1c183810bcd 0x1c3225dc35d0975))) (q (q (w 0x6940c8470d88be 0xc9428884d68e37 0xdec108868a89af 0x7fc0be86828e5b) (w 0xe4272472f840a 0x84416484128073 0x139609881ae8827 0xeaa27ac4f5079d)) (q (w 0x1bd2131c3af04c6 0xdd431c46f580c2 0x19ea1bac6270c66 0x1194096463f8c7e) (w 0x118e21484628e63 0x1cce2b9835f0c65 0x17ea39ac1a103f9 0x10141f985b10dde)))) (q (q (q (w 0x65213ec27d04fe 0x19c427b427f823a 0x17cc13e85f689ef 0x84436d83ce84fb) (w 0x4fc1c245b18592 0x17de39284328be7 0x12222fdc21f0549 0xb2c2ef44898842)) (q (w 0x38e13e80e28db7 0x77a020c27d0081 0x9f434b41df84fa 0x19ce13e86728d2f) (w 0x1a0a0b9c27d02e5 0x9f435c468384fa 0x19d613e86748d73 0x5c235fc27d0d7d))) (q (q (w 0x9f412a417184fa 0x13b613e84ec84ab 0x1902374c27d0dd1 0x9f4070464184fa) (w 0x8b613e822c81c3 0x1bda0ebc27d03ad 0x9f439746ef84fa 0x9f613e869a8def)) (q (w 0x1022cac5950cf1 0xfb4186869b872a 0x1aba397c6b907de 0xd8c1d4473786c6) (w 0x19d41f847398722 0x1cee11387368ceb 0x176a39ec3910cf1 0x18b22edc36106b6)))))))) (q (q (q (q (q (q (q (w 0x184239fc615079a 0x184639f83c70792 0x18ca2abc5570c75 0xb34378473f8812) (w 0x1d0600e80408de3 0x64408d80750081 0x179a3a1c6b9031e 0xc2c1f5474585f2)) (q (w 0xe0c1c0872a8617 0x39402047478b12 0xba40a3474981ea 0x1d362c886968e97) (w 0x1d3e202840f0c69 0x1d4620284110c41 0x23a3a9c013011d 0x1d5601d80c5003e))) (q (q (w 0x14623abc113042d 0x1d6600680110d66 0x472196c2730659 0x5760ca81b302ba) (w 0x1d6e00680110559 0xcca11ac2110469 0x19de19282110cee 0x68c331c0730cc5)) (q (w 0x24402686728ebb 0x1d7e03b80938126 0x198e0d183370cc5 0x1d86192834f0e11) (w 0x1d8e0d180650ebd 0x1a3c156821f0ba9 0x115e22b84f8855b 0x18fe2a882110c7d)))) (q (q (q (w 0x88a3b2c2150665 0x4343b242238912 0x162c0de857a821b 0x2de1a580b68913) (w 0x1b3616786cd0a65 0x149a00ac0150119 0x5ac25d47658336 0x105620a85088ecf)) (q (w 0x4f2092c0830249 0x1e4158415f82be 0x56030801480f3 0x156a006c00d00e1) (w 0x66c29e407180ce 0xe0412a47698332 0x37606e84328ed7 0x1db614982bb0535))) (q (q (w 0x1dbe14982b90bf5 0xa623b8c34f0ae9 0x18e23b9c2f30426 0x1dd61ff83f987f2) (w 0x1dde0cc819d0ae9 0x1baa2fbc1170bed 0x54c37146eb81aa 0x106c0508469035e)) (q (w 0x11a615c86a482a7 0xea206ec0d501b9 0x16434446a586de 0x138c045415d82ba) (w 0x4040d181868117 0x10561dc84148d13 0x21a359c06b0d65 0xa7a371c0d900be))))) (q (q (q (q (w 0xc443664779877a 0x11861e684608d9b 0x1dba196c0110659 0x6943a6476f879a) (w 0x1d5606487548ef7 0xab2106c20d0465 0xd3c26b4233879a 0xd642d842ad878e)) (q (w 0x16c61a6867689af 0x8fa21cc2950871 0x2f400646778e82 0x185c03b853e801b) (w 0x1dfe1bc832e8efb 0xcf23c0c2f90e55 0x191a007c011001e 0xe0c1d8401186a2))) (q (q (w 0x5ac38684ba8c8f 0x187a386c01b0372 0x1c5c27847838816 0x1e160d186a28e2f) (w 0x1a1a379c2e90de5 0xcba244c489038e 0x1bcc10683330e4e 0x83610683328d0f)) (q (w 0x10e61e982e90871 0x9a393c1e10c29 0x97414c40278862 0x424081802705e2) (w 0x11c425381430282 0xaf4149850b0a0e 0x171c28c8660804f 0x50e0db80a28213)))) (q (q (q (w 0x15e17d802d00ad 0xe3c07180410e56 0xfb43298309072a 0x2d212ec63307de) (w 0x156c07182fb005a 0x1ac02c80550432 0x1cac13f80558082 0xc241c88395071e)) (q (w 0xfbc1f68293057a 0x187c31986530e4e 0x76c205840903ee 0x1a6a02cc7750c76) (w 0x7de1f783ed0612 0x9fe13987190bd1 0x193a02cc40500b1 0x1622218c0e305f6))) (q (q (w 0x59c0b583ad0706 0x171e0b983ac8a33 0x1dba084c5e90211 0x9fa329c4690e26) (w 0x48419d469b84ea 0xa1c0bd86468243 0x185c0f086208c8f 0x1c4e02c863883c3)) (q (w 0x10440ed805903c1 0xbec31041e18e26 0x45407f47278aba 0xa5414d41038206) (w 0x12bc1a586ac8f0f 0xd6c10b46ad8c5e 0x1e2e1ad86288f13 0x12bc27883cf0aee)))))) (q (q (q (q (q (w 0xe4436f862e8f1b 0x13c426783ed070e 0x15dc089835b079e 0xaf40ed806b032a) (w 0x16431486350792 0xe44356868e8dbf 0xf241f783ed05fe 0x76c31a86290dbe)) (q (w 0x1c4c20782bd00b2 0x6642bb41e183c2 0xf3a0f0c05903c2 0x78431e44498892) (w 0x141202cc77500b2 0xfac1c7825505f6 0xb34163861e83c3 0x12f416d831c858f))) (q (q (w 0xbfc3c682a8897b 0x193c17c81e08a0b 0x7bc05141e181c6 0x1cac1c085888147) (w 0x59c28c816b075a 0x117409282a68a33 0x1d2c1f041258962 0x11b42818445002a)) (q (w 0x1640fc847d08fe 0xe2200ac16b07aa 0x11bc1b584c70ec2 0xc9c09a86c308d6) (w 0x108c330842f09ce 0xdec0b583d501ba 0xbc400a40dd81aa 0x7e423e850307c2)))) (q (q (q (w 0x560b583d500b2 0xcb422c81190249 0x4cc09887610dd6 0x141c2818027098e) (w 0x5406a829302d6 0x9e15e837b0216 0x63a08cc72509dd 0x101439f42a783de)) (q (w 0x7de35c81f6865b 0xdae37482db096a 0x10d21c4c6f904a9 0xda6195833b06d2) (w 0x10561ec83db0829 0x1e2001c0030c95 0xd4c2bb442f856e 0x1e2c27a4435879e))) (q (q (w 0x59c0fc857708fe 0xcac0908576888b 0x7e4046866d000a 0x133c240842b0c8a) (w 0x13f427982eb05e6 0xe1c1e784c509e2 0x16424a83ad0692 0x1484166805f01b2)) (q (w 0x101430b83c90bea 0xab42bb4005851e 0xdbc1c186290b16 0xd9c0b4858a8243) (w 0x14142f3870f00da 0x173c2fa85210602 0x10d20b4c0430792 0x83c337864509e6))))) (q (q (q (q (w 0xe7402682db0482 0x1f41f584bd0636 0xa3c30b83c9059a 0xd2427a847e809b) (w 0xfa40b483af03f2 0xb9417582f3009a 0x111400281210526 0xa3c02c80d90792)) (q (w 0x17c16684050c2e 0x13632b86e2800b 0xf3a090c05f0b3d 0x1e0432741698cba) (w 0xa82195c0e30862 0xad4108806b009a 0x13602f82250bbe 0x15d4267834f0671))) (q (q (w 0x1b8c10c8441076a 0xabc158821d00d6 0xc941c3804d05a6 0x156c17a80ef0c5a) (w 0xc641ca872f0656 0x189c21783050df2 0x1e0c026c405060a 0x136196804d0ea2)) (q (w 0x3c42188745063d 0xad403586e30aba 0x133c2158339043a 0xd2c1e784f109fa) (w 0xe5414783c7064a 0x7dc37c862f070e 0xb3418280ef0632 0x13431c86290ea2)))) (q (q (q (w 0x13602686390e9e 0xba408b81530675 0x48436287610c9a 0x191433883c30dea) (w 0x11ec23e8473099e 0xf5419282bd0526 0x1932077c06d069e 0xabe372812d022e)) (q (w 0x2843268137035d 0x117423982070786 0xba410a82af08b6 0xa4c362866d04b2) (w 0x1b41a783d5057a 0x119437382ae8143 0x36404180a1095a 0xd3c02c80ef03f2))) (q (q (w 0x127432a84548143 0x106c17483dd02a6 0x1b1412c87610842 0x191433883c30dea) (w 0x12dc25880d508ee 0x28410c868f09a6 0xf542ba834f0a32 0x1641f681ef0b4a)) (q (w 0xa4c2e685f10a3e 0x7dc1478043057a 0x194c18083250c22 0x1854313862d05fe) (w 0x1c7c09040a1809a 0xd3c2ad833b01df 0x604089857504ba 0x1cac02a8191032a))))))) (q (q (q (q (q (q (w 0x2841c3838f07d2 0xaf4149839b0602 0x7dc01d803d0c2a 0x18b4192804d0c22) (w 0xc05740a18c4e 0x10ac228817f011a 0x12b41bd83790832 0x4841ea84c90946)) (q (w 0x156c2d280d905ea 0x1be41f7832b03de 0xa4c2e6851f0142 0xf40218615057a) (w 0xc94026861103ee 0x2e2001c6270c5a 0xb417d81910302 0xfb41c7872b00aa))) (q (q (w 0xf430a82bd0526 0x156c078805b0076 0xaba016c1f700be 0x12bc22f82a90102) (w 0x4b202ac47b08fe 0x12c423283c30bee 0x21403f868f096e 0x146402a81f901aa)) (q (w 0x16941ea87710aea 0xc0401683e903de 0x17c428f805905fe 0xaf414986270b9a) (w 0x7dc14780430c2a 0x184316804d0c22 0x17c2ad81e10006 0xe0fb803d0006)))) (q (q (q (w 0x37404c847509c9 0x1c400a80b5024a 0xbd4178810b0ab6 0x13242c482e505d2) (w 0x1440b980490aea 0x874089836f02ce 0x1abc1a283a9075e 0x147c1cd80590eea)) (q (w 0xa4c31385cd0be2 0x10c0268615057a 0xbfc0fb828f0076 0x7bc2d283d507d6) (w 0xb6001839107da 0x6c08987310959 0x177c28c834708d2 0xd241b185750452))) (q (q (w 0x189c0268615005a 0xfac18081f7051e 0x51a016c0030722 0xba4178812508da) (w 0x9c08583e1002a 0x5cc2ba822f0b12 0x8a4089836f02ce 0xd141d483af043a)) (q (w 0x17342f8851f0d5e 0x185415e82930c4e 0xa3c01d8043009a 0xf541f582ff03ee) (w 0xe441f681ef0b4a 0xb4030805f0006 0x4b42318298802b 0x84400d82e50226))))) (q (q (q (q (w 0x177c1b58519068e 0xd241b185750452 0x17c2ad80f1002a 0xe441f58301005a) (w 0xaf40fb828f0006 0x1f430a86270526 0x18e41968783009a 0xaa4271833a8007)) (q (w 0xbfc1c384af099e 0x185a00ac3ef07da 0x9e001804d080a 0xc016c4050c51) (w 0x7e404182ae8093 0x1414326814f0aee 0x105407183c3097a 0x7dc02180050aba))) (q (q (w 0x104402c807d0b4e 0x133c19b822b080a 0x1a6c27e84650902 0x7bc0f9804d095e) (w 0xa4c19284f1002a 0x8543b682e50a02 0xf3c27986450cde 0xc1e482cd0696)) (q (w 0x19ea002c0270092 0xa44109833b01fa 0x139c1ec83db0906 0x193421184330786) (w 0xd2c1e4829300da 0x1d1202ac671064a 0x38c37c84bd0862 0x1540a781f880db)))) (q (q (q (w 0x10c036850500fe 0x173c2d3855d03ee 0xe6c02c877500fa 0x120426784f3080a) (w 0x12bc3ac869b09fa 0x540f781f3009a 0xd2c19283cf09e2 0xc1e48293059a)) (q (w 0x9c002806100be 0x1cdc2f040058092 0x191438c8469043a 0xf3c27884f3095e) (w 0xbfc1e485770f16 0x162a00ac39107d6 0x8b438785e10e1a 0x1fc2228577075a))) (q (q (w 0x169c0fb828f0a0a 0x7cc1f583010792 0x541c883ed03de 0x16420280050c5e) (w 0xc0138293059a 0x1d3c00187510092 0x18ea001c7770006 0x101400180058eea)) (q (w 0xe00187750c7a 0x7240db80a30ab5 0x18e400181bd0b4a 0xc0f78142802b) (w 0x1262028014804f 0x1b1c2f383010ca1 0x3c40bd828f00ae 0x1243a8874f03ee)))))) (q (q (q (q (q (w 0xc0db80270912 0xe440ae4027802a 0x103c31a81ef07da 0x1242ae81c50b16) (w 0xc0138015036e 0x7240de8546802b 0x169c0dd855c8093 0xc01380150092)) (q (w 0x18f420280050007 0x15ac001c7750006 0x9dc01c8290802b 0xf1c0b48460804f) (w 0x6840c74039857e 0x87c1a8833c8093 0x10142ba404d8792 0x6743b240558aca))) (q (q (w 0x15940cf852c80af 0x103431a405780ae 0x15f40e0858e80b3 0x162a030c4890b82) (w 0x102c2df406d880a 0x1fe355833480e3 0x5ac085837b0976 0x42c2b2408186ba)) (q (w 0xe12041c5b90afa 0x1b4a042c24f04a6 0xb3c1e740a185a2 0x35602f80d28147) (w 0xab206cc28d075d 0x16e416080dd833e 0x15942df852d0b76 0xdec22540e38b6a)))) (q (q (q (w 0x7f407a81de81fb 0x3f43b04125840a 0x4b6039871a81fb 0x7a43c2413783d2) (w 0x53e135821a8287 0x15320a9c4030b81 0xa920aec6710a06 0xb0c39641698446)) (q (w 0xc3ae853882f7 0x1a120cac6030b76 0x194252419d80e6 0x1240da811c83bf) (w 0x18b41f9863103d2 0xbd43b6411d832a 0x47608e862e832b 0x1e1a051c35b0145))) (q (q (w 0x78c1f641b585d2 0x7de19b822483c3 0x8aa103c3370731 0xe4408e4219866e) (w 0x8961a1811c8447 0x472115c3450239 0xd8c08e422d868e 0x96619b8364849f)) (q (w 0x47212ec38d0239 0xd0408e426b872e 0xabe1c9811c854b 0x472113c2270239) (w 0x1b2408e411b8236 0xb0e274811c8563 0x472174c6d10239 0x165c08e43198c82))))) (q (q (q (q (w 0xd06357811c8657 0x4721a1c5a30239 0x1cec08e43458e7a 0xd8e39b811c868f) (w 0x4721b2c7390239 0xcdc2ab436b8d9e 0xe363a1811c86f3 0x38a08ec6990239)) (q (w 0x14241f040e3866e 0xe540f583f0866f 0x1bd40da86428723 0xb341e743938c8a) (w 0xe6615f8498872f 0x55c06180510081 0x1d40c6405183fe 0x8140be86be8187))) (q (q (w 0x1b820c6c1a503fe 0x7943a443d9834a 0x9521edc18d03fa 0x88c1f5441585c2) (w 0xf6c07286968833 0xf6e17a872c81cb 0x10a4283869d053d 0xd7419a84cb098e)) (q (w 0x1d42d0429f8422 0x10be1f986228847 0x188430f81a30cbe 0x1d442db443180e6) (w 0x10c630f84310867 0x1a0a092c1cd0249 0x10d637b81fd01ea 0x10c429a819f0add)))) (q (q (q (w 0x100430e44418c3e 0x112e31084458c3e 0x10ba22ac4c1031d 0x188430f844b068a) (w 0x10bc06e856e885f 0x1614310861b06f6 0x14d42ff82c70c3e 0xbd419b40dd8862)) (q (w 0x10be28186450396 0x37630f80dd0865 0x9e2037c0c100dd 0x45436e40c184ca) (w 0xdbc1b883930756 0x140c150833704b6 0x13c427984cf0c8a 0x9961e38325079e))) (q (q (w 0xba418582630ed5 0x131430682650446 0x172428d861b0972 0x3740bc856f0bd6) (w 0x110431083f30c46 0x187c16380030b6e 0x2bc06884ec84cb 0xf1c1e784fd08a2)) (q (w 0x110430f80dd03a6 0xeb402580c0815f 0x84057824f0446 0xfcc31180dd02f2) (w 0x12e1a486210c3e 0x6d41b8842d0051 0x10ac322815d01ae 0x2bc1e784fd09e6))))))))) (q (q (q (q (q (q (q (q (w 0x8442ec8347078e 0x17242128213042a 0x15bc06e813f0bd6 0xfcc31180030b6e) (w 0xd24262860d058e 0x110430f805f04ca 0xa630d862105ea 0x1914281836f066d)) (q (w 0xf3c01084f30296 0x187c22083c7015e 0x16dc0e98179058e 0x9941a480dd0006) (w 0x40431082f500be 0x12c0a540af8052 0x16741ea868b06de 0x88c2ec81e10422))) (q (q (w 0xa408080af049e 0x188c13283490c36 0x16dc1f9817903a6 0x37402f8003058e) (w 0xa630f862105ea 0x5e40e981a70869 0x37431084050b6e 0x18841f986230c3e)) (q (w 0xa429a861f0097 0xfcc30f40298bfe 0x78c39a40af8c42 0x16dc0bc80af0c46) (w 0x6dc0e181c90b3a 0xa631080dd0052 0x9f400181a10b6d 0x16dc38181790aa6)))) (q (q (q (w 0x37409f80290006 0x1882014c5ff0a6a 0x187c014862307e6 0x1884222861f0096) (w 0x12e1f985f48053 0x6c11b8457079d 0xa2057c36105a2 0xc4c01440c181e6)) (q (w 0x3c6078802881bb 0xa2076c0ed0051 0xa1401440f385f6 0x6d618280288203) (w 0xa20f0c3010051 0xc2401442378606 0x9e6183802884cb 0xa213ec3150051))) (q (q (w 0xa240144285862e 0xa2e14580288513 0xa2147c28f0051 0xb4c01442c785ae) (w 0xb4e16a802885a3 0xa207cc0f90051 0x3a401442d585f2 0x39e073802881d3)) (q (w 0xa207dc0fb0051 0xc8c01440f781ee 0xbe618d802885af 0xa217dc31d0051) (w 0xc840144301863e 0xb6618882d88053 0x1c72181c3cb06f1 0xd3401c4305818a))))) (q (q (q (q (w 0xc1e1e683988073 0x392184c3cd0bf5 0x3e416b40e5834a 0xabc1d74311858e) (w 0x7f2157c0410d2e 0x3a407d86970d7e 0x6842ca431389da 0xc5e20881b4862b)) (q (w 0x17e218dc1b50211 0x12c2fc431d87e6 0xf2418d85f8863f 0xdc01a8033078a) (w 0xc6e1258249048e 0x9cc138819f015d 0xc760da831c815f 0xc862f884030be9))) (q (q (w 0xc8e07c877b07b1 0x8f219bc4010bdd 0xd1e11382d10512 0x8f611382d10479) (w 0x1a5c0f6826507e1 0x17e42d782230562 0x17c42fa804b080a 0x422158c3210512)) (q (w 0xcc15d82c5068e 0x9241238037006a 0x93c2f885e50496 0x4241138340868f) (w 0xcc1e283c90bf2 0x9241238037006a 0xd0612785f10496 0xbe2158c2b10ba5)))) (q (q (q (w 0x50c2d740c7818e 0x12c20285310bf2 0x17d42f280af0d36 0x19d41d641438be2) (w 0xdbc17282230602 0xc6c26c82990bf2 0x50c1d983b5078a 0x122c24684af0c8a)) (q (w 0x15a410882310642 0x9c41a4824f0ba6 0x17b42f885e504e6 0x84435284d88637) (w 0x17e42e9822306b2 0x9c41d983c50682 0x17b42f885e504e6 0x50c2b4431b8636))) (q (q (w 0x844118848b095e 0x1794139827106b2 0xac418d85ed0be2 0x17d420182888287) (w 0xe22158c1430be2 0x9fa18dc1b50616 0x179413a85e90792 0x88c18d427f8be2)) (q (w 0x9fc0a183210202 0x9cc118848b095e 0x174c1ac85e50422 0x9c42f885ed0562) (w 0x56a0a1c5f1063e 0xb5c1d483b104f2 0x86c133826905f2 0x174c1278289068e)))))) (q (q (q (q (q (w 0xaec16282c90212 0xd40198143056e 0x92c1248247006e 0x17d419b85f10bca) (w 0x10142fa40338be2 0x3ec01440358be2 0xb4403c40378516 0x14c416982b280f3)) (q (w 0x174c0fb8569015e 0x17c401983c700f2 0x1e62f885f5063a 0xcfa057c0e90081) (w 0x16bc2b483530d7a 0x123c02585f9006a 0x17a415d87190966 0x9d413b827300f2))) (q (q (w 0xcc2f883c70bca 0x79c0b840338642 0xd60eb81ff040a 0x632025c28b047d) (w 0x40416b407981ca 0x96019802481cb 0x125a084c0330839 0xcc21b41438066)) (q (w 0x5c6019849c82b7 0x9320c6c0330905 0xcc0a341d78066 0x91e0198660828f) (w 0x32110c0330441 0xcc106400d8066 0x9260198642841b 0xda2125c0330d0d)))) (q (q (q (w 0xcc17b424d8066 0xd4c18183ce8067 0x9ce1f9860a84e3 0x3a41574275859a) (w 0x46c024427781f6 0xb5c360821a84f3 0xb441138277047a 0x13b210dc289049e)) (q (w 0x1c2a13fc1d50182 0x10ac2c686a101a2 0xa6421284ad0216 0x9fc2af82f500be) (w 0x68410d85e30422 0xed41e484030c32 0x170c315835b072e 0xfcc138860b0006))) (q (q (w 0x9c636b819f04ea 0x6dc13ac3d501f9 0x7435f86a28517 0x1dc0d280f9012a) (w 0xaec3b1861880ef 0x9c42a082b70c16 0xac61698762855f 0xbde30583db0bc5)) (q (w 0xbdc3154303858e 0x3f401d831885ef 0xa417282e1061e 0xbdc03b828905ae) (w 0x16a42af83d50606 0x74c0e681d50b1a 0x3e436b8079036e 0xd6c15784050b86))))) (q (q (q (q (w 0x100c13885410c56 0xbde01d8422855f 0xc0e34b80750e35 0x17f218dc4150051) (w 0x6d41f7431d8582 0xc8620285b2863f 0x181a19bc19b0ad5 0x3ec020433f87fe)) (q (w 0x68401a434181d2 0x74c18a403583b2 0xfcc3058321062b 0x5221a3c6090c0e) (w 0x1004304414982be 0x7a413c80e082bf 0x57c30240e18dda 0xfcc304415f8c0e))) (q (q (w 0x1d9a1b4c60704f3 0x14cc27e801b08ca 0x65c0d183070ad6 0x2fc09a802686e3) (w 0xf041dc81ad0356 0x8cc155804302aa 0x76c35c83390372 0x12bc267859900d6)) (q (w 0xa9c0c9818f08e6 0xe4183811309e2 0xd2c19283c70a2e 0x182c10f82bf045e) (w 0xd1c2c08371066e 0x1804303815f0736 0xbfc1f7402786d2 0x13426a849b0466)))) (q (q (q (w 0x7a403580490226 0x9c2d981a10cbe 0xc9415f83690c16 0x9e11786070c02) (w 0x6d407d83910ddd 0x1a5c37086090806 0x182a01cc65f00f6 0x181c0af803906d2)) (q (w 0x16ca01cc0270bfa 0x1ad2026c039067e 0x181c026860b062e 0x9c2fe822f03ee) (w 0x1d9a013c0390b66 0x14cc00d80a1084e 0x6840d185b30ad6 0xd1c2c08027032e))) (q (q (w 0x9e30383c70c02 0x494102828b0b31 0xe60d383470b02 0xe434b826504e5) (w 0xa42b582e50c0e 0xb1c14480f905ae 0x18040af80270baa 0x10ec09740398c12)) (q (w 0x13f427984650ce2 0x181c2028608809b 0xe601c807b8b66 0xe430384030c11) (w 0xab41bd86088073 0x67c30083470b02 0xe429986070ad6 0xe4405780288143))))))) (q (q (q (q (q (q (w 0x2be14481b5006e 0x17f405782790c15 0x28415b82c10d9a 0x181c01385d502be) (w 0x9e03d80390a66 0x15aa01cc7570685 0x1b84139407b833e 0x28618c817d01ea)) (q (w 0x57c0cb807b0a66 0x1ee30480270c0e 0x9c30380a102bd 0xdaa050c1a70c12) (w 0xebc1c2828f0d06 0x8b2057c22304c6 0x119409580bf8226 0x8a427e810b0036))) (q (q (w 0x93c1e7856b0baa 0xb041e482230692 0x2bc17441258bfa 0x98407d8300815f) (w 0xfc428686bf050e 0x4940da830b0df2 0x18042c08403015e 0x992057c2230a66)) (q (w 0x1a5c0f683f10806 0x57c1a38223015e 0x1ec30480270c0e 0x182430382730142) (w 0x9e30386090642 0x1a5a03dc1e10831 0x734276867d060a 0xb9418040a18342)))) (q (q (q (w 0x1be413285c6815f 0x87c38b40fb871e 0x1ae2092c351060e 0x1c12095c3ed051e) (w 0x9220aac6450ce2 0x18c14b815f820e 0x19c414c82a1052a 0xbcc0b841ad8c8a)) (q (w 0x2414c842105d6 0xcd437d83bd0652 0xd64108832f0826 0xdcc0af40098592) (w 0x1de4086415f86fa 0x80a0b8c063042a 0x199429341b981f2 0x98e14483a88467))) (q (q (w 0xb5a139c2770601 0x39c02042798512 0xd3434f40e781ee 0x79c0614287864a) (w 0xa2e14782d68187 0x6ba153c0f70129 0x91a0d4c1a90776 0x19ca04dc09d0136)) (q (w 0x1044163409d8076 0x2740478091003e 0x68c03a803b00ca 0x160d18591000a) (w 0x1cc049c1a30125 0x1cc0328092813b 0x1043a082a6835f 0x1aca123c18b02c2))))) (q (q (q (q (w 0x3dc0258095043a 0x1d7a025c0410e82 0x1a52153c1a305a6 0x80a155c2bd06f6) (w 0xc0c0dc42bf8682 0x160c03b857e85d3 0xbce15d82c90a52 0x15f2123c2c7048d)) (q (w 0x162a036c58900da 0xc162c4830387e6 0x1b40f483078b1a 0x67c1a984488617) (w 0x163437080d10ac2 0x82c1e3805f060a 0xc1603685890b02 0xd4c18bc4c50b05))) (q (q (w 0x1a5c2b086d9033e 0x16242008587060a 0x82c02f858b05ea 0xfc2182c58100da) (w 0xc8611186970196 0x161c1908403057d 0x46c1f9858d0802 0x16240358305031e)) (q (w 0xc160c8806d0b16 0x161c190c74d0371 0xfcc20084030b1a 0x162c2c483050a52) (w 0x3a434b430580da 0x14602881fc81d3 0x61e182867f030d 0x61c0f483030b19)))) (q (q (q (w 0x8120c3c58900da 0xff42c383410d2e 0xbca181c58907f6 0x162415b82cd058a) (w 0x161a162c58100da 0x24420080750d2e 0x1afc10181850b16 0xb140c3806d0b12)) (q (w 0x740c2809685e7 0x3e4162818705e6 0x16320c2c06d058e 0x7a40f281e70606) (w 0xb1603681ff030f 0x7402584ab012d 0x12e14982c7007a 0x1b407c81850589))) (q (q (w 0x7fc07481fc830b 0x484060854481d3 0x1604036858b03fe 0x61c32285830a52) (w 0x162a0c3c18500da 0x1604036820b0242 0x14a40c3864503fb 0x162a0c3c583030a)) (q (w 0x162407485870802 0x1302162c30b00da 0xd9427f82ff0722 0x197c35d828900d6) (w 0x10042c6836f0b0e 0xbd41ea83f307c2 0x129c2c5857b0a0e 0x1b410581fd039a)))))) (q (q (q (q (q (w 0x12c42c085830b12 0x14a40c382c5036e 0x61618584eb030a 0x16240c284030b15) (w 0xd840cf827a830b 0x7f609b806c830f 0xc5a13dc1e90641 0x15842758361033e)) (q (w 0x6142bf858900be 0x82c2c0858b05ea 0x7a432f804900a2 0x7f4294418580da) (w 0x1b40d08307030a 0xef43bf824a80db 0xd2c288867a830b 0xb1c07c809683fb))) (q (q (w 0xc7c01b86828497 0x922162c2d1036a 0x119416142e785ce 0xa5417582988587) (w 0x8440d881ac85d7 0xdf41b9864506b2 0xa24127823c835b 0x8f6323806c8363)) (q (w 0xe3c095838101f5 0x4ae0bc806c81f7 0x19c437a81850531 0xd7416582110c8a) (w 0x4e60a6813882f3 0x179a0a6c0e70051 0x10042bb41858e4e 0xc29b42f38ae6)))) (q (q (q (w 0xc0411b86968607 0xf8211bc2770762 0xc42182c3d106f6 0xb8401443078512) (w 0xa241638277060e 0x61616a81848617 0x37e0ad845301bd 0x2da0a6c2890299)) (q (w 0x7412240b7878e 0x1b2c036415b851a 0xa2412782768623 0xc5e385806c84ef) (w 0x169a18fc0f9034e 0x4ec03642018402 0xc8638083e08277 0xc2de83150dad))) (q (q (w 0x189218ac06d0c0a 0x13cc33883150ec2 0x67c1a983c7072e 0x1b5a18ac6050ae6) (w 0xc2de81d501c2 0x15641bb842e81c3 0x13cc070c2cd01c2 0x19c088868c865f)) (q (w 0xd7c26240678342 0xbd406d82c50c26 0x6c2ee80670ab2 0x3842218089010e) (w 0xcbc138865f00d6 0x6842b9819f059a 0x19e09f80030b7a 0xfcc06086ed0c6d))))) (q (q (q (q (w 0x17c2ac81d50806 0x19e00185bd00ce 0xc54033803500d9 0xd630280030b7a) (w 0x177436a84030589 0xbd409081790c26 0x13cc32280350ab2 0x16f431285cb0a3a)) (q (w 0xd62b986050006 0x74c01a859504e1 0x68418a806700da 0x181400185bd0ae6) (w 0x5e00b816c806b 0x16f201ac0350c69 0x18d436b874f026e 0x14201ac0350a76))) (q (q (w 0x7743918681039a 0x22601a863280cf 0x1b2060c1d300d9 0x5dc03640e183b2) (w 0x4de0e7806c8223 0x1b20b6c38300d9 0x52c03641778702 0xbe017806c8297)) (q (w 0xc209ec13d00d9 0xac0364031827e 0x5ce0b9806c8057 0x20a0e7c70f00d9) (w 0x4fc0304083827e 0x21609f808480c3 0x1b209fc14900d9 0x3ec03641498b8e)))) (q (q (q (w 0x180418185b880db 0x74e1aa871481f7 0x76629f80030c11 0xaaa0eec1cd00f1) (w 0xf7c05642c58396 0x45c08f800d0716 0xd4c10e862b067a 0xb4414481b1047e)) (q (w 0x4c1da83bd041e 0xa6c15086190bc6 0x1a8406b808d010e 0x67c02f82f5032a) (w 0x10ac27884cf059a 0x19c432284fd08a2 0x18ec31e827109e6 0x9fc2af400d8af2))) (q (q (w 0x182c00185c3001a 0x21e20285c2801b 0x18ea046c1350319 0x34056c63d0806) (w 0x101413f85c2801b 0x1bfa06bc63b0c7a 0x148c17a812102f2 0x191431580d10ba2)) (q (w 0x18f42bc827109e6 0x157c305863b001a 0xdec0ae40d781ae 0x28418b859b0216) (w 0x47e31d835b0342 0x42c1bd81cb02b9 0xb9413f811e82f3 0x13cc31580d101ae)))))))) (q (q (q (q (q (q (q (w 0x15e420285c304e2 0x2b431d800d0c7a 0xdfc0eb84de801b 0x1a9c12d80ff049a) (w 0x5fc08a8105052a 0x13e41e1843f0662 0x43432284f1099e 0x2b619284f30ce2)) (q (w 0x156c20083230ab1 0x67c2a140d18aba 0x1d842aa40d78ab6 0x13cc338855d0a86) (w 0x149406b855b0926 0x68407440d181a2 0x1564068820b03d2 0x100c2ae855b0802))) (q (q (w 0xfcc2ae855b0abe 0x1492068c55b0aba 0x3442a480030cc6 0x1e14123854a81a3) (w 0x10206bc1a3000a 0x191427884af0096 0x68c0ef404b89e6 0x1524349855a81ff)) (q (w 0xfcc1a2855e821b 0x156c2ac855d01a2 0x15742ad8401021a 0xa3c0a440d18a9e) (w 0xbd408f862a821b 0x9fc2a080d101f2 0x13cc36b8403001a 0x15e4305863d055e)))) (q (q (q (w 0x18ec31e80870c76 0xb5c3948028801b 0x3b607680d0810f 0x15da03dc07b0019) (w 0x88c043411f880a 0x6561f9800c82ff 0x15da004c1ad0011 0x10042b941ad8806)) (q (w 0x15d413d82f28363 0x77e34b81b883af 0x15dc2ba81d70329 0x100c11985270aca) (w 0x6c20ebc5770aea 0x58c37782bf02fa 0x6840f486bb07e2 0x100c0ca856d036a))) (q (q (w 0x6541558570832b 0x3442b183d503ae 0x3040ea81cd0aee 0x10142ba81b70aca) (w 0x15920cac5770aea 0x15aa0d8c577080a 0xfe42df4195832a 0x54e0a985be83af)) (q (w 0x13620c2c0a50309 0x82e192834d0422 0x8ce1a583c70b25 0x26a00ac0150ac9) (w 0x26e0d584850262 0xb7a0d5c0e504a9 0x17c362424d80be 0x9c6085863e84b7))))) (q (q (q (q (w 0x9ee1a583530ae1 0x57a157c2a70b69 0x16c153410f821e 0x1914338800882bf) (w 0x31c07240098592 0x4d412440c78202 0x18c05481450266 0x10a433787730532)) (q (w 0xcd426684cb08e2 0x2a614982110592 0x7fa09ac2cd0639 0x17020a2c1a7039a) (w 0x1dd400642df83b2 0x6160c280d085e7 0xc0e00683f30c51 0xc0a18ac27f01a1))) (q (q (w 0xd74313430386b6 0x7042d2431d8bbe 0xc4e0d083128647 0x1afc0fd828f0761) (w 0x6dc15580d083f7 0x684276827f062e 0x9dc10d86390c2a 0x181c17985bf063a)) (q (w 0x189c1ab8733069e 0x3418185a507ae 0xaae1fb863884ff 0x9fe181800d04fe) (w 0x16fc0e682ab0625 0x189c1ab873304fe 0x736181800d05e6 0x189c1ab80790e65)))) (q (q (q (w 0x73429e82f30b7e 0xbcc2df81d50606 0x53c120427f8606 0x3d400e817d08f2) (w 0xc741a48319051a 0x1ccc0e6853d069e 0xbcc2df862706ae 0x37c012414f8606)) (q (w 0x8c02d81310266 0x114423880910282 0x142c05d80cb02ce 0xdec18280870d22) (w 0xc1c18580290216 0x9dc1448317058e 0x70c0a7822707ee 0x18e417a81dd0b4a))) (q (q (w 0x173418e800d0692 0x1ccc1a786070a3e 0x9fc068862706ae 0x16fc0e6853d034e) (w 0x189a011c2f30606 0xe32012c63306ae 0x5f403840878346 0x8ec11183af010e)) (q (w 0xb1c01180250692 0x8c0128363035e 0x7407b80968047 0x185420582a6803b) (w 0x44407a8204804b 0x198c0d183190182 0xdd4036813c810f 0x342036c00d06de)))))) (q (q (q (q (q (w 0xb9417a80b98172 0x11c027806d0d16 0xd7416c80f701fe 0xf42ba822f0422) (w 0x1cc04982b7071a 0x6f401282a30cc6 0x68c0ce85a507aa 0x21c2df81d7001a)) (q (w 0x1b631c86270c0e 0x1b42ef840b058d 0x16fc31c80730126 0xb1c00e406d810e) (w 0xdd4111810c803b 0x84415c868b06de 0x1c400e831d0bbe 0x169417a83d5004a))) (q (q (w 0x6dc070813701a2 0x34002838d00da 0x181c04381d70b7e 0x189c31c85750346) (w 0xc72012c0650cc6 0x5ea011c34f0046 0xf540e085df063a 0x101c312406d85da)) (q (w 0x58c3a482030d2e 0x1aec2c886290cf2 0x1c600681a703d2 0x32039c1b50019) (w 0x744068408783de 0x1fe03f81268127 0x68402480510321 0x2ee0f0800c80a3)))) (q (q (q (w 0x8c424683dd0e41 0xaec108821f0416 0x16e42d682930022 0x462e085b50b7e) (w 0xc7206fc19b023d 0x69406140f58bb6 0x1de16380768187 0x28a033c1a100cd)) (q (w 0x62412340a3833e 0x436163814c81ef 0x1a52088c3cd03a5 0xf340924131857a) (w 0x4ce1d0817e824b 0x5a2007c00f0441 0x39c02541378eb6 0x26e0df809a8097))) (q (q (w 0x3209ec3e90019 0xe3c00641418446 0x53e1ca800c829b 0x320b4c1e90019) (w 0xc34006417b83c6 0x6260fa800c82ff 0x320cec1f30019 0x7b400641af83d6)) (q (w 0x6f60f8800c836b 0x320e6c26b0019 0xfc400641d184ca 0x7861f6800c83a7) (w 0x320f1c3ef0019 0xf8c187400d87d6 0x7ae1f1820683d3 0x342058c0b101a1))))) (q (q (q (q (w 0x754068406980d2 0x3ae07580d083ab 0x342059c0b301a1 0xb54068402b8056) (w 0x3ce07980d083db 0x342078c0f101a1 0x2d406840e181c2 0xc60528030816b)) (q (w 0xe1c0a083250249 0x15c0348090814b 0x1a3c1e7806b032e 0x128c32284af09e6) (w 0xf241ac82110532 0x8aa068c2930576 0x19da092c24f01ee 0xdec388820f033a))) (q (q (w 0x5220f7c34b064a 0x8640f741f182ee 0x78414982bb024a 0xbf42dc80d10b5a) (w 0x37414282510176 0xbfc03985b505ca 0x53413e81f1004e 0x16f420183f303a2)) (q (w 0x12bc35841258802 0xf3c12784f1023a 0x159402b80e306b6 0x16b40f8837b024a) (w 0x9f417e85b901a2 0xbfc17280dd050a 0xaec1e481d10176 0x100c03985b50526)))) (q (q (q (w 0xfcc0a68251004e 0x1e22068c4010b7a 0x16e404181670226 0x159412783af0456) (w 0x4963b085b8823b 0xd4c1e784f30ce2 0xaec1e48057023a 0xa241f9814d004e)) (q (w 0x159420085bd0806 0xb5c0ce80e6823b 0xa240f8811d058e 0x100c03985b503a2) (w 0x10042de814d03c2 0x16e2068c0d107e6 0x87c15d83c9046a 0xbfc08ec3090aca))) (q (q (w 0x1cc2da82930576 0x3c43a9820883e7 0x127c141805700ca 0xbc40a1818d090e) (w 0x18414c86f30152 0x62c24884290b1e 0x135c2658197010e 0x7c4041837b066a)) (q (w 0x16e4021828f0422 0x8940b083490082 0x16b411481f30686 0xd9c0a681e101a2) (w 0x10042de85ab0a26 0xa4c15d83c903a2 0x100c1f980730b6a 0x2340d440d1804e))))))) (q (q (q (q (q (q (w 0x2d41418099093e 0xb9400980470472 0xa64379808f0152 0x39c2c7806100ca) (w 0x62c23984910852 0x132c0cb8057010e 0xdec19a84d70986 0x10c18882110106)) (q (w 0xd240ed80410b72 0x8b411281e102c2 0x16f42d585130282 0xaec1e481d10802) (w 0x95c01385b50526 0x16b405d80d1097e 0x100c1f980730452 0xaec17f85ad023a))) (q (q (w 0x9c03985b50526 0x8f2023c40307e6 0x34425f8565024a 0x10042de83f30176) (w 0x60c0a5408d8806 0xbc260818f0302 0xe741d185b90ec2 0x1042b2813d011a)) (q (w 0x2ec06884bf029e 0x10042de83f303a2 0x1ac354408d8806 0x12bc279868f079e) (w 0xd4c04684c30ce2 0xf2417f813d0aca 0x1cc01385b50576 0x6aa046c40307e6)))) (q (q (q (w 0xb1c07381ef05ca 0x104188837b01c6 0x8642da82930576 0x67425f81010b72) (w 0x1cc0e8808d03c2 0xfcc05d80d1004e 0x11c20184010b7a 0x85c1638056811b)) (q (w 0x159408580c706b6 0x59c0ac81130b72 0x8ac0f0816d04da 0x93c0a083a9075e) (w 0x12fc0808047011a 0x16d41e482bb01a2 0x100c1f980bb00e6 0x11e01384010b7a))) (q (q (w 0x38408482f501a9 0x45409f841b036e 0x5cc0b6802f022e 0xc9437a87610676) (w 0x9c2d585130b72 0x10c2c78671070e 0x13cc02084cf08a2 0x21c0c484f109fa)) (q (w 0x78c1a9819f079e 0xb340a083c7029a 0x53c201810d0a5a 0x16f41f98047001a) (w 0xbe2b280270802 0x23607881ed0601 0x34c14d83bd001d 0x19142c781210386))))) (q (q (q (q (w 0x13cc04384cf08a2 0xd4c1e784f109fa 0xb341e3856500ae 0x234296805f05ea) (w 0x104021802f097e 0x8bc144810d0312 0xe1c0f180270806 0x340a0814d029e)) (q (w 0xfcc20085bd008e 0x3c407780b6801f 0xa406280410b72 0x100c151821f05b6) (w 0x53c1c381e3004e 0x16f4023800d0282 0x3c2d683f30802 0x15c2a8402f80fa))) (q (q (w 0x844150864509e6 0xb2417a805f0b72 0x50400785ad004e 0x10042de8047001a) (w 0x12fa047c07d07e6 0x3c4046830101e6 0xad40648041011e 0x78c201802f0b6a)) (q (w 0x3c0fb814d029e 0x16f4023800d0282 0x1342017c3f30802 0x87c2dc80b70422) (w 0xb4c17285b50526 0x14b407380290602 0x53c1c38403005e 0x16f4023800d0282)))) (q (q (q (w 0x16b416483f30802 0x42017c027001e 0xa3c02080c9056a 0x3c0fb802f0502) (w 0x340f1814f0282 0x100c2de8027008e 0x8a2007c40107e6 0x734006822d00e6)) (q (w 0xbe04381e08023 0x362023c24f04c5 0x42c212408d849e 0xc8c31c408f8422) (w 0x2a622e81268133 0x185429e83d10261 0x1a43aa40b58c72 0xc4a062c0cd021a))) (q (q (w 0x912063c19f032a 0x16fa064c289049e 0x3460cc819f062a 0x34400a80c70ae9) (w 0x14f418a8056802b 0x5613682fd002a 0x302068c16903c5 0x15c069c313010a)) (q (w 0x15a06ac0150a7a 0x34c2df4057818e 0x35402b85750332 0xb8c17e4015802a) (w 0xc62058c0cf0162 0x7441e8862701fa 0x4ac0be80750162 0x9b417281b903be)))))) (w 0x1e40db80f90c72 0x163 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741036036),(1,5704785945),(2,10671562817),(4,69288463701942478093005484225485578246),(6,15973728382),(7,105561505865792),(8,8670870525836885016672),(10,8892398118145926889529),(11,732891937394493123879929847825),(14,7416419864085248745568),(17,5645266702486289031209),(18,10268639276),(19,84),(20,999917878492004448),(21,79724055724060),(22,8120991809),(23,15973441662),(24,112159648751645),(25,307041169819187842248815951900),(26,16107118704),(27,8191327256760424734816),(28,2687559694748693130134704436667499611173494820),(32,11678236816),(35,8892402629995179851872),(36,12953567398),(37,513179209902563516877869396443401156223061),(38,4203984508452047298005753286313489817363882020),(40,12953567420),(42,12885925928),(43,8892015257198260592665),(44,131949717823585),(46,693273020434064477219677478917),(48,105565599014957),(51,1581243),(52,10268876828),(54,4056791442011656697495836667781161),(55,777510369516953323218047008791),(56,869278849178566753),(57,122609975935072),(59,968384433756512352),(60,132504104698009),(61,1085487915176083552),(63,2190757759250437719574863480668196),(64,2535551286409799707734708096147464),(65,105557411602469),(66,15906594861),(67,12819325054),(68,1966192),(69,693303849223123828823946371080),(70,8892402610752048996454),(71,20106683056936119791347795765108219924),(73,12685107228),(76,102262634946605),(77,3501383071578177821898116451357111458084290566),(78,14496768148),(80,16174817467),(81,113643491687321268010688537),(82,596759336902399764255461679160),(84,125732122414916735919767588),(86,2311096074586977143847488724417688398614704178002026323974),(87,999913477223743581),(88,40047800851324491162643645014351806505),(89,121508719665180),(90,529884280681301599622307217437),(91,13208413752811003355206),(92,8117414157133011845148),(93,122610244370528),(95,130855172096039),(96,12953559084),(97,106114013454489),(98,596744831932625423926190407708),(100,72845750530552536670978144),(104,14899748990),(107,968384431071690817),(110,122610379333728),(111,8120705081),(112,12683935772),(113,64684615583713489215553581),(114,8892321554207039815776),(115,95668317397088),(116,8892199942722308997216),(117,106113677860892),(118,88520954478620),(121,121509792972828),(122,13422633001),(123,7416451396979892887648),(124,106113677860960),(125,12886147172),(126,309521885859327508242703425577),(127,10738671752),(129,15237474508084322050083),(134,8892330553157876916320),(135,32946955232161787707432966),(136,108202919603130170765549609),(140,65305221562289721264337825259409580038),(141,11745419366),(143,8120705064),(150,12953567385),(153,4888652520246729933792973085786208),(154,117655865073689),(155,465525886129820184426455963180522312843268),(156,10994736876432382058530),(157,102816082649132),(158,131406606360702),(160,132507191197798),(162,869299194237812889),(163,27404360062709431466254141568975897514718521327620),(164,8892402629995650072620),(166,132507192090750),(167,132507191599230),(168,25390246441303525124259844),(169,12885696576),(170,1032474637598514425730978979908),(173,72846340893919642593206417),(174,1032479775680835256241600561188),(175,118207768428565),(180,12953575550),(184,7221379649562506696173298448048133),(185,132503030710316),(187,132507057872940),(188,1032479775533247787902085439517),(189,106115691405438),(191,122609976205438),(194,1053963817161850908),(195,89464975092333711976595481),(202,1548328),(206,12819226750),(214,8120967208),(215,106115691307134),(216,12885893160),(218,106115691176062),(220,7121298997547969486944),(222,105015911243902),(231,1085497816954929196),(232,122606217838688),(233,130856783429758),(234,12953559068),(235,12885942392),(236,10201563201),(238,132504104689817),(239,72844901930778954537574496),(240,15973466238),(241,14899724414),(244,1004422578033639551),(245,1076488965479981159),(246,121510732496924),(248,8892402629445894258732),(251,13423403111),(253,72846488539925427925786720),(254,299617156619224849215849431076),(256,1523770),(262,7220795340956863731536012347752452),(267,2454463747326441660207795185958948),(268,14362927207),(269,8892299027961759973472),(276,14362935495),(277,130857454321766),(278,130855172620390),(281,36573991003988746660413476),(283,4888645092304410363104644838506592),(292,32039854976030798694629380),(293,60755643707594021924831328),(294,1022641234502095135462077472793),(295,132506789159014),(298,15705260236),(300,15638003815),(301,12544200349122673483801),(302,132507192090726),(304,1085498366912733360),(312,299612623073542252220425543721),(313,596757224824436216000735395936),(314,309516143387856812470385877033),(316,8892321554206771380320),(317,8121032807),(318,122610379268192),(321,12396716473473078755344),(322,122610378874976),(323,13134545706773861965860),(324,132505178546272),(325,8892321554204019794016),(327,132505178087520),(328,13503584177088541573166),(331,107598235323379625314517013),(334,102762421305909871135760404),(335,20771378184468201260301011912183021588),(338,131407277252710),(339,118207768854624),(342,299614134304675812642107269161),(343,7084238856417759117376),(344,14429659232),(345,999917878962077849),(351,7121298997547969658976),(353,8782872687961408054393787048599588),(354,309521885785477477703784570905),(355,119310501748832),(360,119311441666144),(361,119311441272928),(363,990910679237263456),(367,12886147196),(371,462801633251032095139109568768361363456004),(372,8892199942722040307808),(373,12544195846072802246685),(379,7969894260933808873625),(380,999920078052524128),(381,999920078052130912),(382,121510666272797),(384,999920077515260000),(386,114852638899389978756218925),(387,8892321545959897243744),(393,132504104697952),(394,132504103944220),(396,106113140916326),(397,70730314881228268754960480),(399,1085473623336812588),(400,2535603290470436162648533088305172),(405,1085496718383169638),(406,16107151425),(408,13134568226422339739683),(416,106114550341728),(431,131949516365865),(459,113643491687322916472946713),(523,1769950939722072068),(525,1787965338231554052),(527,846808417636565098480897024082),(532,3514709),(533,3547417),(540,15827869416879370706970),(542,3252503),(547,89765988985562362099712008),(550,113643491687314119574618153),(554,104465954095207),(561,2793769),(562,3547433),(563,3186987),(564,12544240881519320178708),(568,3547437),(569,3383611),(572,72845197015620544632070284),(576,3547457),(584,3514697),(589,3514711),(595,3449173),(599,3383639),(607,1053962173263904832),(608,11678310503),(610,36573843380488864300204052),(611,3449189),(615,3383655),(619,299617156803692288304013049892),(629,14429962424),(635,15385071002865149583433),(639,12618117933655130808342),(641,3416445),(677,118209849376921),(720,65289373785569761890058384),(728,255046176864330879080394727460),(749,109959283810345),(755,128657491853436),(761,130307833036845),(799,36573806527532013210501156),(802,3416405),(804,3481957),(812,7379562389336584855597),(813,8560262142083645120710),(817,1253479),(819,2535558722512516134796365530431500),(820,13909259411126936551492),(821,15348236069759424856120),(824,3416421),(827,534852968530387177594783252633),(836,103364361879589),(839,103367511432038939215175702),(843,132504104607902),(859,15385147574504645165116),(863,12953575568),(864,8560284664479895593158),(877,900785902145151001),(887,968380035106193552),(888,109959283679257),(889,12544348970109601751108),(890,1032473428561955796012945842181),(894,13134563722822712401961),(899,7221379650771432515789579843346473),(900,107599010100150317097525289),(904,2190757759251544686370865824809028),(909,106115624018070),(917,128657491853432),(918,20771662145633012960815346511126167597),(928,905319193217540233),(931,1085497816954896428),(932,106114550341785),(935,16107118657),(943,972895729361297556),(945,14497276057),(948,83567246254121),(950,12544330956260780974100),(951,12618036868861838139465),(953,102762421305909871135793181),(954,1040449),(958,83021450100760),(963,12544200351321898524692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2272159,get4 s2272159 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2272159 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xb8406e876303d1 0x31e058816903ce 0x129c26387070c4d 0xadc30383e10a0e) (w 0x31c08680290bbe 0x1afc0f283d1051e 0x1e40db80b102d2 0x18e40cb836f05ca)) (q (w 0x31434b40b181f2 0x754074820502ea 0x2c400a40c581f2 0x9b417e40b18aea) (w 0x1ee331807a818f 0x740c580fd0021 0x1694020809107aa 0x34043819d01ba))) (q (q (w 0x189c076806903c2 0x1ec39580c706da 0x75c0028025038e 0x18e42ba80b10b7e) (w 0x540cb826d05ca 0x7439685ac8163 0x1842c7804107aa 0x340668087033a)) (q (w 0xd6c1f985c103c2 0x5dc2da85b90576 0x12fc01382a706da 0x9b417281ed00d2) (w 0x1ec17e40c78b82 0x17041f9807b84da 0x2c406f8565018e 0x1702058c197002a)))) (q (q (q (w 0x33e06f80c7801e 0xc7c062808505f9 0xbf405940d384da 0xa417081e90ebe) (w 0x5a435f81e7051e 0x34a03cc07901f2 0x5600a80b1032e 0xafc142814f03a5)) (q (w 0x102059c1690406 0x16fa069c1b5035e 0x76206ac53d0006 0xf5435b40d9880a) (w 0xe5c2c784f30386 0x78c1e3834b010e 0x14b42e083f30282 0x7b401380fb01b2))) (q (q (w 0xdbc172825505c2 0x3661b6801504da 0x1782074c2b70635 0xf3c08684f309ee) (w 0x18a40e7834b05c2 0x39c1e380e9080a 0x9c3ba814f0282 0xdb400a826d06de)) (q (w 0x36606380d9073e 0x9a077c0c10625 0x36401280d581aa 0xdb42f940d981de) (w 0x170206cc0d904da 0x3a2078c3f30eea 0x9b412a40e981ce 0x4060d381b881f7))))) (q (q (q (q (w 0x14ba084c2fd0629 0x3ba08ec6f10592 0x1b6c29e41218be6 0x9b4090411d823a) (w 0x48412981088243 0xb04156410984da 0x48629f86290c2e 0x49617080d90019)) (q (w 0x494095c10903ad 0x49c0898010824b 0x3f407a810b02d6 0x1cac00a8575038e) (w 0x142c232812b04da 0x16fc0e383d507c2 0x49431387470212 0x461b782e50c72))) (q (q (w 0x8ac0e880f701a9 0x3f4127800d03c2 0x16941ea80110aea 0x9b4395836d05ca) (w 0x16fc0e3812b0c4e 0x18e409287470212 0x1cac1b6812b005e 0x32008c26d024a)) (q (w 0x19a41e740f780e6 0x1c42092c3c90526 0x13cc1e783b3076a 0xd64164821102aa) (w 0x4ae2f086290c12 0xed401382110e21 0x55401341318766 0x9a09fc36f05ca)))) (q (q (q (w 0xf3c279813f0422 0x541b782e50262 0xb2401341318022 0x3a2098c0110262) (w 0x3dc1b6839f029e 0x4415d811d0bae 0x32074c26d0baa 0x36412a811d85c2)) (q (w 0x70404f413f84da 0x10e422783e1017a 0xaa4124800107a6 0x1714083800d05fe) (w 0x3dc2eb82930a2a 0x625782130016 0x40ae81090cb1 0x494262836f0256))) (q (q (w 0x13ec27882e50baa 0xf241e784f30a06 0x3a406c80f70bae 0xd9c00880150262) (w 0x4fc12982fd02ee 0x176c2b3400184da 0x6008800106b2 0x4420281090b71)) (q (w 0xdbc00a80110256 0x782000c00105ca 0x83c33b800b833a 0xa415d81d1024a) (w 0x5417280ed004e 0xb1c10c80110512 0xc423c409f8002 0x2c14281d10082)))))) (q (q (q (q (q (w 0x5dc136809f001a 0x93c1d3834901f6 0x101409040318002 0x42401880e3023e) (w 0x400a836f049e 0xc607d81770022 0x2a205ec1b10021 0x10142dc808302ba)) (q (w 0x2a401780608153 0x4400a836f05ca 0x42c03f406182ee 0x541b780610c52) (w 0x10142dc406182ee 0x83c030835b0c52 0x744020804f0192 0x34089815701ba))) (q (q (w 0xebc0b380110456 0x27a030c0010512 0xdbc20280e300f6 0x1d0203dc01106a6) (w 0x34005824303a2 0x86403d8121058e 0x541b780bd00c2 0x414481770022)) (q (w 0x34c0e881d2802b 0xebc00a817d0d2e 0x414480fb0062 0x74c0e886968003) (w 0x42420285b4802b 0x47400880010c2e 0x1702000c0d901ee 0xfcc00087750212)))) (q (q (q (w 0x25a008c0010022 0x3dc30b40318346 0xb241088061824a 0xb9402385e106b2) (w 0x1ee30486390022 0xa8414a810f052d 0x13cc32286710532 0xd641648211079e)) (q (w 0xf1402385e10256 0x148400882e500f6 0x1ee30486390b9e 0xd6416480090cd5) (w 0x4bc009824a8013 0x17c232853f034e 0xf3c26284fd00b6 0x59c15d835b0216))) (q (q (w 0x86c1d886170aee 0x242f08289049e 0xf143ba85c1030a 0x182403d814104ba) (w 0x173c290801105ca 0x59402440098c72 0x1dd42e081eb02c6 0x14fc12685a680f7)) (q (w 0x45406180a10492 0x59c34b82170226 0x13cc322807b075a 0xdcc1be821509e2) (w 0x148415681fd079e 0x18e41a583c70b9e 0x15dc08587750b82 0x14fc03b861680f7))))) (q (q (q (q (w 0x170403d82cd0576 0x2431c80110eea 0x74a03dc1850512 0x4340a783ad02b2) (w 0xaec29f861700e6 0x1fe1448639059a 0x2dc163821d0099 0x138402f82910a7e)) (q (w 0x45c12484170f0e 0x1bf410b837d022a 0x15dc08582ad02e2 0x14841cd83ad02ce) (w 0x133c14483250b9e 0x13cc322867109e2 0x241e3834b079e 0x1ec03f8639030a))) (q (q (w 0x196a04fc2e50022 0x96c30b40a98d82 0x2f616382d10a7e 0x5ac2e081a10165) (w 0xe8c2bb810b009a 0x2dc10e80bd0152 0x133c322809f070e 0x1fc1e784f109e6)) (q (w 0x44172818500f6 0xc9431c834b078e 0x170203dc2890012 0x1341e7409f862a) (w 0x18e43ba816b00fe 0xf1c04f810b0512 0x15dc19286390696 0x3b4039802880ff)))) (q (q (q (w 0xc542e082df0eea 0x44144807f0432 0x94412982fd0012 0xc5416f407f80f6) (w 0x94c17e807f058e 0x182403dc07b04a2 0x1784138860880ff 0x15c0048577013f)) (q (w 0x15c03f86390a7e 0x27a054c6390a7e 0x15dc31c800900fe 0xa942a5813280ff) (w 0x1e40fd826104b2 0x4417b869703be 0xdf404d407981f2 0xcd40ed83d7077e))) (q (q (w 0x77c05983330dfa 0xec0be84730c92 0xc6425184a90086 0x84414985b10532) (w 0xadc16986090c2e 0x148417285e100f2 0xc4c085835b0b9e 0x7742d38197018a)) (q (w 0x2a431c857700fe 0x1a5c0f480b28087 0x118c3b6407985c2 0x182402d80130252) (w 0x24404a811302ce 0x33406580c30202 0x1dc014861700f2 0x65c0218289058e))))))) (q (q (q (q (q (q (w 0x42c05480f900fe 0x18e4172857706b6 0xb840f4813c8087 0x16e0088029075a) (w 0x13619282190099 0x1de00d808b030d 0x4b203cc13b0365 0x22e1fd807f82d2)) (q (w 0x782048c1690405 0x5f410140958282 0x23e1b0808e8137 0x1e204fc0d30129) (w 0x5041d74079837a 0xd242ed827b0512 0x2ce0a681f08153 0x189a04ec2c70139))) (q (q (w 0x1004312402d805a 0x1460b48050816f 0x5205ec4030c4d 0xd7c1a980a90282) (w 0x74434b80b6802b 0x2a6313802d0b72 0x2a40e98141016d 0x189c08d83410122)) (q (w 0xb42dc81690092 0x74c0b184548123 0xb42dc81690092 0x183c27f86008153) (w 0x12bc05482ff00e6 0x2441e383cf09e2 0x2f4313819f002a 0x16e40b4819100d6)))) (q (q (q (w 0x189c1f98571005a 0x16e41f98168802b 0x183c2758627005a 0x68431380150582) (w 0x77a00ac02d0b72 0x16e2048c1d303a2 0xba2054c02d02d2 0x2a401685b9034e)) (q (w 0x8140da86968153 0x69c0ea80eb03fe 0xb403885b8817b 0xfcc00a85370152) (w 0x16c16b40158c4e 0x189c00a80b6805b 0x5ec0f040158c52 0x1c60e8810c80b7))) (q (q (w 0x63a046c08d013d 0x4c07f4087810e 0x3b42ef82110102 0x5401285bf0aea) (w 0xf5401782008103 0x1cac0a6804701fa 0xb940f680f30022 0x3b4163828905ae)) (q (w 0x9a054c32d038e 0x16fc2ba80a90102 0x7a040c015004a 0xb9407f80b90056) (w 0xb2415385b5024a 0xd6c07685ad0422 0x27407080690aca 0x20400a8069004e))))) (q (q (q (q (w 0x2a620085bc813b 0x135c1e48069055d 0xab402340b786f6 0x12fc2da814d0576) (w 0x7b4079801100e6 0xb1c14482d70052 0x3b405480b70b5a 0x20c013801506f6)) (q (w 0x460408565013a 0x202041c141005d 0x18e4008c011080a 0x2043a785c08103) (w 0xb94030409d8022 0x119c09c806e80c3 0x136c09384ff087a 0xdfc08982dd09ba))) (q (q (w 0xc9c194822d0066 0x19c419983bf076e 0x13cc23984af08ca 0x135c12f84f109fa) (w 0x8a41e48125089a 0x7c01882d30c2e 0x169c03080b90056 0x1f431f81410106)) (q (w 0x173c1cd835b01da 0xb2410880e100d2 0x1a400a86890bc2 0x744059401f81c2) (w 0xa2416b8029030a 0x9c04e801f058e 0x15dc040801101da 0xf2401c401f8022)))) (q (q (q (w 0x2ec30b82290bce 0xa617d80e500e6 0x8a41e480bf042d 0x50401482d30c2e) (w 0x178413882c90012 0xb5a004c10b06b6 0x24163828900f6 0x2742e0816b004e)) (q (w 0x20400880ed002a 0x260088577003e 0x6740e9401181aa 0x8cc1988136803f) (w 0x42014c3c906b6 0x101416f402b818e 0x2600480110056 0x13f2008c32d0b7d))) (q (q (w 0x943b4402b8586 0xc600480cf0b7e 0x10404b804f0059 0x3400580dd04fa) (w 0x3cc395814d03c2 0x8e2006c0ed03da 0x16940a38019008a 0x1bcc049800705e2)) (q (w 0x10a405c829d0532 0x132c01084710922 0xae419a8667099a 0x42c07a85df0422) (w 0xa4c2e6801506f6 0x661638278800f 0x3400c8007004d 0x1415386150022)))))) (q (q (q (q (q (w 0x5ac0cb80ed00d2 0xc42df81c70012 0x16fc00481990a7a 0x37c00740078c72) (w 0x37c2e08009000e 0x15d2003c009000e 0x24003856501be 0x2601f8070800f)) (q (w 0x5340e8827d03e1 0x3e00785be801b 0x84439683b70e21 0x53c00f401186f6) (w 0x3c2e0401f821a 0xa4c15c8010801f 0x11c13485f28023 0x50412780c90656))) (q (q (w 0x16940d180868043 0xb1c01080fd07aa 0x44c00980110bbe 0x5e422e8127025e) (w 0x54012810b05ea 0x8e0118014805b 0x42c0e4815f053d 0xc617a802506f6)) (q (w 0x185401880d70bbd 0x10243198023005a 0x72400a802502d6 0x9c0078007080a) (w 0x492018c639005b 0x191410884690156 0xaec1e483cf09e6 0x14c13785e68067)))) (q (q (q (w 0x1040b980bb001a 0x243a0810d0032 0x39c01985e10512 0x7140dd85a700f2) (w 0x76c0f0400d836e 0x48c14182388067 0x128401981f902de 0x29c10681050836)) (q (w 0x29409282eb00c6 0x173c290821108d2 0x124433884fd0902 0x13cc322877309f6) (w 0xaec14983c9079e 0xbe2006c35b001a 0x600081cf0176 0xf240a781a30095))) (q (q (w 0x40a440338576 0x4c02680208003 0x5ac10b812f0226 0x2401980010216) (w 0x342f082c70512 0xaec1e784fd08ca 0x541ad86170792 0xacc08681f68003)) (q (w 0xb4c039814f0282 0x103c01a800101ee 0x3c003802d0062 0x102431c4001804e) (w 0x2600780010336 0x2c40ab80e70031 0x93c02383af0456 0xbc2d283d501fa))))) (q (q (q (q (w 0x361448639004a 0x8640728267047d 0x50439580e70e82 0x2ec006814d029e) (w 0x177c1638289003e 0xbd401286150022 0x18e401182b10c72 0x140e280090c66)) (q (w 0x54000819b004a 0x6013800f000e 0x429e84050a7d 0x600780270006) (w 0x6000857700aa 0x142001c0250a79 0x1e000800583aa 0x72004c17b0289))) (q (q (w 0x8442ef831900ca 0x3f428384c7066a 0x242d283d507c2 0x72c07c81a70046) (w 0xc29e810b06f6 0xe17a8001002a 0x4004c0c100a1 0xb4401b86ee801b)) (q (w 0x3f430a811b00e6 0x1242d283d5058a 0x177c0d0816900ce 0x42c1bd81cb053e) (w 0xbd4001805f001a 0x542ba86390c0e 0x30a001c0070002 0x5a400040078982)))) (q (q (q (w 0x1d40ef8034801f 0x3c20081a50e36 0xc02007c0010006 0x77c04881d1074a) (w 0xe9405780fc8023 0x1a5c0e881d30282 0x53c00540138406 0x14ac1ea80130682)) (q (w 0x6840288067036e 0x149c0b484010a76 0xc0008015001e 0x10c008400b801a) (w 0x694101808b0c6a 0x2c29f80f902d2 0xc0008015001a 0xef40d0841e8017))) (q (q (w 0x13cc25786710e12 0xb041e483cf09e2 0x3e0cf835b0c26 0xc00580730269) (w 0x4415680948023 0xdec17f8073001e 0x40b48401033e 0xc005800d002a)) (q (w 0x142006c00101a2 0x36000800d032a 0x644035868f0c11 0x13c425781690342) (w 0x185c16083c9079e 0xd6c00082ff00e6 0x342bb819f002a 0x4068800b0006)))))))) (q (q (q (q (q (w 0xb2c10883208003 0x2001c05f05ea 0x102c31c400b82a6 0x4208800b0002) (w 0x1c020400b8016 0x6940b487490136 0xbbc13a4007829e 0x6b42ba400d837e)) (q (w 0x342d2400f8002 0x101c31980bd03ba 0x1c0f040118c72 0x1034201863502d2) (w 0x2c000800f0022 0x17c1734007802a 0x3405085a48023 0x5431c8575000a))) (q (q (w 0x18e2006c00b0002 0x343198013880e 0x40d6800d8002 0x5a403b81508033) (w 0x42c0fe81030022 0xab41b9837d09e2 0x174279864508ca 0xf1c05184fd0856)) (q (w 0x460cf80db059e 0x173c00880a10b4d 0x16400285210a7e 0x1c00680190806) (w 0x160058001002a 0x1b4046817d013d 0x181c0a0805b0b4a 0x3c002800b0002)))) (q (q (q (w 0x1e31980150c72 0x185a006c07f0015 0x28c0e983c902fe 0x59c34b802b036a) (w 0x5041ad824f011a 0x1440054011833e 0x1ac22381868033 0x68402481910226)) (q (w 0x640ea80db02d2 0x42c00885e10036 0x67c00082cf002a 0x14005800d0a7e) (w 0x100c0038635001e 0x2002c001000e 0x1420680050026 0x2400540018002))) (q (q (w 0x18e41fb80018002 0x1682002c00107fa 0x185c3be82d30516 0xf9408840078a7e) (w 0x12bc26780070ede 0x419282870986 0x262f080150aee 0x143c035849b09fd)) (q (w 0xe1c15283e70326 0x7a40428237075a 0xafc18081db05fe 0xec147817d0546) (w 0x2418c8007007a 0x10c2bb83070216 0x3e431c83c5002a 0x7742d383d7034e))))) (q (q (q (q (w 0x143ba85c10a7e 0x922003c0270002 0x169c1eb80ad049a 0x8cc1be80a1062a) (w 0x173c29087750b82 0x1bd432284f10216 0x13cc33886fd059a 0x15c00083c5072e)) (q (w 0x541ad800700fa 0x2600285770c72 0x68418981fb0321 0x13fc014806b06de) (w 0x9cc30b82ff0526 0x8bc144821b049e 0x1dd42e080430b9e 0x19c427884af0216))) (q (q (w 0xf141cb84f30dea 0xd6c03e80570002 0xb3400a80050aee 0x2600480070c72) (w 0xa0c1948119093d 0x8e4199829706fa 0x6c108808f09ae 0x124400b80090bc2)) (q (w 0x13ec23286450ce2 0xb341cb84fd09e6 0x173c2908001078a 0x42c003807d00ae) (w 0x54002857706b6 0x18e401a86090c72 0x41f981d6800f 0x56c18c4009800e)))) (q (q (q (w 0x8442ef82c7049e 0x141c2638335041e 0xdec17a830501fa 0x77404c800107a2) (w 0x15d401180150216 0x140d380c5000e 0xfcc004853d0c0e 0x22005c001000e)) (q (w 0x15d2006c005062a 0xbd405a821b01fa 0x541bd800d0396 0x1f4000800707a2) (w 0x181c00280090016 0x26003800107e6 0xdec00681cb0005 0x400383d1002a))) (q (q (w 0x181c00485df0016 0x224003800107e6 0x41fa86388007 0x400183fb0006) (w 0x1e07880008007 0xd2004c3fb0001 0x1c001800901de 0x222004c639000f)) (w 0x16fc00180ef07ea 0x1c00480010eea 0xa 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h64 h73 h84 h90 h91 h122 h123
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have good : Claims4 f s2272159 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R Z1656 u128 128),(R u64 Z3275 64),(R (R Z4134 u106 106) u114 114)⟩,⟨Z548,Z2011,Z3619,Z548⟩,⟨Z864,Z2411,Z3868,Z864⟩,⟨(R u122 (R u90 Z1327 90) 122),Z2783,(R Z4008 u106 106),(R u122 (R u90 Z1327 90) 122)⟩⟩,⟨⟨Z247,Z1787,Z3327,(R Z4151 u126 126)⟩,⟨(R (R Z621 u5 5) u9 9),(R Z2143 u58 58),Z3691,(R (R Z621 u5 5) u9 9)⟩,⟨Z976,(R Z2486 u128 128),(R Z3935 u126 126),Z976⟩,⟨(R u91 (R u90 Z1421 90) 91),Z2891,Z4060,(R u91 (R u90 Z1421 90) 91)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1867,Z3432,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z722 7),Z2233,Z3763,(R u7 Z722 7)⟩,⟨Z1098,Z2627,Z3959,Z1098⟩,⟨Z1509,(R u57 Z2928 57),(R Z4077 u126 126),Z1509⟩⟩,⟨⟨Z455,(R u101 Z1933 101),Z3512,Z455⟩,⟨Z787,(R u101 Z2304 101),Z3820,Z787⟩,⟨(R u71 Z1172 71),Z2667,(R Z3980 u84 84),(R u71 Z1172 71)⟩,⟨Z1582,(R Z3183 u58 58),(R Z4112 u126 126),Z1582⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 (R u1 Z1672 1) 37),(R u64 Z3279 64),(R (R Z4138 u106 106) u126 126)⟩,⟨Z570,Z2054,Z3651,Z570⟩,⟨Z876,Z2418,Z3877,Z876⟩,⟨(R u91 Z1372 91),Z2830,(R Z4014 u124 124),(R u91 Z1372 91)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1813 u67 67) u97 97),Z3337,(R (R Z4156 u114 114) u126 126)⟩,⟨Z670,Z2193,Z3712,Z670⟩,⟨Z993,(R u57 Z2497 57),Z3941,Z993⟩,⟨Z1468,(R Z2906 u128 128),Z4064,Z1468⟩⟩,⟨⟨(R u71 Z363 71),(R u37 Z1879 37),Z3437,(R u71 Z363 71)⟩,⟨(R u71 Z748 71),Z2237,Z3780,(R u71 Z748 71)⟩,⟨Z1126,Z2647,Z3965,Z1126⟩,⟨Z1516,(R u57 Z3002 57),Z4089,Z1516⟩⟩,⟨⟨(R u90 Z478 90),(R u101 Z1937 101),Z3521,(R u90 Z478 90)⟩,⟨Z794,Z2335,Z3830,Z794⟩,⟨Z1184,(R u37 Z2716 37),(R Z3988 u84 84),Z1184⟩,⟨(R u91 Z1586 91),Z3257,Z4116,(R u91 Z1586 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1726,(R u64 Z3283 64),Z4142⟩,⟨Z595,Z2059,Z3658,Z595⟩,⟨(R (R (R (R Z913 u66 66) u81 81) u84 84) u114 114),Z2435,Z3907,(R (R (R (R Z913 u66 66) u81 81) u84 84) u114 114)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2837,Z4051,(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1839,Z3375,Z4161⟩,⟨Z688,(R (R Z2219 u105 105) u123 123),Z3718,Z688⟩,⟨Z1025,(R Z2563 u58 58),Z3949,Z1025⟩,⟨Z1473,(R Z2911 u128 128),Z4069,Z1473⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1892 101),Z3458,(R u71 Z368 71)⟩,⟨Z758,Z2243,Z3786,Z758⟩,⟨(R u7 Z1139 7),Z2655,Z3972,(R u7 Z1139 7)⟩,⟨(R u90 Z1532 90),(R u57 Z3106 57),Z4101,(R u90 Z1532 90)⟩⟩,⟨⟨(R (R Z519 u9 9) u27 27),(R u37 (R u7 Z1962 7) 37),Z3534,(R (R Z519 u9 9) u27 27)⟩,⟨Z799,Z2346,Z3858,Z799⟩,⟨Z1210,Z2758,(R (R Z3993 u84 84) u114 114),Z1210⟩,⟨Z1594,(R (R Z3262 u123 123) u128 128),(R Z4126 u124 124),Z1594⟩⟩⟩,⟨⟨⟨Z160,Z1735,Z3321,Z4146⟩,⟨Z599,(R Z2138 u58 58),Z3666,Z599⟩,⟨(R Z943 u27 27),Z2470,Z3923,(R Z943 u27 27)⟩,⟨Z1411,Z2858,(R Z4056 u106 106),Z1411⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1844,Z3388,(R (R Z4165 u124 124) u126 126)⟩,⟨Z704,Z2225,Z3733,Z704⟩,⟨(R Z1046 u5 5),Z2615,Z3955,(R Z1046 u5 5)⟩,⟨Z1502,(R u57 Z2924 57),(R Z4073 u114 114),Z1502⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R u37 Z1910 37),Z3501,(R u73 (R u65 Z424 65) 73)⟩,⟨Z770,(R (R Z2270 u106 106) u124 124),Z3803,Z770⟩,⟨(R u71 Z1163 71),Z2661,Z3976,(R u71 Z1163 71)⟩,⟨(R u90 Z1543 90),(R u57 Z3123 57),Z4107,(R u90 Z1543 90)⟩⟩,⟨⟨(R u91 (R u73 Z535 73) 91),(R u101 (R u71 Z1988 71) 101),Z3613,(R u91 (R u73 Z535 73) 91)⟩,⟨Z803,Z2359,Z3862,Z803⟩,⟨Z1223,Z2770,(R Z3998 u84 84),Z1223⟩,⟨Z1627,(R u64 Z3268 64),Z4130,Z1627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z1657 u128 128),(R u64 Z3276 64),(R Z4135 u106 106)⟩,⟨Z551,Z2035,Z3620,Z551⟩,⟨Z865,Z2412,Z3874,Z865⟩,⟨(R u122 (R u90 Z1329 90) 122),Z2795,Z4009,(R u122 (R u90 Z1329 90) 122)⟩⟩,⟨⟨Z261,Z1788,Z3328,Z4152⟩,⟨(R u73 Z631 73),Z2170,Z3707,(R u73 Z631 73)⟩,⟨Z982,(R Z2487 u128 128),Z3937,Z982⟩,⟨(R u91 (R u90 Z1423 90) 91),Z2892,Z4061,(R u91 (R u90 Z1423 90) 91)⟩⟩,⟨⟨Z334,Z1869,Z3433,Z334⟩,⟨(R u71 Z736 71),Z2234,Z3775,(R u71 Z736 71)⟩,⟨Z1100,(R (R Z2641 u113 113) u123 123),(R Z3960 u84 84),Z1100⟩,⟨Z1510,(R (R u57 Z2929 57) u58 58),Z4078,Z1510⟩⟩,⟨⟨Z458,(R u101 Z1934 101),Z3514,Z458⟩,⟨Z788,(R u101 Z2311 101),Z3823,Z788⟩,⟨(R u71 Z1174 71),Z2679,(R Z3983 u84 84),(R u71 Z1174 71)⟩,⟨Z1583,Z3211,Z4113,Z1583⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 (R u1 Z1677 1) 37),(R u64 Z3280 64),(R Z4139 u106 106)⟩,⟨Z571,Z2055,Z3652,Z571⟩,⟨Z877,Z2420,Z3879,Z877⟩,⟨(R u91 Z1384 91),Z2831,(R Z4015 u126 126),(R u91 Z1384 91)⟩⟩,⟨⟨Z287,(R (R Z1814 u67 67) u97 97),Z3339,(R Z4157 u114 114)⟩,⟨Z671,Z2194,Z3713,Z671⟩,⟨Z994,(R u57 Z2499 57),Z3944,Z994⟩,⟨Z1469,(R Z2907 u128 128),Z4065,Z1469⟩⟩,⟨⟨(R u71 Z364 71),(R u37 Z1880 37),Z3439,(R u71 Z364 71)⟩,⟨(R u71 Z749 71),Z2238,Z3782,(R u71 Z749 71)⟩,⟨Z1128,Z2649,Z3968,Z1128⟩,⟨Z1520,(R u57 Z3010 57),Z4095,Z1520⟩⟩,⟨⟨Z493,(R u101 Z1938 101),Z3527,Z493⟩,⟨Z796,Z2336,Z3833,Z796⟩,⟨Z1193,Z2722,(R (R Z3990 u84 84) u106 106),Z1193⟩,⟨Z1588,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4118,Z1588⟩⟩⟩,⟨⟨⟨Z141,Z1729,Z3317,Z4143⟩,⟨Z596,(R u57 Z2067 57),Z3661,Z596⟩,⟨Z917,Z2462,Z3909,Z917⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2839,Z4053,(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u7 Z306 7),Z1841,Z3384,(R Z4162 u124 124)⟩,⟨Z697,(R Z2221 u123 123),Z3721,Z697⟩,⟨Z1028,(R Z2565 u58 58),(R Z3951 u106 106),Z1028⟩,⟨(R (R Z1495 u89 89) u125 125),(R u57 Z2920 57),(R Z4070 u106 106),(R (R Z1495 u89 89) u125 125)⟩⟩,⟨⟨Z386,(R u101 Z1901 101),Z3472,Z386⟩,⟨Z759,Z2254,Z3789,Z759⟩,⟨(R u7 Z1145 7),Z2656,Z3973,(R u7 Z1145 7)⟩,⟨(R u90 Z1537 90),(R u57 Z3111 57),Z4103,(R u90 Z1537 90)⟩⟩,⟨⟨(R u91 (R u73 Z522 73) 91),(R u37 (R u7 Z1971 7) 37),Z3589,(R u91 (R u73 Z522 73) 91)⟩,⟨Z800,Z2347,Z3859,Z800⟩,⟨Z1212,Z2760,(R Z3995 u84 84),Z1212⟩,⟨(R u91 Z1597 91),(R u64 Z3265 64),(R Z4127 u124 124),(R u91 Z1597 91)⟩⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114),Z3322,(R Z4147 u114 114)⟩,⟨Z602,(R Z2140 u58 58),Z3668,Z602⟩,⟨(R u91 Z961 91),(R Z2482 u128 128),Z3925,(R u91 Z961 91)⟩,⟨Z1412,Z2859,Z4057,Z1412⟩⟩,⟨⟨(R u71 Z320 71),Z1849,Z3390,(R Z4166 u124 124)⟩,⟨Z705,Z2226,Z3739,Z705⟩,⟨Z1051,Z2616,Z3956,Z1051⟩,⟨Z1503,(R u57 Z2925 57),Z4074,Z1503⟩⟩,⟨⟨Z440,(R u37 Z1911 37),Z3508,Z440⟩,⟨Z771,(R (R Z2273 u106 106) u124 124),Z3810,Z771⟩,⟨(R u71 Z1165 71),Z2662,(R Z3977 u124 124),(R u71 Z1165 71)⟩,⟨Z1553,(R u57 Z3124 57),(R Z4108 u114 114),Z1553⟩⟩,⟨⟨(R u91 Z538 91),(R u101 (R u71 Z1997 71) 101),Z3614,(R u91 Z538 91)⟩,⟨Z804,Z2370,Z3863,Z804⟩,⟨Z1224,Z2771,Z4001,Z1224⟩,⟨Z1634,(R u64 Z3269 64),Z4131,Z1634⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z1658 u128 128),(R u64 Z3277 64),(R Z4136 u106 106)⟩,⟨Z557,Z2051,Z3632,Z557⟩,⟨Z868,Z2414,Z3875,Z868⟩,⟨(R u90 Z1331 90),(R (R Z2804 u114 114) u126 126),Z4010,(R u90 Z1331 90)⟩⟩,⟨⟨Z264,Z1791,Z3331,(R Z4154 u114 114)⟩,⟨Z652,Z2191,Z3708,Z652⟩,⟨Z991,(R u57 Z2490 57),Z3939,Z991⟩,⟨(R u91 Z1426 91),Z2895,(R Z4062 u124 124),(R u91 Z1426 91)⟩⟩,⟨⟨(R u7 Z338 7),Z1870,Z3434,(R u7 Z338 7)⟩,⟨(R u71 Z739 71),Z2235,Z3776,(R u71 Z739 71)⟩,⟨Z1101,(R (R Z2642 u113 113) u123 123),Z3961,Z1101⟩,⟨Z1514,(R u57 Z3000 57),Z4079,Z1514⟩⟩,⟨⟨(R u90 (R u73 Z469 73) 90),(R u101 Z1935 101),Z3515,(R u90 (R u73 Z469 73) 90)⟩,⟨Z790,Z2329,Z3824,Z790⟩,⟨(R u71 Z1175 71),(R (R (R Z2697 u84 84) u114 114) u124 124),(R Z3984 u84 84),(R u71 Z1175 71)⟩,⟨(R u91 Z1584 91),(R u64 Z3219 64),(R Z4114 u106 106),(R u91 Z1584 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 (R u1 Z1678 1) 37),(R u64 Z3281 64),Z4140⟩,⟨Z572,Z2056,Z3653,Z572⟩,⟨Z880,Z2427,Z3881,Z880⟩,⟨(R u91 (R Z1388 u89 89) 91),Z2833,Z4016,(R u91 (R Z1388 u89 89) 91)⟩⟩,⟨⟨Z288,(R (R Z1817 u67 67) u97 97),Z3372,(R Z4159 u124 124)⟩,⟨Z675,Z2195,Z3715,Z675⟩,⟨Z995,(R u57 Z2503 57),Z3945,Z995⟩,⟨Z1470,(R Z2909 u128 128),Z4067,Z1470⟩⟩,⟨⟨(R u71 Z365 71),(R u37 (R Z1888 u5 5) 37),Z3445,(R u71 Z365 71)⟩,⟨(R u71 Z751 71),Z2239,Z3783,(R u71 Z751 71)⟩,⟨(R u7 Z1132 7),Z2650,Z3970,(R u7 Z1132 7)⟩,⟨(R u90 Z1527 90),(R u57 Z3013 57),(R Z4097 u124 124),(R u90 Z1527 90)⟩⟩,⟨⟨Z500,(R u101 Z1939 101),Z3528,Z500⟩,⟨Z797,Z2341,Z3835,Z797⟩,⟨Z1194,(R u101 Z2729 101),(R Z3991 u84 84),Z1194⟩,⟨Z1589,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4120 u114 114),Z1589⟩⟩⟩,⟨⟨⟨Z155,Z1732,Z3318,(R Z4144 u124 124)⟩,⟨Z597,(R u57 Z2070 57),Z3663,Z597⟩,⟨Z921,Z2463,Z3915,Z921⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2841,Z4054,(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u7 Z315 7),Z1842,Z3385,(R Z4163 u126 126)⟩,⟨Z700,(R (R Z2222 u105 105) u123 123),Z3722,Z700⟩,⟨Z1032,(R Z2567 u58 58),Z3953,Z1032⟩,⟨(R (R Z1496 u89 89) u125 125),(R u57 Z2921 57),Z4071,(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3477,(R u73 (R u65 Z415 65) 73)⟩,⟨Z764,Z2256,Z3791,Z764⟩,⟨(R u7 Z1148 7),Z2657,(R Z3974 u114 114),(R u7 Z1148 7)⟩,⟨(R u90 Z1538 90),(R u57 Z3112 57),(R Z4105 u106 106),(R u90 Z1538 90)⟩⟩,⟨⟨(R u91 Z525 91),(R u37 (R u7 Z1973 7) 37),Z3591,(R u91 Z525 91)⟩,⟨Z801,Z2348,Z3860,Z801⟩,⟨Z1217,Z2764,(R (R Z3996 u84 84) u124 124),Z1217⟩,⟨(R u91 Z1598 91),(R u64 Z3266 64),(R Z4128 u126 126),(R u91 Z1598 91)⟩⟩⟩,⟨⟨⟨Z185,Z1765,Z3323,Z4149⟩,⟨Z609,(R Z2141 u58 58),Z3670,Z609⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R Z2484 u128 128),Z3931,(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨Z1413,Z2886,Z4058,Z1413⟩⟩,⟨⟨(R u71 Z321 71),Z1865,Z3425,(R Z4167 u126 126)⟩,⟨(R u7 Z716 7),Z2227,Z3746,(R u7 Z716 7)⟩,⟨(R (R Z1075 u69 69) u81 81),Z2618,(R Z3957 u124 124),(R (R Z1075 u69 69) u81 81)⟩,⟨Z1504,(R u57 Z2926 57),Z4075,Z1504⟩⟩,⟨⟨Z451,(R u37 Z1912 37),Z3509,Z451⟩,⟨Z775,(R u37 Z2278 37),Z3813,Z775⟩,⟨(R u71 Z1167 71),Z2663,(R Z3978 u126 126),(R u71 Z1167 71)⟩,⟨(R u91 Z1580 91),(R u64 Z3172 64),Z4110,(R u91 Z1580 91)⟩⟩,⟨⟨Z546,(R u101 (R u71 Z1999 71) 101),Z3615,Z546⟩,⟨(R u1 Z814 1),(R (R Z2380 u106 106) u126 126),Z3864,(R u1 Z814 1)⟩,⟨Z1228,Z2772,Z4002,Z1228⟩,⟨(R Z1654 u128 128),(R u64 Z3270 64),(R Z4132 u106 106),(R Z1654 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u37 (R u1 Z1666 1) 37),(R u64 Z3278 64),(R (R Z4137 u106 106) u124 124)⟩,⟨Z569,Z2053,Z3645,Z569⟩,⟨Z871,Z2415,Z3876,Z871⟩,⟨(R u90 (R Z1335 u89 89) 90),Z2806,Z4013,(R u90 (R Z1335 u89 89) 90)⟩⟩,⟨⟨(R Z269 u5 5),Z1799,Z3335,(R (R Z4155 u114 114) u124 124)⟩,⟨Z665,Z2192,Z3710,Z665⟩,⟨Z992,(R u57 Z2493 57),(R Z3940 u84 84),Z992⟩,⟨(R u90 Z1432 90),Z2898,(R Z4063 u126 126),(R u90 Z1432 90)⟩⟩,⟨⟨(R u71 Z361 71),(R u37 Z1873 37),Z3436,(R u71 Z361 71)⟩,⟨(R u71 Z740 71),Z2236,Z3778,(R u71 Z740 71)⟩,⟨Z1102,(R (R Z2646 u113 113) u123 123),Z3964,Z1102⟩,⟨Z1515,(R u57 Z3001 57),Z4087,Z1515⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),(R u101 Z1936 101),Z3517,(R u90 (R u73 Z472 73) 90)⟩,⟨Z791,Z2330,Z3825,Z791⟩,⟨Z1182,Z2700,(R Z3987 u84 84),Z1182⟩,⟨(R u91 Z1585 91),Z3237,(R Z4115 u106 106),(R u91 Z1585 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1712,(R u64 Z3282 64),(R Z4141 u114 114)⟩,⟨Z593,Z2057,Z3656,Z593⟩,⟨Z883,Z2434,Z3885,Z883⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2834,Z4050,(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩⟩,⟨⟨Z289,Z1818,Z3373,(R Z4160 u126 126)⟩,⟨Z678,(R (R Z2217 u105 105) u123 123),Z3716,Z678⟩,⟨Z996,(R Z2562 u58 58),Z3948,Z996⟩,⟨Z1471,(R Z2910 u128 128),Z4068,Z1471⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1891 101),Z3446,(R u71 Z366 71)⟩,⟨Z754,Z2242,Z3784,Z754⟩,⟨(R u7 Z1135 7),Z2651,(R Z3971 u106 106),(R u7 Z1135 7)⟩,⟨(R u90 Z1531 90),(R Z3076 u58 58),(R Z4099 u126 126),(R u90 Z1531 90)⟩⟩,⟨⟨(R (R Z514 u9 9) u27 27),(R u101 Z1940 101),Z3530,(R (R Z514 u9 9) u27 27)⟩,⟨Z798,Z2345,Z3854,Z798⟩,⟨Z1199,Z2753,(R Z3992 u84 84),Z1199⟩,⟨(R u91 Z1592 91),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4124,(R u91 Z1592 91)⟩⟩⟩,⟨⟨⟨Z158,Z1734,Z3319,(R Z4145 u126 126)⟩,⟨Z598,Z2126,Z3665,Z598⟩,⟨Z924,Z2465,(R Z3921 u106 106),Z924⟩,⟨Z1394,Z2843,Z4055,Z1394⟩⟩,⟨⟨(R u7 Z316 7),Z1843,Z3386,Z4164⟩,⟨Z702,Z2223,Z3724,Z702⟩,⟨Z1038,Z2594,(R Z3954 u114 114),Z1038⟩,⟨Z1500,(R u57 Z2923 57),Z4072,Z1500⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z1905,Z3483,(R u73 (R u65 Z418 65) 73)⟩,⟨Z769,Z2267,Z3801,Z769⟩,⟨(R u71 Z1161 71),Z2660,Z3975,(R u71 Z1161 71)⟩,⟨Z1540,(R u57 Z3118 57),Z4106,Z1540⟩⟩,⟨⟨(R u91 Z529 91),(R u37 (R u7 Z1974 7) 37),Z3596,(R u91 Z529 91)⟩,⟨Z802,Z2353,Z3861,Z802⟩,⟨Z1222,Z2768,(R (R Z3997 u84 84) u126 126),Z1222⟩,⟨(R u64 Z1613 64),(R u64 Z3267 64),(R Z4129 u126 126),(R u64 Z1613 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z1773,Z3324,(R Z4150 u124 124)⟩,⟨(R (R Z620 u5 5) u9 9),(R Z2142 u58 58),Z3690,(R (R Z620 u5 5) u9 9)⟩,⟨Z973,(R Z2485 u128 128),(R Z3933 u124 124),Z973⟩,⟨Z1414,Z2888,(R Z4059 u114 114),Z1414⟩⟩,⟨⟨(R u71 Z330 71),Z1866,Z3427,(R u71 Z330 71)⟩,⟨(R u7 Z720 7),Z2231,Z3756,(R u7 Z720 7)⟩,⟨Z1076,Z2619,(R Z3958 u126 126),Z1076⟩,⟨Z1508,(R u57 Z2927 57),(R Z4076 u124 124),Z1508⟩⟩,⟨⟨Z453,(R u37 Z1913 37),Z3510,Z453⟩,⟨Z783,Z2299,Z3816,Z783⟩,⟨(R u71 Z1171 71),Z2665,Z3979,(R u71 Z1171 71)⟩,⟨Z1581,(R u64 Z3173 64),(R Z4111 u124 124),Z1581⟩⟩,⟨⟨Z547,(R u101 (R u71 Z2000 71) 101),Z3616,Z547⟩,⟨Z833,Z2382,Z3866,Z833⟩,⟨(R u57 Z1253 57),Z2777,Z4005,(R u57 Z1253 57)⟩,⟨(R Z1655 u128 128),(R u64 Z3271 64),(R Z4133 u106 106),(R Z1655 u128 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
