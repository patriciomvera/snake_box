import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2267088 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044931) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 32438613270563) (lf 5704933395) (lf 3195149)) (node (lf 1302673) (lf 132504104607913) (lf 123160135155916) (lf 3539287)) (node (lf 972865490711134356) (lf 68723570810925) (lf 16175145129) (lf 15436144742)) (node (lf 123708011454617) (lf 112163408068740) (lf 1007699) (lf 11543543852))) (node (node (node (lf 2483200005) (lf 1695868) (lf 2483200005) (lf 2483200005)) (lf 130304007577765) (lf 103367511432038939215052822) (lf 3359011)) (node (lf 11879587985) (lf 11363464594523139899412) (lf 6510321753) (lf 3457383)) (node (lf 86322065875085) (lf 69823216672815) (lf 62129722466349) (lf 10201194520)) (node (lf 55528894275589) (lf 1044953874094915720) (lf 8389615707) (lf 16107044916))) (node (node (node (lf 1122439) (lf 126458870415456) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 15101272279) (lf 3359031)) (node (lf 86321931657363) (lf 31339772813353) (lf 55531981545509) (lf 3449251)) (node (lf 12819112095) (lf 140200551866543) (lf 110621361574202983892762670) (lf 10469670940)) (node (lf 127004935774371) (lf 14027432133) (lf 17114710238) (lf 105565599039546))) (node (node (lf 11342651529) (lf 62126769446953) (lf 53332555817045) (lf 3342663)) (node (lf 118209782161559) (lf 103366643761306) (lf 130857454854310) (lf 11543830572)) (node (lf 53330676293657) (lf 106115624304800) (lf 7584194641) (lf 13892911144)) (node (lf 89462576903014139050622984) (lf 1958095) (lf 3195139) (lf 123158187999296)))) (node (node (node (node (lf 1597573) (lf 17046683715) (lf 1597573) (lf 1597573)) (lf 129205167038635) (lf 51132995624981) (lf 3244303)) (node (lf 1433759) (lf 8855301943827497287824) (lf 105785658228184424664121374) (lf 3408225)) (node (lf 10404368998033204142098) (lf 103916399599773) (lf 7315742763) (lf 1106044)) (node (lf 11208532131) (lf 15503909063) (lf 679987) (lf 139649520484396))) (node (node (node (lf 11074084997) (lf 819284) (lf 11074084997) (lf 11074084997)) (lf 6936768500368374268044) (lf 122609976533143) (lf 3457321)) (node (lf 10134659219) (lf 93694038668630720082395158) (lf 123710025179297) (lf 3211631)) (node (lf 6936696433977169445004) (lf 106115691405495) (lf 110016824881924623630434348) (lf 123155503644696)) (node (lf 92370051022980) (lf 1695949) (lf 8523833403) (lf 105565330604086))) (node (node (node (lf 1122313) (lf 15435874404) (lf 1122313) (lf 1122313)) (lf 12819226795) (lf 14564384921) (lf 3522871)) (node (lf 85771907383428) (lf 31339772715033) (lf 13134550210374361710628) (lf 3391869)) (node (lf 14966579355) (lf 7084410014100092207262) (lf 140203907735727) (lf 126454307012636)) (node (lf 100617059360931) (lf 14832738501) (lf 140203706269886) (lf 117660227125306))) (node (node (lf 42334217805837) (lf 106114751783085) (lf 68725718605853) (lf 3260747)) (node (lf 7895918115861830975622) (lf 68723839311931) (lf 1908841) (lf 12482723847)) (node (lf 123705863954589) (lf 565315) (lf 132507192107241) (lf 11275108392)) (node (lf 89464347826477860678565896) (lf 15101206733) (lf 3293443) (lf 12885917760)))) (node (node (node (node (lf 1597587) (lf 14362001487) (lf 1597587) (lf 1597587)) (lf 90673421238059478307651620) (lf 12544200349672429731860) (lf 3375385)) (node (lf 2214731785) (lf 3557187603) (lf 140202699612375) (lf 3375461)) (node (lf 120409073885339) (lf 35738356244535) (lf 1941613) (lf 92369177608216)) (node (lf 55528088969251) (lf 14564253833) (lf 8523800631) (lf 1597492))) (node (node (node (lf 11074183301) (lf 17046683732) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488437388) (lf 999917878962077846) (lf 3522861)) (node (lf 46731190509587) (lf 93696104730988573316399126) (lf 1013431976446263456) (lf 3457393)) (node (lf 8117414155484147122316) (lf 106115691372719) (lf 131957302050988) (lf 10201563160)) (node (lf 30239321546787) (lf 1925327) (lf 68727732019261) (lf 12214501430))) (node (node (node (lf 9740061023700435124228) (lf 131956831289446) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040583343) (lf 1777817) (lf 3350935)) (node (lf 47830433718291) (lf 35737953443865) (lf 108203214782563847118798918) (lf 3539325)) (node (lf 1318945) (lf 35738356260897) (lf 9372026984762366017742) (lf 94569274638376)) (node (lf 8486322024707295297670) (lf 8707854109071898083468) (lf 8523751521) (lf 131953878499386))) (node (node (lf 95118293082253) (lf 132504104607919) (lf 68725987057741) (lf 3375445)) (node (lf 84628054252200188107210772) (lf 68723570860077) (lf 62129454227497) (lf 688135)) (node (lf 88521223381137) (lf 1614019) (lf 1085498367919587504) (lf 139649252048936)) (node (lf 792726454291169416) (lf 132505178579089) (lf 3457285) (lf 14362001475)))) (node (node (node (node (lf 872488965) (lf 15435874383) (lf 872488965) (lf 872488965)) (lf 130304007577771) (lf 1761367) (lf 3277083)) (node (lf 11879456909) (lf 3959840803) (lf 9371950412022486253726) (lf 3506533)) (node (lf 85837127663781805736280084) (lf 69823350956087) (lf 68727060930661) (lf 102264782405656)) (node (lf 55528357437477) (lf 15638077577) (lf 1908953) (lf 14362001460))) (node (node (node (lf 73735) (lf 131955757547606) (lf 73735) (lf 73735)) (lf 3154468903) (lf 48934106603545) (lf 3424565)) (node (lf 46732801155093) (lf 12282282134) (lf 6778806307) (lf 3391859)) (node (lf 6375596055) (lf 140200686117023) (lf 62129856929895) (lf 10469408796)) (node (lf 56628540137507) (lf 6241755205) (lf 2089087) (lf 126456051843126))) (node (node (node (lf 10268778629) (lf 139654083887216) (lf 10268778629) (lf 10268778629)) (lf 35737416605737) (lf 14832853147) (lf 3227973)) (node (lf 47832447049751) (lf 855787295844155546) (lf 131407277777063) (lf 10201653272)) (node (lf 35736342732825) (lf 106115691421873) (lf 9372022478413690945710) (lf 105564391079976)) (node (lf 57727649128487) (lf 909391) (lf 8389533761) (lf 13087801408))) (node (node (lf 918828891648401540) (lf 106114751766673) (lf 68725718556701) (lf 3539285)) (node (lf 84122774184073) (lf 68723839311925) (lf 1908967) (lf 15033171975)) (node (lf 123705863938193) (lf 55531042021381) (lf 974947) (lf 105564659515436)) (node (lf 1044931881915957384) (lf 132506252353681) (lf 3178761) (lf 819267))))) (node (node (node (node (node (lf 1106053) (lf 16107724912) (lf 1106053) (lf 1106053)) (lf 102816082665643) (lf 5839151123) (lf 3244301)) (node (lf 1433745) (lf 132503030800529) (lf 121510666272924) (lf 3277149)) (node (lf 972861642219094152) (lf 68723570810909) (lf 16175145129) (lf 16107044871)) (node (lf 123708011454609) (lf 1630279) (lf 1007667) (lf 126455380754476))) (node (node (node (lf 4630814725) (lf 17047347326) (lf 4630814725) (lf 4630814725)) (lf 103915460010125) (lf 103367511432038389123694614) (lf 3227943)) (node (lf 14027071633) (lf 11363464596172608667668) (lf 6510321697) (lf 3506535)) (node (lf 103914386186389) (lf 69823216672799) (lf 68726792429645) (lf 13892780056)) (node (lf 95119098552483) (lf 1044953874766020744) (lf 8389615675) (lf 1015860))) (node (node (node (lf 1237127) (lf 131956428636256) (lf 1237127) (lf 1237127)) (lf 12819243183) (lf 123709622509721) (lf 3408183)) (node (lf 86321931657349) (lf 31339772813337) (lf 59930162274341) (lf 3187075)) (node (lf 14966595743) (lf 140200551866527) (lf 140203907735787) (lf 117658213859356)) (node (lf 100617059377319) (lf 14832771277) (lf 17114710206) (lf 12482895930))) (node (node (lf 6198790635083801870468) (lf 62125695639569) (lf 68725987057755) (lf 3162443)) (node (lf 100615985488019) (lf 104466155389082) (lf 127558852591782) (lf 1105972)) (node (lf 87046201075363972919820304) (lf 869299194305052832) (lf 7584194609) (lf 11274977320)) (node (lf 89464347826477860678582308) (lf 1712209) (lf 3227907) (lf 12885721152)))) (node (node (node (node (lf 1204359) (lf 17047249022) (lf 1204359) (lf 1204359)) (lf 1053937981860438178) (lf 46734814781461) (lf 3260687)) (node (lf 927837191354318982) (lf 3691421747) (lf 140202833862875) (lf 3440993)) (node (lf 10404369013426501148690) (lf 106115557073053) (lf 16040960235) (lf 17046683655)) (node (lf 11476983971) (lf 8486466157489704943750) (lf 13651140118577370775602) (lf 12214255668))) (node (node (node (lf 13221568645) (lf 15435874388) (lf 13221568645) (lf 13221568645)) (lf 8707655931444491223180) (lf 122060287959238) (lf 3522857)) (node (lf 10403094675) (lf 93696104730989123407855654) (lf 1013431976714764496) (lf 3285391)) (node (lf 8117288054694580748428) (lf 106115691405487) (lf 132507057873069) (lf 10201366552)) (node (lf 94569074278532) (lf 1794253) (lf 8255266875) (lf 12214362166))) (node (node (node (lf 22541666164741) (lf 16107044964) (lf 22541666164741) (lf 22541666164741)) (lf 16040452267) (lf 1843417) (lf 3359035)) (node (lf 85772108734596) (lf 35737953542185) (lf 13134568224772871192612) (lf 3416479)) (node (lf 12819095703) (lf 9371810785588483047582) (lf 140203773485287) (lf 131951865233436)) (node (lf 127005875298467) (lf 15906480325) (lf 8523849841) (lf 123157785346106))) (node (node (lf 9887797112474236461060) (lf 132503030849709) (lf 53332555767885) (lf 3342667)) (node (lf 7896026205551422750854) (lf 33539064504365) (lf 62129454243941) (lf 12483354682)) (node (lf 106113677910169) (lf 581699) (lf 132507192107217) (lf 126455112319016)) (node (lf 128104447402149) (lf 16174948557) (lf 3326211) (lf 139650862661696)))) (node (node (node (node (lf 1597603) (lf 15033172047) (lf 1597603) (lf 1597603)) (lf 90673421238059478307602444) (lf 12544182333624451366932) (lf 3408153)) (node (lf 3288473609) (lf 3959873587) (lf 140202699579551) (lf 3391845)) (node (lf 102815008776339) (lf 35738356244527) (lf 62129722712165) (lf 94568200896536)) (node (lf 55528894275619) (lf 15637995657) (lf 7986798679) (lf 647220))) (node (node (node (lf 13221666949) (lf 123159664394326) (lf 13221666949) (lf 13221666949)) (lf 3288719399) (lf 122060220711062) (lf 3178801)) (node (lf 29139004497941) (lf 104465886920854) (lf 1013430876934635680) (lf 3482023)) (node (lf 8117414157133615890572) (lf 106115691372703) (lf 130307833036972) (lf 139648178307096)) (node (lf 56627600613411) (lf 1925339) (lf 8389501021) (lf 117659958689846))) (node (node (node (lf 84122371432581) (lf 15436054630) (lf 84122371432581) (lf 84122371432581)) (lf 8781505959783715651750) (lf 1794139) (lf 3440961)) (node (lf 30238650343447) (lf 94905178124558541550665770) (lf 108203214782563847118798886) (lf 3359103)) (node (lf 35736342749209) (lf 4362592317) (lf 8855513644349823500462) (lf 11274715176)) (node (lf 1384489) (lf 663631) (lf 8523751489) (lf 12483264570))) (node (node (lf 112711552868493) (lf 106114751766697) (lf 68725987057693) (lf 3391829)) (node (lf 84628054252196339615170568) (lf 68723570860061) (lf 16175145191) (lf 1106004)) (node (lf 106113677893785) (lf 1630403) (lf 1085498367650955440) (lf 11543150636)) (node (lf 1044931881915957412) (lf 16175079633) (lf 3482023) (lf 14362894422)))) (node (node (node (node (lf 1409359877) (lf 16107044943) (lf 1409359877) (lf 1409359877)) (lf 103915460059301) (lf 103367511432038939215151174) (lf 3326235)) (node (lf 10805715081) (lf 11363464596172608782372) (lf 1843297) (lf 3539301)) (node (lf 88521223397525) (lf 34638576148527) (lf 62129722662989) (lf 105563317338136)) (node (lf 55528894308389) (lf 1044953874766020804) (lf 1900760) (lf 15033172020))) (node (node (node (lf 188423) (lf 14362312790) (lf 188423) (lf 188423)) (lf 4228243495) (lf 53332287348761) (lf 3473717)) (node (lf 46731190509573) (lf 104465886920854) (lf 7181492323) (lf 3473779)) (node (lf 6375858207) (lf 105015911309487) (lf 69826572574823) (lf 100066027552796)) (node (lf 56628540203047) (lf 7315497029) (lf 8523604031) (lf 131953610063926))) (node (node (node (lf 92919001391241) (lf 17046683772) (lf 92919001391241) (lf 92919001391241)) (lf 26941055115281) (lf 14967070875) (lf 3162439)) (node (lf 100615582834835) (lf 104466222637226) (lf 128108608413863) (lf 11274616839)) (node (lf 53328528777241) (lf 106115691323553) (lf 1974385) (lf 11274838056)) (node (lf 57728185999399) (lf 1712335) (lf 8389402689) (lf 13893107776))) (node (node (lf 385041) (lf 132504104607917) (lf 105181121531399715726917660) (lf 3359063)) (node (lf 119307280507029) (lf 68723839311917) (lf 15638257833) (lf 15033491552)) (node (lf 123708011454621) (lf 11953868503918561476612) (lf 974931) (lf 11543412780)) (node (lf 1044931881915941000) (lf 8855446076609906966672) (lf 3211529) (lf 1597540))))) (node (node (node (node (node (lf 1204357) (lf 1015875) (lf 1204357) (lf 1204357)) (lf 129204361732267) (lf 51133264076883) (lf 3162383)) (node (lf 1302663) (lf 132504104607889) (lf 1826911) (lf 3211615)) (node (lf 972865490711134344) (lf 106115557187757) (lf 1908905) (lf 16107233392)) (node (lf 8264866511433774596240) (lf 12027664488512300269574) (lf 811091) (lf 131952938975276))) (node (node (node (lf 78582687194285503361908741) (lf 14362001492) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 130304812884133) (lf 122610110881943) (lf 3375401)) (node (lf 14027202705) (lf 1499191) (lf 106389051217826615441096736) (lf 3539303)) (node (lf 121506572230805) (lf 96114251527134608856825886) (lf 68726792429613) (lf 10201235480)) (node (lf 95119098552453) (lf 1044953874766004360) (lf 8523833451) (lf 17046683700))) (node (node (node (lf 1368199) (lf 15033401440) (lf 1368199) (lf 1368199)) (lf 16040468655) (lf 1777879) (lf 3473719)) (node (lf 85772108734610) (lf 35737953558569) (lf 13134568226422340206660) (lf 3219847)) (node (lf 10671579287) (lf 140200551833775) (lf 140203907735783) (lf 123155772080156)) (node (lf 127005338443943) (lf 15906513101) (lf 17114579134) (lf 13893058618))) (node (node (lf 24740957921293) (lf 91882494582086001678942224) (lf 68725718605909) (lf 3195211)) (node (lf 118209782210711) (lf 1548349) (lf 1071984270166769830) (lf 12214255623)) (node (lf 88521357631641) (lf 106115624206496) (lf 7583965233) (lf 117659019165736)) (node (lf 89464347826474012186542088) (lf 12396644407632502292496) (lf 3252619) (lf 126456722931776)))) (node (node (node (node (lf 1335431) (lf 688207) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 51133264076869) (lf 3293455)) (node (lf 1187857) (lf 3959857203) (lf 140202833862871) (lf 3490145)) (node (lf 102815008792731) (lf 103916332482716) (lf 16040943787) (lf 17046757502)) (node (lf 93469629776035) (lf 14564335815) (lf 8523800679) (lf 12482723892))) (node (node (node (lf 10000375941) (lf 16107044948) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488486540) (lf 122060287959190) (lf 3440941)) (node (lf 10403111059) (lf 93696104730989123407855638) (lf 1013431976714764448) (lf 3309935)) (node (lf 8117414157133615939732) (lf 106115691405471) (lf 132507057627309) (lf 126454038577176)) (node (lf 94569275629700) (lf 1925325) (lf 8389615725) (lf 13087719478))) (node (node (node (lf 22541666230281) (lf 1015908) (lf 22541666230281) (lf 22541666230281)) (lf 12819226791) (lf 15101272217) (lf 3277119)) (node (lf 1237015) (lf 35737953542169) (lf 13134568226422339960868) (lf 3441021)) (node (lf 14966579351) (lf 9371806279240076607646) (lf 140203773485231) (lf 10469998620)) (node (lf 6715398561535624495238) (lf 15906611405) (lf 8523849825) (lf 12483067962))) (node (node (lf 9887797121271134814221) (lf 106114751783081) (lf 68725987057749) (lf 3178833)) (node (lf 1253401) (lf 33539064504349) (lf 57731273498665) (lf 12885426183)) (node (lf 123705863954585) (lf 680003) (lf 132507192074417) (lf 131952670539816)) (node (lf 128104984289447) (lf 14027432081) (lf 3350935) (lf 688195)))) (node (node (node (node (lf 873787397950718084) (lf 15034081376) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318390292645) (lf 12544200348022960848916) (lf 3490073)) (node (lf 5435957257) (lf 3691405347) (lf 8265145767599913156766) (lf 3424613)) (node (lf 981871590655615122) (lf 35738356211759) (lf 68726792478821) (lf 10200973336)) (node (lf 29140078370853) (lf 15637979273) (lf 7986798647) (lf 1695796))) (node (node (node (lf 13221798021) (lf 14362116182) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 1777753) (lf 3375413)) (node (lf 46731190542357) (lf 12752183462) (lf 6913040483) (lf 3539313)) (node (lf 4228128799) (lf 140200686117047) (lf 131957301805228) (lf 92369446043676)) (node (lf 30239724216359) (lf 1053962173398220994) (lf 8389369917) (lf 123157516910646))) (node (node (node (lf 92918464454789) (lf 139653412798566) (lf 92918464454789) (lf 92918464454789)) (lf 1450033) (lf 6376104027) (lf 3547567)) (node (lf 47832447000599) (lf 94905178124558541550665754) (lf 108203214755541699262988326) (lf 3383707)) (node (lf 53328528793625) (lf 4362592289) (lf 9372026984762365821102) (lf 100066832859176)) (node (lf 22542605918217) (lf 647239) (lf 8523620417) (lf 139650460008506))) (node (node (lf 95118293049477) (lf 97318390276241) (lf 68725718556749) (lf 3424597)) (node (lf 84628054252200188107210760) (lf 35738221977645) (lf 16175145191) (lf 14362001415)) (node (lf 123705863938201) (lf 1613893) (lf 1085497268139327664) (lf 100067101294636)) (node (lf 8560081976655523119240) (lf 15101206673) (lf 3514795) (lf 15033172035)))) (node (node (node (node (lf 2483101701) (lf 16107823216) (lf 2483101701) (lf 2483101701)) (lf 130303739125925) (lf 103367511432038939215151126) (lf 3490077)) (node (lf 11879456905) (lf 11363464596172608782356) (lf 6510338141) (lf 3359079)) (node (lf 88521223397517) (lf 34638576148511) (lf 62129722662957) (lf 10201096216)) (node (lf 55528088969221) (lf 972891882010476680) (lf 8523849851) (lf 819252))) (node (node (node (lf 319495) (lf 139652339056726) (lf 319495) (lf 319495)) (lf 7449600047) (lf 53332287332377) (lf 3506485)) (node (lf 46732801187861) (lf 104465886920854) (lf 6913024035) (lf 3539315)) (node (lf 10805829787) (lf 105015911309471) (lf 62129856897071) (lf 102265050841116)) (node (lf 88859811120685952352403462) (lf 5167947789) (lf 115457101795695841518534718) (lf 12214829110))) (node (node (lf 10268844169) (lf 62125695672361) (lf 122060556427418) (lf 3211591)) (node (lf 118207768879251) (lf 104466222637210) (lf 131407143297191) (lf 11275395112)) (node (lf 35736342700049) (lf 869299194305052832) (lf 7584211053) (lf 13087604776)) (node (lf 57727112241161) (lf 1695943) (lf 7584096321) (lf 12885590080))) (node (node (lf 9961593105864873607174) (lf 132503030833297) (lf 123709890977949) (lf 3408215)) (node (lf 720660063086346376) (lf 68723839311901) (lf 15638257833) (lf 819207)) (node (lf 106113677861009) (lf 11953940561512599404548) (lf 974899) (lf 117659287601196)) (node (lf 1400875) (lf 5839167571) (lf 3227913) (lf 15435874371))))) (node (node (node (node (node (lf 1335429) (lf 1597564) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 51132995625029) (lf 3211535)) (node (lf 1433735) (lf 8855234388183685070992) (lf 69825498701911) (lf 3318163)) (node (lf 972865490711117960) (lf 106115557187741) (lf 7449976939) (lf 1015815)) (node (lf 87650737709102135901454371) (lf 12027736546106338197510) (lf 811059) (lf 11543740460))) (node (node (node (lf 10000343173) (lf 15033172052) (lf 10000343173) (lf 10000343173)) (lf 130303739076749) (lf 119311441649815) (lf 3408169)) (node (lf 7674638256168252833928) (lf 34638307581975) (lf 123710025212113) (lf 3195245)) (node (lf 121508719730837) (lf 96114251522628260181950494) (lf 59930162339885) (lf 117657945423896)) (node (lf 94569275629730) (lf 12175328519692063703106) (lf 8523833435) (lf 102266795671606))) (node (node (node (lf 1630343) (lf 139653010145376) (lf 1630343) (lf 1630343)) (lf 11745452199) (lf 14564384921) (lf 3506487)) (node (lf 83572884127876) (lf 35737953558553) (lf 13134568226422340206628) (lf 3375485)) (node (lf 12819095707) (lf 140200551833759) (lf 132507192058031) (lf 10469802012)) (node (lf 127005875314855) (lf 14027432077) (lf 140203706269886) (lf 12482936890))) (node (node (lf 24740957888517) (lf 97318524526761) (lf 51133398294557) (lf 3244363)) (node (lf 6715326495144419672198) (lf 35738222026805) (lf 130857387475110) (lf 12214919222)) (node (lf 106113677910173) (lf 106115489988768) (lf 111225344864161882050265136) (lf 123156577386536)) (node (lf 89464347826477860678582280) (lf 12396716465226540220432) (lf 3285391) (lf 131954281152576)))) (node (node (node (node (lf 1335443) (lf 1695828) (lf 1335443) (lf 1335443)) (lf 59927477755949) (lf 51132995510293) (lf 3326223)) (node (lf 1140957193) (lf 3557187619) (lf 140202833862815) (lf 3514795)) (node (lf 102814874558611) (lf 1564735) (lf 130857723322538) (lf 85772107743256)) (node (lf 1351717) (lf 15638077639) (lf 8523800663) (lf 12885426228))) (node (node (node (lf 11074117765) (lf 1015892) (lf 11074117765) (lf 11074117765)) (lf 8707709974640019669132) (lf 118761685827734) (lf 3457325)) (node (lf 1220629) (lf 93696104703966975552176150) (lf 1013431976714698912) (lf 3441009)) (node (lf 8117414157133615939724) (lf 140200686117051) (lf 131957302051020) (lf 131951596797976)) (node (lf 1368103) (lf 1794255) (lf 8389615709) (lf 13893025846))) (node (node (node (lf 9739988966106397196292) (lf 17046683748) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040452263) (lf 15101272217) (lf 3309887)) (node (lf 30238247673875) (lf 31339638497305) (lf 1892455) (lf 3473789)) (node (lf 14966841503) (lf 1581121) (lf 140203773452463) (lf 139648446742556)) (node (lf 8486285992611741450374) (lf 14832738445) (lf 8523849793) (lf 126456320278586))) (node (node (lf 95117487743109) (lf 132503030849705) (lf 53332555767837) (lf 3244369)) (node (lf 18143619768329) (lf 68723570860085) (lf 62129454243881) (lf 12886007872)) (node (lf 123708011454623) (lf 811075) (lf 1085498367919587536) (lf 11275305000)) (node (lf 128104984289417) (lf 132506252353741) (lf 3449251) (lf 1597524)))) (node (node (node (node (lf 1089541) (lf 819279) (lf 1089541) (lf 1089541)) (lf 97318390292621) (lf 12544200349672429617172) (lf 3522841)) (node (lf 10805715085) (lf 3691405331) (lf 9371954918371161129118) (lf 3457381)) (node (lf 1286173) (lf 35738356211743) (lf 59930565189677) (lf 100065759117336)) (node (lf 24741763391493) (lf 14564335753) (lf 7986667575) (lf 688180))) (node (node (node (lf 7231862348606289805445) (lf 126458199326806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449485359) (lf 53332287348821) (lf 3391797)) (node (lf 29138736029701) (lf 12752183446) (lf 7181475939) (lf 3359091)) (node (lf 4228112407) (lf 140200686117039) (lf 1957999) (lf 94568469331996)) (node (lf 56628540153895) (lf 5436448837) (lf 14020088513050138345532) (lf 12214632502))) (node (node (node (lf 9731907717) (lf 16107143280) (lf 9731907717) (lf 9731907717)) (lf 62125695688745) (lf 14967087323) (lf 3178821)) (node (lf 47832446984211) (lf 105015911211163) (lf 108203214782563297027211302) (lf 10200743943)) (node (lf 18143888220177) (lf 96716463925156082222497824) (lf 9372026984762097385646) (lf 102265856147496)) (node (lf 57727112241189) (lf 778319) (lf 8389533793) (lf 12885450816))) (node (node (lf 112711552966797) (lf 132503030833321) (lf 51132995575837) (lf 3490133)) (node (lf 84628054252200188107194376) (lf 35738221977629) (lf 132506789404841) (lf 14362402902)) (node (lf 106113677893777) (lf 55531042086981) (lf 1007735) (lf 102266124582956)) (node (lf 1044928033423917192) (lf 16174948497) (lf 3547567) (lf 15033983072)))) (node (node (node (node (lf 4630585349) (lf 1015887) (lf 4630585349) (lf 4630585349)) (lf 130304812884139) (lf 103367511405016791359471638) (lf 3178785)) (node (lf 14026940553) (lf 11363446580124630417428) (lf 53332690051105) (lf 3408231)) (node (lf 121506840682651) (lf 69823216705591) (lf 68727060930605) (lf 13087473688)) (node (lf 55528894341157) (lf 1044949476048404616) (lf 8389615723) (lf 15435874356))) (node (node (node (lf 581639) (lf 15033204832) (lf 581639) (lf 581639)) (lf 11879702699) (lf 15101272279) (lf 3522869)) (node (lf 46732801122309) (lf 35737953558581) (lf 59930162520133) (lf 3252619)) (node (lf 10805829783) (lf 140200551866551) (lf 110621361578709332567638062) (lf 105563585773596)) (node (lf 100616656707747) (lf 7315628109) (lf 140203773386943) (lf 139650191573046))) (node (node (lf 11342585993) (lf 62126769446957) (lf 1810525) (lf 3227975)) (node (lf 100615985504407) (lf 855787295844155546) (lf 130857454854342) (lf 11543085063)) (node (lf 53328528744465) (lf 106115624304816) (lf 62129856946225) (lf 11274936360)) (node (lf 57727112224777) (lf 1827023) (lf 3187075) (lf 117660629778496))) (node (node (lf 1187975) (lf 106114751733905) (lf 123709890863261) (lf 3490135)) (node (lf 7969714099905612644488) (lf 33538661785629) (lf 1974505) (lf 1106020)) (node (lf 123705863905425) (lf 13758931077) (lf 1007715) (lf 123156845821996)) (node (lf 32438747504683) (lf 6107603027) (lf 3178765) (lf 15436636262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb1e15f82c70e29 0x14f60dd853d09a5 0x13de27b81c703f1 0x5a60bc81690115) (w 0x217618482d70459 0x18ce30286c30c65 0x18e242fc6cb0c6d 0xecc24148618bde)) (q (w 0x178c35f86668907 0xd22431c001074e 0x19ca1a4c0810106 0xa2c14e48658d96) (w 0x21a6359869690cf 0x21b6263886b8c76 0x178e00085e50bc5 0x1f42f086c50c0d))) (q (q (w 0x1b5432045e58002 0x1a7636a869c90df 0x21ce26988718d22 0x12d40cc81b7098e) (w 0x1b2c36448758b2a 0x21de146829c8d93 0x21e60bf844f0961 0x1b3233bc5f50ced)) (q (w 0x16dc14e887b90c2 0x66c14d487d851a 0x5bc0c1808a90ff 0x220e0bb808a9103) (w 0xc04442c19f0535 0x22260ca829a910f 0x17b603e85ed0c1d 0x1c4118460f8cc2)))) (q (q (q (w 0x223608682dc9117 0x14430286c30bf1 0x1adc2c5405180fa 0x1ade0bf808a8bf3) (w 0x184a447c6770c79 0x18de31b88918d96 0x17dc31f489381e6 0x1b4e36a86d28c7f)) (q (w 0x1a32324c5f70c91 0x52c074468d8d1e 0x171244ac2b50572 0x1b143324897829a) (w 0x226603e83a70c0e 0x190632086d50c21 0x52408a489b81e2 0x227e4378624913b))) (q (q (w 0x2286066889b055d 0x228e22681810209 0x22963f18181107d 0x22a34ac6c10d29) (w 0x52453c6f3101e 0x14140fc47ef8fde 0x1de414087849153 0x9cc13b87e69157)) (q (w 0x1b0431648ab9156 0x11e42db48ad8c72 0xff420948af8606 0xe841e083809163) (w 0xcbc16e43c18746 0x7e40c481aa9167 0x1b2c34948b583f6 0x22de136808a8d27))))) (q (q (q (q (w 0x18ea317c6b30c5d 0x70c0fc48b98be6 0x50404548bb84da 0x22a45fc243117b) (w 0x21ac26448c1865a 0xdc41b983a09187 0x231e19a85c2918b 0x10ba367c6b30d9d)) (q (w 0x71c0fb48c98712 0x233613b81fa9197 0xa82467c2490115 0x11442cd48d1911e) (w 0xbd417c878691a7 0x235e447841291ab 0x7ea46cc329056d 0x22a46dc1f90312))) (q (q (w 0x12ca46ec3370672 0x141446948df87d2 0x238e19f82b691c3 0x233a472c2670115) (w 0x233e16e82e10282 0xb72460c32b1181 0x81c17048e7861e 0x23ae24685c491d3)) (q (w 0x22a476c63f0541 0x1872477c3410686 0xcec16d45f58bea 0x199633283a68c3b) (w 0xb7230ec2030c39 0x22c478c10d067a 0xc7c15648f38c3a 0x1b0433a48f58b22)))) (q (q (q (w 0x1f82360c6cd0ceb 0xa6a47bc17302ea 0xff420e48f990d6 0x94412582da91f7) (w 0xe2a47ec50b0aaa 0x12d426348ff89fa 0xa34173829a9203 0x241607088c89207)) (q (w 0x177e2ef8663074d 0x198e05082450115 0x22a483c3f70115 0x138a484c28504e2) (w 0x9bc045490b838e 0x2436050808a84df 0x1aac326490f8286 0x1f4193864d8c16))) (q (q (w 0x244e180829a9223 0x69e0d380070359 0x19ea0d6c32905b9 0x2e4151467b8daa) (w 0x13b40db81e2922b 0xd9c19c8882922f 0x1d42441c30b06be 0x67c0cd878309f6)) (q (w 0x13a426284cd096a 0x16540db82aa9233 0x247607082b89237 0x22220b6c16d0d6d) (w 0x131a35bc2eb051a 0x1b3434b85b70afe 0x18e431d85ef0be6 0x185634786148bdf)))))) (q (q (q (q (q (w 0x18e60da831b0555 0x19a248fc0770461 0x7a22f3c3a70bce 0x6fc15a4197832e) (w 0xdfc01683d08cd3 0x248e28185749243 0xada492c0b90825 0xc3c15a492781c2)) (q (w 0x24ae22588469253 0x24b626485850825 0x24be25a851d098d 0x3c2498c04903d1) (w 0x384217449f893e 0x24d634986269267 0xe9a339c8910ce5 0xe0c27146678cce))) (q (q (w 0x71c15a4891835e 0x17ce2f98628926f 0x1f249cc86b0541 0x17dc30b46078c0e) (w 0x185e36786968bef 0x22a319c63300f9 0xb6234bc27904d2 0x1b3e19682d9821a)) (q (w 0x24ee06a85970559 0x10b20dfc1bf1129 0x1b04208493d888a 0x22e431446c18b6e) (w 0x22e62c484108c53 0xb34151493f853e 0x21de17788769283 0x66c4a1c28b053d)))) (q (q (q (w 0x34c06785e4928b 0x244e1458912928f 0x166a4a4c5810821 0x253627f894b8896) (w 0x218a4a7c46d0821 0x131a4a8c4bb097a 0x160c2c385b70c2e 0x10b41c8843292a7)) (q (w 0xadc12688bc92ab 0xa2c15748bd8572 0xa34173829c92af 0x3dc31b829c92b3) (w 0x245c49a84c692b7 0x7a249ac4b509da 0x256a4aec19b09e2 0xe9a4afc43d0172))) (q (q (w 0xbe43f543a78cd6 0xa7444784108cd7 0x258e220842c92c3 0x259641e85970f7d) (w 0x259e42a85950f7d 0xe924b4c54509bd 0x25ae228850500c2 0x1f9a2fec6bf0bf9)) (q (w 0x138a4b6c7e10bae 0x25be0e381f90722 0x4ca32cc6bf0cb1 0x13824b8c07102e2) (w 0x25d62a2897389ea 0x25de14682ef0541 0xa0c4bcc05f03f1 0x25f6103818c92f7))))) (q (q (q (q (w 0x25fe0d182070451 0x20e24c0c50d0415 0x15ec4b0498391f6 0x153c27049858afa) (w 0x147c42541c5838a 0xff420f49878a4a 0xb724c5c3831313 0xf6c2b9498d860e)) (q (w 0xeb4241498f87c2 0x26461fa84b08907 0x264e1a283470115 0x22da4cac0df056d) (w 0x123c2e3499784fe 0xdcc1cd499991ba 0xa2c444499b86e2 0x11402384e4933b))) (q (q (w 0x67c0ca8768933f 0x254c2f7829a9343 0xccc198808a9347 0x269e066841c934b) (w 0x22a4d4c0610209 0xc1c36749ab8296 0x26b601880c88d9f 0x15d41e6850b0769)) (q (w 0x70c15a49af8ae6 0xf841ee84e49363 0x26ce1fe841089cb 0x26d62c2840b0991) (w 0x26de14f862903c5 0x15ca4dcc3890855 0xd8a4ddc4f50a8a 0x26fe18289bd865e)))) (q (q (q (w 0x26ba1b8c3710701 0x1c409443819336 0x116622c82dc9337 0x1e024d7c28b1235) (w 0x1aac30549c18336 0xc94326807c8c17 0x10c2192c25704c6 0xf6c258464d8712)) (q (w 0x2041a646ab87be 0x1b0c30f434d8106 0x15c230fc07d0c0a 0x223448449c38a8a) (w 0x1cf2446c32f060e 0x26f24e2c30305de 0x212a446c307111a 0x66c39549bd8336))) (q (q (w 0x150c2e149c78e22 0x272e10482da9393 0x11415949cd8612 0x273e04582b38086) (w 0x8b24e8c0330191 0xa721e7c3cd079e 0x115c2e248b99172 0x275607282b693a7)) (q (w 0x8a24ebc16f139d 0x94404542d785ae 0x276e10382da93b3 0x9ae13e826b0115) (w 0x131a2fcc6d50bf1 0x28445f49dd8b0e 0x192e36a864a917f 0x1f22f0c5e10001))))))) (q (q (q (q (q (q (w 0x35420e460b8c16 0xe2426f49df87fa 0x278e19a836493c3 0x14ec4f2c4b509a5) (w 0x27a61fa808a93cf 0x15624c0c24b1301 0xdcc1c5455987c2 0x12561ef84948717)) (q (w 0x155a24cc3df0931 0xf842aa455787c2 0x15461f085508aab 0x74224bc3df092d) (w 0x1140e641d1808a 0x154e1f08552839b 0x39a0e7c045039d 0x10c07540e78086))) (q (q (w 0x3a602180e881d7 0x18a1fdc3db07f5 0xf7c48740638082 0x198e1f08662921f) (w 0xe121f2c3d307c9 0xfc1c34385807e 0x13e01c804e870f 0x12221bdc36906f5)) (q (w 0xf642a0448987ae 0xdf61b4837c8a83 0x14fa1e9c3d307cd 0xf40de43e787b2) (w 0x14fe14988f4837b 0x23221b9c37311fd 0x140c4bd48f5888a 0x25ee194898c91ff)))) (q (q (q (w 0x277a29ec5950a79 0xe4028498d8872 0x21d6276887480a3 0x23f21e0c8c50781) (w 0xdbc4a848c587c2 0x251e01d894691fb 0x275a1c0c98f0701 0x98419249518306)) (q (w 0x17ae2f58000864b 0x92000c5e90001 0x182403e40258be2 0x17c6302807c8bd3) (w 0x61a03ec60d00f9 0x1ae42c541878c42 0x182635e858a8c0b 0x61a2c5c6bb0b15))) (q (q (w 0x1acc35041878daa 0x188635986b08c1b 0x19fa012c6b30049 0x1b2c302467f8d1e) (w 0x18c632a86308c0b 0x196a315c6550c55 0x1b0c2f846558d86 0x180636286008be3)) (q (w 0x178232dc6c50d4d 0x1b1433245e18d8a 0x197e35f865e8ccb 0x2311c6bf0c45) (w 0x1a1c03e40018d0e 0x186e328861a80fb 0x522f5c6510bd5 0x202c00a46518eba))))) (q (q (q (q (w 0x1a3e3fd80148d0f 0x52350c7ff0029 0x1e4400a46a78fe6 0x1ace3ec80148d63) (w 0x5235cc7ad0029 0x201c00a46bb8e3e 0x1afe3fb80148d7b 0xed200ac8030029)) (q (w 0x241da40118022 0x4e00983b48013 0xe1a1c2c36b0709 0xf541c2438786d6) (w 0xe1e1ea8386870b 0xdca1c5c3dd0715 0x1b74328437387ba 0xf763868686876b))) (q (q (w 0x1a82328c6ff0d1d 0x1bdc35346878e02 0x1a8637987ee8d1f 0x1aca353c6e30d61) (w 0x1b9c35c46b18dde 0x1ae636c86ba8d67 0x1afa35dc7090d79 0x1c1400a46bd8df6)) (q (w 0x1afe2cb898c802b 0x2542361c30911e5 0xc2422c435b86b6 0x4c00481a888b3) (w 0x6a611682290a56 0xaaa362c0110d41 0xa2c15646cb8516 0x1cd40cd87468dab)))) (q (q (q (w 0x230416c808a8de7 0x1da428c876c85b3 0x1d7625c85f88e3f 0xb623c8c4b70bf1) (w 0xb66182826904f2 0xb6a3d6c055014d 0xcf416f47d9867e 0xa442f147ef821a)) (q (w 0x4444bd4291851e 0x1741fb80a68fe7 0x1fee19f82e28fef 0xa743ffc85f0c85) (w 0x29a401c28b0daa 0x202e13c880787ea 0xc141ae89950d2d 0x99c4e748f38652))) (q (q (w 0x152c287495184ea 0x2636184888a92f7 0x1fd440986f90bc9 0xc240388228932b) (w 0x51405680ea939f 0x277e2c882aa93af 0x24ba4f5c081050d 0x6c44a3492f8332)) (q (w 0xc3c24285c493db 0x27b24f7c93b0d7e 0x4c36249ed836a 0x27c61c4839c8d8b) (w 0x1df24f9c4451075 0x13e427049f5888a 0x20cc47a884093ef 0x27ee05c829c93f3)))))) (q (q (q (q (q (w 0x4c00880090d61 0x4400486a693fb 0x11143ef49ff8026 0x280e22288329403) (w 0x19612d80650425 0x57e026815f01ed 0x1042502c7ff053d 0xaa224fc6bf093e)) (q (w 0x138c21781af019a 0xaa627c8389088a 0x12427181af03c9 0x111427c83890742) (w 0x185433b849e940f 0x10f431a863d0cf6 0xe1a24fc0d507fa 0x134504c5e90cbe))) (q (q (w 0x3cc18e831b036e 0x185449d82af083e 0x18d431e886f0cf6 0x3542cb82930592) (w 0x2d423784109417 0x125c2154a0d887a 0x19ec30840e581ca 0x28464328a0c941f)) (q (w 0x1114509c4f90b35 0x2400886b2942b 0x3a2359c7af0026 0x3340794a178152) (w 0x286e0cc84c69433 0x12ca4ffc79513fd 0x177c3364a1d8896 0x13b426343d387a6)))) (q (q (q (w 0x183431d466d896a 0xe1414f84d1143f 0x10ba510c65f0522 0x18a40f440e581ca) (w 0xec01c80f28c53 0x27060ca89c09447 0x27f2512c3fd1419 0x33415e49fd8fb6)) (q (w 0x289441b4a27835e 0x12d43e74a259082 0x1a5a514c4c709f2 0x28ae1b383610666) (w 0x19dc14f85891249 0x132434d86990c7e 0x1b1600486c4945b 0x28be04480810511))) (q (q (w 0x28c60f181af09c1 0x11861ff84610821 0x144e28984b7098d 0xad20dec6230379) (w 0x3c0744623835e 0x28d627c88529467 0x2400980110769 0xddc33247618ec2)) (q (w 0x17e251bc513099a 0x58a51cc36d06de 0x2e44ac41638c3e 0xffc22a84108c3f) (w 0xdb41b4841288ab 0x179c341847a92b3 0x10441dc841288f7 0xa643ae837c8bcf))))) (q (q (q (q (w 0xe9c2ef85eb0cae 0x1a0e32c837c8bbf 0x115420885e708f5 0x6460c884c688f7) (w 0xc8619183210c0d 0x27ea191c30f0b85 0x33415b475d851a 0x28f60d784d29477)) (q (w 0x55e026815701ed 0x1b1212dc25b03d1 0x4435d46c5901e 0x203e41080130012) (w 0x144c51b851b0cc9 0xc7618e82ac946f 0x28fe025819d03d1 0xab2520c38509a9))) (q (q (w 0x65a4f6c2ab13da 0x14e4268404b8096 0x14e621f84ac832f 0x290e51189591131) (w 0xada0c8c4b90321 0x34c07a4a45866a 0x1fd444c40f582aa 0xbbc3c741558df2)) (q (w 0x123429c4a4785d2 0x199c25c85e28a73 0x188e31181e28bc7 0xc72524c5430b81) (w 0x18e218ec29301a6 0x1c440546398526 0x292e25b8a1a9017 0x20ca445c2791115)))) (q (q (q (w 0x204c0aa4a4d8712 0x293e21e894e82ab 0xd82528c4f90f3d 0xcd41b04a53934a) (w 0x295e13c836694ab 0x39412783b30aa9 0x3961c484df09c6 0x22c252cc4391365)) (q (w 0xc2c3a248b18872 0x19fc3234a5b8efe 0x42430d83a68cff 0x142616982d50a12) (w 0x73252ec3f31439 0x137e27184df049e 0xd8a52fc5251435 0x1e32530c27b0616))) (q (q (w 0xaaa531c4c70336 0x6dc26985370646 0x170a191c2c90b2a 0x22042584a658a9a) (w 0x1782533c549091a 0x24d214ac295052e 0xa5e0cc825d0a3a 0x27a22f0c5171495)) (q (w 0x27a625684b3091e 0xb24525c5050edd 0x34c307838494d3 0x1354078815701aa) (w 0x19e434e85f70a7a 0x14f60db85950ce2 0x159449a819b0f45 0x1a8c34684a50ac2)))))))) (q (q (q (q (q (q (q (w 0x10b41c1848509aa 0x6dc2ca84b5085e 0x29642c4883b1142 0x16540db853d141a) (w 0x13e442b8853096a 0x1c1c282876f09fe 0x29a421e84e9103e 0x21140ad846f0b32)) (q (w 0x283229ec84d016a 0x1a7443284d30af6 0x14dc07886110c26 0xad446380cd035e) (w 0x1fa442d8335056e 0x10f405a85dd0ba2 0x13e442984b502b6 0x1ef442684ff10ae))) (q (q (w 0x14f627488450a7a 0x1dbc2b0c2cf0f45 0x14f629e85050acb 0xd6a307c19b1459) (w 0xd6e515835f0c3a 0xbfc3e987870652 0xa7c151828d05ca 0xd6a346c8210e12)) (q (w 0x216a1adc329060a 0x22042c6824f118e 0x9542af836509a6 0x1c2415a81af136e) (w 0x121425846a39042 0x14ec2c685a90b7a 0x269442d888107ea 0x1a8c18783350662)))) (q (q (q (w 0x1e1c1ad87d3051a 0x1b4c43484c70a3a 0x1a3431a863b0d3a 0x66c25a88210e12) (w 0x24a2198c44b0f46 0x194c0f18357035e 0x245431d88610be6 0x1fa40ac826105ee)) (q (w 0x2d43d1819b0662 0xa2c4db43318ac2 0x25143d1435b8336 0x1a362b086a50c7e) (w 0xd6c4a2855f10d9 0x1a3426987a30336 0xcc43de8595036e 0x2d427484b50ac2))) (q (q (w 0xcc627f88570a7a 0x16141adc8d7053d 0xb3c0cd860f0b0e 0x21341988a348a7b) (w 0x1104246842a8663 0xcc61988a4a8abf 0x82a137c28304dd 0x19fc35f420b8316)) (q (w 0x43c16e45619276 0x183c4ed86ba8c1f 0x7400f835a8cff 0xd6e0d0829e803f) (w 0x219414f80231249 0x7c07b861310be 0x91c105401f816e 0x93412785c2816f))))) (q (q (q (q (w 0x1a3652387c08417 0x1a8e0b082cd12bd 0xb0c4a7888f0539 0x322450c28b0172) (w 0x24a6082810302e2 0x257e17c82e90f19 0x452450c43d1141 0x28b617182db060e)) (q (w 0x3c251ac15b01e1 0x18d2523c41d141e 0x19cc0784a4b8bf2 0x29a60ac84110ce7) (w 0x28a229ec0b90a79 0x2e44014a2989d2 0x191e33b864694d7 0x251248cc8691231))) (q (q (w 0x19f2536c0b9093e 0x1044537c41b10ca 0x19040794a7187fa 0x9fc1b34641855e) (w 0x22dc1af4a7382ee 0x29cc52989a502ce 0x31400280ca916f 0x32e2828756818b)) (q (w 0x21fa529c3370aa5 0x127c4fd487f8516 0x234a53ac28b0172 0x66c3364a7789fe) (w 0x15bc12285588cdb 0x169c44c4a798aea 0x79c02481048b4f 0x29ee066810483cf)))) (q (q (q (w 0x169a53ec3fd0835 0x114438c45a58b4a 0x29fe22287c88b4f 0x17c62f885ff00d5) (w 0x7a22ffc4450715 0x226c36a4a81832a 0x2a0e34b835e9137 0x2a1652a833502ce)) (q (w 0xa8420a84c30b6d 0x17e431f86710d8e 0x5f408244c38c12 0xb2453643938726) (w 0x2a1e28c87cc94db 0x253a4f3c4eb13cd 0x78a544c3fd0172 0x1f52545c4f10336))) (q (q (w 0x14dc51e4a8d8b96 0x231c547c2b5147b 0x1a4434e8a8d066a 0x12d42c9819b098e) (w 0x1f443e787570a32 0x1f4c27f84f90a0a 0x1f043e6859b09d2 0x2a4e2e587d29523)) (q (w 0x1f4254ac4ff0b35 0x1f42549ca951526 0x175c3e84a978b96 0xcd447587cb152a) (w 0x2a443e48a930faa 0x166a548c7d30f82 0x17643e84a938a0a 0x166c27f8a910fa6)))))) (q (q (q (q (q (w 0x1f3c2c9841c9523 0x231c2e28545090a 0xcd415b867b019a 0x2a243ea87c10ce2) (w 0x1f2c1fe85cd0bb6 0x1f4c222844b0f92 0xada54cca91086a 0xcd454dc5c5084a)) (q (w 0x2a7e22087ca953b 0x169e5488a990b4d 0x1f2a54cc4fb1215 0x2a443e9844b0bae) (w 0x2a0a2d3c5a70fa2 0x2a0e0bb8167134a 0x231a548c13f056d 0x169c3e34aa18ada))) (q (q (w 0x14640cd89008b4f 0x27764ee829a9547 0x2574313885f0d26 0x1e32552c5190336) (w 0x2a1c3e845a78b4e 0x1c62543c7d30a02 0x234c38c4aa791c2 0x1a7c3498a629553)) (q (w 0x6dc29d84b509a6 0x1f443e687cf0a32 0x2aa427484ff09f2 0x169c3d387d30b22) (w 0xc92531caa70eae 0x21bc36582af026e 0x6dc51489350d22 0xa2c0cd85190b2a)))) (q (q (q (w 0x1e343e887cf0582 0x166c3e684ff09f2 0x1f4c37487c314c6 0x1c6422885a70f4e) (w 0x10c2192caa70eae 0xaba218c48d0882 0x115c1c04295852a 0x26c04e8a5d0962)) (q (w 0xe6c1d1802b00c6 0x25a2015c44b07e6 0xe0c21746e989e6 0x1a7415784d5019a) (w 0x2e44a2863510de 0xb243e687c7096a 0xa2c0db8595064a 0x1f1a38cc5a70f4e))) (q (q (w 0x190c21d88651512 0x35401582af0f96 0x13fc38c87c90716 0x74c07687d30dd6) (w 0x165426783250592 0x169c3d3828b036e 0x25144358aa28e33 0xb243e980b90f9a)) (q (w 0x1f442d387a7064a 0x1c663c687c70e32 0x1c6638c84ed0f99 0xa2c5448647055d) (w 0x1f1c3e4878d01aa 0x10d422584450f96 0x1f4c2ca81b70e32 0xc942d387a70592))))) (q (q (q (q (w 0x1e9c145878c8c8f 0x53407347198b4e 0x137c215800f0f87 0x13e422283891192) (w 0x169c0e980ed0f92 0x28a632387cf064a 0x19ec15788911311 0x2e44a2863510de)) (q (w 0x1f1c3c687cd0872 0x1c6432387cf0592 0xc9451480d50b2e 0x3ca38cc5a70f4e) (w 0x6c42f241d583aa 0x1a1424441b1836a 0x1f3c27c87188913 0x32e06585e58c8e))) (q (q (w 0xa2c05c889313f5 0x1e34323c43901aa 0x1f1c19285a70f4e 0x1104065859a8d0b) (w 0x22460bd83668e33 0x2a4a449c5cd0fa9 0x28a62f28757086a 0x219452c87190f91)) (q (w 0x2d423c80f70c26 0xd9c39e81510f8e 0x28a419287d31122 0x2246222859a8e33) (w 0x224e3e588930fa5 0x6bc52ec0cb03f1 0x293c2c4857b0556 0x1844309886f10ca)))) (q (q (q (w 0x26c39e80b501ee 0x54444988dd14e6 0x1bac1af8367061e 0x169c3d387d30f8a) (w 0x28a42f28757064a 0x18463e387190f96 0x23741b0890f0b89 0x2a3438cc27f04da)) (q (w 0xa043e886eb0f8a 0x1f4c2f287570c22 0x224e282894a8c23 0x29fa514c5e50eae) (w 0x166c3c687c70c8e 0x1f2c2eb87d10a02 0x1f4c30882e51452 0x1d5c19285a70f4e))) (q (q (w 0x176c3e546118bca 0x1f463e986110f82 0x18443e0895f0d09 0x52c4ec46858fa6) (w 0x17142e0842d0692 0x11042e787d5091a 0x1f043e886850f92 0x1f4c3e286eb0c22)) (q (w 0x27bc53f43498b4e 0x21bc33d80cb0b36 0xa2c19289fb0c6a 0x1e343e385a70f4e) (w 0x27143c646118faa 0x1c641af88dd14e6 0x1844172895f0f82 0x1f4c3e286eb0faa))))))) (q (q (q (q (q (q (w 0x22a2308c5e50eae 0xd9c0b3808b049a 0x1ddc539827306be 0x1bac3c68301138a) (w 0xb941a480490f8a 0x17943ab895f0f82 0x93452e46858fa6 0x59c185808b06be)) (q (w 0x1d5c3e286eb02ee 0x1bae1a480490bca 0x1f340c789010f9d 0x7c427484fb150e) (w 0x7c62f2875703f2 0x166c3e2c5cd153d 0xabc06a87c90196 0x21bc43481f1035e))) (q (q (w 0x2cc14e86350c76 0x12419286eb0e7a 0x18442c887d30692 0x169c3d3828b0d0a) (w 0x3543e287c88197 0x244c31a886f055e 0x1f4c2cd81fb031e 0x1242f28757064a)) (q (w 0xa2c30885910692 0x2a5a375c5a70f4e 0x18442f287570a02 0x6bc37547c58fa6) (w 0x17943ab87c503f2 0x7c2375c3490092 0x21bc43486cb035e 0x2cc14e86350c76)))) (q (q (q (w 0xd94185830f0e7a 0x1bac3bb80cb06ce 0x16441a48049064a 0x1e9c14586850c22) (w 0xa0454b40cb8b4e 0x17943ab87d30196 0x1f02065c78d0c22 0x18443e980cb0b9e)) (q (w 0x32c161878c8197 0x32e2d387a7064a 0xa14484856d1331 0xc962bf85b683e3) (w 0x15142e0814f0b85 0x274c52985c08693 0x2a44331457f88ae 0x169e19a836106be))) (q (q (w 0x241a2f2c17306cd 0x22a308c9bb0692 0x1332342c17702ce 0x8cc26946eb8336) (w 0xcdc2e14233846e 0x37c15d42378a9e 0x1cf629d84d28577 0x13122f1c4b70bc5)) (q (w 0xcd41af47578b0a 0x7560ea82ae8eef 0x926124824d0319 0x16da3e2c13d1219) (w 0x217c364829b0b06 0xc0c17b87e88d93 0x2f405987248f93 0x3c13a81aa8fa3))))) (q (q (q (q (w 0x22540fb81f9000a 0x11c15c84270722 0x52c045859b0723 0x94427280470572) (w 0x71c48582b509c2 0x2740fb442789f6 0x26b408348a983e6 0x16c0fc8451117e)) (q (w 0x22c454842701b6 0xad402382510296 0x139448584e10572 0x215a213c4fb038e) (w 0x1fa2272c5db0bba 0x172c421490192da 0x211c485c845120f 0x25b623c8a58921b))) (q (q (w 0x266616582c10f51 0x26643ac82bf0ea9 0xb2c167871a935b 0x1d64166871093b3) (w 0x122c2e249d993b2 0x294e0a280e89453 0x226408485ab05a9 0x7ea084c60b0c32)) (q (w 0x182e28282d580be 0xada30cc2c70f15 0xb0c38d40e381c6 0x10dc3934a5d8f1e) (w 0x20ca531c7250e52 0x209253fc43d0872 0x298c53f88270876 0x12d427584d294c7)))) (q (q (q (w 0x15662858558950f 0x2a362ba8573049e 0x2a5e3dd82c30f41 0xd9454fc1430b89) (w 0x1702553c08b11ba 0x22a1efc3e107be 0xb3430c40e381c6 0x186452e87a88c33)) (q (w 0x1fac16687a48c33 0x38e4d280e294bb 0x2aa63ca82c30f5d 0x26940458a9106c9) (w 0x2ab602281c31557 0x2abe3ef82cd0f31 0x2ac63d182cd0fd1 0x279a559c5cd0f7d))) (q (q (w 0xb1c38b4ab58b1a 0x2ade2e68730858f 0x74255cc5110ae9 0xe5c2b941d191b6) (w 0x12d427584c6872f 0x269a55ec5191577 0x269e2e282b7090a 0x15242e14abf866a)) (q (w 0x1a12561c3371583 0xcd415a83650386 0x32c2d185b6958b 0xae45468856958f) (w 0x129406685d107c6 0x19d433d868b11f6 0x56c2378a0d0ce2 0x166c21a84270e9a)))))) (q (q (q (q (q (w 0x216c24383fd0b1e 0x3441bc85de8d17 0x12dc49284610bce 0x19ec2fc867711f6) (w 0xa3415086350c7a 0xb9418380cb0b52 0x121c3de868b116e 0xb0c05c858f07fa)) (q (w 0x20144178845109a 0x20ec383881f1042 0x2ac43d1870910b6 0x166c222844b086a) (w 0x284433e4a0d8a0a 0x2b26194835e9423 0x3a418280050355 0xd941af8189027e))) (q (q (w 0x2b2e19482b5056e 0x1f72566c3f70ae9 0x7e2567c797059a 0x1ed2568c041008a) (w 0x1e82569c79b0586 0x94c3424ad58bae 0xb0c3df425386ba 0x146441f4ad78f4a)) (q (w 0xc1c342835c95b3 0x2b761e5837095b7 0xe2c1cf8575006a 0x184402f83f70c16) (w 0x2b7e5618281154e 0x176c2eb871b0e5e 0x111455b87330e62 0x1c8c36c85050b36)))) (q (q (q (w 0x166c2228ade8e47 0x225c15b4ab78a0a 0x2b7e4c9808b112f 0xa0c1378993112d) (w 0x14144b7859a912f 0xe460e3839092df 0x1ca2570c3891531 0x1c8e28287231296)) (q (w 0x9fc04581450359 0xadc15a81c315b6 0x2b4a0d6c329060e 0x2b6e39185051296) (w 0x2b2c15a860b1559 0x14142cd84450652 0x67c52d88b68c17 0x18d423c82a10e8a))) (q (q (w 0xbbc14685f90986 0x210425a860b0196 0x163c3f0828112de 0x243416680b907fa) (w 0x1bec40a8833108a 0x111441f879b104e 0x141456d859b0896 0x1e1a305c5b90e46)) (q (w 0x283445b819f0616 0x20ec42682810d16 0x1c244108857105e 0x16e42e885cd0f46) (w 0x1a2e282859b088a 0x70c54683f71555 0x25bc282898f15a2 0x23fc4d248158502))))) (q (q (q (q (w 0x2b444c78815056a 0x2ac240ac5050502 0x2b452948ff8b9a 0x1c8c34588fe815b) (w 0xbc43b9468b8c16 0x141444842f185de 0x182c2e687a291ff 0xb0c2e687bc931f)) (q (w 0x1c8c305868b131e 0x23ec508874c8c17 0x20ec06681ad090e 0xca415b87091042) (w 0x15dc558849b14fe 0x16a406588ff0b02 0x1a2e391860b0b3a 0x263e305859d0f79))) (q (q (w 0x1a2c506c8931089 0x1c8c161898f105e 0x16743d1860b0b3a 0x175c3d1460b8c16) (w 0xb0c2eb87bc8d17 0xa04345ca970d16 0x2b4455b868a931f 0x186456d8aa9131e)) (q (w 0x1c8c3058ad70a0a 0x2adc2ed878e8d17 0x1e944a5879b15aa 0x141437187950f46) (w 0xfdc1cf47958c16 0xeac1d983710aa6 0x3a424a805f000a 0x71c0a6808b0716)))) (q (q (q (w 0xad415b85c30416 0x14142e283df0566 0x11b42d186c0931f 0x15d42888ab10d1a) (w 0x2e41fe889707ee 0x240455780cb0116 0xd1c1a28acf0dde 0xf7c4c78335067e)) (q (w 0x1e54166868b0a0a 0x111421a849b0e46 0x20542eb8858912f 0x225c52e881590b6) (w 0x166c34587230c16 0x224c42348978a0a 0xcd4222898e9423 0x28444a587e10b36))) (q (q (w 0x14143ca82cd112e 0x182e345860b0e46 0x1a2e0e183450569 0x1c8e02180450571) (w 0xa823cac3070195 0x2aea44bc301033e 0x24e628e819f1272 0xff423c80b50d81)) (q (w 0xd7c19b8684931f 0x17643f04a1186ce 0xcfc2e14a538bae 0x21c643884d094bb) (w 0x2a3639882c30f79 0xb1e30c82c70e35 0x186615c814b0569 0x1eda0dfc00f037d))))))))) (q (q (q (q (q (q (q (q (w 0x2a5e3b4879d0582 0x2aa616182cf0ea9 0x2aa43c582c90ea5 0xd8413686849557) (w 0x147455d426d86be 0x11140724aad833e 0x26944ea808a81cb 0x2256391889493ab)) (q (w 0xb52557c3290569 0x514516427f84fe 0x47c08a414585c6 0x87416e80a707a2) (w 0xd4014821b042a 0x120a037c06f000a 0xfd425884ab02f2 0xbe442d421b8aa6))) (q (q (w 0x120e448883c843b 0x1fac255c5db10b5 0x120a40ac8151563 0x182c2828ab794ea) (w 0x87440a87bf01da 0x3543394acb8fd6 0x120c21e80b91512 0x3b4305850510b6)) (q (w 0xd9a241c8150f7e 0xc043c4867384e6 0x120c0a882e51596 0x182c2828ab710b6) (w 0x120e40a87bf01da 0x208c009801107b9 0x2ade280859a902b 0x28d230bc6170b6d)))) (q (q (q (w 0xb82565c0d50876 0x17e43484acf8412 0x2b6e31581e295a3 0xb6a571c4570931) (w 0x120c4234ae58406 0x29a623c8a688907 0x24ec573c6490c11 0x2e450282ae95d3)) (q (w 0x9840f14a058516 0xe140cb4aeb89de 0x73a0cbc661074e 0x17ac0cb4aed8316) (w 0x201a0cbc3ff0802 0x2440a480780e2 0x43c1ee48159046 0xc24099812d00ea))) (q (q (w 0xe2e023838a95df 0x17fa1b9c04706e5 0xc2c44545ff808e 0x1a364af868c9117) (w 0x2512405c1831015 0x13fc01549458582 0x2a2621e8a888057 0x191a548c3471521)) (q (w 0x340df46478586 0x111e2238904837f 0x19fa45ec7231179 0xc2c542467f8612) (w 0x2a162778aa2920b 0x2812071c00b01c5 0x1aac4f44a058586 0x6c601e81b08d57))))) (q (q (q (q (w 0x2a0a44dc2c31135 0xecc2bf49e98616 0x2a0e1ef8aa68aff 0x7524f6c2c913d9) (w 0xf5c23d41d58592 0x177e1b485de88f7 0x14c629883ad0a69 0x21fa29ac2cd0c3d)) (q (w 0xb0c53a461f8582 0x29ae1618a6a90ff 0x2a92533c3e114cd 0x2d45344a7589e2) (w 0x11ee4ac847a94d3 0x117210dc0830435 0x113c55b445d8222 0xff421b89609547))) (q (q (w 0x4c2552c46f017a 0x14ac4074aa78222 0x287c26a4af18a5a 0x12d42ca81b7128a) (w 0x2bd6324869a95e7 0xb72579c4ed15e5 0x9544984af78612 0x14441ba8575074a)) (q (w 0x17cc434866d0992 0x24c627684b50336 0x17124bec1a312f9 0x110c2564af9861e) (w 0x2744d54afb891a 0x1041b383610486 0x2bf608882dc9357 0xd9a57fc2030451)))) (q (q (q (w 0x21ec2db4b0184f6 0x67c43dc5a312ee 0xd9a581c3010a4a 0xb741968b059212) (w 0x1ebc3db8b030f4e 0xd9a583c45f0dce 0x219449f4b098502 0x173456187be927f)) (q (w 0x1ebc342817b0f6a 0xd9a585c7bd0dce 0x113c2cd4b0d850a 0x242419c8ab2961f) (w 0x2c3c1b383610f6a 0x1dd2559c6e70f5e 0x242413d8147160e 0x1b9c3d7836706c2))) (q (q (w 0x13fc55987170172 0x2ace3d887bd1616 0xd9c1b0828511b9 0x1f603e86ac960f) (w 0x8c2356cab30f15 0x59c4844ab380ea 0xd82583ca11160e 0x2c14356812d028e)) (q (w 0x1ed2582c6e70f5e 0x12bc585c7bd0b9a 0x4bc0168079078e 0x24241b08147029e) (w 0x2c1c3df8b050d5a 0x225a016c7af0dce 0xb41b34079851a 0xf1e2368b02805b)))))) (q (q (q (q (q (w 0xb65808b0d0059 0x1ebc0b3890906bd 0x15c2356c02d0dce 0x2c2a580c573078a) (w 0x1ab446e87bf02f6 0x1ebc01681770dce 0x1ab619582de805b 0x23a23d7c32f05b5)) (q (w 0x277a474c3090222 0x146426649df863e 0x2c1e16c834a960b 0x2bd61458af51235) (w 0x1da43b684eb0ed5 0x13b427888509617 0x2124277884a961b 0x2c1a585cb0b161a))) (q (q (w 0x14b40d44b078486 0x51c04541a9845a 0x68c4e782e10492 0x273e103800d0612) (w 0x92412882270a1d 0xb840a386c30696 0x1c400988c111de 0x34474830900ee)) (q (w 0xa2c49d4227840e 0x6a2588c7a90493 0x34474826b139e 0xb6c1708147044e) (w 0x214a0a3c2070612 0x1dbc3de884d126a 0xe7427c838a939f 0x13841c54b13874a)))) (q (q (q (w 0x12d45684b15871e 0x215c13089ce962f 0x2bd454249cf8fd2 0x2bd63c787e30f52) (w 0x172c3b84b198fca 0x1db44de87a09637 0x25fc13a88e4937b 0x7044be48e5801a)) (q (w 0xc2411389da8383 0x78c0d7818c844f 0x245c44f89ae92fb 0x27c622289f0963b) (w 0x225258fc2450aa9 0xeb41b883a508a2 0x1c0078b07163e 0x81c18482db001a))) (q (q (w 0x1cc45368844963f 0x2c863de876f1296 0x10dc209888f1289 0x2c4c42280af06ea) (w 0x2c84228887901fe 0x1f642df87bd13ae 0xff416d82e1163e 0x204050809d014a)) (q (w 0x9141c482891076 0x62427c84e109c6 0x2134417822d05b2 0x68c3b787a3001a) (w 0xc241138207045e 0x1ef41878b1c81ff 0x216a43cc7d905b6 0x21e643c89d78ba6))))) (q (q (q (q (w 0x1dbc16c87e90596 0x95442687a30346 0x89c117818f045a 0x214c00682070612) (w 0x276a07fc85701fe 0x1b2c3de4b23861e 0x15e40c681af0396 0x1a4c33684c710a6)) (q (w 0x66c312862710de 0x66c1658b2312fa 0xaaa4bec4f1040e 0x107a591c5870af2) (w 0x1e8a20fc3fd01aa 0x213442b830912fa 0x4ba4bec7e904aa 0x4341704b25879a))) (q (q (w 0x8844be876f11ca 0x89c07f851105b2 0x25f6184800d040e 0x21124e7c9f7139d) (w 0x2ca63f48b2789ca 0x273a595c3410d55 0x1dbc3d187e90596 0xae407c8806965b)) (q (w 0x2cac4628b2d0d86 0x4cc0638b29089e 0x1c07f8511001e 0x6240c7897f001a) (w 0xb6c113897d0452 0x215a07cc309040e 0x273a403c7e913ae 0x4c28588070fb2)))) (q (q (q (w 0x63c28880f9079e 0x1e8c3f482cb0312 0x25f44bf876f0452 0x81c47480ff044e) (w 0x27c441d40f98612 0x26c422873114da 0x23bc0b483c502e2 0x142c462854f0026)) (q (w 0x20bc28887bd165a 0x25fc3b78add109a 0x8a43d18189031e 0x23a407f822712fa) (w 0x3e416d800d000e 0x27da07cc309040e 0x3e4403c7d9118a 0x89c4be82290312))) (q (q (w 0x3e607f82070612 0xb2c07c887910a5 0x215c42687e904c2 0x1e8c0c7897f0ede) (w 0xc24113897d0452 0x10e420f40f9840e 0x23d4271883b0706 0x21a4336885309f2)) (q (w 0x251431a863b0cf6 0x1ef439880e70172 0x1ef42c885110bca 0x1ebc367885b155e) (w 0x1dbc0c487a301f2 0x21344be897f0452 0x89c00780ff105e 0x39e0a38309040e))))))) (q (q (q (q (q (q (w 0x1f9c07cc5cf10b1 0x17642e587ea81ff 0x1e3c162878a883f 0x17643c745e59332) (w 0x89c184822d05b2 0x21e60738207001a 0x2bc099847f14a5 0x231634d863f128a)) (q (w 0xdd41e8847f1201 0x1ea405288c5160a 0x22fc12185d90512 0xb6427881a305b6) (w 0x63c0068227045a 0x51c184820701ce 0x25ec58343d190f2 0x34474801313b6))) (q (q (w 0x81c1138309045a 0x210c23f8a1c90f3 0x22fc47780a509ca 0xf443f380ff05b6) (w 0x51c51780e710f2 0xc24116800d05b2 0xf460d18207044e 0x231610387d901fd)) (q (w 0x231247ac58f0f31 0x51c1e887d9083e 0x89c073822d05b2 0xf46184800d040e) (w 0x94452981691439 0x23a400983cf01ce 0x276c1038309001a 0x13842858013078a)))) (q (q (q (w 0x23a41e8822109f2 0x18dc07842218612 0x1a1419589da8c6f 0xd9a462c309001a) (w 0x34103830905b2 0x201c11648c5918a 0x72c0e082270352 0x201e18488e9040e)) (q (w 0x2c7a480c3711625 0xa241c4809d014a 0x27dc27c824509c6 0x1fbc0e5880704d6) (w 0xc2400682070fb2 0x1db20e5c8c50382 0x51c0e088078bb2 0x23140e080e70eb2))) (q (q (w 0x624462822092f7 0x112c27c83a48443 0x4cc1e6848112fb 0x2bc050809d014a) (w 0x6bc12089b70512 0x8a4117818d15ba 0xa2c0e089ad0442 0x1f9c27881cb0f52)) (q (w 0x23143f1897b028e 0x1c4748207044e 0x88411449998612 0x1f8c3f3899904aa) (w 0x23141848207044e 0x8ba4ccc14712f6 0x89c103830907a2 0x200c06c883887a3))))) (q (q (q (q (w 0x103c0da85391132 0x5a40468579096e 0x23bc26384cd1646 0x11d4232830f0682) (w 0xb6c437886908be 0x187c31a863b0bde 0x200441687bb10b2 0x173c421881b0e06)) (q (w 0x14e617c84e50bb2 0x13c4272894b1085 0xf44288853909d2 0x26b44bd81471332) (w 0x39c46281cb0382 0x26b61848207001a 0x26b44e7c5d91095 0x26660a380e71332))) (q (q (w 0x66c4de85d90fc5 0x39c4bd81471332 0x1e744bdc8c50382 0x2041a589da9333) (w 0xc240e588c50106 0x6341208288935b 0xc244d682210452 0x23140e08227040e)) (q (w 0xde458242899332 0x17024d6c4f1033a 0x25f41cf849509ba 0x2b742678a5113e2) (w 0x25ec052809d000e 0x884114818d0686 0x23bc113899911d2 0xa24103830905b6)))) (q (q (q (w 0x66c3cf4221801a 0x176407342899092 0x239429589bd09bb 0x89c00982e1021a) (w 0x25f618488e9040e 0x3e24ebc2cb0f41 0x25ec58585390fb2 0x39c42585110f42)) (q (w 0x23943b689d712fa 0x89c10382e1021a 0x4c29584dd0612 0x1f9a07cc00d11d2) (w 0x23a4009852b118a 0x172c3d244dd81f2 0x28762e5885492fb 0x2bd2517c17706cd))) (q (q (w 0x1f9420f87d90bca 0x81c462878f12f6 0xc244ed830f01ce 0x2c6a462c4dd01f2) (w 0x137446287590f5e 0x43447280e701f2 0xc24113820705c2 0x1376403875881f3)) (q (w 0x9ac16c88e501ce 0x43411380f9045a 0x81c184800d05c2 0x4340e58878918b) (w 0x3e4103830905c2 0x21e644f89168397 0x1eec4258b1d0f41 0x2c62583c85115eb)))))) (q (q (q (q (q (w 0x1f642f28b070bb2 0x90c46281cb0aae 0x63c12a82d904d6 0x3e4117822d0a1e) (w 0x276c170830f021a 0x23a410382270026 0x3e60738309001a 0xc3c2ec85e51631)) (q (w 0x72e18480e713b6 0x63c2f28147160d 0x51e12a830f0396 0x1eec4eb89bd1269) (w 0x14b442587e710a2 0x9540a3822f0a22 0x3e41848207044e 0x1e820a3c1cb03a6))) (q (q (w 0x212c3f385e50a72 0x1444296818f1616 0x81c113822d0452 0x3e40738309001a) (w 0x276a0e5c1cb03a6 0x51e18481cb028e 0x201a0e5c30913b5 0x25fc11687590a5a)) (q (w 0x173c3b842e1840e 0x1d6426e827d11de 0x39c07c814705c2 0x340e58309044e) (w 0x8bc0868b2489bb 0x22fc26e81a311ca 0x89c0a381cb05c2 0x39c184800d040e)))) (q (q (q (w 0x624129414781f2 0x89c00682d90452 0x31a0d1c2070612 0x5dc053813300ba) (w 0xf142a881a31182 0x1ebc11683cf0a5a 0x89c007814705b2 0xc240068007040e)) (q (w 0x3fa0a3c0f9075a 0xca40d140ff883e 0xeb4073855101fe 0x81c0a387d901f2) (w 0x14b411640e78612 0x176c42141a384d6 0x20a405c872a8397 0x94e09b80f0845f))) (q (q (w 0x51c3f781a301cd 0x34103822701f2 0x51e4cc80e78612 0xf4429682210f41) (w 0x39c4bd80f9028e 0x39c0e0897b0ea6 0xa2c15f829a81cf 0x29cc460826c81f3)) (q (w 0x67c47c4147860e 0x23e433641c1955a 0x21ac48142078336 0x2672110c19b0cda) (w 0x65410842278582 0x13fc2b942e184b2 0xec41d4853287a3 0xec61ba839e8753))))) (q (q (q (q (w 0x26ba1efc3df1045 0x9ec1e8441f8582 0xf6c1f085cf0fb6 0xb040f243d187be) (w 0xf4457844dd8336 0x24d21d7c81d075e 0xebc1d443d18582 0xebe14989de8753)) (q (w 0x17a229cc1a51565 0xa8a2a8c04f0bfa 0x13fc2b74557832a 0xea440e83db07c2) (w 0xea42e588208753 0x16408343a987be 0x6dc4f343db8186 0xf861b8896a87bf))) (q (q (w 0x19822f4c0d514d5 0x14140f945eb8bd6 0x1f6e3498aac8bfb 0x20ba3f7c50110a1) (w 0x2a5442b481d8172 0x2114220883a9043 0x13e4220859a9047 0x14742788a1a917f)) (q (w 0x239627884c6918b 0xa7a462c5791189 0x2e40cd8a4f111e 0x20ec41288351066) (w 0x15ec2be8445129a 0x163c279859b059e 0x32c06688d891d3 0x19dc527884292d7)))) (q (q (q (w 0x26f414f863d117e 0x215c41c882d0172 0x74c2bd857d11d2 0x2a52474c58f059e) (w 0x20dc428897b888a 0x23a62c7858d11d2 0x13e4072497f8ba2 0x211445f883a81cb)) (q (w 0x1464436829e9333 0x15e42be819b09e2 0x20d445f883e90db 0x163c4bf899910da) (w 0x25fe05c88e9059e 0x156c2dc849b01c9 0x1ec42c7882511d2 0x209a072c59112fe))) (q (q (w 0x25fc41280e5117e 0x21b442940e58b1e 0x20ac42480b9059e 0x3962c688e901ca) (w 0x17c0d5827503f1 0x14128808b1152 0x22544fb82b50c32 0x13ec0e381bf008e)) (q (w 0x6fe1d487651532 0x225604f80a503f1 0x3943b385cd0edd 0x163c07281bf15c2) (w 0x22fc0df48a981da 0x22a4076858f01ca 0x6fc2e88840837f 0x1fbc2cd48a98b1a)))))))) (q (q (q (q (q (q (q (w 0x3940df876b1152 0x6fc3b588930b1a 0x166a454c0e50b1a 0x1ee43aa88bf89f6) (w 0x3942c8858d1152 0x163c222883681cb 0x6fe2c681bf01ca 0x3942c784450f65)) (q (w 0x216a072c1bf0b22 0xbe439f41bf8cd6 0x1fa2335c7c90e9a 0xb9e065868d05ce) (w 0x23543f483010ef1 0x1ef42cb883a8d1b 0x1cec2cb87428f93 0xf3c01881328e87))) (q (q (w 0x21b21e7c0770452 0xc0442d48a98172 0x1f7a4bfc78911d3 0x1f924ccc7a90b2e) (w 0x1f924cec7a90b2a 0x5a24d7c85305f2 0xea404541698752 0x23061d488c08117)) (q (w 0x233a361c3a90d85 0xea444148cf8752 0x22061d488809107 0x24220b6c3a902d9) (w 0xea445e49098752 0x9ae1d4826a917b 0x2372446c3a91119 0xea447748dd8752)))) (q (q (q (w 0x264e1d4899291df 0x23ca4d2c3a91349 0xea400948f38752 0xb661d482d88027) (w 0x1a5a4a8c3a912a1 0xea400846978752 0x261d480088023 0x28aa137c3a904dd)) (q (w 0xea434249d78752 0x24161d489048d0b 0x18420f8c3a903e1 0xea438c46118752) (w 0x277e1d489e88e33 0x22da4f3c3a91589 0xea456f48b78752 0x27561d489d493d3))) (q (q (w 0x6b2071c3a901c5 0xea413641ad8752 0x1f161d487c484db 0x6a2508c3a91421) (w 0xea44cb41a98752 0x26ae1d489aa932f 0x39a0d1c3a90345 0xea40a340e78752)) (q (w 0xea63e1842a828f 0x10ae4d089c10ea1 0x1ed23e1c59310a5 0x1eca4e0c8330b2e) (w 0x164c3c14a2b8b26 0x1f0c41d4a738efa 0x1eec2ca88508f87 0x1eec2cb88389567))))) (q (q (q (q (w 0x1ee42cb8836958b 0x28ae2ca8a2a95bf 0x2c1e41a85931091 0x2c6642085931065) (w 0x2c6e3b585930ec9 0x2c7642885931071 0x2c7e3db85971069 0x1f92591c4950b89)) (q (w 0x2b7a592c7df0b26 0x86c4c94a2b9456 0x12344758adf8b82 0x16543de4b29808e) (w 0x6f43014b2b90a6 0x11142258b18837b 0x20ac2c988248c07 0x2cbe0c481cc965b))) (q (q (w 0x2706222844b1381 0x2cc642085950f69 0x20f2599c5d91085 0x231a59ac8550b26) (w 0x1fa43e48b378b4e 0x1c8c2d34b398e12 0x14143b84b3b918e 0x277e4ef89d6967b)) (q (w 0x261259fc20b039d 0x1f0c5a0c0b908da 0x182c58d4b43965a 0x1f7445487e2968b) (w 0x165c3d84b478fd2 0x43424a4b49904a 0xb745a5c5c50222 0xc0c0658743065e)))) (q (q (q (w 0x1f9a3a1c2e505de 0x5a43554b47968e 0x19dc5448846969b 0xa7c42c863d129a) (w 0x20c40cd80b910da 0x216c41e8771109e 0x21125a7c0e50afa 0x252a5a8c4e51666)) (q (w 0x2d565a88b5389f2 0x2d545a3cb470eb1 0x14cc4cf826a96ab 0x26ec2b783ab0766) (w 0x17041c6844b092a 0x15144b483490b36 0x2cec3a1438d89e6 0x1d0e1a782e51672))) (q (q (w 0x241443488c50f0d 0x2a944fd874d0c76 0x213441d87c9105e 0x23162be8709108a) (w 0x175c41388a9107d 0x2d0442148a9918a 0x1d0c454882d10ae 0x2d545a980ed14c6)) (q (w 0x1d9a454cb4f071a 0x1db43b78b530bae 0x22a65a7838d1152 0x216c3f585db1255) (w 0x22a427d859b01ca 0x27a41c88a98918b 0x166c38487c90723 0x1c8c1c8492b89f6)))))) (q (q (q (q (q (w 0x2b121c8c4fb0b36 0x24ac1c889990bb2 0x3b446281c5071a 0xad2462c8a909f6) (w 0x71c4b788b706b2 0xd663868965084e 0x13ec2cd844b0e85 0x261423689c08e1b)) (q (w 0xe445a480b90e1a 0x23141ac81c51256 0x22a427d859b086a 0x1d9a1acc0e501da) (w 0xb945a986c108da 0x10e405c85a70e3e 0x1dbc39188c7071a 0x27643b887650ec6))) (q (q (w 0x3b42bd85771552 0x182c1ac82cf01ca 0xd6650a80ed06b2 0x1fac386c5d910b1) (w 0x231607288a990b6 0x24c2495c4fb1121 0x13fc423863b07e6 0x23142ed89fb088a)) (q (w 0x213c41887eb037e 0x216c42a8b350ee2 0x23161ac80e50afa 0x13944228b290abd) (w 0x25be1ac87c31656 0xd644cfc5d91639 0x86c045496f92de 0x258c2e0814b04a2)))) (q (q (q (w 0x23ac2af848d008e 0x23141ac8b5112de 0x267c3e148c5968e 0x2d4422088c492df) (w 0x23161ac8b4712de 0x267e1ac897b0f85 0x2c9401585db1631 0x267c1ac80ed0716)) (q (w 0x1524045499f918a 0x17142e184931383 0x11c21749e99326 0x2a544624b298086) (w 0x2c62462c99f088a 0x2c943e185db1296 0x267e462850506b2 0x267c2228a931189))) (q (q (w 0x267e30589d8918b 0x2162462c0ed118a 0x1dc44368445152a 0x2e44278b3510b6) (w 0x2ce607283591062 0x20c459c88930905 0x128c4c2448381ca 0xb9430a843d01e2)) (q (w 0x169c31e8845019a 0x2e414f88eb056e 0x20bc0cd8335118e 0x1dbc42687c31656) (w 0x120c1ac857d0e12 0x1d0c5a144a3918a 0x3b458c8a630e87 0x2616462848306b2))))) (q (q (q (q (w 0x166c27f85d71059 0x1a1444685529673 0x10ac2e1850d0406 0xa7c19787af0de6) (w 0xc0c177863f0196 0x293c4b0867905ca 0x2ce405c843d08da 0x120c1ac857b0afa)) (q (w 0x210a3d7c4a3118a 0x1d9c05c886d152a 0x2ca43d78827107e 0x2c723d7c4a3130a) (w 0x2c6c4a680b910da 0x128c1ac8b2d160e 0xfd4533821a8947 0x23ac24688dd0b82))) (q (q (w 0xd643d784a31652 0x1d0a251c8c50906 0x10d422286030896 0x231424183590946) (w 0x166c22289848907 0x120e24185051126 0x1d443b080730455 0x1c7c29285430ada)) (q (w 0x27540c486c10a22 0x2bb4172843d08da 0x1d9c248820b039e 0x23ac2e282b50b4e) (w 0xcd446380b90b36 0x1dbc3b48723153a 0x15dc55487710ec6 0xb3c5a288c50af6)))) (q (q (q (w 0x3b407283590906 0x39607684830c16 0x6262a284f50add 0x1ba2115c43f1371) (w 0x2434343598712 0x231a21fc0110026 0x4c35e44838a8a 0xaf2251c0110012)) (q (w 0x44425144f5867e 0x6b40228aae8adb 0x20bc17787c6835b 0x139c1b984e08b4f) (w 0x1ccc2c6872c86e7 0x16342c788368c07 0x1c8c3614743966a 0x1c02e89288ec3))) (q (q (w 0x73c04587af801e 0xadc216824d029e 0x3842178047123a 0x1fac2c787de90db) (w 0x1ccc2ea871a918b 0x20ea494c0e50e52 0x211a4c2c58f0b9e 0x111c4c284ab8956)) (q (w 0x1d0c224886c930b 0x111c4c288c490db 0x1c9a436c92910da 0x1cc2462c7330b1e) (w 0x394399871b0b9e 0x20e42ec883a9253 0x247426d8932930b 0x2616279898509b7))))))) (q (q (q (q (q (q (w 0x214c2ec894d10a1 0x113c2c6858f130a 0x1c36386885a930b 0x113c2cd894d130a) (w 0x1f7a4c2c86d1252 0x16342c787e509b6 0x113c2cd89850fd6 0x22fa26dc86d1252)) (q (w 0x21b63a188c508a2 0x39439485d50e65 0x22fc2248a92917f 0x2312436c0e510da) (w 0x22fe072860315c2 0x225401883ad07c1 0x22c46581070aaa 0xad430c806104a2))) (q (q (w 0x2a640ba804706e6 0x1d0c27d81c7084e 0x24721b9c44f1546 0x5b44d443e1838e) (w 0x384391891d0386 0x21b445f844f06e6 0x1f941f087de82db 0x1c6c3f5858d0b1e)) (q (w 0x5b626d80e502da 0xdce39985910e2d 0x25942c8858f0f65 0x16342c887b887c3) (w 0x112450984db92ce 0x5b4072837307c2 0xe1c32a865682db 0x1764397437386fa)))) (q (q (q (w 0x41a1bec0e50e62 0x17404543e182e2 0xf8602e83e08aab 0x5b41c688d306f9) (w 0xe34469871a871b 0x1cc21c6c4f901ca 0x163e07287290bb6 0x163c2c8c4490b35)) (q (w 0x1c6a32ac4f9071a 0x3941c68655088e 0x1c9c2c9872c871b 0x2c642ed87c2888f) (w 0x1ebc0e74655964a 0x1c8c15b83451326 0x195e0708449123a 0x1c6a2c7c6550b1e))) (q (q (w 0xe3432a858f0cae 0x2d4c1c6c16d01ca 0x166c27f896e8b1f 0x163c5928447089e) (w 0xdf22c7c38d01ca 0x3842164655929a 0x1ebe220848d0caf 0x163c3d786550e35)) (q (w 0xe360b680e5071a 0x238427d81c50721 0x7144708446838b 0x9d40fd41c581ca) (w 0x23fc0e2439180be 0x15c20e2c16d071a 0xdf21c6c56f014a 0x1c9c072871b06b2))))) (q (q (q (q (w 0x1c5c2ca85970e5a 0x2b740c4437d81ca 0x1c04e80a51626 0xd240e686110116) (w 0x1f242ec8ac50416 0x266422880451456 0x25d4562418986fa 0x28ac4cc87c90bb2)) (q (w 0x13e42c841898312 0x5b40e2818906fa 0x176454a8ab289f7 0x112427d899d1656) (w 0x5b40e2837d0312 0x62622c845c82db 0x2400880130ca1 0x1c5c2cb87268013))) (q (q (w 0xdf60b8808a8027 0x24ac07288e10025 0x1cb222cc1c502da 0x238422ec7170b2a) (w 0x714072816d08b2 0x71624885c082db 0x284a22cc0e111b1 0x285407288c508a2)) (q (w 0x278c04c812a89f7 0x117c387872902f6 0xa842db87d10bae 0x1a6c34a863f0d9a) (w 0x271c28c84f1098e 0x71c39782e50e22 0x8dc59b8a170116 0x2b40a682b50906)))) (q (q (q (w 0x15f415b85c50086 0xcd439585790aee 0x39427d80130e62 0x4e27c88d3142a) (w 0xadc49983931349 0x1124070859b0e46 0x180c3a184db0133 0x13fc2eb872e8257)) (q (w 0x1114072859b0e62 0x39400984470e52 0x1174223833511d6 0xe4e07280130256) (w 0x5f42a98aa106c9 0x93c24a808b0766 0xad42e280e101be 0xcd439182b7118e))) (q (q (w 0x13fc2eb8ab2888f 0x166c2238b311656 0xe4c07280130256 0x111e0b6839308a2) (w 0xeb4003805d1201 0x154c0e7808b07ea 0x7b40f8824501be 0x1c8c15b88c7056a)) (q (w 0x2c3c19a87af13c6 0x12c20f6c44f0302 0x28ac246855f071e 0x113c587818103da) (w 0x4c0958393088e 0x22a009c16d01ca 0x1722072c17d02d6 0x1a4109412b8852)))))) (q (q (q (q (q (w 0x124c04540698a42 0x7c61fb89ba82db 0xe3e3c3830b0e99 0x1e920b6c16d0b89) (w 0xa8a1c9c01311ea 0x223c151442985ee 0x30406186ba888f 0x257c17387a288bb)) (q (w 0x1d4c17c876e8907 0x1e8c17d877289b7 0x262437a44fb91aa 0x2822290c03b007e) (w 0x2f44d9456f87aa 0x91c0e7457788de 0xb6a2bcc2bd05b6 0x22a0c5c2bd0316))) (q (q (w 0xaf6005810f1336 0xb822aac0410aa9 0x62c2bc42e185ea 0x15e60b281288317) (w 0xad42bec24715d9 0x219445c458f85b6 0x292c481459190be 0x5960b2837c8b93)) (q (w 0xdf642c8aad0f11 0x40c080809b1179 0x13b452f460381c2 0x4342bc4655896a) (w 0x1d0e0fe818c8af3 0x1fa23d7c3f70745 0x17222eac5d50b9a 0x173c42245c9851a)))) (q (q (q (w 0x1eba2eac5d50fc2 0x10408147af8a06 0x140413781f88207 0x1f4628088cc8f87) (w 0x13a436c19f0545 0x211a44aca370bf6 0x172245cc5d51562 0xde426445c98b46)) (q (w 0x17ae2f58386917b 0x22f245fc0bd10cd 0xd41d0419d833a 0x6dc4f248bd8782) (w 0x43c5678010918b 0x42e08581188023 0xd6a08cc26715fd 0x223c20b435b817e))) (q (q (w 0x223e05f837906b6 0x2fc1bc88d706b5 0x233625a85f89197 0x246a46ac65d070d) (w 0x23544c4487990f2 0x235e46180f891ab 0xee61dc83bf0999 0xda43f689250e39)) (q (w 0x217c49f436d86da 0x105e1bb8416877f 0x2632132c63304c9 0x20fa319c6c304fa) (w 0x66c3f148f5833e 0x18c04f839a9203 0x1fe2031c3c106e2 0x27e1b783690996))))) (q (q (q (q (w 0x3ca2f8c0190be1 0x1d4a48ec989141e 0x13fc1d249298c16 0xf2c01b492b888a) (w 0x16e41a788b89267 0x12d42768a1a927f 0xdac1b784d092bf 0x259e226899092cb)) (q (w 0x41a4b7c9710ec1 0x1d5c20a498580b6 0x173c2e988568eaf 0xb3407689288b9f) (w 0xb5404542d185a2 0x7ca16ac50304de 0x140c13782d50386 0x174e57e880e83e7))) (q (q (w 0x4b403a810f0d4d 0x13124c6c0e70266 0x25ba262c36906de 0x130420a496f8612) (w 0x173c4a6893e8983 0x24fe14589fa8b9f 0x3c2241c34f0905 0x10524c8c159016a)) (q (w 0x4c36549998b0a 0x1b5600986d48d97 0x1eba008c3090021 0xfc2b747af80be) (w 0x259e0bf89668adf 0x21ea4cdc01314d5 0x4c502487b85de 0xf7e2c683de933b)))) (q (q (q (w 0x17a21e8c19b07a1 0x13b446245e98b2e 0x200e0098802918b 0x2bba44dc0131135) (w 0xb2c11049a981ce 0xaf618482bc8443 0x17c21b7c36f0bc5 0xc244c645e3811e)) (q (w 0x26362cb8ae88be3 0x1ba261c0130985 0x4c510406f8102 0x65e2bd81969367) (w 0x23122bbc4370aed 0xe42f1457b8b2a 0x172600985c88bc7 0x65a037c3ab00dd))) (q (q (w 0x146c3ab419787fa 0x15541ce475786ee 0x26e63ff8944918b 0x135601f803d09a9) (w 0x26ee25a8ae71235 0x1ffe30f87ff083d 0x24ea4eac52d0ae9 0x66c4814a058526)) (q (w 0x97e12f876c9413 0x1e0c07380110d0d 0x25060cd89409427 0xab40dd81b9128d) (w 0xc35c41b98556 0x2f42144a158016 0x285e17b87a28853 0x286e1468a4b10ed)))))))))) (q (q (w 0x233a50bc2fd142d 0x4b6098812d00e2 0x2e439c85f10ee5 0xe1426b4131815e) (w 0x233e24286be8be3 0x28863bf88eb0ef9 0x2da515c8eb0f65 0x26042e14a5f8a1a)) (w 0x227622d889c94cf 0x17142e1848f1381 0x1383 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,128657491853412),(8,8043699253277296402579),(9,974901),(10,1080952980809744496),(15,1785062519713071088108514704564229),(18,128450877253388956818538501),(21,1085491218543345816),(22,8892199941622394495030),(37,732891937394506636878170759173),(39,1188963496839159812),(40,23575750763100529028571140),(49,70125667449931521569521796),(50,742796666782169733297973993489),(52,742798178566701107933872422941),(55,4219248810406530747288944932692101),(60,93091900251240875354857492),(62,13540261456164526620678),(69,95668115996806),(76,118210453495961),(79,195720318050340),(86,117658147291287),(91,128654404575399),(98,10470228117),(101,1523770),(113,869295345074593936),(114,869290396399902854),(115,102815948365981),(116,963857191877664914),(117,963870386419851410),(122,693275741697817797491660365832),(124,11363487116369903132708),(127,139654084427901),(129,972861642219094151),(132,1924881752448672614255098183005977527084704378400391954438),(133,386607625975242043657965721357663156207634),(140,56826413392396192471875724),(149,9408911452514041708695),(150,544750443698950701151732007046),(152,544750140470975238616050245653),(162,65893578467996486855745682),(163,869297543762387078),(170,554629177676250378731163729936),(171,693273020434064475570141560849),(175,693275741697817789794676277265),(177,1947304459941199242945950717706246),(178,783714856385847430),(180,1013405584475791494),(182,9408807855977038741638),(195,124825206662251983023669283),(196,8191340761511590469789),(197,69520245237368733740368022),(200,13134568226422339739683),(203,32702359268957250212457692545367717987218651922436),(206,107598235323386772274356229),(209,596749063320563530166000779398),(211,11544101029),(212,596752992329490790159773663372),(214,869297544702009501),(216,1582191373794258791636246970105860),(220,3456776136164825906999493341162072378068566020),(222,9924807708507631837218),(223,1144019866924589109),(224,279805582444863568485305172013),(226,140203706245335),(229,1080987064260755521),(230,819750800968704162),(231,1035923583082487970),(232,574473698178451860764287623304),(234,421996660355358394052522362193109764456468),(243,49185817240703335576666008633961947174),(246,9408875429214178173081),(248,1148550411634213009),(249,8892154895179552374918),(259,267426182052009765736313929769),(261,17114194087),(269,72544367756496607901319313),(270,1143983578947231797),(272,32644797613773472336879657),(275,11363464595622852927529),(277,127008694321367),(279,83569595031573),(281,108203214755541699262816303),(283,140203236270255),(292,93694961032856553415680025),(297,693273020692386448246155976724),(301,732891937394493123879929782280),(303,8855193795855399624744),(306,2271823009066154195719340926566406),(309,1085464828586475654),(310,7121298999746523013254),(311,1085464828318040198),(319,1044941227764777105),(324,126450682634277),(328,14647012061241271173124),(330,65304613132084922887887386868919091204),(331,34155954888286810734436393),(340,93700274384203823356239922),(345,12752183431),(349,855784545655709849),(350,463042169349179571497212215443),(355,105565331324985),(360,4362543129),(362,8892114362782906040454),(363,472949921420412164803229081740),(364,58337570675921678262050950),(368,90673421260580225223573545),(371,105565599014965),(376,94566389096507),(398,93696104717478324525588505),(400,118479416146543790589607942),(401,59489240989732973237601372340115283993),(402,14020088505352952971324),(408,1049406888602738713),(420,140203907670175),(422,1144019321196298385),(428,140203907670231),(429,93091014735466093991051269),(438,1531307442095808565),(439,250093812170447533423001124868),(440,13691822212),(441,3763586192785692729348),(445,1459212463857246212),(446,881490083615948128473408380981),(448,72846340916446987921522864),(450,21878194247),(451,21878325319),(453,15436792007),(454,1085498367919587473),(455,869298640253190172),(456,1044930232648499345),(457,17047404663),(459,8892402627797230944393),(467,15053020595190753755202),(468,65289927250954462520598674),(471,11437553315291949621286),(472,1044949476047913029),(474,756693807639068712),(476,13134550210374026240036),(479,1032469801304868079467978063892),(480,1044953874094424196),(483,309515538777341526818572050452),(487,507612242114560930430376452229),(488,32644797613767974376046633),(489,277330608654923736974124138512),(493,972865490979594373),(494,1144003375592931454),(495,108203546837467422882455593),(496,972863841443676305),(498,1513262256791060496),(499,13503584177088541573166),(509,1080987069898653840),(523,102762421323925919114043412),(527,11437445230550093045801),(531,127005875314844),(532,93090424349583742737874973),(533,94569274712101),(536,1148541614467629206),(543,1053968771273293926),(547,12580949705037439074324),(554,12544213862120780636180),(556,968380035307593881),(558,729669461565677692),(560,12544222869320035377172),(573,56494705102122083458993476406652141588),(577,12482781245),(580,14462814860124271362078),(586,1008928926708973726),(587,1144037465621479582),(588,1144036915530088606),(591,765076263939606970228950638612),(593,1053965472738410592),(597,139653010145345),(608,841829755743873560813022519316),(609,170161456236170985723697901083265981628436),(610,1603340847951945795),(618,13208400238713586335751),(621,92363339309096),(622,732891939054745133107468615688),(623,8560329690579020873890),(626,16106922049),(634,1148520721598955670),(635,8892371075659052949640),(637,11543257149),(644,234973840395912376422046390803157348393671558875545618),(649,13134590746069945851940),(656,12618536781614682906631),(664,16108069036),(666,11363577191111498047513),(668,71333560125763489614766213),(670,257522056795314166893839196185),(671,11437553315291949621270),(672,13503584176538450182190),(680,193132549882357630730099539972),(681,1080995317913796782),(682,95668116070537),(683,93089501971846010809688084),(684,1144045712898310318),(687,140202833797318),(688,232759024658453856363122933785),(690,92367298699289),(694,70730425507637967457575008),(695,459406197741830160),(699,12544222867120810532893),(700,56826413320329801267052684),(701,13208364209366676987945),(702,126455314186407),(703,9408920467961110290625),(709,15643388478538002350130),(711,8486358061202238005416),(712,1032469801304868081667202785300),(722,2576170576490284032236265043787782),(723,102260219027509),(740,309514631529484421643058454564),(743,1040449),(745,70729687574825176061419644),(746,15033958527),(751,37726371519691933227391263385283316031883854266372),(752,13134563722822712401961),(753,23576857594766550171230217),(754,105565330546729),(755,12544182333624451440660),(756,26297272802366881110859801),(757,30830228135087779023470596),(758,15089787958356128956422),(759,765084727195193116863389728804),(760,886463599936557923091402637350),(761,3481897),(762,3514653),(763,3547417),(764,15237560108916392214578),(766,96768366002340),(767,15436816583),(768,3219725),(769,972895729294188692),(770,15385134061506068627506),(771,14462598659850004201478),(772,15938536383717355175986),(773,11342643257),(774,3481959),(775,855787295844049043),(776,9408924972107473207430),(778,3514649),(779,13171538285659498971196),(780,12282282143),(781,3350811),(782,846779546565206189),(783,11363649245956488470569),(784,3481969),(785,732917933985353553754569646116),(788,93393356740225405496360968),(789,3547433),(791,3481901),(792,3547437),(793,596758432458817093040629588102),(795,93392766444406249623830548),(796,93696104717478324525719593),(799,3547445),(800,19607897928538539447156311339269521416),(803,26297272793356932942602248),(804,3547447),(805,3383611),(806,1040453574210543766),(808,89070240825444),(810,13134644787066249257001),(811,999917878961954969),(812,3252549),(813,3219821),(815,3252551),(817,1076457628526428294),(818,14499618272979467206722),(819,14610298737421724516418),(820,104465886945443),(821,105563585749045),(822,13134568225872584024105),(825,869298093786734752),(826,3449173),(827,3514709),(829,3383639),(831,7010605016258240872572),(833,1787984032748314628),(834,869290396399935622),(835,1035916984536039526),(837,140200014897321),(838,105564659490869),(839,963859390498111574),(841,3416421),(842,3449189),(843,869292046472691846),(846,3383655),(848,89070240825428),(849,240186059693377558900690329608),(851,89070240825396),(853,77077323026176456141308038),(854,7121289991997915218074),(856,864780198695960640),(857,1053962173263822902),(859,11363460092572981370921),(860,729666712316706840),(861,89070240825468),(862,1008895386771816544),(863,12617996332616766644249),(864,2535603290470436162648534027829268),(865,6899906537417474179206),(866,128657491853396),(868,1032479775680781190503667769380),(869,11437260579666835972134),(871,869297543829512349),(873,3383679),(874,11437260579666835972118),(884,140203907670214),(885,107598382910851808959569961),(889,756690502862282780),(902,139654083887169),(908,9408708775685926494342),(911,1080956277935153192),(913,1499271),(926,886403455877045606638934573094),(929,91270472294443),(939,7221379652282700511306904238661652),(942,93090424327067394069930009),(944,842273747243344016),(955,1148524020469522608),(968,124826092412248034099478578),(970,106115556941882),(982,62870636635070970534658181),(983,1085486270741029009),(993,8892091843135098912902),(994,797232802361991302),(996,117659959001207),(1000,1085462629294833800),(1004,1148521271623344298),(1005,15385093520863286173741),(1015,1049465168356835430),(1017,986394433817075869),(1019,8892123365033620152460),(1021,1148520721598988442),(1023,31133566376635756515336233),(1025,18740564065547416613601300),(1027,1080956277934792744),(1029,8301904123015673815176),(1031,128657491853436),(1034,1144042962843959422),(1038,68173277896725),(1040,14496530544),(1041,119305333899350),(1070,584365431650461100515561529484),(1071,3416373),(1072,3449141),(1073,2150158270771006118228631549427716),(1074,3416405),(1075,11363464596172743024660),(1076,3481957),(1077,2924853),(1078,93091014622876103306747924),(1079,3383607),(1080,107900983327660189825122374),(1081,107900983327660189825122342),(1082,33249445000048514215288873),(1083,11363757331797856657428),(1084,2089338271804474187570574700912676),(1085,37782916774040687840886804),(1086,2535603290470436036533449065406484),(1087,29319661241962540315353113),(1088,1013416030708703366),(1089,77076142236374265314386054),(1090,93091014622876103306788909),(1091,93091900251239226087456813),(1092,93089501971846011145265193),(1093,8707732492637753811089),(1094,77077913200373681049804934),(1095,250091696476507745731731668997),(1096,1900759),(1097,1843369),(1098,32519671564290554878424007371496416723287035420676),(1099,93091900251237576618647572),(1100,2150158270771006118235229424582662),(1101,217896187293811511616619069460),(1102,122606016749714),(1103,2548009),(1104,309514329408786544171376091161),(1105,1013416029299327112),(1106,725163659357847616),(1107,95668115996756),(1108,139654084427902),(1109,797230050293841964),(1110,2531629),(1111,114852565098906732856778781),(1112,12544177830023884120084),(1113,1148524020469555354),(1114,8560081978304991658116),(1115,7121289989798489202822),(1116,17047486656),(1117,8560158545546373832840),(1118,1044953874094661768),(1119,93090424327065744735379485),(1120,869299743993495686),(1121,11400556267445663858724),(1122,65289668996545128644722841),(1123,140203706032311),(1124,127008090284182),(1125,250090487439994155861417541637),(1126,124826092412245835076223026),(1127,12618577296968697438233),(1128,12580949703387970306068),(1129,1900697),(1130,970648358311206203257147531286),(1131,2109620692288901001425447855497252),(1132,106115422937238),(1133,1044931881915932808),(1134,1148524020670529670),(1135,1013430876934611104),(1136,1384601),(1137,140200283398294),(1138,107598567396306946577735716),(1139,103366643630143),(1140,1143983578678730797),(1141,140202833797310),(1142,15975150612950527803412),(1143,1148522920890466438),(1144,846779546565075101),(1145,58337570702943275355152518),(1146,1008859096646262821),(1147,725165861937872960),(1148,13171245515396144840740),(1149,103367511432038939215175702),(1150,255045572327589054522597621764),(1151,1761449),(1152,864726316384329765),(1153,11363487115820214427684),(1154,9408708772936878891142),(1155,1080987064395079776),(1156,1085473624947933318),(1157,131956428759136),(1158,139654084690016),(1159,1004400035360940166),(1160,2555776747748960717202868393869318),(1161,93091900048576693099929636),(1162,93090424327065744601022489),(1163,732891636823294734149783724068),(1164,128456965291471214777761845),(1165,93695551328666912121307177),(1166,19607898005299889564447825843500253192),(1167,71334187369106840803901597),(1168,8707854109071897698437),(1169,1085497266528452777),(1170,102761941677051505598177305),(1171,118210252169369),(1172,83566709342248),(1173,1085485721656524936),(1174,7221379649562506678158901750562836),(1175,107598567378293647781240873),(1176,70620125911257603697572019847469375529),(1177,71636418715908711663075461),(1178,267426182051991750787713015844),(1179,127006345191593),(1180,279805582444863566835836362772),(1181,93694961032856553415655449),(1182,14899929238),(1183,93090424327065744735379481),(1184,762601591975086493424215597076),(1185,11363446581224343371796),(1186,11363649243207575085076),(1187,1582191373794443236556237485244420),(1188,12544339963460102823956),(1189,1900769),(1190,1974497),(1191,102763306790159455309414420),(1192,7010587004059828691102),(1193,309517654655852345188011106340),(1194,122060220317833),(1195,93696104703966975753502742),(1196,1531272257522393108),(1197,1785000614852978297614542898888712),(1198,732894659137843769623208861704),(1199,13134568225872583958569),(1200,1866199586675567109017255218135060),(1201,123709958054038),(1202,13208400242012188368963),(1203,123709957546129),(1204,1148550411701772486),(1205,106115153477655),(1206,102763306745121806009704468),(1207,66497819985342022083092628),(1208,66497856833785376866992273),(1209,132507124949158),(1210,140203907670182),(1211,11363757331797655191572),(1212,1044931881915957393),(1213,1974487),(1214,139646366261300),(1215,1144008871808311349),(1216,131403183644834),(1217,6937178360349613552960809038684182),(1218,7969754636150751002769),(1219,131949784834093),(1220,103367511405016791560798230),(1221,103370499912665271219429398),(1222,2474696634190365848155684715511833),(1223,2535603290470288584192343247396889),(1224,693273021504083733080027897878),(1225,1148522920622030982),(1226,554626153516774707917492453380),(1227,869292046204256390),(1228,12544231877068844466196),(1229,25691961333322227715874838),(1230,25691703047370651400871958),(1231,105563317280821),(1232,92362533871653),(1233,2535568626940742411780187318820900),(1234,869299743725060230),(1235,846828062902787512259419234386),(1236,628940037776913478527738871934),(1237,869298092914172041),(1238,107599010140682712871411717),(1239,1035933474257084469),(1240,104465886994601),(1241,36264736058833528279646932762868325934935270539268),(1242,107598235323379625314517013),(1243,2109509264084285687177835008262164),(1244,11474329707649832394772),(1245,20273120515099374454171971516088336425),(1246,131952670539813),(1247,9408708775136103604384),(1248,9408924968809877602438),(1249,9408924974860010840240),(1250,837755300986986549),(1251,756688303839027224),(1252,140203907702974),(1253,1058450378654703789),(1254,1058450378587480221),(1255,131949784760385),(1256,108312365539474),(1257,140202565394622),(1258,8892375593004521881773),(1259,7121289989798757662854),(1260,864783497632882741),(1261,855787295844180131),(1262,7221300422609028972433430093930532),(1263,7121289989798757638278),(1264,130857454854359),(1265,1148524020133920928),(1266,108203214782563847118823462),(1267,77076142267900561949171846),(1268,9408924963311849701510),(1269,8855234388183685071007),(1270,421969742677092898114105378711087295365124),(1271,6937351684345459337498591089803289),(1272,1040449725382819976),(1273,14563639382),(1274,119308555042860),(1275,15973802150),(1276,1008888786748964950),(1277,93090424327065744601137177),(1278,1053962173263904832),(1279,128657491853364),(1280,119309897220160),(1281,123159865720918),(1282,93694961032858202750246937),(1283,732930326656010581975555711012),(1284,93091014645395750912434217),(1285,420603628787006256175701531918310716899334),(1286,11342413920),(1287,2810137),(1288,9408708775685859287174),(1289,569518312055557765267955957804),(1290,89070643503128),(1291,4362575901),(1292,84630378686081857726087176),(1293,2535603293492972045578098318942228),(1294,1144040757578834022),(1295,2941237),(1296,9408695256085514862636),(1297,10330573028832560971783),(1298,841868748213791599531883995161),(1299,104465885880343),(1300,140202833830078),(1301,9408852891973848842294),(1302,65893578467996486855803026),(1303,869298093987963025),(1304,6004182572265814688314935103266852),(1305,963859941059395735),(1306,693275741697817783197606526996),(1307,65305546110558776927524043133746167844),(1308,1860053724232704050),(1309,12752183319),(1310,108207679151342560238952546),(1311,732891939054749633958316810245),(1312,886463599936530901493638414374),(1313,254443782487278882599412736104065745586019662980874256),(1314,140200686051478),(1315,19608019702233996458672799008914849812),(1316,140203907703006),(1317,11400637341584805478450),(1318,1040454672580345942),(1319,102763306790157805840179220),(1320,15637200948),(1321,123158188236913),(1322,1148524020469522592),(1323,869298093786661009),(1324,12544200349122673451028),(1325,8265010643660253265948),(1326,140203705983159),(1327,131403183644839),(1328,8892199942721302167709),(1329,123159664853081),(1330,140203504681135),(1331,1148522370128240802),(1332,2535519103596072255525511036608534),(1334,250093207596888775321025060889),(1335,103065279977135281921474630),(1336,292182262422707962826025648148),(1337,1035945573583085612),(1338,2535581005432928105724484832796680),(1339,1974425),(1340,76775681939150651088748752),(1341,972865490711019543),(1342,103367511432038939215175750),(1343,1008923970248548377),(1344,732891937394529156525843619848),(1345,9408708769088655196294),(1346,107599010140683813456879657),(1347,108203214796077944535818278),(1348,102763306790158905553362969),(1349,732894659137843769623208861734),(1350,819738703387107381),(1351,886437308456641222540566257762),(1352,140200014782623),(1354,1974488),(1355,100066833236025),(1357,1148537216421052599),(1358,1148537216421077175),(1359,140200484544671),(1362,240186664894157130813128720413),(1363,66499000599488434212601996),(1365,100066832883737),(1366,13134590743870720876589),(1367,106115422937254),(1370,13208440776058035019814),(1371,16175005865),(1372,1085495067505197165),(1373,13134590746619634556964),(1374,13134644792563942072356),(1375,846828063013467976701676544082),(1376,140203907334319),(1377,140203907358895),(1378,1080981570527879280),(1379,14020363234276675387452),(1380,869298094726373552),(1381,693275741660924309344107044884),(1382,1085497268139065489),(1383,1058449279075852442),(1384,13171524772660922433586),(1385,1008906378532036633),(1386,131949784735796),(1387,1144014369366417433),(1388,1008875043591921760),(1389,130870057148278909912268836),(1390,15906414724),(1391,5172608729671569603230724852736134),(1393,1144036915731415198),(1394,855787295844196525),(1397,732894659211671279963491057700),(1400,1085497816955330684),(1401,31133566412661804620914708),(1402,4868228948904424037910171093377060),(1403,855786745148711066),(1404,17114579007),(1405,9408852908468738457753),(1406,986392784616775837),(1408,1085498367650930864),(1409,37782658519623655907237908),(1410,107599010140684363212816420),(1412,1085473625686220960),(1413,131956831748201),(1414,1080990361453371433),(1415,15571099801),(1416,6288022401116438231648126844182553),(1417,972895181216448648),(1418,1071974373085733030),(1419,107901130937641026630336562),(1423,117659958960228),(1424,4705969689001980209290543591235637),(1425,9408848403769532596382),(1427,131956428734529),(1428,14497276039),(1431,819750800968704165),(1433,1080987064260624449),(1438,139653614125096),(1439,1148544360092328098),(1445,77077286105652418179211419),(1446,77077323026176456141283462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2267088,get4 s2267088 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2267088 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29ae1ea8a7d1021 0x19540cc8adb0d35 0x19ec35f4a9389da 0x219c2428a998c6a) (w 0x23ac05c8af91072 0xb1c18787a10f76 0x2a864a6834f01da 0x27fc523847f0261)) (q (w 0x10e406a85970a86 0x170c514848507fa 0x27040bc8af90f32 0x1b8c39c878b11d6) (w 0xbf417d82f90f42 0x3b4163830f06a2 0x4c60658aa1069e 0x18da0bcc26f1245))) (q (q (w 0x24fc21c82fb81aa 0x13fc1cd43518172 0x19dc49283750896 0x27ec21c83ef0c7a) (w 0x28a43c58a2b0d66 0x170c2a2838b0a86 0x4dc52343ef91d6 0x17640984637826a)) (q (w 0x1ace2ed87b48263 0x161425e801f1329 0x3c415380cf0be2 0x1a7414580b90026) (w 0x24fc31e86150c6a 0x1be440985ed0cc2 0x249621a8a948be3 0x124c045808d0be2)))) (q (q (q (w 0x21bc33d89ef1066 0xa2c49f88410c6a 0x1bec29b85490a8a 0xd542e285c30f36) (w 0xb1c18781cb0bb6 0xc5c18a834f01da 0xd4c2ec81310d66 0x28ac1fe83ee8263)) (q (w 0x1acc14685d90f76 0x4c417483110f16 0xd3c07682c7061e 0x183c07488e28263) (w 0xac22587ae858f 0x27042a282e98716 0x1b8c07688eb0b86 0x29a188c5d90f42))) (q (q (w 0xc3c18842198432 0xe2c076802a8623 0xd4e47585c30a8a 0x18da09ac13504a5) (w 0x283c51142538276 0xfbe21c84190a42 0xc9c01180010c9d 0x29bc1b64001851e)) (q (w 0x29aa011c01306d6 0x14044a5428f87ae 0xc9e475883906a6 0x234159820b0115) (w 0xc3c065891109ea 0x23f41b9420b854a 0x11d41b78a7d0826 0x7c33d867708ca))))) (q (q (q (q (w 0x286c31a863d12c2 0x82c2d18535051a 0x94c1f7848f0b9e 0xff452380d1019a) (w 0x4c05c83550872 0xc9c16685c5090a 0x4c418882f90bb2 0x4209420b861e)) (q (w 0x219448a89fb0a6a 0x29ac340867d0c7e 0x23ac15285cf0416 0x3b4011825307de) (w 0x10e41fe8a4701a2 0x121400980b906aa 0x176419382cd0b8a 0xc3c098831105f2))) (q (q (w 0xc4c47180ca8003 0x10e452380cd0002 0x1714242832707fa 0xc4405c82cd0026) (w 0x4c418783550bb2 0x694499891e8003 0x8e038805512a2 0x402ac5db0f35)) (q (w 0x140454d859a8417 0xfc413e89d48567 0xc9e32a883e8623 0x65448a863b10d2) (w 0x1d9c27f83111442 0x210424884a30566 0x15142a185c513d2 0xb3418781cb0b86)))) (q (q (q (w 0x176c41986fb05f2 0x72e00081310416 0x254429c83c50f59 0x17640e5407380e6) (w 0x1d1418489808397 0x2b453487fb05ba 0x3b433488e3019a 0x52422d8494815b)) (q (w 0x33427a857d0ff6 0x15140568355148e 0x210c2e285c3090a 0x10e41fe8419061e) (w 0x2e416680130396 0x82c2ed87cb0262 0x7a098c5d90002 0x12ec2ef815502ba))) (q (q (w 0x151447d884101a2 0x210c2e285c3090a 0x119423a88b10bb2 0x18f44b0867b0cee) (w 0x14d41468a1b0c6a 0x94c09885a30626 0x2e417c88130df2 0x82c00982cd0bb6)) (q (w 0xc3c0e583fd0872 0x253442c40018002 0x42ed88470bb2 0x7e3d180018b9e) (w 0x4c641d88eb1089 0x5563a6847f1089 0x72e278819903c5 0x154a105c3ff0821)))))) (q (q (q (q (q (w 0x27ba125c50d0496 0x19ec43782538516 0x1392189c93f0c6a 0xd4e098883b12f6) (w 0xb3418780010626 0x1bc48f436b803e 0x2bf4578826b07e2 0x43416d82030116)) (q (w 0x10e4098437385ba 0x111441043f1887a 0x418783528827 0x12ee51d8a4686a7) (w 0xb3400985c5090a 0xd4c1fe8355059b 0x7c05c836b0f7a 0xd4e187800107e2))) (q (q (w 0x8e039811b0045 0xe742a9812b0315 0x2482039c44513e2 0xdc092811b0432) (w 0x15c1f6837f00de 0x43403a880f0116 0xb7433f82090406 0xb9c3468afd05b6)) (q (w 0xd3c1a982e50cd6 0x4384801f061e 0x4961468960803f 0x173c000801f10b5) (w 0x7e0a985088003 0x2cca095c33f0569 0x13bc49741538bb6 0x1e7c2f487b88317)))) (q (q (q (w 0xd4e2d18a1a8433 0x1e9a1b5c05f073d 0x20e21f8c28b051a 0x105a27ac7bb0bd2) (w 0x17a4419441788d6 0x14264c989c088d7 0x25b2286c3f71245 0x176c3d14521816a)) (q (w 0x11ac3cd45398f36 0x86610c883688d7 0x1e82235c46b0f69 0x176c41f44f589ea) (w 0xde429284ca8be3 0x7d40dc8265031e 0x256c1ab80490126 0xa2c25a80b90026))) (q (q (w 0x21a43ff899b01a6 0x6bc43086530c76 0x18d443786cb0376 0x132a0ddc001127e) (w 0x6841bc888f0b66 0x40dd815d0372 0x21bc14584b50026 0x24fc31d88690c6a)) (q (w 0x16bc20285f882bb 0xd042888ac68377 0x7d62a485c30ae2 0x6e4495801715b9) (w 0x2341fb850d00be 0x5740dd81f50116 0x21bc366850104de 0x1ffc31a88610ece))))) (q (q (q (q (w 0x156c000893f0516 0x1be440987f50926 0x12d43cd80130df6 0x17c41ac85db1082) (w 0x5762808890802f 0x1d9c336886b1281 0x2b320aec0b902ba 0x14943bf826b09fe)) (q (w 0x1ed44f4815d0a22 0x1e6c37d8841002e 0xd642f884930bb6 0x10b42ff8432802f) (w 0x264400f80f08377 0x192c30a89250002 0x18d431e83ff0802 0x16b429a828d06a6))) (q (q (w 0xcfc0ae80cb0a46 0x6ec06688030f6a 0x210400980b9096a 0x176c3cd87f51026) (w 0x17c41ac80170b8a 0x86a00bc001129a 0x1704128808b0456 0x11044b1814b008e)) (q (w 0x5c24688eb0abe 0x104c00bc01702a6 0x23bc560401f8ab6 0x3344b1415d8116) (w 0x12343d187bd1336 0x208c56f81308437 0x10c246849b0832 0x86c115848d12c6)))) (q (q (q (w 0x5c00f8001091a 0x5e00f8017164e 0xe2c07688930055 0x13cc4a5401f802e) (w 0x14e400fc01f0057 0x86e2ec87a08263 0x134a098c7a30262 0x19ec34e841d144e)) (q (w 0x13b44a086350457 0xd4c06580ad0ece 0x14dc2a28841096a 0x4c2e285c3090a) (w 0x42358a7f0172 0x176c00b883307fa 0x2b6098801f0be2 0x2104068898b12d1))) (q (q (w 0x11d433d836f09fe 0x18d446584b508ca 0x14d41468353024a 0x17c4056833f0196) (w 0x20cc40986f907fa 0x400f8a7f08d6 0x176c05c8013002e 0x176427a401f8262)) (q (w 0x2b600f80170002 0x201a132c5d91071 0x9be05c86351282 0x2142115c4b50455) (w 0x14dc11584058bb2 0x4c2e285c3090a 0x1d22115c43907fa 0x11e42258701169a))))))) (q (q (q (q (q (q (w 0xd4c09284b508be 0x8ac1a2833f0196 0xff44498b0b04de 0x2e400b82650872) (w 0x269a115c9cf0026 0x104e21c83fd0026 0x34432f83871311 0x11d4216c36f0cce)) (q (w 0x28e446584b708ca 0x168c1468353024a 0xa3c209833f0196 0x133c449826f0cf6) (w 0x10e41f789cf0456 0x5c056826507fa 0x7c09880b90026 0x20ea00fc01f02a6))) (q (q (w 0xba2056c7bd0bd2 0x1c2407685090056 0x22c41c183b08057 0x12427f83f714fa) (w 0x1a8c24e867b0cee 0xa3409286350c7a 0xcfc4c980cb0a6a 0xac4228161059a)) (q (w 0x20ec38483fd0872 0x7c05680b90026 0xae00080170262 0x3bc0ac847b11f5) (w 0x194c0f4851306ae 0x19ec33b85f310d2 0x18d431e863b10c2 0x984278819b1282)))) (q (q (q (w 0x4c24d88930ede 0x4098884d0172 0x10e41fe802b10ae 0x2c9c00f80171076) (w 0x5e168801f0056 0x5c2e7894d0955 0x5e00b85cf0e1a 0x15ea00fc4ff0ae9)) (q (w 0x8c407402b8a6e 0x2bf44e6867f05ba 0x1c2419f86c311e2 0xfb41bf80728047) (w 0x12340b484b080e7 0x152056c44507ea 0x86c00b82f9129a 0xb1a02ac01705f2))) (q (q (w 0x22a077c33f11e2 0x694101810d0722 0x1c2433f82db05ba 0xde4275892c8263) (w 0x19dc43481b91042 0x18f431d885310de 0x10f44a183890c6a 0xe44422818f117a)) (q (w 0x23bc056808d00be 0x141422281310682 0x1c24402881f0002 0xa2c05c8013109a) (w 0x285c3a680230f7a 0x5c172848309f6 0x2d3202fc0550f46 0x171422f83410896))))) (q (q (q (q (w 0x584432884514b2 0x158444d8643090a 0x20ec21c80d51276 0x8c3de828b00be) (w 0x13ec24182e50002 0x5c50b874d0e12 0x8e02a87a30172 0x28fc4f6804d12b9)) (q (w 0x984278886f0be6 0x251442b86350c76 0x207c3de8a950516 0x1e8c009884d100a) (w 0x15c1b9807280bf 0x1b0c4e6867f0ba6 0x111402f833f0c3a 0x13ec24182e50002))) (q (q (w 0x2e450b874d0e12 0x1e8c00b802309b6 0x1664590405780aa 0x213400080ed00be) (w 0x5c01184db0172 0x15402b883b0f46 0x1543a6805701de 0xb940768483142e)) (q (w 0x1e92000c2d1002e 0x173c0008017043a 0x5e17d88668003 0x209a011c19f01f1) (w 0x20bc00088930bb6 0x441740558002 0x17e4e98aa680af 0x1fea039c3cb0a5d)))) (q (q (q (w 0x1f41f340ad94ce 0x66c0f4407d87b2 0x3e609c86d481df 0xca442d85cf0fd1) (w 0x96412f4131867e 0x1de40cc87588273 0x10c08141598fc6 0x58612e81ca8207)) (q (w 0x5a61d583b30a65 0x173c41880010e65 0x72e05a8aca8373 0x1f7210ec44714b1) (w 0x19b434d863f122a 0x1f8c0ac868d0457 0x5244fe815d0622 0x1d6437782dd08b6))) (q (q (w 0x150c2e289d90e36 0x15a428885450fca 0x564115425f8b86 0x27f40ae83110fc6) (w 0x1d64377845b0292 0xb9428889d90e36 0x1c6c11587e282b3 0x87c3bc81950a22)) (q (w 0x97c172815905c6 0x17144ec87590ad2 0x170c2a287e50a86 0x1a1410186ac82b3) (w 0xb64116421f8612 0xbac14d422b8412 0x2b9212fc28d033e 0x6bc3a142658656)))))) (q (q (q (q (q (w 0x7e413b81aa84df 0xfdc2b9427783ee 0xb6c12585c2851f 0xb3632c866e858f) (w 0x95e13182571131 0xfdc2ea89e90fd5 0x98e3f386ef1256 0x22e42cd80fb11c5)) (q (w 0xcfc0ac863281f7 0x1e3c06288b90dde 0x4ac2798b3e82b3 0x1f040ac88b901f6) (w 0x253c33c863f12ee 0x98c3ef83fd086e 0x2bc3e887590336 0x1e3c24d8027000e))) (q (q (w 0x1f9c01880330fc6 0xe2457987e48257 0x23841d087590706 0x5662bb87df08a2) (w 0x18fc30f87d10eb1 0x19ac27f81590cf2 0x9c05780c30e7e 0x1f9c01880330fc6)) (q (w 0x166c5368a0085a3 0xba638d87a90eb2 0x13fc3f387e30fa2 0x1e3c09587a905a2) (w 0x4ae01380310fce 0x18f439f867702b1 0x1ea417489450186 0x1d640198027015e)))) (q (q (q (w 0x3145a580ac82b3 0x56413180fb067e 0x9c00383c70f82 0x4ac27f87790066) (w 0x1e3c45c87e7015e 0x1c6a019c7e30936 0x16dc2c088e1149e 0x18f443086770d9a)) (q (w 0x3ec3d440ad88da 0x225c151828b133e 0x14940cf87c1015a 0x1a3401987e3078e) (w 0x13fc3bc849b0f1e 0x1f743f380af0256 0x25343f340338fd2 0xa82019c0330fc2))) (q (q (w 0xcfc58840ad9186 0x1fa207dc5c5061e 0x18fc07d87c110ee 0x3ee338867910de) (w 0x3ec095ca890fd1 0x56645c87dd0fc2 0x1e3c3ee812b0fc1 0x21dc47187c084c7)) (q (w 0x18fc35f87a90fd2 0x98c33886790cf6 0x22e40548159090a 0x1f7c3c780c7133e) (w 0x112c22287dd0e36 0x166c01980af08a2 0x19b2019c7e709fe 0x4c25a84ed10e2))))) (q (q (q (q (w 0x17140a482dc82b3 0x4aa0a4c8ef02ba 0x1f8448a863d0cee 0x4ae3ee871b0fbe) (w 0x125402f85bf0ae5 0x9f403883f701f6 0x1fa40a48a890102 0xb94173866b0d1a)) (q (w 0x1f843ef80b90256 0x11143ee88b90e36 0x1f9c37784510896 0x1e3c480859b0066) (w 0x17e1f58a788067 0xce3f384ff0065 0xca095c97b0fcd 0x13fc3c788d3133e))) (q (q (w 0x1ea2019c7590fce 0x1afc3e080cd11c6 0x18fc242887711f6 0x19c433c80fb0cf6) (w 0x22e405c87e91512 0x1e3c3ee87e10026 0x2534469871b0c16 0xcc280859b086a)) (q (w 0xce09587df0fce 0x159a07dc15b0949 0x6540f1412b8a6e 0x84c1de84cc8293) (w 0x1464103415d8a4e 0x9f61f8829a84c7 0x1aaa168c28b040d 0xba62e28a65094e)))) (q (q (q (w 0x214a17dc8810d55 0xd4e42083118b9a 0x20b21b9c5250c2d 0x5f4460437f94ee) (w 0x19521c8c36706be 0x22b4109437386e6 0xe860ca825d0542 0x4c14685a90bf1)) (q (w 0x7404880508763 0x3c409a823b03aa 0x924157829f01e6 0x19e4437863f0bee) (w 0x2e414580130ce2 0x34446a401d81aa 0x12dc25a842c80a3 0x106c06885ea83ab))) (q (q (w 0x87c09740d1883a 0x2894396423b8612 0xd7a1dec451088a 0x29dc39643e784e2) (w 0x104e4a6884087db 0x10fa20dc60b0ed5 0x23742bf83c305d2 0x6044b38afb0962)) (q (w 0xa52174c48d0e02 0xe1c2b7865d036a 0x12e12e804a852b 0x10b6415800107d9) (w 0x87c101811d0459 0x183c343422d8d0a 0x10ce03880751182 0x1a1c06f803101f9)))))))) (q (q (q (q (q (q (q (w 0x1c0407280e30116 0x88c01781aa81c7 0xbc3fb80e2805f 0x236c45d80e506ba) (w 0xa04030850303f6 0xbe380842d0fca 0xbc19a835310a9 0xbe21687e50936)) (q (w 0x140c2b985590a19 0x2c8a030c3f70106 0x143411281690566 0x2a4438081f3030a) (w 0xa044f18777066a 0x1f94017831110aa 0x21544f3849b085a 0x1f9414087010622))) (q (q (w 0x23740b6402f885a 0x26c0e887c281c7 0x20aa0b6c0830102 0x1e7c222883706a2) (w 0x544470872d0c16 0x20aa0e8c59b0f72 0x166c39684450432 0x1fbc0e88365061e)) (q (w 0x1f94140802f0ab6 0x1f0a0e8c8e1085a 0x22c1268251072e 0x2c241af816d0282) (w 0x50614085010b36 0x1c0401781d105ca 0xd7a017c42d0fca 0x10b43f2816d865e)))) (q (q (q (w 0x744188885483a3 0x844292885283a3 0x1ee44a2863b0c5e 0x1cb415b81fd0166) (w 0x1f14072813f05be 0xbc3b5819b06c2 0xcb413882551092 0x1e0c17f87011212)) (q (w 0x1e7c21687e504f6 0x20aa0e8c74903a2 0x13fc33b859b077a 0x126c05982a30c7a) (w 0x2124017876b0336 0xfb20f9c3ed0f3e 0x1e7c0f98219859e 0x1e7a0f9c02f0ed6))) (q (q (w 0xb940f942198432 0x23020e8c74903a2 0xa1451741f3850a 0x1a141b04223860e) (w 0xc1c38082231182 0xf9c21687e503a2 0x74411188c1060e 0x74621687e50e02)) (q (w 0x7ce1b081f306cd 0x5dc34288c107cd 0x1daa0f9c30703e6 0x2842111c02f0432) (w 0x21543c1827b0616 0x1b342db85cd0a4a 0x11b4111829b10c2 0x1f9438082ef0b46))))) (q (q (q (q (w 0xbc3b5819b085a 0x7443e7828d1092 0x88e429882b0f3e 0x15d40fa83f701c5) (w 0x20ac552883709fe 0x1444292878304f6 0x1b342e685b710aa 0x1f94380829b10c2)) (q (w 0xbc3b5819b085a 0x1e7c176828d1092 0x168c111874908e6 0x1dac10c81d10f9e) (w 0xa6a017c853005e 0x106a0e8c28d05de 0x7d6396879f059e 0xbc42885d710a5))) (q (q (w 0xd8413c88c0805f 0x46c10f421986ce 0xc416b83628237 0x43409080c70d2e) (w 0x2ae062811b0156 0xad2063c1a50231 0x1a1c04581198392 0x269402c80db01be)) (q (w 0x5cc1f081070202 0x441541218e02 0x10ca0e4c72d0fca 0xb6a111c0e70e02) (w 0x36c0a242258652 0xace017841284e3 0xa2428c85ef1229 0x1cb43cf88491616)))) (q (q (q (w 0x7d642881d303ea 0x20ac159845f10a6 0x10fc0bd88de8513 0x11e45148a650e92) (w 0x1c0417d81f5066e 0x112c14481c910a6 0x214450e802f1082 0xbc420882b129a)) (q (w 0x2ac11d41c990a6 0xa440540ab8266 0xb641b182291182 0x11f421f8a130412) (w 0x5ec11180ab08fe 0x26bc3a487cf0f06 0xb9418182ef0602 0x21043cf87010392))) (q (q (w 0x1daa055c853005e 0xbc42080ab1126 0x214a0e4c8e10157 0x254c44441f5880a) (w 0x7d2111c5250bde 0x113442041f58566 0x228a144c0ab005e 0x53c0a584b10732)) (q (w 0xd841b38b0f0d2e 0xba442a42d78302 0x113c41b88530b96 0x7d43f2802f1082) (w 0x2252174c8510156 0x1194047801910d2 0xe841118a750c76 0x1ee414582c11226)))))) (q (q (q (q (q (w 0xc042e5885503da 0x13a407688190ffa 0x97428e80ab161e 0x1e7c0cf88930ed6) (w 0x21040fa87e51092 0x214c1598851005e 0xa2409040199056 0x2f43a480ab015e)) (q (w 0x1e7c0fa87e50032 0x103c48c408f9056 0xb0430f82230c76 0x7243b5808f0f72) (w 0xc042928b0f09d2 0xbc42080ab10a6 0x67c00c882b041a 0x130a00cc79f1092))) (q (q (w 0x2f41fe887b0982 0x16dc36686751056 0xb9442882e90a32 0x1e7c146830b0e92) (w 0x214c18287cf0b46 0x2104055844f05ae 0x643c18701005e 0x29dc42481f50fca)) (q (w 0x11e4415408f8156 0xc2c4298749011e 0x1f94380844f05ae 0xbc42080ab03ea) (w 0x1b9a00cc0190f06 0x1194105402f8e46 0x11c0218430811f 0x10427f83a28157)))) (q (q (q (w 0x140413b4121808e 0x114020800d0006 0x11440008a148393 0x1ac41f581210d42) (w 0x7b600680030016 0x1b8437f8a930e11 0x15d4164825504f6 0x13fc53b83eb142a)) (q (w 0x1ba400c81b7001a 0x72436e802f008e 0x13fc02f41ed83da 0x17e0f684cf075a) (w 0x17c38084f309c5 0x1b8a02fc047008a 0x1a7c3498709150a 0x7b601781b7156a))) (q (q (w 0x2ca20fac32f0b85 0x29b4371420b888a 0xc00586bd04ef 0xbc10586f7001a) (w 0x1b8c1ba853c8513 0x10e422583e91626 0x10410586f70512 0x229c02f870509e2)) (q (w 0x1bfc043808500fe 0x40c0b980c88513 0xc021800b020a 0xa2436c84510082) (w 0x1ac42ec87088193 0x1c1400680030016 0x32602f80c90207 0xa2606488930db9))))) (q (q (q (q (w 0x7dc00680030355 0x11402081f904e6 0x32436e8505008b 0x1ac42ee87048193) (w 0x324006800b0006 0x2c02f82890d7a 0xe7202fc00d0006 0xf2c023804108a2)) (q (w 0x32636c805f078a 0x1bdc36e82770dfd 0xe7c22285050d42 0x2c35e80c9073a) (w 0x11c020800d0006 0x17c1e283cb005e 0x104225839c8193 0x17c1e283cb008e))) (q (q (w 0x13cc00c405f8192 0x6ae27b80188193 0x620fbc4cf0715 0x138c00c42778a8a) (w 0xace27080188513 0x154a16bc4e70031 0x133c0e742e9899e 0xbee27c8018839f)) (q (w 0x62188c4fd0031 0x152c00c41c7838e 0xe2e2a7801886a7 0x621cbc4d90031) (w 0xe2400c439f8a8e 0xe8646480188713 0x621d1c9750031 0x281c00c42a98552)))) (q (q (q (w 0xf865188018877b 0x621f3c9c30031 0x137c00c43ed949a 0xd261a48018880b) (w 0x62207c9e10031 0x133c2ff44138c22 0x109e21380188837 0x6211bc2370031)) (q (w 0x133c585442d92e6 0x10ce2678b0c8863 0x6221fc9f70031 0x133c2be44478c9a) (w 0xd661ac8018889b 0x6222dc6e90031 0x133c53941f183e2 0x11ee267858e88d7))) (q (q (w 0x6ea00cc9370031 0x133c16341bb899e 0x92e267824a858f 0x502030c4cf00c1) (w 0xf443534141899e 0x3400580030a32 0x194435d8261005e 0x3400586b1076a)) (q (w 0xfcc09044838006 0x120c17d83c08243 0x11c0208121002a 0x486001800d0016) (w 0xf044ce81b705f5 0x194406a819b114e 0x11c055868f0d4e 0xbc043808500fe))))))) (q (q (q (q (q (q (w 0x48445186b9076a 0x2c00180430082 0xbec03140ab801a 0x2ac1ee865103da) (w 0x2c1da805f008e 0x1044518003001a 0x52021c1210086 0xc0058043129a)) (q (w 0x10e2258893001a 0x166c1ce84ff07f5 0x17c03f80470082 0x29b435340418086) (w 0xed402186bd0ca2 0x21c04288a7005e 0x34001800b00fe 0xbc105868e805f))) (q (q (w 0xbe001800d0016 0xc22883710081 0xc01786b900be 0x40a001c00d0016) (w 0xc02280030392 0x1b02001c0030a0a 0x16da005c5830b12 0x19dc366800d9292)) (q (w 0x2c150863d10c2 0xbe23c80bd0606 0x1062a483370b8d 0x219a021c3a9085d) (w 0xdaa022c0b30606 0x28d2023c50307ee 0xb43dd405f8166 0x22a016c7a90e76)))) (q (q (q (w 0x8c442e820300de 0x43408f8697079e 0xc241e183cd00ea 0xbfc2ab40638006) (w 0x216001808a80ff 0x220a043c0031181 0xc487408b8006 0x40e00189088157)) (q (w 0x9aa090c0030cc5 0xc44641c98006 0x82e00188dc83db 0x2692135c00311dd) (w 0xc479436b8006 0xb6600182d88753 0x275a1dac0030d2d 0xc34243c18006))) (q (q (w 0x10be001890487f7 0x1c62209c0030825 0xc4f344838006 0x129600188b68927) (w 0x9b2253c0031505 0xc508426d8006 0x130600189968957 0x68a0a3c003028d)) (q (w 0xc07241a38006 0x133e00187c281cb 0x5e216ac00305a9 0xc09641798006) (w 0xe460018390825b 0x87a0b2c00302c9 0xc115421f8006 0x8ee001823a8457))))) (q (q (q (q (w 0x38a116c0030459 0xc0a040e38006 0x7ce00181f28283 0x862269c00313bd) (w 0xc08d42198006 0x46e10685308007 0x8641c8816b0769 0x137402685ec82d7)) (q (w 0x1a742f986610466 0x34c31a863b070a 0x250c57989b701aa 0xa2c00980b9133a) (w 0x34e0db84b50582 0xeec2fc85a500f9 0x13244da80930a0e 0x21a448b84dd0cda))) (q (q (w 0x206c38188010be6 0x4dc21984b5137a 0xb041458013055e 0x1a742bd823d036e) (w 0x1f63b6886f083e 0x137411a80930aa1 0xabc20f8137122e 0x6dc160828b0026)) (q (w 0x17e42d88856826f 0x189c349866d136a 0x1c0c32281370c4a 0xa2c4de80131036) (w 0x2fc3b68433096a 0x17ec32d85288467 0xeec302804f0b62 0x83c04986430a0e)))) (q (q (q (w 0x19b426489b50af6 0x183448b84dd026e 0x1c0c11985f310d2 0xa2c4de80131036) (w 0x6dc21984b50582 0x18ea049c0bf0eda 0x24c30f863500fa 0x67409b407d8eda)) (q (w 0x18ec43785f310d2 0x1c0c03e89430c6a 0x12d416089bd1036 0x10cc069876d0866) (w 0x26f43b6881b0e06 0x4fc050808480fb 0x2b24049c3610482 0xc2c25540a18652))) (q (q (w 0x2fe1a787851156 0x2454167860b0ecd 0x2b4c129420f8e52 0x20cc1fe8abf0f6a) (w 0x4c2cd8435088a 0x8ce00087e1108e 0x18d4437867b0b96 0x67c18082fb041e)) (q (w 0x2baa11ac729155a 0x8f60db891b113e 0xa5a129c7db0d3d 0xbb415043858582) (w 0x52612e81488723 0x4da1ddc20b0b89 0xbfc436443386f2 0x137604382dc89b3)))))) (q (q (q (q (q (w 0x6ac15c80491431 0xbb414d41ab838e 0x29dc394429b851a 0x137e0f980ca8573) (w 0xa82270ca771085 0x43411d44e38bde 0x85e16c83b5042e 0x20fa273c2770b85)) (q (w 0x190c42f84f3910a 0xa2c422877f0602 0x211418084f289eb 0x924154883289e7) (w 0x1ca227bc28b0553 0x195417d84f711a6 0x18ec43488450ece 0x13d441f828b09e6))) (q (q (w 0xaa439444f78efe 0x9244fc42a98516 0x33418888d30e52 0x13e61458013055a) (w 0x111439482491065 0x210c280859b11c2 0x67c27b84f91576 0x21a4422883f0a4a)) (q (w 0xa2c27a84f30c76 0x15415c44f38efe 0x152458084a289eb 0x7162a481c514ca) (w 0x234a15cc2c30571 0x10242db44a38622 0x51c3e585a30b16 0x225c41380bd0e8a)))) (q (q (q (w 0x1a54434863f0d9a 0x128c25a8abd0d36 0x1f8414583010026 0x67c42288430a3e) (w 0x1d9c15c84a3907e 0xafc16182c10e52 0x1dfa15cc77f09e6 0x211442185d90946)) (q (w 0x128e17d88d2857f 0x21143bf883f0caa 0x1d9c113863b10d2 0x21143bf8301057e) (w 0x21a411a8826857f 0xb0c41f88870c76 0x1dfc42182bf0e52 0x280a15fc28b108a))) (q (q (w 0xd940a8882706a2 0x14043f082810b36 0xa5202ac2c300aa 0x5c32388cb0122) (w 0x20cc06a83fd1312 0x1be421a8445026a 0xb0c14580130fea 0x183c02142958172)) (q (w 0x1afc183883307da 0x1f2c45785bb0e8a 0x139c423831f0b3a 0x209c00087e1052a) (w 0x18d433d886f054a 0x2184366863d0c2a 0x149402a87670caa 0x18ec4348301061e))))) (q (q (q (q (w 0x1ca41618845110e 0x238402ac83f0516 0x2f423c8960852b 0x156469805487db) (w 0x21a402a83270191 0xa543b382270c76 0xae415f88450602 0xde40ea40558efe)) (q (w 0x23c45885e70762 0x19ec33b87cb0466 0x18d431e81f310de 0x83c1fe87e10e8a) (w 0x20cc05c8001005e 0x20fc2928445104e 0x4c40987f50df2 0x13fc47a88450602))) (q (q (w 0x7563948925152a 0x209c11a886b041d 0x20fc0cf88450602 0x7563bf81d51086) (w 0x12d429b81af10e5 0xbec2e182b50316 0x234c19a876709d2 0x4c4868a5311c2)) (q (w 0x1543da855b108a 0x138441f877f03aa 0x2bc03c405583aa 0x75608184128317) (w 0x212107c17d1309 0xb341f24233821a 0x3211ac3b706f6 0x1543cd400d88f2)))) (q (q (q (w 0x20cc1fe83ec80ab 0x211427a8152852b 0xfec12685fc8573 0x154185827306ce) (w 0x10b2126c2b90fc2 0xfec12889070282 0x6bc2558367108e 0x74431a886f0556)) (q (w 0x1e6c009824d031e 0xa4c1398845061e 0x15418584a50f6a 0xc2c13682b90fc2) (w 0x50602a82b90fc2 0x87c296852b0ad9 0x93602a830b045a 0x43c08e80c70d79))) (q (q (w 0x39c18583fb043e 0x5043e5836700aa 0xae43f082730616 0xc1433940c780aa) (w 0x50615c87e100aa 0xae43f0830504c9 0xae43f080e500aa 0x9cc043835e84a3)) (q (w 0xae43f08055060a 0x6bc267890c84db 0xd7c187832f0556 0x21bc13680810136) (w 0x1ca405988670c6a 0x9cc3da828b04a2 0xae43f08055060a 0x31c3a283030026))))))))) (q (q (q (q (q (q (q (q (w 0x2b220a0c141108a 0x1f8402a830504e6 0x5063cd81410572 0xa52071cac301c5) (w 0x166c4138435088a 0x1d1442282f30a0a 0x1f2c3cd828d018e 0x31e470860b0282)) (q (w 0x50613a82670109 0xed406f8333056d 0x1f84167872900aa 0x1e6c16087b50596) (w 0x2432128c0c70ece 0x1ed416587e113c6 0x31c3b3879b0582 0x254c271425184a2))) (q (q (w 0x66c28c84f104cf 0x210c23c80bd107e 0x94447b87450606 0x1d9c16787290596) (w 0x209c422879b018e 0x1e6c167872914ee 0x20ca128c0c70ece 0x18f422286770a42)) (q (w 0x20fc0cd82a30b36 0xc0c12880c70ece 0x1ca441380bd108a 0x3c021426d94ee) (w 0x9b2021c389080a 0x1974520426d89fe 0x9b43cd42958366 0x20cc0e283fa84db)))) (q (q (q (w 0xc3c42380d514c2 0x21bc20f83af055e 0x94442288770c6a 0x6dc009805504f6) (w 0x1e6c14580c70ece 0x7140f987ca838b 0x134c05c84ff0f6a 0x1f8452d87450f36)) (q (w 0x9b441387290002 0xaa20e2c055041a 0x2e4187883f1372 0xf043cd83630f6a) (w 0x9ec12880c70ece 0x1ca400087e114b6 0x154106826d104e 0x1d1412682a9838a))) (q (q (w 0x43f0827b04da 0x93602a88270e52 0xe7c1a8840f1065 0x5441fd82ef0f6a) (w 0x324154879b09a6 0x296c0e2824d0f96 0x211439480010fc2 0x209c1288055041a)) (q (w 0x71653b826d0e8a 0x12d4276843311ad 0x17cc31a886f0336 0xd82126c61f0c76) (w 0x1f8447b8a5b0416 0x9b63a28055041a 0x23dc1368a5b14ad 0x1d1402a820d0fc2))))) (q (q (q (q (w 0x1b3456c85b684db 0x11e405e887710c2 0x168c413825104da 0x210c0a9879b05de) (w 0x22ba0a9c845038a 0x71442185a315b2 0x1ca43ae88610d9a 0x2114177825102a6)) (q (w 0x282a136c8270f36 0x1be44198a6307fa 0x1d7406387671026 0x1ca405c82ef04a2) (w 0x1ed43cd882702a6 0x1541368745085e 0x21140e2884314a6 0x1bac1ba83bc84db))) (q (q (w 0x1464278819b150a 0x17cc434826d107e 0x54c394875d0c76 0x1d9c422879b05de) (w 0x210c4138251018e 0x54e0e2890d038a 0xfec1da832b06bd 0x154182821902ce)) (q (w 0xaa60e2890a84db 0xd7210ac21505b1 0x8a2116c215045a 0x1f2a155c30505b2) (w 0x862136c15304da 0x54c3e58055060a 0xabc05585c4855f 0x80c1548847065e)))) (q (q (q (w 0xabe0a987cb00aa 0x71401b80730461 0x54c3e58209060a 0x17ba039c2af00aa) (w 0x245441f851909e2 0x26c04b8073031e 0x1ca40628a9f030a 0x31c3b389bf01ca)) (q (w 0xcbc0e2884304a2 0x209c23c82a9108e 0x54c3e580550406 0x1d143cd8303055e) (w 0x1712039c84504da 0x1403982df113a 0x211c1978055060a 0x9b40a987cb0552))) (q (q (w 0x44c1da835e80e7 0x276c03986bd1166 0xaa44238305065e 0x294c02a81530f96) (w 0x15642281c51086 0x2bda039c30502d5 0x51c06540978222 0x14644a6881a818b)) (q (w 0x31e1ec83d502b2 0x205c06388930ebd 0x175c40d40c7903e 0x224440841138a02) (w 0x10f423680b914e2 0x54e1eb83d50026 0x154089816b901a 0x205c28c81588227)))))) (q (q (q (q (q (w 0xf641ea84ff1036 0x1d7c02a816b02b3 0x207c39080c70226 0x207c0ac88d2818f) (w 0x287c2bd4113818e 0x2c3c02a41598c3e 0x1d7c47080c682d7 0x112c02a40c78226)) (q (w 0x128a0a9c1530227 0x31c17d41c5818e 0x20340a9881e818f 0x71439080c70b36) (w 0xbec2228042818f 0x54e1c482888087 0x7160f68ac307f5 0x1520bdc17b00a9))) (q (q (w 0x113c02a41ed8882 0x5d60ba805484a3 0x152136c3e900a9 0x123402a42a988fe) (w 0xae62458054855f 0x15215fc48f00a9 0xfd402a42cd87e6 0xb7e1fc805485b3)) (q (w 0x152179c44300a9 0x60402a43278952 0xcae23e80548303 0x1520b7c16f00a9) (w 0x5fc02a41838306 0xd76259805482ff 0x1521cfc4ad00a9 0x12c402a43af895e)))) (q (q (q (w 0xede24d849480ab 0x12021eac49b092d 0x126c0c243d78936 0xf66161893e830b) (w 0x8a1f4c2cb1411 0xb0c124402385ea 0xd4616183508493 0x5a11ec2c50479)) (q (w 0x65411140178586 0xfb62ca89ba8447 0xc4a00ec2c30039 0x13b406943138586) (w 0x31e063879281a7 0xfce16c818300a9 0xfd638980010ef1 0xe721fcc071010d))) (q (q (w 0x2244f5439d85b2 0x10160c1836a8113 0x199a207c0c7128d 0x31c5054413818e) (w 0x10b60638606883f 0x19921d3c0c7074d 0x31c5214433818e 0x110e0638a368883)) (q (w 0xc82225c0c70bbd 0x31c4f64321818e 0x58e0638162889f 0x4220d8c0c70361) (w 0x31c0cb4109818e 0xdbe063836e832f 0x218a23ec0c70bc5 0x31c1e9447f818e))))) (q (q (q (q (w 0x95e063825687a7 0x34a00ec0c70039 0x31c09b40d3818e 0x31e063824c826f) (w 0xc6c0b1c09102c5 0x127c49d83510c8e 0xa7431a886f063a 0x104a126c013051a)) (q (w 0x249a14ec37b0cb2 0x604082805d06d6 0x28446c40e181c2 0xd7c0c180868143) (w 0x1e5a18dc3050432 0x49c08343518166 0xa1c052809d06ba 0xd942e1830d048a))) (q (q (w 0xe921bdc18106c2 0x17121d2c45105f6 0x14ac3624481855e 0xcac1d7448b8a5a) (w 0xb3c3b1448d82f6 0x1e5c1bf87250c16 0x168c43e448f8ab6 0x125418d87c6892b)) (q (w 0x1c943cb80b30606 0x1444247827b04a2 0xebc417845f00aa 0x60c1e683ae891f) (w 0x170410586c50ad6 0xd921d7c5c51492 0x60c16f85730b7e 0xebc15f8103010a)))) (q (q (q (w 0x125e561820d02d2 0x21400fc2df003d 0x7a16fc2bf0206 0xb7c2e2820b050a) (w 0x12342478740803f 0x82c2b581690306 0x7c2e285c1075e 0x13fc24b42df9586)) (q (w 0xb7c15c848b0ef6 0x1d0200fcac3003e 0x20bc2d38303038a 0x35452287b085bf) (w 0xe0c4128421019a 0x116c1ac849d0942 0x20a429286550b6e 0x218433d88690d9a))) (q (q (w 0xb3c35b86350c76 0x4c00f8a770e4a 0x1dec41785a305be 0xd660e287c70616) (w 0x42623184710211 0xb4c2db80cf0472 0x1b3418e82ad0d96 0x18d4430886f0c96)) (q (w 0xdfc392860b03a2 0x67c1b287b1061e 0xfec04684930a4a 0xa0456184a71052) (w 0x168c14683590ec6 0x71418587c70ef6 0x156c37887ed022e 0x20bc16f8013003e))))))) (q (q (q (q (q (q (w 0x8e42398108838b 0x1b2c16985b7019e 0x192c366831d055a 0x168c31a886110de) (w 0x1f1c3d883f104fa 0x1fb4187832f066a 0x28b2084c0130de2 0x22d40b480b7000a)) (q (w 0x150c1868179099e 0x170c0e280a30136 0x67c084835f06ca 0xb7c00f820d0a4a) (w 0x23427f882f1052 0xa0456184a70102 0x1252002c0ed0c16 0x28c3e381790a22))) (q (q (w 0xa041af8365060a 0x16fc0dd40b78102 0x2094066838d07ce 0x125400b889b0a22) (w 0xcbc19a87c70f62 0xd440ad80b7061e 0x1dec045874108e6 0x7c076860b000a)) (q (w 0xa0456184a705be 0x13fc417859b086a 0x141bf8724800b 0x28cc0e740058ab6) (w 0x2a7415a814d002f 0x14dc0ac87b1056e 0x20a456184e70b86 0xb7c27f859b0b8a)))) (q (q (q (w 0x7e53b80050ec6 0x82c14284ff051d 0x20a205bc01f0117 0x2dc29b827702b2) (w 0x1d8c00f83350f62 0x163cb82df000a 0x44a00fc30b09a5 0x13fc2cd80b78b9a)) (q (w 0x20bc00288310213 0xd8419480ea800b 0x3ae07e810705e6 0x3f60b781830109) (w 0x5661d583b30a5d 0x14140b7c1130b35 0x60e141806082f3 0x2aba0ddc5d90fb9))) (q (q (w 0xf720e2ca5d147a 0xe0211cc0c30182 0x4c4ab427d859a 0x1d430783dc8507) (w 0xf72147c0e70462 0x18e073810f00c6 0x2052116c3050459 0x24f2031c11100c6)) (q (w 0x255405342cd88ae 0x205415483c307aa 0x21bc124883d059a 0x1ccc56b89430c6a) (w 0x1e941ee80c10152 0x1efc09480af0062 0x21c196832900e2 0x63c10a822d061e))))) (q (q (q (q (w 0x18c10f80e7060a 0x21642eb82a8842b 0x222c043828f04f6 0x25c40a422d860a) (w 0x8544458087045a 0x190c227409790b6 0x21c0cd808d077e 0x2c245308771061e)) (q (w 0x20244278159111e 0x1efc1458013060a 0x1ccc21e8ad70fe6 0x39c05782390f4a) (w 0x18c10f883108be 0xf3440a87f30656 0xfe40944087812e 0x205422b80870312))) (q (q (w 0x18c10f8097079a 0x175c42d4063860a 0x20540d1808790b2 0xfec08e81110406) (w 0x26a410f817b027a 0x212046c063060a 0x8c410183c5014e 0xf7401883cf004e)) (q (w 0x1dc097810f021a 0x1c426e402781ce 0x9c40a81110476 0x18c10b808d0006) (w 0x175c0bd4003860a 0x216442d80311352 0xaac182822b0a56 0x441ee820900ea)))) (q (q (q (w 0x39c00183ad0766 0x18e08f821e804f 0x34c21f8265165d 0x142c11287bf0e16) (w 0xc14115884f031e 0xaac0d287710f4a 0x441ee820900ea 0x39c00183ad0766)) (q (w 0xf5c075408d9062 0x9c031808d0e66 0x1d415580310052 0x82400886cf07ba) (w 0x39c00183ad0766 0x17bc30f4003860a 0xde44cc819c804f 0x15042b340298176))) (q (q (w 0x1f54001874e8063 0x18e177830312fe 0x32a046c1c7155d 0x82c197827905e2) (w 0x25e172836706c2 0x3ca05dc23701c9 0x1072075c0f102c6 0xa0a078c40301ae)) (q (w 0x111c087c1af019a 0x5c415e411d82a6 0x183c13583410686 0x15208fc3090182) (w 0x212097c17f05b2 0xbac49c413d85b2 0x58e146839082b3 0xaea0acc28d02b1)))))) (q (q (q (q (q (w 0xdf43d2417f8666 0x11c01a82d48313 0x68e2198488806b 0xeda10ac5e708aa) (w 0x2f446842178766 0x13044bc421f8aee 0x263a112c33306d6 0x5ec186422b8b46)) (q (w 0xba116c36506be 0x7ae0c781eb1572 0xd92118c3b305d1 0x29dc3c2423781fa) (w 0x175c3c342398e26 0xbec2cd423b8472 0xa3e19a85c484cb 0x1dcc04b82c105a1))) (q (q (w 0xaa628c85cb0f12 0x94419a81c506f5 0xaac2e587888557 0x1dcc54286910d3a) (w 0xaa43ba80e108d6 0x8ec128855b0302 0x1c4c470875109e2 0x1e0425a82390f0e)) (q (w 0xaae2ec87868553 0xaac3bc82a904c9 0x1c4c11c823b04a2 0x3b41fa877a8473) (w 0xafc2e2423b8472 0xaa619a89e30206 0x1e14155c4ff02dd 0xb940508aae8577)))) (q (q (q (w 0x18fc43b82a30196 0x2e4069869b0eea 0x1dec167842b0cda 0x1d443c085190ee6) (w 0x44c2cd850505f6 0x8ec11c86df0576 0x6dc14140a18f0e 0x1e1c2eb80a08477)) (q (w 0xb3600e8a888577 0x25dc18184df0e6d 0x2a2433c863f122a 0x13fc2cd84450efa) (w 0x1e143c380a10856 0x2e407683f50576 0x8e416781d30ef6 0x10f416642d18ee6))) (q (q (w 0x2843c389f5059b 0xb443a88ab70ee6 0x8e43bd82bb0f0a 0x1cdc0f5827e85a7) (w 0x124c15a84a70146 0x1e2419a868b13c6 0x140416987750b9a 0x1dcc16887511156)) (q (w 0x1dec00083f5087a 0x8e407682bb0f0a 0x71a050c7870142 0x89211cc1af13ca) (w 0xd7a0e3c1c70622 0x2b8c1ae40938126 0xccc1b580a5025e 0x3841b08367066a))))) (q (q (q (q (w 0x792097c18104a2 0x104a00dc01b0042 0x17e2010c59f0b42 0xc5c15641e58812) (w 0xd7415f813c844b 0x41a09ec0fd073e 0x82a13fc2510302 0x7b4157848107e6)) (q (w 0xaee230847e855b 0x20b2168c19f0999 0xffc23f42d3800a 0x62442742d58802) (w 0xb7e05984d88313 0x212178c4830955 0xd9c1a6814b0486 0x172c3d1414b86c2))) (q (q (w 0xedc2aa839c862f 0xeb41d980e906e2 0x73c174800f000e 0xad4127814d010a) (w 0xcd44638a450b8a 0x14140fb83170f4a 0x1202003c7a10b36 0x25f43d083350bae)) (q (w 0x1e8c2cd8a51000e 0x21d405040078f42 0xb1c0fa83050a6e 0x175c156400f865e) (w 0x1e843d185cb0f4a 0x5f402e8a7a81d3 0x170c187820b0562 0x2a1c19185370e2a)))) (q (q (q (w 0xa4c30286430d3e 0x12d40db85950b46 0x17400780ca80bb 0x14642e583fd0f4a) (w 0x13a43d087a30f2e 0x166c3ce85050ea6 0x166c52880e90f32 0xeea003c0070f16)) (q (w 0x2a54003400f87e6 0x1761a082da800f 0x1e8c2cd84ff0435 0x6a2003c0070f1e) (w 0x96454940e98392 0x6a618280a082fb 0x29dc3cb80010e29 0x2b0c1a481d48393))) (q (q (w 0xadc43a878a83ab 0x17142e1814d0a6e 0x28410587530a4a 0x9ec14281030502) (w 0x7243c781d50f3a 0x8ac3c641f58f46 0x5dc17283050e72 0xedc1b2835f02d2)) (q (w 0x144404087990b7e 0x74c55583ec82d3 0x86c494898c8437 0x1e2c3c685a30526) (w 0x17141878335065e 0xfdc2ba857302d2 0xff456181f5094e 0x1e5c3cc87150f46)))))))) (q (q (q (q (q (q (w 0x111453b84ff0226 0x1e3c0ea84b5086a 0x5a6003879d0392 0x29120e4c231076d) (w 0x5a456a41f5829a 0xba40a6821682d3 0x44c0b487a2842f 0x2dc0034169800e)) (q (w 0x1e0b487a50f46 0x6ce25e81b30e79 0xe7413f80a913a1 0x6040428555020a) (w 0x55440740a984a2 0x1541cc859a82ab 0x2a9210dc251020a 0x62115c28d05da))) (q (q (w 0x23b430441c7838e 0x12d441783fd0172 0x216c42685a9033e 0xa341728593066a) (w 0xd944d883fa8463 0x2384398823104f7 0xe3c0e381ad0196 0x562118c007022e)) (q (w 0xa0442b884d103a 0x1cc41c780070462 0x6b4065811711c2 0x7120d6c4a5038e) (w 0x32c338885b0d3a 0x5e411585770ba2 0x12d4275882f0c16 0x1c2138593109a)))) (q (q (q (w 0x71e0d6874d11c2 0x54424280cd148d 0xcd44f185c5148a 0xdac0ad84ba82a3) (w 0xff40a8818302f2 0x182c2cd8435105e 0x2cc0e388570502 0x109c2c9874d000e)) (q (w 0x60e4708731035a 0x216c0c184870225 0x10d441783fd02a2 0x215c2cd82810c16) (w 0x1cc400380b3038e 0x109c2c9874d11c2 0x1d320a8c505035a 0x74172857705e2))) (q (q (w 0x1ef442d87a30626 0x10d4470873102a2 0x60e282859b105e 0x72c29f80c50e99) (w 0x23ec34085f70c92 0x3544178183090e 0x166c398860b086a 0x1f243de850511c2)) (q (w 0xa22062c41902a2 0xe2417d83a1021e 0x4395410f888a 0xe0c117891c82a3) (w 0x10e406a8289000e 0x1cac0218835163e 0xa940e988290946 0x7740ed84e9035e))))) (q (q (q (q (w 0x10e448e4183836e 0x1cba0d6c0d50172 0x20e456281ad0946 0x54c003882d0706) (w 0x6bc15283a30512 0x6dc0ee81db09d2 0x3a0c1c18309e2 0x2dc399400f8572)) (q (w 0x166c0c184e911a6 0x13a4469873109d2 0x213c2e787e2816f 0xca0d6c18309e2) (w 0x3b40c181ad0372 0x13a42cd4183816e 0x10e407941ad8226 0x10c41a41b981aa))) (q (q (w 0xb4a0dcc8290372 0x3b411780b909e2 0x9428b806c838f 0x12dc30083790996) (w 0x33c220842d0362 0xdb407a815f02b6 0x118407b80f3082e 0xf427882d3087a)) (q (w 0x2dc07681dd036a 0x18f433b86150306 0x75c4a1863b10d2 0x18f430a81b903b6) (w 0x6dc15281d31286 0x3b40ee81d703b6 0x2dc0e381ad016e 0x111441a40258306)))) (q (q (q (w 0x96012800680db 0x70205bc32b02a9 0xdac1af40f385d6 0x396072836481eb) (w 0x18ac4a2801b026d 0x66c352863f0c92 0x6fa00dc1b70af6 0x8a4050406380c6)) (q (w 0x3e609d80f881ef 0x2ad209dc2030141 0x149442b415584a6 0x145429182d48307) (w 0x168c14688af0bf2 0x19c40c981a10026 0x2b220d6c6750d9a 0x2840d680cb060a))) (q (q (w 0x238439741ad833e 0x15dc04c88388363 0xafc12080a88373 0xcd414789e3056a) (w 0xbec07081f70302 0x32a054c2510b36 0x130c050828d0752 0x2a442c859d06e6)) (q (w 0xbec41c84b507fa 0x9442cd818101c2 0xbec470807c837f 0x1eec12881c18b36) (w 0x11e40df41c79096 0x1db442b884b0606 0x2f408b81c711c2 0x215c4c3802e837f)))))) (q (q (q (q (w 0x1cc41c80a1086e 0x18fc0b180cb08b2 0x6fc05e81b90cf2 0x1f9c470876d0336) (w 0x11440e041b99096 0xbea0e0c84b037f 0x7043dd41c780fa 0x37408041b98372)) (q (w 0x3760b980c10892 0x173442c8987017d 0x2e423682ef092a 0x215c0a380cb05a6) (w 0x1d2c0bc80ed0c16 0x245445581ac817f 0x109c30584b509b2 0x19e431f83d90f76))) (q (q (w 0x3b41a788010e06 0x212c08b82d30172 0x20e20a3c0bf0606 0x2fc0a3852111fe) (w 0x6c43d0885705a6 0x215c2ed8178817f 0x96a05fc0bf0fce 0xc240504147809a)) (q (w 0x6c618580a0835b 0x2820e0c2790141 0x69405041cb84ea 0x75e29680a0834b) (w 0x69a0edc20d0619 0x1dc05041a7841a 0x776106828680ef 0x282101c2730141)))) (q (q (q (w 0x824050407580ea 0x8a613480a08413 0x282102c2050141 0x25c4050407180e2) (w 0x94e4e580a08463 0x28212dc3b50141 0xf0405042698cfe 0x9d621780a084e7)) (q (w 0x282037c06f0141 0x25bc05040e781ce 0x4600880a084f3 0x297a143c2bd0141) (w 0x2b3c0504289841a 0x4b609680a0855b 0x282158caf70141 0x273405042198432))) (w 0x57b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,9371815286988483043454),(2,16174817364),(3,52),(4,128657491853412),(5,309517654213071936775535353876),(6,7708157486397265575727470345429012),(7,1148538315999813728),(8,8043699253276222578732),(9,974901),(10,1080952980809744496),(11,529890931286154190801725481063),(12,104465886945382),(13,18278994567687548562168106983654359046),(14,103064173140964010541621273),(15,106115154419869),(16,1783494180170465346),(17,11363649248705267540013),(18,57728051781671),(19,20771378191898561837303293966025039908),(20,7221379649562506696173298448048133),(21,13208945173718607781929),(22,6936795488423919403036),(23,37782916756040582982565917),(24,500956458844291995273170048441107347800110),(25,12885819456),(26,72845086326153851257888901),(32,1148550411030372527),(33,968373986718318694),(34,93091900048576693099798553),(35,1085476375002161297),(37,732894659248524229666949767173),(39,1188963496839159812),(40,7951551351285401217082552576319507),(42,999917878492004448),(43,8322031641),(46,1148521271623278762),(47,693275741697817796392014520342),(48,9372031453723014340711),(49,1143983582973763637),(50,742796666782169733297973993489),(52,742798178566701107933872422941),(54,14563442774),(55,4219248810406530738278445800792108),(56,86321394720812),(57,106115422855321),(58,86321126219820),(59,112710479093804),(60,93091900251240875354857492),(62,594261997873940945180517916725),(63,93089354384378223936118804),(66,11678236816),(67,139654083887201),(68,1080961228892078239),(69,1148550412104114367),(70,869297544702009446),(71,12544348970109601751060),(73,869299194304979095),(75,1148524018589999165),(76,118210453495961),(79,195720318050340),(80,1409068),(84,9408708772935738007648),(85,122607426191521),(86,2109620692288900978903601092263956),(91,8634071608333704101916),(93,1148524018657337446),(95,16107511920),(98,869287645137346647),(99,17115859179570214619289734994890784774),(100,16175145062),(101,1523770),(104,3813588059175486950821527250347799596257820676),(105,2089338278755760747854397173866502),(110,968380033294082195),(112,7969961819877565210720),(113,1148550410560610448),(114,869299193499730073),(115,102815277228076),(116,596752992329477277711489810572),(117,3122235010845991046696866956687952678718963718),(119,732891939054749636707565772808),(120,103367511432038939214929939),(121,279805582444859064885677801517),(122,869298094457880720),(123,6936768498718703976492),(124,11437409198454539198495),(125,871539107576435633693464436761),(126,106114550341728),(127,139654084427901),(129,132504104607902),(132,16174276733),(133,386607625975242043657965721357663156207634),(135,11437949655698658222133),(137,1777760),(140,104465886994595),(141,16108068909),(142,6288121448413599198252961551015989),(143,9408681745840482754707),(144,131403519107230),(146,1866199586675567109018904686927892),(149,111229993457179255739383856),(150,66497856896835771717287980),(151,869298094457692256),(152,105015911309436),(154,84628054283738580041015316),(155,3457018417376734261552372058804909469046194180),(156,1080956273908129837),(157,102816082649132),(158,9408830388270102069344),(160,97318390276254),(162,65893578467996486855745682),(163,732891937394493123879929847825),(164,732894659248524234065264844838),(165,76773910835520401222926487),(168,83569595293761),(169,127557778587750),(170,38387564200851425169088550),(171,693273020434064475570141560849),(172,34155954888288459867660308),(174,7221280614359363798183568682098724),(175,693275741697817789794676277265),(176,89464680070537568997154854),(177,11363460090922572947476),(178,95668317429913),(180,2089012),(181,15570509920),(182,1148524020469555376),(183,1900640),(186,88521223381088),(188,1384544),(189,106113677893728),(190,309516143387735213080484061222),(191,869295344537821337),(192,106113677860960),(193,1080925490535768109),(194,5940563246247708852321),(195,124825206662251983023669283),(196,13135225826739491946599),(197,93092785803065894617129005),(200,13134568226422339739683),(203,3991987215448883082575401922032945063151058948),(206,107598235323386772274356229),(209,311992929976338370547667189790),(210,92919806599212),(211,11275640877),(212,106115557187628),(213,46527868366325788954176555152228687892),(214,103916399468588),(216,106115556941868),(217,886403455877045606638934106147),(220,72541194385014197410242589),(221,105561505800276),(222,9924807708507631837218),(223,72541194385022994912567349),(224,106114751537196),(226,7261734045864904258626349540630626),(227,594281644984585551556723007541),(228,594283460402916228907601289313),(229,97318121644076),(230,819750800968704162),(231,783718705347706983),(232,11363757331797856657444),(234,140203907358822),(235,132507057627180),(237,103916332351533),(238,8855234388183416438829),(242,1022575349041095358548436992021),(243,49185817240703335576666008633961947174),(245,328066765209797651046102031148853808767005),(246,14564384864),(248,1148550407942971494),(249,132504104689821),(250,1148540513479483551),(251,14362927207),(257,106114751733804),(258,129204361715756),(259,267426182052009765736313929769),(260,129205167022124),(261,140200686117008),(263,7969862727489610219665),(266,462804956503583053925042784675061964193812),(267,594283460402916228907131527265),(268,869298094726185004),(269,999887088475357280),(270,1866197110794676863501413281636372),(271,240186664894157129163659837469),(272,32644797613773472336879657),(273,2535558722513401578516302172364841),(274,767558490066943363399410769942),(275,11363464595622852927529),(276,106114751782956),(277,29319661241961990626648093),(278,7121298998647481270368),(279,83569595031573),(280,66497856761725583470239788),(281,842268798367260816),(282,3542153209055784599556),(283,869299193499730016),(284,886420382720331309042683936869),(285,93695551301644764466978838),(286,279805581116707001827514982436),(292,11437373172956055117849),(293,131957435752551),(294,970198122775876282683779002212655373706493958),(296,14563876960),(297,1058450378654703660),(299,2292174755704602402217194485432326),(301,106114751643692),(303,11363649245406799765549),(305,2535581006038903666561891715924009),(306,1769574),(307,2535568626940742411780187117355028),(308,7010605007460470063148),(309,140200551866512),(310,14027432032),(311,90170892574759),(312,539800194809827227470369333399),(313,869298094457749548),(314,1148524020133765164),(315,140203907735654),(316,66497819985333225721593900),(317,7121298996998213804189),(318,72846340916446987921260640),(319,869278850655256672),(321,11437233557519181594646),(323,463042168869555217831149330476),(324,131403116503085),(327,140202632290487),(328,14647012061241271173124),(330,7951590965366732203787685978251299),(331,34155954888286810734436393),(333,11363460092572981297181),(334,32039855012065095621033988),(340,9408924951217221927008),(341,1974368),(342,1058449279075696684),(343,140202699579488),(344,855786744074944556),(345,130857454321766),(348,140202699612256),(349,3791270979592454923379585587350416290236907524),(350,1058450378587349036),(351,140202699120736),(358,37782510923167361879416857),(360,107598382910851808959569965),(361,12952928340),(363,130855172620390),(364,14026940512),(367,93091014604860054992822297),(368,90673421260580225223573545),(371,105565599014965),(377,119311441272928),(381,1908838),(392,15637749862),(397,869297544232280160),(398,93696104717478324525588505),(400,14462819345579271913478),(402,14020088505352952971324),(403,122610110439520),(405,121510732996704),(408,1049406888602738713),(422,1144019321196298385),(424,46181434728469),(425,140203773485158),(429,93091014735466093991051269),(430,990910679237263456),(437,106115691372688),(439,30529029805961730265759748),(441,309521885859327508242703425577),(448,72846340916446987921522864),(450,34155954888286260844404777),(451,21878325319),(453,140203772993638),(455,869298640253190172),(457,17047404663),(459,131407277252710),(462,7969885260330617077856),(463,999920078052130912),(466,936856484901355622),(467,1837526928123854914),(472,15237582615918338859061),(476,13134550210374026240036),(478,732925490251341516392664211492),(479,1032469801304868079467978063892),(483,309515538777341526818572050452),(488,32644797613767974376046633),(489,33853834064321745101799440),(492,11363577188362450542617),(493,972865490979594373),(495,108203546837467422882455593),(496,6004182572261129206313013622415396),(498,1513262256791060496),(500,11363649248705535975465),(503,35666521794937142445768711),(504,102266795630643),(505,999917877485248608),(509,106114550341789),(514,869299743725199456),(519,163424709612943488351884935172),(521,1783483732595408962),(525,14564253799),(527,51343216404663848929828644010869293062),(532,93090424349583742737874973),(534,1765436344710070278),(536,131952670482535),(537,1769972933713297474),(543,15973269606),(545,7971868421699069449160649796501540),(547,999917878961684582),(549,4605269960899894192796785007392835296508821508),(550,94019519832167),(558,729669461565677692),(573,7010609527556194762855),(574,2804112281281264459785),(575,262470491963644302907209203716),(585,9408708772937080316061),(586,309517654212945821692049399828),(588,1144036915530088606),(593,1253478),(595,1148524019664142480),(608,106114751733918),(610,1603340847951945795),(618,13208400238713586335751),(621,92363339309096),(626,16106922049),(646,1085497264380911761),(649,13134590746069945851940),(656,12544348967910376710169),(670,257522056795314166893839196185),(690,92367298699289),(700,56826413320329801267052684),(712,1032469801304868081667202785300),(740,309514631529484421643058454564),(743,1040449),(745,70729687574825176061419644),(752,13134563722822712401961),(754,105565330546729),(756,26297272802366881110859801),(761,3481897),(762,3514653),(764,15237560108916392214578),(769,972895729294188692),(772,15938536383717355175986),(773,11342643257),(775,855787295844049043),(778,3514649),(780,12282282143),(781,3350811),(783,11363649245956488470569),(784,3481969),(785,732917933985353553754569646116),(788,93393356740225405496360968),(789,3547433),(791,3481901),(792,3547437),(796,93696104717478324525719593),(799,3547445),(800,19607897928538539447156311339269521416),(808,89070240825444),(810,13134644787066249257001),(811,999917878961954969),(822,13134568225872584024105),(826,3449173),(827,3514709),(829,3383639),(833,1787984032748314628),(842,3449189),(846,3383655),(856,864780198695960640),(859,11363460092572981370921),(861,89070240825468),(868,1032479775680781190503667769380),(869,11437260579666835972134),(873,3383679),(874,11437260579666835972118),(885,107598382910851808959569961),(889,756690502862282780),(911,1080956277935153192),(939,7221379652282700511306904238661652),(942,93090424327067394069930009),(944,842273747243344016),(968,124826092412248034099478578),(970,106115556941882),(1004,1148521271623344298),(1031,128657491853436),(1071,3416373),(1072,3449141),(1075,11363464596172743024660),(1076,3481957),(1079,3383607),(1083,11363757331797856657428),(1084,2089338271804474187570574700912676),(1085,37782916774040687840886804),(1087,29319661241962540315353113),(1091,93091900251239226087456813),(1104,309514329408786544171376091161),(1106,725163659357847616),(1108,139654084427902),(1111,114852565098906732856778781),(1119,93090424327065744735379485),(1121,11400556267445663858724),(1122,65289668996545128644722841),(1125,250090487439994155861417541637),(1126,124826092412245835076223026),(1127,12618577296968697438233),(1132,106115422937238),(1136,1384601),(1138,107598567396306946577735716),(1139,103366643630143),(1140,1143983578678730797),(1148,13171245515396144840740),(1153,11363487115820214427684),(1162,93090424327065744601022489),(1165,93695551328666912121307177),(1176,70620125911257603697572019847469375529),(1178,267426182051991750787713015844),(1181,93694961032856553415655449),(1186,11363649243207575085076),(1196,1531272257522393108),(1199,13134568225872583958569),(1200,1866199586675567109017255218135060),(1202,13208400242012188368963),(1205,106115153477655),(1211,11363757331797655191572),(1213,1974487),(1217,6937178360349613552960809038684182),(1219,131949784834093),(1223,2535603290470288584192343247396889),(1230,25691703047370651400871958),(1232,92362533871653),(1233,2535568626940742411780187318820900),(1237,869298092914172041),(1238,107599010140682712871411717),(1241,36264736058833528279646932762868325934935270539268),(1243,2109509264084285687177835008262164),(1246,131952670539813),(1250,837755300986986549),(1251,756688303839027224),(1252,140203907702974),(1255,131949784760385),(1262,7221300422609028972433430093930532),(1265,1148524020133920928),(1273,14563639382),(1277,93090424327065744601137177),(1282,93694961032858202750246937),(1286,11342413920),(1297,10330573028832560971783),(1315,19608019702233996458672799008914849812),(1317,11400637341584805478450),(1322,1148524020469522592),(1324,12544200349122673451028),(1334,250093207596888775321025060889),(1338,2535581005432928105724484832796680),(1339,1974425),(1344,732891937394529156525843619848),(1346,107599010140683813456879657),(1348,102763306790158905553362969),(1349,732894659137843769623208861734),(1350,819738703387107381),(1351,886437308456641222540566257762),(1352,140200014782623),(1354,1974488),(1355,100066833236025),(1356,11400511223751936237593),(1357,1148537216421052599),(1365,100066832883737),(1366,13134590743870720876589),(1367,106115422937254),(1370,13208440776058035019814),(1371,16175005865),(1374,13134644792563942072356),(1377,140203907358895),(1384,13171524772660922433586),(1390,15906414724),(1393,1144036915731415198),(1401,31133566412661804620914708),(1402,4868228948904424037910171093377060),(1408,1085498367650930864),(1409,37782658519623655907237908),(1410,107599010140684363212816420),(1417,972895181216448648),(1418,1071974373085733030),(1419,107901130937641026630336562),(1438,139653614125096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2267088 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2820a0c1410141 0x834044407380e6 0xb1e3b080a08113 0x28200fc01f0141) (w 0x47c05042d58636 0xe00180a0823f 0x8b20c4c20d0311 0x3a4050420d841a)) (q (w 0x96c0a7821a8143 0x5460a887e281d3 0xfdc0f8802b0ae5 0x544414402b89fe) (w 0x1004058841082a3 0x86e05f876c8163 0x43c39782cd1071 0x86c160859b08a2))) (q (q (w 0x1f417d863510de 0x20e2116c84b017e 0x1cbc16682e98086 0x2fc425807d054a) (w 0x8b404b861e85e3 0x212c03e82f10176 0xcc16980bf0436 0x173442c87a10bb6)) (q (w 0x12144c140978bae 0xadc2e28a9b019a 0xefc17d867d0b36 0x1cbc21e80b9059e) (w 0xb4c236821b0946 0xcc19a87a10026 0x1d2a05dc0bf137a 0xffc13a83d301f6)))) (q (q (q (w 0x12540928b030a2a 0x7140af80cb05de 0xddc34f86130d12 0x2e4167853d077e) (w 0x11b4400821b087a 0x1e5207dc4b50026 0xc041b98a550b46 0x6e43a5827502e6)) (q (w 0xa3c24280fb0e5e 0x212c4de80bb0862 0x11b43d080bf0436 0x25c3dd803305a6) (w 0x17342ed85d710b2 0xb94181802c812f 0x24c41fb80e28177 0x2a243d984450086))) (q (q (w 0x18f431d84ff0cee 0x66c07682cf122a 0x29dc38b40fb8eaa 0xcc16980bb01f6) (w 0x2b7205dc7b70f7e 0x2042868047006a 0x2b0c20d84a7006b 0x2ec1408ab703aa)) (q (w 0x612023c0330f7e 0x124c20d8a91006a 0x23840ea89e31586 0x61205dcab70502) (w 0xadc13d8365027e 0x6ac03088e106d6 0x18c05c85910c26 0x1423680bb0e66))))) (q (q (q (q (w 0xa0455b860b086a 0x186019804711c2 0x2e4236821d1079 0x1ccc0028445059e) (w 0x213c0cd8a77152a 0x5a05dc77100c6 0x7540fa82b51586 0x2a5415b85c51536)) (q (w 0x2ec00bc33514ee 0x11e019804700c2 0x18641a887f0e55 0x5a411788771099) (w 0xb2448d864310be 0x32c149830f0e56 0x7c419a87b7065e 0xd205dc20b14ee))) (q (q (w 0x1da455b81d50836 0x2ee10583370176 0x1d1c0fd81eb03f1 0xfec04d80a3000a) (w 0x129c426843502d2 0x2adc28083651586 0x1114030409b8176 0xd7c11b82e5008e)) (q (w 0x2ec1a785b90ab6 0x1b2051ca77000a 0x6dc4d0899d01aa 0xb3441a406d8ed2) (w 0x3ee2e282b90922 0x32613b80c91601 0x13fc0eb83eb0ae9 0x1404d872b00da)))) (q (q (q (w 0x102036c0c914ee 0x1edc15480a3064e 0xd3c2dc855b008e 0x3ec03680088083) (w 0x29dc39580050082 0x135a020c0bb1392 0x22841c1869f0b0a 0xc041cd846d0d92)) (q (w 0x75c1e5813d1342 0x15d429b85490a22 0x13fc1f583811602 0x3ec00480c9036e) (w 0xb3c00980bb1392 0x1da402080050e56 0x8da004ca770136 0x156c00480471586))) (q (q (w 0x213405d834f0b72 0x66c069400982d2 0x10605c8af3007e 0x6a036c08b0b85) (w 0x22e27680410dae 0x44c09e800f04f9 0x11c3de400f89fe 0x1a4434e802b0137)) (q (w 0xfdc2ba85110cda 0x16e42ad84a70012 0x13fc0368277069e 0x2b0c00781d3002e) (w 0xb343aa400982d2 0x5c38887650ede 0x25ec25381f7006a 0x29dc007800502d2)))))) (q (q (q (q (q (w 0x2403682771586 0x1d9443f87108013 0x16e42ad809a801f 0x3c160808a802f) (w 0xd84172801700c2 0xadc53b800502d2 0x171405582bf029a 0x40c140820b01c6)) (q (w 0x14dc13b8009050a 0x161a78ac300da 0x1cc2004c4ed0035 0xaac2ed800f80ae) (w 0x156c0028033002f 0x230c1f4400594ee 0x1dc200dc4b50336 0x1494017402b91c2))) (q (q (w 0x15e1778006806b 0x10b2030c0d90449 0x940da80ef0122 0x21bc16286cb06ae) (w 0x194c31d85f30c6a 0x132a036c61f10c2 0x148c1bb8475064a 0x5e53b80168117)) (q (w 0x342048c00510b5 0x182433d84b50972 0x16a431a863f1196 0x7c06586b7051a) (w 0x156c00b803303e6 0x291a04dc3fd059e 0x1d340ad822b12d6 0xff405c87bd0136)))) (q (q (q (w 0x20bc21d848714da 0xb3c38388051076 0xcc00280070726 0x25ec048855b002e) (w 0x20ea048ca770e62 0xcc3b780c512f6 0x2134048855b002e 0x26e08480918556)) (q (w 0x20f400382cd008d 0xaac169809b0e66 0xcc53b800512f6 0x16048855b002e) (w 0x5e05c82c30499 0x21dc0ca80030fa9 0x2a641ec40038546 0x5b2048c485008f))) (q (q (w 0x1cc4e2409b8352 0x25c3a640a38602 0x1404b40ab800a 0x31610182d48177) (w 0x1d1a055c0ab02f1 0x143a589c504c6 0x1cec14580ab0e6a 0x1d2c2ec874c8193)) (q (w 0x1d3a068c73f000a 0x34e002874b0b96 0x34400280970151 0x81c25140a981a6) (w 0x2a439d82c10516 0x146405587350146 0x1d1c06880050e96 0x166c05d81128147))))) (q (q (q (q (w 0x26a06cc2fb0153 0x32449a829704aa 0x1464379873b01b2 0x34406980050e96) (w 0x28c38782cf0e8e 0x32a04dc0ab0e6a 0x1a7431f81c503a2 0x2a1425a86910d36)) (q (w 0x5ba064c4f10026 0x3242eb80d985f6 0x28c38782cf0136 0x1d1c37980d101a6) (w 0x143a580ab0e6a 0x1e4204dc74d000e 0x66c14d40a38b56 0x28143e940ab8196))) (q (q (w 0x26a064c7311076 0x65403440d182f6 0x2f4133406984ba 0x2162069c30308f2) (w 0x1445440e3800a 0x62417d40fb869e 0x25c081c1130b36 0x1fc31d886910b6)) (q (w 0x1e9416780050166 0x13a4069884e8213 0x147c04b816b1062 0x6542ad87a510b6) (w 0x38c08487330f4a 0x62458b884e812f 0xff4002816b05f6 0x1f5441e828d0b46)))) (q (q (q (w 0x4bc128830701c2 0x216c3d287eb0026 0x20c407d80970136 0x18ec434810281c7) (w 0xb3c42d88e90006 0x2e43f580050f4a 0x3ec04b809b1062 0xe3d280e30e66)) (q (w 0xc043c005010d 0xb3c1fe81248007 0x9440f68733107a 0x99a04bc7a5086a) (w 0x13a4427819b0a32 0x18c00288590b36 0x24c46c40e38f4a 0x1f5455783290352))) (q (q (w 0x2f423c80e3012e 0x3fc00f809b1062 0x1e94002885b00c6 0xe3df80870006) (w 0x24e00181790ee1 0xc00285d70435 0x216a001c85b0126 0x1e94001886700c6)) (q (w 0x18c28c800c8127 0x216c00288590f4a 0x1dc2006c7a50172 0x66c0cf87d5018a) (w 0x146423c80d3092a 0x3421e885b00c6 0x18f443086cd0cee 0x2e400288590126))))))) (q (q (q (q (q (q (w 0x213c00087eb0f4a 0x20f4048839e801b 0x99c22f80430226 0x213c28c8a850336) (w 0x1442c82a50ee2 0x1fac0bd80b901da 0x21a4006809b0002 0x1e9403183d90c76)) (q (w 0x21c42d81790006 0x2cf410382fa801b 0x1e9403180030516 0x5ac00288590a32) (w 0x216c0068733010e 0x6c404d400d909e 0x36006883080c7 0x216c00684e90151))) (q (q (w 0x1ccc160802a801b 0xc3d2800d0586 0x36002882c8007 0x152015c5cb0005) (w 0x32043c35d15c6 0x22048c82f0056 0x1442540098582 0x213404bc5cb0127)) (q (w 0x1262071c0030153 0x1541ae81db0656 0x4bc0708aaf02fe 0xf7c2b387bd07c6) (w 0x604282876f04ba 0x1a4434e8155035e 0x14ec55686950d5e 0x1474003859b09d2)))) (q (q (q (w 0xc2e787e901c6 0x26ac08040fb84a2 0x187c05782e5020e 0x3ec17d40ff928a) (w 0x26a07dc2510b36 0x172c07d410382ea 0x52c07440fb8006 0xac50640e986c2)) (q (w 0xff452581628213 0x3841c7883b017a 0x14ec00487bd04e6 0x1c1c00980ed096a) (w 0x66c14685a90302 0x32c08482fb0ede 0xac3f4859b00e6 0x1c2e7825101f6))) (q (q (w 0x1744001809101c6 0x173412840098006 0x20416c80868057 0x215c2e6802b02e6) (w 0x1f9c00381b90136 0x24400485cf000a 0x71c3dd40818006 0x1f9c05f836506d6)) (q (w 0x257a043c5cf000a 0xa3417d84b515a2 0x90c1b083070196 0x2fc10d818303ba) (w 0x20e41fe859d0026 0xac2cd8081010e 0x6e404d817310ae 0x173c00287e7000e))))) (q (q (q (q (w 0xc04880e30012 0x6c400f80e881f7 0x20404380fb00e6 0xac2cd81730b9a) (w 0x1c0dc809b10ae 0x243f3809101c6 0x20600185cf000a 0x52c0a7807d088d)) (q (w 0x7c12d83610f76 0x5cc05f80730362 0x6e404d88570056 0x38c2e787e7000e) (w 0xc0488009000a 0xf6c00a401f8102 0x774120823f031a 0x2fc043801f034e))) (q (q (w 0x215c015859b02e6 0x6e404d80dd01c6 0x1f9c0408091000e 0xc2e780050012) (w 0x2bc22f8266802b 0x1734180810706ba 0x70404e80a50306 0xac2cd84e902e6)) (q (w 0x1f9c0dc809b10ae 0xd3200fc5cf000a 0xd9418385cd01c2 0x20400a801f06ce) (w 0x5cc05f89bd0056 0x1c0dc809b10ae 0x38c00185cf0fce 0x5600280090122)))) (q (q (q (w 0x86a015c19f0069 0x2062e58035800a 0x2132043c3d10edd 0x1da2048c7e305f2) (w 0x37610d876f157a 0x3860a081a501ed 0x1dba043c0870f79 0x2da071c7a31502)) (q (w 0x2c4b040b7822e 0x2e05c843907fa 0x1cba074c5d90e61 0x145c26340f7800a) (w 0x2d41a840fb896e 0x11d429185b68213 0x1cac27880d2825f 0x1439787110e4a))) (q (q (w 0x4fe1808226827b 0x190205bc0b70135 0x35421c899d03be 0xa2c01282cf0172) (w 0x1cac278872e8283 0x536099809a8297 0x6440c381d90421 0x66425c82010532)) (q (w 0x556059807e829f 0x20ba0adc2af0005 0x57e002882d0bb2 0x1441681bb105d) (w 0x17609d805c82d3 0xa1a0b6c1ad0135 0x183c19d833d02ca 0xa0c3724175835a)))))) (q (q (q (q (q (w 0x139201dc03b007a 0xbe4007403d800a 0xaf4135801482f7 0xbd41a782e702f6) (w 0x10fa0bfc2f70136 0x66c048418386a6 0x73411e81828123 0xc3c152828b0696)) (q (w 0x20c0508857057a 0x38426d809102fe 0x82417282ad021a 0xecc00886bb00ea) (w 0xb9c07382f9075a 0xd3c17a82f70136 0x4409887bc8023 0x26c17c82f5057a))) (q (q (w 0x461a782e705ee 0xf0c03783c9006d 0xcfc02985d300df 0xc16382790fb2) (w 0x11740ba86bb00ea 0x20e04d85cf01ce 0x21340c788790749 0x203c1e183c9006e)) (q (w 0x4a4042811100a6 0x59435d80750af2 0x173c001805d023e 0xa2c04d80e708ba) (w 0x5ec00880830f7a 0xbd417b834f05ce 0x215c13082cb05ca 0xde26d82f9000a)))) (q (q (q (w 0x434042805d0011 0xb9401b8231025a 0x5ec17a80e708ba 0xd3c17382f70136) (w 0x2617c800510ae 0x214099805300dd 0x17416d826902ca 0x174c001810d00ee)) (q (w 0x1174187831911ce 0xf0c407403781ce 0x72c09480a70222 0x1c402d823102e2) (w 0xac2029c0e708ba 0x54135805d0466 0x1ef401b800900a6 0xb9c0bd80110106))) (q (q (w 0xbe417a82e5069e 0x2002004c2f70136 0xae40014011800a 0xde000815e802b) (w 0x26f2029c0050e05 0x6a410c405b817e 0x1be2cb80f080bb 0x55203ac2c10475)) (q (w 0x2fc03e4077859e 0x20e2c681b280fb 0x1a2048c3690539 0x165c030406985fe) (w 0x2862cb814080c3 0x3ca022c2c30089 0x10e400e40a7851a 0x2fe21c898e803b))))) (q (q (q (q (w 0x1252070c3010445 0x13b400d40e785de 0x31e00080c68037 0x86a00bc001002d) (w 0x288c07540f195ea 0x3ce4ac821481d7 0x4da088c585032d 0xcfc001411f8336)) (q (w 0x4b619a80028253 0xa098c32f0005 0xd1c00141338716 0x5061a28002826f) (w 0xa0aac3370005 0xd0c001415f8672 0x5c61a0800282cb 0xa0bac54d0005))) (q (q (w 0xafc001417b86a6 0x60e2e1800282ff 0xa0c2c5c50005 0x48c04d40038b82) (w 0x436086809a8247 0x26a060c0c10135 0x5cc04d4187860e 0x5de0bb809a82e7)) (q (w 0x26a093c1270135 0x1c404d40c38186 0x26e0b3809a80e3 0x76a08ac1170229) (w 0x4dc0c24117822e 0x59e0a08084826f 0x6260bc80bb0fd1 0x63615b84250309)))) (q (q (q (w 0x103c36a813501d5 0x56c0948184826b 0x110c028836e831f 0x21a4047866d11ca) (w 0x18f431d867b0cee 0x66c27880130c6a 0x2962028c4390172 0x239434c86770b6a)) (q (w 0x14414f82a30b0e 0x10e429e837906ee 0x66c27887d70dda 0xcc3c782cf0172) (w 0x63a047c1890eb2 0xa2c3e087a90b96 0x63e3c78033051a 0x18ec434866d04c9))) (q (q (w 0x23c3ef818f053e 0x66c01985d70226 0x6243ac82cf0172 0x442047c7e90f1e) (w 0x1a741d880838106 0x23c28c87e8831f 0x944132408f8066 0x47a0cac08f0e36)) (q (w 0x1ea42f2828b06b6 0x41a0cbc78f0dda 0x46202cc0590186 0x37c46286b10282) (w 0x7dc1cc839501b6 0x46630181070202 0xad4091844d05c5 0x25dc3e0812908f6)))))))) (q (q (q (q (q (q (q (w 0x1642e58119015e 0x18fc31581970b36 0x2a14348869b10de 0x14640698103032a) (w 0x66c01984f10fd2 0x9440c487590f1e 0x11ea02cc08f0e36 0x2ec02c408f8252)) (q (w 0x5b404740598fd2 0x5a402c87e2811f 0x466094818280b3 0x9a091c5370a76) (w 0x23e437540278336 0x56c1cf41898336 0x32c1758006832b 0x6960968184832f))) (q (q (w 0x5560af81550109 0xa0d5c19f1345 0x1a544ee400382b6 0x1b44366863f035b) (w 0x6b643081ac8363 0xa2c3e9808d0f79 0x4ec16d408d851a 0x6ce09683648277)) (q (w 0x60a0ddc0050235 0x43416e41c1825a 0x5c409d410d82da 0x4360b2810c8277) (w 0x3f20b2c1410569 0x5c61af83610452 0x26c0bb825b01e9 0x10140b8409b84e6)))) (q (q (q (w 0x540d240f584e6 0x7600e8a58838b 0xb5a0e3c1310309 0x2e400e41cb962a) (w 0x7360988182803b 0x47207ec13301f9 0x96a08ec1ed02b6 0x4c40c2836302fe)) (q (w 0x176068805c83ab 0x75e4268005139d 0x3440af825b06cd 0x1442585cb00c6) (w 0x7660318171109a 0x7640edc1d70fc5 0xd840af825a83b3 0x57e031817306ce))) (q (q (w 0x76642680bb03b1 0x26a0eec0bb1099 0x4a4129409b80c6 0x7ae470872a83bf) (w 0x268409f825d0c51 0x4fe3ce884d0ed2 0x83c0f781550419 0x1244d58187027e)) (q (w 0x5ac083810109d2 0x1f8c0b981d904a2 0x212c2eb80051096 0x4063db884d000a) (w 0x9740a4826f0421 0xc043b489a1034e 0x4fe426851f0f3a 0x7640b584e911c2))))) (q (q (q (q (w 0x17cc06180c10ca2 0x2bc433863b0c5e 0x1e7442681d90602 0x1edc08081dd0126) (w 0x61c16d409383ae 0x65441a40c18262 0x1f34073801708be 0x8440fe81130182)) (q (w 0x1bf43b489a104ba 0x8bc01b87e301a2 0x20a44fd863b0c5e 0x1cac3ce83010516) (w 0x76400289871096 0x61c1b040c3909a 0x30a080c0d10262 0x1edc04981dd02f2))) (q (q (w 0x2a5c16181ea8127 0x24e3db879d0126 0x24c42685cb1095 0x13a43114093800a) (w 0x18ec2f981130b36 0x40412e87cd0d6e 0x26843b480051096 0x76c09681d90f3a)) (q (w 0x54447080c38126 0x13040bf81848293 0x524068812d06ca 0x2a40ee80930186) (w 0xd74093827e8187 0x91404280a5013a 0x4b40e0808906c2 0x25c044c1730366)))) (q (q (q (w 0x1cac426809304a2 0x1416587e3059e 0x7643b480c30f3a 0x24e0ee817903ba) (w 0x6a40e680fd03a9 0x2760ad81c6812f 0x39c066856303cd 0x1f3427781b700ea)) (q (w 0x213445280730946 0x14425834f0f3a 0x5540c240758226 0x20d40ad80a587e6) (w 0x44c03a872b003a 0x18d431d886f0be6 0xc0c23c88bf017a 0x1da4426879d0126))) (q (q (w 0x1d654b87b703b6 0x19c01086830829 0x22bc10980690b02 0x97433b862f0d9a) (w 0x18ec43089a1130e 0x22fc05e80750c7a 0x14425882908f2 0x1e7404983030ff2)) (q (w 0x2a5c3db8769109a 0x1d60ad81a48043 0xadc0d980df04b5 0x49421c872b114a) (w 0xc0c07a81a90f9a 0x213423c812d069e 0xff4049879d017a 0x76c4148075106a)))))) (q (q (q (q (q (w 0x4fc0e740c38042 0x128c27481c1049e 0x189c317859b155e 0x18ec21a87cd0e56) (w 0xbc43d800b0d92 0x30c4d0898700fe 0x1442587690606 0x20a405e884d08f2)) (q (w 0x1d441a80930f3a 0x45a03fc1db0042 0x96c08a844d05c6 0x70406f80db072e) (w 0xd8415a82b7038a 0x1cac452816b0366 0x24c3ce807f059e 0x84096834f0ed2))) (q (q (w 0xad2010c17903b6 0x2a4010407f8252 0x37c12781c88043 0xadc15a81c1034a) (w 0x4b400284a30132 0x860ee80208127 0x26601085d9037d 0x26604c85d90f75)) (q (w 0x20e44d985370005 0xffc1fe840b0826 0x17241bb83790a2a 0x86c02d801b040e) (w 0xa342ec88010e06 0xbec25a808f0196 0x5a404c859b09d2 0x241288021000a)))) (q (q (q (w 0x6d423e400380b2 0x11f200dc1e903c6 0x9436581e1062a 0x22c41c80610036) (w 0x21a4366810f0426 0x218443785f30c5e 0xa2c1e886350c76 0x67c29280090046)) (q (w 0x1fc065401b8436 0xbec0be8221035e 0x86c00d87bb0b36 0x4e429282510bb2) (w 0x8400280590006 0x1ef2001c00702d2 0x1c40a680b703be 0x32c09d810d010a))) (q (q (w 0xa8c30f8903015e 0x32a00dc19b0012 0x66c481801b02da 0x2dc0bd843e8037) (w 0x159c29b81ca8047 0xd741cf83e302b6 0x16e278866d0046 0x41406f81670569)) (q (w 0x13241c18375073a 0x31c25a84d10f7a 0x2400981030046 0x143a011c2510336) (w 0x2144078175040a 0x9b416c817f002a 0x1574011835d073e 0x1a74128805b0a22))))) (q (q (q (q (w 0xe431088690c6a 0x78c0d781e90092 0x40c00d863b0be6 0x13c4003819b04c2) (w 0x1640b4802110ae 0xc3b78003000a 0x2bc02481068037 0x18fc31582a303d2)) (q (w 0x8e12c81990012 0x1a6c556817b0a1d 0x18b417081fd0046 0x6ec42b851d035a) (w 0x1c0048103016e 0x143a01cc0210332 0x203c042817b048e 0x5fc00a8aad00b6))) (q (q (w 0x1a6c35a826d05b2 0x8c28e835d073e 0x40c01088570236 0x94401c8259000e) (w 0x8e28e805a802b 0xe601084f110ad 0xc002801b002a 0xe001876f00b2)) (q (w 0x16401b85d901ed 0xc02c800f0006 0x3e16580068007 0x1dba001c0590006) (w 0x563ac80350bb2 0x25401840038006 0x17ec354804f00f6 0x12fc2d686088037)))) (q (q (q (w 0x35c30d810a8063 0x1b2c14183a706aa 0x22bc01285a10b3e 0x18401880d310f6) (w 0x176400880130516 0x17d431a886f0c7e 0x21a443086cd0116 0x19dc20a82fd0c76)) (q (w 0xff40cd84290c7a 0x2a3a012c0bd08f2 0x172406581190252 0x166c27482fb096a) (w 0x18d434e80250f76 0x176441c842907fa 0x1c00980050336 0x1b2012c16904a2))) (q (q (w 0x114c0c28443061e 0x5ec042880f02fe 0x18417d82b30266 0x243de80c70516) (w 0x9b4130803b0336 0xdd41b48b1305b2 0x18f433b80bd082a 0x21a431a886f07fa)) (q (w 0x78c0d780ef0092 0x10a431d85f304c2 0xa9c21140318336 0x197403681a3070e) (w 0x110c063828b00c2 0x2400988050f7a 0x144c130803b07fa 0xc423384770336))))))) (q (q (q (q (q (q (w 0x21a431a867b10de 0x18ec2f9826103c6 0x1c41d819b0852 0x212018c00510ae) (w 0x18641ba8141073a 0x1240d784c9056a 0x3bc0f184b503ee 0x215c2cd826105f6)) (q (w 0x17cc43480310336 0x10a400280390c76 0xc00380210336 0x10a2018c25100b2) (w 0x9401840378336 0x1640b480210006 0x1f417d811c804b 0xc432b87ba8063))) (q (q (w 0x176401b863510de 0x56c0108007000a 0x54a024c16905e6 0x243de80c705f6) (w 0x56c32b40098042 0x6bc004404f85e6 0x2601082611516 0xec00480310f75)) (q (w 0x18ec43785f3009e 0x1c00280370c6a 0x12402c80030042 0x5a402c8003004a) (w 0x3a2001c059001e 0x400180f70002 0x600a805902d2 0x4da001c1c302c9)))) (q (q (q (w 0x5e4000400982fe 0x3e242806e8003 0x1c9a00ac15f0001 0x44c1de839f001e) (w 0x19ec2f980a30896 0x10341ba8379080e 0x18ec097845f08ca 0x268c0c482070c6a)) (q (w 0x15c2d181d10362 0x13c428c81d50196 0x1b5c07b87250582 0x5438889c70e62) (w 0x8400380130516 0x3e000806301a2 0x57c00ac09b0e2d 0x187a007c001001e))) (q (q (w 0x17a4321876310be 0xfbc00b40258492 0x11fa018c0130172 0x144c20680eb019e) (w 0x18e418e89ad0322 0x21a40cd84f10312 0x119423a886f0c2a 0x18ec3b287f10dea)) (q (w 0xc407386350c7a 0xa2c00980b90eba 0xe7a01bc51905de 0xc3c1b1825b02fe) (w 0x13c4013802508be 0xdc3b188250226 0x32c1778aab069e 0x34403182a503aa))))) (q (q (q (q (w 0x8428c80070002 0x56c0f680a4804b 0xba2012c001004a 0x14c4168041002e) (w 0xbbc01080250436 0x3b415281d50196 0x1c00080d100c6 0xc7431c80ea802f)) (q (w 0x21bc30a80d50872 0x10c31a863d1076 0x20bc02080b9128a 0x32c00280170ede) (w 0x1c555801303aa 0x18c068834f0042 0xa9400780ed0002 0x9604d87b0802f))) (q (q (w 0xde402180510f65 0xbbc23a8189040e 0x32c1f881d110f6 0x75428c819b09e2) (w 0x1d5437287ab1556 0x344002809b0f76 0x1c05c80ed00c6 0x40078017004a)) (q (w 0x26c3de400f8042 0x400b800f004b 0x16dc2048762801f 0x18fc36680ff00f2) (w 0x1a4434d86950bf2 0x10c406584c70b46 0x3442518101096a 0xa2c0cf80130002)))) (q (q (q (w 0x14940038301000a 0x6a00bc1130042 0x1abc43484430bc2 0x18ec2328a7506f2) (w 0x97414b8189035a 0xb04113814b004e 0x1c4438e80f70e4a 0x67c1808525002e)) (q (w 0x14003828b0042 0xb0414b84a2802f 0x5c3b7873110ae 0x14003800f0042) (w 0x6d42068134802f 0x6ac1688191028e 0x67c27881610096 0x18d443785250602))) (q (q (w 0x21a42f9863d0c2a 0xa2c16188870c76 0x3e4079401b8172 0xff421c804701f6) (w 0x10c00d88390142 0x140cf82a5040e 0x21bc292830101da 0x21a431e86770c6a)) (q (w 0xa2c16188870c76 0xc3c0c2401b8172 0x1d94023893b090a 0xd3c00d80dd0086) (w 0x3b400282a50002 0x27c31a886f0602 0xb0c443863b10d2 0x3c292819f0516)))))) (q (q (q (q (q (w 0x8d4095401b8042 0xbec168814707c2 0x81c278825d0096 0x188400d8763001a) (w 0x221c31d85f310d2 0x3c0cf83010a4a 0x5c161828b0042 0x1884011401b800e)) (q (w 0x44c31d81af10d2 0x2e412e8945136e 0x1dbc417803910ae 0x1400b82c30036) (w 0x3c0cf800101a2 0x5e003828b0042 0x1eec00dc2510111 0x8e002800101ee))) (q (q (w 0x4398801b0f79 0x6c3d84027800a 0xde00280010e4a 0x4388801b0ea9) (w 0x7941b9401b800a 0x56414685a30d22 0xbec06584b5150a 0x6c089859b0202)) (q (w 0x8c0138301006e 0x5c00780010042 0x36200bc0070026 0x245431d88690caa) (w 0xb3c010819f0602 0x32c05382fa8037 0x8e08981010b36 0x4010801b10ae)))) (q (q (q (w 0x5c1678005001e 0x8c0064027800e 0x401082cf004e 0x8e00b8007001e) (w 0x32c2cd815905f5 0x86c05c81010226 0x1400b80230ec6 0x1c00780010042)) (q (w 0x5e251813c801f 0x21a40cd8519157a 0x84181861f0c76 0x6e44164023800e) (w 0xd3c01180f7004f 0x8e00380050002 0x10b412b804d14e9 0x32c2198639063a))) (q (q (w 0x144c1dc809708d2 0x146455e89a3098a 0x21a40cd801309e2 0x18d4437803b0c76) (w 0xb0415283030c3e 0x10c2908838806f 0x3b401b882d00fa 0x187c31e86770046)) (q (w 0xc0c00280010042 0x2332011c2a5000e 0x1a543ab82fb0222 0x1b1c366869d0cea) (w 0x21ec45781930342 0x5ac06584e90b46 0x1410d801300e6 0x32a01bc0bd08f2))))) (q (q (q (q (w 0x2c0738765013a 0x2f401b87110586 0x1b6c3b1871f08f2 0x8414580230eb6) (w 0x1c18180050002 0x6cc004825a8047 0x12639287b10302 0x66c278851901a5)) (q (w 0x1340dc80f6809b 0x141a78049009f 0x14654280d88093 0x1d423c8a591071) (w 0x21a402887bb105a 0xa8c31e863b0cee 0x66c02482cf0212 0x1260038303000a))) (q (q (w 0x21ec01b80bf138d 0x6a4065828d0b46 0x4b403a81710eca 0x1d5438f8479017a) (w 0x1243ad86db0ec6 0x401083030046 0x47a011c007000a 0x1cc425184b5033a)) (q (w 0x21bc00280390e0e 0x18ec43485f30c6a 0x1dbc00780bd128a 0x10e420f40378042) (w 0x32c021883b07fa 0xdc0768041012e 0x401082a5128a 0x3c05e87070ede)))) (q (q (q (w 0x1cc412780e4806f 0xcc415a81c104b6 0x4b4089859b0012 0x8c41780370f7a) (w 0x26003800f0002 0xbfc1608207002d 0xa2c0108525033e 0x34c274816a802f)) (q (w 0x67c00b87630e22 0xba200bc0210a4a 0x8423c804d0016 0x242011c0ed000a) (w 0x2c1407080fb08d2 0x34278804b00d2 0x67c17f82070046 0x1d92011c0210a4a))) (q (q (w 0x37423c800b0086 0x18bc43480230ec6 0xb0c022863b0be6 0xa94145801701da) (w 0x14940cf82ff000a 0x92c13840178042 0xadc0e28117072e 0x4b41b082b50306)) (q (w 0x1c943d8818102d6 0x128c3884023800a 0x8c069804f0862 0x67c0028001069e) (w 0x2400b80210a4a 0x20e2011c00f000e 0x20b403a84790016 0x18ec43480510f76))))))))) (q (q (q (q (q (q (w 0xbfc0028077059e 0x10e43b2400b8a4a 0x1d8c3aa802b00ea 0x8400b80230016) (w 0x24003800f0002 0x841e884a28017 0x51408b40178ede 0xd8415a80db0512)) (q (w 0x4b415b81c50382 0x40c080170f7a 0x215c12e80210a3a 0x5ba000c76f000a) (w 0x400bc7310662 0x1c004800b105e 0x162000c179001e 0x1eea004c001007a))) (q (q (w 0x1442b400b800a 0x8e03e87ba801f 0x1c0028093001a 0xae00480010042) (w 0x21a01bc5d70edd 0x147401b825d0bae 0x840158093000e 0xae47080090002)) (q (w 0x32c060824b0399 0x1410d860b014e 0x50c0904037800e 0x7340c2836106be) (w 0x8e201ec131030e 0x32c5468aaf0246 0x1cc405981590546 0x1a6c34e863f0bae)))) (q (q (q (w 0xd42758aad0d22 0x24000803705fe 0x1c0cf80130056 0x2ec3b740378042) (w 0xde0008037008b 0x12600280bb10ad 0x1cc2028c03d0195 0x2ec3de405b8176)) (q (w 0x58406581af155e 0x18ac02d82cf014e 0x12455683850d36 0x40108007006e) (w 0xaea015c02b0012 0xde23780b50162 0xd7c1b3817702a9 0x1ef422280c880c3))) (q (q (w 0x1b6187812d151a 0x1ef408780471075 0x61400c8485151a 0xf1c31a886f00da) (w 0x67c02d80b90542 0x11e14683110b36 0x11c02dc0bb105d 0xf4065819711c2)) (q (w 0x1c01580090002 0xf600080450042 0xbc046821f13e5 0x16c21a82ff033e) (w 0xd4188859b0a3a 0x1c01580090002 0x4022803d0042 0xf601584a2805f))))) (q (q (q (q (w 0x11f4035831d0379 0x584025814703fe 0x84c108815d01c6 0x21bc2f98869029e) (w 0x6b431a863b0c5a 0x4c39882cf04be 0x147417581d3033e 0x12405d84f104ba)) (q (w 0xac003802f007a 0x2402880210002 0x9e00280268057 0x6442f0843d006d) (w 0x18ec33b8869105e 0x84c16f80670c7a 0x1c1c402873100d2 0x67c0d685d70c5a))) (q (q (w 0x13c412e851d05fe 0x1cc40278724806f 0xf40248037059e 0x1c017802b000a) (w 0x241a780010042 0x1dbc10180608057 0xbe004802b00c6 0x29b401bc0431075)) (q (w 0x57c04d87310082 0xbc0e9882f004a 0x240008021000e 0x8c3d0402b8056) (w 0xa408f4023905a 0x21bc33b85f310d2 0x18d431e863b007e 0x2f4276894515e6)))) (q (q (q (w 0x1dbc25180930f7a 0x1e8c076846f11c2 0x1ef400e89f2805f 0x85a01ec73108de) (w 0x6400182b7031a 0xf409681c1034a 0x1cc419880050b36 0x10400e80368007)) (q (w 0x663b787310f7a 0x33400c812d056d 0xb3c1df861300be 0x84001876f0336) (w 0x10f423780bd0012 0xbc41780010e62 0x8401587a3105e 0x2001c0090002))) (q (q (w 0xdaa000c0030176 0x5cc1b08367003e 0x9fa001c0010042 0x61c1cc80cb0316) (w 0x944001859b06ba 0x6c22f863f01ee 0x195401183730d36 0xc042ce8021033e)) (q (w 0x3c05d80d1000a 0x173c0198007006a 0x128c07b40038002 0xd405d80030036) (w 0xe0068007001e 0x218436688af0019 0xd401380f700ee 0xc00785250b3a)))))) (q (q (q (q (q (w 0x401085cf000e 0x2600085d10007 0xc3c24285a90b79 0x2abc15a80550196) (w 0x2ad42b381af07c6 0x1a5434e86d30d5e 0x14ec33680870d22 0x42e780590a3a)) (q (w 0x843b784f104ba 0x5e413280130006 0x2406880070226 0x172c00085cf00b2) (w 0x1dba00dc0010006 0x8e004801f82f2 0xf9403382910cdd 0x1a403282130542))) (q (q (w 0x20bc12e82ff017a 0x13544b285670f46 0x1a7431f86310d5e 0x257c348869b0d2a) (w 0x147429d84b50b1a 0x13c412e81990036 0x400180210046 0x2408982650012)) (q (w 0xe00180010b96 0xa52004c5d10001 0xd200dc47f0866 0x1c05e80e70a32) (w 0x8e010801f08f2 0xec41ff84010035 0x13a417d8029096a 0x21a429081130b36)))) (q (q (q (w 0x1454291869d0cee 0x3dc31a863d0c76 0x2ac073801100a6 0x1c00980bd009a) (w 0x32c011801708f2 0x1dba008c0210002 0x173c02c8003018a 0x55c19040138002)) (q (w 0x20ec22184390492 0x201400c804308ce 0x66c0e98001001e 0x21a431e86150082) (w 0x18d4437803b0c76 0xa9401080b5128a 0x4400980050072 0x1ef2009c731000e))) (q (q (w 0x440d4801301ea 0x42e780590006 0x5e00080810027 0x134020801d05d1) (w 0x74c0028007009e 0x173c01082a5002e 0x5e00984790002 0x3d43aa804d0f75)) (q (w 0x5c00280c5000e 0x8400881a90026 0x42e780590006 0x4e10183668023) (w 0x117c1cf88cf1075 0x19ec00c81130086 0x1dbc4a280410c6a 0x18c01082a50026))))) (q (q (q (q (w 0x1c05c801101a2 0xc00085cf00b2 0x16400880250e62 0x5e00180010b9e) (w 0x20e200cc0810001 0x2c03e80430062 0x32c02b85cb01ee 0x1c00280170042)) (q (w 0x18c06880130136 0x42e780590022 0xc008805d0006 0x2e00085cf00b2) (w 0xc3c2e580f10945 0x26c1b3817104aa 0x840cd804f00c6 0x1c002818101da))) (q (q (w 0x42e780590016 0x4600080810006 0xc7c12a88790945 0x604031802506ce) (w 0x16403980cb051a 0x1c0cd80010b9e 0x20a009c0210006 0x21a41d8819d0a36)) (q (w 0x18ec25a82070d3a 0xbb405582fb0c6a 0x5ac27480210026 0x1c03980cb051a) (w 0x2014383800f0006 0x42e780590022 0x2e008801f0016 0x18c04d85cb0059)))) (q (q (q (w 0x2c01082c1009e 0x16400380ed000a 0x20400180010b9e 0xde40c740118002) (w 0x12d431a80ad06ee 0x2f417d82ed02c6 0x84160819b004a 0x32c146816b09d2)) (q (w 0x42e7805900e6 0x1c1c0078003000e 0x7c0058011100a 0x13c00a400f8022) (w 0x2c01082c1059e 0x42e78059000a 0xe0078003000e 0x62003c5cb0001))) (q (q (w 0x5e42b240038006 0x2c00780030e62 0xc003800c8007 0x1734001c003105e) (w 0x2400140018002 0x800510ae 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  intro h64 h92 h100 h122 h123 h124
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2267088 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4095,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1028,(R u57 Z2074 57),Z3373⟩,⟨(R u71 Z320 71),Z1226,(R (R Z2376 u106 106) u126 126),Z3724⟩,⟨(R Z595 u92 92),Z1518,(R u124 Z2691 124),Z3930⟩,⟨Z803,(R (R Z1763 u106 106) u114 114),(R u57 Z2924 57),(R Z4011 u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4129 u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1115,Z2195,Z3477⟩,⟨(R u71 Z368 71),(R Z1313 u58 58),(R u64 Z2447 64),Z3789⟩,⟨Z683,Z1571,Z2769,Z3949⟩,⟨Z884,(R u100 Z1868 100),(R u57 Z3111 57),(R Z4030 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4148,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1161 71),(R u124 Z2255 124),Z3572⟩,⟨Z467,Z1396,Z2551,Z3861⟩,⟨(R u71 Z739 71),Z1594,Z2832,(R Z3971 u106 106)⟩,⟨Z947,(R u101 Z1932 101),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4050⟩⟩,⟨⟨(R u100 Z187 100),Z1200,Z2330,Z3651⟩,⟨Z529,(R (R Z1498 u89 89) u125 125),(R (R Z2642 u113 113) u123 123),Z3902⟩,⟨Z777,(R (R Z1655 u92 92) u128 128),(R u64 Z2873 64),Z3989⟩,⟨Z991,(R u101 (R u71 Z2000 71) 101),Z3319,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4101,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1058,Z2124,Z3385⟩,⟨(R u71 Z330 71),Z1233,Z2406,Z3759⟩,⟨(R Z621 u5 5),Z1534,(R u37 Z2710 37),(R Z3936 u126 126)⟩,⟨(R u65 Z840 65),(R u100 Z1799 100),(R u57 Z2928 57),Z4016⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4134 u106 106) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1123,Z2214,Z3512⟩,⟨(R u65 Z415 65),Z1362,Z2468,Z3820⟩,⟨Z699,Z1580,Z2777,Z3953⟩,⟨(R (R Z914 u90 90) u114 114),(R u101 Z1889 101),(R u57 Z3118 57),Z4035⟩⟩,⟨⟨⟨Z141,(R Z4153 u114 114),Z141,Z141⟩,(R u71 Z1169 71),(R u124 Z2259 124),Z3579⟩,⟨(R (R Z491 u90 90) u106 106),Z1402,(R Z2565 u58 58),Z3874⟩,⟨(R u71 Z746 71),Z1600,Z2841,Z3975⟩,⟨Z954,(R u101 Z1936 101),(R (R Z3263 u123 123) u125 125),Z4057⟩⟩,⟨⟨Z267,Z1210,Z2339,Z3666⟩,⟨Z541,Z1504,Z2647,Z3907⟩,⟨Z788,(R u37 (R u1 Z1666 1) 37),Z2886,(R Z3993 u114 114)⟩,⟨Z996,(R u100 Z2048 100),Z3325,(R Z4077 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4116,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1098,(R Z2140 u58 58),Z3432⟩,⟨(R u7 Z339 7),(R u57 Z1245 57),Z2420,Z3775⟩,⟨Z635,Z1554,Z2753,Z3940⟩,⟨Z868,(R u100 Z1853 100),(R u57 Z3012 57),(R Z4021 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4139 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1128,(R Z2221 u123 123),Z3534⟩,⟨Z447,Z1367,(R Z2486 u128 128),Z3829⟩,⟨Z703,Z1584,(R (R Z2801 u114 114) u126 126),(R Z3958 u126 126)⟩,⟨Z919,(R u101 Z1896 101),Z3167,(R Z4041 u106 106)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4158,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u71 Z1175 71),(R u124 (R u100 Z2269 100) 124),Z3613⟩,⟨Z497,Z1411,Z2615,Z3879⟩,⟨Z758,Z1609,Z2853,Z3980⟩,⟨Z969,Z1957,(R u64 Z3272 64),Z4061⟩⟩,⟨⟨Z287,Z1217,Z2343,Z3707⟩,⟨Z569,Z1509,Z2660,(R Z3921 u106 106)⟩,⟨Z795,(R u101 (R u65 Z1692 65) 101),(R Z2907 u128 128),Z3998⟩,⟨(R Z1017 u92 92),Z2053,Z3334,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4122,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1106,Z2170,Z3446⟩,⟨(R u71 Z363 71),(R u57 Z1253 57),Z2434,Z3782⟩,⟨Z675,Z1560,Z2764,Z3944⟩,⟨Z877,(R u100 Z1863 100),(R u124 (R u122 Z3092 122) 124),(R Z4026 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4143,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1141 7),Z2227,Z3566⟩,⟨Z456,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u57 Z2497 57),Z3835⟩,⟨(R u7 Z723 7),Z1589,Z2807,(R Z3962 u90 90)⟩,⟨Z932,(R u37 Z1910 37),Z3211,Z4045⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4164,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1193,(R u101 Z2311 101),Z3635⟩,⟨Z512,(R Z1494 u89 89),Z2627,Z3896⟩,⟨Z770,Z1634,Z2858,Z3984⟩,⟨Z977,(R u37 (R u7 Z1974 7) 37),(R u64 Z3279 64),Z4066⟩⟩,⟨⟨(R Z296 u69 69),Z1222,Z2348,Z3715⟩,⟨Z574,Z1513,(R u124 (R u100 Z2681 100) 124),Z3925⟩,⟨Z799,Z1732,(R u57 Z2920 57),Z4002⟩,⟨(R Z1021 u92 92),Z2057,Z3351,(R Z4091 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4096,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1051,(R u57 Z2080 57),Z3375⟩,⟨(R u71 Z321 71),Z1227,(R (R Z2380 u106 106) u126 126),Z3746⟩,⟨(R Z596 u92 92),Z1519,(R u100 Z2692 100),Z3931⟩,⟨Z804,Z1765,(R u57 Z2925 57),Z4012⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4131,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1119,Z2196,Z3501⟩,⟨(R u71 Z369 71),(R Z1314 u58 58),(R u64 Z2451 64),Z3791⟩,⟨Z684,Z1572,Z2770,Z3950⟩,⟨Z891,(R u100 Z1869 100),(R u57 Z3112 57),(R (R Z4032 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4149,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1163 71),Z2256,Z3574⟩,⟨Z477,Z1397,Z2560,Z3866⟩,⟨(R u71 Z740 71),Z1595,Z2834,Z3972⟩,⟨Z948,(R u101 Z1933 101),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4054⟩⟩,⟨⟨Z188,Z1201,Z2332,Z3661⟩,⟨Z531,(R (R Z1499 u89 89) u125 125),(R (R Z2644 u113 113) u123 123),(R Z3904 u90 90)⟩,⟨Z782,(R Z1656 u128 128),(R u64 Z2874 64),(R Z3990 u106 106)⟩,⟨Z992,Z2011,Z3321,(R Z4073 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4102,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1072 u69 69),Z2126,Z3386⟩,⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1239 57),Z2411,Z3760⟩,⟨(R Z625 u5 5),Z1540,(R u101 Z2729 101),Z3937⟩,⟨(R u65 Z849 65),Z1817,(R (R u57 Z2929 57) u58 58),(R Z4017 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4135 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1125,(R (R Z2217 u105 105) u123 123),Z3515⟩,⟨(R u65 Z418 65),Z1363,(R Z2482 u128 128),Z3823⟩,⟨Z700,Z1581,Z2783,(R Z3954 u114 114)⟩,⟨(R (R Z915 u90 90) u114 114),(R u101 Z1891 101),(R u57 Z3123 57),Z4036⟩⟩,⟨⟨⟨Z155,(R Z4154 u114 114),Z155,Z155⟩,(R u71 Z1171 71),(R u124 (R u100 Z2266 100) 124),Z3589⟩,⟨(R (R Z492 u90 90) u106 106),Z1405,(R Z2566 u58 58),Z3875⟩,⟨(R u71 Z748 71),Z1604,Z2843,Z3976⟩,⟨Z958,(R u101 Z1937 101),(R u64 Z3266 64),Z4058⟩⟩,⟨⟨(R Z269 u5 5),Z1212,Z2340,Z3670⟩,⟨Z545,Z1505,Z2648,Z3908⟩,⟨Z790,(R u37 (R u1 Z1672 1) 37),Z2888,Z3994⟩,⟨Z1000,(R u100 Z2049 100),Z3327,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4118,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1102,(R Z2141 u58 58),Z3433⟩,⟨(R u7 Z340 7),(R u57 Z1248 57),Z2427,Z3776⟩,⟨Z637,Z1555,Z2754,Z3941⟩,⟨Z873,(R u100 Z1854 100),(R u57 Z3013 57),(R Z4023 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4140,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1135 7),(R (R Z2222 u105 105) u123 123),Z3545⟩,⟨Z452,(R (R Z1388 u89 89) u92 92),(R Z2487 u128 128),Z3830⟩,⟨Z704,Z1585,(R (R Z2804 u114 114) u126 126),Z3959⟩,⟨Z921,(R u101 Z1901 101),(R u64 Z3172 64),Z4042⟩⟩,⟨⟨⟨Z178,(R Z4160 u126 126),Z178,Z178⟩,Z1177,Z2276,Z3616⟩,⟨Z499,Z1469,Z2616,Z3880⟩,⟨Z764,(R u64 Z1610 64),Z2855,(R Z3981 u90 90)⟩,⟨Z970,(R u37 (R u7 Z1962 7) 37),(R u64 Z3273 64),(R Z4063 u126 126)⟩⟩,⟨⟨Z289,Z1219,Z2345,Z3708⟩,⟨Z570,Z1510,(R u124 Z2678 124),(R Z3922 u106 106)⟩,⟨Z796,(R u101 (R u65 Z1698 65) 101),(R Z2910 u128 128),(R Z3999 u90 90)⟩,⟨(R Z1018 u92 92),(R u100 Z2054 100),Z3335,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4124,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1107,Z2191,Z3449⟩,⟨(R u71 Z365 71),(R Z1310 u58 58),Z2435,Z3783⟩,⟨Z679,Z1564,Z2765,Z3945⟩,⟨Z879,(R u100 Z1865 100),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),(R Z4027 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4145 u126 126),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1146 7),Z2230,Z3568⟩,⟨Z458,(R (R Z1392 u92 92) u123 123),(R u57 Z2499 57),Z3839⟩,⟨(R u7 Z725 7),Z1590,Z2811,Z3963⟩,⟨Z935,(R u37 Z1911 37),(R u64 Z3221 64),Z4046⟩⟩,⟨⟨⟨Z184,(R Z4167 u126 126),Z184,Z184⟩,Z1194,(R u101 Z2317 101),Z3642⟩,⟨Z522,(R (R Z1495 u89 89) u125 125),Z2630,Z3899⟩,⟨Z771,Z1640,Z2859,Z3985⟩,⟨Z979,(R u101 (R u71 Z1988 71) 101),(R u64 Z3280 64),Z4069⟩⟩,⟨⟨(R u7 Z305 7),Z1223,Z2353,Z3716⟩,⟨Z576,Z1515,(R u124 Z2682 124),Z3926⟩,⟨Z800,(R Z1734 u36 36),(R u57 Z2921 57),(R Z4008 u106 106)⟩,⟨(R Z1022 u92 92),Z2061,Z3352,(R Z4092 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4099 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1053,Z2118,Z3382⟩,⟨(R u71 Z327 71),Z1228,Z2382,Z3752⟩,⟨(R Z597 u92 92),Z1528,(R u124 (R u100 Z2693 100) 124),Z3932⟩,⟨Z806,(R Z1787 u36 36),(R u57 Z2926 57),Z4013⟩⟩,⟨⟨⟨Z61,(R Z4132 u106 106),Z61,Z61⟩,Z1120,Z2203,Z3508⟩,⟨(R u71 Z370 71),Z1341,Z2457,Z3792⟩,⟨Z685,Z1577,Z2771,(R Z3951 u106 106)⟩,⟨Z902,(R u100 Z1870 100),(R u57 Z3116 57),(R Z4033 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4151 u126 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1165 71),(R u124 (R u100 Z2257 100) 124),Z3577⟩,⟨(R (R Z489 u90 90) u106 106),Z1399,(R Z2562 u58 58),Z3868⟩,⟨(R u71 Z742 71),Z1597,Z2837,Z3973⟩,⟨Z950,(R u101 Z1934 101),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4055⟩⟩,⟨⟨Z261,Z1205,Z2335,Z3663⟩,⟨Z538,Z1500,(R Z2645 u123 123),Z3905⟩,⟨Z785,(R (R Z1657 u92 92) u128 128),(R u64 Z2879 64),Z3991⟩,⟨Z994,(R Z2033 u36 36),Z3322,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4114 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,Z2128,Z3388⟩,⟨Z334,(R u57 Z1242 57),Z2414,Z3762⟩,⟨Z628,(R (R Z1551 u90 90) u126 126),(R u101 Z2742 101),Z3938⟩,⟨(R (R Z859 u89 89) u113 113),(R u100 Z1849 100),(R u57 Z3010 57),(R Z4018 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4136 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1126,(R (R Z2219 u105 105) u123 123),Z3530⟩,⟨(R u65 Z424 65),Z1364,(R Z2484 u128 128),Z3824⟩,⟨Z701,Z1582,Z2795,Z3955⟩,⟨(R (R Z916 u90 90) u114 114),(R u101 Z1892 101),(R u64 Z3160 64),Z4037⟩⟩,⟨⟨⟨Z158,(R (R Z4156 u114 114) u126 126),Z158,Z158⟩,(R u71 Z1172 71),(R u100 Z2267 100),Z3610⟩,⟨Z493,Z1406,(R Z2567 u58 58),Z3876⟩,⟨(R u71 Z749 71),Z1605,Z2847,(R Z3978 u126 126)⟩,⟨Z964,(R u101 Z1939 101),(R u64 Z3267 64),(R Z4059 u114 114)⟩⟩,⟨⟨(R Z271 u5 5),Z1213,Z2341,Z3689⟩,⟨Z546,Z1506,Z2651,Z3909⟩,⟨Z791,(R u37 (R u1 Z1677 1) 37),Z2892,Z3995⟩,⟨Z1003,(R u100 Z2050 100),Z3328,(R Z4085 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4119,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1103,(R Z2142 u58 58),Z3437⟩,⟨(R u7 Z341 7),(R u57 Z1250 57),Z2430,Z3778⟩,⟨(R Z647 u69 69),Z1558,Z2758,(R Z3942 u90 90)⟩,⟨Z875,(R u100 Z1860 100),(R u57 Z3014 57),(R Z4024 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4141 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1137 7),Z2223,Z3563⟩,⟨Z453,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u57 Z2490 57),Z3832⟩,⟨(R u7 Z713 7),Z1586,(R (R Z2805 u114 114) u126 126),Z3960⟩,⟨Z922,(R u101 (R Z1904 u69 69) 101),(R u64 Z3174 64),Z4043⟩⟩,⟨⟨⟨Z179,Z4161,Z179,Z179⟩,Z1182,(R u37 Z2278 37),Z3620⟩,⟨Z503,Z1470,Z2618,Z3881⟩,⟨Z765,(R u64 Z1616 64),Z2856,Z3982⟩,⟨Z973,(R u37 (R u7 Z1971 7) 37),(R u64 Z3274 64),Z4064⟩⟩,⟨⟨Z290,Z1220,Z2346,Z3710⟩,⟨Z571,Z1511,(R u100 Z2679 100),Z3923⟩,⟨Z797,Z1712,(R Z2911 u128 128),Z4000⟩,⟨Z1019,(R u100 Z2055 100),Z3337,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4125,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1109,Z2193,Z3456⟩,⟨(R u71 Z366 71),(R Z1311 u58 58),(R u64 Z2438 64),Z3784⟩,⟨Z680,Z1565,Z2766,Z3946⟩,⟨Z880,(R u100 Z1866 100),(R u57 Z3106 57),(R (R Z4028 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4146,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1149 7),Z2236,Z3569⟩,⟨Z459,(R (R Z1393 u89 89) u123 123),(R u57 Z2503 57),Z3841⟩,⟨(R u71 Z733 71),Z1591,Z2813,Z3964⟩,⟨Z943,(R u37 Z1912 37),Z3237,(R Z4048 u126 126)⟩⟩,⟨⟨(R u100 Z185 100),Z1195,(R (R Z2325 u105 105) u125 125),Z3644⟩,⟨Z523,(R (R Z1496 u89 89) u125 125),Z2639,Z3900⟩,⟨Z775,(R Z1653 u92 92),(R u64 Z2861 64),Z3986⟩,⟨Z980,(R u101 (R u71 Z1997 71) 101),(R u64 Z3284 64),(R Z4070 u106 106)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1224,Z2359,Z3718⟩,⟨(R Z593 u92 92),Z1516,(R u100 Z2683 100),(R Z3927 u114 114)⟩,⟨Z801,(R Z1735 u36 36),(R u57 Z2922 57),Z4009⟩,⟨Z1023,(R u57 Z2067 57),Z3353,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4100 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1054,Z2122,Z3384⟩,⟨(R u71 Z328 71),Z1231,Z2388,Z3756⟩,⟨(R Z598 u92 92),Z1529,(R u37 Z2703 37),(R Z3935 u126 126)⟩,⟨Z833,(R Z1788 u36 36),(R u57 Z2927 57),(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4133 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1121,Z2205,Z3509⟩,⟨Z386,Z1358,Z2463,Z3811⟩,⟨Z697,Z1579,Z2772,Z3952⟩,⟨(R (R Z912 u90 90) u114 114),(R u37 (R Z1888 u5 5) 37),(R u57 Z3117 57),Z4034⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4152,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1167 71),(R u100 Z2258 100),Z3578⟩,⟨(R (R Z490 u90 90) u106 106),Z1400,(R Z2563 u58 58),Z3873⟩,⟨(R u71 Z745 71),Z1598,Z2839,(R Z3974 u114 114)⟩,⟨Z952,(R u101 Z1935 101),(R (R Z3262 u123 123) u128 128),(R Z4056 u106 106)⟩⟩,⟨⟨Z264,Z1209,Z2336,Z3665⟩,⟨Z540,Z1501,(R (R Z2646 u113 113) u123 123),Z3906⟩,⟨Z787,(R (R Z1658 u92 92) u128 128),Z2882,Z3992⟩,⟨Z995,(R Z2034 u36 36),Z3324,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4115 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1091,Z2135,Z3390⟩,⟨(R u7 Z335 7),(R u57 Z1244 57),Z2418,Z3763⟩,⟨Z631,Z1553,(R (R Z2748 u113 113) u125 125),Z3939⟩,⟨Z864,(R u100 Z1850 100),(R u57 Z3011 57),(R Z4019 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4138 u106 106) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1127,(R (R Z2220 u105 105) u123 123),Z3531⟩,⟨Z440,Z1365,(R Z2485 u128 128),Z3828⟩,⟨Z702,Z1583,(R (R Z2800 u114 114) u126 126),Z3956⟩,⟨Z917,(R u101 Z1895 101),(R u64 Z3161 64),Z4040⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4157 u114 114),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u71 Z1174 71),(R u124 Z2268 124),Z3611⟩,⟨Z496,Z1408,Z2594,Z3877⟩,⟨(R u71 Z751 71),Z1606,Z2850,Z3979⟩,⟨Z966,(R u101 Z1940 101),(R u64 Z3268 64),Z4060⟩⟩,⟨⟨Z285,Z1215,Z2342,Z3691⟩,⟨Z551,Z1507,Z2654,Z3910⟩,⟨Z794,(R u37 (R u1 Z1678 1) 37),(R Z2906 u128 128),(R Z3997 u126 126)⟩,⟨Z1015,Z2051,Z3333,(R Z4086 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4120 u114 114),Z35,Z35⟩,Z1105,(R Z2143 u58 58),Z3439⟩,⟨(R u71 Z362 71),(R u57 Z1251 57),Z2432,Z3780⟩,⟨Z652,Z1559,Z2760,Z3943⟩,⟨Z876,(R u100 Z1862 100),(R u57 Z3015 57),(R (R Z4025 u90 90) u106 106)⟩⟩,⟨⟨⟨Z87,Z4142,Z87,Z87⟩,(R u7 Z1139 7),Z2224,Z3564⟩,⟨Z454,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u57 Z2493 57),Z3833⟩,⟨(R u7 Z722 7),Z1588,Z2806,Z3961⟩,⟨Z926,(R u37 Z1906 37),(R Z3183 u58 58),(R Z4044 u114 114)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4163 u126 126),(R u100 Z180 100),(R u100 Z180 100)⟩,Z1189,(R u101 Z2304 101),Z3632⟩,⟨Z509,Z1487,Z2620,Z3895⟩,⟨Z769,Z1627,Z2857,Z3983⟩,⟨Z974,(R u37 (R u7 Z1973 7) 37),(R u64 Z3278 64),Z4065⟩⟩,⟨⟨Z293,Z1221,Z2347,Z3713⟩,⟨Z572,Z1512,Z2680,Z3924⟩,⟨Z798,Z1729,(R u57 Z2919 57),Z4001⟩,⟨(R Z1020 u92 92),(R u100 Z2056 100),Z3339,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4128 u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1111,Z2194,Z3469⟩,⟨(R u71 Z367 71),(R Z1312 u58 58),Z2439,Z3786⟩,⟨Z682,Z1566,Z2768,Z3947⟩,⟨Z882,(R u100 Z1867 100),(R u57 Z3110 57),(R Z4029 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4147 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1158 71),(R u100 Z2254 100),Z3570⟩,⟨Z460,Z1395,Z2547,Z3854⟩,⟨(R u71 Z736 71),Z1592,Z2830,Z3965⟩,⟨Z945,(R u37 Z1913 37),Z3257,Z4049⟩⟩,⟨⟨(R u100 Z186 100),Z1197,Z2329,Z3645⟩,⟨Z525,(R Z1497 u125 125),(R (R Z2641 u113 113) u123 123),Z3901⟩,⟨Z776,(R (R Z1654 u92 92) u128 128),Z2863,Z3988⟩,⟨Z986,(R u101 (R u71 Z1999 71) 101),Z3318,Z4071⟩⟩,⟨⟨(R u71 Z319 71),Z1225,Z2370,Z3722⟩,⟨Z594,Z1517,(R u124 (R u100 Z2690 100) 124),(R Z3928 u114 114)⟩,⟨Z802,(R u100 Z1751 100),(R u57 Z2923 57),Z4010⟩,⟨Z1025,(R u57 Z2070 57),Z3372,Z4094⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
