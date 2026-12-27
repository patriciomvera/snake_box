import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1647815 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3375445) (lf 141839281831940) (lf 141839281831940)) (lf 11476967587) (lf 9371810785588751483038) (lf 16846266603)) (node (node (lf 1543675923) (lf 3473791) (lf 1543675923) (lf 1543675923)) (lf 8707655931444491223180) (lf 14832771277) (lf 16980549845)) (node (node (lf 118209782145171) (lf 138552693194836) (lf 118209782145171) (lf 118209782145171)) (lf 846776247694688404) (lf 6510288983) (lf 115457138711704186097745982)) (node (lf 2214846491) (lf 68723570810925) (lf 53332690034775) (lf 3424537))) (node (node (node (lf 13221568645) (lf 3277151) (lf 13221568645) (lf 13221568645)) (lf 99517413499043) (lf 96718788228421268288176160) (lf 139104127393965)) (node (node (lf 46732801122323) (lf 100066027552796) (lf 46732801122323) (lf 46732801122323)) (lf 11745452199) (lf 1728595) (lf 2105591)) (node (lf 84628054252200188107194376) (lf 93696104730988573316399126) (lf 1794139) (lf 70926889394241)) (node (lf 12819095707) (lf 106115557073053) (lf 140202833862815) (lf 3211559))) (node (node (node (lf 24740152582149) (lf 3408231) (lf 24740152582149) (lf 24740152582149)) (lf 1450151) (lf 46734412128261) (lf 958515)) (node (node (lf 117108525670547) (lf 1409068) (lf 117108525670547) (lf 117108525670547)) (lf 106114751766673) (lf 102762089264516544363790356) (lf 17114833147)) (node (lf 32437539397651) (lf 94902964506261946789871642) (lf 68725987057755) (lf 3260675)) (node (lf 53328528744465) (lf 35738356211759) (lf 141302345490653) (lf 3506485))) (node (node (node (lf 1433759) (lf 3539315) (lf 1433759) (lf 1433759)) (lf 1053944579064422562) (lf 181426532859980) (lf 2023603)) (node (node (lf 47830433718291) (lf 123157516910646) (lf 47830433718291) (lf 47830433718291)) (lf 12550856883) (lf 103367511432038939215151126) (lf 114852675792886373586534460)) (node (lf 85837127663781805736280084) (lf 35738222026797) (lf 139103322218715) (lf 3211535)) (node (lf 123708011454621) (lf 140200686117051) (lf 195720855257124) (lf 3408193)))) (node (node (node (node (lf 10872832132) (lf 3490133) (lf 10872832132) (lf 10872832132)) (lf 15235113123) (lf 35738356260921) (lf 16040943787)) (node (node (lf 10134659219) (lf 94568200896536) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 13758931085) (lf 1040503)) (node (node (lf 963870386419851410) (lf 138552827412566) (lf 963870386419851410) (lf 963870386419851410)) (lf 9002857884217955877012) (lf 53332287332377) (lf 141304358985919)) (node (lf 2080595991) (lf 106115557187757) (lf 53332690001951) (lf 3195163))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (lf 99517413499013) (lf 141300197744817) (lf 1135037413930401964)) (node (node (lf 29138736029701) (lf 117658213859356) (lf 29138736029701) (lf 29138736029701)) (lf 16040452263) (lf 6107619411) (lf 2105561)) (node (lf 88520954929289) (lf 135802505322647) (lf 6376087579) (lf 17249067233)) (node (lf 14966841503) (lf 139100905971885) (lf 1144037465621446814) (lf 3244331))) (node (node (node (lf 86321394720901) (lf 3539303) (lf 86321394720901) (lf 86321394720901)) (lf 96768164659336) (lf 13691822212) (lf 1007699)) (node (node (lf 117108525703317) (lf 102266661453876) (lf 117108525703317) (lf 117108525703317)) (lf 3959857203) (lf 102762974726248130400518164) (lf 17114816747)) (node (lf 87421711769747) (lf 94905178115550791936065562) (lf 53332555767885) (lf 3449251)) (node (lf 87046201075363972919820304) (lf 69823350956063) (lf 141302345474265) (lf 3424567))) (node (node (node (lf 3288473613) (lf 3219847) (lf 3288473613) (lf 3288473613)) (lf 59926672416781) (lf 15705260236) (lf 1728691)) (node (node (lf 47832446984211) (lf 117660227125306) (lf 47832446984211) (lf 47832446984211)) (lf 12550824083) (lf 122610110882003) (lf 9445872513900345000124)) (node (lf 121506840682651) (lf 33539064504349) (lf 139103322218709) (lf 3326223)) (node (lf 123708011454609) (lf 140200686117039) (lf 7449665575) (lf 3547567)))) (node (node (node (node (lf 1409392645) (lf 3424599) (lf 1409392645) (lf 1409392645)) (lf 3020202019) (lf 35738356228129) (lf 8389501035)) (node (node (lf 14161207443) (lf 116558433779736) (lf 14161207443) (lf 14161207443)) (lf 7449485359) (lf 8707854109071898083468) (lf 974903)) (node (node (lf 31338296188951) (lf 139653010145376) (lf 31338296188951) (lf 31338296188951)) (lf 34638441930775) (lf 119311441764505) (lf 9445881521099733975230)) (node (lf 6375596055) (lf 103916399665309) (lf 69825364418591) (lf 3391773))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (lf 3691372583) (lf 1153027620231053472) (lf 69826438324271)) (node (node (lf 46732801187861) (lf 139648446742556) (lf 46732801187861) (lf 46732801187861)) (lf 35737416622125) (lf 14295916691) (lf 8389615723)) (node (lf 720660063086346376) (lf 1107986125593821334) (lf 16846135515) (lf 17249050817)) (node (lf 35736342749209) (lf 9298023808194401697964) (lf 53332690051105) (lf 3178801))) (node (node (node (lf 112711552966797) (lf 3211631) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 5436399625) (lf 2023669)) (node (node (lf 99516339626117) (lf 123157382692916) (lf 99516339626117) (lf 99516339626117)) (lf 3691405347) (lf 9003002018649834406036) (lf 16846119099)) (node (lf 102815008776339) (lf 7010609527555859234970) (lf 53332555702301) (lf 3547567)) (node (lf 106113677910169) (lf 69823216705583) (lf 8302034753247350751392) (lf 3211577))) (node (node (node (lf 3288604689) (lf 3441021) (lf 3288604689) (lf 3288604689)) (lf 90673421238057828838834188) (lf 7315529805) (lf 8389566549)) (node (node (lf 10256777044239291965458) (lf 117660629778496) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 33538661834789) (lf 9076798002144061571222) (lf 2089087)) (node (lf 121508719730837) (lf 68723570860061) (lf 139103053717709) (lf 3195157)) (node (lf 8265006124671624741008) (lf 140200551866551) (lf 1612353545167224870) (lf 3490121)))) (node (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (lf 3020201989) (lf 35738222010401) (lf 8389500973)) (node (node (lf 15944596496403) (lf 138548666662936) (lf 15944596496403) (lf 15944596496403)) (lf 7449600047) (lf 1513262256791060496) (lf 2023607)) (node (lf 84628054144109948558278664) (lf 34638307581975) (lf 15101272277) (lf 2105473)) (node (lf 10805829783) (lf 139100906021021) (lf 123710025195735) (lf 3522847))) (node (node (node (lf 9731907717) (lf 3457381) (lf 9731907717) (lf 9731907717)) (lf 12282355879) (lf 630853) (lf 16040935598)) (node (node (lf 86321931657363) (lf 105564659515436) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783085) (lf 981902380739747986) (lf 8523833435)) (node (lf 972865490711117960) (lf 35737953558553) (lf 14698569883) (lf 3162371)) (node (lf 35736342732817) (lf 35738356244535) (lf 106390194929471084095537184) (lf 3375413))) (node (node (node (lf 385055) (lf 3359091) (lf 385055) (lf 385055)) (lf 129205167038635) (lf 12101460473105837752328) (lf 2007219)) (node (node (lf 7822122132367603810436) (lf 102266795671606) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282405043) (lf 1761367) (lf 114852675792889672658419772)) (node (lf 981886983952621714) (lf 9224218816401005428890) (lf 68725718491165) (lf 3178765)) (node (lf 106113677893785) (lf 96114251522628260181950494) (lf 9445746396616225063072) (lf 3522875))) (node (node (node (lf 10805715081) (lf 3359103) (lf 10805715081) (lf 10805715081)) (lf 130303739125901) (lf 7315628109) (lf 7852433461)) (node (node (lf 100615985504407) (lf 139650862661696) (lf 100615985504407) (lf 100615985504407)) (lf 93091568025198314593337364) (lf 1777753) (lf 69827243663455)) (node (lf 8117414157133615939724) (lf 35738221912093) (lf 9298167940976811344076) (lf 3277079)) (node (lf 2885984291) (lf 140200551833759) (lf 7449960491) (lf 3293515))))) (node (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (lf 12013838499) (lf 9371810785588483047582) (lf 15906726059)) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488486540) (lf 15906513101) (lf 16980549813)) (node (node (lf 118209782210711) (lf 139652204838996) (lf 118209782210711) (lf 118209782210711)) (lf 1098981675319574692) (lf 53332287348761) (lf 115457138711701987074490430)) (node (lf 2214846487) (lf 68723570810909) (lf 69825498701915) (lf 3473689))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (lf 12148121765) (lf 96718788228421268019740704) (lf 138554371817676)) (node (node (lf 15944596496389) (lf 102265050841116) (lf 15944596496389) (lf 15944596496389)) (lf 12819226795) (lf 5839167571) (lf 2023641)) (node (lf 88520954929301) (lf 105015642841255) (lf 6376104027) (lf 17249067261)) (node (lf 14966579355) (lf 139101174472877) (lf 140202699612375) (lf 3227943))) (node (node (node (lf 24740957888517) (lf 3424615) (lf 24740957888517) (lf 24740957888517)) (lf 1368201) (lf 5704818693) (lf 1007735)) (node (node (lf 117110136283283) (lf 138550008840236) (lf 117110136283283) (lf 117110136283283)) (lf 12953460881) (lf 102762974726248130400632852) (lf 16980599019)) (node (lf 50031738724379) (lf 94905178124558541550665770) (lf 53332555816989) (lf 3285391)) (node (lf 53330676293657) (lf 35738356211743) (lf 123710025179345) (lf 3522869))) (node (node (node (lf 11678236816) (lf 3252619) (lf 11678236816) (lf 11678236816)) (lf 1417261) (lf 1794253) (lf 2056403)) (node (node (lf 30238650343447) (lf 1490998) (lf 30238650343447) (lf 30238650343447)) (lf 12282388643) (lf 103367511405016791359471638) (lf 141304224522429)) (node (lf 85837127663781805736230924) (lf 35738222026781) (lf 139103053766869) (lf 3244303)) (node (lf 106113677861009) (lf 106115691372719) (lf 195720318058532) (lf 3440961)))) (node (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (lf 8338730055520019054755) (lf 35738356260913) (lf 15772442795)) (node (node (lf 10403094675) (lf 98966247473176) (lf 10403094675) (lf 10403094675)) (lf 3288719403) (lf 15906611405) (lf 8523800663)) (node (node (lf 1253401) (lf 139652339056726) (lf 1253401) (lf 1253401)) (lf 1098981675319459988) (lf 5973385241) (lf 141304358756543)) (node (lf 4228112411) (lf 106115557187741) (lf 69825498701855) (lf 3244315))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 869299194305052832) (lf 138554371571884)) (node (node (lf 46730922074117) (lf 123155772080156) (lf 46730922074117) (lf 46730922074117)) (lf 16040583343) (lf 5839151123) (lf 140753999134936)) (node (lf 119307817394327) (lf 855784546461073558) (lf 6107586587) (lf 17249067201)) (node (lf 1318945) (lf 139100905971869) (lf 1144036915530088606) (lf 3391789))) (node (node (node (lf 95117487743109) (lf 3391851) (lf 95117487743109) (lf 95117487743109)) (lf 1400875) (lf 712775) (lf 1007667)) (node (node (lf 99516071190661) (lf 105565196386356) (lf 99516071190661) (lf 99516071190661)) (lf 3557187619) (lf 119311307530389) (lf 17114816731)) (node (lf 102815008792731) (lf 105015911211163) (lf 68725987057749) (lf 3482023)) (node (lf 88521357631641) (lf 34638576148527) (lf 123709890961569) (lf 3473719))) (node (node (node (lf 2214731785) (lf 3375485) (lf 2214731785) (lf 2214731785)) (lf 90671650296583557193433100) (lf 1679437) (lf 9224480056518695862450)) (node (node (lf 47832447049751) (lf 1523770) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 122610110881943) (lf 9445872513899808129212)) (node (lf 86322065875085) (lf 68723570860085) (lf 123709890928797) (lf 3358995)) (node (lf 8264866511433774596240) (lf 140200686117023) (lf 196820501119046) (lf 3375433)))) (node (node (node (node (lf 2483134469) (lf 3473751) (lf 2483134469) (lf 2483134469)) (lf 3557072931) (lf 35738356162593) (lf 7315742765)) (node (node (lf 14161240211) (lf 117657945423896) (lf 14161240211) (lf 14161240211)) (lf 4228243499) (lf 1712209) (lf 7986667575)) (node (node (lf 31338296188949) (lf 2064508) (lf 31338296188949) (lf 31338296188949)) (lf 31339772698647) (lf 15101272279) (lf 9445881521099197104318)) (node (lf 6375858207) (lf 139100906021045) (lf 12913288357932669026334) (lf 3440925))) (node (node (node (lf 1677795333) (lf 3375461) (lf 1677795333) (lf 1677795333)) (lf 1324087980348203042) (lf 1153027620096835744) (lf 8523735087)) (node (node (lf 46732801122309) (lf 98967589650476) (lf 46732801122309) (lf 46732801122309)) (lf 35737416605713) (lf 14698602707) (lf 8389615707)) (node (lf 972865490711134356) (lf 1107989974220062870) (lf 14832853147) (lf 141304224555201)) (node (lf 53330676293663) (lf 9298023808194401632412) (lf 53332690018337) (lf 3211569))) (node (node (node (lf 918828891648401540) (lf 3285391) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736874783114616866) (lf 5436383241) (lf 2056437)) (node (node (lf 117108525670533) (lf 1474612) (lf 117108525670533) (lf 117108525670533)) (lf 3691405331) (lf 9002984002601856041108) (lf 2072701)) (node (lf 120409073901723) (lf 9224227824150620029098) (lf 68725987057693) (lf 3383707)) (node (lf 123705863954585) (lf 69823216705567) (lf 9445746397716005191840) (lf 3359035))) (node (node (node (lf 5436088337) (lf 3473789) (lf 5436088337) (lf 5436088337)) (lf 90673421238059478307602444) (lf 6241755205) (lf 8389566517)) (node (node (lf 87421443301523) (lf 123158187999296) (lf 87421443301523) (lf 87421443301523)) (lf 31339638464533) (lf 1108004270019068054) (lf 70927023825007)) (node (lf 6936696433977169445004) (lf 35738221977645) (lf 121510330736797) (lf 3277077)) (node (lf 8265006124671490523280) (lf 140200551866543) (lf 1925227) (lf 3195211)))) (node (node (node (node (lf 4630814725) (lf 3490139) (lf 4630814725) (lf 4630814725)) (lf 3557072901) (lf 96716463925156082222497824) (lf 7315497005)) (node (node (lf 29138736029715) (lf 139648178307096) (lf 29138736029715) (lf 29138736029715)) (lf 11879702695) (lf 123709085556881) (lf 17114783959)) (node (lf 84628054252200188107210772) (lf 93696104730989123407855654) (lf 14564368537) (lf 70927023841377)) (node (lf 12819112095) (lf 106115557138605) (lf 140202833862875) (lf 3178785))) (node (node (node (lf 10268778629) (lf 3506533) (lf 10268778629) (lf 10268778629)) (lf 100067236438178) (lf 696389) (lf 974965)) (node (node (lf 99516071190675) (lf 116559775957036) (lf 99516071190675) (lf 99516071190675)) (lf 12953460911) (lf 1744981) (lf 8523833403)) (node (lf 1269787) (lf 35737953542169) (lf 9224371956933029675162) (lf 3195139)) (node (lf 53328528777233) (lf 35738356244527) (lf 106390194929471083827036192) (lf 3391797))) (node (node (node (lf 148437157003280) (lf 3391859) (lf 148437157003280) (lf 148437157003280)) (lf 102816082649251) (lf 1477229060987322376) (lf 2056439)) (node (node (lf 7822230220957683957892) (lf 105565330604086) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550840499) (lf 48934106587159) (lf 114852675792889672658288700)) (node (lf 1286173) (lf 9224227823600260169882) (lf 105180088500219139439820828) (lf 3195149)) (node (lf 123705863938201) (lf 106115691405495) (lf 15772442787) (lf 3277119))) (node (node (node (lf 11879587985) (lf 3383707) (lf 11879587985) (lf 11879587985)) (lf 130303739076749) (lf 7315496973) (lf 2072821)) (node (node (lf 118208171548823) (lf 117661971955796) (lf 118208171548823) (lf 118208171548823)) (lf 93091568007182266614972436) (lf 53332287348821) (lf 115457138711704186634747998)) (node (lf 8117414155484147122316) (lf 68723839311917) (lf 8265136760400524181660) (lf 3326231)) (node (lf 2886000675) (lf 7084410014100092207262) (lf 13355992209000642732074) (lf 3342667))))) (node (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (lf 15235063971) (lf 9371806279240076607646) (lf 16040943843)) (node (node (lf 1812127763) (lf 3539327) (lf 1812127763) (lf 1812127763)) (lf 8707709974640019669132) (lf 14832738501) (lf 16443416757)) (node (node (lf 819742003801809042) (lf 123159664394326) (lf 819742003801809042) (lf 819742003801809042)) (lf 1098981675319574676) (lf 5973401625) (lf 115457101795695841518534718)) (node (lf 4228128799) (lf 68723570745373) (lf 53332690034719) (lf 3490073))) (node (node (node (lf 11074117765) (lf 3342687) (lf 11074117765) (lf 11074117765)) (lf 11611185285) (lf 96718788228420168508112928) (lf 138554371817644)) (node (node (lf 29139004497941) (lf 105563585773596) (lf 29139004497941) (lf 29139004497941)) (lf 16040452267) (lf 6107603027) (lf 2105589)) (node (lf 84122774184073) (lf 100617327796375) (lf 6241869907) (lf 141304359002337)) (node (lf 12819095703) (lf 139101174472861) (lf 1008928926708973726) (lf 3260711))) (node (node (node (lf 9887797112474236461060) (lf 3457383) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1450149) (lf 117111747289221) (lf 974931)) (node (node (lf 86321931657349) (lf 139649520484396) (lf 86321931657349) (lf 86321931657349)) (lf 1466419) (lf 102762974708232082422267924) (lf 16980599003)) (node (lf 10404368998033204142098) (lf 94905178124558541550665754) (lf 68725718605909) (lf 3326211)) (node (lf 53330676293649) (lf 69823350956087) (lf 123710025179297) (lf 3359031))) (node (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (lf 26941055082509) (lf 1925325) (lf 2056371)) (node (node (lf 47830836387863) (lf 138550679928886) (lf 47830836387863) (lf 47830836387863)) (lf 12282388627) (lf 103367511432038939215052822) (lf 9445872513900345131228)) (node (lf 88521223397525) (lf 68723839311931) (lf 121510733455517) (lf 3260687)) (node (lf 123705863905425) (lf 106115691372703) (lf 195720854929444) (lf 3506497)))) (node (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (lf 1351717) (lf 35738356260897) (lf 9224444023324234498218)) (node (node (lf 14161191059) (lf 100065759117336) (lf 14161191059) (lf 14161191059)) (lf 3288719399) (lf 14832738445) (lf 8523800631)) (node (node (lf 31337759301653) (lf 1835104) (lf 31337759301653) (lf 31337759301653)) (lf 1499191) (lf 6510288921) (lf 9445881521099734106334)) (node (lf 6375596059) (lf 139101174472891) (lf 69825364451415) (lf 3277083))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (lf 30239724199971) (lf 1153027620231151792) (lf 1957999)) (node (node (lf 46732801155093) (lf 1277980) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 14430150867) (lf 2056315)) (node (lf 119307280507017) (lf 1107989974220161190) (lf 104576584825608357357961242) (lf 141304358772929)) (node (lf 35736342749213) (lf 139100905906333) (lf 1843297) (lf 3457325))) (node (node (node (lf 95118293082253) (lf 3457387) (lf 95118293082253) (lf 95118293082253)) (lf 32438613270563) (lf 5436399685) (lf 679987)) (node (node (lf 117108257235077) (lf 116560312827956) (lf 117108257235077) (lf 117108257235077)) (lf 3557187603) (lf 9003002018649834406084) (lf 17114816699)) (node (lf 102814874558611) (lf 138001528610987) (lf 53332555767837) (lf 3514795)) (node (lf 106113677910173) (lf 34638576148511) (lf 141302345474209) (lf 3506487))) (node (node (node (lf 3288473609) (lf 3391869) (lf 3288473609) (lf 3288473609)) (lf 90673421238059478307651620) (lf 5436448837) (lf 2007157)) (node (node (lf 10256632915856673923090) (lf 138550948364346) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 31339638579237) (lf 1108007568621101266) (lf 9335178535360133824700)) (node (lf 121506572230805) (lf 33539064438813) (lf 139103322218701) (lf 3522835)) (node (lf 8265006124671624773784) (lf 105015911309487) (lf 196820501119014) (lf 3408201)))) (node (node (node (node (lf 4630618117) (lf 3490135) (lf 4630618117) (lf 4630618117)) (lf 29140078338053) (lf 70922862583857) (lf 68726792478765)) (node (node (lf 7748434236364146507923) (lf 123155503644696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468971) (lf 6510223437) (lf 2089207)) (node (node (lf 31337759285257) (lf 2080894) (lf 31337759285257) (lf 31337759285257)) (lf 34638307680279) (lf 123709622509721) (lf 9445881518900173848766)) (node (lf 86441664369572614550798358) (lf 103916399599773) (lf 12913288357932668993566) (lf 3522845))) (node (node (node (lf 1677860873) (lf 3391845) (lf 1677860873) (lf 1677860873)) (lf 11745419427) (lf 1613893) (lf 1648386740300103726)) (node (node (lf 83417800140907063963435012) (lf 100067101294636) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1369121227842879504) (lf 14430134419) (lf 8389615675)) (node (lf 972861642219094152) (lf 35737953558581) (lf 14967070931) (lf 17248821441)) (node (lf 35736342732825) (lf 9298010295745849426076) (lf 106390194929471084095537232) (lf 3244337))) (node (node (node (lf 918828892453707908) (lf 3309935) (lf 918828892453707908) (lf 918828892453707908)) (lf 102816082665643) (lf 5973352457) (lf 2007267)) (node (node (lf 117110136348821) (lf 138550545711156) (lf 117110136348821) (lf 117110136348821)) (lf 3959840803) (lf 9003002017000365523092) (lf 70926889607277)) (node (lf 120409073868947) (lf 9224227824150620029082) (lf 68725718556749) (lf 3211529)) (node (lf 123708011454623) (lf 69823216672815) (lf 9445746397716005126304) (lf 3391803))) (node (node (node (lf 5436219409) (lf 3506557) (lf 5436219409) (lf 5436219409)) (lf 130304007577771) (lf 7315497029) (lf 958549)) (node (node (lf 100615582834835) (lf 1572928) (lf 100615582834835) (lf 100615582834835)) (lf 93089501971846011145191444) (lf 1108007568621101206) (lf 70927023824991)) (node (lf 8117288054694580748428) (lf 35738221977629) (lf 139103053717661) (lf 3211543)) (node (lf 1335331) (lf 140200551866527) (lf 7449976939) (lf 3244363)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3277149) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11611185315) (lf 96718788228421268288241712) (lf 68726792233005)) (node (node (lf 46730922074131) (lf 94568469331996) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 15034097868) (lf 17114783927)) (node (lf 84628054252196339615170568) (lf 93696104730989123407855638) (lf 15101272217) (lf 70927023841345)) (node (lf 14966595743) (lf 106115557138589) (lf 140202833862871) (lf 3391779))) (node (node (node (lf 10268844169) (lf 3539301) (lf 10268844169) (lf 10268844169)) (lf 11208532105) (lf 565253) (lf 1007733)) (node (node (lf 117108257235091) (lf 117659287601196) (lf 117108257235091) (lf 117108257235091)) (lf 12953460909) (lf 51132995624981) (lf 8255266875)) (node (lf 17044376608787) (lf 1405154423445291032) (lf 1810525) (lf 3227907)) (node (lf 53330676293661) (lf 35738356244511) (lf 106390194929469984315408416) (lf 3424565))) (node (node (node (lf 1302673) (lf 3424627) (lf 1302673) (lf 1302673)) (lf 129205167022243) (lf 1477229061658427400) (lf 2023651)) (node (node (lf 1237015) (lf 116560447045686) (lf 1237015) (lf 1237015)) (lf 12148170915) (lf 52232641470487) (lf 114852675792889672121417788)) (node (lf 51129237069845) (lf 1548349) (lf 105181121531399715726917660) (lf 3326221)) (node (lf 106113677893777) (lf 106115691405487) (lf 15705333922) (lf 3350935))) (node (node (node (lf 14027202705) (lf 3408255) (lf 14027202705) (lf 14027202705)) (lf 6936768500368374268044) (lf 100344827939109294114897932) (lf 2007253)) (node (node (lf 118209782161559) (lf 123159530176596) (lf 118209782161559) (lf 118209782161559)) (lf 93091568025196665124454420) (lf 5973401685) (lf 115457138711704186634747966)) (node (lf 8117414157133615890572) (lf 68723839311901) (lf 9298167940976811278492) (lf 3375385)) (node (lf 10699336765825203077155) (lf 9371810785588751548590) (lf 16040960235) (lf 3457357))))) (node (node (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (lf 11476983971) (lf 1581121) (lf 16846282987)) (node (node (lf 82814444134824463330082835) (lf 85772107743256) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707709976289488437388) (lf 15906480325) (lf 2023543)) (node (node (lf 963857191877664914) (lf 1753174) (lf 963857191877664914) (lf 963857191877664914)) (lf 1098977826827436180) (lf 6510288981) (lf 141304358985951)) (node (lf 6375612447) (lf 106115557187765) (lf 69825498701911) (lf 3522841))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (lf 12148056197) (lf 106115691421873) (lf 130307833036972)) (node (node (lf 46731190542357) (lf 116558702215196) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 5704933395) (lf 2007257)) (node (lf 119307280507029) (lf 105015642742935) (lf 6241869851) (lf 141304359002305)) (node (lf 14966579351) (lf 103915996946589) (lf 1144037465621479582) (lf 3309863))) (node (node (node (lf 9887797121270329483268) (lf 3506535) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1351817) (lf 14228750533) (lf 974899)) (node (node (lf 99516339658901) (lf 100067638165556) (lf 99516339658901) (lf 99516339658901)) (lf 3691421747) (lf 102762974726246480931749908) (lf 16980598971)) (node (lf 10404369013426501148690) (lf 94905178124558541550600218) (lf 68725718605853) (lf 3350935)) (node (lf 87045020344130017658339344) (lf 69823350956079) (lf 141302345490593) (lf 3408183))) (node (node (node (lf 1140957193) (lf 3187075) (lf 1140957193) (lf 1140957193)) (lf 59926672416805) (lf 1925339) (lf 1859795)) (node (node (lf 47832447000599) (lf 139650191573046) (lf 47832447000599) (lf 47832447000599)) (lf 12550824099) (lf 103367511432038389123694614) (lf 9445872513900345131196)) (node (lf 88521223397517) (lf 33539064504365) (lf 139103053766813) (lf 3293455)) (node (lf 123708011454617) (lf 140200686117047) (lf 1603345246266621988) (lf 3522881)))) (node (node (node (node (lf 2483101701) (lf 3408215) (lf 2483101701) (lf 2483101701)) (lf 29140078338083) (lf 70922862583869) (lf 1941613)) (node (node (lf 10403111059) (lf 105563317338136) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 15906480269) (lf 974935)) (node (node (lf 18143619768329) (lf 138553498501216) (lf 18143619768329) (lf 18143619768329)) (lf 34638441930791) (lf 14564384981) (lf 9445881521099734106302)) (node (lf 4228112407) (lf 103916399665325) (lf 52232909938719) (lf 3326235))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3691307043) (lf 1153027620231151776) (lf 8523735147)) (node (node (lf 29139004465157) (lf 138548935098396) (lf 29139004465157) (lf 29139004465157)) (lf 1450033) (lf 14698586323) (lf 8523849851)) (node (lf 88520954912905) (lf 1107989974220161174) (lf 14967087323) (lf 17249050849)) (node (lf 53328528793629) (lf 7084401006900703232156) (lf 70925010329693) (lf 3522861))) (node (node (node (lf 95118293049477) (lf 3539307) (lf 95118293049477) (lf 95118293049477)) (lf 58826892337187) (lf 4765294601) (lf 13651140118578578735154)) (node (node (lf 117110136316053) (lf 117659824472116) (lf 117110136316053) (lf 117110136316053)) (lf 3959873587) (lf 8117540287063797563540) (lf 16846250171)) (node (lf 120409073885339) (lf 138001528610971) (lf 68725987057741) (lf 3522821)) (node (lf 123705863954589) (lf 69823216705591) (lf 9445746397716005191888) (lf 3522871))) (node (node (node (lf 5435957257) (lf 3416479) (lf 5435957257) (lf 5435957257)) (lf 90673421238059478307651596) (lf 6241787981) (lf 1024117)) (node (node (lf 10256777031044749778962) (lf 116561118134336) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 31339638579221) (lf 999917878962176150) (lf 9445872510601273245884)) (node (lf 121508719763613) (lf 68723570860077) (lf 139103322218653) (lf 3178773)) (node (lf 8265006124671624773776) (lf 105015911309471) (lf 196820500791334) (lf 3457353)))) (node (node (node (node (lf 2483200005) (lf 3539287) (lf 2483200005) (lf 2483200005)) (lf 3557138469) (lf 70922862583841) (lf 8389501005)) (node (node (lf 1220629) (lf 1245208) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 6510223377) (lf 2023639)) (node (node (lf 84626873552489231146975240) (lf 139654889193596) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 30239992635415) (lf 14564384921) (lf 9408965512754617893054)) (node (lf 10805829787) (lf 139100906021037) (lf 12913288357382577635358) (lf 3440927))) (node (node (node (lf 1188963496839159812) (lf 3424613) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 12282290339) (lf 5704884293) (lf 17047609578)) (node (node (lf 83418980732527781374738436) (lf 102266124582956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702701) (lf 14698569875) (lf 8523833451)) (node (lf 972865490711134344) (lf 31339772813337) (lf 14967070875) (lf 1157564759124213952)) (node (lf 53328528777241) (lf 1564735) (lf 106389051217826615441096736) (lf 3309873))) (node (node (node (lf 253969) (lf 3482023) (lf 253969) (lf 253969)) (lf 102815948431523) (lf 1477229061658427460) (lf 2007251)) (node (node (lf 117110136283269) (lf 139650057355316) (lf 117110136283269) (lf 117110136283269)) (lf 3959840787) (lf 9003002018649834291348) (lf 114852675792889672658419804)) (node (lf 981871590655615122) (lf 9224227824150619963546) (lf 68725718556701) (lf 3293449)) (node (lf 88521223381137) (lf 69823216672799) (lf 9445746397715736690848) (lf 3440955))) (node (node (node (lf 10805715085) (lf 3539325) (lf 10805715085) (lf 10805715085)) (lf 130303739125925) (lf 5167947789) (lf 958517)) (node (node (lf 118207768879251) (lf 138551351017536) (lf 118207768879251) (lf 118207768879251)) (lf 93091568025198314593337380) (lf 1108007568553951382) (lf 70927023726687)) (node (lf 8117414157133615939732) (lf 68723839311925) (lf 139103053652125) (lf 3227927)) (node (lf 2617548835) (lf 140200551833775) (lf 7315742763) (lf 3260747)))) (node (node (node (node (lf 10000343173) (lf 3211615) (lf 10000343173) (lf 10000343173)) (lf 12148056227) (lf 96718788228421268288241696) (lf 139104127639725)) (node (node (lf 29139004465171) (lf 98966515908636) (lf 29139004465171) (lf 29139004465171)) (lf 16040468655) (lf 14027423888) (lf 16577650871)) (node (lf 84628054252200188107210760) (lf 93696104703966975552176150) (lf 1008925627905638552) (lf 70927023611969)) (node (lf 10671579287) (lf 139101174472885) (lf 123710025162911) (lf 3522851))) (node (node (node (lf 83572548509828) (lf 3359079) (lf 83572548509828) (lf 83572548509828)) (lf 1368229) (lf 5704884293) (lf 958547)) (node (node (lf 99516339626131) (lf 123156845821996) (lf 99516339626131) (lf 99516339626131)) (lf 11879686289) (lf 102762974726248130400632900) (lf 8255135803)) (node (lf 32437673631771) (lf 1531963) (lf 53332555817045) (lf 3252619)) (node (lf 35736342700049) (lf 69823350956091) (lf 123710025212121) (lf 3473717))) (node (node (node (lf 1433745) (lf 3506547) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 876635) (lf 2023635)) (node (node (lf 30238247673875) (lf 117659958689846) (lf 30238247673875) (lf 30238247673875)) (lf 12148170899) (lf 103367511432038939215151174) (lf 114852565098911132447113276)) (node (lf 51129505521685) (lf 35738222026805) (lf 123709890978005) (lf 3162383)) (node (lf 123705863938193) (lf 106115691405471) (lf 195720855257156) (lf 3375425))) (node (node (node (lf 7674638256168252833928) (lf 3441023) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488486564) (lf 14027432133) (lf 2007221)) (node (node (lf 100615985488019) (lf 1736788) (lf 100615985488019) (lf 100615985488019)) (lf 93091568025198314593222676) (lf 48934106603545) (lf 115457138711704186634616894)) (node (lf 1302559) (lf 33538661785629) (lf 1826911) (lf 3408153)) (node (lf 11208532131) (lf 9371810785588751548574) (lf 15906726115) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p1647815 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29be33c8a6e959b197c2664acb8aea1342564c49708b9272e198832f054e272a51acabd146a1b6a563c6cf14b9135e1b589e0899f133c32b84d6958b19bc32586df158720e42f04ac1894613f421d84c5157f27542ef4abd8ce2152c2614abb86720ee4167841b12762a8255cc64909852ade1638a5a956b038c06f893295670b1c17d494986d62522558c22b06612abe19d82fe955b10ec2ef4aab85f62aa632684c2954f28d42614aa58a261aaa551c23713352a86073869306392a7e22585ee93bb0b0415c80629073277441c4a9d8cb6194c28c87350d551e164e787848f0321943c047878a3213323a8c7510f0d2a6e28c86aa95330cec47c47618ec2016a54bc7bb02412a5649782fc952703541824a9183460562547c05105092a363108a6895171cbc4884a898a7a13024b4c36312d11fd63fa846092d306d420f480392d2200a4d7c43b0cea179242cc4a30d1e13144d7880110f62162543c0fd09e52a162d8811a950714240e1811a94cb023c5324a81816229fe2a68a7a94fb1b0448a4a7b8a0e29da53cc43b138129de21d84c094eb145c3554a738a3a1aaa538c0fd065d29be05684c4825304a41244a6d846e0cb23fbc81d0e8711843a187f694d708ac2f74a6980a20a1a533c2a1040e0982532c19f02b1257e4178784926b24d43c041d383a6257a185c0fd06610c0618086590615278e33789e294c71c840e1898f0db129862b4851909ad297e33c80ad05fd203643d880c94bb0b841ed835494b719cc1c082f694b3022c299815694af078c16184308fb70e1c3b7c2db06050f6602d83d90eca214c3ed4739833a01ec03140b7800202dc39c88670edd29560d5841e94a70f1420e4a51927221aa527c3e70e1d293603d829f00c5292e164835f05ed292618e831b01d208c41178932948f21a439d4a458d5e1b620f9c86510e107b60f6805d03e5290e036806b084529060d185370b4d28fe25184e0947b116c03784568e0702b428582f90c9a1312380c7030c861c0251dc6bb068528e6323864b0dfd28de32c8653009a28c251ac871100b219440246ef8d1a0f3c18e46eb8dd6194c3774a338c961b6a518ca2900c6052c1f78354945309545144a2f8a7a1352516c60f04e5264639389908fe71fcc2304a2b871e0d52514c3ed06a527b639186e8936727b4212864113650fd61b088ec87e70fcc1fa8062944f08ac1054a258e4a288e2ce869b0e21288612b8358943f1b1c36689168e8f1dec23087470ff5275e1ee89d6943b161c37f4a1b832e0d541ac89f1833627c250cc2b700c5285e34c832e942b0e643744a1387e20cba508c23907da0caa507c6c30d8a11a2506c681141715d41d286e894130dcc1af88b6940f260c4354a0587d20fac0314a0387b60cba500c23900c527ee28d89fa93ff259426249fd86ee22624fdc0c9026927e612b827e93ef19e4339890093eb0dcc1bb88c293e719dc33a88cc93e30a8c03149ef936210923c8c86f0f2127b621289b105fd27ae34e83f9065d27a624384850dc90ea634183a90605279e36086e493cb1b341ad49e38d5e186436c49e18d6a1b6a4efc6490db5277642b887293b708dc171833093b30f9c34e870e93af0f7c03149d59072215c40349c9847227241f189d38cc20cca4e8c23705c60caa4e7c82f10e9273614e89cb8336018a4e4c3e306551e563a887948f5b215c3d649c78576018a41ac86f1069271610f8302938712bc26847498e9220aa4e0c4a3098926fe1c185570dbd26f63ba878990d21e223d5c86f0f5526ee16f80bb060926e62de898b9316200a4dbc8c1057a23d24dac7bf0e971d2c41c85e493670bd44d8c1df0fc126be25186750c9d20de43288368f4b214c3d249ad8d321aaa4d5c983104d26a60d18156934f1a5c28786aa934b0f3c37f49a382361f163e2887b0ef9268602d84610ec2267e43487f2933b119c2be499b865a0cc40d281069333198418349978ad613424cac6e90c3e24a24c9c5750dd1264636086e6931f250c212482d905e20b24c6c5b910db21b44c5c86f105126263f08424930f12b4279496d85be030c182487992da21e2421c86510851f3e3a887ce930b15340de85b8930721ec43c49818186247a4bfc2d9065d25f6363866a92f7161c2dc497990fe1f2643287c892ef13844bac87f12e721944084971895e19aa4b7c60f0dcd25b643d87de8f871d443e1496b895a13b208ec11d0f771eec4b4c86f0efd259e32786db10b221ec43549658e9a1f024b1c0bd096213424b0c5570db5257e0f280628ea71d4c250895d90b2193a4adc0d50611256602682868ed3016c3a3876892af154c2dc49558702254e10b82f692a3081c11d494f83aa07a4031494d85921b7c17c894b924221c23a6c74d1011252616482f8928b070c4a249479286107a4a2c41f0db6250e3f0894190de21b249fc51b0cfa1aaa49ec833107f21ec41f493b8fbe24e643d87c4926f08142ee493590ca1f8a499c00100b61cec43487608e7f000439ec73f0e7924c62f0892f8f7e24b642b883892570b1c17c47e78ea21f9a494c5630ae211a2493c86f1005249602e805f07f5248e00084610e7a218c3fa49218e921ef20efc86f0f75073e0ef81cf00c5247e10f822700112476100800889931a4c073850309c51306260863f0991246e2a185810b71246619a83391115) (q (ReplayFast.packedGroup 6 0x3440044bbb8a7e16e25dcc2d906092ede237846d098120762618473098915763a1881d0ab91cce399890c976b06c40c8811a9767129429184c2976302b45674baf8b0e03c23cdca4701e1061e0c281870dfd07263cd81c8973b1aec2c58b9c954b1a5c5524bad91021fe42f54bab8f3a21fa5d4c68d01ce161c5c04b938cf202b41af8b92974f183c3724ba5877e1bfa5d1c2d90cfe0d741b0836316f20c1446188af174308a411080bf00112e7e252853f09852e761e986fe892310d42484b9b877e25a25ccc3ab0dd12e5e219842f07ca27725c9cacf077e2e4a5cac3ad115927be567835f13dd2e4e4d8841e96fb2df42794b91878e0f243a04b8f88761d2e3a58806971b20f42f24b8b8d760efc50e4b898bfa18e25c3c32d066206945c2c089020d2e0e0e181b511552e062518509150613845bfc80d0ef92df608185a709d92dee35d8a1c96f30b641814b778a7e15243fd4b75892e12545b94a1d8d162872542c0e7094614243dc87c1101a257c3a687dd150a130a5b9c5830b1626825b8c4a701be1d7a5b7c4a709852db6398872311f12dae33c80ad05f12da63f7878296cf00245b2c2df017e0c125b1c25112452d860428b5f828a26f40774b5d8dd21bac5adc6c30d8a2d66310846896af2a843ee83b70afe1c425aac67b0cfe23525a9cb53113a0d844514b5386c60de445b4b51926a04825a7c68d06352d362a981bd02c12d2e0cf808f02112d0e1ca804d04f92c9e329866309a128c61ca895894330afc50c49e585c2095c10e823704161974198832d01f20fb4031803d057e0922079c0bd01ea03cc0988a1110f700f4031486f857a10aa434c02d0c460a1a433c2570f1611a2432c2c710460be40ef87c690c71b4429d486185c20fc44f2485f85d20b9c004485d85960b3439f485b90ae2c9c141848909a9215e245848709a9214e17083f10d9a0d4a15cc03900fd05461c482b90582213a079c2e9096203cc0a88094909f275c426c06302960d42425c2e706b1211609c81310a220422417c6590cd21352411c2c70639206e163831a82ab0554004481984b211a240ac73f0c2e1fd23f9c39514611f763498b428e8b1f743a2478f8fba1e3a3bdc7dd0ef51d763ee875c88c3208c230405b9046016a3abc8230ead000642980008f47218c3d1477790c61dda3f4c8690fe51cee434873a8ee321a43b8475b90d21d6a3a7c8670e9d07f63f481fc832b1fa40ca40878fd2021a00ec7e900391ebe3f487ae8f3b21943ce479990de1e623b6c86f0ed91dae437876a8ecf21bc3b347d590de1f52296c82f0a591ff641788148fe320bc3f8479790ae1e5a23ec85708f91fe642b88448fdf215c3f7475f90f61d7a327c85f0c9d1e7e430864e8f3b2174327479990b6193a2fdc84f0bf51e5e42685fa8edb212c2fd452d903614b23b5c8190a5911f63fe847c88c31fe423041fd8f3e07f23b3c79d03f906563cc81948ec71e5c0ca40878eda021a3afc76b010d016e3b3805a8e9f1d7c02d47418ec6016a00ec74f003900063a080008e8b1d140004a498d1e2922226c5010899216633a88588e0719e43814a3185c228c2560c675158128de1ca8a36969319dc2ef4b4389fe2d0a4f5c3f913d50bbe32082ee92ab19bc4aa4af58ce62bd226bc67309ad2526339894894c319ec5304a2985c228a2508c2e114211bbe16786ee967f0fc459f497f8d3225fa4d3c67d134d25b6342896c92a30a844a84afb854a2bea52cc16d14b12d1e55c86da8e5b0f9c3968430968b16742e94b438946039c2704b418ef20d5e1ab805a948f00045238774967f1a743668716933f11844cf881e8e771cec0004b3d8072092259dc0dd09e52ce631682ac966f0d143ecc7e90fb11f4e43d87d2939b01ec4e64b3590e21b7a599c101065d257643d895c869305141a44b3184ae0d4a3c5c6cf06a51cf605983ff828a000439e878a87fb0ffc03083fc965f15fc2764b2d8d3e040c19749eb8d3a16844f58b2b8cca1c42594c32d0472253a298c5310a5e1c42554caa905f12c9e245848d05052c964e78711047219941964aa7954e1b6a591c0fd09dd2c7e1708395163d2c861708b1f8d9e09641a94b1d8d9e17f4301870f0cc20d4a58dc15706a91e6e3cd805a889b16d422684de838f016c0e3879b8ebe219c3cd4b1984b20d4227ac3cf122913be277865f09e91d9635786da86af214c3b2435186ae19941a84b178a6214cc1aa4b15809a05ca589c6af0dfd13c607b84f09623128c2614b0f865e0cb407c8a00961b08e419641f38d5e07ca585c42f086606944e34b0987ca0f8c0314b078586271a4e7c69d0c0f1c4c38886070c711c561fb83f900c51c4e38a865b0e25202640489cf0dc12c1636d8b038c9212fa580c2c300c52bfe25184e28f7b037427841f38f7a07cc36d4afd81ba15fc27842ef8c9a0bbc2624afb8c12097a57cc21d04ae09f257bc25704152bd6164836b05f92bce254858109bd2bc643886d695df1abc38d86fe95db0a3418d4aeb81ba138a408c5b90e931d244084ae989e613d425985a695cf242c34988e695cb1a444734ae3857a10b2097c079003e04bc01f4ad38cf22b4a570c50f09e12b7e17c8add92ca130a56dc6b515b3154c36d47fb8ff61182519c64114652b5e5508ad59276107a569c509015a2b4609087bb05f12b3e164835f05f1) (ReplayFast.packedGroup 6 0x18a0a4c149091b05dc0b9848d00a533d60ec8432949b0f9c34e842f085a2cac5264c5f8a5e14c462f870c97cb01bc03585ba825f19fc39582bd17ca088c1cd8303060210b416e812f07d233ce11d824892a325441244b67843e089c5b3495192a209f2677c67d095a143c26847b18e420f041e187690e9e1ec467785410a9e1fec15a8cf18d62185436c4cef8e9e1ec436d86e10d621acc4d0861d056933b60e187210849294e38e8a5299d71ca46124ce98e862a6e41085968e7319f454d460785860aec34a872b140a10bc39c860693bf2504493854b0e42277c5f74ce7860a0b7c48f411d89fe039c16380ad023a2daa23cc2c70d1a1abc0738aa110ca1f1c3e480a5128221fc52286db16261bf429184790bea156a669c9a70e56334a672c8791791338e10982f699c3112c2724cab85f232ac36d4cdf8e6a2a9265ac67f1969337634880e70a0a112c66e84e30c9a0c7c60ecc1d0bdd33763488cdb90261fe42f74cd98b3a13b42778663096a04140d2871099af070c66ac5090a9616e24d5c6ff135616e2669c4ad0a1e19f434b8c29130e31e40d384d10a5e169a668c69101ce333e2258afe999b03544cb4ccb906a177a664c09d01561cea663c0c9099d33164068afe99671acc5798cb30db5330e33f86950e5229ca660c1d9197f03240994cbd8d661b6a65dc6db0db211e42a087f48b631abc3e387c9128221fc36d85b1162532e61db81ab085532de34a872b127d32d634a872b0d5532ce4a0880e8b0316242c089a099631fe44034c0b8afe302a657c33b014a06d454b8aae995b1a6449f4cab812e14f42684ca9955e0bdc653c0a910b932963b087410e76217404d82f899471694233863892e317744b84ca18d921b2c2d286390e252cae0cc819d1655327e0ee81cd161231ea56ec0ad15ba21dc43887c3100a2aa256ec0ad14661b6c5b5864915b9327630887f499371c4464cc4eb065d29ae41f8a6b0661301616c8c04992f0f1c64ac3c9134128d6251854b1469324e25180ad157926364c686da9923260c5774935883e24d408f4c8f844a013c143827d0c060982646c1b712ad04562298115098131866308828991702040764c89905a113425f4c8781fa2a1c27786690e160cba642c2d90cfe2fdc182820d06ba178441c86e09907161c2c483d8990329141e28946985f30bc33f8c0c96572cac1974c7f848604da63ecc3f09c931ee4ee842c9347268c4114c7989e613b40d380890209318e6318bc898d31f343e487fd10fe31a2574c4ef09e62ba433481a916590ea611183a88eb31d3c3ac80449317262c25f4ab1858a2ac2638c6b718e131de25184de98eb037409b4c73895a1332638c6b9134131be06684d3004204d2636c0e70a062a8432684e098d7140c38f8bc90fbe20344c18c6989c2192450e4c67858e02b45428b6a98cb15fc3864c6393620be25aecb5d116d318649384c298bf0fa431c4c5d8bd6211c42187fd10fe137c3248c0897e31b9c3328302938f316c5f88b09039a271c2164c5b83ba0b0c2194c598a9a315e25184c309be3156493880e98a7158462586e698a302b44324c4f8a7a177c626c9d5097d312e30f8468989306d426188039006046a623c95d0f712dfe2708b7f0235311616e8aa298871a54360866a988306dc08d4c3f8ffa211a61ec7230e1d30ee33484b11873247c1834c37843e002261ac7230d55302e605870c98670f0c618c1b3083d30be1bb8365119130361b28c0c95a7070c19d8ad297472e8c1af88d498531a5c287896a85530a9c154870e96a302a44d98425001e2d42150c2a1185130b633b821b05f52cc61738b3098570ba40a6835497ff2a845ff87dc92e319f44b84c29840e097a5e4c71f17912ca65948430984f0b1c1e2831c984b1a5c289859d09da195c5524c2384460b6c1c783029843077c4938702983f00a406c4a0385b20cb23adc2e11405011e0b081630316011c3ad8760964b0f9c5924c1d8ff21f2a60dc02b0891306616c8330982f12a425589228b1f138c27284ab0e7e163a60ac2e318270b94004458f8fea163c3a04c1181ca038449942d185a20b4c39d498f931e1b82607c781105530361ae837706f60df446488b711462f7c114822116cd302e31685ea98131a2c2c386fa980f141c2608b9f086e26825f5c671014e155c5f58be0980b0e741824c03868a02141a183450bee05143c787fa980319c4252854517d21b6a5a2c7290a262d125f2c39b17c92ffe3fe87cc97fb22fc1d088aa97f72d9c44e4bf9977a22824e0c4ff13812fde16c8306962313fc5884bf5879e0b3c5bd897915412fce1f3872b085d2fc6584842e974319fc16c8b7917420c125f7c50915792516338854b12890f361e683cb0e812fb64a086da97d721c440284c097d321c440284be92b30b044ac4be7894e13125f2c42f08660b045024be3830606442dc4181877a060420f4be18d6a0dc44b0418183020d125e7c2cf01c62f3a1a4c64d094e0d225efc30306020b7c16e8bbc97bb0d941b588ca97b71e240a24bd9915a0e9c46047f791560e9c45f455b8fee156a5ebc18906892f565df88aa97a712cc3354bd1837e1d025e7c3cd06392f3634e82d907ce0cb25e5c57f0dfd2f260e1841e978f037455843d587ae0f543b04bc590ba1fd25e1c363178306f420f455d903a15725dfc0bf177b))) (q (ReplayFast.packedGroup 6 0x13e428c8907067223fc347844b11c610ec16c8cc517ee025c5fe89c107f220045c28a6a998b083411f85e5066220cc06e8cc49a3f0b6434a8b79060a08fc5fe833107f22e12679c35d0722347a502c9c50c0e2814219805f00f233ca650c38718cb0f846324767859e1a44117824d042217bc3b388409933138c3fe864e940b2814632c6070859170e219842d07d233da02ac0550a26143c2e18c1d8d821c4438682ab0c72119423385fd0dca1b9c1d5857a8b871a54355850f0a260b6436084eb0b4613a4198866b046e08fc2ee8b7908ca17fc1d5857b0dc90916010824880ab1a5436086ab05b20ea460e8305060e0eac11f8245043e089c123832d06620fe40838715012219ac2ee846508ce181402a870d0b86169260ec69505b20fdc36086ab17fa0fe45c28331046e090c1208715183a002406b80230a3e170c386863908ce181425c866a8b8717142e1807e983b1b04061808d0a3e19ac2ee86050bfe1c342df86e497fb1a5416c83f712fe273c0d38b8496571ff441d43218d2230741904b018bd613943168c6486671a4422580e718fa17aa0f5c3e70d2a1aac58089cf066607ac67b8b2b08612c061f3806113920fdc33282e50e2213ac08343338d2a1aac552833300c227241fb872d85ca041a199c3e7139e17142d08b010e5907ae1f3833300be018415d81ea86670f9c4e7833316570b0c1208063034e0caa199c3e7139e1a5435584311656018c03b83330cca326465043338d2a0f9c2188b2b085a273c3558a4f0c72119423385fd0c12169428784eb0af625fc19783330dca0b8411f828107692ab636f8871106e177a177c897015a0cec352867f0cda20f441d87c30e9a270417784c10a7a152c2ab8bfd155a181c216843307ce0fa44a78d3a984b0e046124aad8cda0d745568c25842e0bf25fec6950cfe196444b88f31a5234c445283f7039e2d12556cbfd184a22a41d088bc932319d455645cb8d821a54355860713221ba4219842d0916172c0cd8a0518b635a462f84689ad3122c34a84670bfa15ec38689a70b4930fe61f85ea907319bc2a5883915591a9635288969acf30bc1bd8c23111121b62a981bd10d92c164938941160935962b98d578aca11a268fcd570db11a9637886a51a3d358e26984d1086a14f42ef883990721b72384c4d309a2121422446a59ac60b6439487190d2a1bc46a6890d0cde1a9411f821f044e088c19880091182022408086190e1232142a588fe8d4b1bc46a6866f0e5224346a182d90d521a9438c869517ee357c6b288ff0a96351c43886db0dba1ad430c88eb184623026b2c0c301ae00245368c450e1625aa6b1c6f11a86358619c88e29abf19fc3b74d5d85be02fc183486d8b7a21b436e43f784720fdc1964a2f8a1e030c06b8c4500111c263788d4d0cde0b6433f87190d2a266c1968003018612c438483070cd6088c49b88c108ca18642248a2f1909351e21d8805106e29ec2f28097041a0c1a68fcd351a852a8e1718aa294db0b8c53646e18962022426a46dd8dc218f436e41118a061c6c0884ac7811e347a427c2e107b60e2c197832d047208dc6a382bd0586018c427819f158e097a6adc1fb0465356634483c70c661bf2630c1bd0a9a3182673cce706011dbe1ae876f185d355e35a88ea82231a2c0884d5592da247a69fcb6501a200244e2c2dd138903460688d3e8223161c0884d5387220c12404c671014e155c40484c29a971b1c16d839306a92eae33f88a107562d945d582dd00122fe469fc22706012eae4508b6506060c1410f8bf882271c7c35d8b8b059e2eaa088c4a31a96044c0888d3f15793546208898c9a9f0dec4f14d4b8a0619c42a58d4a954f19c45534d4d92261c8c48a4d4b8b72209c414880d124e28fc0868b109a93230c39188c49a8f0e2c67b842a9a8b23d439889129a8734cc47a4d418e6a23d269fcc55147d34f630582a304bd34ee468833711c134e61ed842c87ab1a341ea87610b161bfa630cc610b71246648c888c946b19c451a4d3791ea34d619d88d295332a6446b4d338e562452698c8f10676233a5f0c67117c134ae1d383009a5334a469588da9a530cec694419d80c62814218819d0e2134be471833711a507ae0f584309a5b0b3c1e783209123224444a88fd0a0623ea44ac50909fe2412448c891112a13ec4494d2b91960cdc4474d299232231a693c67d0cfe2332034c73b0e7e207c2cb83bf0686108414580690e8134960e28413068607e414589329a471c7c50e4d2186ae1e344d081450d7a0d1268fc19f020d347605480330241166e2cd86cb0e21007e099801f026d346e2a586da968f1f04490874d10e22d1a68cc7211225345e2a9898c9a2b0e0c1ba88f695b31abc56c4a2b8676107a4e9c2db14550cae4e9832a98bb112c34585010b0e31725ccc683173114ee2508649179614ea689c6d108d1344615182a704152f4e365869b17a5343e1b6834495bf19e456f495b8d0a0e9c4ad4d0d8d62184436c4d0b8a86160c2dc4d0984560922683c2c305762c2403180f90665341607e869f0a22261a65ecac313c5151e2a38cbc993b0e0c17f82f7013e02bc32582cb14661cfc36c85470ab23272681c0f9026d340609c8199026933fe26884cd012e10d44da82fe99fb0a3c2de85b900ea064c3a04cfb85220a342f64cf984261cfa67bc1dd039a) (q (ReplayFast.packedGroup 6 0x87454749b3814a06d44d94dcd8e461b046e5c6e709161ba26e4c7291189371e473872911c137161e78b4e946719cc0ef894114660be26e1c2db06092676232899c9b831eec17a4a21872a053c368885f144136fe05684c29b7b02745b74dbb87ba0d426dcc56f14fa1ba26dbc02700a536d62a58dae9b67013c1434db18dfe0a6437d485580b62152556c61908762ab2555c927155536be1c08619042e36ba425c6cf109536be35a867315ea252c36f4dad84aa09f26d5c6d1029e0d523c5c6030f1536a60ee804902f913c625a84f09b4f0d5c3bc80f099232f2464887de99530ddc3398ca8994f1abc6868a450db6185c2a089a0955f0ddc33781df12822abc17b8ca70d4936962a981bd0b0e14044d54da38aae128c27e8aa685470694196820b054610026d0c67d0e6a14644d64d9f876e0ee438886cd11d531e66b284d092d712b44b58c79034e1c240018104984f1a346134d9d829e05ea6cdc14f10c5362653e86810ac61b926bcc03d026132ae06383049893029c6244c6b8d1631aa1a4c4a5069121a6222886898cf00d46bc410d8d1e043262fc6cb18bd314619b8c50968f19545a3486d8e4221b25b8c33718cd18ae19d8b7085a70274169444d8a9619c438d86af0db621ac27d880d09461a2c2c38871100a12fc43a882d0899189631284650c551ec63398caa8817102c3d84d638cde358a6b6c68f1ad9351e33a8d46990b19bc6424c498ce2312260ec68318392ab63388aac98c70cec6314c6b8b0e31aa1a4c649069121a601388689b071a3c6c44d798a1a360a086c5050219044e3458112955719e4555453b8c8a14ea199c505066507ae34581ea9a3f19d42ef45b18e3616c262fc46718bd327e1d08c9e93470cdc4d14c818e3a3202636c69318d92b763388adc98a319e462849458e4225125a8c33b16a1335e19a8d78968f199c68f4b058ce22c1251ac671168d26e628589b890db0df4436445589f628d208ac4550229323e0028c8e995f0dd46574c678cf2319a4efc67113bd31160038c4497270cec5c94ba986722ea2433c2e710cd30963398c24823b0cdc08e4cd189fa3342649c72119ad30062848c9297430e9c5d04bb18d6630025b8c67917610b4e1698b70969b0df45a64b3d857e2cf2686c66f1a1934b63468d2c87ef1a741fb4a878d3e2a1a6ccc67f14e5310e33d8c4292b30e844ac4b8b8e3e2e2a5d1c3651745365e5ac88c09437017450d49c18d3e27026cacd411219364e33f8c229b2319fc5fb4b598c3e2d625bcc67f16f1344e3678d12873b0e745ff430f89fe0c3a6c7caa10f9e1e7a624c5571891363629e84be9b1709541a94c4f8876196c32886e70dd2183c6274cb18cea128c22584fd087617bc65884c49b1313f422584a30cea10ec2f28833107620343f8874d09c6116c26280dd0062025c09a4d8792ba20ca6c2c0cb044e0c1a6c0c51b1b01360e24b81c108ba2da65b4811e9b03000c34b86990cbe1944066803b18de35fe68081089afb09641ac4d7b87222ffa6bcc35f1af1266632889989af30ee44324d778c3e1b9a6bac0e70a06310256acad5103535ce34a89149ae3252c36e4d6f8cee10f410d85e49adb112c282811b0efa1dfc40681df09c635ae31f82f89ad3142433c87210a960ddc56e4bff8cfe34fa29ac1a90a6a169a17fc58717fd0bd617a864105fd357e1ed82e106592cf61128b3c9a771a7c5634ccb87b61b1c665426184c20a02698cb09165a018a1f6c2e104720fb41964d2981a6002268fc4cd09a200ac044800899970e341708a5d158e0cba662c3a50aee1baa650c66909d92ff639883a5138d2b8e1d18ae296fb1a64256850f18522df4594c4630a5e2b6e6778c1b09992a8e216842f057633da4dcc1b70a9a26e4535c0a714fd293e471833911e928be0038aa2940b203426f49c1896a040427b4919892e07142de488f892e16ea3b3c395029a05ea352c66f1a1a32ea2e5c3130bdd16be337898c87f310e421e8922861f10ec33a8cd105df2cac2f241eb8b0e348c32484de821b112c21d8675021a17ba0d2c331034a0cb2086c841108e249c3fe89c1021a2bfa097cd291232223a02ac12f112e1a94489867b00aa172c0f5839f1a5d0156352812f122619ec34a86ab112e23d469b833900aa238a097c8970d2a1a941fc812f0cde23d44868d3706721c8433f88e30d560bbc1bd8619107223fc4d38a2f1a3e2fdc642820d0aa61784456883710e233ca177c2d90cfe1c8433788c10446308c5bc8bf71abe23ac5ec8a2f15b6154c47f8d4710e104be34a86a5025e19bc1fc88971a5e243446983e703d6143432c86530cfa0fdc1978a4f0e2223fc0d386390876018c30485fd05de0b0c4c885e508621864106807705022302097c3f9112e1a9433f8cb503d62434650812f0cde23ac46086b50c320dbc18789070a1e23fc2a5843b15590c3e65088eb025e23041b7861911c60b3c35a867f0d2219bc65a84f90896039c64c87670b5e177c2f08439087a083460b8a0504a20e7445685530dbe21ac3e9883f06860c3c2f745af906620dc406887109ca1b7c2d786d887f3225c35283f914d619fc65a8aa503d613e428c890711c604bc33788ff19a2230421d880f0c32332a535c3f9112e1a9434a8d2f07ce07ac32c832d04822ca21fcc8970cde34dc34a86a5112e19fc3558aa511ea) (ReplayFast.packedGroup 6 0x328a48bc35d11f2245c6a483830d2222c447388db993e2e5a429c689143e214c6658e2314fa0d74373860f0dd2372c2d686870c8a18ec46d8c5f0af62ff455f8e3a91b7240c4c889d51c71214e343885311b5332e1ae8a1f0d0e388c35586890216143c4c98e371c660da44758ccb1c51312e52689d8932729f44c94a1f8d0e388c35586450c8e0cec6258a1f193623f42898e151c7d383e4b28e3891fb191432388fd1c2238e447e4c9b8d0e143c39c8e2a922324442898e40943f312c3438e230d560ddc50f868f1c1d312e19d810b05d616b47188c4b15fa244a625ce311936391c19d864518961f043a68e3911fd312e3608e230c8e18ec5b582f905ee029410b88a711760eb43738dcd18961ba264dc6871c461aac2d6810b1c62147c723840706ee0d7c70f88eb143e38f417083f11935287e2038e471c3e0d747188e230d0e1aac27c86890c8a18ec37386e90c1e14f450f8dbf100e24b44c84a1f86be23ac1b986871c7622ec1f88a1e9c631a1c71186ab0a1e38ba711c6891a86391c394810b00aa39141758afd1c8a0ddc72387290216015438c8687121a38bc0e1850d0a1e12b44c38e231c6203743bf80970235391e344891495cb1a245724e458d123532721c22b076e0caa711c6430c7638bc6148e2319dd3906347890a9517390454589169c831c8c394890e9c7f1a3c47d4e3d8d22239271dc69111b938e62858e08974f2e9c2f04e378d1e23c271ac56913d138ce34788a89c63190c32381df12821ec2717c68f120d38b62ce84ec9c571a3c4824e2991c61a4c4834e278d22238a712c68f121125ae256896b09e5388e29e857f1319388649882f69c3f0bac36086cd17bb23ac1af8bdd11ed212e42588e491b71a4446d4e1d8d222282625c567189535264628381122d05660b9817d0a66056245cc9f511ee0e0445c4d1581a611142674b6d9a2a22bc1bb88a4962f2c5c23445618dd2372c3738dd70ac211a430f889c90a70d7447c8b6d0d82373437486e71a9211a430f86031172214c1b388ea9a9314c42b383f1166322941b488ea943f0d7c47582e10da6287c1ae8b310da60d741b9837506be23ac50f835506a6387458b8e1f1642352457d870f11892c8659084689c3f37342bb88b09c3b1b4c50f86e90dda1c8c6a4861f0c4222c40a784689c3710d42674e158a1638545b54e199a1a084c40a4e17815a0cec5414e1592ca38221a7c399069d306e266802b09a127a626684d113d2306a55fc50b157d380633d8e009c271f0c5b54abf9c1210ec55f41f383e60bda6cdc4b31b3538464b28b6a937b02140a289bd01e1383e487851312113836363867b0dd911be2dc846f0b75381e1df8e069c170b841984e09887629ba703c35f083d31a62c38c689c0b1cbc5524e038cf61cc41c686e69c031cbc3554dff872e1bb26fec7311bf70e342ed83db048210b26f5c3ab1bd537e60ec886e9bcf089c6f34df78a962b726fac0e718a100fe01f82489be7020c4994df18896137a18fc1f7063d37be3bd8b769a770cb469d832a9bdb07642154deb8d06031c5dc4de9896200226f3c0cb0601379606e84e494e31a7c5384bc186ea2f026f1c3930609338e671873e9b6708946d94dc5859e3712602c0d50d0a301265cc587143a32e42dc4cd98d3633622e4c3770b91378615989a0969f0cd416383c5169d29d634b8a749bbf0e4c689492f925e292a6eec56708d1376e34189c49baf19ec397856f0dd1374e1c58c5b13ae2a8a6e8c2c7066a0bda6e7c1a507da018a6afc37b0ce2152c4c74a938cfe2a4a689c67f1389322e48a871d11e92bf647f8af991a6225c6b4890c951f26c449545c98e3a29122dfc5bf0b921c32523c3770899288643e86fc92b72a3c48a47bb8f76046a142c68b119d09ee1ca827b050a2be22edc6991abd0a161ca825704f60a1417385db02960d441ac89cd1a26122c0bc4285872a095c13d821d0509222e49c8983184e219e57e86fe86171a64185485b948e322a425c37711b509ee0028a21072a014413d88668bb7286457c434f8d8e1a044c9420584ae0e54173834f0a320814333866306a60d6413d81a1043a2be415f8d1100c50d3e1738257072a176c28d82050cc60d4c1ac81a104f6095c1ca8af913ca0afc1f9834e8bb719f41ca80051442212c4338b3105ce256c6e7888b04ae0d4456386630296216c6eb86cd0d5a374447a8dd3065e243448a85db1bb30f1447145db9a32176c3ef8983143a241a6ebc32f025d374e4258395000a28844338051055e2be242dc67d13ba216c0b2842a909709ec6e989cd053a212c0d082bf00c5375648a891313fb1abc50e488b895a143c10245db8bb6108a425c257000a28841ca8179109615cc234460d858e2a822edc1c3083a27f4445427b84ae0014510839505ce0144026846913ae0fcc2ed884b0d9e06843f984031a220aac13d860c9ba7095c0028a21072a0b9c10e8af91686014423485db109634440d080629ba3001451083950d8e15d45ac86ec9b9f197c351820492b708844ad434f853a0d3a547c71b12190d3e0a8840282db13340b684d2840b19f46e78257000a28841ca8709040a13342b9816d109611a2102c257072a0b9c0028449090e12142448a8f050608144e6829d02a205e41a781a10cd61a6434a84029b9f095c0028a21072a219c2b984cd090e)))) (q (q (ReplayFast.packedGroup 6 0x9634c82e5066208e40ae82430261002e34c89db001200ec012869913b60c34098817b03de0cbc162800911d61aec0d5851b09f2042c005806913e62e2c43e87990946233407688a680d313e428b851b11d60ec435d871f030e233c47488a90cf2160c2c580b10a9a0a7454082131002202c3e9895d0fce1e54253806902c507be0cd81ef08010ec61b1835f113d05ee09880250d32276c1708e0b065e272c4e6807702f6002438f851b0a2e13e411f802f0d4e111c23184650972177433586c7120e262c47f429d8a3627cc28b8187119e22a421d874b150105ee004835d0a3608fc0178447090a121c1438e0d13e9009634c89db1c8e1a644ed83ef13a223ac722851b0a2e13e409881ab1806072c16286590cca28042008323053a1aa412489f3001208341df86bb0e3e089401289070b0e2e2c4d5888510fa14f43ec8835068a04ec0bd8ba7076127460048e110076065415b8225047209221f7ce45142227441f7806282bb39140ae47a18e761e8411944619306118205bc017016d23a638f8c0911d22e944134c95812e0c1a604c8fb130a22a20f5c983101a2bbc0f5890888c3203441f84df0c921bfc72185ee832b00ec0628e45026205760e58062827b112c2c384e512e621fc40688270e3e06f409e8d0b1c3e11bc31e8c090dfe35643178c9481db0dd40de858708961c7c35d83bf17160b244d58885110622042a885430fce1f643fe882d0ff210841a284e51c3e04fc04280ed0eea1de43f483570c5e0a342f8413d837a161c225871f09ca205c40688271a16387c2dc846f027a0f24724413d8f861f9c1ba86ff14721c0421086b70c6611844d087f50f6e065409e82b502ba0bf410782150e7d39261e389a118e218bc60449d19c8a274450081cb0262391e01d800883d7112c0f54e45807a075c0984ba593062e9262fc37d08992f2e0e58c5e9403280419544f7894219245e584f69c831c7c37e8d590c5e2dca71fc54d037a1c7c4d5864915512e9635d8ba4989b10ec62685e49c7b06f468b4811889606f42a6881118ed38ee44187fd1c6f112c63b4a218c5e1e645104e35988e292a0d9c6af0b0e1c7c3b2898d196621d40d981c51c6720b44d084950b6930d63638c3498ff146c4534aa98cf231fa0e3c67903be249c55441878a3623ea039cdb10b7216d40c38073038d2c560a68b1500c538c61ba889c9c5b161c715c1bd06fa345a712c6fd0e021abc2c389089c471a041d689929c3f06ec4474e1d8b7211bc29f87e898630f246184c778b0e31da70ac2cd01d9384e4548b8b114527d64fa88d506f622ca708ca0911920d844594de3836616e26d2c6831bc5262e2c384a3089a22bc0de854d0cea10ec4c585b89a931abc6d24d1b8e3e27dc4848901115e161c68d4c89894621f444189270ffa3222601c12b18052f0e05c80c5001121e65e188791715349635785530ce6263268dc4a318fd34563398e20999705f40178577088d300e0eb89ca97af2f5c6014cc78d0a0c1c113870891af030c06b8008850b01ec14288d699471a0471a4c9f829a025201bc45b147a00da64dc03b049131fe0588c6098cb188414346cb8d921b2c23444938926115a5eecac30db115e624285789137078c0e880628d0f1a1c44d8a0b15ca145c5ee407b80f6389a43dc133027203ec43d4c5f83ae018a61ec729121930d61cb86e68c77190c31d87211a352fce3608c3c942715d4663407b942638bc3438bf300f6225a38ac715161d2fce28b8c8717bb2a1c32b86aa83df017c0f74b318cf630d2574c5070a0223ea573c1b31a492afe2d287169427284c5724a4d95ce1a3434588de94271a1c5268a130a3a282c54cc5c70cae2a1a2e3c51d01fa1aac54384ef0cd2171c63f830a949b1a1c5058a130a2e287e07e8ae8942701ec44d4a0b8d12390244dc6891135275636087250e19245e1758bdc92232cc41ba835f1145243e484836b11d123f60c983d891e706244de485382ee05ec0cc807703e11c9e1cc83548e27159c37446478e4e282a22ec5731a290a7e1708a128537124c22e41cd8d9a0b84335407b8d12042c03d8055122901ee14d807b0cfa19ec32286470e261cac0e68ceb1c7e389471c880b053e384a0e6c85305361c4c395807b0cf6243c14f81cc90a70a6c389872b00f619ec322864710a602b428489130a960a7c56f485380f619f447f47138536101c03d867d0cf61a243228647120638e440587c31a66245c5b5429b8d12042c175829b00f61a9c03d867d0c8a191c723871310a633ac71b8e3f06ee3852429c71311ea01ec33e8377039a35a447f47139c8e01ec33e867b0cae19143438e2511ee240467584f31c72243c06e880b0ea2385a2e2c5131c590a7e1ae836b18ca23aa14dc0551531073603d867d11f901ee344810b0d0e388c3558a1f039a244464d829b154a23cc34888e100f60d7402a88fc85371a24085829b0d0e388c3558689039a24447158a1f1c6e38a414f835d193638fc32286471c290a7e1f38bf30b8a293438941cd8216073402a8e468537015472041cd839a388c32286471c5e269c70a88fe839b287c711868910a6245c2d681cd06ba1a1c47a807b1c7a0dac1c188eb1ba6387203dc3e717e610b403d8c4b0cca0cb414d8d30839b0d743438e371c4a0dac1c188eb1c661b341f087110e1e10b4217829f039a) (q (ReplayFast.packedGroup 6 0x5ce4068e36825b1c7c1e28517066a19e44548b5f104624e409688bd06e624ca096c27b02e62a345e18009025604b45f34b5f8a2e0cd433c83c50e3e042c06e8a8d117a0dcc10b843b1ba203be3e089210e9a1f8c5f180ee951b09ec0b98bc3151a00224ffc4a109d9020618d8081063914a61af86bb058e0f1449c87d31306309c1a28b9d0dfe02142948b5e92671ee43ef892b1866028449944438166110c4ff8774985b128432488668ea70b1c3a9888a9827162c6f14be7844a304a3dbc4230b7a0a443db40ef883a30cc15982b1168203ba116c0a11b49000600080ef045a2d02581c1c5084601d42de4775816630b23b8c9c51376193e6f38008816b1d3432740818102130c3248dd50dfa1de414b83568103020407787750ef21dc41ab80b5052e00645814a8d844a00ec027802f151a304a5f1c67901422f9a000c74500021cec3bc80ef00b2015c5f183d50d6e2dda546c15d088e0adc546493386e60cd433c87b90fbe24ac6e8841d0166083c15982b1126538d600588e29c5b1a5c25ac4b501ee13ca632c3ad007603140278d01027200bc0eb8063056e31942234dad856e36b2710c1bd06f2107a0f9c67303e538464a5892a90cf24e44c18867104502de0fb80e9016d206643586da88bb19bc6534205840a0e543348663095e12c4004835308ba2062029c3ad0912014a6f5c0cf18f935f61a98d7d06b112165658485095e2d626f2c697095a19f40678d5119de1b8e26986e3060225b4182802d05ba0022445c3c5111521e638f8878928f06f438f8553128d22de4618365116d3776634882298c315340de871f135618f43248c609bab128c25380ee96df19e40508b6e951f19e45474d7d8342055a6a8c67f0d55100e063813282e71b1c1cc80b905d20534615835904b20954201817302ee01446ee4bed85d205346be846888331abc38f84190812354220cc6af0e3e2c4c4d5887d08322fb26a9c0c70cfe0b6c6a94da5894e2b7a3dbc07500b7016c3db82b493f308844fc4a8f86ea02c4547841e8f7b198416286690f7a0c726c2c06f0b7932863308ca08d4f02e43534c618d763184475809718f9342e38f88dd11ca237c35786711c59332e338894786fa251a63fc71f09f2228463f88af11520f1460c4947928e1d92581cb030df932260138448983319c460c46a785d21a9a63ec2db1b491a9e07b86a68807066c201477380021dcc05a4c59841a17924bec2db12f930662c3854b191227f2200c0710801304e0278cca8af3013c0be8173005e14cc2bc4b278cc6025250ec3c5077e2362353c4b5193d087e384802d09a5002e005891480d3085c17a400b801601a405d86990cfe1aac35388f50e6e37ac4868907115a1c6433f88ff0b0e0b642a68a1d1a8e20aa05dc2d9043e02ec42d421f8076033c3428307043e29e66f4870892ef025c09e485b819e1a141838d85186d04f633a8a78817702ec07a813480d301a447a40ed889619dc08584a309fa10ec6c1845b0426086c3f587ed101a249c57f84df098a0644040885a80d324344698699001604f401d803d00d219f4121824701da03d407c812500c61c241f686670cd20a8c00440ed93b6304c198406980161a9c0348ae901d904f6005813d0d4e25da09ec0690d32002c59386a71832241c06e813d1159306609a89db181302f4601c0cd00112c9e00580690d4e03b6076890680d3002c3538069007600f46018ae9164d300e01e803b0d3219f40648ba70e12090c12380f50cce19a40048dcf05452c9e00586a70d322c9c06e80f91806018a593c69913b62f0c0998c13139501a600586a700d225de280890680d3002c353869900d219f465680c9174e340409c80dd0e6e075c565806309420fb448388eb0b0e25dc5c5406980161a9c03480f901ba302403181d70272241c2c3809713e61c7c34c8bc319c208dc5368025102e25cc1db88c10f8621fc1b98217164d302634c8c0387da23ac48385871716220c3fe8ce080d31a6403481349777250426b4ba7819204d40998e45007630544e54ba58d022b2a593ca3905f92b2e0648aca95530b2471a4a1f8cee192c7104a1d89f62612508ce37114d27464358461901a379423049cd953e14042258c7c9363107c3ef87e11306077c51c82f6890b0324242496f8f86134c04b82f49237092c10548e9831e138229cc539097122964d882f4902323245c588ce8e9711bc48d89a08d4f1a7c50f45b38d060e4c18144858d0215d41d68b270dd9100603a85ba87df16cc20f429d8b062eea10ec1c70fc107be3348a868017002c48a4069818a02e40344025843a2864124400b921a002c34c80250176032c093806993b60022012c6991b22247c07a823f1831002e28d86990a2e13e4005812713b601a446588f111de161c5e1844b004a2292034c51b0a2e13e40348bc301da05ea005c8f50016146c28b84f902f601a4076c8ff0b0e1c7c2518aa91159002e005851b00d223fc2c380dd0d3213e451f881312e61fe443f8b8b11d60b84076832d04562a7a076c4f901ba161c51f897310fe2e2c475880f106a1c7c1db8a1d0d5a18f435486a71baa10ec2ef839912dd002e00588f4804b19e40588c588017002c012869905ca0cbc1db851b0a2e13e4076817b8e3e233c466889f0b0e2042076c51b09f201a447f85871c7e22b2034c517120d) (ReplayFast.packedGroup 6 0x21f44a087711a92229c1d38d4f117502ce28b86970af1020600088ef0e3e002c46e83c5016a240408589f706ee0b1c19a8947010223ec4fe88850f861f3c49582f7063602dc61340818016000446e88ef066a0b1c05a890106ee27dc38f83c50a2e02043ef886b083a107c61981c50b622bb465340818d2e23bc19a89f712021abc3a940738e3e075a000c0b501020d7400088f7089a23c428b869700e615e4465407386ba23dc22688f10a2e042c1ae88f7089a23c434b871b0ce2152c3b28875105a21c4402886b13061abc283843b150212fc039801189422cba000c71f01020d7405a810b01660f1400080ef15d2044c357854b0ce2113400c8765119e1064435887110e621d42c587d31306201441686fd123205cc45483a7072222f447582cf068a35643178e4114760f545ba8c070c3a10dc23e824d0106004439d41738e3e1abc338835d0a961d9443589830dfa21d441688770fce06f421085bd052218bc5ba4113816603bc46a86751212128c0b9811311d50ff63c78b7682e71c7c6a9898a81df145c34b87371aa2234a00cc671078a251c00c4001816a02041ae80b3078a1c7c085817300022ba429a8a471a3623ac1ca874a80030d740598335058e19e41e2871f0216136428b86970a0e03bc2a58765045a21ac43b88751272260c61687e7105a2d3c6138adf18662c0c00040ef8a2e0d74059850709b21c7c1e281730cf2002c08588af087603bc1ca83fc8167002c472844d0a0e237c28b86970166231c2bcc7371aa113c643888051501020604088f487df179c43840818a0e02020ebc86b10ee260c3f383ef1625020605a800b16721c7c0eb8a410d5e19c4040837d1c5611342bf8a8f0d2e13c4469817b9a26193a040c0b503ae29040058b3902f60f1438f8ae703ae002c05a8b390102136452086710a961abc0bd83c50e3e042c29488eb185e10ec167876500322c145d8886b10e21064414887d0fa620142c586fd14760d1414a85f90e3e246460383d501062f6a294cd9311a502060408a8d113d02060408a410ce2152c38f810b0a521d94438854b0ce2201421d8a7b0c3212fc2f384a7002e08443b94081916619fc6898de717f5006638f854b0ce21d9443a882d182621c440283c50d5e21ac4c186fd10ee1f9c49c8a5316060a4404087610c9a0b4455e8019097d14a66178d5313e9075e05a800b167205ec1e2871f021605cc52381d682e706f40b941d7816a002c59c817b066a19e417583c50e3e042c45781d70a6a24244758ddd01ba111c46189f5126624e44068983169e31dc2f48e24888f09ec5e18135026600ec0ae800904aa0ba40a68b2706b1075e05a800b167205ec26c88af066a19e4163871f021610ec07781d711d6245c29487b90fbe20046e8877505f230cc7038be30426025c0d581c50e7621ec144876083af1a9c13d8bc3001200ec02782250af2340401781d700c6111c15b848714d103be19a867905d60f1438f88c313ea24cc10b89391ba203bc613417b8e3e002c472854b0ce22a34463884b0eca21c4402817b150222820bdc00b151a231c283800b02f6239442580b38e3e19c42a5876510d621c443a882d100a2dbc43b87c3130610ec53d8919097e02cc250864d16be15fc589841919c62e425afc69709d9179e41b85e696731c7c27c8517167206f468583c502e6290462f8a8e9673145c27c871f021631fc0bd83c512262b9c523c6710a960f1438f82c7066a291c1bb822d0eca21ac43b88751272260c3f387c3105a309c5a78b03186624ac000c0b300012b9e60c8a8f919e2a3633f8770948323545aa8770902326ec004474b918624241e2871f0cf20cd445c8a8c82f7239446f8a47089a231c6a98c2e816b02d447f412d837a2f0456a87df0fca260c4168d230e02387c35b82970e9502d647a8507025a38d41e2871f102206f40b9817b016a290446940b58e3e0f140de81730cf61a5c71688d318c20e4c2bf88eb09da3284250891f060e025c16786bb0cea02d453f417b8e3e0f140de81730a2e05ec520cc611423161c4834811825a38d45088a41115a0eac4084a4182162a3a508ce35025a28440058a41115a0eac4694a4186ba19e41fe839911590ff619a82c709b20f1438f810b07fa23ac35d8a409423042c28b8a8f10220eac1c988a91c26220c3fe8a109023227c46783991c762042547c35d078a1c7c33c83350a6a23ac1cc839711522274546ca8d126514d633c8ae6825b141c33d87711c6a0f1438f812d037a05cc469417b82b6145c0bd4173866a2a3a096ce35001604b44698e35021619e429a8b5f0d8e05cc48345359c6a0cd433c82c7078a1c7c005810b09b214d41fe88eb0d760d7c520c5290f721f7c5678e07083a025c0d582af027204cc12180dd10f6208c3e387c90faa21fc1a186fd04962ce229ace35115a1a5c19a8679078a14d406e88230f8e077c52088c106e62f9e10b8dd0948338b413d8009044a319229ac6c709e613bc3348a410a6a1c9a096c8d3021619e40968b5f91d62b9e57384a302252b9e1af86bb0e3e0f1419a82c70cf214a43dc87df104e2b3c5258e071866107405980a1038a2b9c3eb87d50f9221f46138001169d04b609686c702e52a361e2871f0b0e24e44068983169e31dc2f4870082e7128c21d81730cf219ec4008833097e14f4376860f0bbd))) (q (q (ReplayFast.packedGroup 6 0x1dcc18146ed8d06339a1d4c1c30a121c7c1d487270e6e290c3768b028e6f1f8c3f28781105a361409043a9875223ac38f81c30e6e2e6c21185090d7626ac2c587750ee22eaa3bac68319ce344c5bc86b70ee700a45fd477180b60a4414686fd12f237123a5c0bf11591c9e34187268e6f1a0c3f2882d0e021c9e04b8ce68ddb303c090460b924e179a1d4c6ed05b61b1c34183a90c16344c6c98303116a00a45d48009117a022c04686971a960d6469e897c8c171a0c18243a985b61b1c341869917722de40148d1307520024044808b011a382c1ac897d0c160a82380c5090b7a1f843f189270f021424090845309811bb616d8683012e0c12371c00d0eb11ae637486c716b91ade16c83a88bcf18f455c446d88da11c42f346a78396234a327c5671b3518c636388ea8b970eac34185cb19cd17e604481ff0bd300a400445cb8756344c5df41cb839623d22bcc509098216f4229812087fb05142fc83fc8a771b1c50a41cb839623fa29accf11bc1121640a885d0136318a0e5c1cb121910fe1bb86af0e3a1f7c3f0898314661bf42aa862f043610fa23ec5571995111e2a287e88397072c2d8833b1ad2244a21fc1df14660be42a28bc487ab1fe43c142f1940e17220e5c1cb11fd075e0738ddc8397243438f85b1067602b428481c3172623ac0e583c50792075c1ae839907a9075e0e583c9078a0edc2d8871f03862e4c4758509015a0cec17881d707ab07ac0e387e10efe20a42128a83088e16e20f5c54d1159075e056833b03ae0f543bf8a8301ba07ac47143d583be085c52f42f183960f141db85b10e3e070c5c988eb06ea0dcc45681d791c6075c46041eb8d320b8419741d78cf61b1c2bc82e10e4e053c59041cb8b62075c1ae81ca83af070c28480ad06761c7c33c8a2b18c61f7c3f087e30c96193416382cb059a260c0ef89270f02348c37f8a6f14be2a0c2c5801b0f35072e1ba88ad0b621c7c0e18b9311d61424056833b0cf2172c0eb888510fa1f9c3e187510f9e108c54181211486072c47182c7063607ac55941cb906a072c10686308397249c28480ad0cf2072c17d41d783861424056833b0e3e075c17887e10efe14d2178c1d70e3e070c5c988eb0b961424056833b0cf2249c41a85e9173e0834109821b0c62238c4d180df0e7e1d1417887df090a10fa178c1c30a121c7c52181210efa1e04242882b16ee2c0a0ebc71f0386172c1b980ad06760bc43f087c70efe108c54181d711c60b1c071831b06970a3402d41d78386142419d80ad0efe2a0c06e871f0fc2108c1578829172623ac36386790d320b840eb820d0c6220ec197874d0fe60f545a18a310a7a0d2c5ac853b1c71075e18681c30e3e1424414833b015a1dfc54187e1084619e423e880b0f860bec32582cd14721bf42c581d70f6d11f638f81c3172623ac36382e10a120cec05688290fc219e41ea81cb0a7a0bec70687bf16b224b40a7863104ee0d62178c71f03862e4c47585cb0a1202b419d8679124e20d42f48b9f041a0bc4109821b0c62238c4d180df156a1cfc3a2847d087f1fd45bb843f098118c636387f3009a0afc143860f132117a60ef871f0cf2152417d853d0c9628e47068d230afe2d646cd89068b970dcc46045b18002225a2bcc5770c421bb22a4c1df15550f560e1871f067636fc609864907a914d65218120890b1adc4c1862f0df911f635b83c50c621bf444287e70f9e2bb4211444799fa161c3bb80f1045b0b3411643d58f6e1bf20f5c77503ee0a3455a41d783ae348c37e80f105222d020ebc5490d6e31c45bb82910ef62ebc38041cb8c9a38220e2c6b90b061bfa063c0c71a5506ce4aa86191ae10006000891482e726d46e8415d8c323202084c673066a1abc38e83c51272260c084882309ba2c4a096c3350e3a1abc16383770ce20f1451081090f7221ac6e8892b0b921d9400b80a10a8a20540fb879f0f9e2d3a084c2c712b90006000890c80a7112c3cc8c991082172a005c9551296278a000c8f50002014c00580cf0a360424089c6610cbe331a084c737127d03be3428c3a81670d746e18c0c8017234c000805301de002c1e28335021202cc33989470cfa146c39b88ad127e032432f8d810e1102ce28d89090b0e0cd41e2871f0a0202cc6ee81eb115e03743ef80c914aa04ca084c335078a146c38f835d06ee2db445c8917088e242406e85011bb9002e000805301de19f428d800b11ca212c3398113127e197c084411380a61cda084c8df0b0e2394357871f0a02112c71e88a10192134429e8d650eca17cc43581b3078e07aa077c737134d014e000868100a6146c46980cf016e1984334893f0dc6134205bc0cf10b612c4663405380021c7c005851b016a238c1e282c7066a02dc02988ad037a2f0456a87df0fc21f9449c898303be20b461389070b0e348c074863d0d6e1ae44d8892b03ee02bc280871f08de248a029c51b0d0203245658a130aea03bc2588b4b021201740e58d0102ee05d401d805281df146c34080c9159627ec09986670cd212c401d81ab02ba002420f8235048e082c3ef824b04b61f4c51d88ea816f146c340837506e6230424288ac816b1a0425686971852261c0d385a708c6158c56d40b38e3e0cd41e28ddd01d6161c0964081841e1cea000c00111de002c46e83c5016a240438f8081119a349c05988fb13fa) (ReplayFast.packedGroup 6 0x17aa19ec67106fa258204ec2eb112e0c3413280170d32147433f8e010b8e0cf43e88913002e19fc16c86710166241c251809d087613f4400886b176212fc68683fd8aaa1fa204ec6af0d32147416c880d13062c4c2bf8b23120e13f4225809d15fe079406e89ca813b13f42258aff01ba100c099809d11590ea625184fd1be10d1e2a286da85bb25f40888c7d011a17a214ec51d1c02244a132c3c511c6099444b429188ce1b3c58d4265877e23ac17083b70d32005c28e8147076e0efc47582e10d320cb4115832f01fa025c6588906849f29b40044147961e00f40f28138828b14ac2538146813b025c6d14017802e243204ac1bf0ec101d60a688530ece02540288663096e2fb2039c67f16f21a644bf8bb90bf20cb200bc4070de212ec0e5801711a5006616788ea802f19fc039820d002e0c0c18082df05ba2ef412784070de2000400c88eb112e0514456401780e6083400b8075003223ac12784070de2000444b8265028a0272132c1450d7619fc38f826511ca0b3c1d4811506ba2f2420487df0a7e24e43e989830dde28ec1a286fd01be0ff208ac8af1aba0c044e2811484cb19fc4578d5d1b221a645d18097022a2f244ed87e301ba1e04541424f803201d400b8073041a093c4898509080e293c5bc809d18c223ac35d854d05b219fc38f8d47137221fc24b829c849f101c37885b0822b2ef445740198cfe005c039820d05b6006203ac01700ea01ca088c2db0b6501d61df88eb05b619fc106801986060e4c48940178de2101c25d81cb11a61abc039820d0cfe005c00c80750ede251203ac5090386152c357871f077e0f141e383c911d60b6c1a383070606324c2de809706ba161c4ef8aa70fc21dfc2538ced150601d46d34019802e19fc2a5867100e6083438f86f1080e12ec0e580011ace11343b2886b10e221d44c18805105a141c48c8019111a364404b8b9f04ca23ac1df843715dd005e33f854b0d5e19c4039820d0e3e101c00b81c30a120ce40888419149e162c12782d91b2202cc04b876513be2a9c43887e10efe20a443e84a7100a10842de86fd052201d46d381150231005e33f854b0d5e19c4039820d0e3e101c37880011ace1d9443588750fa6260c416850712321064609858304ca23ac1df86fd086e025c00b8307058a28ec1a2829503f237ca21bc71f0a9619c43b2886b13061abc1df850710ea20b448c8871100a130421b8e4084cb1c7c2a586711ace1d9443a882d182621c440288770f2a1f9c106833f05b60c1c1818097071e0e4455e8889110e129c0de8b4d028e058c3c6826506ae0f1c21044c3878a2392204c3bf0d761c7c5e487df1306070c28487e5105a1bfc2de8919053b12547204089872234fa039c0730de2101c25d8089122501ce37884070002225c039854b0d5e19c437884070976072c469867f0e3e070c2848a4f08320b642c5824f01661b6c435887710ea260c3f3882d0dfa10842de829100ea0a72059c35d06f60df405987271819093e2038a4f0d320b6428481c30a961abc338871f076e0efc204832f11d61b6c06e887710e221d43a88805105a16f433f81150232025c053830501e30e4445640738de2101c00088970de2101c25d807307920f142a581cb11a619fc38f8509068e246464985870e3e14242a581c30b7a0f241e383c50d5e19c4261837b0db621dc43887510f5e20146de8b910ec21ddc0788a83023e029c664849516ea1b8c30a824f04e1130e1df88eb08db364c46043478a12152c35786710e3e20c44148751124e25046de87650dae02cc04b8b9f16222a0c26080f108ea18443a340738a961abc33886f1080e12ec0e588d30cfe1c7c00083471ace113436d889310d621dc438887500e6260c3f38805105a006457786fd16061074618888d0afe0a4416c89c10c5e247c64a8c06868f19c44a386af0de2101c25d81cb11a619fc4a2834706ba0d9447582db0e4e02ca1f7c97514710ea65e7897917390d8660f8b78853b19c42a586af053a16f41b089a10c2210ec1f786d686c319c430b846d15e10d1e357837b12890226044890c84bf15742f340898d4e16c4044809d014e19d45c78a7e828b153405383bf0e3e1bb44b4409d875622b2044c5b10a121a9c3418001013a293c5dc8b79005205140ad80d9011225fc1db8c610afe161c4e0890683d7364c12f41458d06293c5dc870116f102762d881c30e3e1a9c0f5809d076e0f141df88eb1a9604ec0a280a70a9a0de40b087930f221e0440288290af10b5e5dc808b0751051616d86c706a6352c63e808b0752344c5fc409d8e3e0274053854d0dda388204ec1c30a121c7c341873711d61aec1b0841f0fbe1f843f187e50fa6260c4938781105a2e745bd829d013a0c345dc8097023626f41a283470c82193416b8251098637bc078409d83861c7c2848361083e1f94416829d0fc61e0435d87df13061bf45ce87d31272238c16786ef1b8a0d1414b809d01be0514090878d006a0d5a04ec1c30e3e0d8420f87df0fa6238c1678a3b127237140fd86bb13060d1428487e5105a0a745ce80ab013a0ffa39bc2db18fa1a0c18187018052344c3a580088ddb1f9441681c30e3e1c020f5c6a703d60edc1e283bf11d61b1c16d8d4b06a631f404583a91b2622d21d4cb79005224720f5c5b10d4e0ea43768d13177e07aa393cd131b26)) (q (ReplayFast.packedGroup 6 0xb8c15146458a8232ca0b9c67702e513de32284f68fa30e0c69247b780f62aa23d2c67518991e6e3908d5e8f0b1a044f44783867632a216ec68305b9110e33a844283670e040d940b58a1e02d2371c0670dc5042634581088ef71a3c4e647798e4238aa3bbc39516291dd633789308ee70dd44d9477180f6268a3b3c69f190d1d4e03d8864837319fc0dc474b877e21e2039c2d900e51d1e38d8ad88b8f1a5c2e347378d2637d2393c07b19ad1c0e3478cb08e0301ec62846f98cfe339a37ac5171c590ea634783a88de71a3c54f46ed871e27e210cc39504311a9e3408992839b1a740e646478d02191a320c67f0605172633985c88c631c746a745b38e3627f22d8c1e31af1162e03d88228af301ec40d45618cfe2ee229fc69517e5122634a8b30853f1a7414f4447873e376a21fc6c71c0510de33d8dcc8833122464444038206018a187c1b5014e046a132cbb51766268212fc64904bd04f633885550c2e1b5a04eca510ddd005e27e86751256259409e4011802e02741328561002210ec1878c21101e100c4718cd1120e1a5c289843b18421f1c05686751256309c3e080dd0e9a13cc2508e388807099421d8011002e02742b0830f1842203c056850b0e5e19ec34c8aa5120e112c09e83a901da200437a8402861f10ec33a80170e5e19ec44b851d1c022a9448384a309fa360c6278217061e23ac35d82c910b223040588b94861f0e5c46042f38bd222a2176c50b036a029c401813c84cb027413280170e5e19ec55282ec85e317fc2ee42ed85da004448388d311c6039c668830f102e08343e781110dde23aa176c67b002e1cbc34c86ab09f2241c22588d305960bb437a86f3187e0ea2176c44b05961aec20188eb100225dc63e42cb894610ec34c867501da031c04b883318b2364214ec2d90d320edc1df832d11d608fc0884265802e0274397867b154a027448384a3002e0a7433a872f0cf610ec27e88e311a6225c165851d1b06198413242cb91a6366444b429d8e5e19ec29f8896825b0f142bc892a81db128c33a813d1002031e225880d15d610da04ec011002e0a74063866d0ca2195c33f891311a61abc1bb80ed05da04b404e88e2825b02b400883c51bea24ac2bc8906813b19fc46983770d5e194c32886590cda0044096809d0f7224844c187e310e2356420f85c90eca343404a8617088d0276008866d0cb21944329867f11a604b404e88ad015a0ddc357862b16d6297c47582cb059a083410b821b087e1cfc460841d083e28dc1ca82af08fa0a1c6ac860f05e10bb6056837709f2144c56e89070a8a16cc09e412d86ee1abc1db83bf078e0f24197832d11d6037411c812d124221c419e89e30b921d9468688ad1182185c2a287f300ca325a096c37716d6297c165821704362304652806500c61fcc59688ad120e13fc08640ed912e005c28e86af025a238c1768907094603b427e803105e616c420c40c7853a12ec06389f31226234c2c583770022142c21d8bb10b661c0c5f187bf124224b443889911ade38642f2458b8d5e005c44b851d025a238c34c85c70b16241c47584a3089613f407682c90832326401881db18e904b600b88970a3a0ddc3578011025a128c48386970ea61ee4435892b097a1d922c5c017112e1474186869907da171c0e9890709fa03b417980311002162a04ac1b1012914ae1638b6a835b13f409e40c7853a00440638913035a23ac1df809d0a5606e64568bd91a7d06b66c98630818f0a74008864111d61aec1df8913112e30bc29588c10446031c4568be10aae21ac43b8ccb13061f9c0dc81ad1ab2016c20e46419b260a7448986318a562302310c6991c0115b61ae8b530ada283c62986e88adb15b431086ea8ac30d7c318872f0cf60d741ba83730ac117a62b7853a8b670ddc38e8671101620143e1887116d6297c5228d0d05960b3410d88148b6320040ed858b92ee04e22bcc8670f71157635786db10e220dc2f2453f8d3229ca086c1b5014e043419e447d83622f42204c7c305df18ac475421997da1b3c234410d8f0a046a04ec1b508f9010e4a1833c803b010c10c8033003a2e32008c011080e34dc2038011149e1a6400b867f013a1cbc7008aa509f20b6434c810b120e112c33a843b021a08ac1988b8701ba364457f820d05dd027604e829d8e3a244a04ec011080e293c28589130a5610ec4608d93174223ac5f588ac8023004438e8017013a225c0bd8719002e147438e867f1b322a9433088e3120e244c251843b09fa360c33a8265989e08341c98409060d027634c829d112d004644b809d04ca00440bdc8d3066a238a008c011120e238c27e80170a3a10ec6c1820d02f6244c70081111332102647580970d760b3c42c417b887619d427e84a30cfe1abc204852b00a610645ec82c51955004600b851d0d2e3804716817b11c6244c33886af0a5623045ec8d93067a23ac43582cf1306257400886fe8a57353c30c8871106e264225bc03d02710bce22584a3061a20fc4c1895d05e617bc6ac82cb0ef21e941194403907e100c2304437907e17bc558895c85e7128c186880d08c2257457f85911c29027644b80170d32147470082ed013a244a176c51d0d322a6204ec09d002e225c28e86af0876234c48384fd1b060bcc1768858881319c420444198ce222b421d84098aae2fa419e44038df2) (ReplayFast.packedGroup 6 0x3cc00080c70436084c10c815d059b084c10d86730d5e0ddc38e833b00f624145e48c910fc2160c4a085c90d4a343424242198002164410c890683e707cc686861110ee21d453187c3105a100465242198ce61abc1bb871d00f6112c48681c30b0e191462e898d0c5e153c0f9c7f50ce60ddc19d8c9710ba1cfc01a809b15a1031e00080c7028e0576210890c828f1abc1bb833b120a18f43f08bc8818f00041df88eb0e3a0ddc0a383b707920f1c170815d0b221a64339833b0976042c20381d3117e08645368caf018e0cbc455853d158e0e54151885283a7112c33986af06ee1c7403d81c30c7a161c62e8645105211bc2dd862f092e325a0aec33b0b221a6435783770e3a24140e1863d065e1f843bf80dd19da047c01a814700b503ce04e8867120e03cc0ae80010436084c22582170a0a16b418686730d5e0ddc38e807b097607cc2e088eb0592074c2e486db1a1a185c60b855b0f32203c29141f38426086c33983770e3a0cec0da80a5083e1f840e7c1df12820be42e48d0d0a8e0b3440a415d842e00041db83bf11d60b8428285190d320cec33e81cf036a0294196832f0456037437983d5023503ce28c86af06ee1c74000833b0cfa051c292815d0b8223ac16480f30a7a07ca2e0c5190cfa073a292c001077e23ac48385050a3216b433983770e3a19f425d8147043232bc0e7c8c1115a15ac0e742198e3a0ddc0a383c7079219cc357833b006600d402d8b910ee61e0c29282190ee91126210847911c110861bb833b00f6171a151c0c11a51073e1ca827b0226198c2588a290012034c02781ce82bb0cec0da80a5114a107a089c11309a102764898867013a0d9447588d30cfa02ce16d80b28227306c0608008813b219c000810b02261edc089886700020a8c00084070b22293c04e88cf118e23441e280e718d502762038001149e10840ae8b8303862ffc48288e107221fdc07388eb013a18c20aec5c1080e293c3788a4d0892171c0ae45c1878a287445082db0b1f0e44549415d91c222ac0ae87f717fd112646f88a902ba035445e83a70df11086337881885470a8c0da88d30a3219f443288ad0cd212c406a8c388547101c52786f1149a19bc38e884b120e238c01980350a0a039c22583c51902337420f86170c2208bc11887df101a163a089c867000221e4256850f0cfa1bc434487a311a6044c0da8864822730a42bf86990a1e261c08086f10f4612b438e867d080e0b644d385c1123e331c6398c1b11ae11245368237090e0edc589888510fa1f9c4a0842113c60abc46086ed02260824151487990ce00040858879110e234c2c886890e3a243448381b90896161c4e88630910f19bc00085911033243440c890690f3234c28c869905b228bc46b80ef198d21964698ccd1159206635788189097238c48383c501ce141449a48198b0e1de23dbc67d0a1e1a5c4b547a38cfa2df22e3c5871921164628685051209148e29184a909bd086630b8218818f1abc03d81f30eca1934063886a8b1b08ac379452580f61e0c42e8c468433193468a81f30c2214942ad415f84460e9c5ef415d8cde0dec0ae41478cde186465e411388321124243828081771b1c6ff40a3805a0022000c0a30176225c10c88d300f61bc420380010226244c084c72f0ad2173470040f38cee1edc2508802814702ec44b821911a61bc4203867306ee1c7408980f311c605ec1e280a3120e04243dc87df10d624ac20f8765012e06ac0af853d099e04cc4568419169605d2079c07b0de2101c000871d06ee19cc35785ad0cfa12ec18686990b8e241c0a380f311d6074c2e487651a1a185c29e858d115a156c0ed80c9174e14842678a65083205d22c6c71d0ce60ddc35781d30eca14f42e486171a1a0b2403d85470fea1e8c2c688331ade16441098815182e050459b879e8b2320cc3dc867315ea179404b8e1a8b1b1f4c41f898306861bcc6ac8d5a83a70b2403d886b10e21f4c41f898312ba20dc1a186f31ab212ac6b781fb0f4103ce03d86f1080e000438e83770ce6051c1f681d301e616344f188c113ca002401d80cd0271163622586af0e3a21ac438883f130620dc37985eb1ab22c4c115862f0b2216344258065134210e40c44147876e0efc53688eb05c20cbc0a380f51805173632f865b0f09086610c807b0023004447f4219817604b643288cc8227145c28e82850001028e34b86730d5e0ddc38e84ad0226028c29e8818822719cc35783770e3a01ec2568cef012e04b203ac0750ae6159410c40bb912e02ec17588651a4e219c378840702262b9400041138a36033c089893f016e19a4268885b0b9a04e2089c51b019e044a42dc03b0e11130e42d84c290cf219447f41118222260463e40bb90ca225c47f851b0175188628c862090cb1a2400841898c2e177a042c189010a369a42dc3b7143a352c16d86c70726044463e83530052022c48e4539812614e20e7c1cf02f921662898e0088831104260482381620dd4495452d894a14b223cc33708f1117638d845c8c7b1c8431e40a3866a208a00ec0a300390b5e33f82d68fa31c6c3e8484b85c2373a3b9c33b0ee51c5634e87148c8f1b0432344798e6e11e231ec33b155d097e31e825e905701ec433482380f6222a40dc66f1939200e33b8cfe8abb19cc2ae40538d1e014a3f9c6931b1d007621e801c8547))))) (q (q (q (ReplayFast.packedGroup 6 0x249c3d587e30fbe098c16d83b707ea24541aa83530276092c169804503ea01cc4c786db03e61874324892301560104263801b04d501ce16d83b701e20fd41a98263122a011412d83550f0214f41ea806500c6052c0cb88ab168a22a2022c2db01e20fd41f78352802b03c416d83f506aa0d4c00a84010116344c039401585ae239a007c00f001a0a3c15982af04c60cfc3388001002a0114284807f05aa33c431d86dd084618740c781931926209c4188829107e1d44582811f0fd2214431a844f0bd501fe43a882d11fa3352022c0f105b60cfc33883b70976042c1fa8915008a0d541a983d9080205fc0c7809714b2022c039800504b6097406c8063029e05ac0b28469093601fc01881170efe249c4a086db0dba19243078491098d01ce5fc8afb0d3207f200ac0f1051e098c19f83b70a9615142aa83f5122a0f640c784010842142c16d83550116025c1a9824b0276046c3be877f0f56249c30c8014808b01cc47040158ce233c404b86d90c9619243af84c5008a005400d8270808b1fec3ae8923008a07d41388bf9041a2de2210c263122a100404b88770ea2142c08d440185b603c41fa83530802080433f830888030b6c07883f506a62bec6b985611b8e1c3a007c00d051e0acc338800107861004211886b10ee21c44068751100a003c25184ff01ce1a4c27184bf089e047a007c875105a21c440280f105b619c4007850919aa1da44128597173e025c21086530609108600780f105b60edc2108352884719c416a85350c3a1b72210c50904c619c41db887110ea20144168cd50ed21d842bf88250b2e2e7c66481f515f610820f9c00f0ed20b540f94421922a1c5c34d8906801f21d416d83b707ea03c43b48355104a04ec2ca80d103ae142c00743ef95f635cc0fecc3d0e1d003e48a82db076e0fd4078835310e2201443b800f03fa02ac22041fd90d60b6c1db83f501e20d5409d82d306a6092c3b0887704c60b4439d81f515f60fbc106822f03f9003e12587610f5e1d4400780ab19921d64108827088030f0c006828f056619c400085450aaa14d443b88710ea21ebc1eac3d507eb1b3448a43d58ed21d842aa854505b619c41db80f106a61fec0eb86b107aa142c007c24b023604843718271001e084455a43ef8cfe0c245ea8d730e521c3a1eac0ab097a0b44348879c867b194c36688e711620e445dc400d8002042c0068d9300aa2312006c3b701760cf43f0800d051e109219ec557014e19c4000892713be2c442ab87911282058419e813b0d5a274c4628047917e22f46e48a22801b02ec2858557014e003421287e1124e25042f3833c801b155c05383d510ee21c43a88795100a04840b184c100da003423b804687ab155c053833d0dba179c40587510f2a04840b1806d001a11ec023410d821a192462443c993be20a466a43c785aa34344d085550c2e1b721e2c7291445034635985450a5902ee05d867f1b26344c5fd80d111390d1e4a082d50ce21b6c36e8b050d6211d43a142d58ce21acc1a3424d85aa093451d429d8d9e0a721dfc06d00b50c7645b837b07e90a161648c471291088639f885d041e296a0e5c2291376031a0aec31b063a08c41178ab4825b140c4bd401181ce140c008411184f623aa008c5870021042634c867f05b22d944cd40c78012088446040bb87220e3c44e409d8946383c315401198d22a841f78c6c800302743788867000202d433d8e0480030444008809d0002042405d88eb1a6a072a05dc12d1a6a164405d88e3120e243406388d2817719ec0968d350b221bc41428907121a234c0e1858708963174230862f0c661f7c4138bc9084616e4237837308020ad429e88c10f6602ec5ac85210fd10426433810901390446433809d0de2042405a8001013a219c0848591002219ec08586f1025a282c483890d0b0e070c08888eb0d7605745c589ab1ac221f4441853d0d32311441a87fd11ae03bc6c884d5041a10d422585e50c7e137a14ec60306b1072e4698907121a0d7c0e5415d825a241c486874b17ea22b40ae88e2839733945c5415d85b20eac549412d8e3e2432008c09d00020efc47586c70de20a74008812d0a1e12b416680b4825b1a5c3788407025a01ec42c81ca80230f1414e80110de20a140ae81098a3204220aec907121a238c34c82e102b90046378829d050a004214ec6d3053a130a166c72f1945086654b82f483e71b740ebc61d0c2a1fea0e9c2e10b1d073e3a787ff0931057622585870a1a0edc196832f0456037466d84e4828f01ec0e540c780f6075a04ec91310ce031c000810b0f6e219c06386f10f46219c04e80c7095a143c000833b028e219c04e80c702ba12b428786af0e3a01ec0e786ff0afe30a20e7c2170d5e0ddc38e8001067619f4442887d0fce1f0c4a08a2b0f6206d416485c111d5057600086f1077e23ac3d1833b0a1e12b40a382170b8202940da833b0a1e12b40a38217078e0f2434b83770e3a261c06e815d0fc21dfc2128117006a016a0aec213043619cc1bb871d039d051e33983770e3a19f4401853d0aba1d9421a896f10ed03ce29e8802818f027400080c701e619cc1bb871d02ba1124166814682bb164433986af06ee1c7419d83c507920f1c46f88e10386161c4c6854f0a82074c10d821303e503ce2d6867306ee1c746ec890708f2238a063c09d10ce) (q (ReplayFast.packedGroup 6 0x18e2055cdcb0361004e0008a7d09b20edc25d810b0156034434a83b709b238a40008a7d001a04bc009890d1a9a22b438880a70afe2e02009c68314fa0edc25d83ab11c635341dc8b990dce23ac2b38b5905b6004a097c3b709b238a40008a7d09fe128c3928711025e15fc45681b5014e2dfa097c683075636e2068c0e711c501ce09783b9076e000425d810b032629f403988cf11be02ae16c869d0e4625fc055832d05520342039c193025e234c1db83b900e506c637385fd08d101ce0008a7d11c61a6c391807283270034489404b80960a020c5c5a30c9d05fe391816b886e1b9c58e846882b307c40ac412f876e003409780011226234c475868307260b6c1a98d4d0a7e10dc3748609162d053e70e8760825f1b0436688ec822f08ac381400d8002003448a400f82160152006c10b00aa00340868117001e04bc33886ad0d9a23ac03d833b015a053c2518284829f198c34e85c5120d0516304860510c214e40e6413b80be0fdc3968a00825f045c056800f0d3a0edc39483c50e22241c2bf8119835a31541d44117801a234a020c0dd053d003e020800e821b12ec0858afc801f00340078407021604bc57c40f18a561f044af87b9107e02b403d811b063217b205dc185031e2dfa03fc0ad0a5613fc07387ba801f003c006801586ee234a007c8eb0d9a1a540068407021604bc33883b711a6238c1e28729015a367c483892b0afe1ee440687dc801b0054007800d076e23ac1dc807f0e42243432d86530cca042c05d40d98a26336205dc8e312fe025419683f701a102563948aa480ff003c33283b7012a003447583650cb6194c25d810b14da0cb419780dd01b201fc4488055021a02ec11f830680ff199432d832f01ba29b4080807e8177025c5ea89df0efe2a0a03fc07f017503661db8095001e199432d832f065a33ac1fb810b01a31ca44e7823f0b422e146c84095801a024602088ea801f003c00ac0011229003e00688eb07720edc000810b002a1c646b9871111c60b644bf8073034e003a00ac00d11d60ee41db804112fe03744758015012a034404884bb0216224435a836500aa088c0868d91115622a404b845481a325fc16c84bb080e042c080891f16f236441d380d903da008c05fc00507ee100c15f82b9093a120c23282608177042c48688ad0a120154086409585b200046b9832d12fe00543698407012a02441d985610bf22de2048c001011325fc16c867f1ae629b4044809101fe19ac2ee84670c0a2afa055c67f0a3e26b204ac97f0da612ec203810b020202541d983610ac102564bf8101000202266b98a6d00ff00245de82271b2101ce4bf867f0e2213ac4d640418772238a00ac0011ae6042c1e287290e22168447182d912fe003e5c2832d047e3642006c001001a0fd42038c8b082e103c390871905b619c41db80010976042c0078015071e35cc388870f0082001c57d835b027603c4053855702c21e4c4028b11121a01165118906808319fc16d801b06b62bec002820101b20c1a00dc5371351005616d835506a635cc388870f0a6e068c152860902ae001c0f5400f876e00040ad800f04c602ea007c2db07220d4c6b9870f1a262bea006c00d06f60df405d400d801a06d400780ba80271b346d58c2b0e1e0d4c25c8afb041219aa007c263001a070c0da83b7000200541db800d082610441e080410d26039c00081b5008a06fc0d882db01e20d541a9813b0496003c30e861500260b544d040138d2613fc25183c10822070c0df867110d621dc438880d0ea220143ee801b04ca0254359854501560b444b3400f837e06c4338800f05aa33c436e85551341003e435887712721ebc137826d08fa0254009800f05a20c7a020c001036a070c0df81b108fa010404a40458ca61b3404488b080831da41ab88210b2a098c16d80f107ea24541aa8353008a04ec12581f50082075c16a80d110e90106338800f05aa33c41fe86dc801f21ac43b82d30f5e1cfc137801304d9003616d833f076e0004085800d001e0ce46b08041014e155c039850913be0f243bf882903261a642de832f01ba046403783d905320a4c2ab8509014e277c41485bd0efe046440783c900fe1154321845115fd01fe28480a7000201fc30e8615017e0b5467440bf8ce221dc4388795100a2d3455e8b9f028a1e3c0eb407f8aae029c36e880910e221cc32484a5100a1e5c2cb8bb7133d01ce0858001076e003400783391ac201041fa815b04c60edc16d89150d3a0a7c19681fd00e60d6c0cf808f02ae14dc61e871080e71824150404185b6010403f835506a601cc69d808b040e00240148b7880ff0e4402a88b080e70b6c33f83048083196c366833d11ce22c405f8a6d1779003e0078557001a19c40208619131d0106006828f0566003c2ab833f0082108c0c7850b021901061478557014e21dc3ca816102c6062c13487610f1205142858808803700041e187dd133e164a007c00d0ce2003c21287e1128233c43ef880d04c6006c02086190f35010627f894105aa0edc000801507861f742c9881f10421fa42aa83468037003c21287e112820b543f2882d001a098c1db800100360054284854b19aa0d1c0c98a9a8037003c21287e112820b543f2882d00020f0c00d85090a9633541a38a9a80370f0c1e0800101e20034338800f084a1f844a08cf105aa) (ReplayFast.packedGroup 6 0x29c0da800d01be29fc475880110160b3c04a4043810a010a05dc50b0082029c0da800d00021c640218d4c802733ec009880a808f19e403d80bb11c101160008d730e52011427c86aa808b011c26c80e301b2000408580ed122629f402288eb013a234a076c0e301b20104053855711a6087407640e381b2010402382d9000235cc05382ed178e1c0a06fc3931bbe0b7417886e681230b1c56881c70f8e024206cc72900822a94471890701ce0bb2021c557083e010c30587e0812b24e43a880910241010e021841e8083003c0208723115a01040008a7d01be02ac04a80d90976042c47581170c561f043a6895f0f721f4c164830d015a003426c850b01c614f456f85e7094a0d144798e17121902ae34e839907e202aa071c50b0a7623ac31587c10e9a257c3dc87d3059213641868679015a00344868e17173e23cc1a286491c71025606f80d90082038c056800114fa042c04a88a9008a228c31587c10e9a06b2022c69d07e20112071c0410bd216b406c8679015a01ec36982ef0f721f043a688eb0592025448384a309fe257435e86bf04bd037e45680d90082037c29e8407001a000453e80f1015a01ec28581c70f8e238c48682c701222b4a06fc0d9008214ec08688eb0c561ee449c89210fc61f043a6895f0fa6000453e86e9075a101c00680f10cf202b428588e3121a230438080e301be15e40e18ad3173e106c68e806d05622ad4690835703f620743c6834881e315bc2f489e701e2042447140f18d3628942ce80f10336275415583fa821b0b1c16488d881e328942ce80f081b3036446940f18baa2494241849e81b322b42e5804192260104086804101b2234c394869d0976042c08787e103be18ac47586cd07e20f1438780f10e21043e02080d911a603b6056807b0e521a7455286ab09f2043c48380ed0daa2b02087c00d083e2b7429e8729015a01ec483810f124e06b2087c44b094606ac40787ed0752138c2bf810f0536175206cc0410976042c57e810b0e52036409dc8e3001a234c084c737120d02ee29582c70f722b4449c8091806a00cc0ae40418082244a042c721121901be5b4845a80cf0fc41964041915a01bc03384d909fe042c020839111d61ad426c8e2f059501be0338d3f072223ac00686b50ce2238c25182cf0fe5019e0068d3f072223ac35a8945121a011e04a890680832de42b0810916ca07fc5de4013814e1d4409080a7036a1d443ca830f02c2058c0338084801b000448a84bb0216064c02084d9001a16b408b400d808213fc25184d9000235cc1db819314fa1c8c388857f0a7e19ec00980ad067601ec25d810b00de1034006804511d618ac16487b915be203429e8a3f13ce03742fe811713d604ea022c7230e2214fc33d829f01562b1c0d3839710c2041c0038afa801b000400680130676064c53e804100de10340bf8413037e06d405684a31ae60edc39187110afe13fc03d80bb0cf619e447088a10b36011c6eb85e90ade0eb423488eb13ce22d423583bb0c560b2430787bf0886085c3d6804480df042c25d8013008213fc0008d73076e064c53e87230e2215fc251833b015a01ec26c867b16fe0374037829f11d60d7c1648adf0a7a279c08b853f0bfa042c2d0813a80df0104009833b015a128c03d84ff000235cc1db819314fa1c8c388857f01a22dfa023c57f0a7e1c8c33d85fd0dca14f42258c56808300046b983b7032629f439187110a7e19ec0858091008206d40e18047120a22a42d0856f0362279a023c1c3028901163ac82728083004c02088eb0c561efc3d687c1105a257c16483bd07760d7c048830d000235cc1db819314fa1c8c388857f0cf60cec022850915a6385c037853d0a9a1ba44f38b95120e0edc29f85fd11d615fc391867b0b46189c0238d9680df08b42db806f1b4d011e23583bd07760d7c175840704c60ebc0ad857713ce1b8c3078217008e09c420a806d04a2053a022c00114fa1c8c0a28045120905160008a7d144a2432023c15b08d615dc3718a2d13cd01061db8013032602440238509000229f4391867b1ae602ac1cc835d015a0cec456854d038e1dfc0208e16808f00046b983b7032629f439184bb0122051433d80ab072e011c28583b70326000453e87230cf635cc055835d00260cec10b8a5f0f82257c1cc88ab00820c3a0a2c7230cf635cc388853f02162894078c5a1028a04ea048c0011ae60edc0c98a7d0e4619ec009809106ba0dcc37486e70a62365a048c091032600041db8a7d02d603c4471416b8e4619ec0da81c303d62e0c482818b073205aa0f5ca2505e503c6285801306760edc0c9853f0c5a03c20bfc52b0f72203449c82c71ae62dc45458b568027042c02a801280e722bc1bc8d931185004e039819309b212ec0858013022f147c244401380e6064c009817f118e1a741db800114fa1c8c388857f001a2d5427f84a309b207ac44f81b5014e045c3478b7e822f01cc0c98013076e13640bf88c7001a2d540f5889f014e037408b832a83d71a740008a7d0e461c442d0853f021615bc37281b18bfa04ee09d863882ff1a54039819300260edc1dc88c9036223440738693000229f40068b550e461c442bf8b81014e227c1cc853b0ace05fa0d8c0e7000229f427f87250e2215fc3ee88170ea20c3c44f83991bad02ae38786e90a6202aa097c609054a))) (q (q (ReplayFast.packedGroup 6 0xde422580f311a6029410b867705ea08643dc87c10f7e00d4406883f12be24b457986f30bd6046c2f0829701ca184c30d89a081e719f4360869d01221bc416c88d71b2203bc11f866b034a0bc449b8d890c0a169438640f181120274040869d021628bc02c830d0de200344898073115a230430c87210aa603c446b8c848113269c04e406d814a06d41bc85030e42154c0368a3301122622076c4d71296252206fc2c701ce037a040c08100b222b4460804511c60de439180b3012a16b43788d7311a6241c2c880a5058e039c34981b51aea1dfc0ef802f05f2367c31f857f16fd037e017811b1b3e1df43bf857f101a077c6b584e08167042c3db809c808b1c8c33d86f11ae61b0400688e3091223fc71384f90a1e037c48388eb008a039c22582cf15421f2c3e687f90ffa2c02055c3190bdd020648988c1012a02ac04088e28157016445640818c32154c1bc87210dba21c441b88770ea206d4337898f05620acc28685e1003a21b42ef821108a62ad408f405980b202042e5867b0d821c8c05588eb118219ec39186c1001a23fc2ba86e50c1e234c33b8217125e1782040c081118102260e1867301da02ca040c0810c32244a040c0590de2027404486650d9a0c7404a80811a3219f406a8a93060e083448981090cde2b0a044c059013a1bc404a808913ea020646980438cfa0c344898081042e143c256804301e62b12044c059013a025468c81c301221bc40e982d901aa2a4c0778cc7063a143c04483b7083e1f844a08109922619bc67940f191a6020648989070ce601b6036808081db187430a82c90d6a1c841bd82b30562099c2c08a4b131a1ee449085410fa61f8c0c089a081c71fd43598cba8167187430a85030e42070c03d837b05660ac4133858101661ee43e08921101a257c41687e30b7628ac1ec818f09ca114408f40b38e42070c1bd8a5b0f06192c3fa854113190206281872103860dec04080ed19d902062818721038601ec1bd82b3056202cc04087b9124220343f1887114561b6464183d90c9223a2059c5030e42070c03d864b0c9a1b644358877101a1f9c5158c8311d20f62040c07b05f2296c054820f182232942c4808101c61b62040c50310d621dc43a880d0ea220b4272811f08a216ea036c2c90d6a1c841bd86d914c621ac43b82b305621f4c3f387c30302252452587610152026c040405982b6003405986c10cf61c8c2e580f1117622d44598575069e282416386e511d6183c1dc81090cee22f4073860d0e4e1f1c3e680970152026c0ef87d5106a257c6e882130e7e1ed408788bf0386140c55d8d97023e01b415a852100b20a2c1ff8340821f298421a8b4881e3003405987230b961bc408780f111c5043e1ae83730d4e2332078c0b30e4602741a788eb021e0ee436087230aea04240788906821f172c46941098a1e12b43c240f18c1a1f1c0ef867717cd02ce05988e281c71acc3398cf10db21b74325854f01c503b63f0898f14c62d440ef854f0a82192c35880e38fea0be404d82208167230404a80ed13ea244c0e187210166107c3f081df11a60b1c4aa40b38cde234c05980e281db230448980ed03861c841bd841f0fc225046bd88eb0d6a186433786d881db0ee46bd88ea81c71c841bd81c319da1f840ef8941156e24ac678820f042a026c39f874519761acc0eb89230a9e263a059c3c307820dec159840b129602ca06cc6190177085c2f040b38ce62adc1078ab7042a329204ec00d11fd0256006807281231bc46b987290e7101ce3788d73187a23fc023c739121901161db8d9f0e1e15fc31683328087244c30c82171a29010620f893b0b1500e610d8cf8801b00040068914802b005471888b2802b0de41b9889e801b0054006803906ea22b433d8723000229f4006835d0dd2159c1b98d970dcd00e600a87230cf6003425d810b00720104021856d022d010e0008d7314fa003425d810b0a520d7433d87230dce1ba421b84890c4e147c2fe85be8083000453e800d06ba19ec39186e7086e35cc25d804111d62d4c1d8861f0ada11a42d18c1c80831c8c33d800114fa00341ae86e70dd210dc25d88d31a260b6c55282f117a615ea01cc00d06ba2ffc469402f81ce1dc200ac913002a19fc489802f002b0054006402f805e00341ae8039063a23ac1b18223022900e60068d7b00e500be006836511d602cc006400f80720894017400d80022454007800c80271fac22d400d8086004c17584bb02162bf400980450082241c00686530ca21964394804707e20274475404787ee13fc03d810b0e221c3c197857f0c7203745638609147e21842048816808b004c17580410275004e00988d280830104021c00d0cf6244a020c0130976042c57e800d0cae19442e240138cfe003608580550026011402084bb0216045c00681b5014e225402189128027011c02080950122153428484d9061a029c00987e1038e234a009c54d0a12029c0da800d0836234c03d81c714fe21040094095801a01040da80a7008a02442848043008e00046a682d91ae6056c25d89ad122629f460e85a309d613a44ed8c4305e2177437284650af50246022890c808f142c04a80450082029c0da800d008e153405381b5001a234c4718e270cf20242023c04711a102560228041014e06d4006850b0176010c489890d11c61a440008a7d1ae6) (ReplayFast.packedGroup 6 0xbf46b7820d0312082c317861104961db20c9c383058e1abc22585eb0c5e064c25584a907f204ec10d88150312305c41b85591669064e22585eb0d5e014c3cc8501101e243427381e70afe1bdc2e9853d12cd062625584a9182e0fe40c440e9858e112c07580e9062624ac3dc87c10f7e24e441f895d0fe224b42f584db095235bc3178a4907f228f20c6c2c708961bcc1908841108e210c07488350f321fc443f8d6f09b612a426e873b0e0a1d5431783f9006d062e115823504860c8444d8c7483031bcc49e85e082d705ac47f417f975a1c120b5c67b0e62146c65b893f134e32b450589150cc2197c32d8d81120e238c05b8ba5059a1c243c2844b11a622b44868097017a15c42b182c70a02161c004846903ea17cc0b588c11b2e0e8c373416b8cee085c1bf813b05fa10e421e87b9182e28120b1c6c10cf627b2061c2df0186331a0b0c6511599057e33186c50d86057642b846882b319bc50f8bdc82431cbc3918120829f1ad44ae400b8e36002a0a5c3810015051e0528d74827f162409f84e512e61d8a0a2c67712a504ee33b89b505f904860a388f8823f098c4db8db2822f06dc3e841139b2a11346a1410980420162083c6b10c221b5a081c58709c9019e34e806681bf0b3c3ec87cf06360d0c115891a817f194c32c83dd1b1502ce1e98345031a1bfa054c2c9042e0d9c17b409d93ae1e2a04dc39519ee09546dd40958a1237da048c51b0911021611f833081070f441a182950df901ce36386e880db143c639405f8d9e35f2012c237004901666bf813480af0664083405183fe080c196404590aa18d200ac043002a1bc4391809d1c4619ec3608263080e011402b88eb122201641648091134e22b44838b830b2219dc0528acf00a22b446b687b912420edc01a80e5107e1f8c379834b083501663788723013a388c20386c10cf6015c488807b1ae6042c3db88e3115a241c04a81b5014a140c06f4057872e265461a40458086005402286b711a50116021804511a5013e42485ea808702742038073009e015c48b805f0086244a028c2c9159e35b43dc80dd107e1634195404381221644475801504c60214059804302061bc400a826311d602442c880850166020c02180a9012e070c4838059076e19f43788d730ce623ac35a82c90d52112c03686650cc61b24365832d14ce014442b8241047e0a02041c043013602a46b9810b145e19f46b981c30d6a241c02c844b076e0eec1de808301ba319c3a0805b0e7e1094109863d0fc1020e03d832b065e08ac33485ef0106044a021c1c3008502ce048890c80bf01cc02b8407122e0274027867712261bc46b989a718521c2c536857f0a1e261c0808719095a23ac33e8091002a101c08586b500be2e0c48680b30a1a2632059c53d1836002202fc6f11ae6269c614870b14da143c4c38719095a19f404881130a7a03b404b821f09a61c2420c802100be05bc05f8325167a092415b840280af027402786f11ae6024400a810b0d9a0b841f883ed053e29b402b8ac710c2096431c8b3f034e25c42d240578de235cc1f88a6d053e024433e850f095a07345a385dd163e2672027c073009e23ac02b88e31226021408481c3121901b639081c300f61c44387857f0c5a26342f5854f1082250431e87991a1a084c60b405780e6013c47580b3013a19f400a82630e52146433b88e300da040c2b5815b0cee101c48b806d012e02a404d8997099e12c42578419022e06ac4898057120d045e0ba8a910ba504261dc805880db03c4393404f80e6013c059809d01222e0c486806d0207029445640758cd2199c57b406d91c619dc2038b6d00da140c483406d820601b40738908809f1b3404e8015080e042c13d8395021214641518075001208940278dad021e045c234825904fa0afc1f9884c822f0e54112804f1b5a11142b9800f105e05f450d806280eb0e541748074822b1464486410f8aca3672084c015013a09ec33e82a314f20e5413d8225009e36b411d8b3d07e6018c102814b163231e2081c673038601b4078c0e7120d01ce04e86f11ae6005408580f1020628bc46988d700e5040e3788d730a1e12b44d38c290e1629b404488d281e7143c33e896a81e3027433e8015122603c4294801481e323ac61780f1012203cc0af8085170630bc47183b9059e107c3ef89391542241a079c8c711a2233c1dc82cf03861c8456b40f182161eda041c53d1776210202fc04f0de235cc0408ceb00be05640308103191e0904195408185ca2cca039c2231b21015e33983b90c1a1f1c0ef8dd1058e1ad43ea834303f21cfc3d4873b0f660d1455d828b04a60ad422f805707fd01be2438622808719cc021805880830ee4020405f80be0afc647406d8f7624aa025c2250095016616486b50ce60ddc20f87df0fc21f4c0ef894106860d144a48a4b09ae1b640fc85f70106149c054881480870ef41dd82c913de0efc5684033887a00cc037401580b201cc04e8081061a005402187230de2244c61e8907115a230403688d280870204085869d00b202740398015145e1c8c38c8913187a22b446088d70c32154c64240158d3a143c2568c290e1629b404480150e461bc44898c3d1182234c30c804281130b6446b8cc680db19cc036407381120274040805901e21a7404885911706042c517800d00e6241c71788ad1182)) (q (ReplayFast.packedGroup 6 0x1aac38c8d95148a21ac43b89830f8616cc49583b711c60d4c10385da80570e0c1c088ad04f62302003c85f0092234c02b8021122a001c258802b0962244c33984bb00de0edc1ed822511c600bc23486290da20d6413c80730aca157c456890d07060294708874680e719cc03d886302f215fc4568383014a1d4c49580e70f72241c4c1859915de2432017c4b10916121c42b806d099a025c060890709f21464456802f036e2432037c4b104320d543688a9d08d22434243885700da133406080bd120e13e4456889700bf161c08b40578042217c33e805707b61a646d08219065e093c2588081011e1b8407f85a9090e218c234405790be008433e8049097634bc44b82250a360edc10c89630012189413d82bd03ad0126181896d018e098c312402d91d623d40b1800f0042015a015c00902aa022c0ae402190be12ec23386010bfe180c3c583b70056365c11281ff005a0084697402d8d0207fc471802111a600b41bf805f115900b616381450f7224e43068907095a035a015c85f0f160edc14e86030c0207fc47185ff08ce12ec48982250cfa00844698d2f005619cc0a68093115a19ac05283830d2e03c43a9402b8c06180442f8467001235f4011c27b0c4900864b68a931af9003e47a800f0046119c30081ff00420d641a886610cd20b6c1ef802b12260edc4718003097623d4112810b1a5e0414016890d1b2a1ce2016c9150d1a16b438d85a700222b84483402b80461804007802106b20b6c46988f506a20f7c1db891503fe238c346846709761b4c6cb806f0cee16b42d382251a8a34bc1a788ad06fe029449587530f72039c49c89070a1e1ef2010c8f5001e008c2338003005a1b4c010802b02ae065c0d0804880df1a0448687330ad201ca024c8f51a8a10ba015c57501a60272010c467005a365c30081ff11c6000c307843500560084024805f8e620d3a024c467115a017c0ab82c505b6065c0cf88d30cee085c1bf85e3107a1f0c17b83370262225a016c049005a009c31282bd04f90126307860103fe238c489822911a6012433989150d5e000c037809d0a7a15ac486895b0dae21ac4068983021e1964334816d122a1a3427c850f0a36241c44b80e70896040a087c9130bfe18043c583b70b66241c256867d01af1a5c335409d905e36a404e406f88ce017c32c8669105e134c28c899c809319cc2338003122a034c01588ad00be0e0c3348221124221c41084023801e23d402b804906a2043c011802900de118c0a9817d0c5101be00788f500ae01241a881b50452234c08780d30006006c23481570906067c03781ff0cb61d6a037c91301a622b41c1806f0c1e035a0dac48b0369043e1a8806f021e1964334882f10ae06d62998468821f0d4c32986630369012611488d3076e275c1ed8227115a034c0248da9021e122c2344229800a0b6c46b8685061208a4312422791c601bc48984bb122a183c17586730706089469780a512561d4c49080e710e2241c2568210844b03a444b417d93ba09f2007c8f50c06003c02bc681125207aa007c60311ea015c007817d0916355a0bec0d30c0601bc6d4882f13ae36ac234848f02fa33dc12a862480af180c03782e107b6086402b422391ae1a1418240578006088c267851b00ad088e00180cd00af0f6c30186990bb619f43ad82a100da015c13a842a801f22b447a800f11c5035e11180d711a5088e06688970cfa01b448388e3122a0bac33982210f822484697895f10e2051c108890d1b2a132c2e742118cfa1abc52286df12b614f43c3400f9226180c48a860f0c4a188c337825504ee09d413c88690916120c10888d30706003c4908871148a1c644ad8519129e1762007c48b0cfa0884417800e8443025c066892b043b0cdc44b400f90ae003c33189d700c6286c215421185b619020b1c8eb0422058a0dac8570c45058e47a83e10de2350c58e81630c4a1bc436683e1036a08741a881a318f508761f082750859058e3788d7302c610dc29884688433122c58b421191ea23ac1c4838d0c49083e6a18d388413145c3b386aa840b029462041c78b0e071a101c38d031a10bc16189d6840319ec35541ff87b60b841a941fd874635da0acc21702b107e62c3880d130613842d980dd076e0cba0fac679146a24aa0f9c54b13c104ae44d812b139107c601c87f482cb059404d41ed886610bc16089d683d71b1c1c687310dd1075e173842b1136074411a825b052218dc156400b8702002a0e9c38b07b637b20e6c4ad0a2213420e5c67f05b61b34256866b019e330c6a98deb060e33bc4ce8936838f1aec4d241c381ae0c020dfc433085e0f9458341b59ae61cac3884179872a026c0bc41b18e42152c0d9401580aa00520ccc501092e16d20c9c0e700f620044068cce831b10cc21681e313ad042638484d3000604220c4c5b3070621f44a0874682d723041cd81cb060103a6203816b11fe19f428d8cb701d235146a08d950312241c2568697130e13b407d818b9652169a0c4c51b196e245433e85b310fa220c4a087fd0cde161c34485010896137c08184a101ba31bc6608709115a033c3a3838311a503a628d8cb7122a19f449f89a7195a1a1c32e86610cbe360405b870911c6244c483844b11a619bc04b80c9017a1abc16388ad00120e0c0fa818b031a03a43a98193109221043e188350f32) (ReplayFast.packedGroup 6 0xd6286803482df1a3c6f84147866e051a074c10b01d1040e345810280ff0cdc03f401582160052054c6770151041e337810682db0cdc3064163866e14aa0b0c5ad0b4d05762d685a482af175c48641558ba224320a9c5d3121905462ec890c828b0794486412983d2243208bc1d51219044e0f3890c821f145448641058b3e243207fc59d121903ce2b5890c81e3076c48640e78ad22432072c51d1219038639a890c81b3144c48640d783c22432069c4950a9e16f2010c389004103461c4815104f9033639583e70861032e44d823902522722063c2bd073610b201fc43319ee0a9c01f409f813e00e2060c1e3096d02f633980d88177361c2f040b78ce626fa05acd1312da002448f81c28157028c122409d807a04da049c65f0cd2226c0f183e3161d022e1c6818c81132c24218406986fe01a2039c429160e015e07c832a808703e4031404186d20bf200dc50f0d2e12b433e89a7011630a403981a70036015c061809311ea247c00089150e5230f439185a30e1614340448897019e073442d84d30e120c04422844502de15f200dc9a70036341444b80410de21c8c02a80431a8501064d389150f4600046a0401b8a1e1a5c256867d134e022c4b58c2901f6006c48a80011a82062a00dc67d0d2e143c4b586f5011603ec4698677185203744d3871911c612b437887290e461c1c2d1870b1a8635340bd8377008233bc60d8803012e032400482170e4e006c04e88c080830ddc33b88e3058e14f40d988c10082025c0668a590e4e002404ec8eb04ae217c1ad404191c6216c269821f0e1221142228419035615f4020816f179636b4475409398521a5c256850f09e6069c2bf867d00ae030c4d388f5123e1c6400089151a9a30f4385876f011203cc0e580cf11d6073442d86b50a7a21140d5898c811329b404440738a1e19dc33788d3122637943db8621091202d202bc6850a1e30a466f808b196a069c3d185a719a614bc06781cc80a319dc05d404f880e23044db83a10b85012e25d80dd00a2022c27c851b0a32241c44b890d01ca039c07088e30d521a8c3ad8e2f0896015c47588ad036e012c4898073122a0f9c02a853f12fe2b8c31688d31182013c33b87c3015101ce3ad88eb089601240478073101a20fc5798df10bde17ac326822b0c5e0cac1988b0905b201944698741134202941b48039087204ea039c44b011e1aec0db87b90fd6209c01a874100e618bc2f5817f108e0edc3fe832f12fe37c416288d30c7e02941b4803905f9023e35d83d10c6605fa039c0730b6e12544d084a915e6050c3b5880e80e7150c2a889a0806b00d4564404b915a1a643ad88eb121a1b4c35a866f06e2154c025891512b601244c6404b93921a644ed875b07ce0cbc4bf832b0cca0b941208c4b13b200240ce83b5025e2e2402540578116241c5fe89c7180a244c1d088d30cde230430c82170302178411588330656260c1db83e70b662452028c8ff01ba022c483867d00a2197c6b9869911c6039c44b8225198231bc1e7831506320c4445688eb0cbe198433e86a10e1202dc379809711a6212433b87c305f20d741bf80211181014606e808b0cfa38bc48384070d561c646a28d431b2a112c280858700a222b402b808f08c201ca045c6970a1e261a039c0d1112d01462c386890d5e1c6406e844b0a0201cc41f89830dfe36c437d83b70c5e0144469897f0156238a039c82710d632344ab88970356146c09980cf11a619cc037c3830e8d015e43588270896350c6ca85870d12351435788f50e3201cc6f883a902062bcc31f84a10c9a23fc06e808b0eca1b642a780dd11fe056c047889701ce015c037408f8a363302045c15b11ea0d7404988c10372234c1b5802b11d6001c08f885f0012030464f407382b6209c400844b1a8636542c386891a8a1abc47a871912e621fc37f86fb00e60edc317808f06ba024c46081b9136e37e44698cb9112e300404588fe81270d741c0836f11a623ac33f8b670fb5023e6a18d450d5e1a2438c8d950b0e25cc43f86fb0c5e23d441386ff00e636c4435844b022623fc045819908b9022e2c386af12e621fc6d888270fd614f42a0854f0116268444b8be5092e146c0648e1b08b1020e2258d950a06350c2c386891a8a1abc47a87190ce6045c1b582c902261914047882710d6135c36c854f00ae040c40b89730fb221fc05980830df618bc0454057915a112c2c3868901ba039c4718093110a22043ec87f917ae0edc1e8832b00ae08ac31785f08127161c3448db10df618bc02b408f9a8636542c3850308961a2438c8983038e1184471408b8b0e203441385410a9e26840e0888e80e70f5c1e9806f91c623ac036c699109d015e3f488ff0a02015c2dd8497134203940c7822480af03740d581830ec2070444b851b197d01462a985010b0e19cc1c187d103121d1c3228185037638cc43a40498afe161c6148906805f0f6c17083870fb60144111402b86d600ac475402d9a8a2af46ca4023801a1c646a280951b2900860f6818d03a22772007c0cb1021001e0b188eb005a19f447a800f0042188c489800f10be012446988f5000e002448a848b090e00bc27c806d0a3614644838897121a161c08b8023115900be243848b1226003c42f804911a623d4003800900ae245430784cd18e605842678663120e025c015867311ea)))) (q (q (ReplayFast.packedGroup 6 0x2c433c869514fe06b421d8907098e128407f40d7880e0af41c4811d0e8e350c48a83e1085902de10b88c1070619e44028871015e23ac1c4811d0e8e083a057c80510e22004109821b0cf201ec35a82c9016e25743088617015d01de40587c3001a23d433c84bb014a0bac33d812101ae0d741bf83690d72230447586c7186a07f40da8a5d11c634bc559820d00ed035e00688f509760484403892d10161f0c33c80a502c6238c6fd88eb005a264410682170c1e23044db83a315c606245cb40ab8de2054400082170cee183c30986190c36244c6a2867b087e23ac16480e3115a035c3e180ab005a0f3c05880a511c623fc656889681c70e946628a0f0dcd035e30786f102a21864489843f11d61aec16483670002351410b867700f60bac071865b0d2e1a6448388e30f3e128c1e788ff044a065c69780d681c71bc40a88619042e01ec038c83d102e244c02084f9135e23fc08a850f0092012c038406180c2074443d408b8262022a015c02b001103464c881431065032e16480ca813f19bc3908553037a0df443685bd0c2e184441888290f862504519881b013e038a05fc7210aa606f43bc85b90c92209c406816e814709ec09481dd19ee026c0b280bf04aa05340b380d1014620bc26a8663031d054648a800111e903ce357871b036e161c2818d1681af051c0528dc080bb19f4070811501ae03cc0a98151099e270c23f85ab00ba068c0bb8175074236da0a2c2cf079e28ea0a1c68f0896203441f8c0b075102fe1c480be81ab035444d83e9057610b209bc0e1008d043e070810e81fb1cac30385c281ab10bc0c68432806f1fbc3fc8036815f129c2528922806f03f401b87570f4d01162f785eb052e2dcc31a804510a216143f440ab86ce1aec3ec8181015e0db435d8d0f049a050a028c8ff00a223d41d280ab0e6204dc0648bfd043a238a055c3a501a9001600280aa80a301441d288f480a323d402880d58e6204dc06a88d2826f1a042ba86eb02be2832028c8f50aea230403c873111d61bac30780510f7e02a2028c92d00a104c60cf8202825f0544385815482571abc0b48c2a821f035c21940fd8bd617bc14b823281f31f6c47540f58a12064c60040eb873e19ec5358807125a26bc4c8820d0c1e2fc2074c66f0fae1f4c41b886b0bbe11cc36f40db8c5e09442fd87d9147503361ae836b08560f6c47540cb86ce085c09d409d8c22185c0f8405f8a06017a049c7bf125a347a042cd830e06083468440738ce21c845f481f280c7241c28b8907164601cc03189070d3e066c0428a870cae12cc104816080c701cc48380fd026e00f40f7830b0472018a042c073120e03f408781ef061608e4042806380c606a45914085807a051409b4073920e145c0f78a7080af04bc34e8717167e1b2453340438d7e12a464c40418e620802016c2c9008100a601480fd139201cc44d809c8053015c07c802902562c1c0668a0b0a3613e406e802d041a010c47f844b15fe2cac4d74043805204ac02b80f9160e033407280f5005a08340c3890b123e10ec33a88cf0bca20ec41b874d10e22a0445481d317fa23ac484890f0e3607ca014c057005a083402180290126078c0918b090d322c3c32c821f120e360c47f4043848e00b2014c043005a04e404b805701f22c1c10680cd00520324042890b1b06240a042ca11010900a602b802d005203d461b8699005a00a402b80f501b612ec0048a6d076e03a2021c13900ae010c194802d0052025c02b80f501c224fc0df8d5101b605c40a9857f010b241c08c88fe80870384021405780ae01ce016823d007a2c2419540579392226c098802d00521a6460a8084805b015c483802d00e606bc04ec517026d022638188fe80af00b402b822b01120edc58485b1012e1c0c0744089834e00b602b8239005a027202bc02d00e606fc0448b07084e015a04ec0f9064e295c0314073833e032a021c199086100b6395891501c2101c6a286a900e608dc11c804301d6226c04e89070d1e1a6404b8407181223fc27d84a3005a07e440041999a062c1a04ec0fd013a0662021c89b0182010c099407380e609240d7c03d161203ac34c8b0e834f03ac50b415d8a5e0572075c0eb034e09240658325064610c43548136834f19841208d0681d70b941718e4681130924065803d011101c6670890680b724843f187b91272162c2bc80eb083a107c146807100b5067e15d889a825b1d24096419d8d5e1aec44c88ed033a0e1c4dd419d91ee247c3ed88ec822f1ccc08b4169876e275c58986fd063601942fa829716e5056630c8158823b038408e40798cf607aa03bc38903da0af46fd8ae313ae01dc03c8950825305a404d41178252045a0ccc69f16122c3469840b5873e02d203fc91f00fd06460c88297039d065e34080e70dc903fe07f80d909d9063e4eb835282532c2409481be828705040a18922822f10b42178117160d06361f58b06831710cc0c4c28704fe01dc4f841858742236a0c1c6b5129904761c481ed085a04a44eb407f873e0c02035c07b0cf20b2417c87b912722f3c5428aa100fe04741e5806b03910486398812083030b243e187d905fa343c1a1824d042a050c0a08b6282ff0c5c2f7417d819e146c33e8109043e36420bdc69701b21aaa09fc1af027d023e347808e81671aec05940118d2600420bcc3351045) (q (ReplayFast.packedGroup 6 0x38a4025801f115a0474435880d089614042724007803a238c47f867d001623ac01788d3058e006c6e988ad000e225c28d893f0042022c32f88c1122619dc084837f017a085c04b8a94800f002c4758dd3115a23fc33e802f11a6029400e8d2f11c60b1c00d89070096101c0198007087e244c1c18081076e10bc0d58d6c8067002c4758dd3115a23fc33e802f11a6029400e8d2f11c60d741c6838912262304339892b0f7e24b405e402f8fb60e1c6aa401d801623ac47f801b120e19f434c80291bfa00bc42788971226234c456805300aa245402f8136801723fc00d8907080e00744718029112e14140058055122a1aec01987191a8a038402e804911a6301445681b70aa60dc42d740338036238c014800b00aa282c48a8897120e1a64282804b008e112c01980490ef6023c407881312e608ac41a87ef0ff221fc01a85eb0c5e010c46980b500a2244a021c44b0d76238c16486771ade326402184ab0f4207dc2f085e5015611d446089a1030a0f4c09f88ac801700a444b8699080e014c456839d17fa01844698913059201740c280470016230202ec01b0106241a029c029112e006c48385050096101c22580530e32351469980e10aa6040c0db812c80a7006c4838699089638bc01488970a0a012c33e8047036e00cc40b89730ea221fc102811b11a6025c05a8bf7122608fc028cbcd140624541db85b280671a6427281030afe048200ec8ff0036241c025867d080e0c3416780511c5222b400e8d731a86245402386ab127e015427c8897089633740db8c67046208bc01980530e7e050404c84ab010e205c2644053879a04fc3a0401d80a222b416788ff0036241c025867d079e1aec112805d06e20204469808d154234b411585050cde03cc0708047022a1974330865f0186014c1178cc7123e235c181820b0736092c46083430c32007406d80e9182d02361e7801b120e1f1c3e587c90faa1fe443f81450b66092c0708047022a1974330865f0186331c48f86f3144e235a040c0a5066e19cc3a9405d8036241c20389131a8a02d4469816d0f8a051c02380e7022a1732028c8ff0036012c33e8407073a007c469833700c20f3c37787c70f92077c43f805d122635140288a0d16b6038a02ec949012e1bc448385b300b901861ce88d3080e350c48a8647009e19dc48982170c3224c4054401f912e00a4471801f071623ac03088ff044a32dc27a4061803e0e2c47583a512260e7446983a111820d7444b802911c60b1c026c6b50ce601ec30c8217087602ec06584bd1559007e44b81d9080e013400f80611a8a316c5518cf51616020415d8194803f076407280e118b62a8c585801f0101018607e89150d5e0e74469804d007e19e444b802911c60b1c0ec815b0a961c6c04688eb01260e0422686db120e21dc28b87c3184a025c03080c1160e275c21540939ba6230413d8df90012275c06286a90181023638d854b0d5e19e4163807b079e0dac0f9844d10d621c449c87d3130620141a28145016607145b08d2d03f629ec050873c81030e7446980fd122a07642038dd318b633d447582bd160e26dc0d081a9091a025c0408db5122619ec53a89070b0e0462040c0e502ae054c240849e809b225c01481d911fe0894064851b076e03040998139003621bc5a5803b091900fe001804d18b600fc44b8cf503b202e415e8149160d00fe0268aa3076e271c4718dd3021a23ac07e891502b6101c17580ad1a5e00fc483806b05fe0d9c040403f809a271c1758d2f015a042c4718dd3021a23ac5518c5b0cf2000c07e8915080e0234489867b01c6183c21d80cb012626dc17d820d007d023655183b7138e374c08688eb06d61c0406e808d0e36043c06c8b07020a13ba046c40702960254040c9b7021d013607e8915080e1c646a280e1009a0e04040404d81c2101c6a2871901fa24540268081889a241c040889703b202e428b80f70265020633c854b0eca21c4402886b13061134483869705d602b404a8bef1a5e020408083b709ed013620389b7118203f448a8d450d5e03842a587190cf201ec175836b11d6053404d842b019a275c1ef83dd11c601343bb82c7012e02e404688970a1234bc07a890701f61b5c3078959050608341a6813d0a921f1c43e812a81f71a5c21583b70e3221ac354882a801b003447a839d11a602b407085091a8a152c3388d330e3203ec438880514ed03ee35787650dae0e04307811f1181035644b800d1a8a19c447a80e11a661c6406a88d301f620144388be10e8e23ac1c2846c81f7225c053800d11ea29fc07040d5912e029c00688f501c235143388d3300de21c44028a7e816323d433c80fb0226238c05884f1023902c607d80b1150219e44008805101a21c403789130cf629d4483858714ea0ea448340b181622a0407d40b1922a0b1c058867910161f0c06a835d05fa085c46083a30042244c05788ea82432c9448a411d9a8a01bc6994113805223d207dc02901c2039408980b1087603ec48381ad023213f422588070afe1fbc249815681f7038407288e3058e044c34b8a75096a010432a86590cae244c07f84f3070603ec09d8b07041a085c219843111820e242028d11054e326c004403791ea003444b80b10cf2047440588070f8605e44718063125a12ec03d8089087626bc27e844b1ade07dc01b411d8aae) (ReplayFast.packedGroup 5 0x1224360809114ea13e447f89070946034433a843b0c1e050c4f388011b19001e20380070016225c00f88ad0162234c33f800d12260e7c22389bb001e01fa006c0070016225c203801f115a02c4469867f0052238c36985570ce2003407280e102f632d44838e2f122a128c27e8d83033a10ec25f820d10021f6c00c895c801b003436980070016225c203801f115a02c4469867f1a66067438c85070876155c20380b111a60044260809702d60e145564011900e20144968871135e2f8410680f8801b001c338800b003e22b42ab8897080e02c4469867f0052238c25d8a751c4e241c57484a3089610ec3d284bf041a20043ed880d107e23ac271817f029d002e00588d3000e042c1ce88ad01aa029c33f84bb0cea00344898557002205ec4838e2f09fe128c58880890232112c21d8801100e2b04406883f0fde185c27185eb147a064422b4011801a244c00588d3000e042c1ce88ad01aa101c5358807125a26bc4c8820d0c1e186446089b7018e0e6c0c5400d8016234c003810b073a22b406a800d10022034075800b11a60e7c003810b073a22b406a867f02f6045c4838cd111c5003600588d3000e042c1ce88ad01aa029c33f80eb02f606b4483400b800e002c0068011122601dc5354011801a001c00580ad14fe002c1c1800d000e02b433c810b080e202c40287c310e2058c03788e3122a01540348a5f136e02da006c00d11d6001c005850b015a19e421d80111226155c1c184c1100e2014496887101ae02f44604011815a01dc5448078801b001c085800b01aa142c056867905d60da400688c108760044489807707462b8c0d68e39022e0edc48384a111c634bc3a9869701b22cea008c6790aae130440587c3015e00b2006c007015a0032005c007015a0bac20388ad001603846e988eb059200444718d2f003a0d9c03589070d2e0364020804d1225007620388c1136e0e8408740119ba623ac00381851182003621d80ca8017001c056867905d6042c00588eb001a34bc02a8bfd122a244c38d854b06d607cc438880514f5003600588eb059201ec0038407001a244c6a2867b074a038c07e8aa3122a0edc0088bfd1b2e238c054821705fe1f0c483869700e100463628712801b002c4758007015a19e42a5836b01da060c011871b122a1864027400b800e142405682eb080e0e2c6e9803f0e3235142a5806d11c634bc0fa800d0055001e20388ff0cfa006c483800b11d60074471802f11a60b1c00387191a8a34cc07080211a5e004402f83b7115a052c1c58407118226dc051842a8043001c69988ff0036241c07085870cfa002c475802f11a6101c6a28673003a))) (q (q (ReplayFast.packedGroup 4 0x1f84490805b084a21c42054005812e08dc4ed82e3034a019c09288eb004a36bc4604003800e23d40008151002a225c34a800b11fe006c00788d306ee24fc61e87190a3600446b187090212134c42d84d1043e183c30c800318de009c680815d118228641408005064e015a008c00711ea054400a88970d2a002c47f801b001e234c000866f120e24fc61e850108961c64717851b0cd2128400888e307ee1c54032803d027204d40d58bcb01ba22b42718553017e203c409880d12821fe4413810701a60112008c4b1094219a433383770cde0c3419a82c700b2056401d8243048e23046f4807511d60ee435a80df0f3d003e06780ef02f9002e0038151001630f434a88f5002a225c28380010a961c6400782090dea145c471843b0022234c48f876f10722c1430c8829118206e4611898511d615fc4ff8072802310ec283854b06ee0cd41168839176202740b9400f800e05440058c3d120e38bc0008719001b112c27d84a30a9619c421d84bf1002201c402880d107e1fbc4968871075228f422b8991020e11c4022400b800219c400388f502a2005444b869514ea1aac4838e2f09f20394251844b08761c842a584bf1002201c402880d107e050c3f7887107521ab451e8107027a0112000c00711ea054400a88970d2a00044898d4d0cf6) (ReplayFast.packedGroup 3 0x22b432b865311ea005444b869501ca30f40788139006210ec07f8907028613f42258012800b000c33e88ff0002001c0a8867f11a600dc456865911ea005444b8695012e02e406280090016238c03189db14da001438a81270246049429e854b025e01f4042400b800e23d40a88015112e000c33e88ff000219fc4698037115a02e40628009012e0ddc32b866d0d2a0cd416382f9124221c4005801701fe241a005c3770e4206c40f981111181000e000800711ea054400a88970d2a002c47f801b127e241c38c8c3d0a0219bc00788d306ee000c04b8c09019222b40de8553000a238c19a82c702b2027c51982f9092e)) (q (ReplayFast.packedGroup 2 0x242a5800711ea1c8400281510cfe234c01b88ad06ee19b400a88970a0e10ec58287e110522464005890700c6145c4718335186608b40068289078e1d0443b80390f863742006cbcb10f5002e000800711ea002439080030cfe234c03d867d001a23fa004c005000619f447f8001000e054433f88d3006e) (ReplayFast.packedGroup 0 0xc33e88ff0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1647815 : (runProg 6 (evenMask 217) (s1647815,get4 s1647815 0) p1647815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h84 h92 h116 h124
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2688 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2693 84) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u36 := (R (R (R Z4110 u56 56) u100 100) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u50 := (R (R (R Z4154 u56 56) u114 114) u120 120)
  have u51 := (R (R (R Z4158 u56 56) u115 115) u120 120)
  have u99 := (R (R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103) u115 115)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s1647815 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3707,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z843 65),Z1603,(R u101 Z2734 101)⟩,⟨⟨(R u1 Z389 1),Z3884,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1125,(R u101 Z1933 101),(R u121 Z2978 121)⟩,⟨⟨Z535,Z4138,Z535,Z535⟩,(R Z1335 u92 92),(R u36 Z2228 36),Z3235⟩,⟨(R u7 Z707 7),Z1518,Z2383,Z3434⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3754,(R u65 Z65 65),(R u65 Z65 65)⟩,Z895,Z1630,Z2799⟩,⟨⟨Z450,Z3963,Z450,Z450⟩,(R u71 Z1167 71),Z2064,(R u124 (R u116 Z3083 116) 124)⟩,⟨Z572,Z1367,Z2276,Z3280⟩,⟨(R u71 Z745 71),Z1540,Z2418,Z3500⟩⟩,⟨⟨⟨Z259,Z3786,Z259,Z259⟩,(R u116 (R u84 Z1003 84) 116),Z1730,(R u57 Z2918 57)⟩,⟨⟨Z473,(R (R Z4013 u56 56) u120 120),Z473,Z473⟩,Z1222,Z2139,(R u121 Z3132 121)⟩,⟨Z605,Z1468,Z2332,Z3323⟩,⟨Z776,Z1558,Z2464,Z3569⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3841,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1075 u69 69),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2938 121)⟩,⟨⟨Z497,Z4043,Z497,Z497⟩,(R u121 Z1274 121),Z2193,Z3184⟩,⟨Z675,Z1502,Z2358,Z3384⟩,⟨Z800,Z1583,(R (R u50 (R Z2563 u49 49) 50) u52 52),Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3713,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u65 Z856 65),Z1607,(R u101 Z2742 101)⟩,⟨⟨(R u65 Z415 65),Z3941,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1129,(R u101 Z1938 101),(R u57 (R u51 Z3010 51) 57)⟩,⟨⟨(R Z545 u67 67),Z4145,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1339,Z2236,Z3241⟩,⟨(R u7 Z716 7),Z1528,Z2389,Z3443⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,Z907,Z1641,(R Z2803 u120 120)⟩,⟨⟨Z454,Z3972,Z454,Z454⟩,(R u71 Z1174 71),(R u57 Z2076 57),(R u124 (R u116 Z3095 116) 124)⟩,⟨Z577,Z1386,(R u37 Z2291 37),(R u124 Z3296 124)⟩,⟨(R u71 Z751 71),Z1544,(R Z2433 u103 103),Z3521⟩⟩,⟨⟨⟨Z284,Z3792,Z284,Z284⟩,(R (R u84 Z1017 84) u92 92),(R (R (R Z1761 u97 97) u100 100) u114 114),(R u57 Z2924 57)⟩,⟨⟨Z479,Z4018,Z479,Z479⟩,(R u57 Z1242 57),Z2143,(R u121 Z3142 121)⟩,⟨Z626,Z1472,Z2340,Z3333⟩,⟨Z782,Z1563,Z2473,Z3575⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3868,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1092,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2944 121)⟩,⟨⟨Z509,Z4057,Z509,Z509⟩,(R u121 Z1280 121),Z2197,Z3207⟩,⟨Z682,Z1506,Z2367,Z3390⟩,⟨Z804,Z1588,(R u51 Z2613 51),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3719,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u50 Z871 50),Z1612,(R u50 Z2758 50)⟩,⟨⟨(R u65 Z428 65),Z3951,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1139 7),Z1957,(R u57 (R u51 Z3014 51) 57)⟩,⟨⟨Z552,Z4152,Z552,Z552⟩,Z1347,Z2253,Z3260⟩,⟨(R u7 Z723 7),Z1532,Z2401,Z3452⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,(R u51 Z935 51),(R Z1657 u92 92),Z2821⟩,⟨⟨Z459,Z3979,Z459,Z459⟩,Z1184,(R u121 Z2100 121),(R u57 Z3110 57)⟩,⟨(R Z593 u92 92),(R Z1391 u92 92),(R u101 Z2310 101),(R u124 Z3303 124)⟩,⟨Z764,Z1548,Z2439,Z3545⟩⟩,⟨⟨⟨Z293,Z3820,Z293,Z293⟩,Z1032,(R u36 Z1825 36),(R u121 Z2930 121)⟩,⟨⟨Z483,Z4027,Z483,Z483⟩,(R u57 Z1250 57),Z2166,(R u121 Z3150 121)⟩,⟨Z637,Z1494,Z2344,Z3339⟩,⟨Z790,Z1568,Z2483,Z3582⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3876,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1101,(R u37 Z1908 37),(R u57 Z2952 57)⟩,⟨⟨(R Z519 u3 3),Z4071,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1293,Z2219,Z3211⟩,⟨Z697,Z1510,Z2372,Z3413⟩,⟨Z809,Z1592,(R u51 (R Z2620 u49 49) 51),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u50 Z883 50),Z1618,(R u50 Z2771 50)⟩,⟨⟨Z441,Z3958,Z441,Z441⟩,(R u7 Z1149 7),(R (R Z2035 u39 39) u56 56),(R u124 (R u121 Z3029 121) 124)⟩,⟨Z568,Z1358,(R u124 Z2261 124),Z3264⟩,⟨(R u71 Z736 71),Z1536,Z2409,Z3467⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3780,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z948 84),(R u50 (R u36 Z1724 36) 50),(R (R (R Z2855 u103 103) u115 115) u120 120)⟩,⟨⟨Z467,Z4002,Z467,Z467⟩,Z1210,(R Z2112 u97 97),(R u57 Z3117 57)⟩,⟨(R Z598 u92 92),Z1400,(R u101 Z2320 101),Z3317⟩,⟨Z772,Z1554,Z2458,Z3563⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3833,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1058,(R u36 Z1840 36),(R u121 Z2934 121)⟩,⟨⟨Z488,Z4034,Z488,Z488⟩,(R u121 Z1265 121),Z2170,Z3180⟩,⟨(R Z651 u69 69),Z1498,Z2349,Z3372⟩,⟨Z796,Z1579,Z2487,Z3596⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3880,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1112,(R u37 Z1913 37),(R u57 Z2956 57)⟩,⟨⟨Z525,Z4078,Z525,Z525⟩,Z1311,Z2223,Z3225⟩,⟨Z702,Z1514,Z2376,Z3427⟩,⟨(R u1 Z817 1),Z1598,(R u37 Z2716 37),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z845 65),Z1604,(R u101 Z2736 101)⟩,⟨⟨(R u1 Z392 1),Z3885,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1126,(R u101 Z1934 101),(R u121 Z2979 121)⟩,⟨⟨Z538,Z4139,Z538,Z538⟩,(R Z1336 u92 92),Z2230,Z3236⟩,⟨(R u7 Z710 7),Z1519,Z2385,Z3436⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z901 84),Z1631,(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z451,Z3964,Z451,Z451⟩,(R u71 Z1169 71),(R u57 Z2067 57),(R u124 (R u116 Z3086 116) 124)⟩,⟨Z573,Z1378,(R u37 Z2278 37),(R u124 Z3291 124)⟩,⟨(R u71 Z746 71),Z1541,Z2420,Z3501⟩⟩,⟨⟨⟨Z264,Z3787,Z264,Z264⟩,(R u116 (R u84 Z1006 84) 116),(R u50 Z1732 50),(R u57 Z2919 57)⟩,⟨⟨Z476,Z4015,Z476,Z476⟩,(R u84 Z1225 84),Z2140,(R u121 Z3136 121)⟩,⟨Z609,Z1469,Z2333,Z3324⟩,⟨Z777,Z1559,Z2466,Z3570⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3854,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1076,(R u101 Z1891 101),(R u121 Z2940 121)⟩,⟨⟨Z499,(R (R Z4046 u56 56) u120 120),Z499,Z499⟩,(R u121 Z1276 121),Z2194,Z3200⟩,⟨Z678,Z1503,Z2361,Z3385⟩,⟨Z801,Z1584,(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3616⟩⟩⟩,⟨⟨⟨⟨Z35,Z3715,Z35,Z35⟩,Z859,Z1608,(R u101 Z2745 101)⟩,⟨⟨(R u65 Z418 65),Z3942,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1132 7),(R u101 Z1939 101),(R u57 Z3011 57)⟩,⟨⟨Z546,Z4146,Z546,Z546⟩,(R Z1340 u92 92),(R u36 Z2238 36),Z3247⟩,⟨(R u7 Z719 7),Z1529,Z2392,Z3445⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,Z917,(R Z1653 u92 92),(R (R Z2805 u114 114) u120 120)⟩,⟨⟨Z455,Z3973,Z455,Z455⟩,(R u71 Z1175 71),(R u57 Z2080 57),(R u124 (R Z3101 u92 92) 124)⟩,⟨Z579,(R Z1388 u92 92),(R u37 Z2294 37),(R u124 Z3297 124)⟩,⟨Z758,Z1545,(R Z2434 u103 103),Z3528⟩⟩,⟨⟨⟨Z285,Z3803,Z285,Z285⟩,Z1023,(R u51 (R u36 Z1773 36) 51),(R u57 Z2925 57)⟩,⟨⟨Z480,Z4019,Z480,Z480⟩,(R u57 Z1244 57),Z2147,(R u121 Z3143 121)⟩,⟨Z628,Z1487,Z2341,Z3335⟩,⟨Z785,Z1564,Z2474,Z3577⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3873,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1097,Z1905,(R u121 Z2945 121)⟩,⟨⟨Z512,(R (R Z4061 u56 56) u120 120),Z512,Z512⟩,Z1288,Z2203,Z3208⟩,⟨Z683,Z1507,Z2368,Z3401⟩,⟨Z806,Z1589,(R (R u51 (R Z2615 u49 49) 51) u52 52),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3721,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u50 Z873 50),Z1614,(R u50 Z2760 50)⟩,⟨⟨(R u65 Z431 65),Z3952,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1143 7),Z2011,(R u57 Z3015 57)⟩,⟨⟨Z558,(R (R Z4163 u56 56) u120 120),Z558,Z558⟩,Z1349,(R u124 Z2255 124),Z3261⟩,⟨(R u7 Z725 7),Z1533,(R Z2406 u39 39),Z3454⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3775,(R u36 Z156 36),(R u36 Z156 36)⟩,(R (R Z938 u3 3) u20 20),(R Z1658 u92 92),(R u51 Z2824 51)⟩,⟨⟨Z460,Z3999,Z460,Z460⟩,Z1196,(R u121 Z2102 121),(R u57 Z3111 57)⟩,⟨(R Z595 u92 92),(R Z1392 u92 92),(R u101 Z2311 101),Z3306⟩,⟨Z768,Z1550,Z2442,Z3546⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3823,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1046 u5 5),(R u36 Z1831 36),(R u121 Z2931 121)⟩,⟨⟨Z484,(R (R Z4030 u56 56) u120 120),Z484,Z484⟩,(R u57 Z1251 57),Z2167,Z3158⟩,⟨Z641,Z1495,Z2345,Z3341⟩,⟨Z791,Z1569,Z2484,Z3589⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3877,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1102,(R u37 Z1910 37),(R u57 Z2953 57)⟩,⟨⟨Z520,Z4072,Z520,Z520⟩,Z1302,(R Z2220 u99 99),Z3213⟩,⟨Z699,Z1511,Z2373,Z3417⟩,⟨Z810,Z1594,Z2700,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3739,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u50 Z884 50),Z1627,(R u50 Z2772 50)⟩,⟨⟨Z443,Z3959,Z443,Z443⟩,(R u71 Z1161 71),Z2052,(R u121 Z3037 121)⟩,⟨Z569,Z1363,(R u124 Z2265 124),Z3267⟩,⟨(R u71 Z739 71),Z1537,Z2411,Z3469⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3782,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R Z969 u67 67) u115 115),(R u50 (R u36 Z1726 36) 50),(R u57 Z2914 57)⟩,⟨⟨Z469,Z4008,Z469,Z469⟩,(R u84 Z1213 84),Z2117,(R u57 Z3118 57)⟩,⟨Z599,Z1406,Z2325,Z3319⟩,⟨Z773,Z1555,Z2460,Z3564⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3835,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1060,(R (R u36 Z1842 36) u52 52),(R u121 Z2935 121)⟩,⟨⟨Z491,Z4035,Z491,Z491⟩,(R u121 Z1268 121),Z2174,Z3181⟩,⟨Z652,Z1499,Z2351,Z3373⟩,⟨Z797,Z1580,(R u121 Z2532 121),Z3610⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3881,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1121,(R u37 Z1915 37),(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨Z526,Z4132,Z526,Z526⟩,Z1312,Z2224,Z3232⟩,⟨Z703,Z1515,Z2377,Z3430⟩,⟨(R u1 Z823 1),Z1600,(R Z2722 u49 49),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z847 65),Z1605,(R u101 Z2738 101)⟩,⟨⟨(R u1 Z398 1),Z3886,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1127,(R u101 Z1936 101),(R u121 Z2982 121)⟩,⟨⟨(R Z540 u67 67),Z4140,(R Z540 u67 67),(R Z540 u67 67)⟩,(R Z1337 u92 92),(R u36 Z2232 36),Z3237⟩,⟨(R u7 Z713 7),Z1520,Z2386,Z3437⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z902 84),Z1632,(R (R Z2801 u114 114) u120 120)⟩,⟨⟨Z452,Z3965,Z452,Z452⟩,(R u71 Z1171 71),(R u57 Z2070 57),(R u124 (R u116 Z3089 116) 124)⟩,⟨Z574,Z1381,(R u37 Z2281 37),Z3293⟩,⟨(R u71 Z748 71),Z1542,(R Z2430 u103 103),Z3503⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3789,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u116 (R u84 Z1009 84) 116),Z1756,(R u57 Z2921 57)⟩,⟨⟨Z477,Z4016,Z477,Z477⟩,Z1235,Z2141,(R u121 Z3137 121)⟩,⟨(R Z621 u5 5),Z1470,Z2335,Z3327⟩,⟨Z778,Z1560,Z2468,Z3572⟩⟩,⟨⟨⟨Z334,Z3861,Z334,Z334⟩,Z1088,(R u101 Z1892 101),(R u121 Z2941 121)⟩,⟨⟨Z500,Z4048,Z500,Z500⟩,(R u121 Z1277 121),Z2195,Z3205⟩,⟨Z679,Z1504,Z2362,Z3386⟩,⟨Z802,Z1585,(R (R u50 (R Z2565 u49 49) 50) u52 52),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,Z864,Z1609,Z2748⟩,⟨⟨(R u65 Z422 65),Z3943,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1135 7),(R u101 Z1940 101),(R u57 Z3012 57)⟩,⟨⟨Z549,(R (R Z4149 u56 56) u120 120),Z549,Z549⟩,Z1341,(R u36 Z2241 36),Z3258⟩,⟨(R u7 Z720 7),Z1530,Z2394,Z3446⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,Z928,(R Z1654 u92 92),Z2806⟩,⟨⟨Z456,(R (R Z3976 u56 56) u120 120),Z456,Z456⟩,Z1177,(R u121 Z2093 121),Z3105⟩,⟨Z581,(R Z1389 u92 92),Z2299,Z3300⟩,⟨Z761,Z1546,Z2435,Z3531⟩⟩,⟨⟨⟨Z287,Z3806,Z287,Z287⟩,Z1028,(R u36 Z1819 36),(R u57 Z2928 57)⟩,⟨⟨Z481,Z4025,Z481,Z481⟩,(R u57 Z1245 57),Z2164,(R u121 Z3144 121)⟩,⟨Z631,Z1488,Z2342,Z3337⟩,⟨Z787,Z1565,Z2477,Z3578⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3874,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1098,(R u37 Z1906 37),Z2946⟩,⟨⟨(R Z514 u3 3),Z4063,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1290,(R Z2217 u99 99),Z3209⟩,⟨Z685,Z1508,Z2369,Z3410⟩,⟨Z807,Z1590,(R (R u51 (R Z2616 u49 49) 51) u52 52),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3722,(R u1 Z42 1),(R u1 Z42 1)⟩,Z881,Z1615,Z2762⟩,⟨⟨Z436,Z3953,Z436,Z436⟩,(R u7 Z1145 7),(R u36 Z2022 36),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z560,(R (R Z4164 u56 56) u120 120),Z560,Z560⟩,Z1353,Z2256,Z3262⟩,⟨Z728,Z1534,(R Z2407 u39 39),Z3458⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3776,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u84 Z944 84),Z1712,(R (R Z2830 u39 39) u56 56)⟩,⟨⟨Z461,Z4000,Z461,Z461⟩,(R (R Z1205 u20 20) u56 56),(R u121 Z2106 121),(R u57 Z3112 57)⟩,⟨(R Z596 u92 92),Z1395,(R u101 Z2313 101),(R u124 Z3309 124)⟩,⟨Z770,Z1551,Z2456,Z3547⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3824,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1051,(R u36 Z1836 36),(R u121 Z2932 121)⟩,⟨⟨Z485,Z4032,Z485,Z485⟩,(R u57 Z1253 57),Z2168,Z3160⟩,⟨Z644,Z1496,Z2346,Z3352⟩,⟨Z794,Z1571,Z2485,Z3591⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3878,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1106,(R u37 Z1911 37),(R u57 (R u50 Z2954 50) 57)⟩,⟨⟨Z522,(R (R Z4075 u56 56) u120 120),Z522,Z522⟩,Z1309,(R Z2221 u99 99),Z3214⟩,⟨Z700,Z1512,Z2374,Z3424⟩,⟨Z811,Z1595,(R u37 Z2703 37),Z3665⟩⟩⟩,⟨⟨⟨⟨Z61,Z3746,Z61,Z61⟩,(R u84 Z891 84),Z1628,Z2773⟩,⟨⟨Z444,Z3961,Z444,Z444⟩,(R u71 Z1163 71),(R (R (R Z2058 u100 100) u103 103) u120 120),(R u121 Z3038 121)⟩,⟨Z570,Z1364,(R u124 Z2268 124),Z3268⟩,⟨(R u71 Z740 71),Z1538,Z2414,Z3479⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3783,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z999 84),(R u50 (R u36 Z1728 36) 50),(R u57 Z2915 57)⟩,⟨⟨Z470,Z4009,Z470,Z470⟩,(R u84 Z1219 84),Z2124,(R u57 Z3123 57)⟩,⟨Z600,(R (R Z1418 u20 20) u60 60),Z2329,Z3321⟩,⟨Z774,Z1556,Z2461,Z3566⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3837,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1067,(R (R u36 Z1843 36) u52 52),(R u121 Z2936 121)⟩,⟨⟨Z493,Z4041,Z493,Z493⟩,(R u121 Z1270 121),Z2183,Z3182⟩,⟨Z659,Z1500,Z2353,Z3380⟩,⟨Z798,Z1581,(R (R (R Z2537 u97 97) u114 114) u115 115),Z3613⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3882,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1123,Z1931,(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨Z529,Z4133,Z529,Z529⟩,Z1313,(R u36 Z2225 36),Z3233⟩,⟨Z704,Z1516,Z2379,Z3432⟩,⟨(R Z833 u49 49),Z1601,(R u101 Z2729 101),Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z849 65),Z1606,(R u101 Z2740 101)⟩,⟨⟨Z410,Z3939,Z410,Z410⟩,Z1128,(R u101 Z1937 101),Z2999⟩,⟨⟨(R Z541 u67 67),(R (R Z4143 u56 56) u120 120),(R Z541 u67 67),(R Z541 u67 67)⟩,(R Z1338 u92 92),(R u36 Z2234 36),Z3240⟩,⟨(R u7 Z714 7),Z1527,Z2388,Z3439⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z904 84),Z1634,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z453,Z3971,Z453,Z453⟩,(R u71 Z1172 71),(R u57 Z2074 57),(R u124 (R u116 Z3092 116) 124)⟩,⟨Z576,Z1384,(R u37 Z2285 37),Z3294⟩,⟨(R u71 Z749 71),Z1543,(R Z2432 u103 103),Z3505⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3791,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u116 (R u84 Z1012 84) 116),(R (R (R Z1759 u97 97) u100 100) u114 114),(R u57 Z2922 57)⟩,⟨⟨Z478,Z4017,Z478,Z478⟩,(R u57 Z1239 57),Z2142,(R u121 Z3138 121)⟩,⟨(R Z625 u5 5),Z1471,Z2339,Z3328⟩,⟨Z779,Z1562,Z2471,Z3574⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3866,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1089,(R u101 Z1901 101),(R u121 Z2942 121)⟩,⟨⟨Z503,Z4049,Z503,Z503⟩,(R u121 Z1279 121),Z2196,Z3206⟩,⟨Z680,Z1505,Z2365,Z3388⟩,⟨Z803,Z1586,(R u50 (R Z2566 u49 49) 50),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3718,(R u1 Z38 1),(R u1 Z38 1)⟩,Z869,Z1610,Z2753⟩,⟨⟨(R u65 Z424 65),Z3945,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1137 7),(R u101 Z1941 101),(R u57 (R u51 Z3013 51) 57)⟩,⟨⟨Z551,Z4151,Z551,Z551⟩,Z1346,(R u124 Z2252 124),Z3259⟩,⟨(R u7 Z722 7),Z1531,Z2395,Z3449⟩⟩,⟨⟨⟨Z87,Z3763,Z87,Z87⟩,(R u51 Z932 51),(R Z1655 u92 92),(R u51 Z2817 51)⟩,⟨⟨Z457,Z3978,Z457,Z457⟩,Z1182,(R u121 Z2096 121),(R u57 Z3106 57)⟩,⟨Z583,(R Z1390 u92 92),(R u101 Z2304 101),(R u124 Z3302 124)⟩,⟨Z762,Z1547,Z2438,Z3534⟩⟩,⟨⟨⟨Z290,Z3809,Z290,Z290⟩,Z1030,(R u36 Z1822 36),(R u57 (R Z2929 u49 49) 57)⟩,⟨⟨Z482,Z4026,Z482,Z482⟩,(R u57 Z1248 57),Z2165,(R u121 Z3149 121)⟩,⟨Z635,Z1489,Z2343,Z3338⟩,⟨Z788,Z1566,Z2482,Z3579⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3875,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1100,(R u37 Z1907 37),(R u57 (R u50 Z2951 50) 57)⟩,⟨⟨(R Z515 u3 3),Z4070,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1291,(R Z2218 u99 99),Z3210⟩,⟨Z694,Z1509,Z2371,Z3412⟩,⟨Z808,Z1591,(R (R u51 (R Z2618 u49 49) 51) u52 52),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3724,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u50 Z882 50),Z1616,(R u50 Z2770 50)⟩,⟨⟨Z440,(R (R Z3956 u56 56) u120 120),Z440,Z440⟩,(R u7 Z1148 7),(R u36 Z2029 36),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z567,Z4167,Z567,Z567⟩,Z1355,(R u124 Z2259 124),Z3263⟩,⟨(R u71 Z733 71),Z1535,(R Z2408 u39 39),Z3463⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3778,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z945 84),(R u36 Z1723 36),(R (R (R Z2853 u103 103) u115 115) u120 120)⟩,⟨⟨Z462,Z4001,Z462,Z462⟩,(R u84 Z1209 84),(R u121 Z2109 121),(R u57 Z3116 57)⟩,⟨(R Z597 u92 92),Z1397,(R u101 Z2317 101),(R Z3314 u120 120)⟩,⟨Z771,Z1553,Z2457,Z3550⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3830,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1054,(R (R u36 Z1839 36) u52 52),(R u121 Z2933 121)⟩,⟨⟨Z486,Z4033,Z486,Z486⟩,(R u57 Z1254 57),Z2169,Z3179⟩,⟨(R Z647 u69 69),Z1497,Z2348,Z3357⟩,⟨Z795,Z1572,Z2486,Z3593⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3879,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1109,(R u37 Z1912 37),(R u57 (R u50 Z2955 50) 57)⟩,⟨⟨Z523,Z4077,Z523,Z523⟩,Z1310,(R Z2222 u99 99),Z3219⟩,⟨Z701,Z1513,Z2375,Z3425⟩,⟨(R u1 Z814 1),Z1597,(R u37 Z2710 37),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3752,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z892 84),Z1629,Z2788⟩,⟨⟨Z446,Z3962,Z446,Z446⟩,(R u71 Z1165 71),(R (R (R Z2060 u100 100) u103 103) u120 120),(R u121 Z3041 121)⟩,⟨Z571,Z1365,(R Z2271 u100 100),Z3274⟩,⟨(R u71 Z742 71),Z1539,Z2415,Z3486⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3784,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R u116 (R u84 Z1000 84) 116),(R u50 Z1729 50),(R u57 Z2917 57)⟩,⟨⟨Z472,Z4010,Z472,Z472⟩,(R u84 Z1220 84),Z2138,(R u57 Z3124 57)⟩,⟨Z602,Z1447,Z2330,Z3322⟩,⟨Z775,Z1557,Z2462,Z3568⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3840,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1072 u69 69),(R u37 Z1885 37),(R u121 Z2937 121)⟩,⟨⟨Z496,Z4042,Z496,Z496⟩,(R u121 Z1271 121),Z2191,Z3183⟩,⟨Z665,Z1501,Z2356,Z3382⟩,⟨Z799,Z1582,(R (R u50 (R Z2562 u49 49) 50) u52 52),Z3614⟩⟩,⟨⟨⟨Z386,Z3883,Z386,Z386⟩,Z1124,(R u101 Z1932 101),(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨Z531,(R (R Z4136 u56 56) u120 120),Z531,Z531⟩,Z1314,Z2227,Z3234⟩,⟨Z705,Z1517,Z2382,Z3433⟩,⟨(R u65 Z840 65),Z1602,(R u101 Z2732 101),Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1647815 ok1647815)
