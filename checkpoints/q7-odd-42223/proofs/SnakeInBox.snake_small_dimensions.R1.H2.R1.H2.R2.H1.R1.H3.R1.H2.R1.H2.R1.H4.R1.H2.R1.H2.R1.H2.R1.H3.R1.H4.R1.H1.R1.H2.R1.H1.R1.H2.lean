import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2296123 : Store4 := (node (node (node (node (node (lf 286739) (lf 12819243183) (lf 69825498701855) (lf 3178833)) (node (lf 3288604689) (lf 1581241) (lf 7449976939) (lf 10470088732)) (node (lf 120409073885339) (lf 141300197630113) (lf 811059) (lf 11274936360)) (node (lf 55528894308389) (lf 53331750395977) (lf 3244303) (lf 1597540))) (node (node (lf 9463472261) (lf 62126769446953) (lf 123710025179297) (lf 3473761)) (node (lf 10403111059) (lf 3959857197) (lf 68726792429613) (lf 1106020)) (node (lf 6375858207) (lf 55530236715013) (lf 8523833451) (lf 11543412780)) (node (lf 15503532199) (lf 5704933395) (lf 3178789) (lf 1015880))) (node (node (lf 1630343) (lf 132503030833297) (lf 13134550210374361710628) (lf 3359083)) (node (lf 83572884127876) (lf 69823350956079) (lf 140203907735727) (lf 10201137176)) (node (lf 35736342700049) (lf 12175328519692063703106) (lf 140754603065534) (lf 819252)) (node (lf 6789194545579406164104) (lf 14497136790) (lf 3375413) (lf 819284))) (node (node (lf 95117487743109) (lf 12819308695) (lf 1908841) (lf 3391869)) (node (lf 48930482233353) (lf 12819325087) (lf 141303419363505) (lf 10469572636)) (node (lf 123705863938193) (lf 14832771277) (lf 3252619) (lf 12885450816)) (node (lf 130304007577765) (lf 14967070875) (lf 3178821) (lf 139653412798566)))) (node (node (node (lf 1335429) (lf 16040452267) (lf 140202833862815) (lf 3375445)) (node (lf 10805715085) (lf 106115288604825) (lf 16040943787) (lf 11543830572)) (node (lf 88521223397525) (lf 1153027620231053472) (lf 2105577) (lf 11275108392)) (node (lf 88255274378863047984037892) (lf 62128917192777) (lf 3211543) (lf 16107724912))) (node (node (lf 11074183301) (lf 91882494582086001678942224) (lf 9445746397715736690848) (lf 3375461)) (node (lf 46730922074131) (lf 8389091357) (lf 131957302051020) (lf 16107233392)) (node (lf 14966595743) (lf 97926681079912863791333380) (lf 1711436586065690716) (lf 131952938975276)) (node (lf 1384489) (lf 51132995510293) (lf 3326247) (lf 15034081376))) (node (node (lf 22541666230281) (lf 132504104607889) (lf 108203214782563847118798918) (lf 3375473)) (node (lf 1252017190627065862) (lf 11732417495893935505438) (lf 9372026984762097385646) (lf 123155503644696)) (node (lf 87045020344130017658339344) (lf 1794255) (lf 17249067233) (lf 17046683700)) (node (lf 8560118009301034123400) (lf 53332287332377) (lf 3506485) (lf 17046683732))) (node (node (lf 112711552966797) (lf 12752191654) (lf 62129454243913) (lf 3506557)) (node (lf 84628054252196339615170568) (lf 9371810785588751483038) (lf 8892402629997261095088) (lf 10469802012)) (node (lf 123708011454617) (lf 15906611405) (lf 3326211) (lf 13893107776)) (node (lf 1062946280693907596) (lf 68725718605909) (lf 3375433) (lf 1062946280693907596)))) (node (node (node (lf 1335443) (lf 8781505959783715651750) (lf 1843297) (lf 3490133)) (node (lf 14026940553) (lf 1531963) (lf 68727060930667) (lf 12885426183)) (node (lf 720662262378037388) (lf 581699) (lf 1908921) (lf 139649252048936)) (node (lf 92370051022980) (lf 101553310987325458780586000) (lf 3375385) (lf 17047249022))) (node (node (lf 1105927) (lf 106114751783081) (lf 6778806307) (lf 3506533)) (node (lf 29138736029701) (lf 8389140525) (lf 69826572574823) (lf 17046757502)) (node (lf 14966579351) (lf 12027628456416746422278) (lf 14093884496544902529118) (lf 12885426228)) (node (lf 89464347826477860678582308) (lf 12544200348022960848916) (lf 3457321) (lf 15436734566))) (node (node (lf 79791760605864921497911300) (lf 3557187619) (lf 131407277777095) (lf 3482023)) (node (lf 1253527) (lf 106115691405471) (lf 13577312605488510992464) (lf 10201563160)) (node (lf 123705863954589) (lf 1053962173398220994) (lf 17248952513) (lf 13893058618)) (node (lf 102815948431523) (lf 1777817) (lf 3350935) (lf 15033401440))) (node (node (lf 9961593105864873607174) (lf 12752044182) (lf 57731139051561) (lf 3408255)) (node (lf 101715094446217) (lf 4362592289) (lf 1007735) (lf 139648446742556)) (node (lf 11476983971) (lf 647239) (lf 3514795) (lf 126456722931776)) (node (lf 3288719399) (lf 68725718556749) (lf 3490121) (lf 3288719399)))) (node (node (node (lf 2483101701) (lf 62126769446959) (lf 12986944728738600517712) (lf 3318163)) (node (lf 7674638256168252833928) (lf 104466155389082) (lf 62129722662957) (lf 688135)) (node (lf 990879889489035404) (lf 1630403) (lf 140753059381432) (lf 11543273516)) (node (lf 10847144907794593103878) (lf 132505178579089) (lf 3490073) (lf 15033172040))) (node (node (lf 581639) (lf 97318390276241) (lf 57731139018789) (lf 3424615)) (node (lf 46732801122309) (lf 8389042205) (lf 69826438291503) (lf 10200973336)) (node (lf 53328528793625) (lf 48933703852041) (lf 14093884494345342271550) (lf 647220)) (node (lf 92919941079177) (lf 14564253847) (lf 3178801) (lf 1695868))) (node (node (lf 92919001391241) (lf 3825639445) (lf 130857454854342) (lf 3449251)) (node (lf 18143619751945) (lf 17114341567) (lf 13577312604388730732592) (lf 10469408796)) (node (lf 88521223381137) (lf 7315529805) (lf 3162371) (lf 126456320278586)) (node (lf 97318390292645) (lf 6241869907) (lf 3473729) (lf 1015908))) (node (node (lf 927837191354318982) (lf 31339638497305) (lf 132506789404841) (lf 3539327)) (node (lf 7969822190145161560200) (lf 11806208975238511067168) (lf 1007715) (lf 105564391079976)) (node (lf 55528088969251) (lf 1695943) (lf 3227913) (lf 688195)) (node (lf 4228243495) (lf 123709890863261) (lf 3244363) (lf 4228243495))))) (node (node (node (node (lf 9518817198302440767492) (lf 16040468655) (lf 15101321435) (lf 3211601)) (node (lf 5436088337) (lf 12416524441) (lf 109412288176133265261609002) (lf 11274616839)) (node (lf 981871590655615122) (lf 869299194036617376) (lf 679987) (lf 13892911144)) (node (lf 55528088969221) (lf 62127843418185) (lf 3260687) (lf 15435874371))) (node (node (lf 10000343173) (lf 62125695639569) (lf 9445746397716005191888) (lf 3490145)) (node (lf 84672462880915) (lf 3959857181) (lf 110016382146554406048989228) (lf 15435874311)) (node (lf 10805829787) (lf 55531042086981) (lf 8523833435) (lf 123156845821996)) (node (lf 15503515811) (lf 46734814781461) (lf 3195173) (lf 17046683720))) (node (node (lf 1122313) (lf 106114751733905) (lf 13134568224772871192612) (lf 3309933)) (node (lf 85772108734596) (lf 69823350956063) (lf 9372026984762366017742) (lf 10201194520)) (node (lf 53328528744465) (lf 1695949) (lf 140754602934462) (lf 15435874356)) (node (lf 8560118009301034123428) (lf 14899789974) (lf 3391797) (lf 15435874388))) (node (node (lf 95118293082253) (lf 12416508055) (lf 62129454243941) (lf 3416479)) (node (lf 84626873552489231146975240) (lf 17114325179) (lf 141303419314353) (lf 13892812828)) (node (lf 123708011454621) (lf 15906513101) (lf 3260675) (lf 13087801408)) (node (lf 792728653582860428) (lf 1810525) (lf 3211591) (lf 16107143280)))) (node (node (node (lf 1597573) (lf 12819226791) (lf 17114587355) (lf 3391829)) (node (lf 14026940557) (lf 12953526441) (lf 130857723322538) (lf 425991)) (node (lf 88521223397517) (lf 9445602264933327044768) (lf 2105561) (lf 126455112319016)) (node (lf 88255274414894044026257412) (lf 53331750363153) (lf 3227927) (lf 1015875))) (node (node (lf 13221666949) (lf 97318524526761) (lf 9445746396616225063072) (lf 3391845)) (node (lf 46732801122323) (lf 4362510381) (lf 130307833036972) (lf 1015815)) (node (lf 10671579287) (lf 13691822274) (lf 2089087) (lf 11543740460)) (node (lf 22542605918217) (lf 12544200349672429731908) (lf 3375401) (lf 819279))) (node (node (lf 40133852274697) (lf 8855234388183685070992) (lf 108203214782563847118798886) (lf 3408241)) (node (lf 10268893331) (lf 11732696719070832476190) (lf 9372022478413690945710) (lf 10201366552)) (node (lf 87046200935750735069642768) (lf 1925327) (lf 17249067201) (lf 105565599039546)) (node (lf 8560118009301034107016) (lf 48933972287513) (lf 3522869) (lf 15033204832))) (node (node (lf 253969) (lf 12752191638) (lf 62129454243881) (lf 3539325)) (node (lf 84628054252200188107210760) (lf 1581121) (lf 9445818464107209818288) (lf 126454307012636)) (node (lf 123708011454609) (lf 14832738445) (lf 3350935) (lf 12885590080)) (node (lf 1062944631225090188) (lf 53332555767885) (lf 3408201) (lf 1062944631225090188)))) (node (node (node (lf 1597587) (lf 1450033) (lf 53332690051153) (lf 3539285)) (node (lf 11879587985) (lf 105015911211163) (lf 68726792478821) (lf 12886007872)) (node (lf 990879889489084564) (lf 680003) (lf 1777849) (lf 11543150636)) (node (lf 94569074278532) (lf 101553901283135817486237712) (lf 3408153) (lf 647240))) (node (node (lf 73735) (lf 132503030849705) (lf 59930162520101) (lf 3539301)) (node (lf 46730922074117) (lf 8389140509) (lf 69826572574767) (lf 85772107743256)) (node (lf 14966841503) (lf 12027736546106338197510) (lf 14093884496544902529086) (lf 548916)) (node (lf 89464347826474012186542088) (lf 12544200349672429617172) (lf 3506473) (lf 16107044943))) (node (node (lf 84122371432581) (lf 3557187603) (lf 131407277777063) (lf 3539313)) (node (lf 1237139) (lf 140200686117051) (lf 13577312605488510992432) (lf 139648178307096)) (node (lf 106113677910169) (lf 1679437) (lf 17248821441) (lf 12482936890)) (node (lf 129205167038635) (lf 15101272217) (lf 3375425) (lf 139653010145376))) (node (node (lf 1302673) (lf 1515577) (lf 62129453998121) (lf 3441023)) (node (lf 7969822190145161576596) (lf 4362543153) (lf 974947) (lf 94569274638376)) (node (lf 93469629776035) (lf 778319) (lf 3522821) (lf 131954281152576)) (node (lf 4228259887) (lf 68725718556701) (lf 3539273) (lf 4228259887)))) (node (node (node (lf 4630585349) (lf 62126769446957) (lf 12986944728738600517664) (lf 3375457)) (node (lf 1204243) (lf 12550750362) (lf 68727060930637) (lf 1106004)) (node (lf 4228128799) (lf 46734412161093) (lf 8523849851) (lf 11543314476)) (node (lf 11342766243) (lf 132506252353681) (lf 3522841) (lf 819272))) (node (node (lf 1122439) (lf 132503030833321) (lf 59930162274341) (lf 3457383)) (node (lf 86321931657363) (lf 8388976669) (lf 110620845065368920025317422) (lf 102264782405656)) (node (lf 53330676293663) (lf 99135754527527676485877828) (lf 115457101795695841518534718) (lf 1695796)) (node (lf 128104447402149) (lf 14966907031) (lf 3244337) (lf 17046683727))) (node (node (lf 684626317392527492) (lf 31339638464533) (lf 130857454854310) (lf 3187075)) (node (lf 31338296188949) (lf 140200686117039) (lf 141303419363565) (lf 102265050841116)) (node (lf 106113677893785) (lf 6241755205) (lf 3187075) (lf 131953878499386)) (node (lf 97318390292621) (lf 104576584825608357357961242) (lf 3506497) (lf 17046683748))) (node (node (lf 1187857) (lf 35737953443865) (lf 15638257833) (lf 10200743943)) (node (lf 10404224882845128286226) (lf 141300197744817) (lf 1007699) (lf 11274838056)) (node (lf 55528894275619) (lf 1827023) (lf 3326217) (lf 1597524)) (node (lf 7449468967) (lf 123160135155916) (lf 3260747) (lf 7449468967))))) (node (node (node (node (lf 1106053) (lf 11745452199) (lf 17114603743) (lf 3244369)) (node (lf 5436219409) (lf 1515689) (lf 16040960235) (lf 11275395112)) (node (lf 981886983952621714) (lf 1153027620231119024) (lf 13651140118577370775602) (lf 11274977320)) (node (lf 55528894341157) (lf 62128917192781) (lf 3293455) (lf 15436636262))) (node (node (lf 11074084997) (lf 62126769446929) (lf 8302034753247350751392) (lf 3514795)) (node (lf 1220629) (lf 8389091381) (lf 132507057873069) (lf 15436144742)) (node (lf 10805829783) (lf 55531042021381) (lf 8523833403) (lf 11543543852)) (node (lf 15503581351) (lf 51133264076869) (lf 3211559) (lf 688207))) (node (node (lf 22541666164741) (lf 132504104607913) (lf 13134568226422339960868) (lf 3211631)) (node (lf 1237015) (lf 69823216705583) (lf 8855513644349823500462) (lf 13892780056)) (node (lf 53330676293657) (lf 1794253) (lf 1153061708313116862) (lf 16107044916)) (node (lf 8560081976655523119240) (lf 1777753) (lf 3424565) (lf 16107044948))) (node (node (lf 112711552868493) (lf 12819161239) (lf 57731273498697) (lf 3441021)) (node (lf 84628054144109948558278664) (lf 17114325167) (lf 9445818464107210014928) (lf 10469670940)) (node (lf 106113677861009) (lf 14832738501) (lf 3285391) (lf 12885491776)) (node (lf 1062946280693907620) (lf 53332555817045) (lf 3227975) (lf 139654083887216)))) (node (node (node (lf 1204359) (lf 16040452263) (lf 17114587295) (lf 3424597)) (node (lf 10805715081) (lf 12953526425) (lf 1941613) (lf 1105972)) (node (lf 121506840682651) (lf 1153027619828400288) (lf 2105529) (lf 131952670539816)) (node (lf 95119098552483) (lf 62127843385361) (lf 3277079) (lf 1597564))) (node (node (lf 13221798021) (lf 106114751783085) (lf 6913040483) (lf 3424613)) (node (lf 29139004497941) (lf 4362510365) (lf 1957999) (lf 1106044)) (node (lf 14966579355) (lf 13222035588) (lf 69826975227967) (lf 139649520484396)) (node (lf 57727112241189) (lf 12544200349672429731860) (lf 3408169) (lf 1695844))) (node (node (lf 40134926082057) (lf 8855301943827497287824) (lf 108203214755541699262988326) (lf 3441009)) (node (lf 10268893331) (lf 12953575611) (lf 1974385) (lf 126454038577176)) (node (lf 88521357631641) (lf 1925315) (lf 141304358904001) (lf 13087752250)) (node (lf 10994520702001000833058) (lf 53332287234073) (lf 3211583) (lf 126458870415456))) (node (node (lf 385041) (lf 12349390998) (lf 62129454227529) (lf 3359103)) (node (lf 84628054252200188107194376) (lf 4362592313) (lf 9445818464106941382832) (lf 131951865233436)) (node (lf 2617548835) (lf 8707854109071898083468) (lf 3449251) (lf 123158187999296)) (node (lf 1062946280693858444) (lf 68725987057749) (lf 3424585) (lf 1062946280693858444)))) (node (node (node (lf 1597603) (lf 35737416622121) (lf 53332690051105) (lf 3359067)) (node (lf 14027071633) (lf 12752216234) (lf 68727060930661) (lf 1597447)) (node (lf 990879889489084556) (lf 811075) (lf 17248887001) (lf 102266124582956)) (node (lf 1368103) (lf 132506252353741) (lf 3424537) (lf 1695816))) (node (node (lf 188423) (lf 132504104607919) (lf 55531981545509) (lf 3359079)) (node (lf 46732801155093) (lf 3557138461) (lf 69826438324327) (lf 92369177608216)) (node (lf 1318945) (lf 1035941177349128326) (lf 14093884496544902398014) (lf 1597492)) (node (lf 89464347826477860678582280) (lf 14967054535) (lf 3522857) (lf 16107823216))) (node (node (lf 92918464454789) (lf 3557187621) (lf 128108608413863) (lf 3359091)) (node (lf 1302679) (lf 12953575599) (lf 13577312605488510795824) (lf 92369446043676)) (node (lf 123705863954585) (lf 5436448837) (lf 141303419248833) (lf 123157785346106)) (node (lf 1053937981860438178) (lf 1794139) (lf 3408193) (lf 15435874404))) (node (node (lf 1433745) (lf 35737953542185) (lf 13282160193960349040712) (lf 3473791)) (node (lf 7969822186296669536392) (lf 4362477601) (lf 974931) (lf 11274715176)) (node (lf 1351717) (lf 909391) (lf 3547567) (lf 12885917760)) (node (lf 7449485359) (lf 105181121531399715726917660) (lf 3162443) (lf 7449485359)))) (node (node (node (lf 4630814725) (lf 62125695672337) (lf 12986944728738332016672) (lf 3408225)) (node (lf 3422740499) (lf 4362559541) (lf 68727060930605) (lf 15033491552)) (node (lf 6375612447) (lf 55530505183301) (lf 8389615707) (lf 11543371820)) (node (lf 127004935774371) (lf 1008921229322190992) (lf 3195163) (lf 15435874376))) (node (node (lf 1237127) (lf 106114751766673) (lf 13134568226422340206660) (lf 3506535)) (node (lf 86321931657349) (lf 1564735) (lf 140203907735787) (lf 105563317338136)) (node (lf 53328528777241) (lf 99135754527523827993837576) (lf 141304358887615) (lf 688180)) (node (lf 97318121824393) (lf 14899937478) (lf 3309873) (lf 17047347326))) (node (node (lf 756683911430455428) (lf 11363446580124630417428) (lf 127558852591782) (lf 3219847)) (node (lf 31337759285257) (lf 140200686117023) (lf 132507192107217) (lf 105563585773596)) (node (lf 123705863938201) (lf 7315497029) (lf 3195139) (lf 12483264570)) (node (lf 130304007577771) (lf 14967087323) (lf 3522881) (lf 131956831289446))) (node (node (lf 3288473609) (lf 12953526441) (lf 16175145129) (lf 10201653272)) (node (lf 102815008792731) (lf 141300197744801) (lf 1007667) (lf 13087604776)) (node (lf 29140078370853) (lf 1958095) (lf 3162383) (lf 15033983072)) (node (lf 7449600047) (lf 1826911) (lf 3293515) (lf 7449600047))))) (node (node (node (node (lf 1204357) (lf 12819226795) (lf 15101321375) (lf 3342673)) (node (lf 9731940489) (lf 1515673) (lf 15906726059) (lf 11543085063)) (node (lf 1286173) (lf 1153027620231119008) (lf 8523800679) (lf 123156577386536)) (node (lf 55528894275589) (lf 53331750395921) (lf 3326223) (lf 16107044931))) (node (node (lf 11074117765) (lf 91880723694654925561987088) (lf 9445746397716005191840) (lf 3539297)) (node (lf 29138736029715) (lf 8389091373) (lf 132507057627309) (lf 16107044871)) (node (lf 12819112095) (lf 97926090784102505085681668) (lf 8389501021) (lf 126455380754476)) (node (lf 8486285992611741450374) (lf 51133264076821) (lf 3309863) (lf 1695828))) (node (node (lf 40133852209157) (lf 132503030800529) (lf 1892455) (lf 3285391)) (node (lf 17044108140563) (lf 69823216705567) (lf 9372026984762365821102) (lf 10201235480)) (node (lf 53330676293649) (lf 1925325) (lf 17249067249) (lf 1015860)) (node (lf 8560118005452542083208) (lf 53332287332425) (lf 3473717) (lf 1015892))) (node (node (lf 95118293049477) (lf 104465954029718) (lf 57731273498665) (lf 3473789)) (node (lf 84628054252200188107210772) (lf 17114325151) (lf 9445818464107210014896) (lf 123155772080156)) (node (lf 123705863905425) (lf 15906480325) (lf 3293443) (lf 12885549120)) (node (lf 8707655931444491223180) (lf 68725987057755) (lf 3342663) (lf 17046683772)))) (node (node (node (lf 1335431) (lf 16040583343) (lf 9371954918371161129118) (lf 3473749)) (node (lf 11879456905) (lf 12416524441) (lf 62129722712165) (lf 12483354682)) (node (lf 86322065875085) (lf 565315) (lf 1908953) (lf 11275305000)) (node (lf 95119098552453) (lf 62128917192721) (lf 3326231) (lf 17046683715))) (node (node (lf 7231862348606289805445) (lf 132503030849709) (lf 7181475939) (lf 3457381)) (node (lf 46731190542357) (lf 8389140533) (lf 69826572574827) (lf 17046683655)) (node (lf 12819095703) (lf 1630279) (lf 69826438225983) (lf 12482723892)) (node (lf 89462576903014139050622984) (lf 12544182333624451366932) (lf 3424553) (lf 15435874383))) (node (node (lf 79791760533807327459983364) (lf 3959857203) (lf 108203214782563847118569510) (lf 3457393)) (node (lf 10671562903) (lf 106115691405487) (lf 62129856716849) (lf 131951596797976)) (node (lf 106113677910173) (lf 1925339) (lf 17248952545) (lf 12482838586)) (node (lf 102816082665643) (lf 1843417) (lf 3277119) (lf 131956428636256))) (node (node (lf 385055) (lf 104465954029718) (lf 62129454227497) (lf 3383707)) (node (lf 88520954929289) (lf 4362592305) (lf 9445818463007429755056) (lf 10469998620)) (node (lf 11208532131) (lf 663631) (lf 3482023) (lf 12885721152)) (node (lf 1433647) (lf 53332555767837) (lf 3457353) (lf 1433647)))) (node (node (node (lf 873787397950718084) (lf 62125695688745) (lf 53332689952801) (lf 3277149)) (node (lf 14027202705) (lf 12752216218) (lf 62129722662989) (lf 1105992)) (node (lf 990878240020267148) (lf 1614019) (lf 15638143161) (lf 105564659515436)) (node (lf 56628003282983) (lf 123709085556881) (lf 3473689) (lf 688200))) (node (node (lf 319495) (lf 106114751766697) (lf 59930430971941) (lf 3408231)) (node (lf 46732801187861) (lf 8389042221) (lf 69826438324271) (lf 94568200896536)) (node (lf 35736342749209) (lf 44535120437257) (lf 14093884496544365527102) (lf 589876)) (node (lf 89464347826477860678565896) (lf 14967054487) (lf 3195179) (lf 1015887))) (node (node (lf 92919001325701) (lf 3825639461) (lf 131407143297191) (lf 3252619)) (node (lf 1253401) (lf 12953575583) (lf 13577312605488242360368) (lf 94568469331996)) (node (lf 123708011454623) (lf 6241787981) (lf 1157564758318907584) (lf 12483067962)) (node (lf 1053944579064422562) (lf 6376104027) (lf 3440961) (lf 16107044964))) (node (node (lf 1433759) (lf 35737953542169) (lf 16175145191) (lf 3506559)) (node (lf 7969822190145161576584) (lf 35737953509409) (lf 974899) (lf 102265856147496)) (node (lf 29139809902627) (lf 1712335) (lf 3211529) (lf 139650862661696)) (node (lf 4228243499) (lf 123709890977949) (lf 3195211) (lf 4228243499)))) (node (node (node (lf 78582687194285503361908741) (lf 35737416572945) (lf 12986944727638820388896) (lf 3440993)) (node (lf 10403094675) (lf 8389140539) (lf 68726792429645) (lf 819207)) (node (lf 4228112407) (lf 55531042054213) (lf 8389615675) (lf 13892943916)) (node (lf 11745435815) (lf 6107603027) (lf 3178785) (lf 16107044936))) (node (node (lf 1368199) (lf 132504104607917) (lf 13134568226422340206628) (lf 3211625)) (node (lf 85772108734610) (lf 69823350956091) (lf 140203907735783) (lf 13087473688)) (node (lf 53330676293661) (lf 99135754527527676485861384) (lf 140754603065566) (lf 15033172020)) (node (lf 128104984289447) (lf 14899937430) (lf 3326257) (lf 15033172052))) (node (node (lf 756688309476966532) (lf 12819308711) (lf 1071984270166769830) (lf 3375485)) (node (lf 31338296188937) (lf 12819325103) (lf 132507192074417) (lf 13087506460)) (node (lf 106113677893777) (lf 7315496973) (lf 3227907) (lf 139650460008506)) (node (lf 130303739125925) (lf 14832853147) (lf 3547567) (lf 15436054630))) (node (node (lf 5435957257) (lf 12953526425) (lf 131957033582760) (lf 10469212167)) (node (lf 102814874558611) (lf 106115288670369) (lf 811091) (lf 11274879016)) (node (lf 29139809902597) (lf 1712209) (lf 3211535) (lf 819267)) (node (lf 11879702695) (lf 69825498701915) (lf 3342667) (lf 11879702695))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeaa1a6c34d002d 0x1d3c3ab8753063e 0x11e40d081c88fd3 0x5840a8807888f3) (w 0x1fae14981e882c3 0x1fb62be865b0b71 0x17123f7c6630b85 0x195c2fc456d8ada)) (q (w 0x171600183410abe 0x17543f8c6630c15 0x17762ba85dc8fe7 0x171c3fac6510c5d) (w 0x15842af47f7887e 0x19742bf455f8006 0x158600180710aba 0x9b23fcc6590bad))) (q (q (w 0x19bc31a47fb81a6 0x19823fec6290c6b 0x15c430847ff8cc6 0x20061e785188c23) (w 0xeb2401c3d10a31 0x5ac03c47f38fe6 0x15ac2c3480582ae 0x201e2f3858780e2)) (q (w 0x1412404c06303d9 0x59c03c45058caa 0x195630885c882cf 0x172a405c6630b25) (w 0x19bc33645cb8aea 0x203606883c08cdb 0x192231cc6590c71 0x1ffc325480f8cda)))) (q (q (q (w 0x204e331861c9023 0x189431146618cc2 0x150a40ac5db0c47 0x19742fb48178262) (w 0x206603883410afe 0x14c440dc66d0c35 0x1be42a8870c903b 0x1d343478016903f)) (q (w 0x18b632c862c8e9b 0x16da3bdc77b002d 0x1fbc2ea45b78cba 0x1c5c12287289043) (w 0x8dc11d87729047 0x204c30548239046 0x19742ce4813883e 0x7240b781928b3b))) (q (q (w 0x198c31541938396 0x1e2331c64b0c57 0x15bc2e348258462 0x8c40cf81c8904f) (w 0x20ae09380789053 0x67c416c2d504dd 0x18bc328860e905f 0xb4616880789063)) (q (w 0x972419c2d90a81 0x194433348358b96 0x20e611d81ca906f 0x1caa41dc48d09d1) (w 0x1b4241ec2ab055e 0x19541d7483f855e 0x210e166826a9083 0x72a422c3ed083d))))) (q (q (q (q (w 0x1e2423c1c902de 0x197a16ec2db05ba 0x8ac03c48498cda 0xb4616782d09097) (w 0xd042b5c56b0bfd 0xb84135484d8b1e 0x21460e8829a909f 0xa52429c4050a85)) (q (w 0x17dc1a0485585be 0x216625884d090af 0xa5a42ac1cf10a9 0x1e442dc0fd05c2) (w 0x1964306485d90aa 0x72242fc6650c1b 0x1db2430c20d0406 0x2172431c15b02ba))) (q (q (w 0x13f429a486580c6 0x13c429b486789ee 0x21c02d45378a72 0x70c0e282830042) (w 0x4b41f0840e8043 0x7161c784d8825b 0xd021f0c42d087d 0x1e229cc55b0bea)) (q (w 0x1e2101c0930406 0x11722adc249046a 0x8cc03c45f58342 0x21a606780788467) (w 0x1e2201c4030779 0x173a435c1290126 0xb2c2e7c5830c8e 0xa2418542cb80e2)))) (q (q (q (w 0xa5a436c1650486 0x10242ad486f859a 0x34413644098616 0x5560aa816690e3) (w 0x16620b3c7f90b29 0x4ac08247f98c4a 0x8140b881d690e7 0x21de03481ec90eb)) (q (w 0x15961a085650bf5 0x7022fdc19b04d1 0x2d41d740ef81de 0x344141826a90f3) (w 0x21f602680ec90f7 0x4f443e487f8796 0x220615e826890fb 0x220e1e3831f0765))) (q (q (w 0x221622084ff075d 0x21ca443c3ef1105 0x51407348738142 0x11b422248898792) (w 0x10b421e488b863e 0x223e31585ac911b 0x202c3054891888a 0x16c432885969127)) (q (w 0x17e62fc8340912b 0x16ca44bc389083d 0x6542cc81b50ae2 0x166640a841e8ae3) (w 0x16ba40ac0af10f9 0x68413445af8cb2 0x180432d857c90fb 0x15bc2d8489980e2)))))) (q (q (q (q (q (w 0x226e21684488adf 0x1dda2bfc57f00e1 0x15d42cd489d84ee 0x165632c85948aeb) (w 0x14a42cdc8370c5d 0x20de2cd843c8c5f 0x89c3f6c7ed00e1 0x8f41168078913f)) (q (w 0x228e0ca81b49143 0xeb22d8c8270b61 0x182c413c25d0a06 0xc7c44645c38b86) (w 0x22360ca826c8c17 0xeb2452c4fb0759 0x20c421e48a787da 0x10c0ba81c09153))) (q (q (w 0x9ac105882a9157 0x202c2e1482b84da 0xf2405a83ed01da 0x17fe2ff83408b87) (w 0x1462405c2af0eed 0x18d42d548ad8aae 0x22be11b83048b57 0x1162417c27d105d)) (q (w 0x195c2bc48b1897e 0x22ce09a841e8af3 0x68422d853d04d1 0x196c2ac8002916b) (w 0x22de0ac81188ab3 0x22da45cc85d10ca 0x146c29a48b780c6 0x22f633285289177)))) (q (q (q (w 0x6340ce81d102e5 0x6340e881e2833b 0x23061a783fa917f 0x230e250849d0fad) (w 0x23161be837709d9 0xb9e17282e700f1 0xef2463c2431049 0x5f438448c9880a)) (q (w 0xb5403c48cb830a 0x67c13448cd85ae 0x234606880f2919f 0x117e1be837908bd) (w 0xe8e27f83a30881 0x6c2469c4fb0a51 0xc2246ac25d0b62 0x18c08848d785a6))) (q (q (w 0x236e1ef829691b3 0x1c9246ec36907f5 0x191c2c148df8302 0x173e2e780708b07) (w 0x78a2d1c65d0b45 0x196c2cf48e1890e 0x1c40a4859f8afa 0x167e2cf80708293)) (q (w 0x13aa1d1c3a30755 0x14cc29484ad091a 0xae415286da91c7 0x239e0c087d691cb) (w 0x23a635a81810d95 0x99a475c1d30529 0x1e4133c03d007e 0xda41b581e891db))))) (q (q (q (q (w 0x9a40cf880486d7 0x23c606a826a91df 0x78a479c3fd0779 0x197432248f58526) (w 0x12ee1a084bb0bee 0x1e22fbc1d10529 0x1412117c241045e 0x15ac2d445058cde)) (q (w 0x1540e0456b8682 0x15762ae80028b53 0x88c2e7c5cf0591 0x85c29884d30242) (w 0x1c2090c53309a6 0x19162c685838b06 0x112a213c405084d 0x23e625888f7885a))) (q (q (w 0x17a096c37b0259 0xc6419a405f8076 0x132e1be84ca866b 0x131a264c37d0991) (w 0xdf426144c786fa 0xcb618b832c8987 0x103a18bc3170655 0xdf4262432b86f6)) (q (w 0x69e01f81a6881f 0x16a1cec3770739 0xec02e405b8076 0x13161bd886a80bb) (w 0x322101c37d0405 0xdbc1c840c9806a 0xcc601c83308723 0x13a199c0390665)))) (q (q (q (w 0xcc028404f8066 0xc9e187832680a3 0xe4a194c30f0651 0xdc0cc439386de) (w 0x20a613e88288333 0x12ea40ac3c71029 0x136c26344bb86ea 0xa26dc53d090a)) (q (w 0x158c00145698ad2 0xe2b380028ac7 0x1c200fc573003d 0x15f403845678b02) (w 0x1c62c280708ae7 0xf6a1a0c5fd0681 0x190424143db8c2a 0xf6e33783da8907))) (q (q (w 0x17ba241c66f0905 0x194431d457d8ca2 0x1616328864e8b03 0x17b22f7c6250be1) (w 0x177c2da45ed8cb2 0x7e2ef801e8b6b 0x15722b9c65b0ae5 0x197442b455d8cba)) (q (w 0x179632b85e48bbf 0x158a2c5c6570b15 0x186400145638c8e 0x1c630c80708007) (w 0x15ea1a0c6190681 0x17442c7457b8ba2 0x16fe2e885be8b1f 0x5a2b4c5d10ad1))))))) (q (q (q (q (q (q (w 0x1a5400b43198632 0x17c637e80168ba3 0x5a2fec791002d 0x1b7c00b46158f02) (w 0x18963c280168c33 0x5a31dc735002d 0x1afc00b46418ec6 0x193e3c680168c8f)) (q (w 0x5a328c77d002d 0x4c1a840178f12 0x2e00583508027 0xcc200ac01506a1) (w 0xc4419943318622 0xcc61b883308623 0xcd2188c3710621 0x83c26d433386f2))) (q (q (w 0xc660208318866b 0x17c21a8c0310ba1 0x1ac42fe44db8d0a 0x17c635086148ba3) (w 0x18922fec6810c31 0x1a6c3bd46158d4a 0x1896346863a8c33 0x191a31dc6930c81)) (q (w 0x1ab432746418cfa 0x193e34e86508c8f 0x18ea00bc6a9002d 0x1da40e881d30026) (w 0x19463b481d30016 0x129400a800b0321 0x6220c8c1e903c6 0x157c2d085f9093e)))) (q (q (q (w 0x4c30c41898ab2 0x1b540c086e88b43 0x1e407e82988caf 0x1254386465985a2) (w 0x8f432c465b8e12 0x15404c465d845a 0x1a0617182948cdf 0x1a1607e82e10531)) (q (w 0x1a5612882530abd 0x4a34ec10110dd 0x33c13546bf91d6 0xb3413f83031142) (w 0x8e411588ec8dbf 0x86424888188dfb 0x1d8e03181e28e6b 0x158638086fb0ac1))) (q (q (w 0x1dee1b888070621 0x1682125c0970495 0x4c2fe45a1802a 0x4c3a645fd802a) (w 0xea420f474d802a 0x11cc1c4887f067e 0x1df60a283c9009a 0x165a3c0c3851031)) (q (w 0x2c31247858afa 0xeb23c4c0150026 0x11cc0db478d8742 0x50c0764791809a) (w 0x100440c48078092 0x2c3a6485787fe 0x11c418f88848e9b 0x21fe0ca81b290d7))))) (q (q (q (q (w 0x14ca476c5ed0c99 0x215a47dc5070962 0x17fa47ec38b0702 0x110247fc3e507d6) (w 0x2e42e24901863e 0x98c1e040ab8156 0x9ec3be40b988ba 0x188c2eb85ed0b2a)) (q (w 0x149447d42638bb6 0x240e10581a68efb 0x1d92482c04d0ec9 0x198c2694907863e) (w 0x51413182f89213 0x1e22131c27b0442 0x1fc444147898e76 0x18ac2f5490b8b26))) (q (q (w 0xfbc4858814921b 0x14e43004815815e 0x119c21f490b8726 0xb0c2b3490f885a) (w 0x100406449118582 0xd401980e89227 0x5f60be88de806b 0x1df22fec00b0bf9)) (q (w 0xee413648df857a 0xc1c16b88a0922b 0x39a48bc281061a 0x140c43c49198272) (w 0x18c42e5861104ba 0x168248dc4410c66 0x203c26945a18016 0x16ce31185b2923b)))) (q (q (q (w 0x134a163c2c70a69 0x14da48fc4af091e 0xeb220bc4d7082e 0x10fa490c39f07ca) (w 0x14da491c48f085e 0x14c2492c41d099e 0x1f42493c4b10a0e 0x125c2fc4929879e)) (q (w 0xb1425985329257 0x100416342c58a4a 0xdcc29842c78a4a 0x47429a492d86ea) (w 0xd6c194411d8236 0x15741d083ad075e 0x24be2b9857f0bc2 0xe7c1f283ff07b5))) (q (q (w 0xe7c1eb83ac87b7 0xc4c18783ae87af 0x159430b83f49263 0xeb41ad83ae87eb) (w 0xe141f5841886b7 0x185e1ae83b28acb 0x24ce1c986230839 0x24d61ab83550765)) (q (w 0x24de1b7837509ad 0x6d249cc3e50835 0xfd200cc1b10032 0xf5e1eb83ad06b6) (w 0xfd6024814101d9 0x223249dc179087d 0x24f60d9888d818a 0x191a2d0c7a70b41)))))) (q (q (q (q (q (w 0x1ee400a800b0026 0x134c256848a927f 0x226644c83909283 0xe844a1c0a9075d) (w 0x123c21d85ff0ad2 0x5b40da4945892e 0x60c0db416d836e 0x24c440c4947808a)) (q (w 0x10c449d4949806a 0xe4630083909277 0x252e1b783730831 0x25361f8849b0a51) (w 0x22824a7c2d904d5 0x14ca4a8c30311e2 0x12dc2994953895e 0x25561cf83aa896f))) (q (q (w 0xd0625183410c85 0x128e14f82a50e61 0x1fc419281831109 0x10c42af46438c56) (w 0x65413449578bf2 0x7ec0fa81b092b3 0x257611e880892b7 0x257e332860d0765)) (q (w 0xc1a4b0c3c9114d 0xc1a4b1c281119a 0x259614082d90a96 0x14a419f85ed0cc9) (w 0x21124b3c3ed0712 0x25a61e4838f0286 0x14a24b5c57d0c1d 0x257e1e483ed12be)))) (q (q (q (w 0x109a40ec81d0831 0xeaa213c549079e 0xc7c238843d09fe 0x25be44980e892db) (w 0x20624b8c28104d5 0xf1c1d989210636 0x14c440784d08637 0x9ac0d2886892e7)) (q (w 0x21a613f88cd04d2 0x1e824bac2790e8d 0x20563ec87d1102a 0x204e1c488131105) (w 0x11f43f189778f42 0x2bc3ec88150e1e 0x1f441f7813d0792 0xf240578976902b))) (q (q (w 0x1f444bbc3ef027a 0x25d438749798fb2 0x20544bc87e308fa 0x246e0c0891a902b) (w 0xf2c05789750e8e 0x1e843ec842d063e 0x11dc23e87df0e1e 0x654440497988c2)) (q (w 0x25f6223847e92f7 0x140427f884104b9 0x210613c81811236 0x1e841e5831f0e8e) (w 0x246e3ec80af08c2 0x25fe25888c90fcd 0xef2464c3cf1191 0x23bc1854981879e))))) (q (q (q (q (w 0x14ec292875c91df 0x65413482bd059a 0x141c31b86710896 0x5ec0c389448a77) (w 0xecc442843d07b2 0x14ec3f8862b075e 0xa143a382ad0eea 0x23243f3898107fa)) (q (w 0x10b418f83cf12fe 0x1f7c19987d90796 0x246c387847b0f42 0x2bc40a89790fc6) (w 0x1ab43db878b0d56 0x91c11943d988c2 0x14ee07f82968467 0x205629d85f70c8d))) (q (q (w 0x150248dc18704b9 0x1d2a105c20b041a 0xa743a344a38946 0x17662c285d892f3) (w 0x25fe157829f0e5d 0x260e13d82210f21 0x210209ec13d01cd 0x222c3a74841816a)) (q (w 0x57c121830c930b 0x53c4128304930f 0xa2c4c38963119a 0x2fc00380c2904b) (w 0x30e3f883ac817f 0x258e1c4847309ad 0x2aa4c4c3fd0a7d 0x243a055c3e507d6)))) (q (q (q (w 0x18d4224490f8302 0x110e27f84429317 0xcca3c0c38f0f01 0x148c298498d8d1e) (w 0x10c10981c0931f 0xcfc26b81751323 0x18ac2f785850882 0x264e33886770cea)) (q (w 0x215c3bd831d0675 0x265e2918818932b 0xc7442c86630879 0x26661c4842d092e) (w 0x23ec29b852110ad 0x24ec0e6499b8962 0x24ae247892a839b 0x2676160821905f1))) (q (q (w 0xcec22486350bd1 0x265e29089968bd3 0x13524cfc3b908b9 0x14ca26ac2f90bb2) (w 0x133e26787810a42 0x176647d84f90891 0xcca4d0c3890839 0x228418249a38342)) (q (w 0xb642a5814f134b 0x7b24b2c28112ca 0x132a010c23b0042 0x7940cf81a10912) (w 0x8611d802109d2 0x256615e89590369 0x226a47cc46311f1 0x226e23185070962)))))))) (q (q (q (q (q (q (q (w 0x198629486610831 0x182c42286230c61 0x1d3a4d3c4950712 0x30c30e49a98c16) (w 0x257c06e89668187 0x259e24a831f08da 0x12bc06d81390635 0x13444b4841f0966)) (q (w 0x19a430685850c46 0x146c29486650cce 0xcfa4d5c38907da 0x83c174496b92d6) (w 0x121c0eb453d8a7a 0x63c03381ed03c6 0xe24234885883af 0x12cc2578818935b))) (q (q (w 0x1d7c2a5874a935f 0x1d74294851b12fe 0xb0416188189363 0x26d64bf875c9367) (w 0x1b6c35d815b11a1 0x234605280b7016a 0x1d5446888830e9d 0xfb44d886650c1a)) (q (w 0x154c3ad8755092a 0x1d5c4da874b0aa2 0x143428587530e5e 0x263447948d18eba) (w 0x1d7428d84b10a62 0x263633687590a0e 0x203435d83cb1081 0x1a3c3a78333063e)))) (q (q (q (w 0x1464230847d0dee 0x26a24d8c8d10eae 0x1d6c24a898d0c52 0x11843ae87591362) (w 0x263646887570a32 0x1d544d4c163122d 0x239415b83ed0e2a 0x261431686650a52)) (q (w 0x1d6c37b84950302 0x146c4c6847708f6 0x14643ae87510d1e 0x26163a588d10eae) (w 0x1d3c1858135134d 0xf243ad847f037e 0x114c35d87591362 0x9ac134875501a2))) (q (q (w 0x1d7c16c883310a6 0x11843ae874b130a 0x25fc46887570a32 0x25fc3a541bf8eba) (w 0x6fe0df875d0502 0x26162a183b704d5 0x1084204498d85b2 0x2102204c2d90a86)) (q (w 0x57c4664421863e 0xa0411f8917060a 0x239415b874b0e2a 0x1d743a8868f12fe) (w 0x13e4294468f91a2 0x18343fa8665087a 0x12541f687e90c1e 0x17d238ac31f08da))))) (q (q (q (q (w 0x13ec4af474b88f6 0x1aec3aa80b50e2a 0xf1418f83d1079e 0x1a3c3ad8495037e) (w 0x6fe3ab874f0eba 0x57c0a788cd1349 0x1aee092826a8d1f 0x20ca0dfc1bf0ea5)) (q (w 0x6041f044df89be 0x114c13443e1892a 0x1cba38ac2d91066 0x204442c41bf837e) (w 0xcea3a7c51b0a52 0x12c448e475b921a 0x23b419f47e991f6 0x2cc2ae48d189b2))) (q (q (w 0x18ac21e48ed8152 0x247429949a58ce2 0x124c0bc85c4923b 0x14d440d841a9363) (w 0xf241f6841a9037 0x20124dbc145136b 0x154c28c480585b6 0x126c39a49b98516)) (q (w 0x58c1864735844a 0x9402d49bb8aa6 0x26fe23187e8937b 0x150a4dec9bd0385) (w 0x152c16e8307098a 0x131612182310516 0x7224e0c47b0665 0x1aec10149c38426)))) (q (q (q (w 0x1aee16c8307060a 0x1f603e807f09b1 0x21da4e2c14f00f1 0x57c4e249c78476) (w 0x11160c08444938b 0x112a4e4c17b0abd 0xc9a4e5c1f503e2 0x255a193c5590bc2)) (q (w 0xe7c1d74957885e 0x10f24a2c43b128a 0x9724e6c3af09fe 0x273e0c08253014e) (w 0x15344e8c2d90609 0x274e45285288a9b 0x275602683cd01d9 0x116a2fec6e30bf9))) (q (q (w 0x1dd2371c1a108f6 0x1cfa4ebc2b9055a 0x1bba4ecc7d1054a 0x1d1a4edc6d9054a) (w 0x27764ed82a30552 0x122414d80a10205 0x146c4af40a1869e 0x1d1c250831f015e)) (q (w 0x1d0439e86b90e6e 0x275c39f87490e26 0x1b7415586d693bf 0x131c2a789df0db2) (w 0x34c18c40a18142 0x6740e181c9004a 0x6fc16680a10472 0x245428c88b513ba)))))) (q (q (q (q (q (w 0x104136812f00f2 0x9a422d820f08be 0x28623d81a10bea 0x23e0e1808f038d) (w 0x68413680d10141 0xf2c23884208143 0x9d413c86bc838f 0x1be413b86b48843)) (q (w 0x8c07b44218842 0x17407b45f581e6 0x277e0d1826c80bb 0x27560a2827b13a9) (w 0xc4e189830f0761 0x278621684630895 0x278e258865f0c6a 0x8344f2c4850995))) (q (q (w 0x14fa106c4ef09da 0x18ea4f3c37d06f6 0x1da24f4c62504ee 0x278a4f5c73b04ee) (w 0x1dd24f1c5290a0e 0x1f124f6c74704ee 0x1f3a4f7c76b0aa2 0x1f924f8c76d0aa2)) (q (w 0x1d224f9c54b0aa2 0x9dc3a2489d913a 0x23e24fbc77313eb 0x146c4f149f98a0e) (w 0x96445349e3892a 0x30e061841a84b3 0x229e2168463087d 0x229a4fdc4010a69)))) (q (q (q (w 0x184412c49fd892a 0x261c35949ff8c62 0x67c4e24a018572 0x280e16c82690616) (w 0x1daa502c2cd0609 0xfc0e44a0784ee 0x154400b403b8076 0x8444e240178c76)) (q (w 0x15443b84a098606 0x154c3b94a0b8fba 0x151c3b94a0d8a9e 0xc0a507c9f30eee) (w 0x19944e94a11938a 0x27f4318862d0c22 0x198c21f4a13892a 0x146c24a89be942b))) (q (q (w 0x4fc1f780c2937f 0xb9c40b826a8187 0x91e1238233102f 0x14a250bc1a11229) (w 0x12541f684d31022 0x1d0413b876e9023 0x286e0ca89e09433 0xaf432482690c6a)) (q (w 0x125423189bf09a6 0x21ba50ec5070962 0x284412180790256 0xb341358269033e) (w 0x9b4097853c8257 0x14f60d0845b04d2 0x21be3a182770ee1 0x1c4a503ca070e79))))) (q (q (q (q (w 0x1c5a508c2a5054e 0x288613b8a1f856e 0x1db2511c7f110f1 0x72a512c73f04ee) (w 0x289e11c8055031e 0x28a60e180250391 0x28ae3b282770e6d 0x13ec0a289ff0e61)) (q (w 0x118c4b389a70c16 0x283a4d3c3c9092a 0x21bc51589a713ea 0x27b445a8a071432) (w 0x152c2958273144a 0x9a24d3c5490a8e 0x9b2172c19f05ca 0x27a24fac03d007e))) (q (q (w 0x27fe0068005001e 0x28b613b82b90db9 0x1cc4517c2b30db1 0x14244d34a2d945a) (w 0x28c615786b8934f 0x1b442a58a338d7a 0x13144e849a7934e 0x12b44c489a0946b)) (q (w 0x193426c84d105ee 0xe24318862d0c46 0xc1450082dc85ef 0xb76362867d098a) (w 0xb744c4c2af0d79 0x1b4413989a70d72 0x96e12d888a85bb 0xc324d0c83f0d71)))) (q (q (q (w 0x20162628305100a 0x14fa40bc81700f1 0x22c425f8a01876a 0x18b412d89cc946f) (w 0x96e236831f0c1a 0x109a228c4510a7d 0x27fc36e82e502c2 0x279c16e82730eda)) (q (w 0x1a242624427934e 0x109c15b89d1046e 0xecc1f183ed07e6 0x279c13986310c22) (w 0xb7405a8277134e 0x109c12b888a884f 0xc7c16e83cb092a 0xb8c429873e8a7f))) (q (q (w 0x147c21e81bf05ee 0xbde236849509f2 0xf3c46489c10a31 0x1cc417b89670e7e) (w 0xb741e589a704e6 0x28d429f868d063e 0x279c139853f0d1a 0x1aec41942f7934e)) (q (w 0xbdc34d8a070a3f 0xbde4d382dd04e6 0xbdc34b851f1455 0xbde4d382dd04e6) (w 0x14641a681bb005d 0x23405f83b701a6 0xc2c50183170112 0x1e42078243068e))))))) (q (q (q (q (q (q (w 0x9ac13481310342 0xb6441985430bf6 0x9cc3508a1905ca 0x6ee4d389e705ba) (w 0x1f4437783ef1025 0xc2c4778a03026a 0x9ac09880790486 0xf2c17282d90a86)) (q (w 0x27b43d087c7016a 0x6ec17b87470d5a 0xb744d3827313ce 0x25ac44141bb899a) (w 0xc5e3fe844885ef 0x269c4fb847d1001 0xd360dd82dd04e6 0x146401d89e70811))) (q (q (w 0x1026139847d048a 0x102435487b51009 0xd340dd89a704e6 0x2240f38728869b) (w 0x110418588c302ea 0x90c232842d0c16 0x1f742448485084e 0x684207831f00f2)) (q (w 0x20cc2a187c50262 0xf34172826b04d2 0x1e7c3eb874505b2 0xb743e786a90f6a) (w 0x9cc4d3834d0376 0x150c1db897083cf 0x109e28c840985b2 0x9cc4d381e708fa)))) (q (q (q (w 0x199446983aa83cf 0x10f4318862d0c22 0xd3451283ed078a 0x28ac2328a07063e) (w 0x146451b886f085a 0xb740f38a1908fa 0xeaa29fc273134e 0x18d4308844b09ea)) (q (w 0x65422086290c62 0x2440e581c902ea 0x123427384ef095a 0xc7c232842d0a7e) (w 0x91c503886f07da 0xf1451b82e5102e 0x27ac51589ff144a 0x28641a6847d0a32))) (q (q (w 0x9cc4d382dd03ce 0x6ec16e81e713ee 0x79c0dd87e283cf 0x146420489ec8377) (w 0xb740f381bb08fa 0xc320ddc273134e 0x1d2c466820d012a 0xedc1da897104da)) (q (w 0xec2a888c50a32 0xf0a0f3c47d048a 0x13b2123c26d1346 0x117404884ef13ca) (w 0xb5446682650392 0xb76122803b118a 0x8340cf809500f1 0x3543a5830b04d2))))) (q (q (q (q (w 0x79c12383b905ba 0xec2a888c50a32 0xe720f3c47d048a 0x139c2768363012a) (w 0xdfc459830c812b 0x9cc0dd81e685bb 0xb9628d853083cf 0x83403a89bd10c1)) (q (w 0x83624284dd0996 0x99414d812d0785 0x27a4320434d85d2 0x77c1a6826b01a6) (w 0x211c0e481cb0326 0xa9435c419384e6 0x28b44f6434d8da2 0x46414a81bf069a))) (q (q (w 0xcac1fd824704ca 0xa4255834f090e 0x72c0e48193144e 0x1d403980910116) (w 0x13b404a8363073a 0xec19981e7041a 0xee23e82730376 0xc7c06f80db05ed)) (q (w 0x220c06e833e8117 0x187430f87f10bda 0xfb4232808b083e 0x28944378a07063e) (w 0x22e4f68a2b1432 0xdfc0458a330da1 0xf140f3803b09de 0xf3c23e82730a32)))) (q (q (q (w 0xee23e82730a32 0xec04aca170e95 0xee23e82730a32 0xf0a06dc9eb0d89) (w 0x8cc06a88f10266 0x27fc33e40dd8666 0x9b4097826881bf 0x36c06f80dc825f)) (q (w 0x9cc28c81e7012a 0x171201dc03b08fa 0x262206ec31d0642 0x4ce36886b903ce) (w 0x64e1c58147083d 0x2402106c1a108b5 0x5a123c465085a 0x63c0c6826d01a6))) (q (q (w 0x8342708a210386 0x9cc13b886f0342 0x1c4a00bc47d099a 0x18940c682f78562) (w 0x70c01287310ff6 0x11f413981a108f2 0x13844378507002e 0x34c1e140178a0e)) (q (w 0x5c106886e863b 0x79c23e85330a0e 0x5e099851b0076 0xc8609981e710dd) (w 0x1a44045c8fd0115 0x22a1a6c3cb0ec2 0xd3413b87330d16 0x12d429a83cb0a9e)))))) (q (q (q (q (q (w 0x79c19085070972 0xdd4099851b0076 0x11f400b84ad041a 0x9b422b8332802f) (w 0x6344f480d3063a 0x8ec01084e9031e 0x107c1fe871306fe 0x9dc0a289b70562)) (q (w 0x861f6847d04e6 0x1cc405a88830edd 0x14a424680df0042 0x19dc3f887ff0c46) (w 0x6ec1f680170ce2 0x4cc1e5851b03ce 0xec2a781e7144a 0x4cc0f38a2b0266))) (q (q (w 0x28841768730802f 0x23c40cf8079144e 0x8615e827304d2 0x9ac01080d313d1) (w 0xaf42fd80db01be 0x11f409981e7002e 0x79c0dd889d04e6 0x4cc0f389ed0266)) (q (w 0x5e09981e7140e 0x259a010c0af110d 0x271201dc3cd0a36 0x22e18283070462) (w 0x19d44c985811435 0x272c42b40db885a 0x9644b484d709fe 0x1fc431185810b0a)))) (q (q (q (w 0x19dc33a84910936 0x23ec3a7881d0ce2 0xf3428384b108d2 0x37e1f6851b0712) (w 0x4ce1f682571425 0x14ca0f3c0550395 0xeb425682bd09ea 0x19b4306820d04d2)) (q (w 0x197c332847b0342 0x125409985290f3a 0x1e6c1e480b507da 0x4ce139851b0f2e) (w 0x9660c28499114d 0x4ce39b81330f41 0x4cc37f82790e6d 0xbb64b583aa8267))) (q (q (w 0xc863a0803b0e79 0xd3613c813312ea 0xc863a383210265 0xe2e0cf82df04d1) (w 0xe7646688f100f1 0x1d603a805b1051 0x192c12b862b13f9 0x216212bc49510b2)) (q (w 0xed624c82590cc6 0x70a1dcc03b0fbd 0x67c1188075004a 0x11a412b40759052) (w 0xe243e187c10787 0x143c513839c88af 0x1eb418e83bd0be2 0x1d3c1fe849d0e4a))))) (q (q (q (q (w 0x141c2588469103a 0x115c01d83ed0faa 0x67c1c483cd04e6 0x4cc01f83330336) (w 0x66e190851b0342 0x66c43783c31431 0x68419081330712 0xc760bd89448337)) (q (w 0x221401c8371008e 0xc7c49885e9067e 0x11e216846d016a 0x17bc32488590f8e) (w 0x18f431a87f10c56 0x141c25889e10c6e 0xf0e2368389079a 0x11e60cd81a10fbd))) (q (q (w 0x4cc0ca83c30641 0x66c3ec84790336 0x13e444085328337 0x182431a866d0896) (w 0x12c4283819b04e6 0x1f6223cc13308d2 0x21143ec448792c2 0x14541858135096b)) (q (w 0x14cc1fe82bd077a 0x18e431186730a62 0x13ec27f844b0c7a 0x141c3e080b5090e) (w 0x111c199876f0962 0xe2412b83c289bb 0x354137425788d2 0x90c11888cd00f2)))) (q (q (q (w 0x95c3d6876f09ba 0x9dc1c483cd04e6 0x19cc3be43c388d2 0x278415e81bf0c72) (w 0x1a4c350826f1086 0x13762588507007a 0x1c942f882371451 0x26ac15e849d0bf6)) (q (w 0x1fec3e087d901be 0x1dfc34f87ab0ede 0x9cc26e82570786 0x11e42348277079a) (w 0x95e099819b0642 0x18ac2f6804704b5 0x11e325864d0fe2 0xc7c19f88ab0881))) (q (q (w 0x12743ec425b885a 0x50c2b985b9044e 0x96c3d584b50272 0x216426b821303e2) (w 0x15f43fa85850c3e 0xe241e6860f0c1a 0x4e601b84690962 0x10042e682a50591)) (q (w 0x126c40e81f90bbe 0xfb406f89ab0922 0x12c428382770712 0x24c4490803708d2) (w 0x13ec3ec83cd016a 0x37e05a87ab090e 0x32419f878501c9 0x100420a858f0096))))))))) (q (q (q (q (q (q (q (q (w 0x7c429888ff10ae 0x13ec1d08371091e 0xebc2f4885909ae 0xc7c023888301b6) (w 0x24c406f842d1332 0xf3413980b50272 0x12c428382770712 0x1f1a023c03708d2)) (q (w 0x95c223804708ae 0x66c190834d0266 0x1f0c1dc87d4808f 0x21cc060811281b7) (w 0x131c1a3834f07f6 0xb5416687fb041a 0x90c51480a108f6 0x28422f89c500f2))) (q (q (w 0x35c16a80db08f6 0x4cc20884cd0a56 0x4bc136826913ea 0x11e139819b008e) (w 0x28644f6803b0ed5 0xc8413b8133008e 0x1c1401d870e808f 0x36e24a85288077)) (q (w 0x12bc25981431329 0x161431184d1083e 0x199c33484010bda 0x125429486610cca) (w 0x11b41c483cd0a36 0x11c01d870881bf 0x16a201dc133069a 0xb341344047831e)))) (q (q (q (w 0xdb4086810281cb 0x7640ef82970132 0x184003802d004a 0x5400985d0804b) (w 0x153c28c402d8f7a 0x59c073406188fa 0x4ce0e9829a8207 0x283c09cc47d0a31)) (q (w 0x7c614685188337 0x83623582210361 0xb20b8c171034d 0x1742016c7bd0016) (w 0x464089806701fe 0x89e0208332834f 0x27c212bc7510e99 0xe43bd425b941a))) (q (q (w 0xc8614f89788593 0x128a199c52307b5 0xa14050434d92fe 0xee6232860a8143) (w 0xfd2023c239008d 0x129c4e343c384f6 0x1d613e807487b7 0x20aa1fac279139d)) (q (w 0x1a0c2b0441593ea 0x75e00481d688af 0xf82193c30f064d 0x9f409543e188d6) (w 0x11e61b988568257 0x26ba243c36f0f01 0xc3c06e449d86ea 0x128e27184de81bb))))) (q (q (q (q (w 0xc6a1ebc37307ad 0x24c449743138626 0x48649681208637 0xf5a25ac27d1405) (w 0xdbc26743d79262 0xf4c1478060899f 0x137e142870e89bb 0x71c271c2870da1)) (q (w 0x14643a387c709be 0x137e3d087d908ee 0x14fe25384a5127d 0x137e1e084df044d) (w 0x15863ec81c70f41 0x173638785a98f8e 0x1d1c28c828509c6 0x17c60e387c689c7))) (q (q (w 0x1e8426f80d10da2 0x138c3ec847d0e1e 0x223c44544df8e8e 0x1f640e3874689c7) (w 0x52e2cf814a8c17 0x157a2cfc27f04d5 0x1cf20bbc17f02ee 0x13343e389ef055e)) (q (w 0x18e603181e882ff 0xa5a31ec28710e1 0x73c0f146418202 0x19ce122830c8cc3) (w 0x274a344c7f1104d 0x146234bc7f10ffe 0x19ca34dc28d07a6 0x12407546738516)))) (q (q (q (w 0x7f429846a18286 0x19c0f645318a6a 0x1aee25889088d53 0xa523a6c2cf0531) (w 0x2a43c6474f85a6 0x190e05986428ea3 0x9723bdc0b50759 0xc7605a891b063a)) (q (w 0x23023bec10110a1 0x15243b64781868e 0x22443c8478d8eee 0x1be42108471092a) (w 0x1d9439887750ede 0x1e7a400c7730d7a 0x1e6a402c7d708e2 0x2016402846f08e6))) (q (q (w 0x1c2438684630e15 0x119c23787dc9027 0x1f5423587d6902f 0x1d0a409c813102e) (w 0x64240bc74511f6 0x21920c8c1e9094e 0x5144d0481d801e 0x201423687089053)) (q (w 0x20a417c482b899a 0x1cdc3c886f49053 0x1bd23c8c6b90e8a 0x1c2a422c7450442) (w 0x1c243868711137e 0x214615786f8908f 0x1dba42bc6f50e1e 0x19c4110862b13fa)))))) (q (q (q (q (q (w 0x216628d88fb0fd2 0x21643bb82af0e91 0x1c34473874490b3 0x22fc11c884a90c3) (w 0xabc3a2484b801e 0xe4629c839090e7 0x6c60d8819502e5 0x175c326841705f1)) (q (w 0x14e60e38798882f 0x18f436781c70f3d 0x22160e387649103 0x5bc31e48878d7a) (w 0x1f1c3d081c70da2 0x63438787470fb2 0x7ae40e81d103d6 0x23ca264c6810991))) (q (q (w 0x19b444d8927065e 0x68c0b9488f8c6a 0x16b4315890f0fbe 0x7440c082750362) (w 0x1f643f1874708de 0x212a0d8c7750426 0x7840d8870f0d0a 0x20740f5848d0cba)) (q (w 0x1b420d8c00f03a2 0x1f1c3d081c70c7a 0x5bc45f870f0fb2 0x20740d881e30e8e) (w 0xa0407241b183a2 0x2246342822e83d7 0x1df40d8853f03d2 0x6c640e81d1001e)))) (q (q (q (w 0x22460e8800f1121 0xdb444583e30c5d 0x1cf424a832d0e6e 0x1f144408744913b) (w 0x1d9418f88009157 0xaf42fb48018ed6 0x18f415788009167 0x5d40f48213031a)) (q (w 0x138c3c8480183a2 0x9a413982870e6e 0x22fe109818d02ea 0x54316864d1281) (w 0x2439b889d1116 0x93404b873d092a 0x1d2428d88bf0402 0x125423788010e7a))) (q (q (w 0x197444886811156 0x5d40d881e90426 0x1df40e8881d031a 0x18f435c418d801e) (w 0x222c31985b51306 0x936398873d0e6e 0xabc400c8870ed5 0x12340f5824d0c7a)) (q (w 0x6c40ba818d049b 0x172c3068826910f 0xf24294866b0cca 0x17da448c0b507da) (w 0xabc3b7489d859a 0x22740d888871157 0x22fe0e881a302e6 0x22fc3eb88810f89))))) (q (q (q (q (w 0x6440d8889d10a2 0x1df40e8881d0346 0x93437a4881833a 0x5d40ce87410e8a) (w 0x7440f481a302e6 0x6740c881b11102 0x9363be81d1103a 0x6c4428818d1155)) (q (w 0x5cc0f0889d033a 0x6360e8824d0346 0x1d043a288870de9 0x68c0b9819d031a) (w 0x1a14007824d045e 0x2254074417383a2 0x63602683cb036a 0x16b43f8862b1399))) (q (q (w 0x1341e5831f036a 0x2164157874283c3 0x6043a1424d85d6 0x26fc3a448518faa) (w 0x214642882af0e82 0x5cc4098681049a 0x212c2fb82bd0442 0x20740e8829b01fa)) (q (w 0x1df400a84a5091a 0xbac42b48818362 0x3f44258881110f 0x220640e81d10536) (w 0x129444088730361 0x1dca440c77d002a 0x5425285f7059a 0x2162252c8810efa)))) (q (q (q (w 0x22740b987710d02 0x17dc15e81b103a2 0x22562528881091a 0x19743b781810e61) (w 0x1dba455c17503c6 0x225245fc46f113a 0x220425288bf1156 0x129640e81d1001e)) (q (w 0x2204252889d0df1 0x74414d80fd1096 0x5cc26444a5903a 0x7a4245822f0402) (w 0x17dc14d80fd094a 0x1df40e8881d002a 0x8bc423429b801e 0x3c4060448b8426))) (q (q (w 0x19644e280990232 0x240088a090422 0xa6c0f4836306d6 0x3c32e81e302de) (w 0x1dca008c1d1103a 0x42078c77110b2 0x9344394011859a 0x3c6409885701e2)) (q (w 0x84c24588511155 0x5be0ba886103c6 0x1254108c2af0e81 0x26fc3b9424d90e6) (w 0x9343b787710eee 0x3c424681e90426 0x3c261801102de 0x1a0414d83470362))))))) (q (q (q (q (q (q (w 0x20740e886851096 0x8bc25381e88023 0x3c4459801081e3 0x74440e829b0d0a) (w 0x2d43654011801e 0x1aec453416f8f82 0x1d043a18749092a 0x39e08f80e683a3)) (q (w 0x1342126c1730021 0x11b4316864d0712 0xe2c03c429b9116 0xb440454347825e) (w 0x118c484408b930e 0x86e10d849904b2 0x11620e1c2850385 0xabc39d425988ee))) (q (q (w 0xd2c1a184aa88b3 0x129616c85448917 0x23142a882af0ed1 0x14fc39d823b08fa) (w 0x1ed41a487030916 0x1ef42a389e68917 0x58c28b84288987 0x10a61bb837b1376)) (q (w 0x1ea429483ed0f4d 0x13b415c85fd0852 0xabc3b4823f0aa2 0xdf4487862d0cca) (w 0xd241a583770686 0xee2214c4c30a36 0x1cea261c3ed0c5e 0x1ec2214c48d0852)))) (q (q (q (w 0xdf429f842904b2 0x122c3da83790692 0x164c31583b884b3 0xd0c12c84aa8853) (w 0x129212cc7ad0696 0xc1a245c37b06fa 0x17f412b815b059a 0xd2c1a182bb054e)) (q (w 0x63c35442578692 0xd260a385868687 0x1ee21a5c8ed0afd 0x95c38f44a588b2) (w 0x1da42a884eb047e 0xdf41bb8259094a 0x1cea12bc7b90f6a 0x95c36287a7038e))) (q (q (w 0x11f438187ad0f2a 0x12943b4855109ca 0x1ed41be837704b2 0xde41bd898084af) (w 0xdde486833c84b3 0x95a12cc2590f51 0xabc3dc42578502 0x95e39d82570ed2)) (q (w 0xde41bd83d10779 0x1eb40e3879486f3 0xde61bc86c50f4e 0xeac1bdc85f0a51) (w 0x1cea1bec31f092a 0x5dc2fc437986f2 0x68423d845e82ef 0xde63d883790e06))))) (q (q (q (q (w 0x122a02dc05b0381 0x130a22fc7bd0a96 0x1e543d6848b892a 0x1e9c28d837904ae) (w 0x116422f876884af 0x11663fe83b886f3 0x1ee41bc825704b1 0x96624b847884af)) (q (w 0xde61dc866309a1 0x21e222fc47d0fb9 0x25428c44a5863e 0x10c4e144ab850a) (w 0x31415e80eb05f2 0x15d42ee826d04d2 0x132605a87c68987 0x1e82272c58b0191))) (q (q (w 0x17243fc84eb93aa 0x13dc15784c904ba 0xd5c20e451784f2 0xabc3e343578836) (w 0x17f60c087d88a8b 0x1dea28bc2af0a2e 0x13d405a83cb12de 0x19660e387c48c5f)) (q (w 0x137a331c4df0fc5 0x16c44c144df8a9e 0x1e8413c84f704ba 0x137c3f185fd0992) (w 0xabc28b87d11252 0x145e0e387d48993 0x1e7a2d8c46f087d 0x1e7232cc7d70cb2)))) (q (q (q (w 0x1a163e187d5038e 0x258232ac65504b9 0x1e843cc85c90c22 0x13dc05a81c704ba) (w 0x1aa60c0827909ea 0x1fe42b7893d01d1 0x13dc12e85c90b8e 0x267c13646bb84f2)) (q (w 0x1b944e2830c8d8b 0x13423886bb015a 0x27d40c086a90f2e 0x28140df470384ae) (w 0x1c0c3ec82a50e3f 0x1b140d2839d0492 0x14641e289f5079e 0x95c140855108ee))) (q (q (w 0x6fc06288428e77 0x1cec32c462f8c5e 0x1dba32cc5070d0a 0x1964342c76b110a) (w 0x132434246598992 0x258435487d88993 0x2d427a85c90c22 0xa9431746858822)) (q (w 0x1f64026827907da 0x9740c082810f36 0x132413c84f70d0a 0x26a432b462f816a) (w 0x27d43ec817d0572 0x154c02683cb0d76 0x6a43e5879b0502 0x133440280b50992)))))) (q (q (q (q (q (w 0x1e82342c2570cb2 0x171c3fa843f092a 0x1a140c081c704ba 0x9e427984f7100a) (w 0x1a1605a8659099a 0x11bc24a87f704b9 0x1aee27984f70302 0x7aa317c62f0d09)) (q (w 0x18cc0df85b510fe 0x13cc24a843f054a 0x20143e3804d0302 0x9e431787970f82) (w 0x13262648659099a 0xfb44b0865b06f5 0x1c14383870f016a 0x133426484f509e2))) (q (q (w 0x3043c081188c5f 0x72451484c7010e 0x231c03a82fd119a 0x22b413487fb025e) (w 0x684050851913ea 0x18bc14286e308f6 0x95c26680d70a56 0x129418f88a880eb)) (q (w 0xf2c415865b010f 0x1c1437f870f0e12 0x18be26684f509e6 0x24604880970391) (w 0x25e3b282af0f41 0x195427a83cb0ef5 0x1daa32cc4f7016a 0x196632c865b8a8a)))) (q (q (q (w 0x286450383cb06f9 0xf8c04b865913da 0x23c0ba8091084a 0x83c1dd834702c2) (w 0x27d4134826d0a7a 0x68405089b90956 0xa143a586e308f6 0x13d427880750c5e)) (q (w 0x146203ac2570992 0xabc37c881f0502 0x1d4386870f08ee 0xf2c3cc40978992) (w 0x17243fc80e90792 0x10c0bf80b504ba 0x13dc00b84e10392 0x68423d86e301ae))) (q (q (w 0x6fa0bfc175050a 0x155c0f584e1854a 0x1e4047817f0fc6 0x9b4097820f018a) (w 0x68428c89f504d2 0x25c14286e308f6 0x23e12b80750a56 0x1843b982af0fc5)) (q (w 0x25c142847b1372 0x258203ac075011e 0xfb424a808f86f6 0x1f5427a84f10fbe) (w 0x1d43e687c3016a 0xabc50540978a0e 0x25c22f85190fbe 0x132403a870b050a))))) (q (q (q (q (w 0xabc3b840978a0e 0x21a1bdc50702ff 0x26e43ce84610796 0x1f743ef849506f6) (w 0x1f54142809700c2 0x13cc03a870b0f86 0x1d6264850709ea 0x27d40d289c512a1)) (q (w 0x1bcc14081eb059a 0xadc37c86d50dee 0x1c3c15782b9054a 0x252043c2570992) (w 0x1d603a8087050a 0x1bac0df89f50255 0xabc15c82a50ee2 0xa143ef82570a0e))) (q (q (w 0x132428380750e16 0x21e3fa843c80eb 0x25605a82771111 0x1b7204bc80b0fcd) (w 0xdee4eb86ef055e 0x1c3c3e3860b0f41 0xa743ba445f855e 0x1dd2230c1bf069a)) (q (w 0x462264c83d143e 0x1a40f1836b0052 0x182e05a86ba86d7 0x18be39682b70fcd) (w 0x13c432cc3ed06f9 0x5fc3ef468589ea 0x58612b816082ff 0xb4203cc25700f1)))) (q (q (q (w 0x95c42e42d184ae 0x55612b81548d77 0x156a37bc25710c9 0x95c45c455b84ae) (w 0x105612b84148e77 0xb9a117c257045d 0x95c46642e784ae 0x1b7e12b86de8ed3)) (q (w 0x197200ac2570029 0x95c37e465d84ae 0x1df612b88a08dfb 0x4a35fc2570d7d) (w 0x95c005401384ae 0x1e0612b89508017 0x21a2119c2570465 0x95c48b479584ae))) (q (q (w 0x1e6e12b89c48f33 0x13123cfc25712c9 0x95c34744c584ae 0x12d612b84b48d1f) (w 0xe723d3c2571049 0x95c095439d84ae 0x6c612b81b08257 0x231a0c8c2570321)) (q (w 0x95c0b947a984ae 0x3c612b80f082e7 0x932008c2570021 0x95c1a3424d84ae) (w 0x22e12b808a868f 0x5f6465817d0de5 0x1f2a12bc2810ed9 0xf2c25247ad8d52)))))))) (q (q (q (q (q (q (q (w 0x154c2a587d28f63 0x205451386ba8f6b 0xdec23082e30f73 0x123440447bd8d5a) (w 0x1f6c32c87a28fef 0x1d427a84f10f92 0x1e363da878c8cb3 0x1c443ed81c70f91)) (q (w 0xee441887b08ffb 0x1f843ed87c9100b 0x1a3e34787989017 0x1f9c31782b90de2) (w 0x1dc2358c6b10eee 0x1dbc3ba876b0916 0x182c3b748138ee6 0x1f62305c7750ed6))) (q (q (w 0x1ff43d145f18be2 0x1c4240ec0750ffb 0x150240fc4210a96 0x1dca12fc45b04be) (w 0x1eb43df460b8c16 0x182c37c47ad8e0e 0x12fc305c5cd055e 0x143403a87fd04be)) (q (w 0x182a12fc2810a22 0x1462288c81d0a8e 0x11dc25f88b11402 0x97c40e85110c16) (w 0x97c38a8518897f 0x263425f881d0a96 0x97c25f881d0a96 0x1c4438a842684bf)))) (q (q (q (w 0x9cc13c8421103e 0x97e03a80d704be 0x1d404b4427850a 0x11ec28c88b5097f) (w 0x1f9a213c42704be 0x142c2554511855e 0x109e12f847b084e 0x1f9c3e483c90cb1)) (q (w 0x1d44f9854b0f6a 0xb4c4574427884e 0xa9415b81bf0e42 0x131400781d48c17) (w 0xc142a08489046e 0xa940df82d30e9e 0x109c25541d58516 0xef212fc25f08f6))) (q (q (w 0x109e1e78405044e 0x150420684c100f1 0xf02206c2e70a86 0x1dba020c03d0082) (w 0xabc37c876b0d52 0x207411388c90b9a 0x1ef441e44c184be 0x23e1f6808e898b)) (q (w 0x31430985750129 0x23241e087b10fa2 0x1f643ba87c70f42 0x12fc12f822709ea) (w 0x1aa62a385188cb3 0x122c142819b1025 0x1dbc3b8876d0eca 0x1d427882af0ed6))))) (q (q (q (q (w 0x232432c84c104be 0x66e12f8227097e 0x1d43f384c50ee9 0x66c28785130982) (w 0x2614171834c8917 0x144c285848b097e 0x27cc358419b8336 0xa043d1880b092a)) (q (w 0x1d427a87e70fb6 0xd360cd82eb04be 0x11fc251820b0e05 0xb641e6851904d2) (w 0x1c143e087970502 0x82e0cd854b04be 0x97432b879f02f9 0x258430982b90b96))) (q (q (w 0x13d427b820b016a 0x1042e6834d0336 0xd342a587ad0812 0x97c11388c90336) (w 0x182c3e3417d869a 0x5f4145834d0a96 0x12d4377420b8336 0xc12204c54b07b2)) (q (w 0x82c20481d505b6 0x66c145834d0a96 0x146409887a902fa 0x152c1e083bd0082) (w 0x66c0be828b069a 0x152c4c6825f044e 0x66c0be828b069a 0x207c4fa851e8263)))) (q (q (q (w 0x9e4139819b0e22 0x5f606b80750262 0x1f6c3d184951015 0x5c0dd87e50fce) (w 0x13d412f813102fa 0x3aa03ac07501ae 0x1062098c575018a 0x54327417d8726)) (q (w 0x1aea005c0130016 0x4040054015847a 0x4ac01f80e48017 0xabc31d412b84fa) (w 0x34002800f0d5a 0x1f1c15287528337 0x82e1cb893e83ab 0x97e36985070d99))) (q (q (w 0xb6e06882270781 0x97e12f834d87a2 0x452204c83f0d79 0x564096832b07ba) (w 0x213c37b86bb077e 0x27d420483d101a2 0x1d4230837b0992 0xa1c204412d8a1a)) (q (w 0x1d4204432b80ea 0x146422a83c087bb 0xd341e880d10c7a 0x4b6096832b07ba) (w 0x11fe2a784770a31 0x3cc2fa80bb0c8d 0xabc0ae824d01a2 0xf4c230837b0992)))))) (q (q (q (q (q (w 0x122e096832b07ba 0x17d4251c0bb0c75 0x13240b9815d01e6 0x1dc4068846106f6) (w 0xf4c24587770a0e 0x4b6096832b07ba 0x5ce31e84551019 0xcae27984711201)) (q (w 0x89a22ac47b044d 0x3441e0863d0342 0x18f225ac3d10917 0xf1c1d544bf8342) (w 0x258a260c4f5063e 0x56407c44c58442 0x694067807889ef 0x27d4173826904d6))) (q (q (w 0x2f402984f685cf 0xabc171881505ce 0xa1c230837b0992 0x4b403a840907a2) (w 0x13de1e8817285cf 0x1d94285c3c70d09 0x1dbc2958519141e 0xf1c1be450f8eea)) (q (w 0x143c23b87730eca 0x1dac3b7877507da 0x1af43b6828707a2 0x1d427a84f105ce) (w 0xf4440642e7825a 0xb9c1a683dc8a1f 0x143c228851885cf 0xf3c2028549050e)))) (q (q (q (w 0xefa1eec42707ba 0xf3c202842781a2 0x4b41ee82e688a3 0xb9e28586c0825b) (w 0x1f3a1eec56b0331 0x1e2287c5470a92 0xa3c401415982b2 0x15ae06888428a3f)) (q (w 0xf1c18f875b0655 0xcbc0c0846f0712 0x12fc406870f0f42 0x1b443ec87d10f8e) (w 0xb9c363460b80ea 0x1382173c6cb0d92 0x182c173856b8ad6 0x182e03a82810aa6))) (q (q (w 0x182c367856b0fc5 0x4b403a82810aa2 0x1b3c17386d08ad7 0x15442a9856b07a2) (w 0x152c12f8075025a 0x2812173c12d00ea 0x6fc35b86b3002a 0x1b4415282b70572)) (q (w 0x1040b980750502 0xcaa00ac2810a32 0x12ac020c6b511d2 0x1b3c30784770fea) (w 0x1b441f6850b0982 0x1b2436586c70d82 0x1d400a83cf07a2 0x5ce1bf833e802b))))) (q (q (q (q (w 0x183c23e87f50081 0x1b0428584c10d9e 0x146436883ed0d96 0x263403a82810d8e) (w 0x54140825f0d92 0x97c16c885300ea 0x167a020c075002a 0x5412f82d901a2)) (q (w 0x4b4173804100ea 0x5940a98078802b 0x1d61b283fa8083 0x9fc02081a51059) (w 0x97e05b80c2825b 0x9c2051c0ff0145 0x1862173c1a505be 0x191a1fdc0bb017a))) (q (q (w 0x1aea285c0bb017a 0x11843a3456b93ea 0x4ec20d459f92fe 0x1fc41d188828c17) (w 0x2aa1d1c31f0c56 0xe8c435842f0862 0xbdc3a340ab8882 0x60405542f7907a)) (q (w 0x2ae18f862b0fe2 0x159c488821505f1 0x196605e86248863 0x3407f88d900f1) (w 0x107410f890a8d0b 0x442358c2f906ae 0x20c0a44703829a 0x14c420d8419023a)))) (q (q (q (w 0x5c610281708e2b 0x816136890304d5 0x4fc40d84fb04bd 0x5340ac413f87de) (w 0x2f405d864e829b 0x97e1ff893882b3 0x10523a7c0850839 0x34407a80f3011a)) (q (w 0x3ce07e8702811b 0xc6220ac07b0d75 0xc6606883c113be 0x142c1e3813f0ddd) (w 0x19da09fc2af0f42 0xfb445d88830c22 0x4fc3a087370e8e 0xab4372413f814a))) (q (q (w 0xff409f873d07f6 0x23413583bf057a 0xa1c1a680d113be 0xff4213413f87a2) (w 0x275c30e86710e2a 0x35c23883c70746 0xfb428d86910ece 0x1dbc3b281810eea)) (q (w 0x1cc437c83d10ed6 0x16ac227413f827e 0x1f44157876c8747 0x4fe09f83fb8e7e) (w 0x109e06580bb01e9 0x20e210dc4b10435 0x122c09f444f88fa 0xf1c3d1413f87a2))))))) (q (q (q (q (q (q (w 0xc6405e80f48b57 0xa1c1e8842701a2 0x16ac3e940f5869a 0x3d415686f08633) (w 0x3d609f87770e92 0x2ac18f85eb0679 0x203419787a308e2 0x1f4c3dd878f0d5e)) (q (w 0x1c443a487db0632 0x4fc3e480f50086 0x3d61e8848b07a2 0x4fe392831f0e35) (w 0x44401783df00e9 0x1d3a03ac0670232 0x13e404343198102 0xd541d540878c1e))) (q (q (w 0x161c4cb88ff0832 0x148425d434d828e 0x28e06680a287bf 0xd22066c0bd0945) (w 0x4ec1a643498276 0x148c25c84b10d62 0x14d429b84fb0a42 0x28e05d80a28277)) (q (w 0x8a21a6c07f083d 0x21403884cf0b7a 0x3fc09980128833 0x2ae1e380aa8027) (w 0xbe2099c3c7112d 0x265c2994427924a 0x166c222448b893a 0x128e24a846f0a52)))) (q (q (q (w 0x14da115c22b0cc1 0x107a267c37506e6 0x51e0a382f9010a 0x23fc25d8349084d) (w 0x109e1f58537099e 0x12c417c83190451 0x23fc21385bf0692 0x106218cc537099e)) (q (w 0xd2617c841f03ea 0xc6220cc4010c15 0xc661f2806f0802 0xeaa213c47b1159) (w 0x110e316860d0886 0x19b42ec44bb8cca 0x2522cdc4b10c6a 0x172c2ba83f50192))) (q (q (w 0x17243fc80948b57 0x184c3a888270192 0x1064218858b0b56 0x16ae1e480b5028a) (w 0x16f629183ff0a69 0x1624028806b0191 0x21e4192855d0aee 0x140c1288253094a)) (q (w 0xcdc489841c80d7 0x15642c485e10652 0x94c43c801b0aba 0x32200dc50304a2) (w 0xca629088ff0b1e 0x14cc06481f50c89 0x1ac00d441d8652 0x3b44c882f880d7))))) (q (q (q (q (w 0x13ec29083d6894b 0xd2429943d78a6e 0x7d418c89488693 0xf2429a85370a42) (w 0x170433683e507d6 0x175c17c85c90c46 0xd2218cc1450ada 0x9dc3bd841909f6)) (q (w 0x156605a8921028a 0x12722bbc7ef0d11 0x1ac07645898802 0x104c26a458f9112) (w 0x12c44cd85370432 0x11ec0d081c28827 0xfac1c2841e8387 0x165440384da89ab))) (q (q (w 0x144fa85d7050a 0x89435d82f9001a 0x136e126814500f6 0x3b22dfc7ed0451) (w 0x1c1a2ecc8890036 0x285426845398a72 0x148427c853704b2 0x118c47d899b070a)) (q (w 0x98c3d042598962 0x11ec2554385855e 0x96410c84168bc3 0x118c258825d0ada) (w 0x267210cc8fb09fa 0xd4c4cd84130fe6 0x20240e9848d0952 0x8e410c81750ec6)))) (q (q (q (w 0x23ec27d84db0d76 0x5141e480b5099a 0x1f643db86ab0f16 0x109a10cc277055e) (w 0xa140d0874b122a 0x2224446844a84b3 0x19e433a85750b02 0x12c4231842d0432)) (q (w 0xa143ec825902fe 0x9dc0cd82af016a 0x10241c288870992 0x1f4210cc0f5099a) (w 0x8641bd4385855e 0x3d42044219870a 0x27842c085968827 0x3140ca84b1012a))) (q (q (w 0x1f64135826902fe 0x133422f828504b2 0x86415e8413055e 0x21e210cc461070a) (w 0x11419280ed1126 0x96605a85030d2a 0x618d80010191 0x10bc18dc3a10a09)) (q (w 0xfac47f841d132e 0x1fe431180950b56 0x9742e085c90cda 0x2d441487d904b2) (w 0x159c3c581450792 0xabc35587b70b0e 0x96400d441784ee 0x9741f5809501da)))))) (q (q (q (q (w 0x1fc42bb85950c46 0x17542eb85db0fde 0xf2405a8567082e 0x1edc355878b028a) (w 0x20a200dc277055e 0x59e10f880702ce 0x6a20bc04501d9 0x9dc05a83c902ce)) (q (w 0x24ca00dc2af0bfa 0x206c302867707d6 0xf2427e825910ce 0x4ec1ab83de883b) (w 0x188c29a85371242 0x17042e4866d0c22 0x1f642f8841d04ba 0x1e2c0a283c9016a))) (q (q (w 0x9dc15787b70d56 0x1fc431185d88277 0x19c433b83eb0aea 0x13f4433881b0cf2) (w 0x5141e480b504ee 0x1fbc433825c86af 0xf7e2e985d50cda 0x17f405a82770276)) (q (w 0x59c157801b0802 0x6e13b80b50792 0x20a42eb859509d5 0xabc05a801b042a) (w 0x94c064401b84ee 0x1fbc2ca825d012a 0x8a441485d50bae 0x159c2b9858b0b72)))) (q (q (q (w 0xabc3db86ab016a 0xc94511413b84ee 0x219c1ab86950ce2 0x10620b3c3c90a06) (w 0x1fe430886230632 0x16ec0b3825d0b92 0x10041ef88290452 0x1edc1e480b50276)) (q (w 0x9dc157878b0d56 0x3b41ad806a8277 0x15d43f88623012a 0x14cc33c86710cee) (w 0x2d413b84fd0a06 0x1562035c1450792 0x188c29980950652 0x172433687f90c22))) (w 0x7d4035825d0b82 0x1edc1e480b51052 0x9dc157878b0d56 0x6b80de)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,254443599732669257883418233560229405797989248873316356),(1,14942159955973048942596),(5,70730425507637967457575008),(8,1035930730243580061),(9,8043699253277296402579),(10,974901),(11,132502493790265),(12,89464347826477860678582277),(13,206912782975965332444498509378302385659929),(15,130868728892618215167950853),(16,102762421346442267177754649),(18,296760788041313190439944448717391366594693),(22,1144042962843959422),(26,10330573028832560971783),(29,572019281593049113),(32,869290396399902854),(35,6789181034780523896965),(39,9740205143287027277828),(40,9740205152083120300036),(45,455615133428830169468691939460),(46,534845713757813220527953805444),(47,92369178402948),(48,1085491219751436457),(53,1961708043813746501211828429617399411275507862878938144786),(56,14942214005766452543494),(58,554649429692801414305321910405),(60,95668115996806),(62,13577312604388730216457),(67,12581233460404688822340),(69,77378373740823015798841478),(70,118759605084308),(71,309521886043776930734474993684),(72,8560230603689764896913),(74,84628386424216047893815318),(75,139650862661685),(80,15503532188),(81,102814874542227),(85,567608270036834116992248358965404722601990),(92,1044962121640100025),(95,10470228117),(97,240188780625134525141582323732),(100,152834129715218),(102,7084279393766033498176),(109,14020088513050473963612),(110,2150185509078721673959301611405318),(111,1416267480067569535053966754091104943032442886),(114,106115422945446),(115,693273020692386448246155976724),(119,455615133428830169469295992983),(120,72845344576067833320013958),(121,6899798442230055862412),(122,1144037463540572278),(129,97019543903250137147949076),(142,14093884496544901898271),(144,34897455101275552323147618288940118525485949198342),(149,106115422822557),(150,8523265045302850273414),(151,12349391007),(152,130871791286341424128401416),(153,106389641527147772827476000),(156,1153054010255016105),(157,931852332308749779603437736847535545866442945046608289808),(158,693275741697817783197606526996),(159,94563704807468),(163,7140200491430376355522193434017809),(164,1582186419313723367543556622385158),(165,1947304454500553425822304321011718),(166,783714856385847430),(170,1013405584475758726),(172,8264871014483444801632),(176,1013405584475791494),(182,89464347826477860678557704),(183,83569595031573),(184,126455314186407),(185,99139628415845147576139784),(187,17614096554156082120614530692296097798),(190,58492846981491014088483058670383988752),(191,126456722931765),(196,11419197076555677939049360733958707010131013451780),(198,17281688130776389207947751796959789076),(200,72845824204926198723444876),(201,106389051208817216156344337),(204,1324114368627269666),(205,12886007861),(206,1040434329870999715),(211,5152276789468475225108085965226110),(216,842268249014116476),(221,140199075184697),(223,1523770),(225,127005405552804),(226,111225344855152483302244369),(227,3726625148993387438105),(230,59156690237917128825461407159549255721),(232,628943057803796003189676179492),(234,12482936885),(235,56221544649715656646959237),(240,147019264522524461962985266866275303497748),(243,70124486732194071404748933),(245,12953542822),(248,1153049062452764825),(257,1076457628526428294),(258,1035929080640585878),(261,8634089656273022886012),(262,732894659211671279963491057700),(264,8389427265),(268,5152286694498249484029563387781173),(269,38387564200851425974460461),(275,1884359),(277,6899870508621260685452),(279,1085464828586475654),(281,1085464828318040198),(291,13134545706773861965860),(293,8855378505021162619048),(294,102815948365981),(299,123157718237248),(300,4426835410607796874609476377119394404212350982),(301,141294761148480),(303,106390158035981287140532256),(305,279803768465896887926399508505),(307,12752191623),(333,279807698323486981245152862244),(354,14093884494345543311407),(355,14093884494344469569567),(356,459406197741830160),(357,311984466277949301900057903110),(360,869299743993495686),(365,15436808345),(366,7140042068958997450766102039330904),(370,14093884498194169970782),(371,127006143799446),(374,2109598406346506581414622848909320),(379,1409089),(392,21878325319),(393,3791270979592536053018604915250385118984011782),(395,107900983327660189825122374),(397,124826092412243085223149587),(398,254446340193222683494319122582185859870757734928556038),(400,532539),(403,207996898847158477818741964804),(405,107598788725701835930017828),(406,1613956),(408,21878079559),(409,15237582615369187237914),(410,141303285129407),(416,2271899778577775274351287710793772),(417,8707655931444424056965),(419,6899911038818682273926),(420,86401472816710278876012867036209933068886253248024743068830693345867591827462),(421,14124629646585805067005501169647878150),(422,106389051208817213404487689),(424,89070240825351),(437,61963942288379895728021637),(443,107900466719729889510457352),(444,2292184664666116057855129167724617),(445,12886179893),(446,2535603291981925496576195246571593),(450,123151745294389),(453,102816686661801),(456,2150173129678439523142843855552528),(457,12396716465226405969936),(462,869295894830383238),(465,89767096033440752204300326),(474,314470925970277396722475245613),(476,13134568225872584286281),(481,84628054292737532555853841),(491,4259905138042371252786523335436626373856428052),(492,1049406888602738713),(493,8892253976570713374877),(494,2150187984958800258229001829802018),(496,107599010140683813456879657),(506,11363649242107258019859),(509,15033958496),(513,123709756735686),(516,105563317248024),(518,1153061708513804422),(519,1080995317913796782),(521,9371954901322018758680),(522,842268248611274769),(523,693273020434064477219409002501),(524,106390158035981836896182303),(528,864783497632882741),(531,628946084029554744529723523241),(532,10367556614816151543881),(536,539060440898657080717902982357675717820422),(545,1042378157802076468892043608100),(546,107598382910851808959569961),(551,8892159400978538594440),(552,17114603673),(554,15637995689),(555,415961757322706005379592093700),(556,13245248690314841595977),(559,92363339243545),(560,12886425653),(572,2576128492272046993798200480104454),(575,1085494518890561720),(577,124826092376219787239112746),(579,2292174757820739162940200003551238),(581,34894767849227468224415885537433830870050612051974),(590,2576145827663652890332513010057222),(593,309521886228262389717431394345),(594,29233155101421758013821242249571917768459395735572),(597,140753059504297),(602,1384601),(603,115457101795695841316945967),(605,943342954659246046900113670180),(607,15503532185),(608,102763085447249917576388681),(609,71949171246499636506070957122147057689),(610,111225344864155832655814697),(611,1144046262788374702),(612,12886310965),(613,1144045712696983726),(615,210015244378174),(618,106389641527145573804253216),(622,132506252026009),(623,132506252411004),(624,12483272757),(625,89766911556991165378666532),(626,218255071567890),(635,15638257817),(642,15237560108916392214578),(645,729669461565677692),(647,141304357847136),(648,139646432976949),(651,69516998146478318352146457),(655,140753058996377),(664,14093884496544902397999),(667,1720444884026638398),(668,67706044459344344820129817),(669,104466155282579),(670,77682044239927205229428905),(671,1085497816955330684),(674,5637677109),(678,1148550409084141744),(685,1085473624947933318),(686,14499438098204019703812),(687,14647012050793696116740),(688,558493086595227673),(689,14794586003383372529668),(690,106389641527148872540528717),(691,14610172612439680614406),(692,15089733908562725355524),(693,842274296999157904),(695,3481897),(696,84933200508853469307019272),(697,14351918195407746891782),(698,3547417),(699,1032469801304868079467978063892),(700,3252489),(701,3350793),(702,3481929),(703,14462598659850004201478),(704,3481959),(705,14794640053176776130566),(706,3481969),(707,15089787958356128956422),(708,21103786620222760798872658663587315718),(709,3252503),(711,1186377535303486921071913142034005712970756138135089326051954291539974),(714,3449113),(716,11843246595068828188704),(717,1022576860198437436877838008382),(718,3219739),(719,12886425665),(720,128657491853396),(721,3219749),(724,68173278027801),(725,17678280176183110645301944542286876178534235612934112922435590),(727,3449129),(728,107598567396306946577735716),(729,2892073),(730,3547433),(731,3219755),(734,14093884494344469831742),(735,2271823009066154195719340926566406),(737,2535541386515820107624435880763400),(738,2150158270771006118228631549427716),(741,3547445),(742,92367298666521),(743,193137991266184144307630505990),(744,1144003375592931454),(750,3547457),(751,14499618272979467206722),(752,17181761705),(754,3252551),(756,19608344260406572436250161416688418884),(758,3449161),(759,3514697),(760,558486489525461017),(762,7969822190145161576581),(763,104466155413667),(764,14610298737421724516418),(765,104465954054307),(766,68173278027813),(767,15053020595190753755202),(774,3449173),(776,3514709),(778,1035916984536039526),(779,102762716471831098466869268),(780,89070240825428),(785,3514721),(786,89070240825396),(789,3416421),(790,3449189),(791,139649520484405),(794,3383655),(796,8707655931444491165841),(797,864780198695960640),(798,1360025),(800,120409275457693),(801,1032473428561955796012945842181),(803,89070240825468),(807,1008895386771816544),(808,65893984305373307922112576),(810,12580931688989460824084),(811,756690502862282780),(812,5977452229146031833140),(813,12885590069),(814,58337570675921678262050950),(816,6899875013320668119180),(817,140751984885872),(822,3383679),(823,62870636635070970534658181),(825,1153054008711389344),(832,17114292394),(834,463042169349179571497212215443),(839,9445602261634053808262),(842,14647012061241271173124),(843,126035128867282862048190484),(845,1153049063056744601),(846,120409476784285),(848,693275741697817789794676293649),(852,1148550411701649592),(861,842268248611356806),(863,8043699254927503499411),(866,1044962121707094182),(879,7121285480700699680902),(881,15973802153),(891,842268248611332230),(894,7010591507659456061598),(911,1153027619828400186),(922,20771479616322655426023469252228661254),(925,66497819940297229447889030),(934,869297544165146778),(936,12544200349672429264915),(948,106115691053190),(958,869292046472691846),(960,7121298997547768217734),(962,2695449),(964,128657491853364),(966,141295700672576),(968,732933045004912587190349201444),(970,1040437627063500934),(972,1153027619090071686),(973,869290396399935622),(979,1153027618821611654),(980,869292046204256390),(984,102762421292397422382063641),(988,4705989501786187230878917802901628),(1012,314473646385435442613838135344),(1013,71333670855769177309012108),(1015,3416373),(1016,3416405),(1018,3481957),(1019,6494033126851788021869),(1020,3514649),(1021,12349390995),(1023,3416445),(1024,7084234326977460740137),(1025,140753059119257),(1026,267426182052122370021991555097),(1027,693275741697817789794676277265),(1028,8707655931444088512657),(1030,14497136793),(1031,3137905),(1032,2535603291982257592019865177858096),(1034,7010605016258240872572),(1035,115461271246250208240582708),(1036,2150158270771006118235229424582662),(1037,2576168112700238546999185020272672),(1040,2629941),(1041,797230050293841964),(1044,96719673816253643824234544),(1047,106114617516182),(1049,140754603065537),(1050,15975132598552018321428),(1051,14056905430107817787460),(1053,8892402627796626964589),(1054,11543257141),(1056,257522056795314166893839196185),(1057,106115422945430),(1058,1080956273908154417),(1060,3137917),(1062,10293760624173689438274),(1063,102816686530710),(1065,140754602959038),(1066,12550791341),(1069,12550660253),(1073,725165861937872960),(1078,9445602264932320223377),(1079,1035933474257051673),(1080,12349391001),(1081,131949784858689),(1082,128655344099495),(1083,8707786537483153735837),(1085,12752068761),(1086,127006345199785),(1089,102762421346446116274118676),(1090,58032165966646245971009561),(1091,11274821672),(1092,693275741587177865995402526740),(1093,107598567396306945705582628),(1095,124829560440674535284203621),(1096,2535603290470620616562527376277529),(1099,106389641527147773028802592),(1100,1947311891813782304172406491709446),(1101,13208440776058035019846),(1103,1582186420220897410657437207363590),(1105,89466672332408328712167432),(1106,12544339963460102823956),(1115,8117346601489669456017),(1118,1891580571160510556),(1127,104465954103465),(1128,2292179711696442697310855957446664),(1130,2109509264084285687177835008262164),(1131,9445881489759692783776),(1133,121510733267131),(1134,130307162087642),(1135,14094172729669497708603),(1136,8744815133619393953932),(1137,4259959604657253287365828269790380347353694270),(1138,102265051390005),(1141,129205368479917),(1142,118780098020886115820675078),(1144,12752191647),(1146,57733107761610763644657804),(1147,108203214782563847118823462),(1148,108203546859990918712041510),(1149,14093884496544566927422),(1151,123314344747336099095494722),(1154,864726315578892297),(1155,864746659497156672),(1157,2271892346101135253292025345753104),(1159,13134568225872584024105),(1160,119688341966159519812812806),(1164,693275741697817784297118154772),(1166,2576168112700828914875934930616368),(1167,111225861386506195044180016),(1168,12544222869320035377172),(1169,13134590746069945851940),(1172,14563639392),(1173,119687825596956837415600194),(1174,1720444884832141391),(1178,12544182333624384331796),(1179,1657386792259280944),(1181,13134568226422339739683),(1183,128657491853436),(1185,102761941677051505597947923),(1187,732891939054749633958316810245),(1189,1585320401323098191),(1190,14020088513050473832525),(1191,140200686059670),(1193,115457101795695841719967806),(1194,12544200351321898524740),(1195,2048768509300306193827614299308036),(1196,732916117681853920579976241160),(1197,89464606297072073175277604),(1198,8707732492637753811089),(1199,309521886043776930733535469588),(1206,7221379650771432515789579843346473),(1208,12953567382),(1209,2576168112700828914875934930878544),(1211,37480869827131057157414937),(1213,12348547111),(1214,131957033074791),(1215,12483272769),(1217,89464679944441726964629529),(1218,1153061706903568568),(1221,124825944802264998271008838),(1223,14093884494345342271579),(1227,2576170576490284032236265043787782),(1232,10201079832),(1234,14130692406402655993924),(1238,111225861386506744732852297),(1240,1393944954803470532306562123364968728857985028),(1241,21103644591356310488466182758950109190),(1242,106390084249006641368006681),(1243,106390084249006641368277017),(1245,1013416031379914909),(1247,38388006967746293205024816),(1252,982954919004746136508650536964),(1254,7221379650771543236786418746949652),(1258,84628386370172851560062996),(1260,15033172027),(1261,10469466140),(1262,1278011),(1263,127005942374550),(1264,108203214796077944535818278),(1265,38388006967746293205270566),(1270,105561438232601),(1274,1507463),(1275,1080969471201845273),(1276,13208440776058035019814),(1277,115457101795695840645857311),(1278,13134644792563942072356),(1282,1153027620029792432),(1286,141302344581184),(1287,141295700803648),(1288,11543748667),(1292,105559827619865),(1294,55615273738279747003916336),(1299,8560118007651766509701),(1303,85770296107060),(1304,83571272851480),(1307,9445881516150992199897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296123,get4 s2296123 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296123 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188c12e83eb0b1d 0x1fbc3f885770b2a 0x1ac2ea85d70bb6 0x1ec323809b0276) (w 0x2d414286bb144e 0x934355878b0792 0x11f40a2829d037e 0x1ae13b82af0fc6)) (q (w 0x3b43d084290fb1 0x20240bf8043091a 0xa1435d81c3089e 0xdec264823b016a) (w 0x6c443806b02ea 0x1f8c0cd83c901ea 0x13241558277055e 0x104c0a2829d037e))) (q (q (w 0x32200dc37b0432 0x23fc4cb842f0636 0x11400085ab07d6 0x188c04a89d501da) (w 0x17042e487f90c22 0xf2405a827704ba 0x1f62000c587028a 0x1ae355878b04b2)) (q (w 0x1ac12e88210001 0xf2405a89110b16 0x5143db86ab0f16 0x9dc15782c10586) (w 0x17f414e81bf082a 0xa143dc4001855e 0xaf4000888708fa 0x66c1bd84c90036)))) (q (q (q (w 0xa740df82af0fc6 0x2022000c2190826 0xe1200dc6bb0482 0x14d2000c65b0002) (w 0x1dc2035c5330b12 0x50c189406f8dc6 0x12bc2438765083e 0x14d429984010966)) (q (w 0x1d843b383ad09f6 0x2561e489210d22 0xec210801713ed 0x15ec303413b8d7a) (w 0x24d419b839300a2 0xecc20f80ed00fe 0x126c24e40518792 0x7e022801e82cf))) (q (q (w 0x7ec23a804d035d 0x18fc0fa895b0972 0x7c34a855d0ace 0x172c12e825104a6) (w 0xd741af83b30c26 0x2d42bb85ad0682 0x10040b388850902 0x1d9c299853507fe)) (q (w 0x224415b86910ec2 0x164c40386710a36 0x2d41e483ed0aee 0x1a443b385ce803f) (w 0xf242bb8593100e 0x6ba022c6bd016a 0x59e0f981f9120a 0x66e200811b1369))))) (q (q (q (q (w 0x15dc2d681670089 0x1af405a83c90276 0x11e4303817c808b 0x66c02241678b0e) (w 0x15dc30e82a5003e 0xf2409d877507da 0x3d435e80b50eda 0x11624a876e803f)) (q (w 0x4ec3ba851b1122 0x5f607a86bd0eda 0x127c23c84b900dd 0xdfc20f81430ede) (w 0x14d4256848109d2 0x146c34887610a66 0x170a037c47d091a 0x15dc30e8143069a))) (q (q (w 0x70e05a83c907da 0x34c03c8a270c75 0x7bc142826b11e2 0xaf40cd81c30b9e) (w 0x1dcc411847d00de 0x19c400f86f902fa 0x1d9c44885770c3a 0x146c05a86930d22)) (q (w 0x132412682b7054a 0x1dd41f6837b08c2 0x1db409d86bd0792 0x183404a401f81ea) (w 0x1a5c332861d0ce2 0xfb428d83c90a52 0x24843a8817680df 0x5de0c0876e812b)))) (q (q (q (w 0x11605a804500dd 0x146c037c90712bd 0x18ec04d818882fb 0x7b4328806707aa) (w 0x5f4246849303ca 0xf6c3b7817b030e 0x1dcc0bb86f91046 0x1a443b08767008a)) (q (w 0x132412682b7016a 0x1dd40ba837b08c2 0xf2405a8094808b 0x1dbc24a806e812b) (w 0x1dac3ba851b016a 0x407a86bd0eda 0x7f40fb848280df 0x15742b4857f0bfe))) (q (q (w 0x66c1cf83a10286 0x1874282860d00a2 0xc8c32f86650b26 0x257c2948697086a) (w 0x1461f6851b0792 0x12340f286410ca1 0x1be441183db00a2 0x1dbc0c0817b030e)) (q (w 0x11415e806f0ee6 0xadc00f817504aa 0x1dd41bd84c908c2 0x1db43b580b50276) (w 0x1af43b387610d22 0x1cda000c0f50002 0x98c39b401f809a 0x4ca028c745008b)))))) (q (q (q (q (q (w 0x211439b87910b66 0x148425b406f8e8a 0x180c30085df0ae6 0xd64221409b8726) (w 0x166417c413b86aa 0xbe20bbc225071e 0x10641a441038206 0x14bc31189b682fb)) (q (w 0x11bc29488110cd2 0x6261f6851b092a 0x4ee24f813b1179 0x124c18f84bb0a51) (w 0x107c09d88190726 0x181c1f6851b04be 0xccc40c419b8b0e 0x14a407d849f0926))) (q (q (w 0x18743f887ff0ea2 0x15fc2ce819b0c36 0x3ee1f6851b0792 0x1fc2fc84e501d5) (w 0x107c0cd849f0926 0x2124294407f84be 0x5dc24a806b03df 0x1ae28d881b07fe)) (q (w 0x175433687ff11c5 0x1fa0bbc51b0ba6 0x1d0203fc3c907da 0x51c10a81f78336) (w 0x1ce4399868b1052 0xfb426683c903f3 0x7ee35c8747028a 0x14cc29484ad1075)))) (q (q (q (w 0x174c2ea866d0ffe 0x3ec3a042158a36 0x1bd426681f88433 0xf240a2874707da) (w 0x11c404d41f98d72 0xd0403f806d12b6 0x1d44294848106b2 0x1ffc2ca85af0a66)) (q (w 0x17542eb866d0fe2 0x1a2c20f81f90ba6 0xffc15887390e66 0xfb40a2881b0802) (w 0x1d1c28d86b90792 0x3aa036c6f5099a 0x162c064807f803e 0x20a43a8821f0862))) (q (q (w 0x18742ee85750fe2 0x1ce4345806d0c4e 0xfb40a2881b0802 0x1d1c28d86b90792) (w 0x18e435d406d8dea 0x123427484cb03a6 0x130c3ff81a10a52 0x8540be86790ce2)) (q (w 0x206c1ff841f06fe 0x8ec0d4851b028a 0x354427409b8716 0x7d42df807b00f2) (w 0x19b42ee85331052 0xe2c04d861b0c4e 0x51440d8401050a 0x11f40d484cd0a36))))) (q (q (q (q (w 0x1a342ab806d0137 0x1c4c39c87330d16 0xacc36c859f0562 0x3d435c83c907da) (w 0x216c117406d8e8e 0x107c1bf81fb02ee 0xacc36c84010d1a 0x51440d82b10e26)) (q (w 0xfb4028851b0792 0x8620fcc6b90e8e 0x14cc41481f5043e 0x186c313866d0bba) (w 0xacc39c87330d16 0xf240a2881b0802 0x144266851b053e 0x7e435c874707da))) (q (q (w 0x1cda0fac59f0dea 0x11f427341338266 0x84c24687350e8a 0x14cc4148529095a) (w 0x187433685dd0ffe 0x1ccc345861b0c4e 0x7e63a3851b0e72 0x5dc24681ef02f9)) (q (w 0x1d1423e823b09de 0xdfc3a0813b00d6 0x7d40d481f9083e 0xffc200871300da) (w 0x1ccc345881b0562 0x1ae40a283c90e72 0x1d1c1f6851b01ea 0x1d0420a819a80d7)))) (q (q (q (w 0x1d1c17b82b30db2 0x1ce4399868b0d1a 0xf2403f406d899a 0x1240d7407f828a) (w 0x9c42c681950b06 0x1a2c03f80c50192 0x1fc43a882ef0e72 0x189c30e85750b6a)) (q (w 0x1e403d81f680ff 0x1ccc345868d11e2 0x13340a283c90e72 0xb04161806c8277) (w 0xf240a282bf037e 0xfb435c814500de 0xf2403f406d8e8e 0xb0c15e874707da))) (q (q (w 0x1ae437a806d0582 0x1b6420a80fa80db 0x15d444480af05ee 0x278c3a2813b0c4e) (w 0x3140ca81a10e86 0x9ac134838b0e82 0xb040df806d050a 0x1ac15e82bf0586)) (q (w 0x1ce4399868b0d1a 0xfb407a86b9028a 0x5c37a406b8e8e 0x1b601d827b0e8a) (w 0x1ae07a86b900d6 0x14ca037c0b3082d 0x13bc256848d03de 0x1aa03fc51b09da))))))) (q (q (q (q (q (q (w 0x1ae29582eb0002 0xeca07dc7510abd 0x164c3f886970876 0x3ec218413b9112) (w 0x19ac33285dd0c1a 0x1b435c40fb8a52 0xf241f6813a80db 0x14a421b81b48277)) (q (w 0x164c2cb87ff0ade 0x23b42bf86a10092 0xf241f681790276 0x146c177874102ef) (w 0xb0439c87330d16 0x31413481950586 0x18920bec2bd04d6 0x34c119807903ce))) (q (q (w 0x21cc23e868d11e2 0x6843a1874113c6 0x5f437a838b0bf6 0x1cbc134826b032a) (w 0x1ac0ba82bd057e 0x403686b907da 0x5f6175852b01ea 0x187c2af81470861)) (q (w 0x4ec2ca80a90bae 0xf240a283ed01d6 0x3ea0a3c1790306 0x1ec246818302f2) (w 0x5d435d801b0e82 0x1ccc346868b07da 0x1b641e481450e72 0x146c17b897f0566)))) (q (q (q (w 0x1004036806b00a2 0x5141e4817d1036 0xfb428d80f50d72 0x3ee29582eb0002) (w 0x1d142ab81f9112d 0x3d403686b9028a 0x1cdc04d82eb0a56 0x1ce4399868d0d16)) (q (w 0x25fc15986d90562 0xffc200806d05ee 0x5141e4817d1036 0xfb428d80f50d72) (w 0xbac00080fb0dea 0x6b44c5409b8a56 0x164419889570332 0x1a840c9838702ee))) (q (q (w 0x16342d389110192 0x158c001855f0bce 0xb0c177851b0ad2 0x97c0bc81830582) (w 0xfb41e48145083e 0x14a2001c9b70a5e 0x27433285050866 0x1d4409d86090c1a)) (q (w 0xf241f680a90742 0x3242ba86a0813b 0xb0c1e480030c4e 0x157c48885630b1a) (w 0x5e40c1851b013a 0x1d0439c87330d16 0x1ae403582850dea 0x404d827301ea))))) (q (q (q (q (w 0xe4a001c52b05d6 0x188c294841f093e 0x10c42ea85db0ffe 0x3240a38049009a) (w 0x158c2af86070b1a 0x60c0bc809d0ad2 0x5141e4881b0802 0x13343a083ed0a36)) (q (w 0x1ccc345806b00a2 0x26c13980030e72 0x14ac07a80010d72 0xa1437a400385d6) (w 0xbac000809b0006 0x31c08140038a56 0xc3a340518152 0xe175852b0002))) (q (q (w 0x1cfa035c367005d 0xc29582eb0002 0x9cc1798a1c8007 0x2761e9880c8137) (w 0x31e4d082270006 0x3ee3a382750e1d 0x15aa081c0bb0cb1 0x40c517413b916e)) (q (w 0x3440a3c9df011a 0x9cc1e980fb04ea 0x268406388870006 0x276113809c81f7) (w 0x31e4d084bf018d 0xbcc48e40fb81f6 0x26c3a041778a36 0x9ec37a801713ee)))) (q (q (q (w 0x3ec437827701ae 0x11b40bb409b85d6 0x286425682bd092a 0x11ec0d0845b04d2) (w 0x27dc39b82730136 0x9ec13b86f5002e 0x27b417580fb01ae 0x84200bc0fb05d6)) (q (w 0x26e4398221143a 0x26c07dc17f0e85 0x934285409b85d6 0x86c39582eb06f6) (w 0xf4c14e81bf011a 0x1d1c3f187df0fb2 0x221c001809b0da2 0xacc15786d88137))) (q (q (w 0x15bc4ac881682ef 0x3a42c885970cda 0x3aa0bec3cb009a 0xaf417882690ae2) (w 0x5040cb834a8327 0xbe40da816d026e 0x205c33c85dd0b6a 0xf2c026817d0326)) (q (w 0x4410280c50e6e 0x1a2c39987390e26 0x11ac158851b0442 0x4600b8177055e) (w 0x23ea0bbc2eb06f5 0x19b43f882bd07ae 0x6542c8859304d2 0x814062818d01d2)))))) (q (q (q (q (q (w 0x41c155872b0362 0x1e841e5804d02ee 0x6fc0088747016a 0x88423584b10642) (w 0x26c00b80030822 0x26e43987e28023 0x221c17580fb0022 0xfdc1fc80128023)) (q (w 0xdc1d181b48027 0x24da0bbc0390066 0x3b20bec92d101e 0x14a40d583a50752) (w 0x18ac3ff89e1087a 0x194c32586350aea 0x125421684d30c92 0x636235874103a2))) (q (q (w 0x64e024804d1131 0x12c429582f10319 0x1ae428d8221002e 0x65c0c9418d855e) (w 0x11ac110820d036e 0xeb427f844a8337 0x36607080d90356 0xe7c0c5801d0761)) (q (w 0x15fc40c85a311da 0x3640b681b5032e 0x135c09b81410336 0x1fc42c0858505f2) (w 0x126c29385dd0b6a 0x19e433886750922 0x63447d89bf0fd2 0x5f415786b90e66)))) (q (q (q (w 0x11ac25882b102ee 0x146c00b80030822 0x3ec00882870442 0x76443887305d6) (w 0x1b4206cc641127d 0x443a3828708be 0xce44b64011803a 0x640da84d9009e)) (q (w 0x16d4306862d0b0a 0x14a433586650cce 0x18ac0e64019892a 0x10bc324864b0906) (w 0x8844d9849d123e 0xb0c2bf85b7057e 0xfc41f4801d8582 0x1254399846f0032))) (q (q (w 0x1ec48885790e82 0x33c0ca81a500f2 0xa1c4fa826b04d2 0xaf4110851b0d72) (w 0x4400b82af0562 0x2f4159867e8033 0x1e40aa805301f2 0x32c0d281a306a2)) (q (w 0xa1c1358269019e 0x64018867b07a6 0x660088003057a 0x52c01980370369) (w 0xbe426c811d0106 0x19b42ee85b50b0a 0x12cc32f866b0cce 0x146c2948221123a))))) (q (q (q (q (w 0xce24a87408063 0x44c03380ff0c49 0x1cda027c24d0232 0x13c1f1803108e6) (w 0x574389824d0206 0xacc0df80330db2 0x28c415782b1053e 0x5c00184110032)) (q (w 0x6415786f48033 0x5f423987928033 0x6438082210063 0xe841d840198a36) (w 0xfc419188ed0aba 0x136402481930afe 0x16144a381b51276 0x199c2da860d0c5a))) (q (q (w 0x20e237866b0cca 0x23b4038804901c5 0x66406285a50b4e 0x18b40ca893b04e2) (w 0x19ac33280830aea 0x78439b407188de 0x247c1ee4083802e 0x165c31585851276)) (q (w 0x9c406280e30b26 0x111c00b8083032a 0x124399846f0442 0xb9c09886328107) (w 0x13c4ab8161087a 0x2a405983a9074e 0x740248083014a 0x253429483e307d2)))) (q (q (q (w 0x1a2c17b86d900e2 0x104423787330d1a 0x88422380170006 0xb0415e851b0566) (w 0x6fc17882b10586 0x440198741057e 0x138c4c140838032 0xcf409b82c88167)) (q (w 0x19942ee85ed05f2 0x4dc02840cb8cd6 0xfa42fc88190abe 0xe0c1c680cb0a52) (w 0xc7c05988d102f2 0x12bc00b83cb009a 0x884237891d0966 0x1cdc05981830a36))) (q (q (w 0x111c399868b0e82 0x4400c80830066 0x146c1108031055e 0x1d1c008c873110e) (w 0x191c02986ba8033 0xa1c09d80f90026 0x142c0ae83d30d5a 0x20f41bd859f0362)) (q (w 0xc17586d10032 0x158400c40138022 0x46008870f0026 0x1ae41e9828708fd) (w 0xc04e86b88027 0x6600880030026 0x101c0b081cf01e1 0xfe403484230856)))))))) (q (q (q (q (q (q (q (w 0x1a344758789072a 0x64414981108063 0xf02019c0990046 0x146201803104c2) (w 0x1bdc312839b0065 0x34c0b08079045e 0x14410282df05c2 0x9341e784030062)) (q (w 0x1b64158871312fe 0x442a782b30d1a 0x44a018c2270006 0xcb407e81510056) (w 0x1a4277836d045e 0x1e24253839507f2 0xafc0df88eb0c82 0xce346854f057a))) (q (q (w 0x13a028c5ad0365 0x1fc02f802307c6 0xe6c12080630132 0x1a3442a86bb02c2) (w 0x25fc17b86d90066 0x35c001854f0566 0x4400c803108ee 0xc614385188033)) (q (w 0xb6a00cc2af0031 0x24a426f403388ee 0x4400c805f8822 0xbbc50e40118006) (w 0xe940ca84a48033 0x14a447c81750752 0x1ffc2c089fd087a 0x19d42ee85750c56)))) (q (q (q (w 0x205c17a86790ce2 0x10b41578019137e 0x4400b844708c6 0xc7200cc4950a36) (w 0x18ac3d889cd0a06 0x19e433885cb0fe2 0x1fe18f83cb016a 0x134419182250721)) (q (w 0x42041c43d09a6 0xa1400c409d818e 0x104449440198022 0x118c03f87a08167) (w 0x1fe3db878b0d56 0x31e2cd832f0779 0x23ac320820b0cdd 0x21540b086f7102a))) (q (q (w 0x32e35686bb0472 0x20a063c463018d 0x9743d881750fee 0x170430486290c92) (w 0x148429183fd018e 0x23ec29b84fd09f6 0x8e406582bd00fe 0xbac1bd859f0d76)) (q (w 0x12c400880170822 0x1edc3c5842d08c6 0x2cc10d872b0d5a 0xc04e8747016a) (w 0x7a200bc09d0032 0x1c4c00cc6f70472 0x1e419a84890562 0x83c28c84c705d2))))) (q (q (q (q (w 0x9a4097845b079e 0xbac14280a10342 0x1d0c23d868d0a56 0xabc00b80110006) (w 0x122400c883c80ff 0x1e426382e9090a 0x9a4097845b041e 0xbac14280a10342)) (q (w 0x1f7c23d87470d5a 0x44295801700fe 0x6610887d8802f 0x18200bc09b002e) (w 0xc0088285079e 0x11f42a784aa8007 0xe00180168023 0x14a2008c0110e85))) (q (q (w 0x167a00bc3f1093e 0x10b44d2406185d6 0x154c34d407f91f6 0x26e2a886728107) (w 0x69a04ec4630769 0x27d41a340b3849a 0x32e18a8956818f 0xde2069c2670f01)) (q (w 0x11c405540e188d2 0x9603980248157 0x59a039c4cf0915 0xd1401240e39296) (w 0xc00a86b8804b 0x3441e8814681f3 0x543a38743050e 0x3e607c80030a0e)))) (q (q (q (w 0x134c09b84b30591 0x17bc32682f9067a 0x18c4316838d0bba 0xc7c21e88d10c66) (w 0xe941e1801c825f 0x14a421e83e90752 0x1c42ba862b129a 0x134c17886530c96)) (q (w 0x12540c4846f0562 0x1d1c28384f309e2 0x5434587390e66 0xaf407c827b0442) (w 0xb0416180030a5a 0x7600180150e82 0x13cc1e5804d025d 0x3e413d82210a0e))) (q (q (w 0x1d0424a873708de 0xc00a8747003a 0xf2c1f1837c803b 0xeec0b08737084a) (w 0x1b1422e8741084e 0xe2c13680c70122 0x28423d868d099a 0x1782038c2850342)) (q (w 0x11ec14280710a7a 0x1d1c3a1801d0dea 0x13c427a80150a0e 0x3e429582eb0006) (w 0x9ec13b86f4803b 0x24606886d080e3 0x1b62050c49f0879 0x40c1fe83c70186)))))) (q (q (q (q (q (w 0x2341df8737014a 0xf4400989df0e7e 0x1d143a1828701a2 0x141c27a801d0d72) (w 0xdc22640138006 0x4c39e40378072 0x5400185448027 0xc39e40138026)) (q (w 0x1cf400e87448073 0x11c41bb832a811b 0x2e41978741063e 0xf2c1e7847708fe) (w 0x1cdc37a8743009a 0x23401c85070e7a 0x124c2e240c38026 0x10f400b80a907d2))) (q (q (w 0x18ac3ff83af0756 0xcbc19e85eb0fe2 0xf3c23b847f0172 0x5e402683cb08e2) (w 0x1bd43a1831f0306 0x1ccc39c87410e6e 0x141c02f873d0d16 0xe427884f309ea)) (q (w 0x5e009808d0186 0x1cf400185070021 0x26c2008c017011a 0xcac21e825f0152) (w 0x1fd430f89d500de 0x183c30683810aea 0x51426082ed0c26 0xf2c18f847107da)))) (q (q (q (w 0x1cdc37a873f009a 0x1ccc39c87410e8e 0x13d4038873d0d16 0x44009803909e6) (w 0x68414284c2802f 0xeac23e87430c26 0x1b43a284f50a0e 0xf2c18f83ed028a)) (q (w 0x1cdc39f801d0006 0x5c39e87410e8e 0x4600980d70022 0x4400a80030cb5) (w 0x6544fc400385d6 0x600a80008023 0x2552009c46300fd 0xab43a3401787d2))) (q (q (w 0x17e12686148073 0x10f201cc2b30071 0x5c06584411362 0x24b428d87b6802f) (w 0xaf42a4885280db 0xdb40ee809880df 0xe5c027802b0046 0x5843c4862507f2)) (q (w 0x934031853b0c82 0x1b6442a86bb11d6 0xacc4bf82f70d02 0x6ec038402b8d1a) (w 0x1c608d80e6809f 0x6c07f80250c49 0xa5c36c824d094e 0x6fc15982f70d02))))) (q (q (q (q (w 0xa7c1cc82bd0d1a 0x103420584bd0f12 0xaf42a385430a82 0x1ac43b407f8d1a) (w 0x1ae14286fd031e 0x10c035801f110d 0x47c03880eb014a 0x189408088eb0f12)) (q (w 0x1e403180ff0bee 0xa5c07e868d10aa 0x7e17b81bf057a 0x1a5c06484911099) (w 0x1fc43a888891242 0x1aa046c3c907da 0x1cda02ac06300aa 0x29402a8887098a))) (q (q (w 0x7c16581fd011a 0x187431085750b0a 0x1a2c39c80030c4e 0x18941e481450e66) (w 0x1e241a980ff0bee 0x1e403d810111d6 0x3f434682f710aa 0x1b640df82bd052e)) (q (w 0xfb40a281330566 0x1bc03f88730e7e 0x7e06b804f053e 0x11f414289850a31) (w 0xd0c1b1866e809f 0x19603282850dfa 0x1d2200fc2af003d 0xbac00f806b812e)))) (q (q (q (w 0x1be3a3801f8006 0x1fe2448209081d 0x8bc1cc802510ed 0x73c03c86410a7e) (w 0x23614b80fd052a 0x156032810900a9 0x3f449f807908be 0xa5c40a81d3039e)) (q (w 0x11842648641052a 0x1bc15e82eb06f6 0x222a00fc01f0d5a 0x14e43e54065830a) (w 0x129c012801a80df 0x14ec3c486250732 0x1a0435d88eb0c82 0x1a3436c824d05c6))) (q (q (w 0x18401c82f7055e 0x205404680d88037 0x1ab437782e311d6 0x18417b80390036) (w 0x14a427c85b08037 0x1540228886811b 0xa5c39f87890c4a 0xac475853b0c82)) (q (w 0x93417186bb10b6 0xabc34687450db2 0xe417b801b003e 0x15449f401b80c2) (w 0x19044758815052e 0x1ab417186bb10b6 0xbdc03080390dde 0x16a4443401f8036))))))) (q (q (q (q (q (q (w 0x6e00d8747003e 0xc00d85110e91 0x7e0c389c88037 0x196c015c01b0e79) (w 0x1cf201cc01b05d6 0x9c08840458cb6 0xc3ba40278052 0x15617182cd0fce)) (q (w 0x19b44fc897b11f5 0x14042d840a58c6a 0x1f2400d86d28153 0x73c3a640b98006) (w 0x19740f440c38f36 0x190435f40c983a6 0x39e1e880f68197 0x3ae11182171031))) (q (q (w 0x1cc207cc8370a51 0x1dcc2a38a0d0002 0xcc28c4103941e 0x1dda019c28707a2) (w 0xcc35e40018002 0xc5c487411b838e 0x47e00a842d08ce 0x72a097c17309dd)) (q (w 0x4c60ba81851046 0x1dac37c811b0e61 0x46e3b287730ede 0x4c44118043025d) (w 0xee4220848d0942 0x15f43fa8465085a 0x220c51b860f0ee2 0x2d418f83ed0002)))) (q (q (q (w 0x1db43b787750e62 0xf3c3b2876b0d7a 0x11f428c83c507a2 0xa1408dc7730236) (w 0x46c1438800825f 0x1cc43b7812f0df2 0x2bc30883b28237 0x2be1f985290cd2)) (q (w 0xca081c1030235 0x17d402e411b8aa2 0xc140b282d080bb 0x3fc31d412f861a) (w 0x93408c811300ce 0x1184264824d019a 0x1254236843c819b 0x4ce06181148263))) (q (q (w 0x4c209bc54b0a85 0x151c01941318c5a 0x1f8400187708277 0x51611a83048283) (w 0x51e28e83e70a51 0x151c00d80330d99 0x52e3e180030fc2 0x30c0e7810b03d1)) (q (w 0x14ec30a41518f36 0x556031806705a2 0x1f7a027c2d9009d 0x58637587430572) (w 0xb420b3c2810ee1 0x5b6183830d0492 0x57c3cd82d10289 0x584140814582da))))) (q (q (q (q (w 0x586352814b0ee2 0x5843ac82a50e85 0x52c3b885510fbe 0x58616689708297) (w 0x5ce3ce80df0fa9 0x1f7c3f0817787da 0x1b3400d87710a96 0x1f743d787830d46)) (q (w 0x17a0bcc7c30296 0x1c9c37580bb017a 0xa9415b82b90eb2 0x5f63ef805f8e86) (w 0xa04347417982f2 0xc1c11e82d08307 0x4240614189861a 0xa447a83088213))) (q (q (w 0x3f408780c10efa 0x27e05f8109013e 0x19c168853b0181 0x1c9c04f813300c6) (w 0x1a9415282b70eb2 0x1dc405f81790e86 0x1f0c0be86cd0036 0x7c491409f8fbe)) (q (w 0x8aa00fc5671032 0x1df418140bf831e 0x22dc08982d101fa 0x1bac3ac872702b6) (w 0x1a9415c82a5056e 0x5c414a40c18e86 0x302087c1eb059a 0x1f7c04f80fb051a)))) (q (q (q (w 0x1dc400d87c2813f 0x552060c09f0d9a 0x1f0a089c24d0d4a 0x3042a587e102ee) (w 0x1b343d787830d46 0x52c3ee87df013e 0x1bac0c18726813f 0x1a940bf82b9056e)) (q (w 0x27e04f87df0e86 0x1c9c0c4810d0185 0xa9415b86eb0eb2 0x1d0c352817f0572) (w 0x2292060c7df013e 0x6c0b341558c22 0x232060c0c10f86 0xa52046c6690c62))) (q (q (w 0x1a8c0b94167859a 0x52c3ee87af0f06 0x152c3f0809f07c6 0x27e07d87df0182) (w 0xadc39386a50dbd 0x1bac0ad82a50eb2 0x1d0c0bf87df0572 0x50204fc09f0d9a)) (q (w 0x27c3e685530a92 0x1d0c28b86cc8183 0x1d6207dc7c30f3a 0xae415286eb0116) (w 0x1dc414587430d4a 0x30407d870b0072 0x1f82060c6cd0fbe 0x27c3e6800308a2)))))) (q (q (q (q (q (w 0x1df44dd40fb8182 0x1d6408980f3051a 0xae415287270dd6 0x1a943ef805f056e) (w 0x30404f87cd0e86 0x9b202fc0fb0ee2 0xf601f803d0502 0x18ec00d863d0cf9)) (q (w 0x140068619007a 0xeaa002c03f001e 0xf1c1f6837d010e 0x11dc02f400d863e) (w 0xf62238226801f 0x17a01fc47b00bd 0x114c02f40878342 0x3060d2805e813f))) (q (q (w 0x17a079c79500bd 0x67402f40fb946e 0x5062f0805e8227 0x17a0a5c4f700bd) (w 0x21f402f412d825a 0x1fe223807e80bf 0x3e2087c447021d 0x125400684fb09fe)) (q (w 0x361f6846d063e 0x106a056c0ad0279 0x1e207cc401023a 0x7b43f581cf004a) (w 0x3f4086877d06d6 0x141b0836900ce 0x1e60028078821b 0x1aea08ec00505a1)))) (q (q (q (w 0x142ad413d800a 0x5ce002820282e3 0x1b7a0bbc0050ed1 0x1432e4179800a) (w 0x5fe002877c82fb 0x1e62079c00501e5 0x143cd418b800a 0x64600287a6831b)) (q (w 0x1ea20c9c0050739 0x140454197800a 0x3c600280f08117 0x102096c0050259) (w 0x1439d4041800a 0x4be002812e8333 0x30a0a6c0050299 0x1406440c3800a))) (q (q (w 0x4ce00281328193 0x5b20a8c00502a1 0x140a2416d800a 0x60e0028182828b) (w 0x4220c4c0050311 0x54c0bf4005800a 0x1e2084c189025e 0xc1c0ff81250126)) (q (w 0xc2a049c2cd140a 0x47414b412f82ee 0x3de02c80f682a7 0x6fa0cdc0030fa5) (w 0x143c0cd419d828a 0xf4406419b84b6 0x76c07e81328343 0x1c8a0d1c17d02fe))))) (q (q (q (q (w 0xca0d2c7d1056e 0x594079419b8336 0x5960d2873e81e7 0x19c03a822b0299) (w 0x28c327818f00ae 0x1840b2824d02b2 0x1b9a02bc0390d92 0x1f4402b80618572)) (q (w 0xa2c18140578e7e 0x42c05f864e80eb 0x9340c680c301fe 0xb3418140a382ca) (w 0x27643aa80a30516 0x59402b876d046e 0x15e39f87d100c2 0x1f44051c2b90e7d))) (q (q (w 0x67c077882e817f 0x13340cd40ef8082 0x1efc02b806e8337 0x66e39f819b0d92) (w 0x59408880c90015 0x193c08e80ca8017 0x594126806700c6 0x5fc16783048193)) (q (w 0x32e0c4814f031a 0x5940f688770191 0x1f3c00e82568193 0x1b220d2c7bf0336) (w 0xc0c431806f80de 0x15c32088dd0346 0x5940d282cd0e7e 0x66c3e7801d0eda)))) (q (q (q (w 0x1844ec87550f7e 0x1ba030c73f0fa2 0x3f40ed811102b2 0x3240bf817d0602) (w 0x934030873f00ae 0x5940d286e70196 0x1f3c00e876d017e 0x27643aa87bf0336)) (q (w 0x1be0ec817c80af 0x15c03781510605 0x18405f86e7059a 0x59400e876d034a) (w 0x1d540cd87cf0f7e 0x434005401d93b2 0x19c0a88119004e 0x2e0b2802900de))) (q (q (w 0x193c00581df0d01 0x59416985f70a76 0x27643aa801d0fa6 0x6340bf86608017) (w 0x5f40f14027829e 0x7742a588d680af 0x19c0058057004e 0xb4c2fb853b0c9e)) (q (w 0x1d540b2801d0fa6 0x257409e401d93b2 0x1d540b2800b003a 0x28c373400b93b2) (w 0x2e1fd87d10016 0x27ea00ec1d302cd 0x1934090405780e2 0x12c4314862d0cda))))))))) (q (q (q (q (q (q (q (q (w 0x3d405c800080c3 0xdd42244001802a 0xc7c2f4407186e2 0xdc41b7842d08ca) (w 0xc3b340a386ea 0x2fe2a485530f76 0x1eac3c983cb0145 0x28e36180150f4a)) (q (w 0x47c24a813b0f65 0x1edc051837506e2 0x4240df40c98f56 0x1ecc38e82a50aa2) (w 0x1eac08f84950942 0x1eec0018767051a 0x1edc1ba83710192 0x154428f40c98146))) (q (q (w 0xf4435440cb88fa 0x11f406580010233 0x324380828f09ba 0xee43d240018146) (w 0x1c431b862b0f26 0x43d9849508c6 0x1eac3db8015085a 0x1c600687928003)) (q (w 0x2fc00585470f66 0x1ffc06d40a38f4a 0x1b42a886710f66 0x28c3dd80f50a36) (w 0x5405f800b07da 0x401f851f0f4a 0x19b403640a38f56 0x252c2a5861b0f76)))) (q (q (q (w 0x2c00d83ed0ece 0x2c3d283c9017e 0xb943dd406d817e 0x1ecc30480fb0cda) (w 0xfb43c9800d1106 0x41b98375002a 0x2a05fc0b50a32 0x1e9405f80c9879e)) (q (w 0x1b0c3d5806d0a32 0x401f80150146 0x25ca036c7b7050a 0xdcc1ba836f0a36) (w 0x20cc04f82688147 0xb642a58083017f 0x20c038800a8107 0x11bc05187bb0f4a))) (q (q (w 0xabc3b387ab092a 0x1b43808001002a 0x3c08c4071850e 0x1d9c2a888028107) (w 0x3c04187bb0006 0xa1c00080710f66 0x71c3d240018f6e 0x1eac00086c30f26)) (q (w 0x2a000c06d0e02 0x58c005406d8a92 0x28e2a9800a80e3 0x2a065c3d30015) (w 0x57400540db8aaa 0x3ee1fc800a81eb 0x2a08cc4050015 0x5a4005411f880e))))) (q (q (q (q (w 0x55e0ab800a82b3 0x2a0aec16b0015 0x1264032400b8856 0x3be14480ee80cb) (w 0x232055c0010155 0x439c408d892a 0x1adc00d87168003 0x596006876482c7)) (q (w 0x31404088a304d9 0x15d402480e901da 0xb5c0bf40498b6a 0x5da040c307061a) (w 0x42fc416782ba 0x5ae00085de82d3 0x37a0bec0011031 0x406e40df8002))) (q (q (w 0x66e000889e81bb 0x5220d2c0010639 0x42e741498002 0x2560008094834f) (w 0x5a0d5c0010b89 0x448540178002 0x3ae00080ea835b 0x7a0d7c0011255)) (q (w 0xa1c35e40018002 0xc140ae811c803f 0x81c03c41898312 0x46416c81368363) (w 0xadc0c18720826f 0x15443e382b90dca 0x57403c41b38e7a 0xd3c25441b782ae)))) (q (q (q (w 0x49c0d841bb868a 0x2260f681e50112 0x49e08c80c90779 0x2ee05e80bb0ba1) (w 0x2f60bb88cf0325 0x125404681551121 0xf241f680b50302 0x1954452408d84f2)) (q (w 0xfb405a889109fa 0x14ec2e841558792 0x64e12681ed00ce 0x93407f810d0ba1) (w 0xc0c2868308821b 0xb2037c06f02a2 0x1ba086c101021a 0x2343ed406f859a))) (q (q (w 0x1c4411f87e501f6 0x257408e8193046e 0x3ec320802c81f7 0x4443a480bb0da6) (w 0x4740c9829903b6 0x1f9c126806f12ba 0x1be08680c30f92 0x1bc1b4869d0059)) (q (w 0x1f9c04687c880df 0x1f943a487db0e22 0x174401680f1031e 0x3fc08081cf004e) (w 0x48c0c6810b0da6 0x2cc0ad80c300e2 0x1e2013c06f049a 0x7b40e783630132)))))) (q (q (q (q (q (w 0x1744014836b0046 0x1a408a80ff01fa 0x18c0a94029849a 0xa401681010266) (w 0x1bc0d18027000a 0x28c0c44005803a 0x1d7c00286f0803b 0x1615282b90c5e)) (q (w 0x9e13e808701c9 0xc9a014c2310081 0x14540e5402d86a6 0x21ec0bb82fb00b2) (w 0xa0c43840638506 0x34407b80bc80d3 0x1a40cf80410506 0xa4077406380c6))) (q (q (w 0x99443680788053 0x1a40cf8063019e 0x1640de812e80df 0x1a401480630506) (w 0xa0c037802901ce 0x1640bb826e8053 0xa601482830372 0x20bc014804101cd)) (q (w 0x1d22014c28301a2 0xb340df40598006 0x1c5a031c2a50606 0x1544034c72d0006) (w 0x11f4394406f8a8e 0x1cac093851f001a 0x1c94390871b007a 0x1cac00680ca8133)))) (q (q (q (w 0xfc04185190e52 0x1c6c39087250132 0x28c0344083851e 0x32c28c806980da) (w 0x2ce01487168133 0x3438d40bb8006 0x151c39480bd8e42 0x264001872d0106)) (q (w 0x2cc3958725051e 0x1cb428480828133 0x1ada041c0990176 0x2f404cc7290066) (w 0x1462059c7250e56 0x32c266828d12fa 0x26435b80830166 0x146416c80be8177))) (q (q (w 0x92a05ec0cb051a 0xc34183800b0402 0x1cb428d852907c6 0x11143168665017a) (w 0x56405d813f0e26 0x125417b8717051a 0x2cc065872508de 0x1bcc3958099099a)) (q (w 0x20e39086b70106 0x1c8438d800d0e49 0x20c395806f0e52 0x1c82034c08300d2) (w 0x20e03480d702c6 0x1a439081c70e25 0xa2c09c40998e4a 0x2ee04c871a8167))))) (q (q (q (q (w 0x28c06480b30de6 0x20a05ec7290106 0x223c39640bf8502 0xee427d8629024e) (w 0x1a43898721100a 0x1c9424a803f08aa 0x32428c80990de6 0x2f405f80830146)) (q (w 0x372041c72b0e36 0x24ec2228923028e 0x1fbc31587ff07ea 0x25204cc49508e6) (w 0x3439040958922 0x1c6c39580830e4a 0xa2c508871e817b 0x58c05d86f31046))) (q (q (w 0x35c05e87210036 0x6d205dc72b00d2 0x24844a6849101d6 0x1a5c2b7861f01f2) (w 0x165433687f10ffe 0x3a42c885930b2e 0x31438d8473009a 0x7ac42186f3032a)) (q (w 0xae40df86d70256 0x284401d8015016a 0xa04396851b0e26 0x58c1e483ed0a96) (w 0x35c38c86870e42 0x1ca4395808300d2 0x21a034c0bb00de 0x9a2037c19511ee)))) (q (q (q (w 0x66a008c05f0022 0x55c0b84083810a 0x21606d8307060a 0xc3205dc3f10c2d) (w 0x20c26840bd80e2 0x28400b408389a6 0xc0a050c4ff0742 0x57c12182c911be)) (q (w 0x8740e240bf80f6 0x33e1f283aa8187 0x6ba068c3ff131d 0x34404183310bca) (w 0xb1c25882c51136 0xde283842d006e 0x1892041c2a50db1 0x8c08b40db854a))) (q (q (w 0x21d41b481050382 0x78c0dd84a900ee 0x19c0c7834303ae 0x13341488a11046e) (w 0xd0a011c0db0516 0x8dc033818f11c2 0x36c01182a700d2 0x1e4ed80070012)) (q (w 0xda004c0a30179 0x18d4336864d135a 0x18a431687330e92 0x118c24a89fd054a) (w 0x654014805a8047 0x27e416282c7017e 0x2431a866d1136 0xde3a485070516))))))) (q (q (q (q (q (q (w 0xdc32489ad0e6d 0x5d400384950e92 0x1a411b80090046 0xbac14582a70106) (w 0x277408382a50352 0x1a411f8a04800f 0x154415482bb037e 0x1cf43a0800d0e8a)) (q (w 0x284439740098e8e 0x2436c81450306 0x1cf400687450aa2 0xa04004c7470e82) (w 0x144c00480c88047 0xb540db830c806f 0x5c418280a30502 0xef428c811f12fa))) (q (q (w 0xa04004803d0146 0x2639e801b0e62 0x15442a380590e61 0x1b4006874480b3) (w 0x16e39e874700b2 0xa1c03bc14b0a31 0x28c39840838342 0x1d143a4800d0006)) (q (w 0x1cf4041805900b6 0x1663a087370e8e 0xa04398405b87a2 0x8fc03440838036) (w 0x1ae4041873c817b 0x1cf400d86b88107 0xdc39840bf87a2 0x20a05fc737017e)))) (q (q (q (w 0x1cc202cc0bf00b2 0x8c09b802b8056 0x1ae2015c7370056 0x1cc2015c02b00b6) (w 0xac3a480030046 0x2844a180168047 0x17ac3f8862b0c86 0x1c4005837f067e)) (q (w 0xf8c1f883f30db2 0xf2c18f87330d16 0x1992005c04d08e2 0xdf429484ff0262) (w 0x5e18f851b092a 0x5c3a28009001d 0xf2c3a385190016 0x1cc401180a30e7a))) (q (q (w 0x16401587490006 0x16c35c87410352 0x1d240018731006e 0x1c0a040098056) (w 0x2bc36c808b0e5e 0xc7c3a3851b092a 0x16c35c83cb0e82 0x1cc401180a30e7a)) (q (w 0x16401587490006 0x2ca003c0090dea 0x1bd40038745006e 0x1cc401180a30012) (w 0x1cdc01587490006 0x261f68528800f 0x1b02005c18300d1 0x15443678017801a))))) (q (q (q (q (w 0x1b1c35e86cb0322 0xbac00382b90d66 0xde17f81e88047 0x1f1202cc0030edd) (w 0x52426a405b8366 0x1600280968107 0x1a2045c52112a5 0x73c034409783c6)) (q (w 0x2be25a86ce8143 0x1f8a059c97d0295 0xa943f140bf8572 0x2fc376812b037e) (w 0xe405740bf8e8a 0x49a057c0bf0ee6 0x8f403440bf88aa 0x3760f4806881b7))) (q (q (w 0x1a2073c23700d1 0x8b4034406780ce 0x3be0ed806881d3 0x1a2078c8eb00d1) (w 0x5fc03440f782f2 0x34e069806881f3 0x1a207dc18b00d1 0x940344047808e)) (q (w 0x3fe1268068804b 0x1a2080c19900d1 0x44c03441058d0a 0x2060408068820f) (w 0x1a2084c10900d1 0x4f403440898112 0x7600e8068821b 0x1c3201bc03700d1)))) (q (q (q (w 0x13c0024069815e 0xcc369404f8206 0x1f6c3d181b3038e 0x5c42a640338e22) (w 0xa044a7828101aa 0x40c0278033015f 0x1b4400d87c68067 0xe4204802a8037)) (q (w 0x4ec26680af0206 0x13e0d4810e8057 0x46c081800300d5 0x1ba2035c02b099a) (w 0xa9400340af833a 0xac03580b881ab 0x40c0e381b28223 0x1e8400384cd0222))) (q (q (w 0x1b42089c06b0da2 0x614044411780d6 0xee4123848d02ea 0x840c886ee8237) (w 0x502010c6310c22 0x26c18280210236 0x1c3c3a387a1048a 0x44408185510226)) (q (w 0x40c0d98117099a 0x3243ec84cd0222 0x44408185510cc6 0xae40034021899a) (w 0x1c15b800a8137 0x40c2a8809b0dc2 0x26e01084cd0222 0x842a88033000d)))))) (q (q (q (q (q (w 0xce26681110206 0x6fc08e815d02d9 0x40c2a880d5010a 0x21601084cd0222) (w 0x1c15c82a5015d 0x133408881030aa2 0xb7427740af8042 0x257c306848d0c3e)) (q (w 0xfb418f8883017a 0x1c02d80b5056e 0x4440818551001e 0x26c1e6851b099a) (w 0x840578033010a 0xc340448304801f 0x12343fa824702ea 0x220c4af80bd0c1e))) (q (q (w 0xfb428d80b5056e 0x40c2a88007063e 0x21404d84cd0222 0x3c01080af0066) (w 0x133408881030366 0x51415c86b2801f 0x8406a81bf000e 0x133408881030aa2)) (q (w 0x40a007c00f00d6 0xac26680b90502 0x69a007c00f00d6 0x862de83ff0a62) (w 0x3dc02780c10081 0xae15b88e503d6 0x1b92019c0f301ed 0x3c37686e9001a)))) (q (q (q (w 0x72020c6ef0dc2 0xadc003401d81ce 0x10400e86ef009f 0x146200ec9db0db6) (w 0x1acc03680cb017e 0x1b7400186f10072 0x34377401d803a 0x1b94370800f0dda)) (q (w 0x1b7200ec6e9003a 0xa2c35980418072 0x10200ec01d051e 0x10614386b30502) (w 0x1b84026809900a1 0x210c0ca80930146 0x195c020867f03d6 0x9e4472837b08de))) (q (q (w 0x1bb400e86d50dd2 0x1b5401586b3001e 0x1bbc003837b003a 0x1f9a015c071003b) (w 0x3b2002c749000a 0x3e2020c14300fa 0xc32026c063056e 0x1461de811f032e)) (q (w 0x72035c0f50039 0x7cc269400b8016 0x1f6146810880e3 0x1bfa042c00f00d1) (w 0x1c3c3848705001a 0x594081406980d2 0x24e00786ce8113 0x41204cc1190009))))) (q (q (q (q (w 0x14ec16f82e1029a 0x6e157801a8137 0xabc155805501e1 0xba057c2eb08c2) (w 0x3641b0802506ca 0x40434082e300a6 0x191c0338005021a 0xc07f850b0136)) (q (w 0x118400d80af003a 0xab415782ab05d6 0x9600787868037 0x112017c00f0d4d) (w 0xe7c067405380b6 0x19e066837a80b7 0x1204dc029021d 0xb8c00240af8a96))) (q (q (w 0x2f616c80048173 0x1205fc2d30009 0x1504002406d80da 0x162a18004819b) (w 0x72067c10b0039 0x56c00e40d581fa 0x3ce0af801c81b3 0x7207ac14f0039)) (q (w 0xedc002401d822a 0x11541de40fd84d6 0x32404c878d0a32 0x11c31d4099850a) (w 0x2640068774808f 0x363b2876f0206 0x125402f84590021 0xa143b781030eea)))) (q (q (q (w 0x11a008c00d0eca 0x118406387fb020e 0x125428d8013010e 0xaf418f8775056e) (w 0x1dbc081800d0022 0x3639882850eca 0x3437c88850e61 0x32c03b801f0023)) (q (w 0xc2009c0110d7a 0x1af4065800f12fa 0x4e00680130022 0x19c1f189070945) (w 0x1dd428d82b900d6 0x1cc408180130f1a 0x4435e800d0df2 0x363b787750112))) (q (q (w 0x112008c0b90199 0x3bc14c400d801a 0xa840034013803a 0x93c013875c803b) (w 0x35c048812c803f 0x11606b80908063 0xa402283d100b9 0x6da014c03104fe)) (q (w 0xc6182830701d2 0xc2022c0f300f1 0x332018c08102ce 0x20c0394047817e) (w 0xbac15e817700f6 0x1dbc01580fa80bb 0x9a403f809e80bf 0x4405c8519052a)))))))) (q (q (q (q (q (q (w 0xc36580cb050e 0x46007805f0072 0x1d5c3a082a50fb1 0x28c02c40118022) (w 0x4a008c01100da 0x39c03a401381aa 0x16605780fa8073 0x15dc38480bb0129)) (q (w 0x9cc14587f10d2e 0x5cc4da83050c3a 0xf2402c813501ea 0xff403e86cb02de) (w 0x1a7c05f8047000a 0x1f041f687410efe 0x1f5c05787d90022 0xa943ab4059801e))) (q (q (w 0x1f643a0805900bf 0x3ec3b740598ede 0x12340ba815480cf 0x33c01b809700d7) (w 0x1e418280a10532 0x3cc07a811d01f2 0x1f4365803b00ce 0x1643e0876f0e82)) (q (w 0x3c3eb87d90022 0xde3ec874100be 0x1d0402f80d901ed 0xa04069405f8fb2) (w 0x1ac06e4067859a 0x28414c80cf012e 0xc0407980f500f2 0xa940df806705fa)))) (q (q (q (w 0xdc02f86cb0076 0x1dbc3a0800f0fae 0x1f6400880590f82 0xadc3ec40118032) (w 0x1f6415c87410022 0x6c00340118e82 0x3c0344019801a 0x3c15b87e28037)) (q (w 0x4a40b94037800e 0x11c0028307060a 0x740df8281017e 0x2a002c019015e) (w 0x1400c800b815e 0x11e15181be803b 0x1663a380af00fa 0xa2c28c80bd01f9))) (q (q (w 0x173436883d9015e 0x1643e386d10032 0x1400c801d0e8e 0x5e00b8092803b) (w 0x6400382b90015 0x7c2002c01d000a 0x5aa005c0a30196 0xb242f184010aca)) (q (w 0x11b43d040198622 0x30c00c401d8022 0x188c326833b00b6 0x12cc25785ef0c22) (w 0xa6c1e386310c5a 0x1e2c3e3831f00ca 0x27400e81850932 0x4401b80050712))))) (q (q (q (q (w 0xf449480508033 0x34015828b0146 0x1e82015c0050006 0xaa00cc0070032) (w 0x28c3878141056a 0xc00680070032 0xae00382b7000a 0x17c436880b30015)) (q (w 0x6a401b84cd0f42 0xc00680190056 0x2e0278007000a 0x5f200cc4b50035) (w 0x6944e6401b81a2 0xae2e587f10c56 0xde05a86790ce2 0xf60768785067d))) (q (q (w 0x210c01c81250089 0xe60df80550716 0xf602581430079 0xdc16382c50035) (w 0x540028011049e 0x123c01e80390792 0xc7c1c480e1092e 0x118c006828b0f42)) (q (w 0x1e2c35584b10022 0x2d4002803b0792 0x25dc00580070da2 0x6400887c70da2) (w 0x6e00280850006 0x2d42f9802b0bd5 0x10c04381c88057 0xc7c1c4802b067e)))) (q (q (q (w 0xf2401d87a1003a 0x1e2c3e386d1003e 0x1c00d803f0d56 0x4407380850516) (w 0x14001800d0016 0x38a00dc70f0032 0x164c30e867100ae 0xfb428d81c30aee)) (q (w 0x1c4299401d8792 0x15c020849d0002 0xc8c1cf83a1006a 0x18b42c28439061e) (w 0x257c047866d0aea 0x19ac332866702aa 0xf2401d80b50cbe 0x1428d80230012))) (q (q (w 0x600a8011092a 0x1bc072401f8f2e 0x26b432481d50c6a 0x5424a80050962) (w 0x752011c01108da 0x400f8023004e 0x34042828b000e 0x6c00c80050006)) (q (w 0x22c0f9891e8003 0x15c02081ab08ae 0x10e4191839f0742 0x15d42c2818702f6) (w 0x5544af808f0cda 0x5432f866b0cce 0x241e4803b016a 0x1c1435a8495000e)))))) (q (q (w 0x404286fb0d06 0x4400c801b0a36 0xc0064001800a 0x28c14080308013) (w 0x14001800d0016 0x4e00980f88033 0x94c0d584af0241 0x54336850504a2)) (q (w 0x10fc316864d0c52 0x7e008846f000a 0x172c31680a904b9 0x1254294866b0cca) (w 0x8e002851b0022 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,794664),(1,1040449),(2,126),(3,52),(4,1572991),(5,45),(6,1572928),(7,241),(8,100),(9,544751954966968745270758965276),(10,974901),(11,5608373203892972462104),(12,96),(13,8322293800),(14,52251047520105391841304800945694803015338435735363167275865767942),(15,747942390447512090611709860169039928084520031672112037892),(16,519972560624373212526102610897701255118854),(17,309519165370202322280466645012),(18,917571),(20,869278850386722918),(22,507580806205859733602679439364),(23,917511),(25,869297542688194604),(29,572019281593049113),(34,869290396399943708),(35,12482682909),(36,8782738951750948502671774907006993),(38,7121271962754857541685),(41,917588),(43,519997982211214556927826553360643860406292),(46,157163362725891518237399724932567389076622725044936518876809854982),(48,3980855901653232607363856777873601708385705990),(49,7121271971551084781621),(51,106115422748716),(70,309519165702428380784952156185),(77,106115422691431),(82,124828379849053817872900197),(85,8458014897930269614547881758629894),(86,693275741697817796392014520342),(96,11745419366),(108,106113677860892),(109,106114751537196),(111,172884213875435734259517426033762584698886),(117,2292174755704602402217194485432326),(120,129205368479788),(122,106113677910044),(123,869297543158374444),(170,309517654397525850770360270873),(176,12953542806),(180,1783483732595408962),(190,262470491963644309505084358662),(214,277330608654923735874344075280),(223,1523770),(225,309514329408669446731498463249),(227,3726625148993387438105),(234,12482936885),(245,12953542822),(291,13134545706773861965860),(354,14093884494345543311407),(355,14093884494344469569567),(496,107599010140683813456879657),(593,309521886228262389717431394345),(624,12483272757),(664,14093884496544902397999),(699,1032469801304868079467978063892),(720,128657491853396),(734,14093884494344469831742),(776,3514709),(790,3449189),(822,3383679),(842,14647012061241271173124),(1018,3481957),(1020,3514649),(1027,693275741697817789794676277265),(1050,15975132598552018321428),(1056,257522056795314166893839196185),(1057,106115422945430),(1130,2109509264084285687177835008262164),(1133,121510733267131),(1164,693275741697817784297118154772),(1168,12544222869320035377172),(1169,13134590746069945851940),(1181,13134568226422339739683),(1199,309521886043776930733535469588)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296123 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x257a000c0010031 0x146c008849f0646 0x1382013c019000a 0x14001800d01ee) (w 0x3406c800b000e 0xae400b80050006 0x5e00880070032 0x6b420f813500cd)) (q (w 0x19c400e853107fe 0xbc01384930c3a 0x5540df8577004a 0x2d413c81c70386) (w 0x5c15283c9011a 0x3400380150302 0x4428d83ed0002 0x1400180190016))) (q (q (w 0x2484491817c802f 0x7616282c7100e 0x16f416282c700b9 0x2ac15e861d0ce2) (w 0xa406d87a10606 0x1c00a801b0022 0x1e2c35582810032 0x1b4406c80f7037e)) (q (w 0x14001800d002e 0x29431440258016 0x1c0c087a1048e 0xa0400c80110036) (w 0x36407b81bf0a4a 0xc00680170da2 0x1e82013c0050016 0x640138025078e)))) (q (q (q (w 0x15c0104025802e 0x184c2c986710092 0x148c1f289210aee 0x442378181002a) (w 0xc00686ab0502 0x9e405a83c9000a 0x5c00d8007004a 0x1fe448c40218032)) (q (w 0x97446a85c901d6 0x9e13c81690d2a 0x7c31985031069 0x10bc290848f1246) (w 0x6540628021004e 0x6040df81eb1086 0x343c586ab0502 0x9e405a80050006))) (q (q (w 0x1c42083250646 0xf2400b801b08de 0x7e0088019004a 0x1fe430887f50039) (w 0x17042e485c70cda 0xc8c00f824f04ba 0xf2405a82791082 0x54355878b004a)) (q (w 0x11bc00280070302 0x6400b801b0022 0x11c04d8032802b 0x14001800d0da2) (w 0x2c0038015002e 0xa8c0b081be803b 0x15dc2c980ad018a 0x2dc00e83c904f2))))) (q (q (q (w 0xc006801507de 0x6c0038181000a 0x1f8c0088019002e 0x1a001c017001e) (w 0x36407b800303aa 0xc363400d8016 0x114026400d801a 0x3d40098062801f)) (q (w 0xb340f580c1001e 0x1c14082a5037e 0x4e1f1800f8016 0x3c449d802d0b41) (w 0x29c058862d11b6 0x6fc0118665059a 0x128c0c08529001e 0x1254237803b054a))) (q (q (w 0x1a6402980df000e 0x3400580030026 0x64002851b0022 0xa94030400b8002) (w 0x14c003849507c2 0x141c28d80030d32 0x2c0088467000a 0xc3e382eb0002)) (w 0x1400480030ef2 0xc3e380070572 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  intro h30 h64 h91 h100 h107 h122 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296123 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1163 71),Z2392,Z3689⟩,⟨(R u7 Z342 7),(R u124 (R u91 Z1427 91) 124),(R u37 Z2703 37),Z3898⟩,⟨Z635,Z1652,(R u57 Z2927 57),Z3988⟩,⟨Z879,Z2022,Z3385,(R Z4092 u114 114)⟩⟩,⟨⟨(R u65 Z62 65),Z1200,Z2468,Z3761⟩,⟨(R u65 Z424 65),(R u30 Z1505 30),Z2771,(R Z3928 u114 114)⟩,⟨(R u7 Z725 7),Z1728,(R u57 Z3116 57),(R Z4008 u106 106)⟩,⟨(R u91 Z952 91),(R u57 Z2074 57),Z3488,(R (R Z4112 u100 100) u126 126)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1224,(R Z2565 u58 58),Z3801⟩,⟨(R (R Z490 u90 90) u106 106),Z1562,Z2841,(R Z3948 u100 100)⟩,⟨Z775,(R u37 (R Z1888 u5 5) 37),(R (R Z3259 u123 123) u125 125),(R (R Z4028 u90 90) u114 114)⟩,⟨Z1017,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3563,(R (R Z4134 u106 106) u114 114)⟩⟩,⟨⟨Z285,(R u91 Z1373 91),Z2647,Z3874⟩,⟨Z564,(R u91 Z1591 91),Z2894,(R Z3968 u100 100)⟩,⟨Z799,(R u101 Z1933 101),Z3322,Z4065⟩,⟨Z1115,(R u101 Z2317 101),Z3632,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z1171 71),Z2418,Z3707⟩,⟨(R u71 Z362 71),Z1437,(R u101 Z2742 101),Z3902⟩,⟨Z679,(R Z1656 u94 94),(R u124 (R u122 Z3089 122) 124),(R Z3993 u114 114)⟩,⟨Z887,Z2028,Z3424,Z4096⟩⟩,⟨⟨(R u65 Z69 65),Z1205,Z2486,Z3775⟩,⟨Z444,(R u30 Z1510 30),(R (R Z2800 u114 114) u126 126),Z3932⟩,⟨(R u71 Z740 71),Z1735,(R (R Z3179 u58 58) u64 64),Z4013⟩,⟨Z970,Z2135,Z3506,Z4119⟩⟩,⟨⟨Z158,Z1228,Z2615,Z3826⟩,⟨(R (R Z519 u27 27) u43 43),(R Z1574 u27 27),Z2857,Z3953⟩,⟨Z779,(R u101 Z1895 101),(R u124 Z3296 124),(R Z4033 u90 90)⟩,⟨Z1021,Z2236,Z3569,(R Z4139 u106 106)⟩⟩,⟨⟨Z293,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2653,Z3878⟩,⟨Z570,Z1603,Z2908,(R Z3974 u114 114)⟩,⟨Z803,(R u101 Z1939 101),Z3327,Z4069⟩,⟨(R Z1126 u94 94),Z2335,Z3652,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1177,Z2435,Z3713⟩,⟨(R u71 Z367 71),Z1447,Z2755,Z3909⟩,⟨(R Z699 u94 94),(R u37 (R u1 Z1672 1) 37),(R u124 (R u122 Z3093 122) 124),Z3998⟩,⟨(R (R Z914 u90 90) u114 114),Z2033,Z3432,Z4102⟩⟩,⟨⟨Z88,Z1213,(R u57 Z2497 57),Z3782⟩,⟨Z454,(R u30 Z1515 30),Z2811,Z3938⟩,⟨(R u71 Z749 71),(R Z1787 u43 43),(R Z3232 u64 64),(R Z4019 u90 90)⟩,⟨Z992,(R Z2142 u58 58),Z3512,Z4123⟩⟩,⟨⟨Z164,(R u57 Z1244 57),Z2626,Z3830⟩,⟨(R u107 (R u91 Z529 91) 107),Z1582,(R Z2880 u64 64),(R Z3958 u126 126)⟩,⟨Z788,(R u101 (R Z1904 u69 69) 101),(R u124 Z3308 124),Z4055⟩,⟨Z1054,(R u124 (R u107 Z2259 107) 124),Z3613,(R Z4151 u126 126)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2663,Z3882⟩,⟨Z586,(R u30 Z1609 30),(R u57 Z2919 57),Z3979⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1971 7) 37),Z3337,Z4074⟩,⟨(R u7 Z1135 7),Z2346,Z3658,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1191,(R Z2456 u64 64),Z3756⟩,⟨Z386,(R (R Z1497 u94 94) u125 125),Z2766,(R Z3921 u106 106)⟩,⟨(R Z704 u94 94),(R u101 (R u65 Z1698 65) 101),(R u124 (R Z3103 u123 123) 124),Z4003⟩,⟨(R Z943 u27 27),Z2053,Z3437,(R Z4107 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1220,Z2557,Z3787⟩,⟨Z460,(R u30 Z1519 30),Z2824,(R Z3942 u90 90)⟩,⟨Z765,Z1836,(R Z3236 u64 64),(R Z4023 u90 90)⟩,⟨Z999,(R u107 Z2205 107),Z3545,(R Z4129 u126 126)⟩⟩,⟨⟨Z184,(R u30 Z1300 30),(R (R Z2641 u113 113) u123 123),Z3861⟩,⟨Z557,(R u91 Z1586 91),(R Z2885 u64 64),(R Z3962 u90 90)⟩,⟨Z795,(R u37 Z1908 37),Z3317,Z4060⟩,⟨Z1103,(R u37 Z2281 37),Z3617,(R (R Z4156 u114 114) u126 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1408,Z2680,Z3886⟩,⟨Z598,(R Z1631 u64 64),(R u57 Z2923 57),Z3984⟩,⟨Z868,(R u101 (R u71 Z1997 71) 101),Z3353,(R Z4085 u106 106)⟩,⟨(R u7 Z1146 7),Z2370,Z3665,(R u7 Z1146 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1165 71),(R u107 Z2409 107),Z3690⟩,⟨(R u7 Z343 7),(R u91 Z1428 91),Z2722,Z3899⟩,⟨(R Z647 u69 69),(R Z1653 u94 94),(R u57 Z2928 57),Z3989⟩,⟨Z880,Z2023,Z3386,Z4093⟩⟩,⟨⟨(R u65 Z63 65),Z1201,Z2482,Z3762⟩,⟨(R (R Z436 u89 89) u105 105),(R u30 Z1506 30),Z2776,Z3929⟩,⟨(R u71 Z733 71),Z1729,(R u57 Z3117 57),Z4010⟩,⟨(R u91 Z958 91),Z2126,Z3489,(R Z4113 u100 100)⟩⟩,⟨⟨Z141,Z1225,(R Z2566 u58 58),Z3816⟩,⟨(R (R Z492 u90 90) u106 106),Z1563,Z2853,Z3949⟩,⟨Z776,(R u101 Z1889 101),(R (R Z3260 u123 123) u125 125),(R Z4029 u90 90)⟩,⟨Z1018,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3564,(R Z4135 u106 106)⟩⟩,⟨⟨Z287,(R u91 Z1375 91),Z2648,Z3875⟩,⟨Z567,(R u91 Z1592 91),Z2903,Z3970⟩,⟨Z800,(R u101 Z1934 101),Z3323,Z4066⟩,⟨(R Z1123 u94 94),Z2329,Z3644,(R Z4163 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1172 71),(R u107 Z2420 107),Z3708⟩,⟨(R u71 Z364 71),(R u124 Z1438 124),(R (R Z2748 u113 113) u125 125),(R Z3903 u90 90)⟩,⟨Z680,Z1657,(R u124 (R u122 Z3090 122) 124),Z3994⟩,⟨Z889,Z2029,Z3425,(R Z4099 u126 126)⟩⟩,⟨⟨(R u65 Z70 65),Z1209,Z2487,Z3776⟩,⟨Z450,(R u30 Z1511 30),(R (R Z2804 u114 114) u126 126),(R Z3935 u126 126)⟩,⟨(R u71 Z742 71),(R (R (R Z1759 u100 100) u106 106) u114 114),Z3211,(R Z4015 u126 126)⟩,⟨Z973,(R Z2138 u58 58),Z3508,(R Z4120 u114 114)⟩⟩,⟨⟨Z159,Z1231,Z2616,Z3827⟩,⟨(R u91 Z522 91),(R Z1579 u27 27),Z2858,(R Z3954 u114 114)⟩,⟨Z780,(R u101 Z1896 101),(R u124 Z3297 124),Z4050⟩,⟨Z1022,Z2238,Z3570,(R Z4147 u114 114)⟩⟩,⟨⟨(R u7 Z304 7),(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2654,Z3879⟩,⟨Z571,Z1606,Z2909,Z3975⟩,⟨Z804,(R u101 Z1940 101),Z3328,(R Z4070 u106 106)⟩,⟨(R Z1127 u94 94),Z2340,Z3653,(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1182,Z2437,Z3715⟩,⟨(R u71 Z368 71),Z1487,Z2758,Z3910⟩,⟨(R Z701 u94 94),(R u37 (R u1 Z1677 1) 37),(R u124 (R u122 Z3094 122) 124),(R Z3999 u90 90)⟩,⟨(R (R Z915 u90 90) u114 114),Z2034,Z3433,(R Z4103 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1215,Z2548,Z3783⟩,⟨Z455,(R u30 Z1516 30),Z2815,Z3939⟩,⟨(R u71 Z751 71),(R Z1791 u43 43),(R Z3233 u64 64),(R Z4020 u90 90)⟩,⟨Z994,(R Z2143 u58 58),Z3514,Z4124⟩⟩,⟨⟨Z178,(R u57 Z1245 57),Z2627,Z3832⟩,⟨(R u107 (R u91 Z535 91) 107),Z1583,(R Z2881 u64 64),Z3959⟩,⟨Z790,Z1905,(R u124 Z3309 124),(R Z4056 u106 106)⟩,⟨Z1058,(R u124 Z2268 124),Z3614,Z4152⟩⟩,⟨⟨(R u71 Z320 71),Z1394,Z2666,Z3883⟩,⟨Z595,(R u30 Z1617 30),(R u57 Z2920 57),Z3980⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 (R u7 Z1973 7) 37),Z3338,Z4075⟩,⟨(R u7 Z1137 7),Z2348,Z3660,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1197,(R Z2458 u64 64),Z3758⟩,⟨Z387,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2767,(R Z3922 u106 106)⟩,⟨(R u7 Z713 7),Z1723,(R u57 Z3106 57),(R Z4005 u100 100)⟩,⟨(R u91 Z945 91),Z2057,Z3439,(R (R Z4108 u100 100) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1221,Z2560,Z3789⟩,⟨Z467,(R u30 Z1520 30),Z2829,Z3944⟩,⟨Z768,Z1839,Z3237,(R Z4024 u90 90)⟩,⟨Z1000,(R u107 Z2214 107),Z3547,Z4130⟩⟩,⟨⟨(R Z189 u100 100),Z1302,(R (R Z2642 u113 113) u123 123),Z3866⟩,⟨Z558,Z1588,Z2887,Z3964⟩,⟨Z796,(R u37 Z1910 37),Z3318,Z4061⟩,⟨Z1105,Z2299,Z3618,(R Z4157 u114 114)⟩⟩,⟨⟨Z334,Z1411,(R u124 Z2682 124),Z3895⟩,⟨(R Z620 u5 5),Z1641,(R u57 Z2924 57),Z3985⟩,⟨Z873,(R u101 (R u71 Z1999 71) 101),Z3359,(R Z4086 u106 106)⟩,⟨(R u7 Z1148 7),(R (R Z2376 u106 106) u126 126),Z3666,(R u7 Z1148 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u71 Z1167 71),(R u107 Z2414 107),Z3691⟩,⟨(R u7 Z344 7),(R u124 (R u91 Z1429 91) 124),(R u101 Z2729 101),Z3900⟩,⟨(R Z651 u69 69),(R Z1654 u94 94),(R (R u57 Z2929 57) u58 58),(R Z3990 u106 106)⟩,⟨Z882,Z2025,Z3388,Z4094⟩⟩,⟨⟨(R u65 Z64 65),Z1202,Z2483,Z3763⟩,⟨Z440,(R u30 Z1507 30),Z2783,Z3930⟩,⟨(R u71 Z736 71),Z1732,(R u57 Z3118 57),(R Z4011 u114 114)⟩,⟨(R u91 Z961 91),Z2128,Z3500,(R Z4114 u106 106)⟩⟩,⟨⟨Z155,Z1226,(R Z2567 u58 58),Z3820⟩,⟨Z493,Z1568,Z2855,Z3950⟩,⟨Z777,(R u101 Z1891 101),(R Z3262 u123 123),(R Z4030 u90 90)⟩,⟨Z1019,Z2223,Z3566,(R Z4136 u106 106)⟩⟩,⟨⟨Z289,(R u91 Z1384 91),Z2650,Z3876⟩,⟨Z568,(R u91 Z1597 91),Z2906,(R Z3971 u106 106)⟩,⟨Z801,(R u101 Z1936 101),Z3324,(R Z4067 u100 100)⟩,⟨(R Z1124 u94 94),Z2330,Z3645,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1174 71),(R u107 Z2427 107),Z3710⟩,⟨(R u71 Z365 71),(R u124 Z1439 124),Z2753,(R Z3904 u90 90)⟩,⟨Z682,(R Z1658 u94 94),(R u124 (R u122 Z3091 122) 124),Z3995⟩,⟨Z891,Z2030,Z3427,(R Z4100 u126 126)⟩⟩,⟨⟨(R u65 Z71 65),Z1210,(R u57 Z2490 57),Z3778⟩,⟨Z452,(R u30 Z1512 30),Z2806,(R Z3936 u126 126)⟩,⟨(R u71 Z746 71),(R (R (R Z1762 u100 100) u106 106) u114 114),Z3229,Z4016⟩,⟨Z974,(R Z2140 u58 58),Z3509,(R Z4121 u114 114)⟩⟩,⟨⟨Z161,Z1233,Z2618,Z3828⟩,⟨(R u107 Z523 107),(R u91 Z1580 91),Z2859,Z3955⟩,⟨Z785,(R u101 Z1899 101),Z3299,Z4052⟩,⟨(R Z1044 u5 5),Z2241,Z3608,Z4148⟩⟩,⟨⟨(R u7 Z305 7),(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2659,Z3880⟩,⟨Z572,(R u30 Z1607 30),Z2910,Z3976⟩,⟨(R u1 Z814 1),Z1957,Z3333,Z4072⟩,⟨(R Z1128 u94 94),Z2341,Z3654,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1187,Z2439,Z3733⟩,⟨(R u71 Z369 71),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2764,Z3912⟩,⟨(R Z702 u94 94),(R u37 (R u1 Z1678 1) 37),(R u124 Z3095 124),Z4001⟩,⟨Z917,Z2051,Z3434,(R Z4104 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1217,Z2551,Z3784⟩,⟨Z456,(R u30 Z1517 30),Z2817,Z3940⟩,⟨Z758,(R Z1814 u100 100),(R Z3234 u64 64),(R Z4021 u90 90)⟩,⟨Z995,(R u107 Z2201 107),Z3515,Z4125⟩⟩,⟨⟨Z179,(R u30 Z1293 30),Z2630,Z3833⟩,⟨(R u107 (R u91 Z538 91) 107),(R u91 Z1584 91),(R Z2883 u64 64),Z3960⟩,⟨Z791,(R u37 Z1906 37),Z3310,Z4058⟩,⟨(R Z1072 u69 69),Z2276,Z3615,(R Z4153 u114 114)⟩⟩,⟨⟨(R u71 Z321 71),Z1405,(R Z2668 u60 60),Z3884⟩,⟨Z596,(R u30 Z1620 30),(R u57 Z2921 57),(R Z3981 u90 90)⟩,⟨Z864,(R u37 (R u7 Z1974 7) 37),Z3339,(R Z4077 u126 126)⟩,⟨(R u7 Z1139 7),Z2353,Z3661,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1198,(R Z2460 u64 64),Z3759⟩,⟨(R u1 Z401 1),(R u30 Z1501 30),Z2768,Z3926⟩,⟨(R u7 Z714 7),Z1724,(R u57 Z3111 57),Z4006⟩,⟨Z947,(R Z2059 u100 100),Z3443,(R Z4109 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1222,(R Z2562 u58 58),Z3791⟩,⟨Z477,Z1553,Z2834,Z3945⟩,⟨Z771,Z1842,Z3246,(R (R Z4025 u90 90) u106 106)⟩,⟨Z1002,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3550,Z4131⟩⟩,⟨⟨(R Z190 u100 100),(R Z1312 u58 58),(R (R Z2644 u113 113) u123 123),Z3868⟩,⟨Z560,Z1589,Z2888,Z3965⟩,⟨Z797,(R u37 Z1911 37),Z3319,(R Z4063 u126 126)⟩,⟨Z1106,(R u101 Z2304 101),Z3619,Z4158⟩⟩,⟨⟨(R u7 Z340 7),(R u91 Z1425 91),(R u124 Z2691 124),Z3896⟩,⟨Z628,Z1642,(R u57 Z2925 57),Z3986⟩,⟨Z875,(R u101 (R u71 Z2000 71) 101),Z3382,Z4090⟩,⟨(R u7 Z1149 7),Z2382,Z3668,(R u7 Z1149 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1169 71),(R u107 Z2415 107),Z3696⟩,⟨(R u71 Z361 71),(R u124 (R u91 Z1430 91) 124),(R u101 Z2736 101),Z3901⟩,⟨Z652,(R Z1655 u94 94),(R u57 Z3010 57),Z3992⟩,⟨Z884,Z2026,Z3390,Z4095⟩⟩,⟨⟨(R u65 Z67 65),Z1203,Z2484,Z3764⟩,⟨Z443,(R u30 Z1509 30),Z2795,Z3931⟩,⟨(R u71 Z739 71),Z1734,(R u30 Z3178 30),Z4012⟩,⟨Z966,Z2130,Z3505,(R Z4115 u106 106)⟩⟩,⟨⟨Z156,Z1227,Z2594,Z3823⟩,⟨Z494,Z1569,Z2856,(R Z3951 u106 106)⟩,⟨Z778,(R u101 Z1892 101),(R u124 Z3295 124),(R (R Z4032 u90 90) u126 126)⟩,⟨Z1020,Z2234,Z3568,(R (R Z4138 u106 106) u126 126)⟩⟩,⟨⟨Z290,(R u91 (R Z1388 u89 89) 91),Z2651,Z3877⟩,⟨Z569,(R u91 Z1598 91),Z2907,Z3973⟩,⟨Z802,(R u101 Z1937 101),Z3325,Z4068⟩,⟨Z1125,Z2332,Z3651,(R Z4167 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1175 71),Z2432,Z3712⟩,⟨(R u71 Z366 71),(R u124 Z1440 124),Z2754,Z3908⟩,⟨Z683,(R u37 (R u1 Z1666 1) 37),(R u124 (R u122 Z3092 122) 124),(R Z3997 u126 126)⟩,⟨Z902,Z2031,Z3430,Z4101⟩⟩,⟨⟨Z87,Z1212,(R u57 Z2493 57),Z3780⟩,⟨Z453,(R u30 Z1513 30),Z2808,Z3937⟩,⟨(R u71 Z748 71),Z1765,Z3231,(R Z4018 u90 90)⟩,⟨Z991,(R Z2141 u58 58),Z3510,Z4122⟩⟩,⟨⟨Z163,(R u57 Z1242 57),Z2619,Z3829⟩,⟨(R u91 Z525 91),Z1581,Z2869,Z3956⟩,⟨Z787,(R u101 Z1901 101),(R u124 Z3307 124),(R Z4053 u100 100)⟩,⟨Z1051,(R u124 (R u107 Z2255 107) 124),Z3610,Z4149⟩⟩,⟨⟨(R u7 Z314 7),(R (R u91 Z1392 91) u123 123),Z2660,Z3881⟩,⟨Z577,(R u30 Z1608 30),Z2911,(R Z3978 u126 126)⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1962 7) 37),Z3335,(R Z4073 u114 114)⟩,⟨Z1129,Z2342,Z3656,Z1129⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1189,Z2444,Z3746⟩,⟨(R u71 Z370 71),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2765,(R Z3916 u100 100)⟩,⟨(R Z703 u94 94),(R u101 (R u65 Z1692 65) 101),(R u124 Z3098 124),Z4002⟩,⟨Z924,Z2052,Z3436,(R (R Z4105 u100 100) u106 106)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1219,Z2554,Z3786⟩,⟨Z459,(R u30 Z1518 30),Z2821,Z3941⟩,⟨Z764,Z1831,(R Z3235 u64 64),(R (R Z4022 u90 90) u100 100)⟩,⟨Z996,(R u107 Z2203 107),Z3519,(R Z4128 u126 126)⟩⟩,⟨⟨Z181,(R u30 Z1299 30),Z2639,Z3854⟩,⟨Z546,(R u91 Z1585 91),(R Z2884 u64 64),Z3961⟩,⟨Z794,(R u37 Z1907 37),(R Z3314 u126 126),(R Z4059 u114 114)⟩,⟨(R Z1075 u69 69),(R u37 Z2278 37),Z3616,(R Z4154 u114 114)⟩⟩,⟨⟨(R u71 Z330 71),Z1406,(R u124 Z2678 124),Z3885⟩,⟨Z597,Z1623,(R u57 Z2922 57),Z3983⟩,⟨Z866,(R u101 (R u71 Z1988 71) 101),Z3352,Z4078⟩,⟨(R u7 Z1143 7),Z2359,Z3663,(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨Z61,Z1199,(R Z2461 u64 64),Z3760⟩,⟨(R u65 Z418 65),(R u30 Z1504 30),Z2770,(R Z3927 u114 114)⟩,⟨(R u7 Z722 7),Z1726,(R u57 Z3112 57),Z4007⟩,⟨(R u91 Z948 91),(R u57 Z2070 57),Z3469,(R Z4110 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1223,(R Z2563 u58 58),Z3794⟩,⟨(R (R Z489 u90 90) u106 106),Z1557,Z2837,Z3947⟩,⟨Z774,Z1844,(R (R Z3258 u123 123) u125 125),(R Z4027 u90 90)⟩,⟨Z1003,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3551,(R Z4133 u106 106)⟩⟩,⟨⟨(R Z191 u100 100),(R u91 Z1372 91),(R Z2645 u123 123),Z3873⟩,⟨Z563,(R u91 Z1590 91),Z2892,Z3967⟩,⟨Z798,(R u37 Z1915 37),Z3321,Z4064⟩,⟨Z1109,(R u101 Z2311 101),Z3620,(R Z4160 u126 126)⟩⟩,⟨⟨(R u7 Z341 7),(R u91 Z1426 91),(R (R Z2696 u100 100) u114 114),Z3897⟩,⟨Z631,Z1649,(R u57 Z2926 57),(R Z3987 u100 100)⟩,⟨Z878,Z2011,Z3384,(R Z4091 u114 114)⟩,⟨(R u71 Z1161 71),Z2385,Z3670,(R u71 Z1161 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
