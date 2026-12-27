import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2376025 : Store4 := (node (node (node (node (node (lf 17314365458) (lf 1414197357364723738) (lf 974947) (lf 136352864600136)) (node (lf 5838725143) (lf 127008023060679) (lf 141304291852480) (lf 5838725143)) (node (lf 106113677910169) (lf 136903762026697) (lf 3375425) (lf 106113677910169)) (node (lf 7449485359) (lf 108203214782563847118798886) (lf 3408249) (lf 7449485359))) (node (node (lf 1188989885655154697) (lf 532543) (lf 7986798679) (lf 1884262)) (node (lf 119309428007049) (lf 1794253) (lf 3211535) (lf 119309428007049)) (node (lf 55528357437477) (lf 6241820749) (lf 3162443) (lf 55528357437477)) (node (lf 26941055115281) (lf 66527500738633) (lf 94568200896536) (lf 26941055115281))) (node (node (lf 3288473609) (lf 140200686117023) (lf 8523833451) (lf 3288473609)) (node (lf 8117414157133615890572) (lf 5704933395) (lf 3490073) (lf 8117414157133615890572)) (node (lf 10847144907794660253730) (lf 140202699612375) (lf 3162463) (lf 10847144907794660253730)) (node (lf 4228177943) (lf 1117020815994978472) (lf 136349911810076) (lf 4228177943))) (node (node (lf 1243008891927830546) (lf 1613893) (lf 115457138711701987074490430) (lf 1243008891927830546)) (node (lf 14966579351) (lf 1761367) (lf 3457321) (lf 14966579351)) (node (lf 8560118009301034107016) (lf 107598678076773038304280644) (lf 3539303) (lf 8560118009301034107016)) (node (lf 66524279021593) (lf 15906480301) (lf 125355869110316) (lf 66524279021593)))) (node (node (node (lf 1351821) (lf 4094009373) (lf 811091) (lf 1736788)) (node (lf 18143619768341) (lf 44535120453701) (lf 3227907) (lf 18143619768341)) (node (lf 864779649745649816) (lf 1117012018962530504) (lf 3522881) (lf 864779649745649816)) (node (lf 12819243183) (lf 130857454854342) (lf 3506553) (lf 12819243183))) (node (node (lf 13490135177) (lf 4362592287) (lf 13872528070710259515496) (lf 139654620758136)) (node (lf 1269787) (lf 5436448837) (lf 3326223) (lf 1269787)) (node (lf 15369314469) (lf 14832853205) (lf 3178833) (lf 15369314469)) (node (lf 106114751783081) (lf 13282196222757368004680) (lf 1245208) (lf 106114751783081))) (node (node (lf 5436219409) (lf 96716463925156082222497824) (lf 1007707) (lf 5436219409)) (node (lf 2080595991) (lf 46734814781461) (lf 3277083) (lf 2080595991)) (node (lf 26940786663461) (lf 6376103969) (lf 3375457) (lf 26940786663461)) (node (lf 1396180759429300246) (lf 7449960491) (lf 109962437656616) (lf 1396180759429300246))) (node (node (lf 1253525) (lf 1459221259950293061) (lf 140754602934462) (lf 1253525)) (node (lf 2214846489) (lf 12618104422856248573974) (lf 3309873) (lf 2214846489)) (node (lf 7181017131) (lf 107598678076771388835266596) (lf 3244399) (lf 7181017131)) (node (lf 12416524441) (lf 69826438324271) (lf 109964048269376) (lf 12416524441)))) (node (node (node (lf 1613989) (lf 1581245) (lf 7852564565) (lf 126458199326806)) (node (lf 10330428896601853558792) (lf 12101532530700077023240) (lf 3350935) (lf 10330428896601853558792)) (node (lf 2617548835) (lf 8255135771) (lf 3227973) (lf 2617548835)) (node (lf 12819226791) (lf 130857387475110) (lf 3416479) (lf 12819226791))) (node (node (lf 11611119757) (lf 516143) (lf 13872528070710259417144) (lf 11611119757)) (node (lf 10404368998033204142098) (lf 7315628109) (lf 3227925) (lf 10404368998033204142098)) (node (lf 1876133) (lf 14832738461) (lf 3375445) (lf 1876133)) (node (lf 797232803100295312) (lf 128108608659625) (lf 94568469331996) (lf 797232803100295312))) (node (node (lf 1543675923) (lf 96718788228421268019740704) (lf 17181802684) (lf 1543675923)) (node (lf 86441664369572614550798358) (lf 12544200348022960848916) (lf 3522847) (lf 86441664369572614550798358)) (node (lf 26940786647049) (lf 1585337443887480864) (lf 3514795) (lf 26940786647049)) (node (lf 4362543129) (lf 130857723322538) (lf 126455112319016) (lf 4362543129))) (node (node (lf 14295474325) (lf 14295867589) (lf 8658083961) (lf 14295474325)) (node (lf 2214830105) (lf 118761685827734) (lf 3473719) (lf 2214830105)) (node (lf 33538393350181) (lf 127558718357668) (lf 3342703) (lf 33538393350181)) (node (lf 136902151184537) (lf 140203773485287) (lf 126456722931776) (lf 136902151184537)))) (node (node (node (lf 40133852274697) (lf 1548461) (lf 991351) (lf 126459138850916)) (node (lf 119309428007063) (lf 745549) (lf 3178761) (lf 119309428007063)) (node (lf 1351717) (lf 122060556427418) (lf 3342663) (lf 1351717)) (node (lf 26941189365801) (lf 57731273498665) (lf 3441023) (lf 26941189365801))) (node (node (lf 1433745) (lf 8523341855) (lf 140754200363192) (lf 1433745)) (node (lf 85837127663781805736230924) (lf 5436416017) (lf 3277079) (lf 85837127663781805736230924)) (node (lf 3154452519) (lf 6376087583) (lf 3539285) (lf 3154452519)) (node (lf 1351829) (lf 136904835899593) (lf 117658213859356) (lf 1351829))) (node (node (lf 15944596496403) (lf 7121298999747529801888) (lf 115457138711704186634747998) (lf 15944596496403)) (node (lf 14966595743) (lf 120960776315076) (lf 3227943) (lf 14966595743)) (node (lf 89464347826477860678582280) (lf 6778806307) (lf 3457381) (lf 89464347826477860678582280)) (node (lf 8120639513) (lf 15906726117) (lf 105564659515436) (lf 8120639513))) (node (node (lf 1677910035) (lf 56630687899719) (lf 17249067257) (lf 1677910035)) (node (lf 2214797329) (lf 119311441764505) (lf 3391803) (lf 2214797329)) (node (lf 8707709976289488486564) (lf 61029942616103) (lf 3473779) (lf 8707709976289488486564)) (node (lf 1414164371881672730) (lf 1007733) (lf 116561655005256) (lf 1414164371881672730))))) (node (node (node (node (lf 1220745) (lf 1548349) (lf 974931) (lf 117661971955796)) (node (lf 10256777031044749778962) (lf 14362935495) (lf 3162371) (lf 10256777031044749778962)) (node (lf 106113677893785) (lf 119311307448473) (lf 3408193) (lf 106113677893785)) (node (lf 7449468971) (lf 108203214755541699262988326) (lf 3424633) (lf 7449468971))) (node (node (lf 1188989886728896521) (lf 4362592303) (lf 974951) (lf 136354877866086)) (node (lf 6789122479188201341064) (lf 1925325) (lf 3244303) (lf 6789122479188201341064)) (node (lf 11611218085) (lf 6241820701) (lf 3195211) (lf 11611218085)) (node (lf 35737416572945) (lf 66527500738601) (lf 105563317338136) (lf 35737416572945))) (node (node (lf 5435957257) (lf 105565935485086) (lf 8523833435) (lf 5435957257)) (node (lf 2214846491) (lf 1744981) (lf 3522841) (lf 2214846491)) (node (lf 11678318759) (lf 122610177982622) (lf 3211615) (lf 11678318759)) (node (lf 1396149973103722518) (lf 7449976939) (lf 139648446742556) (lf 1396149973103722518))) (node (node (lf 1243039678253408274) (lf 55531042054213) (lf 115457101795695841518534718) (lf 1243039678253408274)) (node (lf 14966841503) (lf 12618104422856248672326) (lf 3522857) (lf 14966841503)) (node (lf 1400875) (lf 107598678076773038304280612) (lf 3178857) (lf 1400875)) (node (lf 12953526441) (lf 1067481769849749676) (lf 126455380754476) (lf 12953526441)))) (node (node (node (lf 1613965) (lf 35738221912093) (lf 13651140118578578866258) (lf 136353669906516)) (node (lf 13745439023113) (lf 57729796874311) (lf 3252619) (lf 13745439023113)) (node (lf 864779649745649808) (lf 1117012018828214424) (lf 3547567) (lf 864779649745649808)) (node (lf 16040468655) (lf 130857454854310) (lf 3539321) (lf 16040468655))) (node (node (lf 110512261243017) (lf 8523358271) (lf 113643749955258445950943288) (lf 110512261243017)) (node (lf 2080612379) (lf 6241787981) (lf 3490065) (lf 2080612379)) (node (lf 15369314469) (lf 14832853149) (lf 3211601) (lf 15369314469)) (node (lf 106114751766697) (lf 13282128667113555558440) (lf 136349643374616) (lf 106114751766697))) (node (node (lf 82209907429036952849055752) (lf 96718788228421268288241712) (lf 17248919773) (lf 82209907429036952849055752)) (node (lf 4228112407) (lf 51132995510293) (lf 3326235) (lf 4228112407)) (node (lf 22542605918217) (lf 6376005665) (lf 3408225) (lf 22542605918217)) (node (lf 11437512784544570589206) (lf 7181459499) (lf 116559507521576) (lf 11437512784544570589206))) (node (node (lf 14295441557) (lf 125908377215173) (lf 1153061708313116862) (lf 14295441557)) (node (lf 4362346527) (lf 122610110881991) (lf 3359031) (lf 4362346527)) (node (lf 11678351531) (lf 107598678076773038304034852) (lf 3260783) (lf 11678351531)) (node (lf 16711622825) (lf 69826438291503) (lf 116561118134336) (lf 16711622825)))) (node (node (node (lf 882795696851353736) (lf 12953559213) (lf 8523817079) (lf 1753174)) (node (lf 10330428900450345598984) (lf 12101532530700077006856) (lf 3449251) (lf 10330428900450345598984)) (node (lf 2886000675) (lf 104576584825608357357961242) (lf 3162439) (lf 2886000675)) (node (lf 16040452263) (lf 1908841) (lf 3359103) (lf 16040452263))) (node (node (lf 385041) (lf 516127) (lf 13872528070710125199416) (lf 385041)) (node (lf 14631026843) (lf 15906611405) (lf 3277077) (lf 14631026843)) (node (lf 1368103) (lf 995415378645057692) (lf 3391829) (lf 1368103)) (node (lf 1548473) (lf 136904835915977) (lf 105563585773596) (lf 1548473))) (node (node (lf 1812127763) (lf 96718788228420168508112928) (lf 17181671612) (lf 1812127763)) (node (lf 10805829787) (lf 12544308438262509879316) (lf 3359011) (lf 10805829787)) (node (lf 89462576903014139050622984) (lf 1585337443753263136) (lf 3539297) (lf 89462576903014139050622984)) (node (lf 8120705081) (lf 1941613) (lf 1376296) (lf 8120705081))) (node (node (lf 14295474325) (lf 15369674949) (lf 70927023808577) (lf 14295474325)) (node (lf 35736342732817) (lf 122060220711062) (lf 3506487) (lf 35736342732817)) (node (lf 90673421238059478307602444) (lf 129757741613220) (lf 3482023) (lf 90673421238059478307602444)) (node (lf 136901614182553) (lf 131407344877742) (lf 1572928) (lf 136901614182553)))) (node (node (node (lf 40134926016521) (lf 1548445) (lf 8523800679) (lf 1867876)) (node (lf 119309428007061) (lf 876621) (lf 3227913) (lf 119309428007061)) (node (lf 24741763391523) (lf 1810525) (lf 3408201) (lf 24741763391523)) (node (lf 35737416622125) (lf 66527500755017) (lf 3506559) (lf 35737416622125))) (node (node (lf 11678236816) (lf 8523341871) (lf 140754200232120) (lf 11678236816)) (node (lf 6936696433977169445004) (lf 1513254010118275088) (lf 3375385) (lf 6936696433977169445004)) (node (lf 6912548903) (lf 8523604055) (lf 3359063) (lf 6912548903)) (node (lf 12416491669) (lf 136904835899561) (lf 125354795368476) (lf 12416491669))) (node (node (lf 46730922074131) (lf 9445602264933595545776) (lf 115457138711704186634747966) (lf 46730922074131)) (node (lf 10671579287) (lf 120960776315028) (lf 3375401) (lf 10671579287)) (node (lf 89464347826477860678565896) (lf 6913024035) (lf 3359079) (lf 89464347826477860678565896)) (node (lf 35737953443865) (lf 15906726061) (lf 109962706092076) (lf 35737953443865))) (node (node (lf 2080579607) (lf 179226167279687) (lf 17249067201) (lf 2080579607)) (node (lf 4362346521) (lf 136903762043081) (lf 3440955) (lf 4362346521)) (node (lf 8707709976289488437388) (lf 57731273252903) (lf 3539315) (lf 8707709976289488437388)) (node (lf 1414197357364871210) (lf 958563) (lf 117661166649416) (lf 1414197357364871210))))) (node (node (node (node (lf 1351817) (lf 4362575917) (lf 1007715) (lf 125358553464916)) (node (lf 10604445847) (lf 15436677319) (lf 3187075) (lf 10604445847)) (node (lf 106113677893777) (lf 136903762026649) (lf 3440961) (lf 106113677893777)) (node (lf 7449468967) (lf 108203214782563847118569510) (lf 3449251) (lf 7449468967))) (node (node (lf 11342585993) (lf 4362592287) (lf 974935) (lf 2031736)) (node (lf 7969822186296669536392) (lf 1925339) (lf 3260687) (lf 7969822186296669536392)) (node (lf 11611218085) (lf 6241755165) (lf 3244363) (lf 11611218085)) (node (lf 11215841098488869093392) (lf 57731139051561) (lf 116558433779736) (lf 11215841098488869093392))) (node (node (lf 3288604689) (lf 139650795946142) (lf 1040507) (lf 3288604689)) (node (lf 2214846487) (lf 51132995625029) (lf 3195163) (lf 2214846487)) (node (lf 15436464295) (lf 139652943790238) (lf 3244383) (lf 15436464295)) (node (lf 1396180759832100902) (lf 7449960547) (lf 94569274638376) (lf 1396180759832100902))) (node (node (lf 10537345173) (lf 55531042086981) (lf 140754603065566) (lf 10537345173)) (node (lf 1318945) (lf 12618104422856248672278) (lf 3391789) (lf 1318945)) (node (lf 3154485291) (lf 107598382910851810972958756) (lf 3211625) (lf 3154485291)) (node (lf 12953526425) (lf 1957999) (lf 1409068) (lf 12953526425)))) (node (node (node (lf 1351829) (lf 12953559213) (lf 8121131109) (lf 139652204838996)) (node (lf 18143619768329) (lf 44535120437257) (lf 3260675) (lf 18143619768329)) (node (lf 864779649745617040) (lf 1794139) (lf 3178821) (lf 864779649745617040)) (node (lf 11745452199) (lf 1071984270166769830) (lf 3187075) (lf 11745452199))) (node (node (lf 1155085) (lf 69823350956079) (lf 13872528070710259515448) (lf 1155085)) (node (lf 1946378259) (lf 6241755205) (lf 3358995) (lf 1946378259)) (node (lf 1417381) (lf 14832804045) (lf 3244369) (lf 1417381)) (node (lf 97318390276241) (lf 136904835916005) (lf 139648178307096) (lf 97318390276241))) (node (node (lf 11879456909) (lf 96718788228421268288241696) (lf 17248788669) (lf 11879456909)) (node (lf 6375596055) (lf 64327672045589) (lf 3391773) (lf 6375596055)) (node (lf 26940786663433) (lf 1585337443887579216) (lf 3440993) (lf 26940786663433)) (node (lf 1515577) (lf 16040960235) (lf 117659019165736) (lf 1515577))) (node (node (lf 14295441557) (lf 14295834821) (lf 140203706269886) (lf 14295441557)) (node (lf 18143888220177) (lf 122060287959238) (lf 3408183) (lf 18143888220177)) (node (lf 15704899755) (lf 129757943210180) (lf 3285391) (lf 15704899755)) (node (lf 16711622809) (lf 1648378493627318318) (lf 117660629778496) (lf 16711622809)))) (node (node (node (lf 1122313) (lf 12953559197) (lf 8121147495) (lf 136353804124246)) (node (lf 10330428900450345582600) (lf 128106595147973) (lf 3482023) (lf 10330428900450345582600)) (node (lf 6644129827) (lf 14967087323) (lf 3211591) (lf 6644129827)) (node (lf 16040583343) (lf 66527500755045) (lf 3383707) (lf 16040583343))) (node (node (lf 148437157003280) (lf 1040447) (lf 141303956185305) (lf 148437157003280)) (node (lf 1286173) (lf 5436448841) (lf 3211543) (lf 1286173)) (node (lf 2751782947) (lf 1826911) (lf 3424597) (lf 2751782947)) (node (lf 1515685) (lf 136904835915945) (lf 109961632350236) (lf 1515685))) (node (node (lf 10109185061857406386195) (lf 141300197695665) (lf 15839494332) (lf 10109185061857406386195)) (node (lf 10805829783) (lf 12544308434414017740820) (lf 3391779) (lf 10805829783)) (node (lf 89464347826477860678582308) (lf 6913040483) (lf 3375461) (lf 89464347826477860678582308)) (node (lf 3825541145) (lf 59930565189677) (lf 136350717116456) (lf 3825541145))) (node (node (lf 1745045) (lf 1026937276964864197) (lf 8658083905) (lf 1745045)) (node (lf 2214830097) (lf 119311441764553) (lf 3522871) (lf 2214830097)) (node (lf 130303739076749) (lf 1892455) (lf 3359091) (lf 130303739076749)) (node (lf 1116998273120665752) (lf 139654017663150) (lf 136352327729216) (lf 1116998273120665752)))) (node (node (node (lf 40134926082057) (lf 12684992669) (lf 8523800663) (lf 136354743648356)) (node (lf 119307817394313) (lf 876635) (lf 3326217) (lf 119307817394313)) (node (lf 55528088969251) (lf 6241869909) (lf 3424585) (lf 55528088969251)) (node (lf 35737416622121) (lf 66527500754985) (lf 3539327) (lf 35737416622121))) (node (node (lf 1187857) (lf 8523341855) (lf 136904768684216) (lf 1187857)) (node (lf 8117414157133615939732) (lf 5839167571) (lf 3408153) (lf 8117414157133615939732)) (node (lf 6912532515) (lf 8523603999) (lf 3490135) (lf 6912532515)) (node (lf 103366442385556) (lf 136904835670185) (lf 126454307012636) (lf 103366442385556))) (node (node (lf 46731190509587) (lf 9445602264933595545760) (lf 115457138711704186634616894) (lf 46731190509587)) (node (lf 12819095707) (lf 118761551593620) (lf 3408169) (lf 12819095707)) (node (lf 6789194545579406164104) (lf 1876069) (lf 3457383) (lf 6789194545579406164104)) (node (lf 66524816023593) (lf 15906676941) (lf 116559775957036) (lf 66524816023593))) (node (node (lf 5838675991) (lf 179227241021511) (lf 141304358969537) (lf 5838675991)) (node (lf 4362346513) (lf 119311441666201) (lf 3522875) (lf 4362346513)) (node (lf 3288719399) (lf 61029808136231) (lf 3252619) (lf 3288719399)) (node (lf 1414197357364871194) (lf 958547) (lf 125357748158536) (lf 1414197357364871194))))) (node (node (node (node (lf 1220749) (lf 4362575901) (lf 1007699) (lf 126458065109076)) (node (lf 1253401) (lf 1646665) (lf 3195139) (lf 1253401)) (node (lf 106113677861009) (lf 136903761928345) (lf 3506497) (lf 106113677861009)) (node (lf 7449600047) (lf 128108608413863) (lf 3473785) (lf 7449600047))) (node (node (lf 11342651529) (lf 8523358271) (lf 2039929) (lf 2080894)) (node (lf 7969822190145161560200) (lf 15705260236) (lf 3293455) (lf 7969822190145161560200)) (node (lf 1384613) (lf 51132995575837) (lf 3342667) (lf 1384613)) (node (lf 11215908654132681342992) (lf 66527500509225) (lf 125354526933016) (lf 11215908654132681342992))) (node (node (lf 5436088337) (lf 1581121) (lf 1007723) (lf 5436088337)) (node (lf 4228128799) (lf 51132995624981) (lf 3244315) (lf 4228128799)) (node (lf 1384489) (lf 6376104017) (lf 3318163) (lf 1384489)) (node (lf 1396180759832100886) (lf 8255299691) (lf 105564391079976) (lf 1396180759832100886))) (node (node (lf 117108525703317) (lf 1459212463857270853) (lf 140754603065534) (lf 117108525703317)) (node (lf 18144022470681) (lf 12618104419007622332438) (lf 3522861) (lf 18144022470681)) (node (lf 3020251171) (lf 107598678058756990325784612) (lf 3211631) (lf 3020251171)) (node (lf 16711688377) (lf 69826438324327) (lf 136350985551916) (lf 16711688377)))) (node (node (node (lf 1613973) (lf 12953559197) (lf 8121131093) (lf 125358687682646)) (node (lf 10330428900450345598996) (lf 12101532526851584983048) (lf 3326211) (lf 10330428900450345598996)) (node (lf 864779649611399312) (lf 6376087579) (lf 3195205) (lf 864779649611399312)) (node (lf 12819226795) (lf 127558852591782) (lf 3219847) (lf 12819226795))) (node (node (lf 24740957921293) (lf 69823350956063) (lf 13872496543863466164280) (lf 24740957921293)) (node (lf 6107144219) (lf 5167947789) (lf 3178773) (lf 6107144219)) (node (lf 15369347237) (lf 14832803997) (lf 3342673) (lf 15369347237)) (node (lf 106114751733905) (lf 128108608659657) (lf 92369446043676) (lf 106114751733905))) (node (node (lf 11879587985) (lf 96718788228421268288176160) (lf 17181802716) (lf 11879587985)) (node (lf 6375858207) (lf 12544308438262509879364) (lf 3522845) (lf 6375858207)) (node (lf 57727649128487) (lf 1585337443887579168) (lf 3490145) (lf 57727649128487)) (node (lf 4362543145) (lf 15906726059) (lf 125355600674856) (lf 4362543145))) (node (node (lf 1286293) (lf 15369576645) (lf 2105473) (lf 1286293)) (node (lf 35736342732825) (lf 122060287959190) (lf 3424567) (lf 35736342732825)) (node (lf 1417261) (lf 129757943210148) (lf 3309935) (lf 1417261)) (node (lf 136902151184553) (lf 1648386740300103726) (lf 125357211287616) (lf 136902151184553)))) (node (node (node (lf 22541666230281) (lf 12684992669) (lf 8121147479) (lf 139652339056726)) (node (lf 88520954929289) (lf 128107668906183) (lf 3547567) (lf 88520954929289)) (node (lf 10699552938607316860963) (lf 14832853147) (lf 3227975) (lf 10699552938607316860963)) (node (lf 1450033) (lf 57731273498697) (lf 3408255) (lf 1450033))) (node (node (lf 1302673) (lf 8523341871) (lf 140754200363224) (lf 1302673)) (node (lf 85837127663781805736280084) (lf 5436448785) (lf 3227927) (lf 85837127663781805736280084)) (node (lf 56627600613411) (lf 8523604059) (lf 3473749) (lf 56627600613411)) (node (lf 1548437) (lf 128108608430249) (lf 116558702215196) (lf 1548437))) (node (node (lf 1220629) (lf 141300197695649) (lf 2089087) (lf 1220629)) (node (lf 12819112095) (lf 12544308438262509764628) (lf 3424547) (lf 12819112095)) (node (lf 89464347826474012186542088) (lf 7181475939) (lf 3391845) (lf 89464347826474012186542088)) (node (lf 8120639529) (lf 59930162339885) (lf 139649252048936) (lf 8120639529))) (node (node (lf 1237015) (lf 1630279) (lf 8658034753) (lf 1237015)) (node (lf 4362346525) (lf 136903762043093) (lf 3359035) (lf 4362346525)) (node (lf 6936768500368374268044) (lf 57731273482311) (lf 3391859) (lf 6936768500368374268044)) (node (lf 8254906429) (lf 974965) (lf 139650862661696) (lf 8254906429)))) (node (node (node (lf 1188972293469110281) (lf 1564735) (lf 1040503) (lf 139653278580836)) (node (lf 119309428072601) (lf 181426532859980) (lf 3162383) (lf 119309428072601)) (node (lf 55528357404707) (lf 6241869853) (lf 3490121) (lf 55528357404707)) (node (lf 35737416605737) (lf 57731273269289) (lf 92369177608216) (lf 35737416605737))) (node (node (lf 2214731785) (lf 140200686117039) (lf 1153058409375531192) (lf 2214731785)) (node (lf 8117414155484147122316) (lf 6107603027) (lf 3424537) (lf 8117414155484147122316)) (node (lf 6912598055) (lf 12913288357382577635358) (lf 3359067) (lf 6912598055)) (node (lf 4228325399) (lf 1049465172316979368) (lf 1277980) (lf 4228325399))) (node (node (lf 46731190542357) (lf 9445602263833815416992) (lf 115457138711704186097745982) (lf 46731190542357)) (node (lf 12819095703) (lf 120960574849172) (lf 3424553) (lf 12819095703)) (node (lf 8560118005452542083208) (lf 57731139264581) (lf 3506535) (lf 8560118005452542083208)) (node (lf 66524816023577) (lf 15906676909) (lf 117659287601196) (lf 66524816023577))) (node (node (lf 5838659603) (lf 179227241136199) (lf 17249018049) (lf 5838659603)) (node (lf 106113677910173) (lf 136903762043033) (lf 3350935) (lf 106113677910173)) (node (lf 4228259887) (lf 108203214782563847118798918) (lf 3375481) (lf 4228259887)) (node (lf 1414197357230506010) (lf 1007735) (lf 1638472) (lf 1414197357230506010))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ae30d83950c41 0x71a316c26b05b1 0xa9a114c0810452 0xb5a317c32b0662) (w 0x1602168c2d107fa 0x84422846318b22 0x12242be85248c67 0x14ca31ac001053e)) (q (w 0xcb415345338b22 0x125c28446378652 0x15662b985588a13 0x4244c48b0911) (w 0x121c2c784a08917 0x2ac31cc001006a 0x141205bc0b7015a 0x18f62c1863b8b0a))) (q (q (w 0x1906217863f849a 0x1404321c59509d5 0x4ec12481c50c8b 0x191e21181cf033e) (w 0x10e22adc5950ab5 0x190c2bf464983d6 0x1936182843a8c97 0x124601a84910951)) (q (w 0x108c0e444a98a32 0x1946080803a8c9f 0x14022bac5750815 0x4ec1c046538b2a) (w 0x195e1fd83f70cab 0x13ba32cc3dd054d 0x196e2cc84ef8b0a 0x160a32ec3b10715)))) (q (q (q (w 0x76c128465f8b0a 0x198e2ca85928cc3 0xd3a332c1310379 0x13d2333c32301ee) (w 0x194c2c944f5892e 0x153e2a8854e8b27 0x10e2329c34f0a0e 0xcbc2294669875a)) (q (w 0x114c1ed86368cd7 0x98416e466d88a2 0x12842c785228cdf 0x12ea338c035053e) (w 0x117225dc4eb0b2a 0xbdc21d44eb846a 0x19d633185488ce7 0x1962323c2210c8d))) (q (q (w 0xbf430a465987b2 0xc0c0524677860e 0xc1c21f467980da 0x19ee2998580887f) (w 0x17ca33ec3df08a1 0x57233fc5e50356 0x1a060d5812303c6 0x1312272c59109c9)) (q (w 0x1a0e25a84c58b1e 0xdba16bc32305ad 0x160c216468587be 0x155a249c5050926) (w 0x6a401d45838b22 0x155e31885568d0f 0x20a267c497099d 0xe541b346318d06))))) (q (q (q (q (w 0x18f4129468386aa 0x1a2e14082f08d13 0x161a346c2210491 0xc6c227468f892a) (w 0x1644266469187a6 0x1a160978684899b 0x1a4e11f82410075 0x1a5620784190859)) (q (w 0x10fe0f983bd087d 0x10b234bc33b08b9 0xcbc16d469988ee 0x10b234ec0670d37) (w 0x8d42fb469f881e 0xf2e1e582008bef 0x114a350c6890859 0x148c14f46a388f2))) (q (q (w 0x1a9e14082f28d4b 0xdb2354c47b08a1 0x8d40e3436d84d6 0x161429a46ab883e) (w 0x1ab622281fa8a6b 0x117e23083ff08bd 0x942230c2bd05c9 0x43a357c041007e)) (q (w 0xa7a084c109006e 0xea087c4850a42 0xb720c5c04f0316 0x104c216406b80d6) (w 0x104c239842c890b 0x4ac13983708a43 0x1ace10884528d63 0xb7a35ac2110d51)))) (q (q (q (w 0xea35bc3d90c6e 0x14ea35cc0d9009e 0xca416f453b8b2a 0x4ec1cf81568d77) (w 0xe6409d81548d7b 0x108c09d81c48d7f 0xa041d7838e8d83 0x10c41fb84328d87)) (q (w 0x10ce31d84be8863 0x1302137c26f06e1 0x36c05944c18aa2 0x6360c6816c81b7) (w 0x1b1609c82310389 0x10ba363c2050495 0xfd2364c4150736 0xfd61c783890326))) (q (q (w 0x10da365c01d0129 0x3c436546cd8772 0x1b4617f843a8d9f 0xc8c369c26305a1) (w 0x1b5e07d808e8dab 0x137236cc35506c1 0x3bc12646db8b06 0x1496292829e8dbb)) (q (w 0x137a36ec2070db9 0x17c367463b8c76 0x137e2c284de8dbf 0xaf4217867b05a5) (w 0x11fc21c46e1882e 0x1a2634484308dc7 0x10ba372c47701ee 0x2bc31a464b8c96)))))) (q (q (q (q (q (w 0x125624a84e08c6b 0x1382373c3070875 0x98414744e18d1e 0x7cc326468f85be) (w 0x128625080348dd3 0x12fa24bc4970985 0x3c41a944bf8b0a 0x1bae13c83828987)) (q (w 0x1f4376c425038d 0x1bc609b83828ddf 0x18e236cc2630db1 0xb4a379c07b00f2) (w 0x191437746f5880e 0x1bde0e882210492 0x1a2237cc20f0379 0x120422946fb833e))) (q (q (w 0x1bfe18a83448dfb 0xc62380c2b90521 0xbd416d47038652 0x1c1e0f5843c8e0b) (w 0xe6435f86db06c5 0x191412646db86aa 0x149c14f47098dde 0x1c2e0f181bc8a4f)) (q (w 0x109430b470d8422 0x1c460f581bc8e1f 0x126a33dc67b059d 0x1e4048449b8afa) (w 0x14462be85108e27 0x120e2c684830001 0xb4a38ac07705dd 0x6bc34347178806)))) (q (q (q (w 0x1c6615e82d28d0f 0x1c6e20482c906cd 0x19ee15e867b0859 0x1782252c56d0949) (w 0x119a38ec5e30d86 0xdc122471f87e2 0xa2417140378072 0x1c6c1674245869a)) (q (w 0x1c8618a84688513 0x159a391c6630afd 0xa7c1f685230b1e 0x424484c6853f) (w 0x16542ba44898162 0x148e1d3842e898f 0x13f227bc59509ed 0x15641b544fd8a16))) (q (q (w 0xe8c30d45758b0e 0x1c9e09d81568e4b 0xd2243c4870001 0x1f417244a5894a) (w 0xa041c44729857a 0xe061aa83808e57 0x1b22341c40d0d05 0xbec34546c9881e)) (q (w 0xb5e20782d68e5b 0x191a38dc3fd0e35 0x10941144647840a 0x2de10480b68453) (w 0x2397c4790c4d 0x1234000448f891e 0x123625180348003 0xd224fc49f0069))))) (q (q (q (q (w 0x12ac0254035894e 0x15625680548097 0x45a068c4d101a1 0x135c08b44a389aa) (w 0x45e2698116894f 0x102a189c53f0625 0x15ec20544ab8aee 0x102e2bc840a895b)) (q (w 0x45a02ac59500a9 0x165418941178b2a 0x13462b9855c8627 0x14f2269c5510a3d) (w 0x154402544d58aa2 0x135e2c884f88097 0x12aa251c5910945 0x161428e44ab8b22))) (q (q (w 0x129e2c284a689f3 0x138a273c50b09cd 0x142c06844e38a16 0x142e2c6851281a3) (w 0x127a289c58d0a81 0x163c287449f8b1a 0x121e2c784868a1f 0x145a28ec58f0d49)) (q (w 0x15f425845178afa 0x12de2be84b68963 0x15aa26cc57d09b1 0x15b4000451f8ada) (w 0xd62a380348003 0x132a24ec4ff0939 0x13fc24744cb89fe 0x13fe2128728891f)))) (q (q (q (w 0x12a29ec40f0dc1 0x7ea025c02f0572 0x4e40b281c507fe 0x24c02586f28a7f) (w 0x712025c1d5003a 0x46c0a94541883e 0x740258547826a 0x1576090815a8aa3)) (q (w 0x14fc17d85510bf1 0x13dc25f84df0c06 0x141428386f70c86 0x1b74077819f0a02) (w 0x154610481d50442 0x15ae108847f08a5 0x714251c4010945 0x1bcc09a811b02ce))) (q (q (w 0x7400b85db0a7e 0x13dc25f808f012a 0x140428185050c86 0x3bc2b6c221049a) (w 0xc9c293457380be 0xfe4203844705a6 0x5940fc81fb0622 0x1e402f848f0de6)) (q (w 0x71420084a683f3 0x1bcc09a811b02ce 0x140427b86430a7e 0x12fc04a8017011e) (w 0x17c0cf82530a0a 0x8142d8431181de 0x7442cf4327840e 0x48430c44a7839e))))))) (q (q (q (q (q (q (w 0xe4c1d983b902b6 0x10dc1d985e28aef 0x12a6254827e8af3 0x15ee09a811b02ad) (w 0x7e6379823103f1 0x1bcc09c819902b1 0x16160f385f28afb 0x15da2c6c47f0be5)) (q (w 0x15de1c981590276 0x14fc2c7c1350de5 0x5c32184f7038a 0x16560b286388b23) (w 0x11740b3830f0911 0x107c22286ad03fa 0xd4418e833e8c33 0x122c15c854506a6))) (q (q (w 0x151c352c07b0de6 0x24c02d807b0c32 0x1bbc29f80fb0ada 0x198c25f84df0a9e) (w 0x1414283864309ee 0x88400e824b0a02 0xc9c0ea85730b6a 0x59c2514547833e)) (q (w 0x7e42c881350236 0x25404780170442 0x141427b8533097e 0x3bc12985010a06) (w 0x7e60cf81d500be 0x7e42dc80fb0ded 0x67c193854705f6 0xfde1fb871683f3)))) (q (q (q (w 0x1b5a251c1390b1d 0x14142ef84bf00fa 0x8842b986dd05f6 0x7542d8805f064e) (w 0x128c1fb81c48a8f 0x25404780170646 0x190c281853300be 0x1b7428284bf0a02)) (q (w 0x129c1fbc0ef0442 0x163e30485a90b7e 0x1aac370c4a30389 0x1bde11a841f03aa) (w 0x1b02363c19f0d8d 0x135c28147178c86 0x67c102824b03fa 0x1cc636385e48e53))) (q (q (w 0x2c4264851f07d9 0x1ca4356830f02d2 0xc3e22280b5040a 0xcdc02986310161) (w 0x117439480cd0676 0x16b420f84450d56 0x190c331845308f2 0x88410d824b0a02)) (q (w 0x2d42d0819f040a 0x1e403d830e8a3f 0x1114355845b08ba 0x81429f86c1083e) (w 0x198c31385e50442 0x1cc4280864309ee 0x86c110845308f2 0x12c2fc430f894e))))) (q (q (q (q (w 0x15cc025c19f0b6e 0x14fc28284bf0a0e 0x140427b83270c86 0x15ce07782210d8e) (w 0x10dc2b985910aed 0x141426f819f064e 0x15de11086c70a02 0x18642bb81f90aa1)) (q (w 0x1aac0b3807900f6 0x190c193841f0d5a 0x1b1c280866309ee 0x1a942da45778442) (w 0x4d403c85730096 0x141425f81c5038e 0x14fc37785070a9e 0x140427b83270c86))) (q (q (w 0x12e07d82210d8e 0x7ec0b385730b7d 0x13dc193804b07fe 0x12e11086c70a02) (w 0xecc30383110b79 0x1b0419384370096 0x88436385010c86 0x15442db404b8aee)) (q (w 0x15e2025c04b03f2 0x14042b686430d82 0x3bc36e854700be 0xc9c02585b10bba) (w 0x12e25385a90442 0x15cc301872d0c0d 0x1e403d861907ee 0x1ab4355816700ee)))) (q (q (q (w 0x1bbc33184f7064e 0x1cc428086430d82 0xfdc30641f98442 0x7e623c81f90b86) (w 0x7e42d883f70bb9 0x12e253804b0b52 0x12c253830f0a3d 0xc403780c08097)) (q (w 0x12c0fcc58f043a 0xd42b783ec8097 0x8040c183c9043b 0x10da187c44508b6) (w 0xfde1d9831185f6 0x1bcc1ff816703f5 0x1b5c04a80170b22 0x81411086430a7e))) (q (q (w 0x30228fc0fb09ee 0x147c02b81bd0012 0x141425f85010436 0x147a29fc2210d8e) (w 0x12fc29f85c100be 0x179c36385010a0a 0x16ac30584a703f2 0x12c110824703ea)) (q (w 0x7e61ed82a68097 0x15ac2f943e187c2 0x147e16082d2894f 0x14fe0d0802f02e5) (w 0x156160807900a9 0x151e0b3835b022d 0x252025c04b094d 0x19c2253c01701f2)))))) (q (q (q (q (q (w 0x8022a8c337067a 0x11ec359456b8162 0x12e02586248adb 0x9f22b9c2fb0d99) (w 0x1a5a2bbc48d0a2e 0xc842934579883a 0x64c0a1458f863a 0xa0436183898712)) (q (w 0xee417d843c8b23 0x16b622285788b43 0x16f602f832305a5 0xf341f946198a66) (w 0x1a5e09083628c63 0x1a9622282270af1 0x1b3625e85330da5 0x19c2394c19f0bc9))) (q (q (w 0x1b3436f472d82d2 0x14a2366c05f0646 0x123236fc2bb021e 0x114a117c22d045e) (w 0x89c36e47318436 0x1cd61ec84548e67 0xb4a11cc23908b9 0x117239bc2bf063a)) (q (w 0x4b40de4739844e 0x1aac25d86d68e77 0x1cfe1f2838a8e7b 0x131a025c04b0ba5) (w 0x1c6e08e83590e36 0x8e6222833d0471 0xafc18e83370625 0xc4e22b8480857f)))) (q (q (q (w 0x17cc3a0c47b0c4d 0x1d1626080948e87 0x16423a3c19702a9 0x190c37b4591875e) (w 0x784209842d0afe 0x125c2538749881e 0x103c209842d0b16 0x884370474b83c2)) (q (w 0x125c36b857f0c86 0x784207842d0b16 0xf2c26346d78e86 0x106436b46e189ee) (w 0x1d361ef861a8daf 0x81422a874f8bca 0x86410d85b08ea3 0xaac15482d08ea7))) (q (q (w 0x94c10d87508eab 0x1d0c2de81a30b7e 0x10c421683a30806 0x130429985070b12) (w 0x103c07c84a7097a 0x12c3a586d703c2 0x7d60fa81bc897b 0x4bc0ba80c10b75)) (q (w 0x176c38e85de82eb 0x105c20a836302ea 0x1b5e08c83d30802 0x1c6c0bac1750bc9) (w 0x4cc00e86d7090e 0x128408c815502b6 0x7dc112845503ea 0x94410182050446))))) (q (q (q (q (w 0x15c20784270d12 0x15fc123805b00be 0x160c2c584e30a12 0x7de0f084310b02) (w 0x7d41e9836302e9 0x5d422a422388aa 0xaec1a941758ea6 0xb2c13282630a5a)) (q (w 0x5d438d836b0916 0x4641118401080a 0x1d4c22a81f507a6 0x160c2a781f7033e) (w 0x10c42bf85810b12 0x91c0f0840f084e 0x15c02f805b01f6 0x88e0ba81f483ef))) (q (q (w 0xb2e1238203040a 0xf4c08c817302e9 0x30422a81f5005a 0x140c27285bf0436) (w 0xb6123842704a6 0xb40cf87530445 0xb612384270596 0x1a2408c820303e9)) (q (w 0x5c0d184e302b6 0xe8c21881f70b16 0x109c12380fb005a 0xb602f805703c2) (w 0x16ca0b9c339069d 0x1d0a0bac2110436 0xd6c1c1402d805a 0x109c123848083ef)))) (q (q (q (w 0xc741a7422388ae 0xce600e81568597 0x802344c18108b5 0x116c05483ed0792) (w 0x8d409d80bd0ace 0x56408885bf090e 0x198c27b844502b6 0x116c370829e8acf)) (q (w 0x2f411a86c10152 0xcdc16383210b7e 0x15c024835106a6 0x5d43318643088a) (w 0x1b0c30946d78066 0x8d40e2807d0266 0xe742ff861b0c42 0x1b5c2b383a3074e))) (q (q (w 0xcc00b80f90126 0x153c11181750e92 0x162432184e3092e 0x104c216857f0b16) (w 0x15c0f0840f005a 0x1b1a016c05b00be 0xb425e4033844e 0x3dc126402d8096)) (q (w 0xb42d44223840e 0x12f608e8362805b 0x159e11e823b0941 0x1862361c21b0b7d) (w 0x94c35085030806 0x78439480ef081e 0x16fc2f984530406 0x114c10882190436)))))))) (q (q (q (q (q (q (q (w 0x1a8620b84608c33 0x25236bc6c308a5 0x56a076c01701da 0x186402546e18342) (w 0x932016c5a9005a 0xb4304404b81f6 0x186611981c6805b 0x1c6e0e284a3038d)) (q (w 0x122c08d813502a9 0x1d2601685d28e3b 0x12f23a5c3af06dd 0x22c0ab44bd86b2) (w 0x131c08a82008ea3 0x83c10685b0822b 0xfa61f4845a8eaf 0x116a3acc4e9034d))) (q (q (w 0x1bc0de475b846a 0x674116824a8ebb 0x7060e081588ebf 0x122a3b0c27705e5) (w 0x18623b1c52506b2 0xf242b5461980f6 0x30e06181fc8ad7 0x1d960c2818102a9)) (q (w 0x9323b3c2c10955 0xd3a061c2250186 0x1172062c0c5019a 0xd5c34b40cd8e46) (w 0x1884097874a844b 0xafa391c61b0bfe 0x8c424642bf815e 0x11f421c42318466)))) (q (q (q (w 0x16b432d86ee8e97 0x131a3b5c2350ed3 0x135427944c7878a 0xe261c4838e8edb) (w 0x15321c7c3e506fd 0x13d4360476f897e 0x73c3b8c3830ac2 0xb8a3b9c4230276)) (q (w 0x1dcc20486c10eda 0x136a3b9c423073e 0x1afe09086bf0e2e 0xb6a112c3d50449) (w 0x100c2de43d5801e 0x1dde28b85248eeb 0x13fa025c4750095 0x9ea27fc6ef0eda))) (q (q (w 0x119a3b6c4870a2a 0xbb20c9c1910326 0xef4383477985ee 0x1dee094870a8e0f) (w 0x1aee15382730d75 0xb723bec2110379 0x18ec0ac477f84e6 0xe3e1c784648f03)) (q (w 0x6f23c1c4790875 0x14141244785824e 0x1e2623c84668f0f 0x1dca3c5c64504a1) (w 0x3c4047477384f2 0x4140d7825e8f1b 0x1e4615283e28f1f 0xfca3c9c375077d))))) (q (q (q (q (w 0x3ec3304795847e 0x1e5e29982d28cc3 0x11923ccc32908a5 0xed421c479b866a) (w 0x100e201871a8f3b 0x1e7e17284070af1 0xb6a3d0c26d00d5 0x3f412847a38652)) (q (w 0x1e9e22186708f4b 0x1e9a3d4c2bd05c5 0x16643cf47a78882 0x1e7e27984ef09aa) (w 0xbc417680e10109 0x1eae0e9842a810b 0x1eb62a78245059d 0x1ebe17d83bd0879))) (q (q (w 0x5ec0bb83cf02d9 0x57a0b6c1250062 0x24a006c003001a 0x10e21e7c24d0866) (w 0xcd41c743bb8776 0x10ce23e843a871f 0x122a3d8c3ad0879 0x70404947b380b2)) (q (w 0x7060ea849709c6 0x2123dac05b090d 0x19d41a747b785ee 0x6440a1467588ba) (w 0x100e0ea84028f73 0x10ca3ddc4f50391 0x52c048443383ce 0x4e409a86388f7b)))) (q (q (q (w 0x1ae635c84688c73 0x7bc23e869304ba 0xb6a0d4c1af0352 0x5140ae47bf85ee) (w 0x1c4412d8003047e 0x1e740d58123041a 0xe74215414588fa 0xfc1a841ab882a)) (q (w 0x1e54232403f8086 0xea23ec3150e42 0x123201dc10501fe 0x33c24640ff89b2) (w 0x5fc1a9834f0092 0x29c06a80a4819f 0x4162ab836281ab 0x13860aa84e1085d))) (q (q (w 0xd3a2abc3570ec5 0xd823b1c31f066e 0x72216ac2d50812 0x8240fe47958f7a) (w 0x1f061ef86a88f7b 0x74c290822b0199 0xa5c1c840cd8826 0x76c36542978716)) (q (w 0x11d42bc46cb81f6 0x1f1632d85788f87 0x198c23081bf0af1 0x6fe20e833b0a76) (w 0x159c250833d08b9 0x11e421c4461883e 0x16340e885a88f8f 0x1f241de86488f93)))))) (q (q (q (q (q (w 0x1c4609387108f93 0x16b23e5c2a50665 0x1bc38847cd846a 0x8b41f5845a8f9f) (w 0x38c1a1422d8836 0x119433983428837 0xacc15283cd0666 0x1f440a283e28fa3)) (q (w 0xacc06b86930f1e 0x1aa4229825f04b6 0x1b620a2c3bb0352 0xf943cd41a98822) (w 0xcca174c37f05d2 0xf3422784510436 0x6541f982a3054a 0xea151c46908ca))) (q (q (w 0xee12f825b047e 0x16a41bfc1d10be5 0xfcc108814487e7 0xb8a0a2c479039a) (w 0xfce19d87c3080e 0xa4a234c4070ce9 0xd5437546d98572 0xae41a846eb872e)) (q (w 0xae407e83528f1f 0x1e6e02f86d48573 0x5821b8c00f06e1 0x1142012c1af004a) (w 0xcec27f41af87b2 0x1f46282825089ff 0x1e320fcc32903f1 0xf6c228478d80fa)))) (q (q (q (w 0x19be02b866e8fa7 0xa9a3eac31b059d 0x13d425647d78656 0x1f6e10d87ce8fb3) (w 0x17923e7c20f0f9d 0x11d435247dd87c2 0x6a61cb81a88d4b 0x1a6215fc449057d)) (q (w 0x10643d54397882e 0x19ee207867a8893 0x1cf2016c1470059 0xa9423e473d83a2) (w 0xb5620882d4854b 0x1c6a1f9c41d07e5 0x75438e447d83aa 0x1c760ea87948e37))) (q (q (w 0x19ea02ac05b00a9 0x73c3b94417882e 0x1cfe099873e8cf7 0x72e04984bb0395) (w 0x1dc22aec3a50ab9 0xd5420f813b0732 0x1dce26f87868ee3 0x9fa3c3c4bb038d)) (q (w 0x774218427f80fa 0x15be01a856e8f2b 0x1eae07c80170125 0x116622e818708b1) (w 0xb523efc03102f5 0x9cc16f42d584c6 0x147e02d851e8fc3 0x1c022a0c2350a81))))) (q (q (q (q (w 0xacc22947e38036 0x1f9e23c87e588a2 0xa0a3f4c1eb0f39 0x17fa3f5c2ff060e) (w 0x18e23f6c61b074a 0x10040e247ef80a2 0xaf403e82e68803 0x18141d1860a85cf)) (q (w 0x1c9431247f18b96 0x74c2ea47f38ba6 0xecc39547f58b8e 0x1fde03c81c88e57) (w 0x10ba3fcc0510391 0x100a2bac2630aea 0x1c2a201c4870ace 0x1c0bd45678246))) (q (q (w 0x4ec0e14125824a 0x1c2e07e849082f7 0x1be23fdc2210445 0x1a40de47fd80ca) (w 0x200608182588fff 0x2fa401c6390391 0xb8a05fc06f0062 0x764377480584f2)) (q (w 0x74c110824a900f 0x1e7e19d879e9013 0xaae1a782ab06a1 0x2c2405c3e108a1) (w 0xecc2ff480d8992 0x204613b828e901f 0xbc2316c2f50c59 0x1cd41fa481384ee)))) (q (q (q (w 0x20562ac836087eb 0x2ca16cc3d505b1 0x2ce05d80c1062e 0xbca18bc4230c41) (w 0x32c04943d58682 0x205e1d385fe8197 0x17f240cc2bb0699 0x114a2fec3a70746)) (q (w 0x1adc1b6481b8656 0xe842ff436d84d6 0xf641b946b78c36 0x207e1f88390903b) (w 0x20861da83bd0509 0x1942387c41f0e1d 0x12a41484107820e 0x1ae139806a8523))) (q (q (w 0x1a6a328c3a70f29 0xcc413a469b80e6 0x1a9213ac0c10026 0x209611188238b26) (w 0x166c29984d50f59 0x1d923d6c2bd0b2e 0x116c14f875f0c76 0x35c00280a28c77)) (q (w 0x120e24184ae81af 0x1142257c0eb069d 0x19f23afc3d90902 0xa2436948278902) (w 0xa2613185830a66 0x942414c31b0df9 0x8be246822f033a 0xa2402e811d0915))))))) (q (q (q (q (q (q (w 0x20ae19185330daa 0x10c4416c63d0445 0x9f41548776905f 0x105c1a684410886) (w 0x11dc19d87c307e6 0x153c2bf86630a76 0xcec3d447778b12 0x876220821c8f53)) (q (w 0x177a3c7c0f50f1d 0x67c1294831825a 0xe8c214425383ba 0x67c1254833881a) (w 0x2cc06e80ba906b 0x103c1ce86068167 0x1b7a06ec42d0862 0x94415583510346))) (q (q (w 0x67413c829e8dbf 0x142412882ab0dbe 0x20de2c4854f0b16 0x20e6105819f0dc9) (w 0x3ac15a83eb0f4d 0xd3c1a6845d08be 0x153c15c857f0cc6 0xc142db43eb8b12)) (q (w 0x104430e483b8b82 0x20fe01380a2907b 0x154239cc4450e71 0x11d422d822d07ce) (w 0x210619d8612845b 0xb2a205c4d10815 0x1241a842cb866e 0x94e10582529087)))) (q (q (q (w 0x1482422c36d0c1d 0xe8c4224847881e 0xe5c21585fb0726 0xdb21cbc65103ba) (w 0x91420b436d875e 0x122c0674245857a 0x105e00882dc819f 0x182a422c7170afd)) (q (w 0x211406e483d907a 0xd9c38b85549093 0x187441e826306aa 0x11d442284310c16) (w 0x190c2a0484b873e 0x103c216884d8afe 0x17d42f5813b08e2 0x10c4312484f8b8e))) (q (q (w 0x11d40e6822b108a 0xcd41f54851873e 0x11d437e82f30636 0xcac3af82a687d7) (w 0xfaa3afc6fd0662 0x175411586c90436 0x213c0e688510b96 0x7341438309050a)) (q (w 0x211442343eb8132 0x18042fc86c98456 0x8ac422484f8b92 0x1734364860290a3) (w 0x1b2642782fd0cee 0x1b242f482fd0bd9 0x3321f5c1cd07d6 0xbcc19a86c9888a))))) (q (q (q (q (w 0x103c17e828508e6 0x188c2f886110c0e 0x212204cc09907d6 0xdf422f43eb88ea) (w 0x14ec33181c50f52 0x213e423857f0c86 0x8ac0e683eb0c49 0x1754115884e87d7)) (q (w 0x213e23a833b0b96 0xfae0e6809907d6 0x4ec238884d01b9 0x7341f585c70bea) (w 0x213609c829e87d7 0x110c190845f038a 0x1ddc32186630882 0x103c115857f019a))) (q (q (w 0x17c4303847301ba 0xa1c1f586230ba2 0x264170833b0612 0x68c2504099839a) (w 0x116c28e82510eca 0x10141ab83210692 0x160c23a83670512 0xfae19e833704c6)) (q (w 0x1fba1a5c34b04a1 0x7140e380eb01fa 0x11d42bf8643069e 0x176a2e8c5890a9e) (w 0x3322f8c5e104c6 0x17c41f58367080a 0x15fc33185e10bb6 0x160c2c584e30a12)))) (q (q (q (w 0x11d42fe84310b02 0x1441694623881e 0x190c24382c1038e 0x1fbe2c085330afe) (w 0x4e4246849b0041 0x13840ad80eb01fa 0x861d1840f04a2 0x876066821d08bd)) (q (w 0x18ea24dc14d0389 0xd9c190831d080a 0x198c2c18289044a 0x48412585010a06) (w 0xe941318475033e 0x18ee3f784a08497 0x4d437e831b0572 0x11d40e286c50472))) (q (q (w 0x190c2c4854f0cc6 0x214e423840f0afe 0x11d442986c70bb5 0x209c423858b0a12) (w 0x1b1c41385dc90a7 0xe9c3ca858b0a12 0x11d442988558bf2 0x214c1d7826e90a7)) (q (w 0x214e0da81b3039a 0x524066834b0525 0x71431184450296 0x103c23a85f10bb6) (w 0x162c284857f0c86 0x17f4423858909a6 0x176e23a86c68697 0x17c6423858b0a12)))))) (q (q (q (q (q (w 0xd2c13ac03104e9 0x26c0e682fd0be2 0x6d40d980a1013e 0x116c1f282968c47) (w 0xc240e284450266 0x15fc32186630c46 0xa5e23a81cd108e 0x142436382750bb9)) (q (w 0x181417e88330b16 0x73442982970c06 0x11d4050809f0136 0xae214bc1b50366) (w 0x14c05e86390636 0x71c0fe82390152 0x13dc331854f038a 0x81428085070c86))) (q (q (w 0x14e22284750d8e 0x14c2f3882704e9 0x6d414b86770c02 0x27c04d81cd0366) (w 0x14e11580990142 0x1ddc28a83210a39 0x15e413e84410886 0x15fc29d86630f52)) (q (w 0x182404dc475108e 0x1e5a050c375050e 0x18e205ec5810ba2 0x6ce0e281c700fe) (w 0x189213ac5930d8d 0xc2404c81cd0142 0x14e115805305c2 0x116c0c284d90281)))) (q (q (q (w 0xd5c1ac84010a4a 0xd9c158831d080a 0x98c2c1836b0512 0x14e02985d28143) (w 0x1014200884d08b5 0xa241b38321063a 0x98c2c18121044a 0x1fbc1e2858e852f)) (q (w 0x124431c84610ece 0xf941c882770fc6 0x8e422d8133026a 0x111411a85410d8a) (w 0x160417e85e9074e 0x134c2bf86630c86 0x17ac207842d0b12 0xac62fa8471039a))) (q (q (w 0x11040e2813907d9 0xf1619d857908be 0xf12230c0451085 0x9f428b8569046a) (w 0xc242f682870f52 0x190c29d86630562 0x11c4207842d0afe 0x14c2e385f50bd6)) (q (w 0x14e0e6809906ea 0x15e429b84051029 0xc6c1e987ad059e 0xaf419d845308a2) (w 0x7b4029409984c6 0xae4062863a80a7 0x182c42486068563 0x42598060878b))))) (q (q (q (q (w 0x1b4c167811d0582 0x12ce13185330512 0xac62c4854f0561 0x136623a84710be9) (w 0x4c409685f10695 0xd2e032821b037a 0x6f4363812d0bb9 0x162c28485938436)) (q (w 0xd2c2fc83a70f2a 0x211404d434b80ca 0x1b1c41845d1908e 0x17442eec21b037a) (w 0x194423858b0a12 0x17c61a582fd050e 0x180c2c9c8230b25 0x1941a582fd0be2))) (q (q (w 0x179c102824a8697 0x4b441e861d1096 0x180408c860b0262 0x92e032821b037a) (w 0x4b435282750bcd 0x86c0de824b0cee 0x136402980650696 0xa5c2ec424b8456)) (q (w 0x1b04098812d0bde 0x190c2c083a7037a 0x103c216857f0cc6 0x17b213ac0b502ea) (w 0x9d42f482fd0b5a 0x15fc331805300ca 0x17d42f5840f085a 0x92e11a84d90496)))) (q (q (q (w 0xbf42e6884f0135 0x8ac2ea85cb050e 0x98c34180a084eb 0x4643af85cf0742) (w 0x14c032821b037a 0x190c207822b09b2 0x16042c1857f0cc6 0x17242ea85cb108e)) (q (w 0x28612585c704ea 0x92e0e781d70be9 0x262050c0a10fea 0xe9414b4099886a) (w 0x183c2ef86c10822 0x4c409686430cc6 0x17742fd85010a06 0x6f411584750c06))) (q (q (w 0xe9404c42758436 0x178c2f083890822 0x19942ff8475025a 0x142427a86c70d82) (w 0x9d42c986a50b3a 0xbfc032821b037a 0x8ac23a87eb060e 0x174c05080530be6)) (q (w 0x14c0e785d280a7 0x120433540538be6 0x14c18280998436 0x87407e883680a7) (w 0x8ac2ed40a18272 0x16ec41484b2843b 0x11d42168581104e 0x16c42da83a70b6e))))))))) (q (q (q (q (q (q (q (q (w 0x162c2848087043a 0xbf423a824b085a 0x80c41a8752843b 0x162c284822b043a) (w 0x87623a824b085a 0x92c13ac4750445 0x162c10e85090456 0x8761258475085a)) (q (w 0x184c10e840f0c11 0x153c36f421d80a6 0x162422084430a12 0x11d421680cd0b16) (w 0x53c21842978456 0x13d432f8251038a 0x1f0c2ce85990a12 0x16dc07b829707f2))) (q (q (w 0xcec18482870ba2 0x92c23a821d05c2 0x87631280530456 0x199a075c0eb0e15) (w 0x9d4283854f1082 0x16fc115860908ea 0x14c10e81cf05fe 0x74c4168846843b)) (q (w 0x172c11584750baa 0xbf6222867484eb 0x9d417f85cd0676 0x16bc115832301ee) (w 0x14c23a821d0b96 0x71415a884c843b 0x117c1a684410886 0x198c321845d0e2e)))) (q (q (q (w 0x14c429a854d04eb 0x87610e85f28613 0x9421a5c3af0d09 0x1502079c1a301e6) (w 0x2840e244358c8a 0x117c1fc84410886 0x198c11483f30af2 0x19ec2bf86430a76)) (q (w 0x8ac0e7833b0ca2 0x20ec2d785b90b6a 0xb8c41b845e8143 0x1104221853b0cc6) (w 0x1944066857f080e 0x1f0a1f9c33b0456 0xfcc2bf83f90cc6 0x136430986250ca2))) (q (q (w 0x9321f9c22b01ee 0xc6c28486fd0406 0xfe43e186750b3a 0x17ec19d82970967) (w 0x92c07b83f30c02 0xb0c26c80a10456 0xc1417c830300a6 0x5f43d34297843a)) (q (w 0x8a4128878f0556 0x190c284854f038a 0x10b42bf858b0b12 0x74c11580f7019a) (w 0x74c19d84b30676 0x17542e685c90456 0x14c05080f7052e 0x136418182f90586))))) (q (q (q (q (w 0x1e9a050c21d060a 0x2040e28185064a 0x1bb42bc845f04ea 0xcec3c786630c86) (w 0x9d609d86ea819b 0x16242a782350199 0x92c1d384310afe 0x16cc2fa85ed0bd2)) (q (w 0x14c26c80a10b8e 0x87417c8303060a 0x286021835280a7 0xa7a066c8510355) (w 0xac40e341ab8642 0xa4210ec57f0c86 0xd1c12881a3029a 0x4e409a821d0692))) (q (q (w 0x103c26c86c8829b 0x162c284814c843b 0x5360e2858909a6 0xcf4115857f0c86) (w 0xa5e19a87148523 0x15fc321821d0d56 0x876029824b108e 0x33411583a70299)) (q (w 0x211c2bf8643081e 0x1c540e3414d867a 0x92c2c888548563 0x8ac1e243478436) (w 0xf1632181c68693 0xa5e355829708b9 0x15fc3218663088a 0x1fc4302840d0856)))) (q (q (q (w 0xd241158053068e 0x189410e84d90496 0xaa40758526843b 0xc6c1a6834f059e) (w 0x110c0e286fd030a 0x117422f84070882 0xac21a3c22b09b2 0x198c39c4349866a)) (q (w 0x103c0e9842d0afe 0x190c11580530692 0x103c0e9842d0afe 0x8742e584d90baa) (w 0x17ec1a585de843b 0x334308814d0d8e 0x86c26c83470676 0x15fc3318643081e))) (q (q (w 0x14cc2c585090456 0x211c2c4854f0b02 0x6ac05e414d8496 0x110422181c50272) (w 0x117438b845f080e 0x15fc3218663081e 0x20c205ec22b108e 0x4641f58021033e)) (q (w 0x14243318581081e 0x211c2bf858b09c6 0x861d1833b0456 0xe441c582950025) (w 0x116c2ef83e50062 0x111436385fb0052 0x840e282910266 0x33430786110746)))))) (q (q (q (q (q (w 0x14240a680bd0676 0x15fc2c586430cc6 0x1364043840f108e 0x189412580650456) (w 0x3ac1284013843a 0x9f409c814f0a32 0xdd41fe82e3038a 0x37429086510862)) (q (w 0x142427a84d50cbe 0x8ac2ce859b0b32 0x180c30586a50676 0x92c10e84d90026) (w 0x153c41482448027 0x15fc2c4809b0a76 0x211c19d884f0436 0x172c2ea85cd03a6))) (q (q (w 0x8ac26c821d0026 0x8ac41640138b7e 0x1364009824b108e 0xa3a010c6250c12) (w 0x98c276851b0936 0x692014c3a51056 0x12404dc03509d2 0x3360be81c4817b)) (q (w 0xd4c105833d017a 0x153c128824d0cce 0x162c2c486430a12 0x103c0e9842d0afe) (w 0x172c2ea822b0646 0x136400980f70042 0x8609d85408027 0x17ca06ec13b0701)))) (q (q (q (w 0x1405240138026 0x86c03281ed037a 0x167427a86ab00ee 0x11d4029844508ba) (w 0x29600981cf0456 0x6f4075c12d0bc9 0xcc10d806503da 0x8ac15886430a02)) (q (w 0xcd419d8613039e 0x4c23a8053014a 0x150432d845c814b 0x7b421d414d888a) (w 0x29605285be834b 0x5320d5c0690e75 0x8760e7822b0276 0x98c1848469059d))) (q (q (w 0x203c21e42458822 0x7b43d8861b048a 0x11d4191821d0c42 0x18240e7822b01ee) (w 0x4ec21a8222843b 0x9160e7822b08ea 0x67424684a90051 0x73c07b825101e6)) (q (w 0x190c15840298822 0x203c30d80290a02 0x10f430986210f62 0x8ac23a824503da) (w 0xcec19e8335039e 0x14c0528609043a 0xb0404140138026 0x4c2e94029857a))))) (q (q (q (q (w 0x3dc23a82fc8027 0x4c2f940a58646 0x8761d1842a8027 0xa5a122c69d0b7d) (w 0x88c28086430cc6 0x11d42e0822b088a 0x8ba148c24b0d3a 0x117413d833d0a2e)) (q (w 0x14042cc838301e6 0x190c27780f709a2 0x1b0432885bf09e2 0x11d409d839d10a2) (w 0x197c21840f38456 0x88c13685050bfa 0x914035806d05ba 0x11d412582910456))) (q (q (w 0x1ae2e9801300a6 0x142434e82230b7d 0x14c03683970b16 0x8ac03584750026) (w 0x1f1407942458496 0x3ce11584750d82 0x1944308836d0bf5 0x1414331865f0f86)) (q (w 0x16fc07982230a02 0x8ac23a806d0132 0x3ce1fd83f90496 0x4e42bb814f0f49) (w 0x8a417186510862 0x135432f81c50d82 0x166c2cc850909ea 0x183c19d85790b3a)))) (q (q (q (w 0xfe41fe840d01e6 0x1ac23a8013048a 0x1242079c24b0456 0xfb414f8571056e) (w 0x91623a88248273 0x16ba079c0f30c49 0x17340e9869d048a 0x14c11580f30baa)) (q (w 0x6f2035c06b0026 0x3ce16e844d0022 0x1b40f681a50f7e 0x92e035801300a6) (w 0x16742d885090065 0x11d430986a5048a 0x7b410c873a8067 0x8ac34e803300da))) (q (q (w 0x92c035801300a6 0x4e2f985d3039e 0xce1b283fb06d5 0x1de417880e10dfd) (w 0x1efc16e826b050a 0x3dc105824c80a7 0x11d431f884680d7 0x9ae0f487848497)) (q (w 0xa5610d829180ca 0x7a414bc1270ffd 0xbf60e986248563 0x3f4128804906a5) (w 0xd4c0c080bc81fb 0xcf425740bd84a2 0x92c07b85be8613 0xac410d82030456))))))) (q (q (q (q (q (q (w 0x121c25a43478026 0x8e405681670106 0x198c35587bd0d5a 0x88c280864309ee) (w 0x17042f38445048a 0x80c10d8219068e 0x136400980870562 0x20e2f982fd0456)) (q (w 0x1034303865d0c09 0x10c409983e506f2 0x197c2a0845b0a42 0x140428286430cc6) (w 0x86c2db84450446 0x4c0e9822b0562 0x20c2f5860b09b2 0xd1e1da843c8107))) (q (q (w 0x20c00980690e21 0x210405243498d86 0xbfe11582ff0697 0xa14052833505d9) (w 0xd2c0f9822b0f5e 0x7cc1a482ff068e 0x17cc11580130106 0x296410843c8107)) (q (w 0x42a041c0830c11 0x13e05380d5009e 0x3841a2832905b1 0x296052877905e2) (w 0x3562df80990105 0x80c085c06d04d5 0x912135c0130106 0x2ac39642f18456)))) (q (q (q (w 0x1ef4356878f0336 0x142427e854f049e 0x16742cd8325063e 0x179c22286a50cea) (w 0x74c30082970432 0x3dc13581e905e2 0x8ac309833b01aa 0x11d400982f90606)) (q (w 0x1a7419340d58106 0x1b40f481bd0246 0x9c053419b8406 0xd12013c1e900da) (w 0xe1c0b0424f81b2 0x1e84027815d050a 0xbb41778097024e 0xb6c1948027049e))) (q (q (w 0x9e0f4806d0d3a 0xf94099838d0c21 0x17ec22d81c50736 0x10c417883f90726) (w 0x198c32182830a42 0x934282865f0a02 0x13e23a822b01ee 0x16fc02782450c29)) (q (w 0x9c0cd822b0132 0x9e041801301aa 0x39412683c50a01 0xac33c80a700ee) (w 0x66c1158475004e 0x1b400981e901aa 0xb6a013c2fd0106 0x7cc03686e901e6))))) (q (q (q (q (w 0x20c0098027060a 0xd5420540138be6 0x6e00d8638804f 0x1992009c0130c4d) (w 0xee41b7402b80d2 0x20e05e845a809f 0x16fa04bc26505a1 0x127429740998646)) (q (w 0x1d5414682bb0046 0xb441a980950086 0x29e1ee84548047 0x12442a8852f1031) (w 0x3ce00985a881ab 0x138c04984a302ad 0x57634f858b092e 0xb3c3da84090de1))) (q (q (w 0x16042ad853305a2 0x103c34f839d0afe 0x127c22083e88337 0xaec29585290a3a) (w 0x1114344809a848b 0x4e413d819a849f 0x1284122829b0552 0x66e34f857f0cc6)) (q (w 0x66c00e83a702b9 0x2f40c0822f0a2e 0x15fc331844508b6 0x142407e82cb04a2) (w 0xcec1a983090b16 0x16242a780fb069e 0x2f623a81df0d3e 0x3ec0ef824b040a)))) (q (q (q (w 0x66e10287dc82bb 0x12040ae831b0e61 0x114c3e9862e82bb 0x3cc0ae862484d7) (w 0x916146824482bb 0x26405e820b0b7d 0x3cc07d81df0496 0xfe437a40bd82ba)) (q (w 0x2f605e862482bb 0xd4c157802f0489 0xb4404a82cb0612 0x14cc25f854f0172) (w 0x14142838663099a 0x82c03585010a06 0x2e611580bc805f 0x91205ec47d0ba5))) (q (q (w 0x91604a82d10eaa 0x12b41e182c906d1 0x1104208835708b6 0x122c2b285250752) (w 0x54c09d81350f6a 0x9120a9c05b02b6 0x14143318533097e 0xd4c16585010a06)) (q (w 0x4be09785e4848b 0x19d42a5853302b9 0xa6e23a833d0612 0x2f2157c76f0129) (w 0x153c12280570e22 0xcf428085070c86 0x1792178c4450cea 0x186c3a7812f02f2)))))) (q (q (q (q (q (w 0xad413d83830732 0x804116835b02c6 0x135c2688599061e 0x122c27684f109de) (w 0x111423a80bd0c72 0x2c428b833b067a 0x67411784a50992 0x65c399833d066e)) (q (w 0x174c23a80fb04a2 0xbc42228675025f 0x3ec23a835300b6 0x152432180bc82c7) (w 0x2f602b871102c6 0x19d439e8079025d 0x11d407d82f1088a 0x116c32d854082c7))) (q (q (w 0x5e604d818102fa 0x11d41a980bd02c5 0x51c0bc40bd81f6 0x111433a833d017a) (w 0x11d407d82f104a2 0x60437b809a817b 0x1524321866308b6 0x111433a833d017a)) (q (w 0x11d407d82f104a2 0xae415b8152817b 0x160c26f854f06a6 0x141428385090cc6) (w 0x68c12885010a06 0x15c38885d3002e 0x54e23a80fb084e 0x12fc2a780a10129)))) (q (q (q (w 0x3f2050c5050a0e 0x54c05086af055e 0x111433a8337017a 0x1f6205ec0fb08ea) (w 0x11543a786f70aae 0xc8418d85d3088a 0xb34163805b063a 0x2f40a9c0570e22)) (q (w 0x1b2a0b1c0f30172 0x1a9c27d85ff097e 0xf9c19a82010c42 0x11d422d845d0792) (w 0xb141b44179888a 0x5e42cb85830956 0x12941ab84c90162 0xc7419083230ce2))) (q (q (w 0x1b120bcc411088a 0x184c0bc819d0f16 0x1dc22a83d30e9e 0x1dac39e807b00f2) (w 0x3ec23a87110ba6 0x2e405e831b02c6 0xc641f0417981e6 0x1bc084418188aa)) (q (w 0x42623a80130e92 0x13d42a0817d0135 0x11d4128824f0b3a 0x2034187419d81f6) (w 0x11740c2822d094a 0x13dc331854108b6 0x1e40ce85010c86 0x4240a3873d00f6))))) (q (q (q (q (w 0x11d40b1844502f2 0xc7419083230636 0x42607980b9017a 0x122c26580b10229) (w 0xb1c166858f0a4a 0xc74190832300b6 0x6042f2411589ee 0x1d2408680d901a6)) (q (w 0x12fc3e840d98e22 0x58e07d84a70346 0xf406c806f0131 0x4c05e831b0212) (w 0x8ac05c80f308ea 0x11d414d8244807b 0x266283854f01f6 0xb2c11c805b0911))) (q (q (w 0x198c0fe85070a9e 0x190c2a08113088a 0x93428084f70d5a 0x2e607d8475040a) (w 0x132c252858f0141 0x2e403c80b10992 0x1ab40fe818502d2 0x13dc32186ab0a82)) (q (w 0x1404331845b0472 0x141c2a782cb088a 0x3ec23a8205049a 0x26605080988173) (w 0x2e402f8323005d 0xf411580fb08ea 0xf6079837f01e6 0x17040ef82270495)))) (q (q (q (w 0x11d401740a181f6 0xbe191805f01f6 0x1b7205cc1df0c49 0x89c07d84750132) (w 0xdfc04cc32300be 0xf6079803d0d86 0x20a053c331014d 0x56a041c4750612)) (q (w 0x20a05ec01d074e 0x162433185090a9e 0x11f2041c57f0b16 0x68c23e40d98c86) (w 0x36606c85008213 0x5e630c865b0471 0x190c28481090cc1 0x42623a85490aa6))) (q (q (w 0x115c12382c30079 0x6061e4829e807b 0x6760ed81dd0b55 0x3ce123845701e5) (w 0xdfa0efc74509e5 0x1b0a116c0f3048e 0x4c2d4822f8132 0x8e6116824708ae)) (q (w 0x4c2d480990b7d 0x1bc116824708ae 0xf408c8239037a 0x25425d8540845b) (w 0x36433081510292 0x36607d847502c6 0x3640a9812f06a5 0x5340e5810900f2)))))))) (q (q (q (q (q (q (q (w 0x1b1c0a881490346 0x7ac01e84750cc2 0x3ec11681cd044e 0x13242b540d981e6) (w 0x452000c0010272 0xd4c16382cd098e 0x4d40a580950002 0x1b0422d82cb00f2)) (q (w 0x153c35586c50a82 0x190c27b8663097e 0x36428085050a0e 0x11d4222809902f2) (w 0x8b40e68227007a 0x73411780f301f6 0x7ac2e980f3045a 0x211c3124001845a))) (q (q (w 0x254260858901b3 0x3ec23a866102a2 0x141432f80d88213 0x4640fa80570212) (w 0x3cc009819d028e 0x91c01e82270002 0xbc05040d988ae 0x86410d824b0bce)) (q (w 0x67406c802f8406 0x89c22b82470026 0x28607980fb0002 0x9aa041c4450105) (w 0x5c412840d98902 0x42607d84750096 0xb2c08880790911 0x153c0e381c503fa)))) (q (q (q (w 0x1404283864309ee 0x3642f38109040a 0x111404c81790b82 0x3cc05c847501f6) (w 0x115c12382270002 0x20a40414099807a 0x10b42c585090212 0x11d407d8099081e)) (q (w 0x407980a10172 0x115c123803d044e 0x3cc07d80b9005e 0x116a000c2270002) (w 0x190c33185410e7e 0x49c09685c4805f 0xd541cc8696807b 0x26615e88048107))) (q (q (w 0x502050c01d02b1 0x67c35f40d98226 0x3bc02f808e81e7 0x4460f287fc8213) (w 0x1d3a08ac20d0acd 0x84c3e0412f86ba 0x2fe10b80be8283 0x2620a4c3030f41)) (q (w 0x11c424240998842 0x53621282748297 0x3720a9c41d0f51 0x4ac1b840dd8732) (w 0x35e06f80d68257 0x15d2052c2f70149 0x104414440df881a 0x5e621281b282c7))))) (q (q (q (q (w 0x37a06ec42301b9 0x3240e340df8742 0x1e1c08440c98c86 0x107c000410983a2) (w 0x91c20f8012833b 0xa3a0d9c5a908ae 0x12fc27c86cb0cde 0x1c406041cb803a)) (q (w 0xbe20f802e80e3 0x85e0cf87730ab9 0x8b623a876b0c25 0x8be0d985d303b6) (w 0x72a11cc19d0c11 0xf3c28280771026 0x742df82070446 0x1a6c07d847503b6))) (q (q (w 0x1fb411c85ff05ee 0x72e0d9822f0456 0x174a111c205042d 0xbc28041cb8396) (w 0xeb434283270096 0x11d422287b7050a 0x76c11580870d36 0x72c11c82f70366)) (q (w 0x8b2025c5d3045e 0x2940e5c1b303a2 0x8e4025845703d6 0x2961da84368097) (w 0x1bba025c04b0c49 0x8b6115807d0f3e 0x1492111c01d0445 0x8be244848b064a)))) (q (q (q (w 0x8b2122c1db0ba5 0x1dc4310422d88ea 0x9dc0e8822b0c36 0x72c04387b70502) (w 0x92e0d982390096 0x14c0dd844b009d 0x92c2d085730c5a 0x115c3db82810602)) (q (w 0x72c0d980870472 0x180a027c5d30096 0x21c02787c9045a 0x1c3c000804b0366) (w 0x1c1c027405388ae 0x14e02580530602 0x13c02982fb0e0d 0x1bca025c6250096))) (q (q (w 0x7140e3813f027a 0x4c00085a4809f 0x12c2098457048e 0x4e0b386ac8003) (w 0x11dc20787750859 0x4f623c862480a7 0xe741d1874d0e45 0x81c2df413f874e)) (q (w 0x6ee1de83108367 0x9220e5c4930d8d 0x64027422d8f02 0xb5434882d0809f) (w 0x1142125c3a104c6 0x1cc4195821b0cb2 0x85c2f2424f8c36 0x174c1f080fb003a)))))) (q (q (q (q (q (w 0x1cac20d42178442 0xf34310878908ca 0x17fc2f283e301e6 0x85c1ae85d307c2) (w 0xcac312824f0fb6 0x86c39884510fca 0x186a09ec13d0442 0x18f434a42178cb2)) (q (w 0x11dc07d824f849a 0x4f62df813d0442 0x25a127c477049d 0x74409e40978642) (w 0x125c0278094827b 0x1094084404f8c86 0x8642f2410980fa 0x140c299805284d7))) (q (q (w 0x11dc12685050cbe 0x4f431280ef0442 0x88408440538172 0x42623c80528173) (w 0x1b54298804f0a71 0x17c07782210c36 0x13e21181eb0776 0x17fa13ac6530499)) (q (w 0x7ac3d78109009e 0x1142027c053027a 0x8b410b819f04d6 0x741cf813b0d9a) (w 0xa8c1a085ff0ba6 0x3bc11082c30212 0x202a116c04f027a 0x186c07985e50432)))) (q (q (q (w 0xa8c2b983410ba6 0x14c11082c308f2 0x13e310822d009e 0x13c05cc0b90c25) (w 0x4243f4404f827a 0x1ca2079c04f00a6 0x14141d682490d0a 0x1b3c36684bf0c36)) (q (w 0x17c07782210ba6 0x11e41fb41098bfe 0x14c09e80f30212 0x2e409e404f809e) (w 0x514122404f809e 0x189c029804f010e 0x160c125404f833a 0xe8421785810a66))) (q (q (w 0xd041774053881e 0xcac0cd84508173 0x13c101847908a6 0x6cc02740f38c4a) (w 0x802079c0f30213 0x147408980b1088e 0x15142a1848b098a 0x1184190831d067e)) (q (w 0x884128819d01fa 0x128c04d411381f6 0x71403c817d0226 0x81430c8807038e) (w 0x13dc284854f04a2 0x15fc2c585890c86 0x88420c84770d3e 0x3ec02780b501e6))))) (q (q (q (q (w 0x67431381d10212 0x134426a82e8809f 0x9e437784f109e6 0x17fc309822100fa) (w 0xef417b861b06aa 0x182418b86210726 0x1fa432487830776 0x189423c804f03d6)) (q (w 0x6b40b6409b8ba6 0xe6069810d0072 0x6ec05282850f6d 0x7e422940a585ee) (w 0x34e23c87e708a2 0x32a079c56f07dd 0x7740e540c7818e 0x88436040cb8442))) (q (q (w 0xb8c04085768213 0xa843c8410d85ca 0x7ec0c1845a8227 0xc143c1413d846e) (w 0x60e02f878c82db 0x66e40f87b90e3d 0x2820d6c7bb0959 0x186440140a1873e)) (q (w 0x6ee17582828367 0x6b61aa813b0359 0x175a0e5c4450eb5 0x183430b8629014a) (w 0x29602780870136 0x7ae0f8847f0c99 0x7e62f2820d0e75 0x1ab405580ad0b29)))) (q (q (q (w 0x56a100c44503fa 0x3e400b83530092 0x5160a2809a8093 0x1aea116c57b0af9) (w 0xc403842378e6a 0x53c07f80d880e3 0x7ec061817d008a 0x13f4404824d038a)) (q (w 0x74c20c850909ea 0x87c13a40458442 0xc8c26140c3866a 0x3fe03a81bc81b3) (w 0x59c08b414f824e 0x100a08bc359026a 0x56c0aa8017026a 0x11fc21d415b83aa))) (q (q (w 0xcfc11d83e882cf 0x1434289849f021e 0x10c03d82a904d2 0x5741a780d9051a) (w 0x25404782d70e6e 0x198c24b85330a9e 0x15fc2c585810b12 0x103c20c805f085a)) (q (w 0xefa021c32303b2 0x2560d28439060e 0x12a206cc2fb0875 0x39c047410f82fa) (w 0x2b402a408f80f6 0x1b14246848b00ab 0xe8c21740e78c86 0x1114275415d881a))))))) (q (q (q (q (q (q (w 0x9160f6864c82fb 0xeea124c2f905b5 0x84c3e9424b83e6 0x6027800084eb) (w 0x2f435e810f02ad 0x1c9a05ec01d03b2 0x1040ab410f803a 0x19a4310404189c2)) (q (w 0xa261ba862a850b 0x1882146c38b0c41 0xe44310428f871a 0xa861d786208537) (w 0x1882151c3b30c41 0xec431042af876e 0xade1f88620856b 0x1882140c2810c41))) (q (q (w 0xe2431042b98d16 0xb2e3ce8620858f 0x1882152c3750549 0x1a9c31042cd8fd2) (w 0xb561fa862085a3 0x18c2017c02f0c41 0x66c31042d786ea 0x2561ba80948337)) (q (w 0x242172c2f505d9 0x125c076801d045a 0x9ec0fb409189c6 0x8b6207842e83ef) (w 0x1f5a100c2090401 0xbe430942b38566 0x55c0b8815885d3 0xa04173861282e3)))) (q (q (q (w 0x6438042e784ee 0x92603682488033 0x16a4025809b0c4d 0x7340f781f30be6) (w 0xeea04dc147084e 0x4c10041ef83de 0xf6c0c6817683e7 0x63617a82b882ef)) (q (w 0x820a2c1470289 0x9c0a642b983aa 0x4142144027857a 0x1232082c3ff080a) (w 0x53638d8159002e 0x6aa042c2810109 0x8d401742ed83ca 0xbc632f8698805f))) (q (q (w 0x72a0bec41f02f9 0x21c0a241cb883e 0x32620f80c8828b 0x43a08bc11f022d) (w 0xfe4082410f873e 0x47e0ed8222820b 0x6b209ec4450279 0x109408641ad8846)) (q (w 0x2560f68094821b 0x10a0d9c1d50365 0x8240f9404381e2 0x1dec15a812a83b7) (w 0x88408f412b8422 0x88e14082e483e7 0x15c02f86f90b7d 0x192c0eb802085cb))))) (q (q (q (q (w 0x17ca010c41303ae 0x11fc0f742fd8096 0x99c288852483df 0x6640d086f284cf) (w 0x4ec00e80a10af6 0xc1610882b085ff 0xf02184c1d90295 0x83417642818502)) (q (w 0x10640eb842a841b 0xc463e583e2861f 0x974349804d0165 0x79408180650076) (w 0x2ce0568634809b 0x93a18bc1270e19 0xe4c0af424f8442 0x53e108814e82bf))) (q (q (w 0x884384431983c6 0x7c60f886e6864f 0x1234379851703ed 0x69a0fbc07d00f6) (w 0xfb20b8c15902e2 0xb8c13e85170ad2 0x15e422f84070882 0x10c42bf853b0cc6)) (q (w 0xa3a198c33b08e2 0xb8c22f827707ca 0x10b42bf853b0cc6 0xcec23883f9080e) (w 0x11e023834c868f 0x121c28a43498cea 0xff4171827d0697 0x197c376842d00fe)))) (q (q (q (w 0x166c2cc84f509aa 0xe9c1a385790b3a 0x75c19d84190726 0x4d409d813308e2) (w 0xa4c156829e868f 0xe4c2698331007e 0x4cc1f28277051e 0xb8c1be8139069a)) (q (w 0x2040e28185080e 0x14ec22f84410dda 0x16242a784430c86 0x198c2bc83f9085a) (w 0xfe19d84710832 0xab4149801b003d 0x127c08687a70932 0x4e41c9834d007e))) (q (q (w 0xdf4269854f051e 0x4cc0c2858904ee 0xf940e2842d05c6 0xfe420384430882) (w 0x15e422f808100fe 0x190c29d86630dda 0x11c43b4833b0832 0x142c2b183aa8037)) (q (w 0xb5430d401f84fa 0xfe2df821b081a 0xdec13b8393064a 0x106421683fd05c6) (w 0x19c2086c31b0862 0x1ab42ec816902ca 0xfe410c8211008a 0x116238820309fa)))))) (q (q (w 0x114c240812b0ba5 0x42c3024139884e 0x11409c85cf0b4e 0x20422b831b021a) (w 0x1354171837b038e 0xd1c19d83fd0b36 0x167427a81c50862 0x10b420683f90af2)) (w 0x106400d857f0d3e 0x22c4710ed2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,116556756066369),(6,1044936279962468501),(9,11585127269531161829411),(12,12101532526851584630801),(13,15237582628563058147384),(15,3874275677621411438632),(16,4686017994055792517161),(17,479174070493893844961984684972169247268884),(18,8560158546095726952593),(19,2474746160557424394481267909402665),(20,10256772556582583205911),(21,125906699354265),(22,8117522243524337074217),(23,124830150740991243000266808),(25,13134568226422339960868),(26,222654191878160),(27,17047216273),(28,475425800982442559494228762776),(29,77380661164111953577509021),(30,11073323048),(31,628943665771969999827616186396),(32,49183890307792841106855719423296438289),(33,38690090790141218743623705),(34,314473343416029701866269376528),(35,12987084340327048552465),(36,58492035724723064825033463455528722449),(37,8523808833),(38,9445881489759759736985),(39,5704785945),(41,633861874474044554972848652308),(42,1860033377294557203),(53,96718788228421268019716125),(56,8117526762518536781981),(65,107598678076772488548032553),(66,972895730502140006),(71,10330428899900858245140),(72,8782540871974307098654101899255828),(74,9445854487402106789991),(75,1531279404348055572),(76,12618036868861838139465),(77,16711622825),(80,732891635790277062173288349721),(82,633863385705038484563487424537),(83,125907840237725),(89,477423344225067035),(91,5760432122308610196046451635814416),(92,1148538315999994006),(94,402914429117410934125259845071624225366032),(95,120957890175130),(97,552178988451947050921619816480),(98,1585337443752861719),(99,10330460438842279403528),(100,15237582596125384499227),(101,38690090871222503368663081),(102,11437512784544570679343),(103,871548476677620044941972733970),(104,130869688240410236721250326),(105,1148554808472862893),(106,58488628277434375728831376117750546448),(107,7047484989208865742996),(108,1153058408234557624),(109,14631002263),(110,1612349146651205673),(111,299617156803692288304013049892),(115,68623788817196245988544469730056151056),(117,1351724),(118,84626873593023827017891857),(121,4649079464410648657936),(126,871606506445257733636612358161),(127,117110606332068),(130,38690164671705201660174372),(131,106114550341785),(132,1396172513696219177),(135,89464311009555304971272217),(136,106113879220377),(137,130307430506668),(138,106114483298452),(139,1860042174461452323),(143,250085953230210760012963512345),(146,8707709976289488478357),(149,125907034775654),(151,15906676780),(156,76775239145209991804010536),(158,115464000905005954993979439),(159,95115876835369),(160,140203102052525),(162,9408960966815872720921),(164,14295834777),(165,1693423287000793144),(166,402911603534270138599555542141780420141074),(167,117110941876393),(169,1540300897388240966),(173,51513588744376376081640293715467771922),(174,13872496543862459138089),(175,6789163018732612681833),(177,126034354072506568654004260),(179,136903694753976),(182,1148554808472830105),(184,413832541721234287001748207911437521256456),(185,12987084339227469807647),(186,12684099612),(187,71635791580667146774282380),(188,93694961032856552475967504),(189,11437445230550160056342),(190,210015311880286),(192,4095636601008636149803),(193,10330568541177932652569),(197,131403519107230),(198,968391031363125350),(201,140754602549415),(205,9445881512850175098982),(206,8523522113),(210,140754200232089),(212,13134568225872584286281),(213,103366442459289),(214,302092432234885799151720013846),(215,140753260814524),(217,93696104636396486587990032),(221,122610110759111),(223,124826313813717560658141241),(224,1072087508416955247032837283848),(229,210015311880302),(237,11585127269530155065360),(239,11474127033020337782792),(245,136903493427353),(247,136904567169193),(248,1153058407294967961),(249,30528070462662865798299673),(250,74960485212600413229088916),(251,59485346393230876877307898692897005584),(252,106115221323820),(256,94905362591991030631079952),(262,12953428121),(267,15906586724),(270,930969599633477189229926088745),(273,999917329072070758),(274,107598678072269438676475945),(276,1396163717603196959),(278,13872496543862660702264),(279,32039965719528043280818194),(280,26575626256),(283,8449599694788676255892),(284,14228119617),(290,140754200207513),(292,120960709206169),(293,1153058409173819545),(295,4464494907544192876576),(297,792320315233275868624284024861),(307,3911115113777477517381),(309,1548332),(311,127558718398628),(314,140753260519597),(319,1468229558380732439),(320,74961998025784283379335270),(322,1153058409173942374),(324,125352446599271),(326,130857454321766),(328,103365435695257),(330,11342684313),(331,103366442426521),(333,130855172620390),(335,4095654622005155168302),(336,128108474212454),(337,136904835670118),(338,9445881505155003195495),(341,1585337443887456288),(343,128106594902118),(344,12617851033),(345,130307833176221),(346,128108473950310),(347,140203773485158),(348,1396185710385766425),(351,1860056471199981597),(355,127556637753446),(357,1153058406153920614),(358,140754199847014),(360,999917328266346598),(363,131407545745511),(364,14765719765),(370,7121271964948981030933),(371,103370574064449629555695641),(372,119311307055190),(374,106115489964185),(376,15532703510497325490232),(382,12885942392),(383,6003850765341599136523349137760279),(386,12953395353),(388,1693423287000793113),(391,13872528070710125199401),(392,71637267522876469729919132),(393,141303888740479),(395,12953395348),(396,14295769257),(403,38688836253903923938852889),(412,732891938021731961982089986073),(419,38387859357756107799207975),(420,7139725131523341356374707306741777),(421,21944877074),(447,12885368857),(455,7261736540480787026938862326505542),(485,11585104776274653986842),(490,1148538315932745878),(496,15906586797),(512,1396170314471637030),(523,118761551339668),(525,122610177982655),(536,1693423836756508728),(537,140204444418241),(543,1153058407294771353),(548,13872528070710125199425),(556,115457138711704186634616879),(560,1585337443887226897),(574,11437512784543563849744),(577,18589433874),(579,26374062098),(581,26642497554),(582,217706389553168),(583,27447803922),(585,11843386222602208837688),(586,3481897),(587,3547417),(591,213858098855952),(592,215507366297616),(594,220455168622608),(595,10330428905398147907601),(597,15385134061507276718162),(600,3252501),(603,3252503),(606,107598678076773038303813667),(610,3219739),(611,124826092412252982573097042),(615,3547421),(617,3514697),(618,3514711),(619,3416379),(624,2454463750953809414862041415729188),(625,3547433),(626,3416365),(627,3547437),(634,3547447),(635,3383611),(638,3547451),(639,4685864854623212732441),(644,3547457),(647,3219781),(651,3252551),(654,216061149134924),(655,12544308438262509412371),(657,113643491687329512737407017),(658,217710416576588),(665,3416405),(669,3383639),(670,36573843380488864300204052),(671,742796666782169733297973993489),(672,170432825589798),(675,15237474500387270852643),(679,3514721),(683,454917994230415378),(684,3481957),(685,3383655),(694,17114562753),(700,14093889002893577216062),(701,89464347826476211411116040),(705,3416421),(706,16711622720),(710,17249017920),(726,1720445434923245630),(734,12544308434414017421337),(763,139650862153791),(766,1026930674324283433),(780,1396180759429242905),(790,1031445275377049801),(793,17181802689),(795,15705284821),(796,184669027212345360),(800,21270102396309607775916315100404187168),(801,3383607),(803,463906498767298592),(804,140754200363177),(805,11474419814281224454200),(807,1396172513092091926),(810,108203214782563847118798889),(811,13208395738412560998441),(812,15906676954),(815,3449209),(817,3383679),(818,125906699354260),(822,140751784083629),(825,1153058408234655928),(826,316951037953367145274854064160),(830,140752857825453),(831,97318120980524),(832,869289847181066376),(833,13134626772667739963428),(835,106114751733918),(838,11806208974138999439392),(839,812155164550267830263058317320),(841,140200686117008),(843,881448370804924729788666847273),(848,12618117933655130808342),(849,140204444451004),(852,140203571814588),(853,170432825589782),(854,1414200106143940650),(856,127558718496937),(857,17181671617),(858,17114693825),(859,125357748330601),(860,9445881488109754237089),(864,1396172513494892585),(865,1548316),(866,1396180759429373993),(869,10330505479787026522132),(870,30528513220555479160430617),(871,84627500849882924891447316),(872,1153058408234418329),(875,17181671452),(876,12101532526851450347528),(877,287234733911821992300393078820),(880,732891937394493123879929782280),(881,136904768495800),(882,36573843258876829008003101),(887,1396163717401870361),(889,207184276234625040),(891,1396185706224885776),(892,869295894159401108),(893,2596448042191390533248481524785184),(897,122060489269402),(898,990910129817329812),(905,10330428896601719332872),(908,12544308438262644121620),(910,767607453517925063802505838612),(912,1153061707172241598),(914,125352446599209),(919,17249017982),(921,96718788507646094183997465),(923,1531287651087982612),(924,14093889002893308837953),(928,17248559230),(929,17248010304),(931,89467041267289802433413156),(933,1148554809747972280),(935,15905620012),(936,6003850751135540083360996754907157),(937,12683935772),(938,1531270607986597908),(939,106115556016156),(940,14905257468874591666192),(942,103366442385565),(944,122060220317767),(945,12987084358468923293725),(946,89464606297072073175277604),(948,4722938487855238283289),(950,387349155137470482),(958,106115221454996),(959,125908578640020),(967,12987084340325773451281),(969,1049464070926041191),(972,140752186941628),(973,12544240880419002884121),(977,120411020501140),(981,10330428905398147923985),(985,1787947745710120981),(990,11585104751532018212890),(995,140204444549304),(996,1121506819476488249),(998,210015311880279),(999,136902151053469),(1002,12544781329417523314756),(1006,15906586668),(1007,8707709976289488437405),(1008,125908847075476),(1009,12101532526851584761873),(1010,17181548732),(1011,140204444328124),(1013,136903761911961),(1017,136354744041577),(1019,11437512781244827639827),(1020,11437512781244827607059),(1021,1441222253865271325),(1024,58337681405931764137042073),(1025,767558489734834402332453781520),(1032,12101960385858816737288),(1035,109959283810345),(1037,140752186736797),(1038,129207985799332),(1047,38690090808144070837731357),(1052,36573843258874629246492701),(1055,6789163015433339715732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2376025,get4 s2376025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2376025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1141a6828b003d 0xdec1a3840d0a92 0xff42cd84d505c6 0x13d40e284310676) (w 0x10b41fc85790b3a 0x11c420c801b0afe 0x145c29682ba808b 0x15241a6828b04fa)) (q (w 0x166c26a82e306f6 0x714218833b07fa 0xfe42bc859d09ea 0x106400d857f085a) (w 0x42e022829908e2 0x4e42e782910b4d 0xc6c18f85bf0436 0xdec22b80450216))) (q (q (w 0xff42cd84d505c6 0x71421883470676 0xfe42bc859d09ea 0x6c2bf842d081a) (w 0x11623887690832 0xc6c01f878f003d 0x9dc1bd80450692 0x13540e282e3068e)) (q (w 0x15e42ce859b09ea 0xfe41fe840d0726 0x15242bf842d0862 0x11c422b84190036) (w 0x1b418b401b8676 0x7e09585a70c0a 0x172c2e7806d0cc9 0x7e108801f0b3e)))) (q (q (q (w 0x171c2f582b50d61 0x1034207801f0bde 0xc142d2401f839a 0x8bc1a4403f8632) (w 0x2ac05681690402 0x4c3de81fb015e 0x5d410c85d9088a 0xfc2d182b10406)) (q (w 0x524141401388e2 0x4c2cf85cb058e 0x197c21483930832 0x166c2cc84fd0a9e) (w 0x11c417087cd0b3a 0x75c0ec801f0676 0xfe20c801b03a6 0x167407a84fd03b5))) (q (q (w 0x176422287cd0cea 0xac40ba82190646 0x11619d85c70b46 0xd341af82a904d1) (w 0x2c41e540ab859e 0xc7419083230a3a 0x145428784c50156 0x20403f827d0956)) (q (w 0x13f426a86a102a6 0x15e42ce85970b36 0x14c414382bd0676 0xfc2bf84290a92) (w 0x74c0eb81d9003e 0x111420c84710036 0x20633187cc80ff 0x1ada03fc47100fe))))) (q (q (q (q (w 0x10a402285d30256 0x7c23881bf0afe 0x6c0e981d703b2 0x111403f803f0832) (w 0xfe2388080803f 0x54c1bb84450955 0x1f342cb859b09aa 0x7c01f857f0852)) (q (w 0x103c20c8471057a 0x153c00985d2803f 0x15e42ce859b09fa 0x74c19d84710832) (w 0x7c00d81d903ae 0x6e11a8013888a 0x5440d3857b090d 0xfe023834e803f))) (q (q (w 0x2002022c075046d 0xde4146404783ca 0x1fe099839307ca 0xdba040c19505ad) (w 0x189a055c3930cb2 0xd0a056c62508e2 0x12c31340af862a 0x1fec206849281eb)) (q (w 0x74c20c85bf0c36 0x136107804c8217 0x1a8c3f383110d51 0x6a41e98450821b) (w 0x8443cd85370ab2 0xe9c0f083388257 0x10641ce86548273 0x5460cb81588293)))) (q (q (q (w 0x1fea0a9c0e902e5 0x144030416988ee 0x12c425b802905a6 0x11dc07e80c5091a) (w 0x342028c04f081e 0x18603d80c9067a 0x119a062c3c7098d 0x1d416e40c9847e)) (q (w 0x76421640d184da 0x8f403040fd8832 0x9041a1406181d2 0x112074c46508ce) (w 0x82022c32f014e 0x19242e94021873a 0x97c1208686814f 0x84c2f2417384ba))) (q (q (w 0x64c35c816082eb 0x9400680030d26 0x11ec10881730372 0x108c013400d862e) (w 0x156c1c78098804b 0x9e21082790a76 0x26620f823d1005 0x58622c803f0941)) (q (w 0x5ce1a687550575 0xaa0c2c2350d59 0xa7a015c1e50422 0x3d42f9419387ae) (w 0x186c09882e4832b 0x6e600d8740834f 0xf3414d82810519 0x6be0d78636837f)))))) (q (q (q (q (q (w 0x9ba028c051038d 0x1552100c1310542 0x6a61aa81a9004e 0x84e35987e50665) (w 0x18e3fc848300c5 0x2240e0817f0de5 0x2843b640898116 0x106403e81c88117)) (q (w 0x186a10cc56109ea 0x3762bf855b01ba 0x15b435a8329042d 0x11c410bc5ef0c3e) (w 0x574218860508ee 0x75c20c80dd045a 0x195c21740dd873a 0x136c24a855b0b0e))) (q (q (w 0x8be1ce81d70832 0x1d6211bc22d0c11 0x195c325423d806a 0x106403e82190c9e) (w 0x86609d839d03ae 0x125c04486cb0479 0xdca044c17f00f6 0x224134c6d904c2)) (q (w 0x43c17f8119025e 0x22c1a5827b003a 0x5241c286c106b6 0x156c26987f70c9e) (w 0x15fc2c585890c86 0x4ec1ce81d70832 0x16a410c822f01ba 0x4bc134823c8113)))) (q (q (q (w 0x5fc08c82ff003a 0x1ec09d80a1021e 0x18b410881ae8117 0x22c30985f30bfe) (w 0x13d426986c10392 0x11bc23b85610abe 0x10bc11b84310cae 0x37410c822f0112)) (q (w 0xe740eb84190b52 0xac2f940898276 0x22c10b86048117 0x103c206847708e2) (w 0x75c20c842f0862 0x322045c089073a 0x96c08381010316 0x11ec10881e504ba))) (q (q (w 0x11c08c87468193 0x222023c20f0222 0x2262f980dd0056 0x8f206ec1410be5) (w 0x4060aa804102fe 0x54206ec0dd0c4d 0x560518259002a 0x75c36082210111)) (q (w 0x226045857f0c86 0x189a045c2210bed 0x15fc321813b0a82 0xc6c2b6410783ae) (w 0x16a4078834f021f 0xf9423d846b066a 0x87c2c4854f0112 0x75c2bf86430d82))))) (q (q (q (q (w 0x1d0c2334107820e 0x2241f281070116 0x87c09d85410212 0x75c2bf86430d82) (w 0x5c23081c0820f 0x15040848742825f 0x75c09d857f0c86 0x740b881fe8283)) (q (w 0x111c1e482bb0162 0x13a429484c5053a 0xd424f84a101e6 0x138c1a882ab025e) (w 0x7a058c13b0466 0x12840ac815709d2 0x2c407c808d006a 0x1fdc0a0846b066a))) (q (q (w 0x138c27b808907ca 0x4242c4854f0b16 0x87c0e485410d8a 0x75c32186c10466) (w 0x10641ce813b0afe 0x150431385a9020e 0x4ec0eb857f0c86 0x162c2718046803f)) (q (w 0x22c00f839d043e 0x75c2bf86430d82 0x151c06740358276 0x6f4072811909c2) (w 0x138c02b87f9002a 0x87c2c4854f0b16 0x190c0e480770d82 0xe7409d857f03ae)))) (q (q (q (w 0x11e00f81e50832 0x12942a2833f007d 0xb4c01484b9096e 0x1794023853d0e6e) (w 0xc8c0f282110356 0x1604299839d081e 0x72436285890a9e 0x7c04382330832)) (q (w 0xd42e186c10116 0x75c2bf86430a82 0x18c05b40298276 0x5542a3831b0342) (w 0x44072811905be 0x1b42f28015037a 0x1b140f282110356 0x21c0e48077043e))) (q (q (w 0x150430686c10116 0x170c014813b0c86 0x162c27184cf006a 0x15fc0eb86430a82) (w 0x7c20c839d0276 0x1b0410f80c8802b 0x7c2bf81d70c86 0x190c08485f3002a)) (q (w 0xe74218857f03ae 0x854228401583ae 0x16a4027858c8053 0x26c0a740358c4a) (w 0x364309403f8c12 0x4ac38c80478bfe 0x26c208805f0646 0x1f3c2df8035059a))))))) (q (q (q (q (q (q (w 0x18e213803f010e 0x3643e481830c25 0x14e424b812b0bfe 0xd4166809b00c6) (w 0xfc04387cf0b7e 0x7bc30d4035884e 0xc142d44035806a 0x1f5201ac035007f)) (q (w 0xf4c013844f0a62 0x6a4208826306aa 0x17fc309861b057a 0x1b4412583930c12) (w 0x29c0b682cb087e 0x12c04d81470e5e 0x109c0ca81450b52 0x1d72013c0350be6))) (q (q (w 0xe405f4035824e 0x16a4027860900e2 0x141201cc5f3052a 0x186c126840d05e2) (w 0xe42f28045040a 0x11dc10d84190442 0xcbc07d80270c4a 0x16a42f9804f0c12)) (q (w 0xa201cc1cd052a 0xa610a881b0fba 0x86c01a81e30071 0xe60db883e806b) (w 0x71422d807f0861 0x141432186630cbe 0x16fc0e987fb0a02 0x18942098477006a)))) (q (q (q (w 0x189c1138445004e 0x2a438140458be6 0xfe405581fd0682 0xc9c07e84310c26) (w 0x88409480f7040e 0x141432f850109ee 0x189423b81d30ff6 0x18e01a85bf004e)) (q (w 0xe404e815f0861 0x7a414b806d0efe 0x1dc09980630b52 0x190c32f81c7038a) (w 0x8843fd85010a0a 0x16fc022841903a6 0x17cc0948477006a 0x93a01cc0270c4a))) (q (q (w 0xd42df80f7040e 0x18240e980270c4a 0x17cc01386250072 0xd423b810a8073) (w 0x9c31280390be6 0x84415282128073 0xd4022c47b0d66 0x153c01140638072)) (q (w 0x16042c484970a66 0x76407883090b16 0xc8c207814700be 0x189423880350b7e) (w 0x18c313803f004e 0x602011c6090072 0x61409e81cb012e 0xcdc27b86630a66))))) (q (q (q (q (w 0x10c33a857f0b02 0x16a402f80f10612 0x10642078039060a 0xd42df83230046) (w 0x4c23884450c12 0x4e11a80270c4a 0x1c09281770d01 0x19fc08a81230006)) (q (w 0x16fc10182090bca 0xe01c8247006a 0x76430d80530bfd 0x16a415a82af00be) (w 0x16fc23d8305001a 0x9c3128419006a 0x1824009862703c6 0xe00180390046))) (q (q (w 0xe00183190071 0x70a003c05b0e25 0x363d586390132 0x66424580c70919) (w 0x2842bd817b0342 0x4e09d801d05fe 0x1ec37981a10299 0x4ec3fb81870392)) (q (w 0x1f413d40238236 0x8c20081c30706 0x1fdc08d84870a2a 0x7dc0e440238276) (w 0x4c01180410eca 0x125c2ad8089081e 0x190c3fb858b09c6 0x4ec1ce822d0afe)))) (q (q (q (w 0x1b82009c1e10832 0x45c0804017802e 0x39c23e8639023a 0x16fc04780ed00aa) (w 0x13c207805700de 0x138c24b857f0c86 0x78420c822d0b16 0x174c39286090c36)) (q (w 0x43c28f40238006 0x1bcc37b81b30c4e 0x4b42f28117002e 0x8c0de81190d8a) (w 0x160432184e30a66 0x1c94116857f0b16 0x174c0f0840f0c36 0x13c2f982110006))) (q (q (w 0x162a011c6090832 0x205c3a785230122 0x3c10083730bfe 0x4c40de806f0b7e) (w 0x103c011835d034e 0x84400185d303c2 0x182420c804f0be6 0x1eac13f8018801f)) (q (w 0x122c247848d0a32 0x125c003858909a6 0x103c20c85230b16 0xc2e981e1003a) (w 0x150406e85e4800f 0x186400381350af6 0x162c32184e30d8a 0x205c00e85230afe)))))) (q (q (q (q (q (w 0x78420782010bfe 0x106402780030ba6 0x1d4400640078c12 0x147c16980490c72) (w 0x189c237831b00c2 0x174c35a845108aa 0x13c2f982110006 0x6627184970c86)) (q (w 0x352011c1b5001d 0x11f40bf823d044a 0xb04030804902b6 0x64313846f0636) (w 0xf4c35a845108aa 0xd9c1b1826304ca 0x190c02785f30422 0x174c2c1853309c6))) (q (q (w 0x1b1425040278006 0x5c0cd80ad02a6 0x121c18687dd054e 0x1f9418d851f0aae) (w 0x17cc10884270d66 0x14cc2718643009e 0x16242a78027097a 0xcc132840f0b16)) (q (w 0x17fc17385810b06 0x15fc29d83d301be 0xc2e981e1045a 0x112c01640358832) (w 0xd4016c46f04ae 0x3c02785f3010e 0x182400387250c36 0x174a01ac0030ba6)))) (q (q (q (w 0x17cc0438003005a 0x16fa016c609009e 0x48401680290b7a 0x13c2f9840f006a) (w 0x1604299861b001e 0x10640038725045a 0xc2e981e10c12 0x2b42538172805b)) (q (w 0x1dc1ea82f3066a 0x14b42ff871d05ce 0x98c16482c50fba 0xd8434b86130916) (w 0x102415e82c106c6 0x109c1e984bd005a 0x15fc29d8643081e 0x160c299858b092e))) (q (q (w 0x16242a7861b0b02 0x10640038725045a 0xc2e981e10c12 0xb4418582ee805b) (w 0x4742438161066a 0x109c2038409004e 0x16242a78663010e 0x3403b81b90c26)) (q (w 0x103c22a831b0a3e 0x160423780610a66 0x125c35a86270c36 0x8b42bf86430b16) (w 0x114420c80070e4a 0x13c2f98211005a 0xc2e9860903c2 0x16fc3ef85e4801b))))) (q (q (q (q (w 0x3400c85bd0242 0x8c016845104aa 0x13c2f98211081e 0x14cc2c5857f001e) (w 0x16242a7861b0b02 0x10640038725045a 0xc2e981e10c12 0xc01085d2800f)) (q (w 0x123402f80ec801b 0xa436286190b7e 0x474245800d0e86 0x4ec00980270fee) (w 0x13c2f9840f06aa 0x125c2bf86430b02 0x8b42c4854f0b16 0x174c0f08415073a))) (q (q (w 0x11bc00f400d8006 0x21c00985e50cfa 0x78420a839d045a 0x3430d80030ba6) (w 0x13c2f98211000e 0x11dc00a40078c12 0x3e00185d3001b 0x11bc00180150ba5)) (q (w 0xac00785f28027 0x3e00385a90c36 0x1a41e9808303f1 0x10bc2c0858308a2) (w 0x174c1ce840f03ae 0x16a40f284150006 0x342f940198422 0x174c00386090032)))) (q (q (q (w 0x36009800f0006 0x174c0ee80f7049d 0x1064065400f8006 0x182420785d30027) (w 0x662f2800308ee 0x160c16984090d2d 0x11bc109401f8a66 0xc18785d28043)) (q (w 0x2cc11887bc8047 0xcc02e82650916 0x7c29f84bd044a 0x160427b84e70b06) (w 0x414011857f0b16 0x16fc19182090042 0x4843928609081e 0x1c2d4802b0c36))) (q (q (w 0x28a00fc0030ba6 0x2400280bb01b6 0x7c03281030222 0x17cc01581e50226) (w 0x1c2d485e50032 0x8a40bc400587a6 0x2e412886130346 0x30403b80e5013e)) (q (w 0x8841958031038e 0x6ac20c80690216 0x15fc2c586430a12 0x11dc00084310c4e) (w 0xf8417685f303ba 0x174c002813f07be 0x182400385a90006 0x88436280508003)))))))) (q (q (q (q (q (q (q (w 0x17cc00185d302d2 0x6ac20c81cd05da 0x190c28485330a9e 0x15fc2c585810b12) (w 0x11dc22a84310636 0xbb40d585f3039a 0x1600185d3027e 0x174c004c4770025)) (q (w 0x142f2840f0006 0x1dc16883c0800b 0x5f4355802f066a 0x75c00d8613088a) (w 0x8c2bf86430cc6 0x1ad43928627015a 0x400285f30056 0x103c21380030ba6))) (q (q (w 0x182400680070b52 0x16fc00785f28003 0x4101821b0422 0xa8c2ff40018c12) (w 0xaf403e81ac800b 0x186c3c982fb0c26 0x1e00185d303aa 0x3603781310df1)) (q (w 0x6c2007c16f02d5 0x5bc1f1401382de 0x7e1ed85e48033 0x1792010c0d30bc9) (w 0x9d42f240238cda 0xb60d585e4804f 0x432017c16f0225 0x8342f2403182de)))) (q (q (q (w 0x7540ef82b8806b 0x1b8c1dc85ff003a 0xa142d4805f01e2 0x161400185d30056) (w 0x189422b8195033a 0x11a01cc2c30002 0x174c0ea86cd09fe 0x5940c9403f8006)) (q (w 0x156406281fb0066 0x14dc23184f7057e 0x58c16785970a62 0xc8c01283a504c6) (w 0x8d420f84450822 0xcec15e82090242 0x940f885fe804b 0x16a4368802d0c26))) (q (q (w 0xc2e98235007e 0xe430d819d0b0a 0x189422b81950422 0x1bda012c2c30002) (w 0x58c27684dd002e 0x114c151831b0bfe 0x10e41c98445000e 0x484208821102ce)) (q (w 0x754014800d0c36 0x6742c280250b7e 0x43128457032a 0x1e00185d30586) (w 0x97c01b81890025 0x1c2d4810304ba 0x84401285bf0052 0x6740ca85850b1a))))) (q (q (q (q (w 0x4312800308ae 0x13401840078586 0x17cc10880350056 0x1192009c0010c4a) (w 0xc5439082850102 0x1f9c2288333005e 0x191c14240258d46 0x18940f680030ba6)) (q (w 0x73c346402b8002 0x186c09081630a06 0xc8c10580f70056 0x17fc3e383930b7e) (w 0x18940f681a5060e 0xb0c009819f0002 0x66a009c0030ba6 0x11441538659012a))) (q (q (w 0xc10d881b0fce 0xb2015c1a50fd6 0x7b4015801304d6 0x1894003872f0c4e) (w 0x12009c2c30002 0x1d3c2df80450d9a 0x7543a586a90052 0x13c2c285f30422)) (q (w 0x174c16180010c4a 0xbac0cd40058006 0x48407484650db6 0x186c0cb83cd0822) (w 0x3401d881b0566 0xf4c0ea8005004a 0x84435484330ada 0x16a402785f30b0a)))) (q (q (q (w 0x1c313872f0026 0x431280030ba6 0x9ac01040058586 0x114a003c42701ea) (w 0x9ac23f80270c6e 0x1822003c0070be6 0x1e003800d800a 0x16fa009c0030ba5)) (q (w 0x1cc2df402180ce 0xa60dc8612804b 0xae1ca839d0b9d 0x16fa016c32b0b7d) (w 0x104c39c40318182 0xde239804a8067 0x189201cc1dd0025 0xc3f9403b800e))) (q (q (w 0x1060e78108807f 0x1cca019c0330095 0x12c0524043806e 0x11e0f0815c808b) (w 0x332024c3d9037d 0xe9c05e404d8476 0x14e11f862680a3 0x189a02ac2410c4d)) (q (w 0x119c3134057856e 0x176232862680b7 0xd1202fc46d0c4d 0x1942df406388ae) (w 0x19e10785be80cb 0x16fa034c32f0b7d 0x2d4199406f8206 0x88c070806280e3)))))) (q (q (q (q (q (w 0xbd40424063831a 0x168c0e985aa80e7 0xc4c228407d86fe 0xb6c19682a7003e) (w 0x12c213824704d6 0x8e4181806d0f46 0x103436085ce803f 0x82c28086410c86)) (q (w 0x1a401580f700d6 0x6c309824900c6 0x1e8c0258413006e 0x7c11c830300da) (w 0x103410e401f8456 0x183c015822280c7 0x8e402585ad0862 0xdc0198335044e))) (q (q (w 0x1414331865f00c6 0x4c07782530a02 0x104c01b826b0d86 0xae00f85a90096) (w 0x1a4019c31308a5 0x109c123804300d7 0x162c284802b0472 0x12c30d840d0296)) (q (w 0x1c1200fc01f0b52 0x7a015c069004a 0x17f437d401f8006 0xdc35b882e8087) (w 0x7e115801f0096 0x12c21382470065 0x7c11c86c300d2 0x93200fc04b0072)))) (q (q (q (w 0xf3400c40338442 0x102040c05b00ff 0x4c01985010c86 0x38c12181910536) (w 0x641e6805d0376 0x9ac36180ef0102 0x113c229801f0406 0x9b416c87e103a2)) (q (w 0x182403a82df04e2 0x114a019c247009e 0x106c02e404184d6 0x2040178019079a) (w 0xb7c13887e1089e 0xdc027860900ea 0x47a00cc0410066 0x11430e860101f6))) (q (q (w 0x88400c82e105ee 0x9b43f082d903a2 0x13c304807505be 0x6601984770082) (w 0x3ec10280430025 0x9ac00181f48067 0x1f840e88033006f 0x1d416f801104da)) (q (w 0x91c0278609010e 0xce213801908de 0x12c020c72f0c49 0x17fa00cc0190066) (w 0xce07d801303e6 0xcc06883010c49 0xda019c04f0c12 0x21c03a800701d6))))) (q (q (q (q (w 0xde123804f0c12 0x186c13981311039 0xca415380370066 0x640278609065a) (w 0xdcc19486588067 0x13c30482730262 0x30c02e40438032 0xc6c22583cd00b6)) (q (w 0x1b940cf8012808b 0x15e10580570512 0x153432f803f0861 0x63c02f8335069e) (w 0x11402b83d1001e 0x7c23b82a70416 0x744196832900d2 0x182401984270636))) (q (q (w 0xdc00c80fb009e 0x18e40ab400f8086 0x7403c807b03b2 0xce03281bc8033) (w 0x1c201bc47f0c65 0x13411e4043805e 0xca022c63902b2 0x1bbc30940338ea6)) (q (w 0xfe213803e809b 0x13e22887e500fd 0xc4075809f0065 0x1b416d82df0016) (w 0x6404940338ea6 0x1f7200cc3a3003a 0x1d4c2288453005a 0xb0c000803a805b)))) (q (q (q (w 0xb7c00881f480af 0x1c03480250066 0x14243fd400784d6 0xe8c00384490b16) (w 0xec01c840d08ee 0x17cc30d80570c12 0xce034800c800f 0x2202bc0410dae)) (q (w 0x1c2f98057081a 0x10c22940098c36 0x1892021c7e508a2 0x1042d4800d048a) (w 0xe41d188388083 0x17cc00380090082 0x3c2f940078c36 0xe0018013000e))) (q (q (w 0x2ba003c06908a5 0x17406b841705f2 0x794036877d00b6 0x3400187410d66) (w 0xc3a08211009e 0x3e01986b28013 0x10e421d83010f25 0xc12386250b0a)) (q (w 0x4c0a3800f0086 0x3e00187410422 0x160c2c080470b51 0x103420a80130106) (w 0x1d0431983d3001e 0x2600480030c36 0x10ec30482f70685 0x1894002805503ce))))))) (q (q (q (q (q (w 0x13c02d805d005e 0xc3a086330422 0xd0c0a18048801f 0x16c02e805500a6) (w 0x8443cc804f0c6e 0x43a086330d66 0x4c0a380090006 0xec004c00f084e)) (q (w 0x1acc0138636801f 0x400187410012 0x7ac0064003801e 0xc02585f30c4a) (w 0x163400386088013 0x17cc0338625000a 0x76a003c0030096 0x13b427284d70a7e))) (q (q (w 0x4c0ea8235009a 0x182433983d30412 0x79c002858d006e 0xc02585f30c4a) (w 0x1c30d80130242 0x1a3a002c0090b52 0x1eca003c01d00a2 0x99c09c86cf026e)) (q (w 0x20c34183d70a4a 0x1d8c1d1840d044a 0x125c27185830a9e 0x10a42c585810b12) (w 0x11c4209840d072a 0x186c09080f10006 0xba416e400983c2 0x1b43be80110036)))) (q (q (q (w 0x17cc002800103ca 0x17fa007c003003e 0x184309802b000e 0x401280690036) (w 0x1e271801303c2 0x4630980730bfd 0x125c0f0801b0032 0x16a4023858b09c6)) (q (w 0xc209861b0026 0x5c00380f10012 0x162c2c484e309a6 0x16a402381e10afe) (w 0xfc0018413001e 0xb0c30d80130242 0xec002c0050002 0xb0c004c001000f))) (q (q (w 0xc400582de801f 0x143ab806f0042 0x2600485a900d2 0x984179801d1021) (w 0xb7c19a80770bfe 0x5f4355802b004a 0x75c238802d0052 0x15fc33186430746)) (q (w 0x4c023858909a6 0xc20980090c36 0x6000800500d2 0x14312847f0059) (w 0x1d4c03540018002 0x430480050006 0x417e8427001e 0xf407f40018006))))) (q (q (q (w 0x6c0084009839a 0xcd43b0400b8006 0x184c022878f0fc6 0x138c32183a3000a) (w 0x1642c4854f09a6 0x7404980770d9e 0x6c00080f1092e 0x18c2bf858b00c2)) (q (w 0xc20984710c36 0x11c400980150016 0x3c30485a90006 0x240ec85a48003) (w 0x40eb807d02ea 0x6213800f000a 0x600080050069 0x413583130045))) (q (q (w 0x18240018427000a 0x7c0014001801e 0x9cc000c0070002 0x1640e80008007) (w 0x2003c1310001 0x1431b40018fc2 0x1c03a80030002 0x1a)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h48 h56 h62 h89 h90 h120
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u126 := (R (R (R Z4163 u56 56) u62 62) u120 120)
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have u27 := (R (R (R Z4046 u56 56) u91 91) u120 120)
  have u29 := (R (R (R Z4061 u56 56) u93 93) u120 120)
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have u2 := (R u66 Z35 66)
  have good : Claims4 f s2376025 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R u29 (R Z1473 u25 25) 29),(R u57 Z2920 57),Z4111⟩,⟨(R u27 Z512 27),Z1799,(R (R Z3315 u112 112) u120 120),(R u27 Z512 27)⟩,⟨Z790,Z2263,Z3614,Z790⟩,⟨(R u7 Z1139 7),Z2616,Z3859,(R u7 Z1139 7)⟩⟩,⟨⟨(R (R Z163 u2 2) u3 3),(R u29 (R u27 Z1554 27) 29),(R u57 Z3013 57),(R (R Z4158 u56 56) u120 120)⟩,⟨Z592,(R u101 Z1891 101),Z3384,Z592⟩,⟨Z877,(R u48 Z2340 48),Z3661,Z877⟩,⟨Z1194,Z2661,Z3941,Z1194⟩⟩,⟨⟨(R u7 Z340 7),Z1589,(R u57 Z3116 57),(R u7 Z340 7)⟩,⟨Z704,(R u57 Z2074 57),Z3437,Z704⟩,⟨(R Z940 u3 3),Z2420,Z3750,(R Z940 u3 3)⟩,⟨(R u27 Z1358 27),(R Z2699 u120 120),Z3977,(R u27 Z1358 27)⟩⟩,⟨⟨(R (R Z461 u2 2) u26 26),Z1712,Z3236,(R (R Z461 u2 2) u26 26)⟩,⟨(R u71 Z749 71),Z2170,Z3512,(R u71 Z749 71)⟩,⟨Z1022,Z2562,Z3792,Z1022⟩,⟨Z1414,(R u126 Z2799 126),Z4011,Z1414⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R u29 Z1508 29),(R u57 Z2926 57),(R (R Z4136 u56 56) u120 120)⟩,⟨Z547,Z1819,Z3321,Z547⟩,⟨(R Z807 u112 112),(R Z2270 u112 112),Z3619,(R Z807 u112 112)⟩,⟨(R u71 Z1163 71),(R (R Z2641 u113 113) u123 123),Z3863,(R u71 Z1163 71)⟩⟩,⟨⟨(R u66 Z182 66),(R u27 Z1559 27),(R Z3073 u44 44),Z4166⟩,⟨Z599,(R u37 Z1906 37),Z3390,Z599⟩,⟨(R u90 Z905 90),(R u126 Z2361 126),Z3689,(R u90 Z905 90)⟩,⟨Z1213,(R Z2668 u56 56),(R (R Z3956 u56 56) u120 120),Z1213⟩⟩,⟨⟨(R u7 Z344 7),Z1627,(R u57 (R u29 Z3124 29) 57),(R u7 Z344 7)⟩,⟨(R u7 Z716 7),Z2126,Z3446,(R u7 Z716 7)⟩,⟨Z971,(R u48 Z2439 48),Z3758,Z971⟩,⟨(R u27 (R Z1365 u25 25) 27),(R u37 Z2716 37),Z3987,(R u27 (R Z1365 u25 25) 27)⟩⟩,⟨⟨(R u90 (R u66 Z480 66) 90),(R (R Z1735 u2 2) u33 33),(R (R Z3260 u123 123) u125 125),(R u90 (R u66 Z480 66) 90)⟩,⟨(R u48 Z765 48),(R Z2195 u44 44),Z3550,(R u48 Z765 48)⟩,⟨(R u29 Z1032 29),Z2566,Z3821,(R u29 Z1032 29)⟩,⟨(R u90 Z1434 90),Z2821,Z4067,(R u90 Z1434 90)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u126 (R u90 Z1539 90) 126),(R u57 Z2954 57),Z4142⟩,⟨(R Z570 u44 44),(R Z1843 u44 44),Z3328,(R Z570 u44 44)⟩,⟨(R u1 Z814 1),(R u37 Z2296 37),Z3635,(R u1 Z814 1)⟩,⟨(R u71 Z1172 71),(R (R Z2646 u113 113) u123 123),Z3875,(R u71 Z1172 71)⟩⟩,⟨⟨(R u66 Z290 66),(R u29 (R u27 Z1564 27) 29),(R Z3077 u44 44),(R u66 Z290 66)⟩,⟨(R Z621 u5 5),(R u37 Z1913 37),Z3415,(R Z621 u5 5)⟩,⟨(R u90 (R u66 Z910 66) 90),(R u126 Z2375 126),Z3707,(R u90 (R u66 Z910 66) 90)⟩,⟨(R Z1231 u120 120),Z2677,Z3961,(R Z1231 u120 120)⟩⟩,⟨⟨(R u1 Z389 1),Z1631,(R u126 (R (R Z3206 u122 122) u125 125) 126),(R u1 Z389 1)⟩,⟨Z728,(R Z2139 u44 44),Z3467,Z728⟩,⟨Z982,(R u48 (R Z2460 u44 44) 48),Z3763,Z982⟩,⟨(R u27 Z1400 27),(R (R Z2748 u113 113) u125 125),Z3994,(R u27 Z1400 27)⟩⟩,⟨⟨(R u66 Z484 66),(R u66 Z1756 66),(R u48 Z3270 48),(R u66 Z484 66)⟩,⟨(R u48 Z771 48),(R (R Z2220 u105 105) u123 123),Z3577,(R u48 Z771 48)⟩,⟨Z1087,(R (R Z2591 u113 113) u122 122),Z3825,Z1087⟩,⟨Z1439,Z2843,Z4074,Z1439⟩⟩⟩,⟨⟨⟨Z159,(R u126 (R u90 Z1544 90) 126),(R u57 (R u27 Z3003 27) 57),Z4153⟩,⟨Z582,(R u37 Z1875 37),Z3351,Z582⟩,⟨Z864,(R (R Z2325 u105 105) u125 125),Z3651,Z864⟩,⟨Z1183,Z2651,Z3883,Z1183⟩⟩,⟨⟨(R u71 Z321 71),(R u29 Z1569 29),(R (R Z3100 u122 122) u123 123),(R u71 Z321 71)⟩,⟨Z678,(R u48 Z2029 48),Z3427,Z678⟩,⟨(R u27 Z922 27),(R u48 Z2386 48),Z3715,(R u27 Z922 27)⟩,⟨(R u90 (R u89 Z1322 89) 90),Z2687,Z3972,(R u90 (R u89 Z1322 89) 90)⟩⟩,⟨⟨Z441,Z1653,Z3232,Z441⟩,⟨(R u71 Z740 71),(R (R Z2164 u105 105) u122 122),Z3501,(R u71 Z740 71)⟩,⟨Z995,(R u57 Z2497 57),Z3780,Z995⟩,⟨(R u27 Z1404 27),(R u126 Z2784 126),Z4002,(R u27 Z1404 27)⟩⟩,⟨⟨(R u27 Z496 27),Z1773,(R u126 Z3291 126),(R u27 Z496 27)⟩,⟨(R u48 Z776 48),Z2253,Z3591,(R u48 Z776 48)⟩,⟨Z1124,Z2601,Z3839,Z1124⟩,⟨(R u29 (R Z1468 u25 25) 29),(R u57 Z2915 57),Z4105,(R u29 (R Z1468 u25 25) 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z1500,(R u57 Z2921 57),Z4132⟩,⟨(R Z515 u3 3),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3317,(R Z515 u3 3)⟩,⟨Z796,Z2264,Z3615,Z796⟩,⟨(R u7 Z1145 7),Z2618,Z3860,(R u7 Z1145 7)⟩⟩,⟨⟨(R (R Z164 u2 2) u3 3),(R u29 Z1555 29),(R u57 (R u27 Z3014 27) 57),Z4159⟩,⟨Z593,(R u101 Z1892 101),Z3385,Z593⟩,⟨(R u90 Z901 90),(R u48 Z2342 48),Z3663,(R u90 Z901 90)⟩,⟨Z1199,Z2662,Z3945,Z1199⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1600 u91 91) u93 93),(R u57 Z3117 57),(R u7 Z341 7)⟩,⟨(R u7 Z707 7),Z2117,Z3439,(R u7 Z707 7)⟩,⟨(R (R (R Z964 u67 67) u81 81) u91 91),(R (R Z2430 u103 103) u112 112),Z3752,(R (R (R Z964 u67 67) u81 81) u91 91)⟩,⟨(R u27 (R Z1362 u25 25) 27),(R u37 Z2703 37),Z3979,(R u27 (R Z1362 u25 25) 27)⟩⟩,⟨⟨(R (R Z464 u2 2) u26 26),Z1726,Z3237,(R (R Z464 u2 2) u26 26)⟩,⟨(R u71 Z751 71),(R Z2191 u44 44),Z3515,(R u71 Z751 71)⟩,⟨Z1023,Z2563,Z3793,Z1023⟩,⟨(R u90 Z1431 90),(R Z2802 u120 120),Z4012,(R u90 Z1431 90)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z1514,(R u57 (R Z2929 u25 25) 57),Z4137⟩,⟨Z548,Z1824,Z3322,Z548⟩,⟨(R Z808 u112 112),(R Z2275 u112 112),Z3620,(R Z808 u112 112)⟩,⟨(R u71 Z1165 71),(R (R Z2642 u113 113) u123 123),Z3864,(R u71 Z1165 71)⟩⟩,⟨⟨Z187,(R u27 Z1560 27),Z3074,Z187⟩,⟨(R u29 Z602 29),(R u37 Z1907 37),Z3397,(R u29 Z602 29)⟩,⟨(R u66 Z906 66),(R u126 Z2365 126),Z3690,(R u66 Z906 66)⟩,⟨Z1219,(R Z2670 u56 56),Z3957,Z1219⟩⟩,⟨⟨Z360,Z1628,(R u126 Z3198 126),Z360⟩,⟨(R u7 Z722 7),Z2135,Z3449,(R u7 Z722 7)⟩,⟨Z973,(R u48 Z2444 48),Z3759,Z973⟩,⟨(R u27 Z1366 27),(R u37 Z2719 37),Z3990,(R u27 Z1366 27)⟩⟩,⟨⟨(R u66 Z481 66),Z1752,(R Z3262 u123 123),(R u66 Z481 66)⟩,⟨(R u48 Z768 48),Z2201,Z3572,(R u48 Z768 48)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u93 93),Z2567,Z3822,(R (R (R Z1070 u69 69) u81 81) u93 93)⟩,⟨(R u90 Z1435 90),Z2824,Z4070,(R u90 Z1435 90)⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R u126 Z1541 126),(R u57 Z3000 57),(R (R Z4143 u56 56) u120 120)⟩,⟨(R Z571 u44 44),(R Z1844 u44 44),Z3333,(R Z571 u44 44)⟩,⟨(R u1 Z823 1),Z2299,Z3642,(R u1 Z823 1)⟩,⟨(R u71 Z1174 71),Z2647,Z3880,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z305 7),(R u29 (R u27 Z1565 27) 29),(R Z3078 u44 44),(R u7 Z305 7)⟩,⟨(R (R (R Z651 u69 69) u73 73) u93 93),(R u101 Z1939 101),Z3417,(R (R (R Z651 u69 69) u73 73) u93 93)⟩,⟨Z917,(R Z2377 u112 112),Z3708,Z917⟩,⟨(R u90 (R u89 Z1315 89) 90),Z2681,Z3965,(R u90 (R u89 Z1315 89) 90)⟩⟩,⟨⟨(R u1 Z398 1),Z1632,(R u126 (R (R Z3207 u122 122) u125 125) 126),(R u1 Z398 1)⟩,⟨(R u71 Z733 71),(R Z2140 u44 44),Z3477,(R u71 Z733 71)⟩,⟨Z991,(R u48 (R Z2461 u44 44) 48),Z3764,Z991⟩,⟨(R u27 Z1401 27),Z2753,(R (R Z3995 u56 56) u120 120),(R u27 Z1401 27)⟩⟩,⟨⟨(R u90 Z485 90),(R u66 Z1758 66),Z3271,(R u90 Z485 90)⟩,⟨Z772,(R (R Z2222 u105 105) u123 123),Z3578,Z772⟩,⟨Z1102,(R (R Z2592 u113 113) u122 122),Z3830,Z1102⟩,⟨Z1440,(R (R Z2855 u103 103) u120 120),(R (R Z4075 u56 56) u120 120),Z1440⟩⟩⟩,⟨⟨⟨Z160,(R u126 (R u90 Z1545 90) 126),(R u57 Z3010 57),(R (R Z4154 u56 56) u120 120)⟩,⟨Z588,(R u37 Z1876 37),Z3353,Z588⟩,⟨Z865,Z2329,Z3653,Z865⟩,⟨Z1184,Z2655,Z3885,Z1184⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u27 Z1571 27),(R (R Z3101 u122 122) u123 123),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z699,(R (R Z2034 u39 39) u56 56),Z3432,Z699⟩,⟨(R u27 Z926 27),(R u48 Z2388 48),Z3716,(R u27 Z926 27)⟩,⟨(R u90 Z1328 90),Z2688,Z3974,(R u90 Z1328 90)⟩⟩,⟨⟨Z444,Z1654,Z3233,Z444⟩,⟨(R u71 Z742 71),(R (R Z2166 u105 105) u122 122),Z3508,(R u71 Z742 71)⟩,⟨Z996,(R u57 Z2503 57),Z3784,Z996⟩,⟨Z1411,(R u126 Z2788 126),Z4005,Z1411⟩⟩,⟨⟨(R u27 Z499 27),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u126 Z3294 126),(R u27 Z499 27)⟩,⟨(R u48 Z777 48),Z2257,Z3593,(R u48 Z777 48)⟩,⟨Z1128,Z2604,Z3841,Z1128⟩,⟨(R u29 (R Z1469 u25 25) 29),(R u57 Z2916 57),Z4106,(R u29 (R Z1469 u25 25) 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R u29 Z1502 29),(R u57 Z2923 57),Z4134⟩,⟨(R (R (R Z540 u67 67) u73 73) u91 91),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3318,(R (R (R Z540 u67 67) u73 73) u91 91)⟩,⟨Z798,Z2265,Z3616,Z798⟩,⟨(R u7 Z1148 7),Z2619,Z3861,(R u7 Z1148 7)⟩⟩,⟨⟨(R u66 Z179 66),(R u29 Z1556 29),(R u57 (R u27 Z3015 27) 57),(R (R Z4162 u56 56) u120 120)⟩,⟨Z596,(R u101 Z1901 101),Z3386,Z596⟩,⟨(R u66 Z902 66),(R u48 Z2344 48),Z3665,(R u66 Z902 66)⟩,⟨(R Z1205 u56 56),Z2663,Z3951,(R Z1205 u56 56)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1605 u91 91) u93 93),(R u57 (R u29 Z3118 29) 57),(R u7 Z342 7)⟩,⟨(R u7 Z710 7),Z2122,Z3443,(R u7 Z710 7)⟩,⟨(R (R (R Z969 u67 67) u81 81) u91 91),(R (R Z2432 u103 103) u112 112),Z3753,(R (R (R Z969 u67 67) u81 81) u91 91)⟩,⟨(R u27 (R Z1363 u25 25) 27),(R u37 Z2712 37),Z3980,(R u27 (R Z1363 u25 25) 27)⟩⟩,⟨⟨(R u90 Z478 90),Z1729,(R (R Z3258 u123 123) u125 125),(R u90 Z478 90)⟩,⟨Z758,(R Z2193 u44 44),Z3528,Z758⟩,⟨(R u29 Z1025 29),Z2564,Z3794,(R u29 Z1025 29)⟩,⟨(R u90 Z1432 90),Z2806,(R (R Z4013 u56 56) u120 120),(R u90 Z1432 90)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R u90 Z1537 90),(R u57 Z2948 57),Z4139⟩,⟨Z551,Z1831,Z3323,Z551⟩,⟨(R Z809 u112 112),Z2276,Z3632,(R Z809 u112 112)⟩,⟨(R u71 Z1167 71),(R Z2643 u113 113),Z3866,(R u71 Z1167 71)⟩⟩,⟨⟨Z247,Z1562,(R Z3075 u44 44),Z247⟩,⟨(R u29 Z605 29),(R u37 Z1910 37),Z3401,(R u29 Z605 29)⟩,⟨(R u90 (R u66 Z907 66) 90),(R u126 Z2372 126),Z3691,(R u90 (R u66 Z907 66) 90)⟩,⟨Z1220,Z2675,Z3959,Z1220⟩⟩,⟨⟨(R u71 Z363 71),Z1629,(R u126 Z3200 126),(R u71 Z363 71)⟩,⟨(R u7 Z723 7),Z2136,Z3452,(R u7 Z723 7)⟩,⟨Z976,(R u48 (R Z2456 u44 44) 48),Z3760,Z976⟩,⟨Z1394,(R u101 Z2729 101),Z3991,Z1394⟩⟩,⟨⟨(R u90 Z482 90),(R u66 Z1753 66),(R (R Z3263 u123 123) u125 125),(R u90 Z482 90)⟩,⟨Z769,(R (R Z2217 u105 105) u123 123),Z3574,Z769⟩,⟨(R (R (R Z1075 u69 69) u81 81) u93 93),(R (R Z2588 u113 113) u122 122),Z3823,(R (R (R Z1075 u69 69) u81 81) u93 93)⟩,⟨(R u90 Z1436 90),(R (R Z2829 u39 39) u56 56),Z4071,(R u90 Z1436 90)⟩⟩⟩,⟨⟨⟨Z141,(R u126 Z1542 126),(R u57 Z3001 57),Z4144⟩,⟨(R Z572 u44 44),Z1847,Z3335,(R Z572 u44 44)⟩,⟨(R u1 Z830 1),(R u101 Z2304 101),Z3644,(R u1 Z830 1)⟩,⟨(R u71 Z1175 71),Z2649,Z3881,(R u71 Z1175 71)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u29 (R u27 Z1566 27) 29),Z3095,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z652,(R u48 Z2022 48),Z3424,Z652⟩,⟨(R u27 Z919 27),Z2382,Z3710,(R u27 Z919 27)⟩,⟨(R u90 (R u89 Z1316 89) 90),Z2682,Z3968,(R u90 (R u89 Z1316 89) 90)⟩⟩,⟨⟨(R Z410 u25 25),Z1650,(R u126 (R (R Z3209 u122 122) u125 125) 126),(R Z410 u25 25)⟩,⟨(R u71 Z736 71),(R Z2141 u44 44),Z3479,(R u71 Z736 71)⟩,⟨Z992,(R u57 Z2490 57),Z3775,Z992⟩,⟨(R u27 Z1402 27),Z2760,Z3996,(R u27 Z1402 27)⟩⟩,⟨⟨(R u90 (R u66 Z486 66) 90),(R Z1759 u97 97),(R u48 Z3274 48),(R u90 (R u66 Z486 66) 90)⟩,⟨(R u48 Z773 48),Z2251,Z3579,(R u48 Z773 48)⟩,⟨Z1121,Z2594,Z3833,Z1121⟩,⟨(R Z1445 u91 91),(R (R Z2856 u103 103) u120 120),Z4076,(R Z1445 u91 91)⟩⟩⟩,⟨⟨⟨Z161,(R u126 Z1546 126),(R u57 Z3011 57),Z4155⟩,⟨Z590,(R u37 Z1885 37),Z3359,Z590⟩,⟨Z868,(R u48 Z2330 48),Z3654,Z868⟩,⟨Z1187,Z2656,Z3886,Z1187⟩⟩,⟨⟨Z334,(R u27 Z1572 27),(R (R Z3102 u122 122) u123 123),Z334⟩,⟨Z701,(R u57 Z2067 57),Z3433,Z701⟩,⟨(R u27 Z932 27),(R u48 Z2392 48),Z3722,(R u27 Z932 27)⟩,⟨(R (R u90 Z1340 90) u122 122),Z2693,Z3975,(R (R u90 Z1340 90) u122 122)⟩⟩,⟨⟨Z447,Z1655,Z3234,Z447⟩,⟨(R u71 Z745 71),(R (R Z2167 u105 105) u122 122),Z3509,(R u71 Z745 71)⟩,⟨Z1017,Z2541,Z3789,Z1017⟩,⟨Z1412,(R u126 Z2796 126),Z4008,Z1412⟩⟩,⟨⟨(R u27 Z503 27),(R (R (R Z1788 u3 3) u33 33) u39 39),Z3297,(R u27 Z503 27)⟩,⟨(R u48 Z778 48),Z2258,Z3596,(R u48 Z778 48)⟩,⟨(R u7 Z1135 7),Z2613,Z3854,(R u7 Z1135 7)⟩,⟨(R u29 (R Z1470 u25 25) 29),(R u57 Z2917 57),Z4108,(R u29 (R Z1470 u25 25) 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R u29 Z1503 29),(R u57 Z2924 57),Z4135⟩,⟨Z546,Z1818,Z3319,Z546⟩,⟨Z801,Z2269,Z3618,Z801⟩,⟨(R u7 Z1149 7),Z2630,Z3862,(R u7 Z1149 7)⟩⟩,⟨⟨(R u66 Z181 66),(R u29 Z1557 29),Z3052,(R (R Z4164 u56 56) u120 120)⟩,⟨Z598,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3388,Z598⟩,⟨(R u90 (R u66 Z904 66) 90),Z2347,Z3670,(R u90 (R u66 Z904 66) 90)⟩,⟨(R Z1206 u56 56),Z2667,Z3954,(R Z1206 u56 56)⟩⟩,⟨⟨(R u7 Z343 7),Z1606,(R u57 (R u29 Z3123 29) 57),(R u7 Z343 7)⟩,⟨(R u7 Z713 7),Z2124,Z3445,(R u7 Z713 7)⟩,⟨Z970,(R u48 Z2437 48),Z3756,Z970⟩,⟨(R u27 (R Z1364 u25 25) 27),(R u37 Z2714 37),Z3984,(R u27 (R Z1364 u25 25) 27)⟩⟩,⟨⟨Z479,(R (R Z1734 u2 2) u33 33),(R (R Z3259 u123 123) u125 125),Z479⟩,⟨Z759,(R Z2194 u44 44),Z3534,Z759⟩,⟨(R u29 Z1028 29),Z2565,Z3820,(R u29 Z1028 29)⟩,⟨(R u90 Z1433 90),Z2817,Z4014,(R u90 Z1433 90)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R u90 Z1538 90),(R u57 Z2949 57),Z4141⟩,⟨(R Z569 u44 44),(R Z1842 u44 44),Z3327,(R Z569 u44 44)⟩,⟨(R Z810 u112 112),(R u37 Z2291 37),Z3633,(R Z810 u112 112)⟩,⟨(R u71 Z1169 71),(R (R Z2644 u113 113) u123 123),Z3868,(R u71 Z1169 71)⟩⟩,⟨⟨Z261,Z1563,(R Z3076 u44 44),Z261⟩,⟨(R u29 Z609 29),(R u37 Z1912 37),Z3412,(R u29 Z609 29)⟩,⟨(R u90 Z908 90),(R u126 Z2374 126),Z3696,(R u90 Z908 90)⟩,⟨Z1225,Z2676,Z3960,Z1225⟩⟩,⟨⟨(R u71 Z368 71),Z1630,(R u126 (R (R Z3205 u122 122) u125 125) 126),(R u71 Z368 71)⟩,⟨(R u7 Z725 7),(R Z2138 u44 44),Z3458,(R u7 Z725 7)⟩,⟨Z977,(R u48 (R Z2458 u44 44) 48),Z3762,Z977⟩,⟨(R u27 Z1399 27),(R u101 Z2736 101),Z3993,(R u27 Z1399 27)⟩⟩,⟨⟨(R u90 (R u66 Z483 66) 90),(R u66 Z1754 66),Z3264,(R u90 (R u66 Z483 66) 90)⟩,⟨Z770,(R (R Z2219 u105 105) u123 123),Z3575,Z770⟩,⟨Z1076,(R (R Z2589 u113 113) u122 122),Z3824,Z1076⟩,⟨Z1438,(R (R Z2830 u39 39) u56 56),Z4073,Z1438⟩⟩⟩,⟨⟨⟨Z158,(R u90 Z1543 90),(R u57 Z3002 57),Z4146⟩,⟨Z577,Z1852,Z3339,Z577⟩,⟨(R Z833 u25 25),(R u101 Z2311 101),Z3645,(R Z833 u25 25)⟩,⟨Z1182,Z2650,Z3882,Z1182⟩⟩,⟨⟨(R u71 Z320 71),(R u29 Z1568 29),(R (R Z3099 u122 122) u123 123),(R u71 Z320 71)⟩,⟨Z675,(R u48 Z2026 48),Z3425,Z675⟩,⟨Z921,(R u48 Z2385 48),Z3712,Z921⟩,⟨(R u90 (R u89 Z1320 89) 90),Z2683,Z3971,(R u90 (R u89 Z1320 89) 90)⟩⟩,⟨⟨Z440,Z1651,Z3211,Z440⟩,⟨(R u71 Z739 71),(R Z2143 u44 44),Z3481,(R u71 Z739 71)⟩,⟨Z994,(R u57 Z2493 57),Z3776,Z994⟩,⟨(R u27 Z1403 27),Z2772,Z3998,(R u27 Z1403 27)⟩⟩,⟨⟨Z493,Z1765,(R u48 Z3283 48),Z493⟩,⟨(R u48 Z774 48),Z2252,Z3589,(R u48 Z774 48)⟩,⟨Z1123,Z2597,Z3835,Z1123⟩,⟨(R u29 Z1451 29),(R u57 Z2914 57),Z4078,(R u29 Z1451 29)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z1553,(R u57 (R u27 Z3012 27) 57),Z4157⟩,⟨Z591,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3382,Z591⟩,⟨Z871,(R u48 Z2333 48),Z3658,Z871⟩,⟨Z1193,Z2657,Z3940,Z1193⟩⟩,⟨⟨(R u7 Z339 7),Z1588,(R Z3104 u122 122),(R u7 Z339 7)⟩,⟨Z703,(R u57 Z2070 57),Z3434,Z703⟩,⟨(R u27 Z935 27),(R Z2408 u39 39),Z3733,(R u27 Z935 27)⟩,⟨(R u27 Z1347 27),(R Z2696 u120 120),(R (R Z3976 u56 56) u120 120),(R u27 Z1347 27)⟩⟩,⟨⟨Z453,Z1658,Z3235,Z453⟩,⟨(R u71 Z748 71),(R (R Z2168 u105 105) u122 122),Z3510,(R u71 Z748 71)⟩,⟨Z1020,Z2544,Z3791,Z1020⟩,⟨Z1413,(R u126 Z2797 126),Z4009,Z1413⟩⟩,⟨⟨(R u27 Z509 27),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u126 Z3303 126),(R u27 Z509 27)⟩,⟨Z787,Z2259,Z3613,Z787⟩,⟨(R u7 Z1137 7),Z2615,Z3858,(R u7 Z1137 7)⟩,⟨(R u29 (R Z1472 u25 25) 29),(R u57 Z2919 57),(R (R Z4110 u56 56) u120 120),(R u29 (R Z1472 u25 25) 29)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
