import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2462735 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1400875) (lf 16107044943) (lf 1400875) (lf 1400875)) (lf 14832771277) (lf 62129722662957)) (node (node (lf 647185) (lf 3309935) (lf 647185) (lf 647185)) (lf 62125695688745) (lf 990910679573217428) (lf 111225898279994892218925104)) (node (node (lf 18143619768341) (lf 327704) (lf 18143619768341) (lf 18143619768341)) (lf 68723839311917) (lf 139103322218709) (lf 16980598971)) (node (node (lf 18144022470681) (lf 139649520484396) (lf 18144022470681) (lf 18144022470681)) (lf 97926090784102505085681668) (lf 1062977070778040484) (lf 3293455))) (node (node (node (lf 4630618117) (lf 3457353) (lf 4630618117) (lf 4630618117)) (node (lf 1053944579064422562) (lf 16107880560) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1958095) (lf 132507057823949)) (node (node (lf 3288473609) (lf 3219847) (lf 3288473609) (lf 3288473609)) (lf 131953275027600) (lf 9076798001593970114710) (lf 974947)) (node (node (lf 50031738724379) (lf 17046683672) (lf 50031738724379) (lf 50031738724379)) (lf 4362592315) (lf 123710025195735) (lf 139105000063164)) (node (node (lf 87650737709102135901454371) (lf 1597504) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 127008023060679) (lf 9076843046387410583718) (lf 3277083))) (node (node (node (lf 1122439) (lf 3424597) (lf 1122439) (lf 1122439)) (node (lf 130303739125901) (lf 139654083887216) (lf 130303739125901) (lf 130303739125901)) (lf 1728595) (lf 69826572574827)) (node (node (lf 82814444134824463330082835) (lf 10469212167) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1548437) (lf 6241869851) (lf 2056371)) (node (node (lf 86322065875085) (lf 138548935098396) (lf 86322065875085) (lf 86322065875085)) (lf 140200551866527) (lf 8302034753247350751392) (lf 1148553160883421374)) (node (node (lf 11611185315) (lf 1753155) (lf 11611185315) (lf 11611185315)) (lf 8560262142083443769540) (lf 15638257893) (lf 3522851))) (node (node (node (lf 1155085) (lf 3457381) (lf 1155085) (lf 1155085)) (lf 4228243495) (lf 51132995624981) (lf 140203773485287)) (node (node (lf 10537312403) (lf 14228185172) (lf 10537312403) (lf 10537312403)) (lf 94905178124557991190806554) (lf 68725718605909) (lf 16577781975)) (node (node (lf 4228112411) (lf 16912449576) (lf 4228112411) (lf 4228112411)) (lf 565315) (lf 15772442787) (lf 3449251)) (node (node (lf 95668720124038) (lf 14362935368) (lf 95668720124038) (lf 95668720124038)) (lf 1794255) (lf 16040960235) (lf 3522861)))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 17046683727) (lf 58827831877675) (lf 58827831877675)) (lf 13758931085) (lf 68726792429613)) (node (node (lf 1302673) (lf 3441009) (lf 1302673) (lf 1302673)) (lf 62125695672361) (lf 122610110882003) (lf 132507057856721)) (node (node (lf 48930482233367) (lf 548888) (lf 48930482233367) (lf 48930482233367)) (lf 12685107373) (lf 139103322218653) (lf 16846250171)) (node (node (lf 35736342700049) (lf 109963645616186) (lf 35736342700049) (lf 35736342700049)) (lf 125908377215173) (lf 1892455) (lf 3424531))) (node (node (node (lf 11074084997) (lf 3195211) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 15436873830) (lf 26941055082509) (lf 26941055082509)) (lf 12396716465226540220488) (lf 132507057627309)) (node (node (lf 82209907429036952849055752) (lf 3441021) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 417827) (lf 123709622509781) (lf 1007699)) (node (node (lf 10404369013426501148690) (lf 10469507100) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4362592287) (lf 123710025162911) (lf 2089087)) (node (node (lf 11476983971) (lf 14227767360) (lf 11476983971) (lf 11476983971)) (lf 1646665) (lf 62129454243941) (lf 3440925))) (node (node (node (lf 1122313) (lf 3211609) (lf 1122313) (lf 1122313)) (lf 6936768500368374268044) (lf 14430150867) (lf 69826572574767)) (node (node (lf 10403111059) (lf 11543085063) (lf 10403111059) (lf 10403111059)) (lf 3422871575) (lf 8255135771) (lf 1126035161941164210)) (node (node (lf 121506572181645) (lf 524328) (lf 121506572181645) (lf 121506572181645)) (lf 70922862583869) (lf 1013430876934635680) (lf 70927023743041)) (node (node (lf 15369347237) (lf 15301640259) (lf 15369347237) (lf 15369347237)) (lf 8560262142083443753096) (lf 16175145189) (lf 3408169))) (node (node (node (lf 42334217674757) (lf 3408231) (lf 42334217674757) (lf 42334217674757)) (lf 12819243183) (lf 51132995510293) (lf 9372026984762365821102)) (node (node (lf 117108525670533) (lf 1835143) (lf 117108525670533) (lf 117108525670533)) (lf 9224227824150620029082) (lf 51132995575837) (lf 2056315)) (node (node (lf 86441664369572614550798358) (lf 11543273516) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1614019) (lf 64328745918501) (lf 3522821)) (node (node (lf 26940786663433) (lf 131954818023496) (lf 26940786663433) (lf 26940786663433)) (lf 1679437) (lf 16040943843) (lf 3424567)))) (node (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 125358553464916) (lf 102816082665643) (lf 102816082665643)) (lf 8707854109071898083468) (lf 110016824881924623630434348)) (node (node (lf 1695903) (lf 3359091) (lf 1695903) (lf 1695903)) (lf 62126769446953) (lf 122609976631447) (lf 1085498367650955440)) (node (node (lf 10330320810210796666888) (lf 1695768) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139100906021037) (lf 139103053652125) (lf 68727731888189)) (node (node (lf 88521290514576) (lf 14362820666) (lf 88521290514576) (lf 88521290514576)) (lf 125908377182341) (lf 108203214782563297027211302) (lf 3375385))) (node (node (node (lf 13221601413) (lf 3342667) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 126459138850916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 123709085556937) (lf 139104127393965)) (node (node (lf 11879456905) (lf 3359103) (lf 11879456905) (lf 11879456905)) (lf 1466531) (lf 15101272279) (lf 679987)) (node (node (lf 120409073868947) (lf 10469629980) (lf 120409073868947) (lf 120409073868947)) (lf 4228341791) (lf 9371954918371161129118) (lf 115457138711704186634616894)) (node (node (lf 8338730055520019054755) (lf 15435874368) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 99135754491495030974873608) (lf 62129454243881) (lf 3244321))) (node (node (node (lf 22541666230281) (lf 3277151) (lf 22541666230281) (lf 22541666230281)) (lf 8707709976289488437388) (lf 14430134419) (lf 110620845065368920025317422)) (node (node (lf 7748434236364146507923) (lf 524295) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396180759832051750) (lf 16846135515) (lf 8523800679)) (node (node (lf 8117414155484147122316) (lf 647208) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 70922862469153) (lf 6778806307) (lf 3195139)) (node (node (lf 2751782947) (lf 16107044931) (lf 2751782947) (lf 2751782947)) (lf 745551) (lf 1080992019110461640) (lf 3522857))) (node (node (node (lf 9887797121271134814221) (lf 3211625) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 16040452267) (lf 102762974708232082422267924) (lf 70926084202605)) (node (node (lf 1237015) (lf 15436144742) (lf 1237015) (lf 1237015)) (lf 1548349) (lf 12839492372788972978204) (lf 8389615675)) (node (node (lf 14966595743) (lf 13892943916) (lf 14966595743) (lf 14966595743)) (lf 1613893) (lf 107598382910851810972958756) (lf 3227913)) (node (node (lf 57727112224777) (lf 14228774996) (lf 57727112224777) (lf 57727112224777)) (lf 5436448781) (lf 1941613) (lf 3359035)))) (node (node (node (node (lf 872488965) (lf 3342663) (lf 872488965) (lf 872488965)) (node (lf 102816082649251) (lf 139652204838996) (lf 102816082649251) (lf 102816082649251)) (lf 909391) (lf 139104127639781)) (node (node (lf 1140957193) (lf 3539315) (lf 1140957193) (lf 1140957193)) (lf 132503030849709) (lf 8191327264458147414166) (lf 958563)) (node (node (lf 10330573015638421438472) (lf 15301640216) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 16980091037) (lf 1826911) (lf 114852675792889672121417788)) (node (node (lf 1335331) (lf 131953878499386) (lf 1335331) (lf 1335331)) (lf 8412670172895966150788) (lf 131407143526599) (lf 3490073))) (node (node (node (lf 73735) (lf 3244369) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 131956831289446) (lf 97318390292621) (lf 97318390292621)) (lf 123709085524113) (lf 9298240007368015970476)) (node (node (lf 14027202705) (lf 3473791) (lf 14027202705) (lf 14027202705)) (lf 1548467) (lf 14564368585) (lf 2023635)) (node (node (lf 85837127663781805736280084) (lf 15033663516) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8523341871) (lf 123710025212065) (lf 1148555360443678942)) (node (node (lf 24741763391493) (lf 13422362691) (lf 24741763391493) (lf 24741763391493)) (lf 119310502125765) (lf 57731139051561) (lf 3391779))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449485359) (lf 51133264076883) (lf 132507192090855)) (node (node (lf 15944596496389) (lf 13422362631) (lf 15944596496389) (lf 15944596496389)) (lf 1531963) (lf 14698569883) (lf 2023655)) (node (node (lf 2214846487) (lf 1835048) (lf 2214846487) (lf 2214846487)) (lf 96718788228421268288176160) (lf 15772459235) (lf 3293443)) (node (node (lf 6912532515) (lf 17046683715) (lf 6912532515) (lf 6912532515)) (lf 1695949) (lf 7315742763) (lf 3375405))) (node (node (node (lf 112711552966797) (lf 3162479) (lf 112711552966797) (lf 112711552966797)) (lf 1450033) (lf 117112149942421) (lf 111225898279995991999184944)) (node (node (lf 10256524826167014998022) (lf 16912539772) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 33539064438813) (lf 139103053766869) (lf 8255266875)) (node (node (lf 12819095703) (lf 125355869110316) (lf 12819095703) (lf 12819095703)) (lf 55530236715013) (lf 130307766132963) (lf 3162383)) (node (node (lf 89464347790445215167578120) (lf 1835215) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 7315628109) (lf 59930565189677) (lf 3244349))))) (node (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 32438747504683) (lf 16107823216) (lf 32438747504683) (lf 32438747504683)) (lf 15906513101) (lf 68727060930637)) (node (node (lf 647199) (lf 3342703) (lf 647199) (lf 647199)) (lf 62126769446959) (lf 972894631594852500) (lf 132507192107241)) (node (node (lf 13745439023113) (lf 11543085080) (lf 13745439023113) (lf 13745439023113)) (lf 68723839311901) (lf 123709890928797) (lf 17114816747)) (node (node (lf 35736342749209) (lf 12482773050) (lf 35736342749209) (lf 35736342749209)) (lf 97926681079912863791333380) (lf 1044961022799544484) (lf 3326223))) (node (node (node (lf 4630814725) (lf 3490121) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 16913186940) (lf 1417261) (lf 1417261)) (lf 1712209) (lf 132507057823917)) (node (node (lf 5435957257) (lf 3375485) (lf 5435957257) (lf 5435957257)) (lf 131953275011216) (lf 1777753) (lf 974931)) (node (node (lf 50031738707987) (lf 10469310492) (lf 50031738707987) (lf 50031738707987)) (lf 35738356244511) (lf 140202833862875) (lf 139104999932092)) (node (node (lf 11208532131) (lf 13422362688) (lf 11208532131) (lf 11208532131)) (lf 7896134315035445444742) (lf 9076870068535266164902) (lf 3326235))) (node (node (node (lf 1237127) (lf 3473749) (lf 1237127) (lf 1237127)) (node (lf 130304007577765) (lf 139654889193596) (lf 130304007577765) (lf 130304007577765)) (lf 6107603027) (lf 62129856929839)) (node (node (lf 10134659219) (lf 10470088732) (lf 10134659219) (lf 10134659219)) (lf 1351829) (lf 6376087635) (lf 1859795)) (node (node (lf 121506572230805) (lf 139648446742556) (lf 121506572230805) (lf 121506572230805)) (lf 105015844126878) (lf 1013431976714764448) (lf 9408965512754617893054)) (node (node (lf 125905692565667) (lf 1753283) (lf 125905692565667) (lf 125905692565667)) (lf 7969930299079227113608) (lf 128108608659657) (lf 3260711))) (node (node (node (lf 24740152582149) (lf 3506533) (lf 24740152582149) (lf 24740152582149)) (lf 7449468967) (lf 46734814781461) (lf 140203773485231)) (node (node (lf 117108525670547) (lf 1753095) (lf 117108525670547) (lf 117108525670547)) (lf 105016045559963) (lf 51133398294557) (lf 2023657)) (node (node (lf 6375596059) (lf 17046683688) (lf 6375596059) (lf 6375596059)) (lf 581699) (lf 8634112179769926238370) (lf 3482023)) (node (node (lf 126455515504774) (lf 15034024008) (lf 126455515504774) (lf 126455515504774)) (lf 1794243) (lf 15906726115) (lf 3178801)))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 10994736874783114616866) (lf 17047347326) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15906611405) (lf 59930162339885)) (node (node (lf 1433745) (lf 3457393) (lf 1433745) (lf 1433745)) (lf 35737416605713) (lf 122610110881991) (lf 1085498367919587536)) (node (node (lf 48929945346057) (lf 1597464) (lf 48929945346057) (lf 48929945346057)) (lf 12685107357) (lf 139103053717709) (lf 16846119099)) (node (node (lf 10625473221738958618640) (lf 12482895930) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 117111478853765) (lf 108203214782563847118798886) (lf 3490067))) (node (node (node (lf 13221568645) (lf 3244363) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 16107962480) (lf 59926672416781) (lf 59926672416781)) (lf 12396576851988690042896) (lf 139104127590605)) (node (node (lf 10805715085) (lf 3473789) (lf 10805715085) (lf 10805715085)) (lf 417811) (lf 119311441764553) (lf 1007667)) (node (node (lf 102815008792731) (lf 10469531676) (lf 102815008792731) (lf 102815008792731)) (lf 8523358271) (lf 140202833862815) (lf 69827243663455)) (node (node (lf 12013854883) (lf 1753152) (lf 12013854883) (lf 12013854883)) (lf 44535120453641) (lf 57731273498697) (lf 3522845))) (node (node (node (lf 22541666164741) (lf 3490139) (lf 22541666164741) (lf 22541666164741)) (lf 8707709976289488486564) (lf 14698586323) (lf 69826438324327)) (node (node (lf 12013723795) (lf 11543830572) (lf 12013723795) (lf 12013723795)) (lf 4228177943) (lf 104576584825608357357961242) (lf 8389566565)) (node (node (lf 6936696433977169445004) (lf 548904) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738356162593) (lf 1859683) (lf 70926889525313)) (node (node (lf 15369281669) (lf 15302418532) (lf 15369281669) (lf 15369281669)) (lf 647245) (lf 132506789388489) (lf 3424553))) (node (node (node (lf 42334217805837) (lf 3424615) (lf 42334217805837) (lf 42334217805837)) (lf 16040468655) (lf 102762974726248130400632900) (lf 9372022478413690945710)) (node (node (lf 14295474325) (lf 15301640199) (lf 14295474325) (lf 14295474325)) (lf 9224227824150619963546) (lf 68725718556701) (lf 8523849851)) (node (node (lf 10805829787) (lf 13087637548) (lf 10805829787) (lf 10805829787)) (lf 1630403) (lf 59930162274341) (lf 3547567)) (node (node (lf 57727112241161) (lf 138551887888456) (lf 57727112241161) (lf 57727112241161)) (lf 5436448837) (lf 16040943787) (lf 3473719)))) (node (node (node (node (lf 1597603) (lf 3342661) (lf 1597603) (lf 1597603)) (node (lf 102815948431523) (lf 126458065109076) (lf 102815948431523) (lf 102815948431523)) (lf 663631) (lf 132507057873125)) (node (node (lf 1695919) (lf 3391859) (lf 1695919) (lf 1695919)) (lf 62125695639569) (lf 118211661586583) (lf 1085497268139327664)) (node (node (lf 10330573015638421454868) (lf 14227767320) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 139100906021021) (lf 9298167940976811344076) (lf 114852675792889672658419804)) (node (node (lf 123156108132508) (lf 15033909306) (lf 123156108132508) (lf 123156108132508)) (lf 7822338331541218279556) (lf 131407277777123) (lf 3408153))) (node (node (node (lf 13221666949) (lf 3490125) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238057828838834188) (lf 131956697071716) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 132506252353741) (lf 9298240007368016167116)) (node (node (lf 14026940553) (lf 3383707) (lf 14026940553) (lf 14026940553)) (lf 1466515) (lf 14564384969) (lf 111830139851395718072385586)) (node (node (lf 981871590655615122) (lf 13892812828) (lf 981871590655615122) (lf 981871590655615122)) (lf 8523341883) (lf 9371950412022486253726) (lf 115457138711704186097745982)) (node (node (lf 1351717) (lf 16107044928) (lf 1351717) (lf 1351717)) (lf 99135754527523827993837576) (lf 57731273269289) (lf 3277089))) (node (node (node (lf 40133852274697) (lf 3293535) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 14698569875) (lf 110621361578709332567638062)) (node (node (lf 1220629) (lf 1105984) (lf 1220629) (lf 1220629)) (lf 1396180759832051734) (lf 14832853147) (lf 1040503)) (node (node (lf 8117414157133615890572) (lf 1695784) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11806208975238779502624) (lf 7181492323) (lf 3227907)) (node (node (lf 3154452519) (lf 16107724912) (lf 3154452519) (lf 3154452519)) (lf 876623) (lf 1925227) (lf 3195179))) (node (node (node (lf 95118293082253) (lf 3457387) (lf 95118293082253) (lf 95118293082253)) (lf 12819226791) (lf 102762974726246480931749908) (lf 62129856946257)) (node (node (lf 17044108140563) (lf 16107044871) (lf 17044108140563) (lf 17044108140563)) (lf 35738222026797) (lf 123709890978005) (lf 8523833451)) (node (node (lf 10671579287) (lf 116559775957036) (lf 10671579287) (lf 10671579287)) (lf 55530505183301) (lf 107598678058756990325784612) (lf 3326217)) (node (node (lf 57727649128457) (lf 1753167) (lf 57727649128457) (lf 57727649128457)) (lf 6241755205) (lf 62129722712165) (lf 3391803)))) (node (node (node (node (lf 2483101701) (lf 3375433) (lf 2483101701) (lf 2483101701)) (node (lf 129205167022243) (lf 1835222) (lf 129205167022243) (lf 129205167022243)) (lf 1712335) (lf 130307900350637)) (node (node (lf 3288473613) (lf 3252619) (lf 3288473613) (lf 3288473613)) (lf 132503030833297) (lf 9076798002144061571222) (lf 958547)) (node (node (lf 1269787) (lf 15435874328) (lf 1269787) (lf 1269787)) (lf 139100905906333) (lf 69825364451359) (lf 114852565098911132447113276)) (node (node (lf 2617548835) (lf 138550948364346) (lf 2617548835) (lf 2617548835)) (lf 1630279) (lf 9076870068535266394310) (lf 3522841))) (node (node (node (lf 188423) (lf 3342673) (lf 188423) (lf 188423)) (node (lf 130304007577771) (lf 138553901154406) (lf 130304007577771) (lf 130304007577771)) (lf 132506252353681) (lf 9298240007367613317292)) (node (node (lf 7674638256168252833928) (lf 3539327) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466533) (lf 15101272265) (lf 2023603)) (node (node (lf 85837127663781805736230924) (lf 125354795368476) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 8523341855) (lf 123710025179345) (lf 1148555360443678910)) (node (node (lf 55528357437477) (lf 13423370312) (lf 55528357437477) (lf 55528357437477)) (lf 128106595147973) (lf 62129453998121) (lf 3424547))) (node (node (node (lf 79174032212100) (lf 3375461) (lf 79174032212100) (lf 79174032212100)) (lf 3154468903) (lf 48933972369477) (lf 140203907735787)) (node (node (lf 46731190542357) (lf 13422878792) (lf 46731190542357) (lf 46731190542357)) (lf 94902964506261946789871642) (lf 16846119067) (lf 2023639)) (node (node (lf 4228128799) (lf 15301640232) (lf 4228128799) (lf 4228128799)) (lf 11806492703664705503264) (lf 15369789603) (lf 3326211)) (node (node (lf 6912598055) (lf 17047249022) (lf 6912598055) (lf 6912598055)) (lf 1679555) (lf 7449960547) (lf 3391789))) (node (node (node (lf 918828891648401540) (lf 3211631) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941189365801) (lf 121510599237829) (lf 111225344864161882050265136)) (node (node (lf 118208171532435) (lf 17046683655) (lf 118208171532435) (lf 118208171532435)) (lf 68723570860077) (lf 121510733455517) (lf 17114833147)) (node (node (lf 14966579351) (lf 126455380754476) (lf 14966579351) (lf 14966579351)) (lf 55531042086981) (lf 130307766132933) (lf 3211535)) (node (node (lf 10920940888539839889416) (lf 15301640271) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 7315496973) (lf 68726792478765) (lf 3277117))))) (node (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 58827026571307) (lf 16912449615) (lf 58827026571307) (lf 58827026571307)) (lf 14832738501) (lf 68727060930605)) (node (node (lf 647215) (lf 3375473) (lf 647215) (lf 647215)) (lf 35737416605737) (lf 990909030104334484) (lf 132507192107217)) (node (node (lf 48929945346069) (lf 12482723864) (lf 48929945346069) (lf 48929945346069)) (lf 68723570745373) (lf 139103322218701) (lf 17114816731)) (node (node (lf 18143888220177) (lf 12482797626) (lf 18143888220177) (lf 18143888220177)) (lf 117111747322053) (lf 1062975421309026468) (lf 3457297))) (node (node (node (lf 78582687194285503361908741) (lf 3539273) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 26941055131661) (lf 17047404670) (lf 26941055131661) (lf 26941055131661)) (lf 62127843418185) (lf 139104396091597)) (node (node (lf 3288604689) (lf 3391869) (lf 3288604689) (lf 3288604689)) (lf 1466419) (lf 48933972287513) (lf 974899)) (node (node (lf 10404224882845128286226) (lf 94568469331996) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 69823350956091) (lf 123710025195679) (lf 1139548160517701820)) (node (node (lf 11476967587) (lf 647232) (lf 11476967587) (lf 11476967587)) (lf 8486430125394151096454) (lf 9076870067985174806694) (lf 3375389))) (node (node (node (lf 1368199) (lf 3490133) (lf 1368199) (lf 1368199)) (lf 130304007577741) (lf 5704933395) (lf 69826572574823)) (node (node (lf 10403094675) (lf 327687) (lf 10403094675) (lf 10403094675)) (lf 103366039732372) (lf 6376087579) (lf 1859763)) (node (node (lf 88521223348365) (lf 11543085096) (lf 88521223348365) (lf 88521223348365)) (lf 139650795946142) (lf 1013431976714698912) (lf 70927023841393)) (node (node (lf 15369281699) (lf 1835075) (lf 15369281699) (lf 15369281699)) (lf 8560262138234951729288) (lf 16175145191) (lf 3309863))) (node (node (node (lf 24740957921293) (lf 3539301) (lf 24740957921293) (lf 24740957921293)) (lf 11879702699) (lf 51133264076821) (lf 140203773452463)) (node (node (lf 14295408787) (lf 1753223) (lf 14295408787) (lf 14295408787)) (lf 7010609527555859234970) (lf 68725718605853) (lf 1908953)) (node (node (lf 4228112407) (lf 102266124582956) (lf 4228112407) (lf 4228112407)) (lf 680003) (lf 1876069) (lf 3490053)) (node (node (lf 26940786663461) (lf 125357748158536) (lf 26940786663461) (lf 26940786663461)) (lf 1925339) (lf 16846266603) (lf 3359031)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 10994736881380318609451) (lf 14363033684) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14832738445) (lf 68726792233005)) (node (node (lf 1695889) (lf 3482023) (lf 1695889) (lf 1695889)) (lf 62126769446957) (lf 122610110881943) (lf 1085498367919587504)) (node (node (lf 18143619751945) (lf 13422362648) (lf 18143619751945) (lf 18143619751945)) (lf 16980091067) (lf 121510330736797) (lf 9372081034554964132026)) (node (node (lf 123705863954589) (lf 13893058618) (lf 123705863954589) (lf 123705863954589)) (lf 125907571875973) (lf 108203214755541699262988326) (lf 3211543))) (node (node (node (lf 10000375941) (lf 3260747) (lf 10000375941) (lf 10000375941)) (node (lf 90671650296583557193433100) (lf 16913268860) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 12396716465226540220432) (lf 139104127590573)) (node (node (lf 14026940557) (lf 3506557) (lf 14026940557) (lf 14026940557)) (lf 3959840787) (lf 14564384981) (lf 811091)) (node (node (lf 102814874558611) (lf 13087506460) (lf 102814874558611) (lf 102814874558611)) (lf 69823350956079) (lf 140202699612375) (lf 115457138711704186634747998)) (node (node (lf 15235080355) (lf 1835072) (lf 15235080355) (lf 15235080355)) (lf 44535120437257) (lf 57731273498665) (lf 3440927))) (node (node (node (lf 40133852209157) (lf 3277149) (lf 40133852209157) (lf 40133852209157)) (lf 8707709976289488486540) (lf 14295916691) (lf 61030076833839)) (node (node (lf 14161207443) (lf 12482723847) (lf 14161207443) (lf 14161207443)) (lf 7986470935) (lf 14967087323) (lf 8389566549)) (node (node (lf 8117414157133615939732) (lf 1597480) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 70922862583857) (lf 6913040483) (lf 3162371)) (node (node (lf 1026915284114751620) (lf 15435874371) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 630851) (lf 15638241481) (lf 3457321))) (node (node (node (lf 9887797112474236461060) (lf 3457383) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11745452199) (lf 102762089264516544363790356) (lf 1974385)) (node (node (lf 14295408773) (lf 15301927012) (lf 14295408773) (lf 14295408773)) (lf 9224218816401005428890) (lf 68725718491165) (lf 8389615723)) (node (node (lf 10805829783) (lf 109962706092076) (lf 10805829783) (lf 10805829783)) (lf 1728707) (lf 107598678076773038304280644) (lf 3383707)) (node (node (lf 26940786647049) (lf 139651399532616) (lf 26940786647049) (lf 26940786647049)) (lf 6241787981) (lf 15772442795) (lf 3506487)))) (node (node (node (node (lf 873787397950718084) (lf 3211591) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129204227498147) (lf 131955623329876) (lf 129204227498147) (lf 129204227498147)) (lf 647239) (lf 139104396091627)) (node (node (lf 927837191354318982) (lf 3424627) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446929) (lf 122609976533143) (lf 974965)) (node (node (lf 10330573011789929414664) (lf 1753112) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12684992669) (lf 8265136760400524181660) (lf 114852675792889672658419772)) (node (node (lf 123156108132496) (lf 125356808634426) (lf 123156108132496) (lf 123156108132496)) (lf 8412634141899923931268) (lf 128108608643271) (lf 3424537))) (node (node (node (lf 13221798021) (lf 3178833) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307602444) (lf 138553766936676) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 132505178579089) (lf 9298240007368016167084)) (node (node (lf 11879587985) (lf 3408255) (lf 11879587985) (lf 11879587985)) (lf 12550824099) (lf 123709622493385) (lf 2056439)) (node (node (lf 981886983952621714) (lf 116558702215196) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216705583) (lf 123710025212121) (lf 115457138711701987074490430)) (node (node (lf 24741763391523) (lf 16912449600) (lf 24741763391523) (lf 24741763391523)) (lf 99135754527527676485877768) (lf 62129454227529) (lf 3326241))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 8043744303020015894674) (lf 110621361578709332299202606)) (node (node (lf 15944596496403) (lf 1105987) (lf 15944596496403) (lf 15944596496403)) (lf 1396180759026647062) (lf 14967070931) (lf 974951)) (node (node (lf 1302559) (lf 14227767336) (lf 1302559) (lf 1302559)) (lf 11806492703664705601584) (lf 7181459491) (lf 3252619)) (node (node (lf 6912548903) (lf 16912449603) (lf 6912548903) (lf 6912548903)) (lf 745539) (lf 7449976939) (lf 3309867))) (node (node (node (lf 112711552868493) (lf 3244397) (lf 112711552868493) (lf 112711552868493)) (lf 16040452263) (lf 102762974726248130400518164) (lf 62129856913457)) (node (node (lf 1677910035) (lf 16107233392) (lf 1677910035) (lf 1677910035)) (lf 35738222026781) (lf 139103322218715) (lf 8523833435)) (node (node (lf 12819095707) (lf 14362705964) (lf 12819095707) (lf 12819095707)) (lf 55531042054213) (lf 107598678076771388835266596) (lf 3178765)) (node (node (lf 10920688686960707141640) (lf 1753295) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 7315497029) (lf 68727060930667) (lf 3440955)))) (node (node (node (node (lf 4630585349) (lf 3408201) (lf 4630585349) (lf 4630585349)) (node (lf 837765199746654370) (lf 15302574180) (lf 837765199746654370) (lf 837765199746654370)) (lf 1695943) (lf 139104127639725)) (node (node (lf 5435957261) (lf 3449251) (lf 5435957261) (lf 5435957261)) (lf 97318457409680) (lf 9076770979996205891734) (lf 958515)) (node (node (lf 32437673631771) (lf 16107044888) (lf 32437673631771) (lf 32437673631771)) (lf 1135011022429847708) (lf 1576312102422429726) (lf 114852675792886373586534460)) (node (node (lf 2885984291) (lf 139650460008506) (lf 2885984291) (lf 2885984291)) (lf 12027628456416746422278) (lf 9076870068535266394278) (lf 3195163))) (node (node (node (lf 319495) (lf 3375445) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 139653412798566) (lf 95119232770189) (lf 95119232770189)) (lf 8855446076609906966728) (lf 1957999)) (node (node (lf 1204243) (lf 196615) (lf 1204243) (lf 1204243)) (lf 1466517) (lf 1008925627905638600) (lf 2056419)) (node (node (lf 88521223397525) (lf 126454307012636) (lf 88521223397525) (lf 88521223397525)) (lf 96114251527134608856825886) (lf 123710025179297) (lf 1148555360443547838)) (node (node (lf 55528088969221) (lf 14227767363) (lf 55528088969221) (lf 55528088969221)) (lf 128107132035271) (lf 13282160193960349040712) (lf 3457315))) (node (node (node (lf 109960357789828) (lf 3391845) (lf 109960357789828) (lf 109960357789828)) (lf 4228243499) (lf 48933972369429) (lf 140203907735783)) (node (node (lf 46730922074117) (lf 1695879) (lf 46730922074117) (lf 46730922074117)) (lf 94905178124558541550665770) (lf 9224371956933029675162) (lf 17114783975)) (node (node (lf 6375612447) (lf 15435874344) (lf 6375612447) (lf 6375612447)) (lf 11806492703664571285536) (lf 15772475619) (lf 3350935)) (node (node (lf 88859811084653856798556166) (lf 13422420040) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1794253) (lf 7449960491) (lf 3440941))) (node (node (node (lf 918828892453732493) (lf 3244399) (lf 918828892453732493) (lf 918828892453732493)) (lf 35737416622125) (lf 121510330671253) (lf 111225898279995991998988336)) (node (node (lf 86871553228934) (lf 17046757502) (lf 86871553228934) (lf 86871553228934)) (lf 68723570860061) (lf 139103053766813) (lf 16980599019)) (node (node (lf 14966841503) (lf 131952938975276) (lf 14966841503) (lf 14966841503)) (lf 46734412128261) (lf 128108474179749) (lf 3244303)) (node (node (lf 10920940892388331929608) (lf 15302516836) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 100344827939109294114897932) (lf 68727060930661) (lf 3326269))))) (node (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 32438613270563) (lf 16913129596) (lf 32438613270563) (lf 32438613270563)) (lf 15906480325) (lf 68726792429645)) (node (node (lf 9961593105864873607174) (lf 3408241) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26941055115281) (lf 990910679573102740) (lf 132507192074417)) (node (node (lf 18143619768329) (lf 524312) (lf 18143619768329) (lf 18143619768329)) (lf 11658900734477227884572) (lf 123709890863261) (lf 17114816699)) (node (node (lf 35736342732825) (lf 13087752250) (lf 35736342732825) (lf 35736342732825)) (lf 125907840344261) (lf 1062977070777794724) (lf 3358995))) (node (node (node (lf 10000343173) (lf 3162443) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 15302656100) (lf 59926403964965) (lf 59926403964965)) (lf 62127843385361) (lf 139104396091565)) (node (node (lf 5436088337) (lf 3416479) (lf 5436088337) (lf 5436088337)) (lf 483379) (lf 189121973354568) (lf 1007715)) (node (node (lf 10404368998033204142098) (lf 102265050841116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362592303) (lf 140202833862871) (lf 139104060407996)) (node (node (lf 15235063971) (lf 1695808) (lf 15235063971) (lf 15235063971)) (lf 8486466157489704943750) (lf 1908841) (lf 3391773))) (node (node (node (lf 1630343) (lf 3539285) (lf 1630343) (lf 1630343)) (lf 130303739076749) (lf 6107586579) (lf 62129856897071)) (node (node (lf 14161191059) (lf 1105960) (lf 14161191059) (lf 14161191059)) (lf 4228276247) (lf 6107586587) (lf 1728691)) (node (node (lf 121506840682645) (lf 12482723880) (lf 121506840682645) (lf 121506840682645)) (lf 35738356260897) (lf 1013431976446263456) (lf 70927023841345)) (node (node (lf 11611185285) (lf 1835203) (lf 11611185285) (lf 11611185285)) (lf 8560262142083443769480) (lf 15638257865) (lf 3375401))) (node (node (node (lf 24740957888517) (lf 3359079) (lf 24740957888517) (lf 24740957888517)) (lf 11879702695) (lf 48933972254741) (lf 8855513644349823500462)) (node (node (lf 10537312389) (lf 1835015) (lf 10537312389) (lf 10537312389)) (lf 9224227824150620029098) (lf 68725718556749) (lf 16510681304)) (node (node (lf 6375596055) (lf 11543248940) (lf 6375596055) (lf 6375596055)) (lf 811075) (lf 55531981545509) (lf 3514795)) (node (node (lf 22542605918217) (lf 126457259802696) (lf 22542605918217) (lf 22542605918217)) (lf 1053962173398220994) (lf 15906726059) (lf 3408183)))) (node (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 96218878664867) (lf 15034122324) (lf 96218878664867) (lf 96218878664867)) (lf 15906480269) (lf 110016382146554406048989228)) (node (node (lf 1433759) (lf 3539313) (lf 1433759) (lf 1433759)) (lf 35737416572945) (lf 122609976631495) (lf 1085498367919390896)) (node (node (lf 48930482233353) (lf 647192) (lf 48930482233353) (lf 48930482233353)) (lf 103916399599773) (lf 139103053717661) (lf 2072701)) (node (node (lf 123705863938193) (lf 116560715481146) (lf 123705863938193) (lf 123705863938193)) (lf 125908377247941) (lf 108203214782563847118569510) (lf 3277079))) (node (node (node (lf 11074117765) (lf 3293515) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307651620) (lf 17047486590) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12396716465226540187664) (lf 130307497500845)) (node (node (lf 10805715081) (lf 3539325) (lf 10805715081) (lf 10805715081)) (lf 1532083) (lf 123709622509769) (lf 811059)) (node (node (lf 120409073885339) (lf 109961632350236) (lf 120409073885339) (lf 120409073885339)) (lf 4228341807) (lf 8265145767599913156766) (lf 115457138711704186634747966)) (node (node (lf 15235113123) (lf 15301640256) (lf 15235113123) (lf 15235113123)) (lf 48933703852041) (lf 62129454243913) (lf 3178785))) (node (node (node (lf 40134925950981) (lf 3211615) (lf 40134925950981) (lf 40134925950981)) (lf 8707709974640019669132) (lf 14698602707) (lf 69826438291503)) (node (node (lf 14161240211) (lf 12483354682) (lf 14161240211) (lf 14161240211)) (lf 1396149972701069334) (lf 14832853203) (lf 7852564565)) (node (node (lf 8117414157133615939724) (lf 13422362664) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 70922862583841) (lf 7181475939) (lf 3187075)) (node (node (lf 1368103) (lf 15436636262) (lf 1368103) (lf 1368103)) (lf 876621) (lf 16175145161) (lf 3506473))) (node (node (node (lf 9887797121270329483268) (lf 3539303) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226795) (lf 102762974726248130400632852) (lf 62129856946281)) (node (node (lf 954848892909928580) (lf 15435874311) (lf 954848892909928580) (lf 954848892909928580)) (lf 9224227823600260169882) (lf 12839352759550854397980) (lf 8389615707)) (node (node (lf 12819112095) (lf 11543371820) (lf 12819112095) (lf 12819112095)) (lf 1859779) (lf 107598678076773038304280612) (lf 3178761)) (node (node (lf 57727649128485) (lf 14227767375) (lf 57727649128485) (lf 57727649128485)) (lf 7315529805) (lf 9224444023324234498218) (lf 3522871)))) (node (node (node (node (lf 1089541) (lf 3227975) (lf 1089541) (lf 1089541)) (node (lf 129205167038635) (lf 138552693194836) (lf 129205167038635) (lf 129205167038635)) (lf 778319) (lf 132507057873069)) (node (node (lf 1187857) (lf 3506547) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 9076798002144061571270) (lf 1007733)) (node (node (lf 10330573015638421454856) (lf 1835032) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 16980091053) (lf 9298154428528259072156) (lf 114852675792889672658288700)) (node (node (lf 123156108116112) (lf 126456320278586) (lf 123156108116112) (lf 123156108116112)) (lf 8412670170696942895236) (lf 131407277777095) (lf 3473689))) (node (node (node (lf 7231862348606289805445) (lf 3211601) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 139653278580836) (lf 97318390292645) (lf 97318390292645)) (lf 132506252353737) (lf 8855504637150434525356)) (node (node (lf 14027071633) (lf 3441023) (lf 14027071633) (lf 14027071633)) (lf 12550824083) (lf 15101272277) (lf 2023651)) (node (node (lf 1286173) (lf 14362574876) (lf 1286173) (lf 1286173)) (lf 69823216705567) (lf 123710025212113) (lf 140203773386943)) (node (node (lf 55528088969251) (lf 17046683712) (lf 55528088969251) (lf 55528088969251)) (lf 99135754527527676485861384) (lf 62129454227497) (lf 3359011))) (node (node (node (lf 79791760533807327459983364) (lf 3342687) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228259887) (lf 1744981) (lf 110621361574202983892762670)) (node (node (lf 46730922074131) (lf 1597575) (lf 46730922074131) (lf 46730922074131)) (lf 1396180759831953430) (lf 14967070875) (lf 2089207)) (node (node (lf 2214846491) (lf 1753128) (lf 2214846491) (lf 2214846491)) (lf 11806492703664705601568) (lf 15504023779) (lf 3285391)) (node (node (lf 3154436131) (lf 16913031292) (lf 3154436131) (lf 3154436131)) (lf 12175328519692063703106) (lf 7315742819) (lf 3326251))) (node (node (node (lf 95118293049477) (lf 3309933) (lf 95118293049477) (lf 95118293049477)) (lf 16040583343) (lf 119311307530437) (lf 111225898279995991999184976)) (node (node (lf 2080579607) (lf 16912449543) (lf 2080579607) (lf 2080579607)) (lf 68723839311931) (lf 123709890977949) (lf 8523833403)) (node (node (lf 14966579355) (lf 15033794604) (lf 14966579355) (lf 14966579355)) (lf 46734143692805) (lf 107598678076773038304034852) (lf 3195149)) (node (node (lf 10920940892388331929636) (lf 1835087) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 5167947789) (lf 68726792478821) (lf 3522875)))) (node (node (node (node (lf 2483134469) (lf 3424585) (lf 2483134469) (lf 2483134469)) (node (lf 1053937981860438178) (lf 15436791910) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1827023) (lf 139104396091621)) (node (node (lf 2214731785) (lf 3187075) (lf 2214731785) (lf 2214731785)) (lf 131953275027628) (lf 9076798002144061472918) (lf 1007735)) (node (node (lf 32437539397651) (lf 16912449560) (lf 32437539397651) (lf 32437539397651)) (lf 1564735) (lf 1576329145188204574) (lf 139105000063196)) (node (node (lf 2886000675) (lf 548928) (lf 2886000675) (lf 2886000675)) (lf 12027736546106338197510) (lf 8781695141208057757862) (lf 3244315))) (node (node (node (lf 581639) (lf 3391829) (lf 581639) (lf 581639)) (node (lf 130303739125925) (lf 138554572243056) (lf 130303739125925) (lf 130303739125925)) (lf 8855378520966094717072) (lf 62129856929895)) (node (node (lf 1812127763) (lf 1105944) (lf 1812127763) (lf 1812127763)) (lf 1548453) (lf 6376104027) (lf 2056403)) (node (node (lf 88521223397517) (lf 131951865233436) (lf 88521223397517) (lf 88521223397517)) (lf 140200551866543) (lf 1013431976714764496) (lf 1148555359906676926)) (node (node (lf 55528357404677) (lf 14228676692) (lf 55528357404677) (lf 55528357404677)) (lf 128107668906121) (lf 132506789404901) (lf 3506467))) (node (node (node (lf 109960827576454) (lf 3424613) (lf 109960827576454) (lf 109960827576454)) (lf 7449468971) (lf 51132995625029) (lf 140203907735727)) (node (node (lf 46731190509573) (lf 14227767303) (lf 46731190509573) (lf 46731190509573)) (lf 94905178124558541550665754) (lf 1810525) (lf 17114783959)) (node (node (lf 2080595991) (lf 16107044904) (lf 2080595991) (lf 2080595991)) (lf 1597507) (lf 15504007331) (lf 3416479)) (node (node (lf 127005338427555) (lf 116561655005256) (lf 127005338427555) (lf 127005338427555)) (lf 1925325) (lf 109412288176133265261609002) (lf 3457325))) (node (node (node (lf 139271) (lf 3285391) (lf 139271) (lf 139271)) (lf 35737416622121) (lf 990910679573217476) (lf 111225898279995991730552880)) (node (node (lf 117658348609670) (lf 10469212184) (lf 117658348609670) (lf 117658348609670)) (lf 35738221912093) (lf 123709890928845) (lf 16980599003)) (node (node (lf 1318945) (lf 138550008840236) (lf 1318945) (lf 1318945)) (lf 55531042021381) (lf 1062977070778040516) (lf 3260687)) (node (node (lf 10920940892388331913224) (lf 15435874383) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 14027432133) (lf 62129722662989) (lf 3277119))))))
set_option maxRecDepth 524288 in
private def p2462735 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f460438835113e1de25e7c6fb14492f3620184010e4d2f2e35e862b070e17342bf4bc994be07fa5e3c89d0f952e0e0e482c495ab10242c24a8f8df62a3c51b89db14162c7c380899d17062b525e2c2a7064207545e28b869707172452085c1147a258c2d386e5124226dc153832103aa1b5402a829117062f1656981fc95ab18ac35e85810afe0afc56a4bc383fe2eb61ad8a5f94be1f2a547c6fb151e1ad45d686e697830bd45e0482b90560f5a5e0c18706ad2efe148805503fe04645dbc7cd111a1e5a547c6fb136e169c1ba86cf13b6282c58f8701133a1bf44908963064201545df8a8f01b6250c52383190e4d2a3e02a84a5151e0bc418c8317128626040c3828517220462547ca0b13b62eda41fca8f107d2efe2f886250c6229044c0828d037607fc5dec57717772bbc3e44bb98a9a15b25dbcb8b145d2eb65d68a2e976b0dd42da8576976705fc5d0814f128505ce064817297631534300856e975f15cc3568470975b12c45124bab86e211b25d4c6b5174f12ec5d2c5cd0dcd2e8e252805502312e860c3892096b31bec4ed8a0b163e1bf435f8b58973f0e3c2c24b9d837207fa5cdc2f306a920b6426875787ae1d5c4164b9980f209425cbc1d3065e0b42110c26d035208820b9c17302692e5642c879897271af42ac8a510e3d2e461a98b8f94be1e525c6c71b0d4e15ba5c5c7270e421bf45284b898aae1b841d085c30b412d3636c85c716992e1e36a81d505a12e1614686050e962e025c1cad9147a0b440ea896297031bc4190871516ff29c41aa4b7d8ade2dee353871496071b2c5814b798b5a07540fb4adb8d561a9456d4b778b8216725bac1d50b6607ea5b9cb1d0e42101458f4b7186561d241aa4b6f8a0212dc2434b6d818a134c09940a7814e07dc0ff8261010e1de43a787af106a062c02a842a8fff1dfc43f87fe96d705c45b4c0b501292d9e1c7847e96cb155c1c485c30b052d8e290844f092d2d861958354951b2a343f84b5f889611fa5aeca6511452d6e35e873a96b329541c2847e96af02d4135809496ab0e0c413889f101d2d4e3a7882707ad2d463758714969f1784334827704e20b9a58ec7270e4618543128b1c969b0e8458286c30b41065e369832b0c8a16c423a4193832602240cb473582ee135c29847338e6a1a7c3994b4b8dee0b725a4c6a50d561cc25a3c8a9108322744204b458da60ccc1694b438d561c5a5a0c55b0b012cfe41483d6967b0c241744b3b85e6266a59cca2d060225da59bc33f0682025259ac1cf03612cce29386df0e792cc619989b6965f084c1764b2d863e0cac59582e88a1f143c224848096571c043838a4296530d14174475d8eba20c258bc2e905da05bc58b4b2786261c8a592c5cf0dcd2c8e3618480964310c42a44b1f8dfa2c7637f83e69637084c1254b19863e0ba258bc26f01292c56293849e9627155c2bf4b11862e2c3e0e082c4961b072431685808f4f229c3d34b0b880e101438f4b098df61c7a583c32106a52c161d086e109392c0e37586090e292c0636c86db074d2bc611a8af10e292bfe44688aa95fb0e242c14afb86d20dac1e24af990c222344214af790b222b257ac26902de0252579c84702761eae3b587aa95e322ac3efc88d0fbd2bbe453885c8fbb182411a87dd0aed2bb6313872095d7112c2404ae9878e0f141ff839895cf1c8439386fd14a92b9636f849a8f3b22843ce4ae3914e1f6a539ca7310b92b8631687208fa722843e949bf937e005256fc44d01a11f763ee885f913a217a4c3c987119e00523e1c87f0f852b7634b869515b72a4c1aa4ad98db21704373435991620d6256bc32114d52b56202872695a729943e34ad18ab6160a567c5610d912b360bb81328fcb1f9445987909597021c1eb877b159322844144ac78d8611dc2c14ac58dae1b9a561c50309012b062e486e6957f101c3934abd896e2ad255dc7011573143c3914ab78df61c8255ac50109012ace538835c9563112424e4aaf914a221a54fcaab11092a4e39788b1952622c2405c80b153e1cc2435c89d10d51fbe3b587ee955b046c16f4aab916622c2554c86b113a22da553c7010d912a960b980c901f92a8e32286789543061c1ae4a9f8ed622ea54ec44909352a6e45b87e9913a1fa254cc44b0d912a5e34c8695152b07542c54a939166200a056c6230536094405686929523112424b4a8f914e1e4a448c6b30e2e2244546c8b311452a2e2758716951322443594a87810e01643bc889f0edd2a1607582c495071b542c586af05a92a06039825094ff20643c1c0870eba1e0a53cc5c914f129f63118a7b8392160253cc6230b011d9e3b3884494ef094412681a5044129d6538835694e7229c4024a71900a229645388a494df10ec2a24a6d8daa15340dd81d50ade162c42d88679166219a535c6d5050a07541a98a6985a2299e4018a6591661f92343c6870175298e002800f039929860d3856294bf22744034a5d8002021c3a888a10ef51d5600087538eaa1d4a52dc88d10c1296622784a094af1dac4054a5589f2142c1f34a53914e20fa528c4f50a0a0f9a527c08901160d0a526c0d30589292e00083d70ea6226c4154a498a021c7a28bc3e50a2d1f8e3bc889f0fc51a6e0c7818d012911d60ea858b0d5e0b42236c46d0d3611d2523c4fd0a220f9a0edc1db0c8e162a522c38908fd) (q (ReplayFast.packedGroup 6 0x227440f47ad914e1eb23c0c8a70f011fce45387f28997216426543fd90b20ff23bcc8590ef11d6642c87588f83216441145df911a177a3c2c88d0f0902a644680a88f7f223444547bd911a21b23ddc88d10411e264598788818322cc06046b3912e1aca3dcc8990d651ede44a86b28f5b224c35945df90e6177a265c84b09950ff641983fc87af20bc1eb41a18f8206823c5c7bf03411e263db81a08f0f1eec0d047858f7a06823c0c7b9034105a63d6816881831e1c060477d8f1203023bcc78b018102a63c280a8810f1e0404347698ef2021a3b2c77d010d00963b480248eb31d9401240018eb200023adc75b0001029e20980a6867b0a4419e474195ee1d0252ac03b14a92ebe2dd8bbe970b1b3c5d747dd8d961f72414c41910512dce1b48b72969f10845a74afb86022e1256bc2f315ad2ba657d8ae894db16b45364a8780722a1a5dac6cf17692e4e1b78b9283b71b540ed4bb38db62eca5a6c4b316992c461588b10968b0a9c5a24655883219520eec03d03b9194e20c865287070d841c146518832194232bc4190cad147620b851c87030d841c040598072016202bc03900ad0e7e01f839e873b00fc1ce442b882610aa216c413085910a62098428885f104c217451f882e147a07cc03b01f12d5e2108b5696d7107c5b54b0186d62c021c9c3690725016e020805a80bf010402f443f883610fa21ec41b087903f602180fc81ff010c07f41e3808a078a333c4210ccd078602281e08a63107c298445586da11521cac36907290e5e1b483968cd310843344a6186de29822b1c36f0ac514ce20f85328a5f107c29743a786d60e9a1d1c36b074519ae210866a874b0dac1d2405d808201725ecc27117b12db60a18b6c8e6b107c39a4aa580862a92607c41f0836303a60dc645183315342c54c17951e1c5a60ac5270a85304e37083a10b3530463c7877f8efe021a564c51d07ae2b2442747518ea20002607c54113f130361ba83b2981707540fd4c09842a092a603c63d0b151fde40687f68fe322cc3f84af5816a2bd2544c8b315110a6614d82990129301610982e698071c24173479f842a06c23a9c12700021d4c3cf482987ae194441488a110f51d7610583d70eba1f5a600c519092d134626884cd0e792ffe205840d0499217642e871697fb1c2410b82e697f71004205868e97f3188c2c34bf783561b225f4c37517d211aa3d7c7af010d2fd631e85a48f5f1de444f87ae97e7198439d449f883e106c2a3449989321ae424f4b5b8dd61c5a5aac1cf05a121fe37083a1093d1ffe5aa83d6867b0a04149833d0ffe021a3bfc87f0efd0bae32e8b5b17a50b9617586c105c92fc626884d305d12fbe039814a97db18a43474be78dd61cc23a0c74117cd0e661b4839897d709e43474be98d5a118c2b94be78d221a4c20585e107cd2f9626784cd092d2f8e29384970d7e1ce258ac6df16291d061b4836b07811cfe3a086b50e7d145e1ef851695ef108420d8690908b211457b871c97c318243028a3297bf0f942894bdd81e2126a5edc0f10a32126a5ecc5eb043d2f5e10981b08e9b227c3a680009023226c4084bd581ea04523b8c89b0ee12f4e36e865d0b352f3e36e855f0d912ee636a8a3c976712c424d4ba18b1a219c3e3483190620f5a5c5c44909052d0e34e8b4297030abc18482c4963f045c5c7835c963b15342d68b79177615ba583c6d914792bfe28184b5090d2be62418ae78d8e0b12556c47115f215b2547c6a908dd295607b80f514b9294617b8b80948f0dd45dc48618d6211ba42ecb4708dd209e55786808fc71f8c04347cd95fe21823cccaf70f311e6e36587958bfa1c523bdc89d0f291d8637d8a2f14161bf44ed81231432295458f86bf0ec22b9c20384b708fd1dae3b5879a8ec31bec517812314321afc1608abc84131dec04341238df6276c5058b1f07d21c044ce88fd13b223ec50486ff0dfa1b044db896304121d8416280d312420c843e68943148e0384073801503322f343938b1d0c56103c3188a41146e260414886cf05e606ec091835302fe2ecc51785450fb705dc09a47cd8df61d843e647cb900e1fa45c347618df6258c4db8a8f13da1c044ce82f106320c5c4a189810ec228ba3b6c5c70dcd1d8635a8ba109761b9c2e38bd48ebf01e412742098df6258c4db89db14161bf45288a47063208241488b1d1481082652883190df6276c37e8a0b148e26dc58f8701133a082417989810e9f18c439342098df626dc380899d04121d3c0bf8b068e9f0b0c52883190df6276c37e8a0b148e2c7c0a9840f0e4d082637d89b70e02267419086fb10061db43f882c314a20c644ed86fd1416291c58f8701133a1ba4104898100f2054408d82a705bd0826402875f10ba1f6c401876d0fe20b0c52883190df6276c37e8a0b148e06cc4b18b1f0e0226743748a2f17a629041048a370d9e16dc30082350ade01843578aad02a1082652883190df6276c5058b1f0c562e2a091c6010b6e200c40288070eda1d7c3b087870fb621743e5822f046a15bc2bb81ff0412026401086ad0d5e01b43ba874f0e9a209c00083d701ea048c0604a51857e1bec4a187cd951e27b45e784b314a228ba3b1c7630f99294637d89b70e02267417a8963151e27b44ed8a0b163e1bf435a8a5117421c9c37386310b8e26045eaca3d054e2b5a5e9c6251715) (ReplayFast.packedGroup 6 0x270c5c389bf076a209440e87d114a60cbc16d806706ee06e401242db8076267c4d282da82d3276c4d186e702d226b2197c1d1036a07ea0b4c0db00aa04643cb87bb0f221fc4532877b0b4e0a9c2a48543084614641da83b706ee307401f8b4502461c7c3448403087e025c0b48331065e26fc36a81d505a905a63dd83b5007e2ec408e8168983b1eec02a83b5082a0d8c3b1803b01ee2ec419782cb03fa07ec14381b514a92ec615389c3170e1eec1da89bf050e019405449db8db626aa4dfc41514fe0e7a029c053139d075e0dd86cf1761014e0518053137e249449388ff12460a141538321094a0d540eb892e937f07ac4a2894712020c845e084a51012253c4ab89590f7e1b6c3738ba50a92169c2e7895b0846257c300828d0d0107ae0f5896512060a9c1908bc1094a200c60f896c83d70a140f589db120907ae1428187094a0d744038bc703ce26244c886db0dce2e942e38995132e06ec5bc41e7850a061c1ae88090f7e201c5e3877b100a2bbc4018a65094a0c8444b89bf177e079c3b68a3a83cf2efc15380db183a2d1416982cf0222048c34a86a103d6079c3738ba50e3e171c51885f10add30765df810b0dce275e2d385c70b9a07fc0dd8a30937f278c4f38bbf0a922b5c3738ad9084627a42d389d713c9028e264892505e6249a029c053014624944938923050a0a9c190835503af200c5328b87183a24f2051c3a9184225144a38951118a252c48082a706422f0406d818710062014403880914ca1fc45298aef0ef61efc089811912ae03dc36d80a318460b6c543820703ae26fa611c01b003a1b9c5d285a7170a256a051c28b014625642a486e7174a10dc2d3895b13ae257a610cadf040a259415383211782200c60fca65170e25ec60ecbbf0ed9081606d8187050a0d74403877b02260464028804b178e08141908327059626144c5899114aa1b6c0da86e70b4e07da102c0db030e0a141ae88070ef6044c08c8051009600e44028a5315c62ff44c886db040a0aa460e420593221b6c4c5898501ea0a1406d83a914aa1d543a6880f183a1a74358846f08e213a42718383105606ec10285f9045d30760c38a6b0eda265a5fec18701b60a141ae88070ef60464028804b0226200c3f88a65054e225c4e18bfd03a206d410382d10d421e1a5fecbbf0dce171c4ff89cd14a92efe36c86db143d014e0298925124e23fc491892f050a0a9c179832100aa0d54401880714ca2f1c5c3893d15ae24fc2dd81ff036606ec49d8b3f8b82155c580c5830b02101c1c9405380a6132617a82ff12c9014e5808945128e2544462894b129e24044b082a706422f0406d81871006201440387f114a61dec089811912ae03c402680530db60b6c0cc820710662d2c15984510246127436483a50b2a1b9a16dc0f501b60a9c3ad8a5504060b6c16e84c90d2e1aa437c846f09d220c2580cadf15ef036c0c387818f020c844b28989050a01541ae8b8f02311e061ab8803100a201c53287f10ef6044c08c804b00aa01444dc89dd12da26244e182a714aa07440da820705a21a843c04adf9206241414289db854e0c841aa8803101229943df8b871236276c48b4ad78db22a062e286e693b71b642a486e715b2108c2d385c5123224744ebc6010d01273e4c789cf13a728342588a0e939f25cc49a8955122626a417c82a706422f040c38285100e29ac5e38a130db2273c3b689de939f1b6402a86e715b2169c50889cb837607fa4e3c6d305a1270e15381d3040626fe168869f05b926ee36e86610b3526864a8894b14b925ae35f8480929b27144fb88e714b924b614185f51595242e1878a8091eb084c601801291e30adc5fe801091c30adc5f8850d025a004438482e891bb1c2c26e48db8932126c37083a491af1564364489f856e0ad41f1424d913e2ffc12684090909227e205840709090efe385889f05d1017e1c885870b0a00dc361805f077e120a46ac2b715bd234e4ad85fd12bd231e38e871509ca13b4376882a9143134c38588a111670ad417648a78d7e120a450c70b07c6227c15b82ec8b3f167c35b85a2913f04c41f1489d8022225244dc6230c2e004c4294899802221ca053c15b014d225e1538ad6802b23d400a488d91d22232445c8f9111521e645f887890e7234c439489591c226fa436c8e510d92166478885890ab230c42a485391da214a425c8fd109520ce4638832905f232c417480191b620021f3c8dd07cd0dae023836a86bf23541af4893883a2c021d3c41d074d0e8e20e83a2874b10741d2439f882a0e7a1cec41507390e7e1b1839e873b0d8c1ce43e791ae0f9a009c01307cd002600483e6802300441f3401593a60052446c9c70029222e4eb801490f3242c00a487393420052436c9c3002921664e7801490ab24b400a485393960052425c9db002920ce4a68014905f25ac00a4801937600521f1c3e300290dae1b5801486bf0d7c00a436d86da00521edc3db00290da61b4801486df0dbc00a475b90021d6a3fec8010ff91f5e40087d68f6b20043da47a390021e8a3b9c8010ee50f5e42a83d6810f2154043400190aa0002411c85510a5205e44d88169043228459f475191421d423bbc8a10eed1da644f8768901b227c43c41a1901a0682012c80d00491f4640687d08fc320343f047b7913a1eda3c3c89d0f0d1df644e877c903f))) (q (q (ReplayFast.packedGroup 6 0x61c06d8bc11006201c532877b170e2e8c5118a3b177e27ac24fc5c707b312cc3734093862a0f6450b841b012510862588a2c883728b4102c4b11445024e19082a7123e281c50289d511ee08145c38a23187a2efc51d86e70b8a169c51f8291145a150c28c80930a4e290a049c321054e2e1c36986f7168a0b440e9809310160d6a102c205148628b42a18527144508163f488b706421b4c37b8731145a14642a14093894a015407b86f70da60c84102408d8f761e5a029c053011a0c6c04983e1931a07ac62440938636024a1ecc077040f039c0a9420583120404620877f137e0ddc42883b3103620745558a530e6211b425f851c83cf16e460640938e461c9c35e86bf0d6a1ba437d86fd0dfe1d842f886310c4e18b410281eb0126079a102c41f083615144fc40938da60c840088013002a214c14885b701260dac36982a7168a2e1c16880f110da21640e784b109421694298808f0cd1079e37385a7181e1b4c1908011002600541488c3701271fac3f487bf116e1a0439884230a321514446408d80a602344c68204811b014c04689110409000600087d50415023602981e709460814210841f0836024404989f1126615141a1808c83cf014c0f38205985a0c5c0f5c7230e4e1bf437f86310011079e24f89f8811b1cfc61f405380a6023418c80e702a600bc16286c10e450236051808d124e25944c78905030e1d4c06d81eb040a1e02046c0a3011a30c456f41738db21db2046c321054e028c046892512e6061c5e08c3301b607ac4018c1f0f0102360f381730ec21c7c19082a71526200c5328b87177e20243df82850dce081c04685c71451081e2d385f10a92150c21186890d0229042938a2082e70c8454988031556299436986f7168a1cbc39884190a3205cc0f3c75313a505ce19082a71526200c5328b87177e201c5e382850146150c373808d0b8e275c4e689c2811b028c507893903ce2bda029c05302e60f64046809107c201ec18c8153029e038409a417382e60c6439187270dfa1bfc6238403081e054c0a780e1026a05dc2a2899282e705cc4818909117a0c641908a9310062aac3f88a6505e60a9c09b87230e4e1ba43b085f111862d1459080bf02be06e4103417382e60c6419087230e4e1ba437e86ff0ec21b4c4658a650fd2200c45b8a930e62146462884030a8a2e6a628c011002620ba465c6d306420a9c5a280f501ee232c4ba84b112ed232e549880315563144398417382e6010c02388cb119e0a1417982a706420c641aa880314ca2e1c4728bbf093a1afc3914c538d86125a628c6f7026e230c26281270f3a3136427851c97fb01542dd8291176a2eec0ff4b21850a0bcc4618355023620140a78ae300c208d2461c28505e60d5416f87f3100922fe5328b8682e70c6439187270d7a1afc35a86e90df61bf437f87610dce05cc46188bf1321273e0d98a4c917f0c6445f89cf154a05ec0a680e101f905ce5d285cf0b8e18dc20384031642103c0a9814f01c205cc09a8735093602241d3805b0785230e19586d3118629943f48803116e1cc428c8543173725dc549c2851735273e393849b092e2a941d2814f15ae2b64207863691870a9c19586d3170e2d1416880f1039e22fc4ba83a3143e0a1417985a506aa18f454948bf8e4e127424d83a515ae2b6431b8403081e152439a814e80a7273c02980a31196233c46188bf06421d4c0f38bfd15ed31165c38ad303ed310619986d3054e2d1461282d0985b31046288c2d188a25044cd80db05ea061c1908357100e1dec5d18a23096627aa622cc45189930fe19082a7030e2f04401880714ca1dec61f4c45988a0c8415381871782200c4038a650ef60c5c06d8ba309461c8c39386fb0dfa1bfc3188c3f0026004425d8800988330b46208c51923e0c5c39187270dfa1bfc3188c4f8026004443c4c419882266c626c3171891312e1d083c298931c8c39386fd0dfe18c4623c0130022261a620cc411282311618b87230e4e1bf437f86311887004c008885498830c8415380db030e2f04401880714ca1dec5c38ba3187930fe06d81190226012c02889c513ee28bc61289c6987b2efc3738c37187728ec61cc5c713d530de18b87230e4e1afc37e86ff0ec218c45a28013002203c4436836b093930b650b83170e461c9c37e86ff0c622276009889c80a7014c6168c3592ae12c44ac4c33924a128c0518af7097625da616c053185a30c648b8c2f89622452616c9cf0ea630a2612c1d3184930ae25d8a2c985326ac25889ac8ea71d4c613c4bb0966286a3a9c0a309462bdc49b84b11271081e15386d30dee2d2c16f8731040e0be6262875280a7273c029890712ce252417c84a51843276c60e89a285f330844c182f91251308661082da9387014402582a714ca1fc416889c3184b074452a4c238d9e18045364c2193b630765d286e70b8e173c4d98289160e26c44d781bb0d9e2c72583c601135d275e2d381fd03aa275a16dc983125205a44da41818dae2c1a0b4c0db13b61b9c2d389a300aa05a40c08185135a152421182db022a1e443cb8a650f7e2d14091871f0be21a244d98bb185121a0216dc42300aa169c5d882db06660b2c091871f0be21a244d9828903fa1a045e38888976301543e3881b065e0ed41db8363082a0ddc52a81d304f607f216dc03b00aa0a9c06d8a650fe2) (ReplayFast.packedGroup 6 0x1cc2693c9890b8e265a692cd210c12348e52d88ab0e2934863048c5e9a3f1b642d0859b1a3b09d40f04d1b8db612c43734d1988e220fc08a4bf983922fe268bc3750b7234562b686ad08d5344e2ad8a7c9a2310dc25d85488f470b7c05f82dd05be176409387a31061343e06d818717453406366844309c2340438b4d0d8962305267dc93d01ce33ea685c6d7174d342618a80e10589341e2098415191a30b41da4d058f76210a550c2911541340e1538333170e2a6c6234d01915221042354cff863e1cfa66cc9f719b133f64f183a1143533ee49e80e110b133e62ab8a7c99ef14743984cf58a9e317a191c39f0769055e191815706ad33ce07380e111290ab615684450f59055e0ab82de99e309644144cef8a9e15b25cbc2a7172d0cc615380f7066133b632d8ceb8e061ce2674c82b0aa21d52673c8c112562b2a662c5271989339616581fc99c709fc196835499c32bbc529837f037a2e12654cca905b921de1538b868c1f183c1eb887699bf110c2354cdd91f627645654cdb91e627445654cd991ce27145654cd7851e06241ae4cd5927e0c544be482d92720c544bb44ef905a13ba669c15f05bd334649c80e101ce2232667c4e70c061c4a666c36506c211aa64dc5511935319e6338c871595332e4b788c912d22b2a664c9fb139223ac5654cc798d61bfc3158952998b12bc2a14cc3851a2512660c44f0d9132fe39386250c2a32f637f895297130a9c19982d1039e2e245114cbb99721d545cec04b173932e60da81d103ed32de1688c2505a532d60e982d09967149c39f4cb183121d92657c55b06dd32b62ad858498b7108c21b89eb00aa316a655c04b037a07fa0cdc1ff033607f264bcc970b39104603c841086630cc41694bcd98e62f342ff88208be717fc2f9856b10621d6c22280d708e132a6156875484c719e4340826317a32f442154ca7940e004c0048011111527c637f889d93e22272627c3eb0855244637f86fd122200246274ca58c3e1c7a405ca031015328e2198544830b01440c281189943189c31889fc9407187c31589fd9406004c00480110029202e51989fd0c4a004c004880a8f031e044b34c9f863e1cea64ec2890522259a64dc1b70add326602881890231313e48886fd0dfe313a64bc1cf036607da640c1c11732004a278cc8108de0fcc2784c9583ee006c0fe4c9381c2039c43c46438ea21d541048643105532461928a9298fb0a9c63e4c8f807600e408b4c8d8826106433f4c8b87da0fac236484d862e0c64492475786da0dbc36443f388de0fcc23844f18eae21342784c8999021472643c36506c211c261fc6e10b8630fa642c18306460d5a626c7511899320e147818906b5320622184bf08dd0cde37b8167066d31fe0ad815d0e611cb620c84170e5931f61b2836715110cd637b83350c921cba63cc37f0ea12f36639857706f62082029c053128e25844a48bcd12c630d661a8957182a25625e6c32112021ca436986f7179a31e461a8bc110062aac39885190a86256263cc92306321c9c39186fd0dfe254c312863112be251417987c2979b061c4ac892306321c9c39186fd0dfe254c5e6840f0a9215140a784b102ee14ca4a9c95318f131ee31e859c8f871bdc3698321054e0d5c4018a650fe22aac5a282d116960b7c63b87310e5e03d407b8263033e131409381dd0f861e8263cc009002600444194c77864a311a0fccbbb03f131d632286d10e5931ce2f9854f0add31c632085f30cf10cde19b873098df15bc0fb854b039e1672047c08f01120a82636ca9f0cf131ae37e86190e492276004889c98d30c945e04aa386321c8a4d3c7270e4617c455187609187269c4614c0f894a303a621c0091885319e01d80390229319631e859a98c721942b94c618962264a62fc1bb0add31762f0866698b70dd41db4c59830e24e262bc05513c5127e36d849e98ab294c2364c51943a06ec4ba4c498aae17042c04c478dee05a2334c59b0b4209d43344c3f8742155c5c4859b04ea19a40f085e10346160261bc73b0f7e30da61ec5f1186f18f433c4c338dee0c941aa88b102d31b44322872e80a7014c0b489b4983f1b540ea85ad183d30b640f88889843075460fc54d0b1930762598ba4981f16e41ba8b8482d3014c0b48982981b00246234b9b8946129437385c713112c86313872685c3021c3bf87d50f42082c09382e0960f01542dd81fe95ef0464089805114a905a60298169120d2b7e02581fa8183111407a80c080cb0a1c032823493af2b5c51449c392e225f431288cb80123142405c01110a50b6e222846e82d3202c16d83330ec21c8c17889a912ce26dc18c86d7125230a460e89a3094a05a216dc80b1352259c46589b702461b5c39182f1063230a460e89a3094a0b6a465c9ad054e1bdc46589b313862e1c4d580931361232e36989670512270c5c389ab119626c425885bb15b215242a18b07084614643408a9f0e61270e36987e9116e1cc428c8c290a85232e4d589a9184212cc4d148c380260044004887291331f44412480b862e1e0639186ff0e4e18c430e89a703d6004c44c44218da6074c32482d115361cba049c4b115ad014e029899b012625fc511842106420a9c549880314ca2e1c5df8a3b100a2bbc50b8ad90dce28d42e285c7037628fc4f587538c022ed2049c321054e247c50b80931282)) (q (ReplayFast.packedGroup 6 0x2e6e2e385c5173626245d7899882e305c4299483f830e11bc41f81129a67210c52d88470fa2169c264854d0ae60dd44c485cf128e26641488b7894d7263439087270dfe1bf42828c0c8f2f29ac4c78797128d29ae4c68b93096e140438f86bf0d6a35b423f857d0dcd1e5e4c68b930f2e26642e48581057e355a3cbc7971209261e148832b0f962dc23cbc98d1726355c4c187971312173415f85808f2f355c3cb8319124d1e5e25280550b760a4406d81871a1e2ebc3cb81b30ec631240fe81d5132d1326264898f0d9a29ac4cd44c9899234cc07280ed130d13266b888cf0992266c36589950b8217242e683a5133226246a9874b1305354e4a386cd131e34cc48280551aea03ac49380d313060c0c0c38aa1100e1dec08c8111094603c4558899096b3353c33c44c98992263c535c6cf132a35f46ab8992899335ec4cc8d71056235d46be8d7914d613244ca855b038a35b454c8d5894d735e41f0861d1aa513264c1894712ca06ec1448d33120a35d407589270b4e1a7434c8187099235fc6c089890b8e265c5358b7906561f1c4ce8b591b0729944338c9e9b03251c5838993178e1404403872316e21d826bfc9471a66034c25184b9175e26226bec2c11a6535ee6b88d330b922654367898f058226346bc86250c2a354c00986ff0e4535e639087270dfa354a6bbc4bb0dcd35d636d89909ae7156c0e28afc9ae335a44c94d6f83b629526b6c98d0dfe1bf46ac8b9f1819354e4c684f91aa535ae36b86fb0d9134ce699899296e7187c3908b730d7a15fa533cb8714ce0d6a699c9051a66263c36789950d9a266c4a38d570632249c18b896513061a6446689851316036c0c38d690b4e17042e485cd132e26644c484a51a1e2ebc0dc81b51aa135a668d89909acf201c1a94d57931a355c37f86fd1ab230346b0c5050e4d355e391872109ea3562699cd33132a1b2c4cd8d570d7e35844c98d658a021c8a6b0cd33132a1b2c4cd8d610a02264a6b0cd33132a251c365899b1aae260c18b8965050a06ec482844b0d7e1ae434c898d1ac20dc423b871f0dce2c2c2f885a7181a15c430a886513321f445bc8b071a4d358e0ff8bb7022d35865b789929aaf34cc4ca86cb1aae266a6adc291160d35664c686190c563032699c98d1ab2264c25b8d5b058a35845b784871a66140c27984ff0b0a0c7430d8c0c9ac335644c984b7120a251c6ad82c51ac211244c84d618712262402a838f05e2260c25b898d09022af456184f313360c744938c0d0c3615642c08c490b4e17244cb899903aa0a443a58aa11abf297c0fe4d5b8d8e0acc15884830722261a6acc1cb039207144a38965130e11346ac899b1306241418082851ab6264a6aec0f10a32236a6adc1b3096e120c56183890afa249c4c481871ab62f1c403835306562b144ce4d5b80aa2dd456c899697932f241ae4d59839607144c3844d1aaf2af44c94d558ec232926a9c50b1819353e3df88089a9b29941684d2f8db612b45484d2b8d4611142c6875119ff20541ce4ceb98b6222c602c2b51809316e15b812d05d12f8e37385c50b9e0e92274c4e912c129fe0bc80fc8ce318f43228be3148513a62748a350b9a27ac33887cf09d228d42e689eb00aa170451d8c5b147e169c4da82911a5513a662d8a3f0b4e28144ea88f709d228ec2e389eb0ce2218c53f88470ed6353253fc375094a1b3c06d846d08e2303c27186ad037a353a338cb951a9913a62b28c5b147e28b42d385890ba226d40ea86d509760ea4274837b06fe0dc42a680db140a275447b8187052219c40db856b1aa234bc51186db14fe1f1c0fe804900a2042c67f858d0b160e6c31e864507862d8c5218431194e149c6754d518522075436a87910f2e2994433876303b607f40288a5505aa0b5c69c8329041134be57b81850226076c32380f510ce1d6c442883b085619ea338c29103aa1b542a686cf163a2de43e38bc710ce201c2c58671144501be09c813b02c201bc3bb820889d313a44da8a230db615343678a0513aa23dc0c382910daa075453f87c71006216c0fe8cab0ada042c02886710b1633fe43787ef05aa0b5c69c8d2e8ce318f4322867114860d6c2938cfe94ff075436a8a6510ce065c2c5858d148618f41cd8be289d328144ea88f7136a061c148854d01b61b540ea8a7f08da13a42718d510b16163431f839d102e20aa6a8c6cf10de21a43e88aef19c207dc6a7c56d036e17ca62dca2d0b4e17142e785c9147625844f58a35094a01541ba86d503aa316c6a6cd0f1369316e2a686cf0f221e4c3cb886715de1d8c3dd858b0ada07f462d863d0be22faa53fc1d50daa20f442388670ed6076c2c68113030a03dc53f839c9a9705b407e4d4983aa2e1c2c78d478f7a1faa6a2c47f0902350e01983949a8313fc69fc4330a91229e453840512d5036602580d9023133d6355872e8bf317e467a4d3d843606c269dc1bb0512180458e4d3985520aac3a848bf83762de458e87c70d3a22fa5f6c29b086a2fb269bc3891a66160a69ac527152134ce36184829a631c4c37686ef10612ace559871c9a5b26644828d2d1305327e36a81d50b1618f464f82d09a5b34b44c94d2f86520c9c1044d2d8522169c37285430a92108c69487c7110a1a042fe89950b9a17044c4899700aa34ae0ea81fc9a53146455589910a4e2674375832b0da6) (ReplayFast.packedGroup 6 0x2972332c17b01f903564c9866501a90f8636b85c505d503561f0899b01aa1d1c4ce86d70e9626644c988cf0dce173c2e283a5132230b6293849709321afc2288bd381fa05e439e4ba186062aca3a0c6d71aed168e69c8208878f12ec21b83c1078e00ac02d80af016234442a384cd0e810bae32e82eb17a6168c2af8ac384e607824cbc449095a1b6c6978ab11afa05ec24084cd0a6126562fb81b71495262607888da930b03ac56148cd98da1cba332c4b1132113260fe8ad305ad035606a8d70868f035c06e875081ab24141f0899b099223344c2898b0b4e0d1c4cb85c70b8217144c48995133201542fe829101aa0c7c193832b065226745d08927132619944c784a506ea2fac2128427041230b43b587d103fa066c65582cb0ea2035c08a4c2d86ea211c4328d1719de30362708aca97d71a0461683b6931b1dac3e88ce5022d199636c898d119e12dc28180eb1586121c4b5844b0e7619843328c0d0d360ffc2a44ba18522061c1818ab3154213942768805101222943df85f50d02109c56540d5868e265c2e2899905220f844cd85c1132a17f448285c7131201542d384c9119a26144c58ba103fa356c0cd8cab036606ec4b28beb100a201c4048a5315de22943bd87bf0d02109c4c98c2518c2263c25b8c83124e061c18188c7022203543aa4c83862a2b9a630c3e1133626642fe890500aa13242528d17022e137c0bf8d2c97d724141a389970b8e262402a85a70b8a26641488ba11ab606cc0fe81d30b822654655819b07c2266c26488cd130a262c641835506b6309417883030306264c3728927041235fc3a88ae7131e129406b84451a312b9e0758ae715852e861a389970b8a266414883e1133617044ca85fd0b4e1f1c5e3880711120d6c340817f1326108c3728d290a8d0d1e2d38905119a26144c586d503aa0d1c4cc85cf0b9226244ca805519662e8452b87ef0fa2320c16882d703f607f415482ab01ee06f413f8a5c9743169c1a389990b9e26242e489951966153448280550b12233c1d281d50daa0f844cd84c9130a262c412886510de22ec2c5863d13222e844ce8be70c9e1464697898f094a0dd45238573076e17c40de81b7084631845f581fc98c31f1c5e38a65100e0b5c6418a5497431b6c5d087390d7e318424b4cb38a9a241402a81d50daa23344c2898b063e0cac4ce83ab10de162c31e873f13222e86293899287570ca419387ef0fa207ec0fe81bd036e0a3c52a82091a720b521a3c1d50daa16242d38905119e0a441a38989074a01540fe87c714ca219c0cb899d07561abc16a80f11322264c58ac527096212621d5c9050522169c0ea8347131201540fe87c714ca219c0cb899d0b12233c1d286d50b1618f44c883ab063e0b5c07889930dca2c521d5ccb313250d1e14881d50daa169c48283e113361324466898513160ea42e689950bfa153458e81b3037a06dc6a883ab064e0ca46ce87eb11562e8416a82a50d5634e438a820905e20d1c02882c51b3f034c0884ba183aa1b5407a8a550ea2014440a81fd073a2e821d5c5cd132a15341f0899b0bfa0a440ea86d50b4e13246cf86ab170e1f9c3f58aef0ec60eaa6cfc3e1133617344ca85fd0522169c2648d9b133a367440488ab06b61c4c0bf899309be34344c84d9d8b9a26542a683e1133617f414881d50daa169c264876314b60eae3de87bf03fa163434083ab1325366e0b4864518d9366645287c89b2f1ae42414d958dde1c5a4c3c32b130e19141488ada9b2712e45924827904e1c726c8c74516a117d62fa8d90925b0a0c4968acb1b231bb438a4d8f8c9219045654d059a0a0eda6c6c4df08fd306e2d48c1a9b17173c6bb4d8996a20cac53a43ab873601242d38423075626242e684bb132a0f0c6c3c3710ad9361618083549b0306cc1624d7f86e20dd44c784b701d6140c24343e187c2264a6bec49d092e05ec06180fc9af710141cc4d798aae0f7c30c8b9b98922e6c2bf4d758ed21dd40364d6d90ce206a6b4c44908fd356607884989aaf15743644d538d5a15d2335c28506a509ae2e4857f07fe1a4c345826b0cd534ce2e783d89a4f1ac43518cb6980f301c39d4b9b806a0e4a5b7c6010cf11db636c84b90ed90f6636d83d8934f0b543f2811487c30f846b44797850a22fa1f0c797119e1b9437183e11ab217042e683a516c626421f0c3e1062e0f845b7898f132a1b8c3cb85f1130613244b28319128e249c48281bb050a036c0c38b1d1736265a1f0cd3316de263c4ca86e50b4e1e5c2f88983131a0f8439189650dfe048c37e8c0d0c4a100c4cc8549051a1d240bf8d57100a202457787bf1aa6269c1ba8d269aaf0cac1ad4d5392ca169c2648d569a672dbc4c789950b4e1e5c2f8898309922634282850909ea249c60686150c3a26644b28d3313120dd46a988651aaf15dc0dd89469aa7251c3b58d0f120934ce26485c7128e34ec4cb4b6f920a251c28087970dca34cc39189950b4e17c44c184c9131a0c5c1608965157a2dbc0dd828508960dc42038b1d0aee30344cb88650c2a171c3e88999160e2622699c98d0d7e1bfc37e847f080e30325d7c86514d71f44583479794d61e5c4c784b70a021c7c160896a8f2f29ac3cb8995130613246b486e3062e0c644a38965124e24140dd828501b6061c5cd89971a7634cc5bc89990f92173c5778c0f1311)))) (q (q (q (ReplayFast.packedGroup 6 0x125c33880f10b2e165408887391982034c38188a7194d281e36b86e711f2281c63b8a230a4e19c46e980e7111633ac35f88db092e03f42cb81790e7d33ae2af85270ce22ccc39c8a4f1ae2165c04a8179093119c636086c70e72165c24b44398b4e1b5c25d85cf1a16171c51f8a35147625842a681d51bc21f1c6ec81b3037625fc21c899b064219c221cc4bb11f2281c38382af17020c24675894109d2285c07680e51116084c17682e702ea2db459b81330872148c29f4ceb86122e04157870711f2281c63b80e7111633ac1098341067e2cdc176869b08722db42a4467183aa1b542a682a7170e1fac3de86709bc7061c17a83529bc31b5443386718b1616341cd86711445377e18f83210e7a1c1c06a4db38a9a1b4c0ea85ad0b1a21bc43587ef116e301e5a48b86975b12046d98d22939716e44e54a81822e1f9416b4875975a07f2308c66d0db6281447b89d5150203c460385a70b9e17242e289eb074a28d451d89610a9a26d448f80550daa07540bd8a1706ea12946ee86cf104a219443783b70ae6291c2c583ef037606f40db85d50c2221d43aa82ab01ae269a6eec1d50daa01541d58d8e82f711245488d7d02f6348c00280fc980f1b6c3734a818db62c9436d89eb15022ac424e8a170d8e110435f86e70b92171451a8a3b12c2247c1ba86cf0a9a169c50289d509d201542528941136a301c6c78865139e15cc18a81bb12fd363e0ea86d500aa1fbc3e88b8705ae2dd40fe82a91a7b06f4147827f14a9273e367884710ca11c44e78572980f075436a854d140a23dc4ea831f06560eac521886f180d2a0636d8a81074931ee0e78c7a9a5718a430b8ca691bb04bc46e4cf39b421b9a5f1c76109f21c7a2f9c74b0be5098e01e82628a2f022c28b44f1990e13c21b2c3651a5520fe06d883e97371b645cd426b8c4209aa55ac7451a7924b64498be28183035c0604131801604c231dc449156918d62b08cf2808b0114023859e854718d41ef863a853f0a7c04582a28be70a5449645698ad217ca231c6cd08c5098e64682628a2f011c28b44f1882e13c2695c6ad1a551f0e3a487c28c8710643214b898da62e2241fc6cd107d34563668d14979b1b3c5e645a38072168a688c6cf1a21362620c8d8e9aff1d1c6c448cf807a233a693c3651a4d11d636a84749a931b546a44d258d963492640c3151901032638480c88e3b1b2c38e4d3d8d9635fa12cc36104b10bae36e82ea99d70c3c6754cdd9412337266dca0119b5339e4988ce6913718a444d49a1918a268247ac2b511e926663a28998930f1d244c343c78b9e0f1a5f1c04717c534863658d209a031bbc6804ccf8d9a333a060c2ab0181302630d8c0882631c2c0984d178d96345a523c5ab148d33be36f8cee9a1317145624cf3856a34f263bc2b31a1130763a48c76937f00fc4df49c3983a270a650c0eb19e5307630e8ca09407186450149bb8db630724b8c55d1375232e4b888ca9aef1c246bb4893808e224a1d3c047074d0e9602383a49813070c6044a0b861e054c0a68077025a212a298ca0b001214c26edc6cf1a7537662d8829103ed168e02885a29baf045464c85a38096168a6eac7ef0f71374e18a82c4907f13ac41f4dd18fa207da659c1cb196615fa046c08d022d373e10b82ec9b9b02cc02d4dcb8712120a5aec6f106422d726e4cb8f0225371e0e682c49b8b13cc27f80129b431b5c36d8a248a63282c00980111095145e33383a50872151c29f818f0a2d12562a685ab0add123618d861d0e4d0f0e24a848d07850efe0be84d50a6104c609882b7001e00141f283bf1b420bb2663c727198e1c8a5cdc5570b3619a41ef85e117350e8e02383a29a0b34142354dc381ca22326e0c3710b0536fe187812d02a136f61ba86cf0ae536ee49d80e71b5936e63a589ac9b5f0bc41858dae9b6f1bec39e873904ee199c1ef83e50bc21c7c39083190a2914f622a86c88a7714f429d80ba9a2b1c6c454884110be34526dac48b0e71291e3678a469b67143427d80089b5f36bc38a4d238906120420283948e3b17f46918d9c8e331c7434b87189b6318145a8432d8da20cb4327872e93331bac2fe89989b5f1bc406a48458d9a036c275884508dd36b642980e1127536ae38082af061a0ba26d4c30116052176366885c8733101c1cc4da793520a344b94da58bee181c4184da3890211fc07283689b4309bc10f465f8cbe1cea6cec6cb0bfa3652231c7131152217c2ba8463112136562a685a90add35fe2fe86eb0e261b4432288a310ce310e2a685a90b151be63bf87a11596049c37c82de956b12a455a4b5d854e0bdc5c38b5d0e2d03261f285eb05da03240994b8594a62bbc5c24b3d855e2cf2499c9331885351622484a90a023512619c74918652da60b58b689aef1c043858ca69ae309bc13981b099831c1436f8cc095ab103c56a4a5987c621b41b580430dbe29626a8c3e70022004c1b6836b10da149c36f80fd094134b630b8c089a530c545424d178dda17dc38a4d1188e21ab42b64ce98a9e33a267cc4e51b2909663a6880f0701095612c82550b1516fe2df8cf88cb319642ae859c99df149c39c4ce58cba1b7439c817d0e75251e5328a5310c20b4a06ac0d5128d32ce1c983df04d531b622484ad0901318637685fb0e292d863a38b60933316a46cd40d581aa260a467c1d303a2) (ReplayFast.packedGroup 6 0x20ec06087b50315117e2db86cb037a0dfc6fc42d780720b5c4478681085620e441b87b30ee21d5469c87ed00ae111407a877885af00e452b87ef06b6385c2b6845f0f6610ac340888511121df43a6876f00ae041c167c2d70d4a0b3a3bec2ab01821df402b81590ee21ec40c547b3807220e441b87710eaa34e402b80f5059d013e2af824704260c3c15a804f0382090e12481b104ce0a82027c007061e003444f8213048e070c7078399040a226c15a808b01120d1460288f505ca1ba41f4840b0806046c19180970abe066412180b5016206c40a981cf009d0f5602a84a506ea07f43e48a5315de34421d7c055094a07f45db8114809f034c2fe82910e9616dc3658137009e1f9c3f587ed14ca1fa45298aef114a1d8c3df8803116e1c4c0fe8c95191a1a0433c835b00720ebc1ea8c710da619243988c7f0a3212fc66c85411b12128c64389bc87ab034c4ec8a1909c224840c18643055611143bc43af8072041c0ac818b0f621ecc3b8877f00ae19241d783ad1a222862027c5fd05221d2c2db86cb0b120f544de8a1913de1b4c46682d70c92244c4588a55141a26fc625804f13bd0f5670b82910b6e0f5435186d31a4d0f5670b85fd05221d2c2db86cb05a20b5c358803b1a4e23344588cff083219241b083d50efe15b4428885b155633da693c921144a312c4f6837500aa12944e787d103f933fe01d82910e96233420c864911623624104878309c234e46988d99192922c60ac816706b622c45f3489b8abe0814707830f001a001c44f8213048e070c15a800f139223ac50881c10492093c0d882790be20e6444d81cf04ce28cc04782a1012e02d405880b919fe37f451b8d67180a23d417286d30d7e0fa408d80fd1a560b4416b86b11a4d34ae375874b0d9a1f9c53287e9114a200c45b871306b61cbc2708c7f1b11349e48c86d30dd628cc3a58a1111d6272407b8a1d189637ec4f28a27119a01545d98d8903fa146427084cb0f9d33fe15a8213061e1c1c17681c1001a001c44f800f17022f3c5b684551a1a289a621c4bb0b8e0f22615c1c103612ba65ff85128ff31d2c3a289b6840b091c109800d000e227c18782051a56384a102c30f0426091c102832383820922102c007061e003444f8213048e070c7078e150732381c2f8824312c226d451a8a1704260c3c1118007026e247c1918c2b040a1fe4058805a840b26d419182b515d228ec2a681d5040930ae18f832b16563012574c55f0b8e06c413382a1016202e461583c88ff31b545118a3b09660e842e38ae8840b0ad436789b5064633fc51f85b704f207f40248e19037a0b640cc87f90fce1fac57787bd0ada0dc46938a3b1886191452182051459349e2af81b104ce0a8405c8e1a8ff301440248a3f0b6e26d413c89d5140a23dc69382d105ae0aac52a810702161d541298a230ff20a8418380b906a6200c52b8867139e35bc1b88c4b147533fe13c8a3f0b6e38640de83a913aa23dc3e38a6510ce387451d854d03aa1b545c3858d1a7233fa70ec7c915de1f1c5328a3f0b6e157c0d881cf04ce0a8405880b91c2e15b41b88e1b9896288a70ccb1d1476157c0d881cf03ee1f1c3e48a6515de15bc70bc6af0d420b4270ac30f0426091c7094c4b8966312a695ce071a55384e0e0824e9c2320dc2154e0f856a3812123c00d000e227c1878079048e23d2706c1591be1380e4ad895f12c626644ae41c38386380c1274b9f838618bc5cf4e0b92b20a445154e098cda37ec2da895a9c07186c701424784260034003889f061e0ad403c807300262cdc2b088b30e1205d41a28d7104ee091c2f74e078c6218740094e05838234a2701c62f0025380613483449bff37fc7008a310b6228ca700c5ad0b6e28e26ffc95b12be16a44ae4dfd856a35c41a24dfb9bf616dc2dd89e49bf728cc2dc89e89bf317f42bb404f837a013c1bc81ff0f921f3c57787c10aee19cc1d84df78df637d6390840b0e4537ce34a869f0e2937c620c8209010e1d444408c950522194a6f7c0ab00f5271e19989c697bf0f7c5ef4b2f8dfe1c9244fc30f025e1c2c44f8b2e9bdb12e45224ce181ba338216dc0d705b537ae28481230e451a4634884030d1937a6013805c9bcf07141624de58c2a1c9a6f1c087110122ce38488b29bc31c2c09782e89807179c6014dd38c2a1c826b3c32b146d1ebe3d7818a8ce32f1c6ad89ea864727ac5168a3f0b760a4402a84a508ae281447b89d5040a290c19586d30e920c8c0c18189030e19c46b381d30f06082440c8de106ee07544f585bb00aa28ec6e98b070fa220941cf83b29bc3309469c81150fca0b4a6e9c1b3002e06f459f8a349acf1b4c0fe87c70f9229945558a5305a21a7435586b116921cbc32084f08ce3035c06e81010ce10c8e2dd829100aa12941ad8875100e07540e981d10ef6207c08c811701ba0d1c52a8815084e0c8a21ccbc71acd08164da86d7087227ac51184a51a36149c25886110b4e258451f80550522377c6e985c1146a0dd4616839b0b2e0ecc39c88250e0e1f444cd8b07139608144bf4dd394760e9436a81d5093203c426444398dae12ec21c86e68ce3233c2644205840a26d44b0867119d70a4451f8a078c22288a338c9b50dae0c8448f89eb12c2015437385a7036623e416c8bc51476281c4a0818709d2378c50b880714461dec224852711b6)) (q (ReplayFast.packedGroup 6 0x2bd60488af4966f024459b429981220a625c9c09117252c5e0488b16812b024404a469b81221a6a70ac6d51361384e27e8e0f8c3a14c2706c14b02a6134c09a4e0381222fc4008800907ce1d5a55dc3131575380623f80330901350e23f84811616350a6fec6fd12a5366625289e29ae317044ad4d6f8b8e253a6a7c4ab148934ae35086951a5534c62db856e9a5718042db8c5e9a4f172468d4cff9776356a67bcbbb0ae531fe3a48611147d314e5118a3b142e27ac1d08d2e988f07a408b480d901a20d2352ca2318da285a1e7c6a10d4a0f341e78751041a068233fc67f06b530d60a0824e985b12e469b4c2b8c061c6260dc0e700ee0542609c29106a92f3e30184ed0e312ede46782d4968f09e41284aad87da2b2a4fcc303154127d60ea8c1a86b30d64623441f838a072c226836c883b08fc162409193f2107420f89f50db612c4048849694d31b341ba85fd08d62d1c3894a5d8aa21e224dfc1a903c1024620e8091083e26fa4e3c17f00a519fe6a7867e937f12644ccc45101f923d60e48b809167314c2d248b183aa0b3a016c02d04a1227e15389c690eb03c425047b5893203c416747b38dbe30b23bbc28506020cac3a3875916c21a74534477185162b2a3accb610e2329c45a84447855603d416a43af89be14fa1ccc51109fa004a191c5090e45091e25b8cf2817312ec25883a281630c046c28a71160501c62e38c12809f0ad40068007061e227c10982470386383c10280b907d20b5c079855f009e25244a588c512b625540e08249049e06c45c082790be20e6420586290806073c069895f0486240404b80b1016a01c44b186d3065634ac70b82d10d62255c625894f1c120dd42528aac80e30ad400787070ee22f3a027c0b901e60c8c70a84030c52001c187800d113e084c12381c31c1e0e642f882b50abe070412481b104862e0413c81cf0162034c02789a91366241c2db83d51346310c4d6404f83822e0406982b5061e084c123824901e6157c05c83231c2a18a412180b10362073c13c8403000e003444f81c31c1e0e642f8804f142a24740388dfb07aa27a2038cc431455013e12380b901e60c8c70a830f0426070412482b50abe18a41218b8101a602c404b81b1039e09e42018007001a227c0e18e0f07320fa41118199026e16dc027831f06560c9c1948c050e0e24844ec88fb14122864104877700e2111c52a83af13da310c5174447837a32541bf804b0eb21f3a191c0f3061e0034003889f0426091c0e1889b135d0b5e36686cb1421076e3fc8a410e8e26ca0c5c17f06b503ce006818b061e091c003889f0426070c10280b901e6076c57a82d70c52384a16bc30f03b609e418f82131c060b5c0d3824f081630d20edc2130492069c16b418b81e60814187800d000e227c1098247038630141728707025625244b1832b064609e414c8e0281e7084c18782b503161ec40798c050d7a30aa0c5c30f0426091c19140f3801a03cc05c830f0426091c7098af5081618a40478e011456343451040f381720fa4102830f001a001c44f8213048e070c15a8199026e19b40e08249049e09e404785f108161ec40d886bd17020b9c17680d3027a380459b811b012e152c07989ad1a1a26aa079c31f0cda37fc3a5818b0d9603cc2b7886510be295c3e8888906b607dc0ed8b1d1235076e6ad818304c5062e5138d0d143903ce0798a291a1a287a079c1bd063e1534365874b03aa03cc4018805100e20245328aef114a2f1c3df8b87059e15b40fe8c8d0d020aac01d83ad10e903ce36a81d5133215343a5835b01e61f9c43487c9170e0b3c23a858d03b60aac01d81590c7e0d8c6f840f38e960d6c0ea854d0d962bbc2b6836101e629944338b87059e11d40ed82ab0076056420c8a5c81e715343658aef0ada0d84452874b06aa0d6c36a81d513321f1c44281fd191a19e43408039075a18fc32387b30fda1fbc3da887501e6062c38884ef088e1ee2079c0390e2634c435487730f061de4079805690eb0d84365874b04b21d6c0c58d308f6b0d84365874b0d560aac389818b04b11ece0ea8b87059e0aac70647b184ce078a05cc30f0426091c05c8e128efb2b4c5bc40b9856a084c0068007113e004c2b081c103620c3c47a824704922bd46b888b3025602e43848e0f1bfa078c0e082b5001e2e045e78b6d08aa34344d640b9801a001c44f80130c2e02e4187824704260034003889f002622cc09588f50e12158470782b5001e070412481b11ae22e046fe81e315ea2db436e86c908aa343451540b9801a001c44f8013061e091c10988b3025623d438485611c1e0ad405c82d7038209246fe8af5058a1b740078b6d0d921dc622a8d0d12b10b5e0e08213056a0b5a05cc00d000e227c009830f042623d42b082b50172070416bc1b11ae2078a05cc00d000e227c0098617061e23d418f804f801a013c15a8213061e1c1c1738b37048e226c003889f038608142af81c1049202e405880b503620bb41a08e0f0732003c5e78b8108aa2db46258d0d13c6283c0e782910b6e1b2c1ba80d3001e2f3c22084551a1a245c02a84a503fa11c43b387ce8317139c2fe82910e9616dc0c5885b10ca217c53287d1111207f464a86810f6610aa0c5c4e109ce17f4148874b0b6e1b2c22f82d710ea07f43e38bc714ca222416786810cf200ec0ac842b0c86) (ReplayFast.packedGroup 6 0x3bc64e289f7117622d43f787d11ddf2c1c4f18eaf144e16dc6708eed83ee07fc65b81d30b4532d634b86ab0d521bdc379830707e61fec41e877f14ca32d2569c0dd01ae043408088cf059e2b4c0fa4af78e92065c51488e7138a27dc1ad8803100a201c5328aab15de1dec5e38b0713c63abc51386cf0b6e33840fb81ff18e6074c0e8805115ee0d1c65b80d704121abc5a487550a3634c42b983f510553bae4e089b9169a2732773c0e11dcd3ba649580e101ce0d7a773c0e700293b964918945009e038407388329dc7294c547410383a607d408182ce9dc334e465b4d4d803235d2547c697151d1ff66a6883c8de71bdc37986f5060e1ff44184edf850a272a76ec6250e4d3b6e31888c29db318ac3924ed78ee620ea76ac0f50eb52c9e3808b268ee331843b84ed38e8e24e462c8eab89d63aaa768c04b02313b3e4088380824f110c22281268fc71c8c6fa87e286271c0418947e397e2145214bc7e3052d3b362ac8580995f1444318872489e31aa437984f0871b17342c38581071a32ba753c6bf0e161c24753441f8712107c5b24e8987122be420fc41f0905376606981b31701374e0ea8dd88efb1df45c34c118c1235fa189c3130e4630446fa8e889823374c51540f9982203e220bc419082e1cca765c6cb0e8e0a442fe87588e57338c414419786561cac0cb4ec98296053403c823d1142144a249ca6517ba124c1628499038e07041b544939556299407884930e693b1e3e8864e8d332d0c5c345718ae21a642bb4d5d9aba1cc2762c8a30e2d05d6173817505d93b0e203863697b729946038bdb11612a9e2af82b5154d3ade5328aab05a635745f34b05960a0e8475b4ec19a3a32444cd496592fe0bdc4b24d958b82155c36c878f0cd218646244aa9836636520bac17502651cae3958aa90d562e1a554c6450b6205a43958aa908e93afe37b889f15361cc2395c7e9116e1fac3de81d50b621cac0b44b778db62d1444f80f1039e126424d83a50d862dda000c0bf000131e62db81bb0c0232e463c85769d7b0e8c74d41978656191439988bb11721fbc3de81969d770adc0968dcf002130660ea8c189d73075444f4cf599ea0b4258dc1c116352f7635d8bdc9d3f06f474f487f9556299443f4bdd854a1b1c5ee82d290ff0e8443f8eb781e21cd2459c1c705891cd637082cf05a6073c3558b490e5e146431e88b2877f21fc58287350d8e0efa2e5c3a10dc2170c2ab8c3f0f1e172a285c4f90a153ad60dd875314e63ab2759ca2b1d6317245b94eaf8b86155c5864ead850a0bfc1aa4eab8d9a0c0c53a8b5a96ab2d542ce4ea9807600f41674ea79c721212751c03107293a6e36c85c11d4536263758ccf1b1134761428d848f1f16842cd81a31a391e361578aa68c9f219c532832b03aa2e1c60388b108ea0aa415581670c9e03e43c6878f1d361d42752c61d002200244004ea38aae347c2d0800703462cfa750c62d1cc93a7e1bf85729d3b04b462d86bf01a1301e5328aab180d3a6e3bf828f192939f62288e7c9d33348c01a84829a9f25ac6a74e9780120e4a692ca230dd6288c4ab8a1f143a25d42a68d249d2b287c5108e93852230ca748c4d908a93a3e184897e877f0efc1744d218a9a16b46904d6d9ada0eca395c6a70e56162a746ca2b1c1630ca745c31b15da189c37e86ff0e4e144471e4e8989fa38f2732c7011cc93a1e1aa8357051e1eba04fc09f0f5d3a16005812d17de02522e5c61f0b961602741ca2310da0c040e389749d03000c43647cd8f9a15da5cdc5c11735334e52b83548f47334c3d1450f81d6143a73fc0e501da1d5a73ec12d01a139ee01985829cd700240098e6a9cf31c0c38280129cef00cc2c24bf38e062fca73ac70718b539ce3938631122139c63698a429cdf1ce4245859a9cdb1c14296873880430fdc010806e9cd7004443c4283864e0a0c1aa4e698b9233ca733c0090022004c4294e6586221c826a8c0091aa1398e4bb861d1c79398637d873a9cbf235c71c4bb98da62ee272ec6d3136d396e3698a249cb31b4c4904e578fe22d2a709c7231bea1c844a18e131301395637d87389c8b13cc7224e538cc215742d24e518016000c42c4e4f9afa120a726ce390e06235a1dcc48107721212285c50b1c79392e3828e390b0539260a6815102da02ac0ca4e4788a21b22722c4ff09523714004801106d62a42721c0131c83004400a44af895e151a71fc0090022004c4364e3d80220024009888c9c7706cc0fd4e3987220e3c71bc3e71c6b004400983689c67142c3158b089c63156c3644cef8cba33ba717c013100138b636a895c9c57010c023849c8a2f145c04a47958d3e1a543a5879495731d8455c4e29941e142449a4e2793d62bb44b64e2582ca045a711c74b1455388636a8a289c3f068c0f04e1d84f20d4a70dc65d0b39096e12d8aca966b2cd40fe4e199c32253c2d5895c9c3316e42d689e688f711ec2c3857f034e1b142ac801107ce00243ab4e178896254a0bdc44902f612726a7c4870af61c7a332c665092d0e662248d4e812302441cc404f8122013a079c09101e5226e048889a975b02445d64e078122381a6e2c0911b89070e04881c2840b02441024b6981222da26a8c0911aa12dce0488b7299030244640400981220022008c091002107ae04881ea91c3024447048f1812223c2009c0910025))) (q (q (ReplayFast.packedGroup 6 0x3ec06a82f709e23b04401880514ca1fc44528b5b0e2a139c27084c3854e130a278c72908ae098c51680fb01aa0bdc48b832b1da604dc37587470d9a271447389f712ee144c66882a7047a2d6c38a84e709c213c417b8747138a239c4fb8355190a338c66b8e0b159617dc51385c9109d08f6451823d14ca074444f451392ee1ca422b8263145a03ec06a82f7122e0cac76981370dd61d1c36689c511ce27dc0cc81c1054e08f4170cb5b0e2a139c27082e109e3200c53287f109871e8c5a242e18be20bdc3a389c511ce27dc1aa8c8519c6335c13c8e0b1596092c2fb81af14f2289a11ec2a705ee1bac3a388a3115e29943f88aab14ae2d145cb833116960b7c5f3872f19ae02fc2ee84c505c103ee39489170656115c1318a2d1da604dc37587470d9a27144fb82af01f60a1468e83010162200c4028a2714ca2aac452872f16b6318438a84e709c220842f8860510f628ac2e4810319a20b140e5888d079222c416781d30ca1040e0e28b4081f71ca422b82af122e0cac1318a2d1da604dc3a386cd11d225dc0278cd1058a071c446812d1d9205fc1e480fb0802137c081823c880304b47248dbf01a201e435f84531d7503ee394891706563b4c1578137009e334416281c7111a0f240bf812d0e8e128c07d423d847a37221e4c0f11cfa286a11ec11317fe251c3c8410388ae23a43948263122e0cac5168ed312ee04dc0278cd1055e0b140e3888d025a3b240bf87470206128c08280fb9436129473e80fb13c613c472481951006022c05780b706b60d147058bf10792101447841038e52245c06e832b08ae098c5168ed312ee013c157813719a20b140e3888d017a23d451386eb0e8e1b344e288e7047a10041ad8803100a201c5328aab114a2f1c5f3872f0e26040c5bc85f70bfa181c328882910fa21ec26187551a7215443db440192ee013c446812d017a0b645168917138a239c47489f704f209fc1478401114a1c4c2fb851302aa0d14045826f032a1ff40a6451391ce27dc10487850fa60832200c7e717fe3b8407b8208847b1ca448b80dd0656115c1318a2d1da6013c157813719a20b140e3888d025a23d451386eb0e8e1b344e288e711d227dc74e8c5b05ca03c4724870b047a0844289814b080a10040b680ff012a025c0578be906b6200c402880714ca2aac4528bc71dc222c43978713020621ec2fb85fd0ca12fa67058bff14a62bbc1e489e30b722fa21e4c4b30b9e0f225ffc7e70f26311c1674785938a239c4fb8209119e25347708d390aa21e143f54bfb8bee15ba57bcc550f252ba630e82508123052427e80911c0e085412747338e66250253bc6230b92161c5cc825100620e4a4ebc93b12f2013c6d6449388a2124a427cb830d8a29f21b7c04f11ea29f407380e106dd208e06e8ed08ffb2284574473381ce222a189c04f1925098e48b826306560c4a34bc12103ba147441187c48b970804117431392b2036c0c385cb12ee0bfc1428353100e1dec5d189e306261d2434b4313830e036c403877b1746201452988031556299447389c513ee0c4c64c80d91b923b8465b80f7109e1a746448b488b97256406d8187026e0c5c39a87330e9228ac7598aed144e1c044c982f5054e172c3be89d68e6b09e47058aed0c4e1c0437f86fd0e4e14545ff840d17f609c453b473386b6201c3bd8ba313c60c4c57b8697945634cc50d43138d2e286a131c32b12b224e418c8917196a0a14131874914560c4c7598993144e0bcc153877d1452171456b85cb0312060c399805513c60f6450d47338946239c4e289f7143612cc4f185b913961f1c76c8a65172e08222e5c4a306a6201c50d877b178e12cc62b8eee84c72564142893904c6128c50d84a513c61a5c1ad8a930212043c06a84f106261f1c0cb81ff145216dc2e58a268d2f278c2518803100e2f1c27880f1021607d40e781d50ba72d3451444f1955629944588a2919fa1cd2131c959050a24e418c88e7138a27dc3878eaf02fe06240c18ad304c6264c02986f705e62a4c15384df09fa144440188051c7a29943f88aab14a6174c5cb8c4105be1cc42368783098a0df4418426393ee27144ac828512720c64757818903062b4c3878313032e28a413181d30c9213c445d87ef0fa20b3c08381f489e31cbc39986970d561ff427842638626256447389c513ee1d941048d79144e1b3c2db86011db22c1c65581f719763b8422287e70fd6294c3df83f304c53b663e387c914ca33847704d798db21c0418c85570f1a3b6450d85c10b96113c6bc8e3c9db3144476c4eaf938a27dc1ad8803100e2994555877b178e3bbc028804b196e310475786ab01aa1cbc32483129ddf045c0ff81f501e2073c0ea8a1b14522d344f18b070b723acc5134eaf900e2f1c4018aab14ca27144fb8cb718820aa406a8a55062622c450d8b071452278c67e84b30e6937266e4835a996b256449c89771d1628ac7058749032e28a465a84a3143612944f18cfd1d5e289c2db8eef06b6042408781ff0f8e299455587349ddf128c401880714ca2aac5e38735021607fa65ac959127225dc7458a2b0e920c640cb8a291c1627144fb8af702fe06240c18ad31de232d41aa8803100a201c5328bc71ddd32d649c89771d1628ac4ac88e7138a27dc3878cb50e5e19243bf87fb060e0b6402984fd0a2238f437e861d0e41) (ReplayFast.packedGroup 6 0x6244b48ccf0e2613846658ce71136072447a8c7701ce0daa4b4c8af115222ac3e888410f7e07f462b868091931bac466864910062014403880914ca2aac4528bc70f7e2f9c66781fd0d0200e45e88167059d0d7e37581bf01f6117c2fe835e88bf0abc49d8979009e36ec5c081c71592214a1afc6eb037e0a4436685b7119a190432488c912d2333c38984df09c2117c1ad817f03060624673835f1b1200ec01c803d09910d7e0278ee9170205340e3812d06bd117e2db86cd100620145328aef06c23aa414885b70d9a1bac466864912d21c4c2708ccf0c82117c41549698b6e0a4445788a91156295c3e8884110be1efc1ad86810306315c0fe803d18f60d861b083670ad923262db82910d9a25a44648c7b199e1c4c270882b1062117c1ad818303121e0a22fc5b70d9a200c4028a6515de117c64d875501ea0aac1694c7b914622bc5328a570fa20d6c655818303123b8410444c38dd606fc14886cd06aa200c402880714ca1fc455588a5178e1cbc4278ccf0bea2d4438b863d0cde17c42fe84e1155227244bc882b098624ec4e488eb009e36ec5c081b3038e07dc0ff885303a2012c05e875498c702e45cd4c578072043c0868c8b17a1315648086cd01e62c4407d832b1819306e0968be902992aa636c8aa8981b3034178830105ee0c0c48188ff01aa0abc0278c931702071c5648878981b0a4437586d906aa200c4028807155622945e3872f16a218f42f885fd0cde2464554c5c10aae325c62440f3962203cc4b08a3f032e28ea301c05503f903ce58880f312ba257c4a8894b118a1bac3668901065605a45a088bb116a248c52b8aef114a213c4a283150c060bdc06a82af1dca2e0c5c088d31552256a301c6eb199e0cac3668b7105060d5c38b85f5052a060c60640f39622180c51c89d1140223cc07d891d06562d0449f851d05e20c0417b897d01aa0abc0798bff9dce2e040e380151593002c5ff451d83aa0cac37586cd1592338c1ab8cd703061e0c40c8857183614744518b510e2e139c56585d50bae1cbc45d88b90fde1ef423a8591188f16cc1ce451d8a3a301a60dc6cd09c2110c38b88a314ca22c4084810110b92b2637586cd100620145328aab180e2294458872f0e2e03dc32584e709c22b22301cb110c052f46028805517a12a7e3968a9f1919180e37580fb032e246c0df893d0c060bc418082f712f603541578c0181e6394467d8b81038e21645ffc12d17d236fc0a68bf180f201cc58b870b169d2fa627b8507169f3aec38480108c070cac4e689ff05221bac3668ecb16e21d645188803100a180c3028a650fe222944bd871709c22d3c261c4c301a92d3e49e80f319f623d20aecce306ae0574743464f9006201c5e3864e8f331e640894b41830e3aaa538cd0f171e2a820dfc303154201365388832804b019c0df804d004a318a1acc749064a0bd41ac4b118e8e1d2451f422786ea15343f98aef044e0b72574c5050e3d089e52382270ae52a2e2208c00928f36a430488a910be291a43ec28d16dd1f366d4860903761f32427c3011b6120ce366830315151ff627388208f0b192c415473589c21c5a2e9c30b1245131e2a685ad18bd04a626384450251144e1868e8e89e325140e381c1106503ee07d895885c30dd45134263839e227a01bc407006d03ee48b832b01f6098c4bb828505e20b84516830d0632035449c8c5906a6200c4038a650ef6343c4f18b45113e225c07881cf0ba6286a170c917065603ec1318977050a1b343a38ed31b0a02c41858803100a289c06a8a65114a36bc2f882bf05c10efe0c4820885c3312475c8a2884c70c5c18a8ed3145903ee07d82630376289c17087470e923acc51642e181f6098c0dd8a27036a06e439481b306560b845168eb31d62065c51486d9189217042ab86190c5638f41df80d50dee2a4c401849194ca2aac44f8c7b0e5d0efe37f82af0f1a2d3c26c859d1b560bb413989be85c30a141958917138a239c4fb86cd060236143ac8803100a17c42fd860d14ca2aac4528c4917ce2d6c51484bf1162099676a883084c7115c07d81b30656245c4bb8263145a09943a48a2b1d16189c576893918b21cd473287270dfe035428a82a705ea10341a9824f1006080472b426584c628b44bb845701f606cc195891704ca2c445c082c501aa1b1435d86c105661bdc1df8aed195e22345158e0b00ee065c51482e102fe0d6c4018a651556227c398872f039e286c28c863d0b3a1b945ee42e1945a014c70684fd011e2ba471e426584ca034c1318a2d12ee115c07d81b30656245c06a83bf026e3a2c6688a2b1c16065c514809100a605fc1ad8803100e29943bd8b45113e2e8c07881cf05c2286a1dfc2a708ae24e462c87351782299c4018807143628a4532877b168a227c68780f1039e0b865a689e284cb098c51689770e022bb45158e0b032e28a41328137040a3342132c6d90e520cac48b893918b20d6c40188070ef6343c50d89e319fa12cc43f83bf092235f2131c97701f606cc195891711ce23a44fb86cd0e8e1bac769813718ee098c668888d170201dc06a82f7047a2d6c38a84df0be2306c0a9824f04a209945b44263922e0cac76981370dd61d1c366897701f606cc4e288e713ee013c06a82f7054e08f417040fb8e52115c1958917138a27dc1318a2d0d9a1d1c3758ed3026e)) (q (ReplayFast.packedGroup 6 0x2f203dc01500f6171405ec0fb1a36245203dc01501f601ec045cd8b11260f1a03dc0fb00f60bc418082f70606035422f8e19055e1d1c366891b117a2424487890d120623fc2a68375009e324c16281b30ae6216c763886480f70cac3758747123622f4484890f123216b4327835506ae338c147807b106605743d78be702b222ec3f788b080f7228c76388ae8067060c6584015884a00540798b1101f61ca422b832b05f20bc405e8a3500f6200c4038a6515562f1c083808b0066035437b8b890e5e1cc475e863d0a32106c5bb408b947e25840d98d5b0115041e22b80fb01e60054212896106561ca417c82f1017a01ec403877b146a343c045c9eb187e288a03dc729146a28fc4b0829116220d6c0bf8187128201ec760805312fe13dc28381c9194e186c624407b928228d401981c90586072c0e2888b025a052c0a6840d00f635dc0458089068a316a019c2af128228d42ab85c112c21b646248583058a101c01980e10ce635dc59f889b0d9230fc31c83e508a902f617c82f1002a2c440798961084a0cac51f82910db2041c1ad8803100e02f45328aab0ef6035437b8b4505e61cc4078897f0a32106c511849b10fe124c4f580d31745041e00a8a3f12c216dc36782f905e22c44212832b052228144ea88f708ae05fc0c38183031204243f387eb0fda1fa45298aef0ec622dc6558107036e081406a80530dee0cd426f8209068e1d4422282ad0ace11ca083c5b7052232ac5ca818903061b3c56981ff03ee041c08781d3119e375c104844505b61de42608bcc821316dc50289d511ee0c1c06a8b97168a310410481091db232aa183c5b705e228144ea88f705b2081428d87c70f922aac57785770bfe180437983070e5e1fec324877e8aef16dc3678d310aee1abc1bf8cb68a3732ac77644c38b6e12941ba8d5b170a1f22102c2af128206cc0dd82c512fe081433942f9802a1ca458880f312c210941958a3f0522115c1aa8807178e207c17c8a350b82155c5118c3f13d62e6c25285bb00aa356c1cd81b31b820eca17cc29106aa201c5e3880315561fc453289d511ee16dc65585db017a035437b82a70662227c5a282df0e62074407a82f8817b176c4a088090f7e0a442db8c71100e2f1c65588031556299450289d511ee0abc18584c30bfe18044bf82050ce60b140d981c703ee07fc44581d100a202f465b88cf0eaa2d2428d882a8ce7250407087328cd30a441aa8807178e16dc655881f10062994252805506ea0edc339842715b632da261c941100e2f1c14885b719561b3c40487bf100a2bbc50289d50db219e4340863d098625fc102865113d6171c63781b3170231dc39946518b6e1b3c4028aef100629941ba84270ada190e3578cb689871b3c36c81bb09862ff461c45db90121efc14885b718e2201c5e38cab0ef6200c5328a0513aa23dc07d8d0f13d612ec2ed85ff0c861aac37a82d305a220ac07a81d10ea9190e4018aab0e62146443f8a228bb716dc40487bf10062aac53286790c7a288c58286c300e1130e2db88090f7e201c5e3880515de0a440dd887d0c0218f46374425802a247a19bcc49187a1672098c2a70dee0a441aa8803100a202453287f115562bbc3df8c71113e2e5c5a282dd05be1cbc39881d1066e131405f81310bfe18043ae4131976a1a040de8427084a190a00ac0f3162204c44af891d01f600541f1c30105ee0c0c4be80d5047b098c49f401593a21bac366858901f60cac5a0893f07c6170411e85f118922c4c08181c90586072c15f897d002a347430685fb100620140df88a501aa1c5c09684df02a205342048dee847b24fc1958a0111e61bac38a8759050a25f411e826301a90f8e1958b41127e274450088f30dd61b3407d8a3303ba2f8430385f712fa098c06a823d037e1c5c40184e119c6335c6428cda84c70abc185804f17fd077619586eb0d9a1c546bf8759114622a40c1818904fe2994555885f0f060824770872f11060dfc0de86510bb615d20dfc2a70dd629943f88aab172e0b7c3978be7098a20a2098c0f31622315409880fb06562d0449181bf05e20c0417b894501aa0abc772835f159213c20dfc32b16821b342c481bf03ba17c43028c49039225120eec5570b821bac36c87150eb2228c1468a651556251439781c90c7a0d7c2ce826301a906fe5a08951118a1bac36688d312b61c5445188af115229943f88aab14ae217c397835506ae192433a828d052a060c04387c5037e0d7c06a889f054e0b740cf81dc86bf25147728b80837f06cc278856f0aee02f42a8837f134104c637586cd01e62c441488131082610643968a9f116a22e42d385b7114a1efc4fd884f0cfa155c4b785f114f504c65888c550dd606fc14880f30e520cac26182f106020bdc06a835f0b82155c15783e30be215fc62481030366072401a82c3105e2494098812d0cd20d6c0bf814b029a1034465807b0e12022c0448b288cd31bac0df880718ae2f1c6ad43e388ae1ca42ab85c10dd606fc36c88c912d2072447a8c490b0618bc30d8033072619a461f804707c525a62dd872912d1315e2ab85c10dd61ca422b880315561cbc31e804512d2072447a8c490b0618bc30d8033072630fc1f1c9371c7e013c63b83e292d325b461f89749193155c2b286eb037e0a4436688cd0c7a1904324859b0b3a073c464835b0306) (ReplayFast.packedGroup 6 0xf1c4928aed06c213021e3c5b9078d10962dc8319109a0f1e135893d15ae12c449b41cd86320c5c49d8979030e343c1428b90822b1c0418682af02622bb439187211bea13d430a80110012004c0e680ef0589014e07d801500a6045417883c701aa0bd4179892f12da1424191836103d61c9c24686ff1c0e004440043c785e21c0409887230e4237d449784f505fe25b47038ea4822b27a4148874913ca23644dc8dfb007e03ec00a832b16e2200c4028807101229943f88aab0f4e2f1c3df8cab022a035437b82a70662227c5a2873105be074407a84c51899045614888d913722774380830d02621c8c390892f09be17c40c380db0d0204ec04e83f11dc23842029cdfb007e03ec00a80531466045417883c701aa0bd4179893b12f214241918361091a1bfc73343c785e21c0409887230e4237d449d84f505fe399c30e8978822b0a443a4832b01f629c45b8893b1006142418c8b270646299455580d50d7e1ba45a2873101e214645d98a1c80a703ec00a8375078e0bc4029842501aa0bd4179893f12fa1424191836103d6123437f8e4280a70bc41ba86cf0656015425280fb002a1c3c22b87490522341c08a80d50dee0bd428d850900a61c9c0bf85f106b62ff45f58803037a109c5328c7d1881146e17880a306c213040eec72303ba1c82260c6fd0dfe24ca1b0c5050e9d045625280550522341c1ba86cf0e020abc391872109be17c45fe8beb036606f40db8427058a034c1ea846d03a6211c421876b14b604541b08a54878f0dd4367805501f60f1c21280d503ca24fc284831906461c9c37e84938dfe17c44e1828503762ef44e541e58656061c06d8d0f0f221e4c3bd8a6514a62bbc403889f181e07941a94425894a1c0418681310e4624fc26f80db15ee343a206cd0f171e31a21e3c37506560154252874905220d546838805100e338440f83b707660d8c3348650868b0a140dd88bf0efa17c41538721061a035216dc7210e4637d430a84f51ccd00fe01f80fb002a1ca422b82db060f172430f8d2717263af4659858085b703ec00a803f05b6240c48689190d9e16e41ba826b123630bc56b42db862e189c57687270a0a2442135c54d050a06ec67b8b78840b318c56c41dd8c3a13d4499403f81f6115c01f815d032d06fe39087231bea186427a893305fe232a0cbc91d021e246a0aecebd09622b6201fc03f002904c62848b26821f1d240cb403f9bf603ec48e88bd1212243c48689190e920cac01f890502620bc417a82f311fe240c2848e73064500fe380830d0e421c8c6fa832309ea23fc7358eb50c3a240a00ac015007e03ce20d8a0681a309e4346407b87be09aa01fc01501f600fc04580f306020bdc18180d512460abc087835f1dca01ec26a852509e2148409780ff01a103ce07d80f31a36255a087c92306be01ec27884f708a62372079c74701f61bac480894f06562d0449184a512a2252c36685a70b8a17244ae83a512b60dd42a689471a02251418a86e30dca255c5b1807b01aa0a9c07986c70882273c54488910fde1fdc42d84e7168a1e8c52340f3892e127428c80f117ce2a6c5a2407b9246251418a835f1dca0574278403f802a01ec01f85c50db203ec33684571b16346c37383a31d7a128c07982f106020bdc18180d508be24dc4f0832b05ee0354157830105e21d1c36680550b720dd44f988e3138225d40278d1f0a96043c07a81dd139e1fbc3e881bf05520b240fd8d3d03f906fe37586cd0d660b443b381bf09c211aa0eec5890dd61b343588443037e0b443f387eb0fd22bbc3b188b70ada07f439786070bee33c20dfc6eb0d9a073c0e8859f0c7a1cbc45a8aef19c215b43ad8da4821f0abc08482cf05a6074c0e886b10556273c68c876b01ba045c3aa803282131f9c3f68aef172a15cc6ec811481e7115c75e8a1d01e616e44f040f3865627842c4874706ea340402a86eb13e6238c4e081dd0c0e17dc4158817073e0ecc40d88251556295c395872e807f03ec00a808b00f6005401f80fb0b92346c079830105ee0c0c06a8107926e25d40e4836f1a2631dc74040f381f6172468d8106807f01ec00a874701f619b41958b41021e346c2d3803f13f623ac4e48a310a3a0bc418082f708be035201fc6db01f612c41d2874716821bac366803f05e20c0417b80d5055e056407989dd13722364497896d009e04241ce8815102e06fc10282db08a2200407382f9838e2e0216dc1d51afa2f6c5c087c71c7508160ea854d0096014469c8ee10fce1fac57787ad0f7a15cc0db8364837f153437586cd06fe0dec69c8b870fce1fac3d687bd08861e1460c41099b66308428c886f09321fbc07888b081e715343a384a500aa0dd41028363082a363c45d89cf15162f9a01fc74702121d1c5a086cd01f612941ba87cd1a0200fc47789ff139a24f44bd81dd062a181c2fb815901aa06fc079403f86ea01542528747040a00fc1b184150a3908166b68c2082bb2fa46df8079169d043e50e8e19020e0bdc06a82af13c20bc40874159855e24f4600897a821f0dd402a84a50d9a287c4f988e3138215346c7882510ca273c1db8a471d3e15cc221844507de2652084c9e713ba26e446c851c820f1d1c50f89f311c6270428e40f380aa1d1c401881b1146335c6428ce3076e2d6c68b8aac817b061c06d8799106501ee00a807b0b92))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcac48c80b1120612dc37587470e5239644878909117a03ac076877d05860b0447f83031d96247405c808b121a16e432088030c9e2aac48d872f0db217142af8c648c831d1c195835716c205fc13c8d411a5a0e547358dc516bd015e14282f50e9216dc5b883ad00ad0fb630384bf15950eb630081bb100a201c4048aef178e1efc2b881ff075a1a02058c2850161059e37586d30e8e2dc44018aab0e5e19045f388090f7e20144528a650c0a07ac38c86810d3a12fc1f6842705a6059c6644785862e2bb201fc6cb0e8e1b4401f477d81da039443c41a7834e39fa3bcc6070ad91dde0c38aa119860d722f6c5ed035e158a2b4c1bb17f9130e06d85b7094a0dd468784c30f2606dc0de8a5315de11c468884430ad11dc60678e908ebb002400987568eb30b1473d8b008e9f22641d947338da60052396c6ab05a51cae1be846c8deb2aac532864903a633d2379c44309951ace10981748d5f0a44669427d84fa1aca334c2890d5d19463698668807300e4328410f8da2043a2bbc6d50aed1ace18087708d5f1b3c63c43cf8fa60f3a34bc5b91bb91a36369887e87ab16e41ea43c9856e0f2233ec6e11cdd19d63a387588ce71b2c5be4421867210820dfcea1037d19ae3a38b408cd30ccc75f465181323532316c36719d118461878e8481631d1c05845ff8da61dda2edc04f14150c6e1878c1a81230c6c048459f8d9e3a7a2bbc5ad1831159e3a38c7e8a4b1b444fa451d8d9637e228dc30f17d1142e1848b1a898b0c3c5a744c18df61c8a212c4b10c2110762ad8b9e881b140428543c78dbe39b21e1c6d71cc10efe36e8bf286cb1b74729433587523822188c2b11c0902e605c892c85b71024751426d84da26fa113c6ad08e507ee0c380db022507ae180828d16fe213a04fc039013d07960e4835e83b31b3427386070e25067e25d817282c70c6419140fb8be2291a051c183077d00fe32285fd0dd62d444518aab06561cba012c7591475005607d872908ae0054012803f01160c1a01fc025007e005407d8457014626ec4ab40a382c603544af872905b60814051895c82c71c041868cc70e4237d427a861912a5028e619828d128a0c5c206402582c600fc4ad80fb002a115c051808b022a253c06a819f1246079456b892d12ba38644ab86db16c6076417a80251289076618b8aed06c237f2012c54d054e036c0c383250dee0dd43678025044e20143f383530662227c5a2828b04fa076407a89a083cb00fc07d84b112ad067e2848319197e0c8a051c03f01f6005405180d5033e0bc417a82f312462514284832306c2123465e419f81f6005401f80a301aa0c9437b895f0e92058c22b82a703ca2f044018a650fe22aac198889f16960b7c60e83350e62067c34b41e58e921c3c49187c30a12271a051c7010262028c18687210e4637d427a805282c700fc48040a38e020c4473283610c3a1c8c27a8952807f03ec00a803f097605cc0458163174e26ec5d485cd0d6e2c340f282f1037e0c8c05141e583ca0c3474a80d483cb1c8c3908df509ea18645018013002200244c3885882c7005407d803f097605cc212808b1bfe115c20e80d50dee0c940b182f105ea0bcc28d850906461c9c37e86ff0be2270c3a482911b3625ec1b081eb1c0e004442c4163864a1bdc07d84bb02e60ea40f286cf02c60f1c18b84c111e628e42a682a703aa2e1c3f387eb15de1eb43b187bd1d3e11041b28c21144206dc64d839b0db612742b981fb0be2125c1b880490e4e14dc1e144c1864a1bdc3a482911d260d5447789cd1006201c40482a714ca1fc45e387bf08422d2c16f889f168a32ac638819f000107965188e931465058e142832501f61b3c0b18a390926079428483190e4e17c445f4493830e225a0b1c1bb050a0c9437b87491d2618045498a9f11de23344018805100e202432487f115562b8c5778bc70f7e1cc411a8c5f03fe1a041f886af17a2058c16f441d8e0204c418687230e4237d427a82af00a61874008800902ea03bc20e442581f600fc25d81730116065a1e3c97d1d2625ea02bc1bb050a0c943a485b70c022a4c402880710122b8c5e387bf00ca08d40ff868100ce0fc402b8ed70855014e31b85e7055e0bb40ba8005001e03146e3403f807e03ec00a8053039b1ca422b82db060e08140e689e7130e27a216dc2f1081a06fc06a80a305e614241918c6b0e4e1bfc31588ca837f0bc43808131037d073622b8729040a0b6c1e380d5081a07340f28509064631ac39386ff0c56280c008800900260a446198858881b18b40e4836115c22e4c2c286fd0dfe3a5a1e3c70102621c843918df50c3213d450189330e9229c216dc319061a0c5c06a81cd03cb24fc749893c839b0c940c38d0f081a1dec3a488070cd625f2029c03f01f6005422b8053039a045406a832503ca0bc4179842483cb115c08a80d505b60794497850906461c9c6f286ff0c4a0f1a0f2c425022a079406a44258e1e389c4b686fd0dfe0d841e3c011001238ba0f2c187112e079216dc319062e24bc4b68187050a0d4c4018a65054e2e1c0f2c9e10126279a0e6c0fb002a19b422b811501aa073417a82f305e2146c28483230e4e379437f89c2839b115c08a80d5064a19b40f281cd05b61bf437f880b1ac2399a0f2c0550cda1b3c2dc837503ca10941e3850906461c9c6f28492878f) (ReplayFast.packedGroup 6 0x2b72022c4b70db217042ab84790dd61d1c23e897d06561b4c1428355100629945558be70e5e146431e859b0b3a01141d181cf08922624167447d8e8e0a44369864088f30abc0e488f50b0611e423e866f0d91009637587470e522ee4012895f12ba1914195872f1176295c5b08357051a061c0f2c1e51289009625b8747004a28e41958a2108921b6c3fb869397b6061c3494025855e0a44012810f13ce25ec02a85bb039223d45b080ed01ca201c42c8bc70426156c59a402585221ca45dc87470c0a043c4f389ff139a00942dd832b16c21a744018807101229945e387bf173a1a042138cb6905b146469747d3866a05543e980d505ee1ccc4aa86f5142a349c50647d38fa620a639989548fa71ca43e68d271cb6005450647cd8e66285437a8301060625cc49a804f194223d237ac2910da61d1c4c3864114251a4e40183568cb3196424040e981d2054a1f6c3711ad1059e314869282ab059c4b0815507da059c21983a50e5239c451a8a2d13d616e402b8055065612b42b3844911f203cc4c28a3f12820a440c3835b1006201c1d68bc712fe356c0fe81b3039e192406a82af170203b4072888b0abe2f5a324caab14ca1bdc6ae8b4487db059c51142c9850a2f220b3c3ed12b6055450e87291ace10cc51386d313ca015c02a8449095a23b43a38985017224ec5198dfb030e0c0c55082911006201c5e486f51d6e1dec5e381b302ce0a9c0fe897901aa0b246cf8b8088bf117c51343ed82aa0fb417b80d50c921f34256844906060c047728e9906bd1f36181830105e2248c772835f09e211340968e9911aa12dc07f8e4902f22382324c3ed05ee0354181830105e2055402b87d3089212b41578649127203ac3e648019c02368a324c433089212b436586eb0e8e02e44c28dfb0fee0cac36988c11256249449885fd052223343248c7b0e26137c6368d691c02039416d839510aa101c0e08213049d1f4e18187d30ff724e417882af150a03ac59c804f038e065c44647d386060c0425b87c5855e25d449b804f1a5226142268e828cb311fc70080e306d10fb60aa805707da1f1432c89588f9b3a645424659886612b422486cb0172234c4c286591afd1f161f689568cb3061c49143ed82aa0fb432c89e71d9627a438889e28cb30fb402b81550b721f1425684490db610cc71583a50fa63b2c3e6832b016228ac2e28939105a25dc0758bad09063a6430b865905b609b412747cd9d9616e436586eb0e8e061c19586d31afe0d5c30385f711ce27144fb87cc8fa712b436d84491c5602e43e98ecb0fef261449f47d38d961bac3a38187092a274450088f306561b4c6bf83570c0e17dc3e6c803100a201c5558eb7114a2f1c39782a9055633e4678883119561d6a3e2ca1b143e1c447658a208e2312dc56b44958d961d1c2fe871115410fb60aa8589074a10cc1f689e0886712b436d817a87db015c02a87470dd616b42c486cb13e627043e28d2511c624dc1f6869701d60c5418881b3115e31dc5c0871510da03542f88077168e2f121f6c9c113e6015436586eb0e8e238c1958b750d2e10cc3e38865115e22ec0c18189180e125468b8717065a0fb23e2c7c5036e06f40c386d10d961d1c471832b0d2e07546bf8357115e181c2fb880319f2299441582d105561d523e2c18700aa1d1c219c32b16ea297c1ab4411886618a420847c38d960c0460841558da6055400a8a0e866b1ccc507415580ae1ca419a80930f8a015c19a801511be27bc4de89df142e28444aa80b900aa1d1c37586cb037a16e419587c315ae284c34b81d5117628345f3832d0db6146424c849701e2110422884c90a1a03f41478d3902aa08223e2c057066a1ca43e280939772024c72d47c580ae0cd400a89df142e255405c874706561f0c02a8ad714262dd43e38a0d14ca301c45885191ab11f0e2588a0c866b0cd439981b31622285c5088955142a1b2c0dd85fd052225cc7658a510606263c49a8b8109df013c65043358da62c4400a89ef137a277c50b8a1112aa285419a86eb0d9617f46ad87c70f922aac57788a518e614745a8871306e60c0c27784bf06562f9a3dec733141900d601a83688c6b140431a46b98522190450f46b58a022e9c35c8dec8cdf1afc384870b0c9f38e423f46418dd60cac2ab85c10db22d84401880714ca2aac5e3872f0c7a16740e782d10d3a19d42f8866f155118d656086b5194909d62808a491a8617c436184490cf20e8c5fa40578e66015a0f1c21b0c6a17bc13a81e28a1b15346ea8b8689f71c6434084df084614fa081c5b7037618047568a730ae1015e48989170206247c48084b70a0213ec1608317061a0c6455e896b1206241447f86b90dce015c6a7891880af0cac1a280571236171448e44fb8e461c9c35f8911080e11fa081c103122d065e200850d09f61312081c9010c82040c3d78197123a349c48a41978e523964336864f0aae065a3d7c2f70602241447a8902820712dc48080eb0efa0b0c47f855b0606193c48e85c914f22b640818903123617c40ea85fe8c9f1d1c19587291cb219b41488b710c9e065c401869d15ba1b642e0879994ca18f45aa4641896e240448c86cb0c82193c48e808b15ae246c48c832b0162240c3a38799089224523ccc9190d96120474c84df17022d74482464f8e8e0cac3948e590cda30340cb46419202)) (q (ReplayFast.packedGroup 6 0x2d4c41588490fae203c0e686f709761b642e382c116460cda0e6c95f00ae31a4403877b100a2bbc4018aab0fe2061c51988f313a21bdc1928001075228e46ff832d0a9a073425380d8839b0e042b981b7041632a20b4c0b10092035437b832500ae00040458b1108ae0ea4394816912fe0c544a08c6910062aac60e8e710e62146462941698dee0c941788169039a0a441aa8805114a1e6c4bc8315127507364918315128905a637b800100ae31a4401880514ca2aac4528c1d0f3628c45a2889f01e2073c5a68a1c8163012406a832505e200040458223063a03ac57f837102d228fc51980b112bd05a6000808b16220a341aa8803100a2bbc4528169146a258430085b7037615c2024c2f10002022c185804904ea24ec4a0893f0d961824146867480930c2417880570002022c0c380490a2625e44be849512890126000808b009228fc3e18a32809300040458b11051a0d7440487bf100a2294577880302d228d44b086010b6e06ec164868110fa15c402484230c8a0dc46218a3a82d32aac000808b09761ca43758be1160637cc6b3816917ce28c428c868d1439069e00084bb05e2073406a808b034e0c5c399897302e628541468c331425069e000808b05e21ccc0d38a17142a1bd44aa41a7839a035419282f10002015c0458b11034e1ccc50b8935142a0b5c18a81eb12e5069e39981a6839b0c340e6820504eb0c2c1848924840b073402b8513061225cc195866a839b07340008733142e022c3e68954839b015c3698015142e284418587c3030e24d20d3ca1712aa284424a8a148263015409840258bce0bb2000c02504ea00040d3873312aa07344ac41a784ea1b6c0008025034e12b45608729039a1cbc10280d50dee265c1d285c10aae2c3423e4205839a112436d878d132e155c1d241cd895a18ec28082c106b21c8a0d3c057004a09d400083350e52349c10281cd007b284c0878a1480030004012827512b212c41d68828800300f400082750e52069c2568ad70cdd069e01e833482630bcc21c403d804a09d468d85a7000212c456b80570e52024c1d680150f32277c08a8a1312e6015406a82851789000602b82750656009409881a701aa37ec19a89e30e5e28ac256850f0522015462c835b100e2f1c0fe803d144e271449c82f50001069e38086db0e520abc19a84ad08921e347158307034e3a62183c4ad0db6112471582af061a1c0416289971cfe2a9c1d2413184ea0cac0128057026203542588733075a28543a48306875b112431d8d450a0211fc1608abe860f1ccc6fd83071422285446f89bd00020bc417a82f3126a38a44b98163091a0d844f84001854e1bdc210829100aa2dc4401880710120eb453287f1178e1efc5a28b4b05be32ac0cd8c7100010c1e39989de826304c4380830d1aca1c8c6fa87210e6613d444e861d00a509d6012805704ea194406a830712ad0d6635f86fd0dfe193a183ca1b0e520d6418384b70c690d661d187290f7a1f4c6ca8a21126e0a440c38359143d19464ab8701061a286c6b281cd0e4637d439084f50c32227213ac32b004a015c35c80d513c2286c3de84b70a021f4c13a874914421c4441686510dfa1bfc4b5895305823b72416c055126e061c17a8a1d087225d2388c317164109d63de87d312ae09d4388893718d2200c50f8a6510ed1f4e25b81630d7e261213acdfb00aa12dc49b8a21021e061c17a8291143e2efc5e1827518a21bf437f831706c238fa3ccc31706c22bb437e89f088730a1421c89ca8e5f1d24515427580aa0a441aa880710122f1c3df81fd039e09d235cc7bd0e020c3435c87210e46185420646b98e020c343de8abb1bea1c8439184f900a61874206466f874a265a328c95912be12dc2808a491a86189430a8e168c97128455284dc885b0abc2164641894a2e8c41180d70eb517fe38c84bf8c1a17ec418444389c2110c42e42c983760b22216c30b150905563b48835085900960128a2d004a1ccc50b84b702aa25845118d27147e043c56c8a3a88f303b46e14025804a1f4c0aa872908f2286c4cb849195b20e9223ec32512b225dc19b8803192111e601287d3082f12b450d43f98e1638e2022c5af0b62253a012c7d302aa015c01280d505ee0c9425b86eb0e8e011423c895f082e257436c85c10aae0cdc4018b6118d20a3449183f9128911e66938956882f0c940b48c3311760a3452b894518d207246418922808b0bdc19284b70dd61d1c02286d90b82155c388847d066e200c68e8c6912fa24fc1fcc1c919050cde369849083cb0a442ab85c10db201542dd81e51ab5011617b84b70e8e1ca41d28bb9008a0cdc51c829116c2200c5328b4501e21ae45df8ab0866f0bdc3a38336808b1ca45dc84b70b92349c56086b714fa011219bc3a503aa19444168e9483cb07f40d981cf066d00963e9815500ae0094180830305e2105c0ac83f903c9105e25b86d90b82155c23c8925130a2b9c22483a30f1d0fe625b810f0f8a112469387f6804b12dc39480250b92349c0498ac10d6e29f44ab804592ea1bac3a3828506562d844018aab17ce1cbc5df832b0e8e0a145b088031556105c5328ea9100e2f1c40288a503aa2e1c32585ff05562d0c1fc84bf13c2270441585b31975009625b8747004a1b642e0855708f201144a2895f051a181419586d316c219d4401869d0f32) (ReplayFast.packedGroup 6 0x7ac1e6835d10062014403886714a61dec64381130232208c5d18307059a0b2c1638a55073a0f8c0cc8d170dda06842aa8dbb0e2a06cc0f885f11892163467d43cd83d61e0c40c831f06561b3413c83cd02261e443c9886714a6321c18383e31a2e1bb438a85f10a1636ec0e48c4919f6075436a83ce879b09e40f5878310320c7c19582d90d9a0b3416582c7060e0f343c8879310ce294c64383cf07c72b2c2738c16879f345c37687150be2175c2ea850b1b7607246248cfb0b22311c2c543cd83d61e0c40c80870faa1b3408c8823174607b4131839d14aa06841068acb09ce1c5c3538a8f0ece1e2a0d0c1991a2e1bb42aa8dbb0e2a07242f885d50bb231240d08cfb10de16421dcc1a70d9a0a441ae8805100e294c452877b03d617d41028c6686bf069c04387d505b21b3418f8015039a228c45788a914ae1dac420885f022604644118c8705960b1c52a831306ba0cd60f681f314ba326c2fb820c839b07ac1dc8334834f32645c78cd680ff0ca403f411783d62d0c3c48a4a80ff005418f80d30656037406b827505b201fc08b84a508ca117423381a7115e22a44568a5710be0d74148831304c6233c1d6808704120d1c0e687d5020a0f8c0db83ce839b034c19580dd01ae233c13a831305b21dfc0438209068e21443d087d5020a0f8c2a8851f024a1a7c26581cc84c727044e88d331371073610486cd068e2b2c0db85f70ae9069e13a82af0d9a07ac38b87190dd21bb41ad8ce71996337466c8b8319922ccc2fe82630116278208bc07f002a0c7c19580dd01ae09d416c835f114622bc45488ad14ae1dac420885f06ba323c3bf808704121e843ea8125022e0f3427388cf1a720d1c1f1876b191e0b340d383ce822f1dac36681cd199a1dac6478209068e037469c80d7119e021c3ea877f10a2034c366831f07c61a7c35086a3059a0c4c28f8117036e132c0f98bfb15950f8e06982d9062615440db81a1041a1bb42fb8462839b323c10482d9067a219c06e80d701a61b3418f84e108d21184189862d07b2041454482cd022e07b40f981cc820b0aa469c894d020a27621ecc08711021ba43768cdd0ca62b2c66c8cdb0aee270467789cc86bf005418f80d304ea0d7c1dcc4e706b61c621afc07f04ea0c7c00a835f075b23ec47387071666238a1afc1eb01a60c7c00a83358626345c164cacb19ba3364082c2c9138101fe06e80d701a609d415786cd063e005403f832b19ae200c4028a65114a07ac19a84a5020a119438b8b430e321a7c37486ed05d20b9c1ad82d5154a09b40e881d51dd6292a1adc60706250cd600a831f01a60cac66b8807178e0a3c0288275055e2c7c196c2cb1b0207d2195c2751246258c73a832589e20d7a189c2af060e2e0c50e8a370592289a183c98112ee25d4164c707166507ae36681ea840b139c61541eb8dde1cd20e6c62d0ae5069e0f68116804b1c240124041808218b42b989950ad905a63848dce82b30abc00580e11b7e2fc418d410f9b7e01e426240b392ca0c0459d405b82fe2e8a02bc91f0f5e0c0c18082f711fe240c18989048083138466f403d93220c2c49b4015802a00f44ac403f8ab639fa01ec0010082005401e8729132e0e84699803f145501261a289768083005450d402789721734013403f821e28a201ec335002b005402480010976022c0b9803f007a20a201fc4bb0a02359435f86fd0dfe00a6700847f070a38da00ac015145a00540008041084a00fc0b44015802a00040208029137607ac00080410e5212cc00a8029132e0e8422485670db6016c02b895880b71ca40008041096600540148997074211242b386db01d60734636405780ae3164195835710062f6c5144029866a0056000804109660124045802905ee0c0418183e301aa005422489851246043c01f8158802b00040458029002a0f8a014c001008200a401fc5c71a3500a602b80010116010401489bb0966159c36d803f0892069c51c87f706561a4a014c7330002022c50a80158da60052013c389078a0f04059805b0052009c69b40418082286a0f5c2f706061fec06a404180021ef425c80410db2171c0f58b650aae0b0c3c78047083d07ae0f587bd1446000425c820484171b0c2af880083d7255c000808b1622288c000808b14420a441958355100a22940818a1c80830004024808b0f7a12e41d3820b03d617341c483c5078201040598e8901da016a105c169040b0bdc18083030f8a03520f5c16903d600fe4ad895d007e257a0b4c169147d07ae51081a7930e3b2c5184015800212ec00a8955021e05cc509403d8e6600f2024c049034e0c3406a8001040a0bc41ec85cf0b8e3a3451441a7800207ac0d384b90712081422482c1090508160248a1a83d7012451687470092286c39480010092069c25c82f10db6265c22482c107420ee40e6c4df0dd625645138a290d960cac5ed8ec4834f012419a416992c2043c51d41038dd61e6a058c8a50f3501260d3800100921db428086b509760bc402b87d3061a0c5c04580d5065602c451c895f127e124c4be40b18e9202c44bd8a3112ba24f408183ed143d02c67498cc3186501260d3800100920afc2e684bb058234da024c0570002022c588845705e2012406a83250dee02c40b48a3f13a2280466a8a3318d21b2c4018805114a345c38a8b5b19f2181c26f88211062))) (q (q (ReplayFast.packedGroup 6 0x1c54374835d100a2b8c40182af063e00541d6802d05d20b9c08d8201046208bc00f8039036a012c0608a4a80730d744028ae3055e0c7c01682e7040208c4117801f075a20243df88070ef60c9c1948039094635d404e86810b4e2b144b14039855e0b9c1008231045e00e40d98a4d0231008e36684e70c1a2aca00dc2af063e0054366801900d20d7440288a5017a00b4174811b00960eb400d8c6103d6201c5e3880310ce0c9c19480c100c62acc38b860d0c121a7c353882110562b2c40a887110f632ec0118653094a0e742de81d50b21018e00a86cd003201a41ae8805114a02f418f83ad003631840f584e700c502f637487070e2a28945178a410c1202a66938a3680c70ca4193835d100e2f1c3bd880910060abc18f8015005a0ba4025811b1062208456580c1106e014401184a508ca10a408880a90596018c0fa81b50eb5008e028835d100e2f1c0d38b1f01a60cb200dc329064e00542e980190d9a01a41ae8805114a31840f58a5315c62024403880304460abc18f806f075a258c02582e905ce046c10080c10142066400d8ab30e2e02f430686a9149603740318473004608b200dc2af063e174c03782e70446258c0508219001a0ba43bd84df0036025c04a812b02d624e4686893681430abc2e9806f022e0b9a034c019050a095c145828d002a0ca4050806901371b340f5809b0c1a1c6205ec31f075a01a4025878303d617fa034c8ad055e0c7c03783ad005a012c3c182e905ce215c41d811b0a3e0ee425f8105094a10bc05e812506fa01a41fe41258342258a05ec78312c60c7c02588570a3e22b408d83b9097e0804455845710621bb409285df0c7a02f2082c963055e0c7c037802d05ce012c1d688a9108222bc08281a101ba1caa0d0c8a3055e0c7c037802d05d2046c06082e7075a082402582230ea2066408bcbd90179041610087e10ed6045c06980dd1aea360411940a186520064142825705160a34366801509c2139c04d88a3115e22a4455876b0fc2006e03782af063e0eb4016801b05d2046c060401b8f06220c10484e709c20abc366831f08ae00b402582e905ce20c425f82010dda028408b84a508b2041409285df0caa1b543db82c7022200e400d8232824b152c6d086c90ee225645998962820b082418f81050ea22a1c2aa8111059a1eda08bc2010446044c08c80390466006c52a819917b2258c05ecda10e75028606e8461068e04142aa87b70bbe1b5432a409b850a252c462827c809727140f789d8805b0b64185803d12862ccc49c4019863e012c01688050032095c1ae402d81b6005401640198096036c18f8015005a201400c835c803b007402c402d89d61e9c45281391066046c3748b3d130200864bb8b3312e900661948015063e0b640258019075a129427580db0d9a00b419e828f04c61dfc3d0809b115e22a43d58841027204ec094802108e5026e27586cd03d620cc38c82c90d521bb430783f507f62bcc239402d809613ac06d831f002a251401688af0f5604e408d8b3d00df1c1c4b1402d8096251413c84eb026e0c7c22b88330e3201bc37485f106122cf406280ef09e200b2037c04b10661bb435486a70dd213ac38c81eb0652006425282af002a01bc14a82050bfa332c6648309170501be2758719063e0eb406d82af0d9a098c14b83070142026c1848b3d02760d6c173831302361e943d4820101821dec420811108e60b2c2b5837f022d006627580db00320d744028a53114a2a3c419401980fe00ec27580db017a22bc454876b0f56210408c813b08da028400c83f700dd02f603f803b09d6036c4198719151e211c3b587ab023204ec050801907f601ba03fc0bd0d5220fa025c3270652005418f81a1075a0cac03f86cd039a07c4025829106ba201445281eb0bea08146658acb19ce013c774404b80fe06840e681f1002a0c7c1d684a509460cac1318307047a39a404382c9114622bc45488ad14ae012c1ae408784ea117a025c85f0ed6219c5328279002a0c7c183823d010e1f5410482d90d9a049419a8111041a012c0f681e903e6168c52e82d50ea21a84060856f023617c459e850b0e0e024c668423d847a28aa19ac85f0ed61b3409285f70a9e04440f681f30add0b260f58d171596139c303871883e300546d084a3063e0cac66b8051051e201c3bd8bc702220b2c0fe85a70dcd073600a831f075a0cac03f8275055e1b340f881cd05220d7440288a503d617d410282c883df2ccc4e041cd802a0c7c0d083ad055e09d403f832b03e2021c3ea8209094a0b643668263060e0c4c0e688a3115e22a44568a6510ce295c3b5885f06ba0494088804b03d2168c16a83350ea2030408d8b3d0e0e28bc0498a40824b217c42080150efe214428f87a10d9a042c16682cb058e03d41d5812503de0ee41af84e70c0e0dec6a9847287731bbc27086f286bf217c3668acb07b217dc2a787b708b615d20f8ccd700a20a3c403877b178e0cb408841a1802a0c7c1d6807f002a0c7c19583b9034e09d416c86cd010e1e0c3ea881906be068445188af1152219c52b876b1082217c1ae81130232208c5d18c87059a0b2c16381ed03e629541ce830703320cd46dd81f10d4e1ab42aa844307e62b2a0f8c199055e1e1c2c6820119f60b9c2df87071481068613a807f002a0c7c19583b9034e0d7c3c188190d9a) (ReplayFast.packedGroup 6 0x255c4ac86cd002a368400284571296041468d801b01aa1bc4462895112be0a9c05e8a650fe201bc40288a503d608143cd87150f4635c471682d280df1bc4153800512a2231405e87f105be0e6c2d3852709621b341ab8355190a0a0c0bf806f014634342a388a90f3a137c21183bd103e049c42e894f021a0ed208bcafb12bd04163838b331a3612c4293801b06820cfc39c80470b2e145a06ec95712b202e400d40cf94ea1c52050c0a109ee29ba062c6e909be141c38b802d0d5e22ba060c35706aa060c03740bd8d9a001440188a306aa321403740a981ee096a050c7390cb6018c2838ca280df08140f585f280b30bc417982f51c25001600a8059064226740028a4302460c7c22b80a9055e36ac186806f025e37d405087208153005402c8321133a00145218123063e0abc18687231bea1c8427a80a1980614c204ec3211325026e2b186c880ff18942888b0880f71cec39184d100eb37d439085e100c501be18687e280db17ac138866680c70f9c031406b862e2b82034c3191bd5019e0d6800f0a790166190805880c700443ae405d8b6e06ec0fb405981aa016450d82af000a012c18f86df00c60c3402e406380b200145164059800a012c18f8b33055e288c1868df50e421c8c17385e700b10176173873d0e7637d4391852d0bd6004c701405989ea38fa025c6fb0e0e266a01cc4350536059a01bc1eb149500b63818705001239e4720401b89621eca00cc5ad1a4206ec6e88864800b001419080d4800b0c7c00289f7002a28243838b3313e5001600a8019000a1c1c0378a2f03b6022c4f684a5005a005400c874b000a01bc3838a2f03b6022c4f68055094a1c2c384853107d223ec35e834d069e0d2415784570616141c1938329003628dc2dc8375131a20941db8155013a00dc4c08021072e104201bc1bb0fb9006e6938ebd00f500161a68349063e005422b8005145e076c04589ed094a258c02a801b005b250c06d84eb1a1e1e4c529846d144a0dd4054401b9b42258c47e82af0616378462d82e905ce0804016884b0042006c4c0402d8256086410d81af0026025434d86c90a0e29bc69f84890ee1006e073801b058a28dc0d98609139608bc57187c8800b0d3c1a4874b055e1b3418f801508ae00b400283091b421cf439d8039001e2f64177811b006e036c27581390f521dec0258a2b143634cc4ac8ba313c5012e5998a2112ae022c5d189e0807318f46d082af00660bbc5ec81af0d92135422a8b3309120c1c51589591cd234245138a290c1229b2019c4d71599001615782e905ce368439e873b09ae05dc13885eb0266003c10f80050016031406788f1012a2e0c16286c900ea08dc53085930cba1b9c51584bb00ba14ea016c2af063e005409b830b18b600b46028023004221b2016c2af06160b9c0168da10e760b140d28bd8805b0abc18582e902560b9c6f0845701ce050409e8da10e7a1cec00e82710bd62f645998e3d001a06bc51580950d9210d4699848900ba1a1c373402181ce22ca00cc01906020c0c17882af063e005401087070e121c2c01988fd145e26044a185310d36013c10882e5027a04b416281c707b5008600c830106060bc4157831f002a0b9c01088fd145e26044a18c05042e08446f08c5b109614c434d802c804300641818021063e00de49c8b33126d008600c831f00421c3c18082af05e20ba409f813d0256316c6f082e70072301410b8211009623a44468e3d032a2da40e380af006e242a025c69b00062ccc4364039967225d436f85270e8609c45ec800d0d35008618f801906020c0c00a80208037039c0e582c48033005418f801902fe061c00d8021006709d438387090e1628bc4c089430a62013c28380790bb6053c06280e71095008613a82af05ce008451789811286301410b8de118b614c4016884a80430abc13a82e705d200846028217004624dc50d8de118b604ac6a8886d005b141c03c82068047301415786df166624e44748cd118b622cc3ab401b804600641a581890306061c0bf831f002a0c9c00d401d8e0e378462d873b05ce11545ec81af0d91006e36683ad0efe1da43b28783041221443ba851f00361ba438387090e1627645178943144a14c418584b107d2141c69f8a410c0a1c5445188af11521f843e8885f003e0804172811b018232ec33485b10b7628dc51e8c3f13d9006e1d682af005a012c17482e70236080400e86cd00360aa40da81d1045e1f643ef878911562dea00fc231045e007c0364023863e00641a58327002a061c0c48183075a00cc05183ad0f061dfc428851f075a088c15785d300de252c4b182e905ce028408d82010332006c00ec4bf03d60ee4456401b8d9a006c0f58c610ffa1c6200dc8a3115e03043f087550462007c1174019803613ac06d80190d9a0c7c00a801d06ba008c55988050c1217ec3d38a53114a04ec0f5883300ce1ba43548a8f009611cc25287fe803b0064142828b003613ac06d82d90d9a0c7c00a83ad00de012c01c81eb10661c6404d86a9045612fc0b2813b0ee601fc3d484a50ef62104088801d08e500e612b84eb01b61b3445188af11521dac3d58841027204ec0b08225045608a4033806b0f0608243b488130f3a34e43b78129108a11cc252838300b204441658a5d14a9006e00c86cd00d20d7440288a503d63184011801b0c0a)) (q (ReplayFast.packedGroup 6 0x1fa095c0fb003e04ac00a8123026636846c58457022a03540d180dc822b04541868eb081f7007c06d8187000a069c0da80fb09d228fc3a0829102fa27aa07dc005003e061c06d81a7036a00546d0845709d606843a58a210036049407d8a391466067c4f48d0f06ea2bda092c01b020a0e6c07d80d514660a9c09241b592be25840d6c74b0341069e00a8da1025602e46c5801b01e61b3427580dd01b6001450f89e11a1e1e443c98a6514a621845c341a3800a287c4f082a71a1e1f945c341a189d60d5c0268ee3100906566aa861f0b0e137c5d5413f827e2c22099cb330a4e1b7c72a827719da33bc0ca819d00fe0d0c0998179074a1284363844f00c506760ca86df0a4e33b459983411aa213d422784dd05c61c8a0cac62515d105f61a98b8f1a1d0136026835682cf002c001800d14b20f9a09fc6df1666149c09f816f1caa09dc1a1413f8dbe2ccc2938cc5149e39542a28685027d0596227852d0c9504fe201843e803f04fc00f893882b338f430a8a2a803f04fc00f41018b6e34ac3218c5e80ff05bc1a1401f800a007c00a812300fe0c6455187211bea13f40ac810112b2398c2b280151b42048c00282230c6e17841e1873902fa14bc4f1849f02c30d145144101945625640808e6282b3289c00a8123154613f418c8df50e42186471e407f863219b403f84c10e4213f430a89530012202c008801313860d1442c836b07c104fe00f8139802a048c0348157027e24fc22b8923027224ec36781011a7624bc0cf893c82af21344928df703b904e607d8138827f0054034813b817204e600d8936826710dc29384ae825702e41f041298b62075a080c6010ad1007e00f8941020228b2093c291000a00540ea85b1170e22c423a811705560aa407b863f0c8e01446f841179abe0d4a080c0151b420014080899b054e288c046c96108ae346c293801b0b4e0e6c07d8a35024a28ec24f859713d60f1c39c84a500aa0dd435f87031766329c0788507011a05fc686410181e6031600a8da108ae041451140bd825a146c0ac406f8e96304a00fc06f0d9a00546d08457003e24dc49c801b017203ec49f810512761d2c14880d5005b17f4528401f80de007c50d802d1c46286c01686cd000a27144fb8a2b1c1602f41aa8589100a201c40488a5178e207c3df85f5040a07ac4158817073e040425280c48203127c4f140c580aa16ec0f282e1076502f636689c513ee239c5158e0b14520d542d881d5100620144038a65114a2f1c5c385f5040a07ac64a82ab0552292a016c0151b4200146998d99005a035437889c513ee239c4f182a700aa03147108a29017a07540508b87051e09fc1a887e70fd61fb454087f30ec62e5416e8b751046067452a40c595ae171432e82eb01520f1c24586bd0e061cfc2ce82211c7a293c13981e10d22068c14e83150c521d7a05ec0050de20a9c47389f7138a1b347108a2916ba02845c384e109ce0a3c13f87e714ca1fcc452880302ae1be438a8acb0bae0ab2016cd331b3200546d080050e0e0abc18580a9005a27144fb88e711d2278c7108a2900aa0754050828506a225dc540804f00421d5c66883c8814316cc0ea80550d9a00140fe84c90f8e1f245e380f514ca219c5298807170e11d41a986b105520624080846f08e20fcc270837714aa1934525402d802a368438380a9061634cc6cc80a1005902a656b85c50cba36d4175402d805a0abc36689c513ee239c4f1808714520dd42dc854d0d2e273c4238865115e1aa4222859f03b20102016c005005902863838005002a1724734803d005a19742ab867c807b25dc474836e805b278c514805503aa16cc05e401f80de1b3400a8da1000a115c050802d14421d2c1488355100620145328ae3114a08140f5801f0de20a9c3cd8b87143a287c685815c803f27044f985f516a61dd447288e301aa00f4157810d003a25d459b8605012e1c546f9801f0d560b4405482d2805b01bc00a8da1000a115c08284b11a36149c00d80d50b4e0e6c07d80c50e9628cc15381251472127c2cb89e90e721cfc25286bf005a045c572850712fa2a940bc80fd00f2038466a8150824b2e1c6a38c1e822f28cc002828517c222fc51c849f13d201541ba874f1395031622b801b01f61bc40238d1b0b4e149c25886cd000a0054062829106aa200c402880914ca22943df85f5040a07ac38b879b191a137c4e48d0d0a7e0a9c1eb817f0d36108c5c3888104a6195c33f40c588ae006c07d839b1a36169c29384b10d9a00546d080051466045c24f859713d21ce402a83750d7e03145728d0d01e205fc252808d811a0eca08bc5d114720ef41d78b5c81f7342c0ae83a4814300546d0800508ae02e4045801b07c2278450f805503aa16cc05086f1054e2f145c38279050a1f9c3f589750fe62bbc3b1831505ba2dd410081b314ee092c07d8a1c8143239406a803d0e0e0abc0868975003a0a1400c833f166e287434d843b0142172429187370d16184c3108e3e821b0abc472804f004221b4070831b1cea0cfc34d40bd850a357c68e406f92461b3403784a3094a037405e830b062a035408b8944817b037400a8da1000a115c4ab89591296041468d8527003603546b786f112ba38b41d288c512a2257c68583bd0e9602f44ad85470a7e299438e814717ba3602037c0dd00de1d2c4af406f81ba) (ReplayFast.packedGroup 6 0x392a03ac3571006201453288a51be61cb438a40598df63292026c4a91a69007e002895512b203ac2818c6d12ad001600a8005003e01344ce82f71486048c02c404d800a00545178015000a007c03a89430606290c17f898116560bc40268e6480eb005400280750246058c5174075800a0054157801f05e2290c1808981009e008442580bd145d01a618182f7124d00f60a880ab0299008e19f82e704e21d0a002c03d000a00540118123003e035417982f502ae24e201ec005002a008c091801f05e21c8c6fb8da108ae00f40348a1b055e1c843918df70116342c27a80530c3a018a034c49f004a34cc28a84cd1b6d00f600f82f1002a008c0918da1055e01ec00287210e4637dc22b803d00d2145425e84cd099e2b1439c878d0af21a0c2c985d080d3115c00f82f1004600540918da1000a0abc03d803d037e04e408a81a2807b0cfc15787210e4637dc01281930a2a0f9426684d319820bb40b381af166e087c5768241047e08ec21e8b811bd202ea012c19d034201fa002c023002a048c00f82f10e4613f419187211bee001406a82f31cc5001601180150246007c178872309fa0c8c6d0803d068200142978739055e01d2002c01f05e2008c00a81231b4200f419f8023002a048c00f82f10e4613f419187211bee368400282af00ea018c39c85e3004a18643c68143091e0b1470f85a501f500f6157807a806f351c2bb4023804600dc00f803d01aa0bd41538941144600546d08005011a28b201ec0c51459008e0348a1b00d200dc00f82f701aa007c1818939007a024c00a8da1003e0c0c1788457055e0084027870711d2008c668888d166e0cfc1a088f5025a1144200861102d21b2405b80af0ac635ec6254069806e007c17b80d5002a36841818457020a24dc00f82f701aa0bc4086801f060225d201ec0691436007c1808303126e007c178803c80d3007c00a8da106060bc422b81051b32256404982af0e0e24e44f18023047a382c02780210b76015419f834119a222343088b81079205fc0d98d62806f01a451680691436007c00a8da105ee03543838301060601a401b856505e2115c69980a91c32021c049801f060624e4157801f06060bc40028021009e366436789e314523344446805506ea15340ea83c902120b3a049cb39003d021e1578923128a0c94772804f080211445ef809a80d303cc00f82f106060c0417b80d5017204ec00d803d821a25d201bc01f006e28b400f803705e2005422b830306020bdc06a8707055e00f4476893b12f23684010804f10a6275c63b8401025a316c5ef82ed1d922cdc11f8237016e1a3c32e8a610d92114450e403d803e0bdc06a83010606172401e8938806f03cc181830105ee03540438d270b92041a00fc01f002a28bc00f8015144a007c00a80931482368468d85a712c600dc36686cf148628dc0348ba7128604ac4f64037802a007c0498a411b42028c4f68ba7033e28dc51e8bb90a9a34ec4c080371486048c18b8721009b1c8c1b0861d09ea14c201bc01f002a29044ec8a0911f600140ed806f0bfa01344028049193615b42cf88a501ea0dec2fa80368147007c00a8a410522276450488fb000a0154095894300d2290c0ed806f100a201c452877b178e08142fa81eb03fa066c410883103a6028c32040c189aa14ca049c015003e28bc00a801f0126258c51280151b42362c4f68055094a02e44ec88fd141223ec00284b11a36349c56b85a7146e28f436783750d2e0754135882510ca21bc4c083b7148e15dc21185f10c7a1a3c13c8299099214a46ac40a1812a2cdc32f404d800a219442f8a5711520302024c803100a299445282d30d561e6a00fc04d14360124026801f0142127c09240a18092013400a8da1003e061c00285c50cba34cc06e83c713c602a468787030ef638f44038e1d0d2101260268a1b009a28a4024804d003e061c00280a112b228ac70585b103aa0d4c08b88030216299445840a1824e012402680151b42007c00284570142048c6db89bb0a5a03ee4ac80fb02c2289a050c005030e036c05041278092013400f812593c625640958a2a8143028451640fb92ee0c5c3908df51cc502860d68a2a8093013450d8d33074a013400f80150142048c07d8785145200540918005144e01244ac40fb802a048c6998d991b42036c09b84570b922dcc6aa861f057e06542c38581108e2c2c361876b0a2a07ec2968874814301346998d99003e28a44f180a101b627144fb88e7145a289c4ac84eb06ea1a5c423846c81431724699804d1b32007c06d89c513ee239c5168e2112b213ac0508d0f050a1e4c4bb8a5317562fe2026c0151b42007c0c3800501f6128c2528ac5024a067c56b89e113d2149c00d81a10b2e27ac39c874b0dd20132092c0151b4203ec252801f030e04cc0938125024601fa092c01f030e03ec00a8da1094a04cc2518ac5024e001422b84e9020a0354378804d0e9628e4092895e826702e46c5801b13c104ae0c38005026503ee09580fb002a368400f845702fa067c0ae81a10347238c4f989c1144227844ab8a1d0d9e130a0d0c5270036346c2cb8e5482fb04ac00a80fb0246368400f818700fe049e00288e31382288450f895705220d4c401880714ca219c5e3812682670a440be407f8a4e12c400d8d1b166639541d2827718ba0ef43908547061a)))) (q (q (q (ReplayFast.packedGroup 6 0x2ae216cc2d913590b864d68015145a1d845178223062e13046fb87211cc613e416cca0f000a245a169c1bb0ea50b365d78bb48597076439c4159945a28bc26087211bea13e40ac4029881a00a2164c31f00d90a8e30c8b0882eb36846c98a2a801f003c109804f02e9028611182a28007000c0504105800604120c9c003032502a600180a8806b000c01a403f800600fa046c00301190b1e0018658856f000c324420b8006082a15ac0031001091e0018246855b000c1c642a980063a2214ec0031cfd0a660018368852f000c1b6429580062282149c00307b50a2e00188da8507000c57a427d80062cda139c003053109c60018b5684c7000c5b5426180062c5a04ac0030129096e0df81f30b05026e04d8a148087000c1b5836d000a225400a8da110da0036256800b8cca1272001c00b00060034021888c84af0a9c1908a6680870034005800310e60054425804310d904ee2c485ec803f04ec00f416782ce007a036c58900d90316062801e8147028c00f4125824a007a12ac337003d082e105801e84a72b5c00f41e38b12078a0b9c173003d091e20f801e84831e3c00f423d9736007a11dce9b003d08de1df801e8467162470a42318b121ec2038c071003d08b62c48dfe84572cfc00f422985d6007a112c76d003d0886672801e843f0f8400f421b9a12007a10ccd1f003d085e624801e842325c400f420d96ca007a104cad9003d077e0ef801e840f0e8400f42058cc2007a0fdc55f003d07de2c485d083eb165c00f41f38b82007a0f8c6dd003d07be370801e83db171c00f41eb8b86007a0f4c5890ccd07962d2801e83c3168400f41dd8b36007a0ecc65d003d075e2ca801e83a7164c00f41d18b12158a0e6c55d003d06fe2ab801e836b16241d341a38b120e92023c5c5003d010e02380431629067e02a8c0a80671c1c39d873d033e2f6417382e5056e00ca0cfc00f056a00cc174401f945226c400a8a3d033e007c1d281a3143d067e0cf89b0835b18145d841a785122e720d1c4a90f6504061448b9d020106862fe8d148337217c0cd419f9426001448d40e985be2a3438a407780ee03a200fcda11b1628f448d89b1000a284c00f8a1e82b71734616409f8fa2295c1aa81f703fe056c130809e833b229457781bb0219066e36585fd0b6a15b20cbcaef114a2e320cac4d70fb5030e0618d4a83270e2c1c28e3482fb05a44b3417787ce004c004801106d20db423f415d8c1608d41fb857082af006c4b140b9852607f2054c3330c910296317861b1185022e4d9808b02ee02944d48155135502964d68177135e1b3c4a489070116268c2528055014a26cc05c8157136238540ae81d50dc61b944d587b3136e05f40d9813f021602a44c18929054e0ccc06d89a70dee14340788441093905f62a683750d9e16e467b8b7482af26cc2e2815682ef26cc2e4815c80b31b5c39485c900b239a20b4c61d1db5059e2ab8ad908ee1b22045c08b136502a618a815118ee0b1443986c700ee02a424e4163854e0cc45db41618b66180a050cb3701421cf40bb82e882bb26b40abcd1b135502964d980a51346022e04589ac814b02944d64155886612b456b83a4814b0b044d980b9120e05744d484a502ae26bc1ba86cf01a623444d289ab0db612c468d8ad71c2a35f42d382bd129226c422081d500aa15342388d19139e20f442180f70ed61f4443387bb14b62e8c0fe83b70ada029412a83ef02a905760ab89b301720ea421989aa82af26cc69389aa82a30ac4587414b861624a20a1c70907f104fe0d98b81021504ee1b28ac3077d04e630283050e3104ce408883880db1c1c173806d0e7504ae38486c8824f005450c80051241009e25c802711262e92092c6dd1c35048e39387230dfe381a08bc4ad074504562568d6880bb0a2402e40e390ce299432285b103aa2a0a05ec0e3017904363048672821726bc4b381bb129104261908876820b072c08241078b720a140dd860913962eec2b84105838a0db2059c0b3136a259c17d898281f72b3c03140f38972120a062cb65038a072c1b540a38e06355a049c70509b901360ad8e24804b10646f18652803f12a4293844915ca1b7c715804d130a007c0128e450e062ccc39c8a4f02f209dc04a40258952149c2248ae5012614fc0b68024803f149c36f8707055e2ccc39c86c9067e17a42cc86668037001400f801b12aa0c5c37d8df70e421c8c30e84f912a5006e4ab80a3089212b44b080c501aa1bc417b83210036256c079895f0e961e6c4578a571782248c4c2895881e71ca4043401b814612b44ac801b1a16124206ec7291cd10316051801f018a255a01fc2af0612072447a803f085a039473f8a990d65031615783090e0e1ca46d084490d92256415787070e52368400d85271a36037439c80230b2e17a4333403f855e00fc47a40bd861e0adc0cb40af8c363b32054caa501fa05b40a540a3800a255204dc5fd1421024e2548c14811b0c7c19080d50e0e0c241578b81180a39fa012c0b70321007e00f896112ae00144aa89590df61ca46d08501004a04fa00fc01f1246251417f8729000a2554046828d0e9618143bb8805101222943df8959048e12dc2d384fb0a4e255a046c729000a25544af8957010f36846c984ad1cd22b5c1d2843280b338cc37d87290c3e01645f1847a80ff105c507407b8d7a) (ReplayFast.packedGroup 6 0x496336808a8237156c0fd813b0ac21d7c00940f9855a0e4a05ac55b009e0ac40e0831501d2023c05f8135016903a618a8c09190102d60098ad50ebe02d40a740bf8f3e0854133824f00e60a8205bc0e101ce21cc0e083150123024409140b5811e02d40a0409381060c5407080e7000a005443c89210382024c48f80910981024e092800501ce038443c804f120a005436689010de20bdc2f882b10382248419082a71b4202dc05f87e714ca1fcc452880305be1c6c037811b09be247431186290c2e246473c8063064a024c39c844106c2076205fc2a7064222f45c381fb0362073c1678915017e1d2c1758253123902fe00082a706420bdc0748a5102be02fc147827f01f105061078094824b049407380e1000a21e415881c1002a248418a8141123e1bec0488aa28283001402789051202005449080b7049e05240a040b78de20bdc1538321040206a40d780b6828308e40a0807900e639e40aa81b10d86158400980930a5a24520aac23103be0a841108094824b001407380e110f2013c48281c1002a248418a824b04a22e6410081a9035e052473c8725123e0bdc378890106420a9c05bc2dd0fea1fc43f48803170e01bc48e80470249020e481800512cd00061b78001140a1064209808313f60b840f581550b4e28042fe80b70cee2214447888910ce295c40f890f134a25442bb89f9044a24c44ee80eb00aa09920aac5cf02aa27ca0f5c36d19e5020e0f58083140107ae17081ea82d71c14225833d069e120404084dd01d605ac0c841eb86da39a202cc1eb00b1020e0418419082a0b8410486d512a207542c78867110a02dc6468291134902de0008a050e962692041c08313f616d42d4822513b9020e04185b112a1020e2d3805913ba16ec4a84059840e01641c4820d078a0f040e58dcc81030d3c05b834c8003106420a800113e6269404180150db628243b08cf312a2243c19185a7000a377c39e8739010227bc6a4827703d217a422482a51ad5021636f832319d9020e4d289f3066e0b62040c9f3134a243c00a8005010e27ba000c90f04aa277400089a5000a27bc1e98081010a020c1e583d10632339c0c3830d13160c5c4b7895105c208244fd8321026100060008a0909820bb41b7c9ef134a0014487436d802a2692000c9a5000209564d2801503da2824562890f097209521b4c3230e7100a6014836585da1c8a020c6cb0081007600e8032856f1b4c15b43618daa1432074c6f101d1067e2d9819e832f1b2c0cb40498da20122081c745020500a6103802886bf0bb4714400d8a8e00321adc54100190d462a2800c869f150c006434d8a7e00321a5c549001906360c6800c86931484006434789ee00321a2c4f500190cf6279800c866f12a4006433588760032198c53900190cb629b800c865714a400643278a560032192c52300190c8e293800c863713fc00643138a0e0032187c50500190c1e218800c85f7140c006418f831e003217cc50900190bbe29a800c85db140400642eb89620032170c4b70019081e25a800c80531afc37e86ff005107be0f7820703c10b6612a890e84cb105420983b50762128c1b88b8b13e5032e0658e5e84ab00144f741759b4e285208bc225022e1b9a0acc33304a904ce2248d7c818b03b417c40bd83de081c6be409d807a09840a6408d997607f4028876480ff0fac1c0813308550036006891680931bac2d88605051219143a288cc801b003450780051359003620b807f011a0034394804902ea068c2198a1a80930034513808d12b21b5c024405386060a442fe86cb15422acc402880709da2bbc4528bc70ada231c6558ece8093014c6dc86cb1a7601244bb408d801a289c029870f11ce2efc04e8959135a03140ac85b70bfa0a440248977167206ec0ce88050f92221c1ae8d1d15421a0405383f107d61f72024c0530bfa26b4365829114a2035402484791702071c446844d017a0ad449c8c5909be2e82024c2910b6e005451780530d96239c4e289f703320c440e0893918b202341818357100a201c4528bc719f2345c3ca8bcf009232ac132415984a628aa062c2531c4502760ac80c5001a289c25c89e312b216e4372809d095a0e8c02986cb135a005451782291456388c2fe8a5101aa0c24383824708f208645c0854b036633fc2b74247977e07ec54c800e82b31b9425684b9074626b400a8e0b045228ba062c95912ee031414289ac818b25dc0068a270972278c4ac85b900aa1b9425683a300a61c3c4e589ad0f92005459c8a2f033a08a4711409d895a12e41d186c505621b9410c400d882e003403fca2f002a26b2006c00d0411016606280e5048d003650d80590346003202cc4490b9a0e2424182c315a211e2006c4490dae34bc0068d7d0a5a0acc726848280a728b44d68015145e36840298917000a283c4ac82e300b2009c62c8a2b05c2382c4f1897700aa16ec03f820903461b5450d889703aa2ac406a80f1154a0abc1868b2d099101fe4d68917000a01fa029c917135a0054516876100a61e144bb866d144e0014507809d02b1014e5138a2d05c225dc16c8053013b0c3406a89ad002a245c51682e318b2256404e82ea80a726b400a8da105b2245c51682e318b228bc4ac82e112ee289c3b084c11bee1c8420684f90bc2014c39d80d5063e0bae09889e305cb225c11242e38632)) (q (ReplayFast.packedGroup 6 0x26f409b82ff030e00cc18f827d06a6025c4018805100e29945778bc71a562e74080869d01cd008e08f81210235005e00b85f10046263c04d89a9002a28640358a170de20a9c19080aa815f094c09d821e815725544d480151b4228644e986e701ba284416b80aa815b0bdc1538321006d026e00b85f1027a28640358a170046263c04d89a905ee072410b8a15054e0c844aa80378f9601ba00bc9a9002e00dc011898f002a28646d0806b142e1bc43a58a1512aa0654153832114220b5c05589d30dcd02ae37285cf008e068c1b08441141a023e1918496802f06bc4d4803700d6285c0478a1512aa008c4c78291002e0b5c528408f8046263c19082a7006e01ac50b82f70de21b5c4aa808f0e2a0b5c4e98ac0811f228c4578a6514ae2e1c1aa804703b20342035c317156d00e6128824b015605bc0a34037806e285c18b86310c3a227437f83450e4500de01b8623142a255400bc9130046263c15381c9137a26a43a582f702be0a44190806f14a2200c34a8a6501ce2e1c1688017037e07cc0e78a0d03de08aa01bc9a905ae008c4c782f70de200dc50a874b0e2a22bc52b832100de255201bc1490046263c4aa82a7142226a400a8321143236843828325011e1ce45c3863d006d008e4d481eb0e0e1ca40ef82af06121b5c4aa873900461cf44d4863d063e09f401c82c5122613bc49a8187028228440358195142e0c0c1ab880314ca219c05680af0b4e11d40f940af855e0c2467980af03d206fc3ac84b3141902b62e480ac8283244c36b89a912aa077c38387390c7a237c4de8141142a023c2bb886f01f2277c4e98b2482830c241578039058a13bc49a86d7135225540ef87070e7a0c7c39c863d02820c0c0f841418612285c0d48345098100e636b8309135225540ef87070e7a09f418f87390c7a071c0e481c1112a00e40c58a1703520504260823f0529062e5088a150b6e0a44184809b0e9607c433c8303111e24d452b812d031606c201cc1c9142207040e3889503be1c1c36b873d04fa1ce431e89a912aa0abc46f89bd011e33b40e8857712261b2443780f908a6277c44e85cf007107c63a5829100de17f42db8b5883bf26a40ef81eb802a28620efc3231419070e139868e836332845f741a98612285c38081a8835f04f450c41a9942e1c846fa861d1139057e0e480151432368404b81a9131e0c24157827d035e1c1c001806d02bd06be3828b3d09ae1cf20d4c955051e06240ca825713a608220cac01500d6285c3a58a1502c7274c734415f846e085c317889c80d71d8403541558be2189c2638972829f075402a819f02c20cbc0dc827b050e02420a4c6290c2e22720a3c26f0129051636f83230e7905067328a16827b00544d4413b984e0bac1d1412f86be1c8a04ec70b025e0272038c345061e01c2092c44b067a2912047c1f10595023600a894880f3309c5d24073802a0b8467940678ec200544a48073038a02340e48761002a01e40d980670df61af4092808b134619b464e85bb120e0154252808f03e608f42bf839b06e20ecc5358824811f1d8400a8073038a02344d1808b0b76072464e870101aa06cc04741258ec2005403389a8811b01e403986ff0dfa1af42e68bcb0afe004401a400180020232029c00100a5027e000809e8203000408041238002058a020c0010081046e0008a4a81f3000434b40e9800235d2073c001196d02fe0008aca817b000463340b580023092049c0010ec902460008a54811f0a9c19981d5188901e637e86ff0ec218ac00880090026019c44e873310e501ce38080d50ec2005437f86fd0d7a230c4a4808b0c56241c2c28581042e0e1c20285a703aa3ae44d187eb00aa1d8c39381fd062e3272038c0151185019e17682e106b1013e0418093062a038407388730382241c0278949016a03a422b8091136a02f409289b313061bc436682b101f20504033811b00e2085405f824a80e3013c18a8013190201e404740679292013c09180670026103c201814f032a0d42033c9b3014a26bc2db804f13060f7c10a85610bca17840d886c900ce1104175824900e604d40ef8071012a10fc195835a826b0a9c2a6823306c21ee43d683330fde21a464f89b682470914047c08f026a053a07cc94901a6115c0a48313118608542b081c3049e09240d889af0bca178413c81cf04620f545df89a300e2019a074c145017a252407080e710e6013c4c182b103820c540c6818f012a083c127824902d209cc1418271136a03a435b86bd03f61cec4d989b703b6340a05ec0e101ce21cc15881c1062a26ac22780bd028e051409e8349031a063c26e80950d7a083c0748273049102f64a480e101ce21cc18a8347024604944d58349068e113c1f283dd01c2039c43981c1062a02f435e855b03f604ec26e8633186902f64d989ab06920d1c07080e710e60ac418a8cc1017a1fe4091841b069d02f607080e710e60ac466089b713660d241a3844f07ba013c4c1831501f202dc175814f06b601cc68180bd087d050607c86d70ff103e64c18da11a062efa074c145031a063c04a820f048502de26c84db0d9102d607080e710e6070418a85f1016a0f741a380b7135e03a459789b481d317f404540b790e6115c07c8cac816b17c407080e710e60ac40e08315023604944d980b7136a17f44d78cad01d202d405f84050025) (ReplayFast.packedGroup 6 0x316062803c8477091c01e400f801e00f211cc22314c50296052803c8167088c059415182a200f2085c223021500fe01f803c8043008401e423791ea00f2118cb83007908ae188803c8453107401e422784460a7a110c2231939087e126803c843b088c5ec4215970200f2107c20f0079084e14d803c841b088c31c42078c3a00f2101c213007901f6111807c8403088c10e41ff849e00f20fcc251007907c6111831c83730c2401e419f862a00f20a7ca151366001448e40938dbe0da2026c1d500aa067c0a78161065e06e4458828704f61d54026809281af035c5ea41c3838600f20f5c44101b9074e1b183670b1906164d489ab08920cdc36f8323093505a61908b3080d70c5c0358723068a05a20b7c3251c7d02f606d818508de0fcc27180bc810b0ac46f34033862e00f200fc28916dd001e003803d120e0054490806b062e130430e81f0800f241c00a87611242074c48982ed05c203a467980071c660a8c2bd816f1cd5001e48380150ec2074c48980e905c20bb41b282231242021448c803302c6350c22483a30582121c20383950c6e001c00f4033920e00540e989130ec203a42f88085123a0a34480818b006624120e9c907002a3684042891d03a624346138163174a24643678d3b1201074e22b8907002a36843b089210752074c04d81a3122a0bac191814501ba12640bc899883a70ea448a8907002a36843b08921010a0bac1918145035e1ce40fb81d303ea07ac53f8498810b02144908015120d021604281af1229021604286fb0e52368458486250c2a1a0c73583250e7102160f88085122907c61a2830f1cd507be5f6803c8393072401e41eb8df605020efc3030bfa1b2c55982911201076652080150115074651b8015135d073e009800900220daa0e6c0051231071e48a8005141903d636d8da1002a26aa01dc1d50b6e04ec028854d01ea00ec36585fd193615b4048874d0502191c41a8161189e19ea0e1c06715c1070630281ad155e1c6200dc01b120106c636b81a3135612b40978e4d035106be36d82eb0dcd05660ac88a283531b6c25684491c9d066e1ba86eb0e8a17f453487130d5a066c45441958b7212941ba8a5315de33840ca404180aa16e425283751a0a0edc40e8a5315de33840204195808211aa00cc285003102be30b80ae8163200c4028a65114a1a62024c74b006e01bc35580b11009000632285b103aa1b543028289009219e419c833b110a223c53287d1088e000202ec05d1a761f1c34e8d82831311240c4418b861a0d920c4c3370151060e1c580ed090504961038124820b0414162415b86ca1c9c35f86fd1d8611fa020c6ad088a1de4020412b80ce1c8a041c1cd025501d625c815b057e0aa2023c047022e08a201ec967010600544b989811b420b84679803d12fa011c2e78182807b06240c5897f0d96259c00a89811206020c4b982e119e6169c6d08945193a1d2c2fe897514a20c8c22480d509361c1c0788aa500ea0514492827504fa0bec075803c80eb1d2c0c38303154201d4404831f186d062e4b38015010625cc3b082ed06ca0b0463689748313259c00a8981010625cc1708da112f2009c1048183834625d40bac44901b900760ea85fd0b6e1bac3a28525156a219c43584df110a22dc00e417189f21bfc2258d4282df13e45af416585da350a0b1cc2702e502de05b84dc82bf21344a0415583ea1ce20a5c5ad025206ec0fc41498a9a16ac6de408f866e112436f808e828f113414b40c18296260a044c0e501da0a4a040c2e114861d8417683a90aca051c0408cf30d121c7a040ca430ec20bb41d48565028e02046a1871f080626042258e0e8103290c52083a90aca1d840a482e105da051c38f8d430806112421f8089018202020a4c601037628645da88650fa20a240dd8b071241051e17082ed1a860d2c1a6844b089205c20a0c2b31c8d04f60698b8081bf037c1bf82270b3d04ee0de8ade80ef05fc4908127030e250c17d831505c20c4403b82c7089a212a05cc143007d014602880b8825f1b1c159800a82430b84093411f8b9e33ca080c6090e3103a6176871e81cf1c145f2816481bb0c8c068c2eb092d02be32d8ced064e070a055c323093100763228c750cee1464211834c802f007400b809b841204ec613823a802f244c4d4801d002a36844aa8a19012e005c0ba81d513a62e944ef81a302c228343e3832314ca377c3da4097827a058c00ec01d1352005400b89731432255448980971422026c4ef80551dbe1f245778d21142e1d843e3886714ca16b42a682851b422f1464f898f0d3a0c340aa8720813700744d48015013336842e78c270dcd025e00e89a9002a02bc50c401d9352244c4aa8a11142a16dc00b8973037600744c782f3051a180446f809713be356c3e48ae315de08bc11a815d0ae2080c1bc8099026206240c3818301d10266508801d0642263a04bc01712e6309c0b98033864222fa00ec01712e6285400e82f1061a0c2c50b893512261d2c4aa85b715420674402401d802a28643838da1142a005c4b98955122600cc00e83010131007600b8a1500661c1c1578973012e0c7c0a2801c812f0a3446f89bd012e01bc04cc12f142d025e2db81bb0c02200c402880714ca2b8c5778bc7046a0574695857119722e740ff8b0704b2026415580e6806716dc4b9828d0c02))) (q (q (ReplayFast.packedGroup 6 0x25040c3801b0e520b8467986d7001e035417a803f144605d40fa8092807f0c840848a65100633ac1a9400f80060074010801705c201243948cf30dae0abc062800f007e0a740a384831a460eec0478a2280930c940b5400380720074010801702b20b84394804f0006035403480251cd2014451080ad12ad0096378872905c233cc2d38049034607dc04786d50cda255c48a89c111c624dc4f08a1d03aa0a9c190810900aa03e42a687e7178a21bc2c587f3051e09fc16e82df0bba047401240498e520b8467986d7023e01dc0ba832308920ef41dd800d15ca030c0794003809e00e400e87290042005c1708cf302b21b5c1578707007e000c08f806d063e0d0419f8049064611240498ae5019207a2024c957126e288450e83030091000e38382af0b4e068c0fb808f0daa255c00189151382238c4f08a1d03aa0cd407c854d015e21bc2c5863d0e7207bc0b7404f803a008400b82e10dae08941048057055e0314383804f053a051c6914057803a008400b82e10412086c01c872919e6056436b80d500d201dc0ba832303ea075c02b805a80ef1bc448a8937144228740c383210e961b2c2fe80ce80b70c8c2248cc10e7e028c5728179068603f4137826901ca087c0084039803a1ca4010801705c233cc0ac86d7136a00e40c289ab02ea0c8c22481f503ae05ac02b80a30d921cfc4618707149e05e418d8191069d013e383823a80830a9c37882fd0f5a1c6c2208d8c807300e44d78051135500e64a4801d0072216c01dc867008226aa01cc54d011617f43658949003a1ca41708cf30b4e1b5c6ce856d03660dc457c82bd01da0394439803908fe0cf418d8e7901f500e636584410d7e112c00780d50de204d2010c039000a26d44d58005129200840ea86d5133e022c00e805100a60104027886f10d2219c15287ef0fa22bbc442803b05a90146175801d06461b5c5d280b90346037424c86bf018e2f4a027c5b103aa1b5433686d7008221bc43488670fde1f44442844715de014409d803b02460b3c16480d480830c8c36b8577183e18f41cd87390d7e0372010c6cd000a022c4a488d1133e115c00e86d702c6026c4d18053094a01542fe89ab035e0c8c1758057004224a427580db00820654211879300b60032010c9490116007436b804f02a20b1401081b310e62ed4228886301ba1f041cd81e680af1b040aa812e807330c448f8901120e115c00e86d70e5200e448c8e690412015c0a780ad0e960354157823700da013c18f88ff00de13ac0584039803a1ca46798077123e1b34480890708ae1b5c041814f023e094c0d1803901aa0a9c378832106c207ac48a4039855e1c1c0018335042624541918093028a00343418038810700743948cf30b4e1b3448089070bfa0a443a58a5101aa0abc10a8707009e23fc275830303be209c38c817f084622bc1a5800d14ae0c9c0378b6d163101de48f86cd1202241c22b801d0e5206cc0e48053186233cc2d38071029e17f4148874b163a29440b980d5121a1c1c5da885f111219e431e8093122901c6394811f04a624340a4885b14ca219c084857701aa245431e87070125014e0e689ae805300144d5401d803a005403b812712c62484170815919e6250c2d3802913da01c40ec8291010608240e880530101020e00a892112c627b402a85a71b42049c0d181f7178a072451280d502660852038c0871449014e365830300aa00544ec82910ff217f44fc8a511792201c40480d5036606f43bd8bc70f7e04f40fe86810222109c05a4029803a005409382e119e6169c0ac894308ae24844b18da113b201dc1d48ba502c6364c0e881d90a9a014c52180330051014e3fc8052803b03d461489b700e226d44a4808b01062e940b1801d03a1020e4db8071136a020c05289a91356241c4a489a300aa12942758929033e013c37385a7136e022c3a28e5d0172074404e86c7055e04bc06a839b0152206c0f3409d93460dd404585fd09d624a40cf804f02a226dc3a28021058a21cc0d9809d08a215c406a885b02d20ada05cc2090462068c09740a59352252448389b70172040c0e8804f058608245d281a3135635f436180c7089e03bc0528e76820726dc04587451292241c05c81d1041208dc68180d481731b34045801d02e6268c252819a80e300cc3c080710dfa081c390408385c2020c4da8033038600a4176817102fa1c9a041c15912520b8472e8949011626dc3a280b903a2007408782251146020c06a81891355020e4db808b1292056449482e10e8a02e40e8810f1152217c00e82250e1e1b9c2d382af037203140418371072a0b6c28e8407063606cc09f81ff0206080c14e40839356112408a8083067a05de18d88c2817325240458209174a340c0d180d5017206a44d5410f8dd61d1438782e10aca17f4365801d0f361c4c17882fd09be03541058103055e0314364823b028d027626f84eb12520274087415985c2067c0ac82fb01d608ac363844d090e00d4162415985f603ac17084808207074437486bf0d7a120423f8e01058605640bb83df0e12040a0acc6e90d7a0f743858103872a03540f682fd02b2040a0bbc6bf08fe0ad40bb870d080e10240dc820303fd01ae203840b08fd00f6035803c82b7088c0ad407780ee00f2057c0af007904f609e803c821f043c01e40b9817200f201cc0390079) (ReplayFast.packedGroup 6 0x368402e80d0811f26ac6d0805d05d6126405c8497019a29fa012c01b1346022c00189af0c02291c43287d10ed6216c53285af120e267c4688024811325244d1890700aa000c009803f011619142d784a5034607540478161135603d44d787c70f921f3c53288671556038c5298b951d7211d454b808901e203dc4c1831f06721a9c3568553017a0bac15780c1093a126435f84510a320cac174808718ea2db43a2812b136900360068457002600fc03c80d7134500363668013007e022c3e488a51b22368404586cd0f9222946c88bc71112115c0098079013601440d1800d0c7a26ac175805d092e1afc005400d811619ec21189ab05d601740068499092e11446a540d780aa0ea4009805103fa075404d40cf826e07c203ec13700f900660a680188197063400c40c9831e0062063c2f90031031618c80188187038400c40bf825a0062005c739001502e639e800a816b1cec00540b1864e002a057c205001502ae331800a81530cfc00540a78e0a002a052c7030015028e36f800a813b1c1c005409989562a72012c4a50049025e095815a812715840f1408f8512052a046c5ad04d5007e2db801e81131b5454a40878d8e0412041c74b13f1020600a815680ff1c040c5407b9126045a025c4df05f6012c38c4077802627a2038c371000a005c71c8193146627a402a810680df004c479406d864a002a035c013123901a600989d080c70c2c00c405d8646002a02dc285006620146c2405782a60062029c9190b6e2472028c9b30b76268a027c26d0bdd01360098dfa808b16cc02289e880970c0c00c404986362d9a023c16d018631b407f4041838e26aa01fc285044226ca01ec0eb0031006e04689490036002a01dc4490956372a01cc2fb0031002e4908039146e26dc093800b0b9a01d41c4802905862b42005c9b70006258c0098a41051200ec0d1896313da01540098a410b7628945e2800b01a900ee1708208807326dc0098a4112c616dc00181bb051223ec00281270072290c0ed8033060220143e4888719ae01bc1ae89f91ab62e740d680a700fe0fc43ee403985c2000c4b1870f0ec202040c582e319e627b400c80d5092607b201bc2b11c6100b618081008053039407680430ef9009e19480be804b015406b804c8033248c009893f004e24ec2db8019004a23fc0148935044a24bc00182890c0206ec4948b070f922bbc2b8837105c200b44a0874b00670c040ce402d8df60d941af82c1090d00a647f80051251009e00c8025013607cc0df86d7022e0864120821103c2096c03d81ab02cd006601288ff1246004c49f81d5000624a400289350052250400c80ad1276249c01389370346002a014c0030dae248c009893f0df600a449d8027126e068c25684490352039c0978e5e805307542d8854d00b900964a180151251002e36d84ad089206a45488ab1001635f42408143099a032a000c0010005008e0dd8609060a065a009c003002619b401180250116074400a81271b42258c0408d9313d9009601280130cda094c090808a804b008c009866d0116074400a896303aa0062011c66d0116004c00a812705c239a2003c007123d008648f8005142d004e0098021000619b40458023012e0014618866d0116025c002801b00061ca4734801d037601c2011c66d0116006c14286d70e52011c17080871cd228740dd86cb0c122c72010c0210dae19b40458729123e001400b804705c2068c734817b1445008636b866d01161bec0038005002e0b841b280e900920ae4312861500c5004e39480988023004c008401d80a62842008c0110012003e02188788007007436b800305e206e4019819f01aa003c22b82e105720b0402480210036008c112821b0412009451186a508920c6c05180091a4500960128077089231b4051831b13f9009637883210e9601bc4028077114a1124636879b01460c6c7334023803a003c00182f10066067c0dc80d505720b04010801b05c21ca4011815f015a0094734893e80470074007800305e200cc0cf81b901aa0ae4160802100360b84011891f030e00fa011c01d001e000c1788033033e06e406a82b90582008401286d700360b843948e69174a068c04780ad1441008639482e119e6169c36b804908ae022c4da892912920a9c01080230466075416a87e7005226bc5d281b1089226aa014c8a515de1b2c2a685fd1b0e0102011c6d705c201244d5844918da028c0bb402181e20612007c003037203540cf803305e200743948017001e022c48389b512521bc427580db004233cc2d38949054e008c0b1809b134626bc25283750341008e366808b0dae08cc0118ba5135e17f438d803b1145008e0ea81a31346129402a89a7135603c40554021801e241c00b82eb0051003e00e8017000a000c1788033037203540cf88ff1862005c0028321054e006c48f84eb0de21b3448488bd0e5233cc2d3800f021200dc3f3814f0fe6294c57788a50b920b7c38d80530c0e17dc03880df036e008a007c01b002e001448f86cd0436026c0a780530e960a440164003803a1ca4001876106ca001c01e8005002d000e00e8021002e0b840ac803900360124001891f1282061c00786bf0e06012c65382f5063601ac4538089007e11fc1618229044a0b6c1ff81ff03f20d2c1a6820f04c5003e01c8003123e0074010801702b2)) (q (ReplayFast.packedGroup 6 0xa1402280050daa28843a58605010607544018805100e20245328867114a2f1c3df844703a62f3c09c81a702c219e427288d90061003e012800b001e005a00cc0250016005e00881a300a22452007c02500060004005801300360044142804503460144510874b0c0a00340698029007a06640c38083100e20243bd87bf01b2044c08c8c990cf2015432389b90121003601280030022004c00581a300a2288430280010e960b84679801b0e1e00340078083100a22940258481090e25ac0178021005a008c01d80cf0126051a007c0250022004c00581a300a22884000801b0072003c05680d480230004030801700d600a2002c0010016028c2248051000a073c0088032801f00f40048035009a018c00c8027005603240074035807a016200cc2af007200f400c8069005e0b1401a8484805f11340324025804a019a00cc0c30031009602d8053177e009402f86e700f6090410c81e1008e00fa012cbbf00a6016c012807b048100965df805300060004005822500b600bc009804f00ae009410685e1002207741d18449028200dc14c402f804200ac017400580920012036c079000901ae6b9800480d302140024037806e0012033c09b00090196043800480c301d4002405f80ce001202dc1bf0009015e10b800480a707cc002404f84b60012026cea70009011e56380048087353c002403b9c720012019c8d7000900be2c18004805b15ec002402b83960012013c1c5000900961c78004804715f400240218722001200fc55b0009005e2e68004802b029c036833d089602da007c261017e010a002c0050017005400040078146002a002c01b000a005c0098da105c21b9c0038a3f004a2882003c001004200140078017000e000c17f818700460354003818705ca0b846d086e705fe001c0c3800f064204c400f802513c1008e6d0807f013a007c18f80b900ba288a00fc601050a06ec3cb835302c619c44034011814e02940084017804200040078005002e01ac365800303760a143048b1d03021824365828503762c740c3806f00d20c0c17086e702c6169c03b80551dbe041c3e48bc706e62b8c5778023100e019411785f909ca0d4c12e8026802f1d2c2fe82910b6e1b2c52880d5013a000c69d803300b60604443831f003e18f405a4005800200840078017000a01ac0028007000618042db82ff050a06ec36784eb00461d2c0e0888710fa00b445788a90fc2217c032822f02ba17e4169812904be10ac40686568043006c007800303760004142803b00560084003803900260b846798047147e180401e848706e215c443287d1160e374c61d402b8026003c00086cb0076000c050804d002e00e401e8c6d005600bc3a582e1001a33cc591848706e201c404681ed0746013a017c009007a00e4180800f0c120a140dd805301aa018c04e802f02fe032c064835d012a20140548ae30b960b9a029c6090d960a14528402f80120c0400786090d960a140dd8057058a018411c802f046a2bc40218ae30dd21bc40d2880501aa0b9c18f8d1c8057003c029802b00d501360078457000a053c029802b8e9600aa01dc761018e00ea023c22d02c6013201dc0c50e4500ae18081bb050a00ac43288af021900c631f811a8057295c04f835c801f003c4d7401d80260bb41708096801f00540098a33001e1d2c51a801d00e60b840128a1c801f000c0098a33051a005400782ff123200740c3835d100a202445287bf143a02042568cf30b4e00ac51a80258ec21124012805100ba0bb40b28047077a0d42015cbe1035a0094025805d0846011c1a8400f803a003c01c8c6d1439003e01e801c8017017405c40098006022400a803b05620acc0078005002e00a436386c10d760cf418d8009002600ac05085e10722002c177848280570abc158803b002a001400b831b0566003c19e8009002600e401486c70d821aec362808b0bde02bc055802b0172293c03e82e119e6060c15d805f03ed00ae158803b002a001400b82b3001e004c01486c7065a0cc405882ef012a120c018802b044e02ea045c2b1055e1b0435d8201043a09bc05a408980760014176801680770ac400280170566003c3638e01000a00ea027c181015e029402781e4801b0b84006405980c60b1200cc0bf003100fe0fd8bf6804b112419b80a300ba0264145400d867a2baa000c949000602244da808b007e00044d786cb1a75000601f8089136a003400b808b004a068c000874500b1000601f8025034602244da808b120e003400b899f11a2000402cc9ab00a3112405e403f801a005c0458013007e01442db8059135d00fe0018013007e02244da808b0c0a241c614800d002e089410489a3135e042c02a89cb0f922bbc2b88371011e35a44d5408f89be008c01c40898006003400b8013135612b41768097058231b201dc2e1002d00962e6800d002e0e2425c8125004a0f040da839900760c6c16188c30ab2160a012c00d002e04942e6838909720c1c461855915fa0b0c6cb8ba4801b00940068457013500960018013129200fc483800d011626bc0858601059a058c4d1400d9292022c00180250c8a00346138c23135e276c5d24025801a309c001808b1b422e944a48ddb135d00364a480250112068c0068067011d003604481a3011e000c04589b50c0a00940448da1120e0274059800c817b) (ReplayFast.packedGroup 2 0x8041004a002c6d0806d03460bac02e80bd09321afc22880fd02f2001a000c0250006002c00082e1002233cc0d180511446007417682c10085000600c8025001e128c00180010602002c004800d005200f400f81990026368400d8011002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462735 : (runProg 6 (evenMask 217) (s2462735,get4 s2462735 0) p2462735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  intro h27 h43 h48 h90 h92 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u124 (R u92 (R u90 Z1433 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1435 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1436 90) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462735 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3613,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1023,Z4124,Z1023,Z1023⟩,(R u101 Z1933 101),Z2766⟩,⟨⟨(R u7 Z306 7),Z3824,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1189,(R Z2166 u122 122),Z2885⟩,⟨⟨Z547,(R (R Z3940 u76 76) u84 84),Z547,Z547⟩,Z1515,Z2367,(R u121 Z3138 121)⟩,⟨⟨Z759,Z4016,Z759,Z759⟩,Z1734,(R Z2589 u122 122),Z3388⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1075 u69 69),(R Z4143 u43 43),(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u101 (R u71 Z2000 71) 101),Z2791⟩,⟨⟨(R u7 Z340 7),Z3868,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1233 u84 84) u96 96),Z2222,(R u57 Z2920 57)⟩,⟨⟨Z609,(R Z3959 u76 76),Z609,Z609⟩,(R u27 Z1554 27),Z2409,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z833,(R Z4066 u96 96),Z833,Z833⟩,Z1799,Z2644,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3710,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1112,Z4164,Z1112,Z1112⟩,Z2064,Z2808⟩,⟨⟨Z410,Z3897,Z410,Z410⟩,(R u92 (R u90 Z1326 90) 92),(R u37 Z2285 37),(R u121 Z2941 121)⟩,⟨⟨Z683,Z3978,Z683,Z683⟩,Z1595,Z2483,(R Z3262 u128 128)⟩,⟨⟨(R u90 Z895 90),(R Z4087 u43 43),(R u90 Z895 90),(R u90 Z895 90)⟩,Z1865,(R u124 Z2675 124),Z3486⟩⟩,⟨⟨⟨Z247,Z3780,Z247,Z247⟩,(R u7 Z1146 7),Z2124,Z2843⟩,⟨⟨(R u90 Z472 90),Z3922,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1473,Z2335,(R u121 Z3039 121)⟩,⟨⟨(R u7 Z719 7),(R Z3997 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2532 121),Z3333⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z4106 u43 43),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,(R u101 Z1895 101),(R u101 Z2729 101),Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,Z4130,Z1032,Z1032⟩,(R u101 Z1938 101),Z2771⟩,⟨⟨(R u71 Z320 71),Z3828,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1195,Z2197,Z2897⟩,⟨⟨Z553,(R Z3946 u76 76),Z553,Z553⟩,(R u90 Z1531 90),Z2371,(R u121 Z3149 121)⟩,⟨⟨Z775,Z4053,Z775,Z775⟩,Z1752,Z2594,Z3405⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,(R Z4148 u48 48),Z1088,Z1088⟩,(R Z2032 u48 48),Z2795⟩,⟨⟨Z360,Z3876,Z360,Z360⟩,(R u57 (R u27 Z1250 27) 57),Z2250,(R u57 Z2924 57)⟩,⟨⟨(R Z625 u5 5),(R Z3965 u96 96),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u27 Z1559 27),Z2415,Z3211⟩,⟨⟨(R u65 Z849 65),(R Z4070 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1818,Z2648,Z3454⟩⟩,⟨⟨⟨Z141,Z3726,Z141,Z141⟩,Z1123,(R u121 Z2093 121),Z2815⟩,⟨⟨(R u65 Z424 65),Z3901,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u27 Z1355 27),(R u37 Z2296 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z696,(R (R Z3984 u84 84) u96 96),Z696,Z696⟩,Z1610,(R Z2487 u128 128),Z3273⟩,⟨⟨(R u90 Z908 90),Z4091,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1870,(R u124 Z2684 124),Z3509⟩⟩,⟨⟨⟨Z266,Z3786,Z266,Z266⟩,(R u71 Z1163 71),Z2135,Z2856⟩,⟨⟨Z484,(R Z3926 u48 48),Z484,Z484⟩,Z1496,Z2347,Z3105⟩,⟨⟨Z728,Z4003,Z728,Z728⟩,(R u101 (R u65 Z1692 65) 101),Z2559,Z3338⟩,⟨⟨Z976,Z4110,Z976,Z976⟩,Z1905,(R u101 Z2738 101),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,Z4134,Z1051,Z1051⟩,Z1957,Z2777⟩,⟨⟨(R u71 Z331 71),Z3833,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1200,Z2209,(R Z2910 u128 128)⟩,⟨⟨(R Z567 u28 28),(R Z3950 u76 76),(R Z567 u28 28),(R Z567 u28 28)⟩,Z1535,Z2375,Z3168⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4057 u43 43),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,Z1758,Z2620,Z3432⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1100,Z4153,Z1100,Z1100⟩,Z2048,Z2799⟩,⟨⟨(R u71 Z366 71),Z3880,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 (R u90 Z1270 90) 121),(R u124 Z2255 124),(R u57 Z2928 57)⟩,⟨⟨Z644,Z3969,Z644,Z644⟩,(R u27 Z1565 27),Z2432,Z3234⟩,⟨⟨Z859,(R Z4074 u96 96),Z859,Z859⟩,Z1841,Z2654,Z3471⟩⟩,⟨⟨⟨Z158,Z3754,Z158,Z158⟩,Z1128,(R u121 Z2106 121),Z2829⟩,⟨⟨Z436,(R Z3909 u96 96),Z436,Z436⟩,(R (R u27 Z1363 27) u28 28),(R u101 Z2310 101),(R u57 Z3010 57)⟩,⟨⟨Z703,(R Z3988 u84 84),Z703,Z703⟩,Z1626,(R u57 Z2497 57),Z3319⟩,⟨⟨(R u27 Z919 27),Z4095,(R u27 Z919 27),(R u27 Z919 27)⟩,(R u37 Z1879 37),(R Z2696 u84 84),Z3515⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3794,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u71 Z1171 71),Z2141,Z2861⟩,⟨⟨Z493,Z3930,Z493,Z493⟩,Z1500,(R Z2353 u48 48),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z740 71),Z4007,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1712,Z2564,Z3353⟩,⟨⟨Z986,Z4115,Z986,Z986⟩,(R u37 Z1909 37),Z2753,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1060,Z4139,Z1060,Z1060⟩,(R u37 (R u7 Z1974 7) 37),Z2784⟩,⟨⟨(R u7 Z335 7),Z3841,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1212,Z2218,(R u57 Z2916 57)⟩,⟨⟨(R Z572 u28 28),(R Z3954 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u90 Z1545 90),Z2382,Z3182⟩,⟨⟨Z811,Z4061,Z811,Z811⟩,Z1763,Z2632,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3691,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,Z4158,Z1105,Z1105⟩,Z2055,Z2803⟩,⟨⟨(R u71 Z370 71),Z3884,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u92 (R u90 Z1315 90) 92),(R u124 Z2263 124),(R u121 Z2937 121)⟩,⟨⟨Z675,(R Z3973 u48 48),Z675,Z675⟩,(R u27 Z1571 27),Z2465,(R Z3258 u128 128)⟩,⟨⟨Z876,Z4079,Z876,Z876⟩,Z1846,Z2663,Z3479⟩⟩,⟨⟨⟨Z164,Z3763,Z164,Z164⟩,(R u7 Z1139 7),Z2118,Z2833⟩,⟨⟨Z451,Z3915,Z451,Z451⟩,Z1447,(R u101 Z2320 101),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u7 Z710 7),(R (R Z3992 u48 48) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1630,(R u121 Z2519 121),Z3325⟩,⟨⟨(R u27 Z932 27),Z4101,(R u27 Z932 27),(R u27 Z932 27)⟩,(R u101 Z1889 101),(R u37 Z2710 37),Z3527⟩⟩,⟨⟨⟨Z293,Z3818,Z293,Z293⟩,Z1182,Z2152,Z2881⟩,⟨⟨(R Z515 u43 43),Z3936,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1508,Z2361,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z748 71),Z4011,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1728,Z2568,Z3382⟩,⟨⟨Z993,(R Z4119 u48 48),Z993,Z993⟩,(R u37 Z1913 37),Z2760,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,Z4125,Z1025,Z1025⟩,(R u101 Z1934 101),Z2767⟩,⟨⟨(R u7 Z315 7),Z3825,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1191,(R Z2167 u122 122),Z2886⟩,⟨⟨Z548,(R Z3941 u76 76),Z548,Z548⟩,Z1516,Z2368,(R u121 Z3142 121)⟩,⟨⟨Z764,(R Z4050 u96 96),Z764,Z764⟩,Z1735,(R Z2591 u122 122),Z3390⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3658,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R Z4145 u43 43),Z1076,Z1076⟩,Z2011,Z2792⟩,⟨⟨(R u7 Z341 7),Z3873,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1234 u84 84) u96 96),Z2223,(R u57 Z2921 57)⟩,⟨⟨Z618,(R Z3960 u84 84),Z618,Z618⟩,Z1556,Z2411,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u65 Z840 65),(R Z4067 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1813,Z2645,Z3449⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3712,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1115,Z4167,Z1115,Z1115⟩,(R u57 Z2070 57),Z2810⟩,⟨⟨(R u65 Z415 65),Z3898,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u92 (R u90 Z1328 90) 92),(R u37 Z2287 37),(R u121 Z2942 121)⟩,⟨⟨Z685,Z3979,Z685,Z685⟩,(R (R Z1600 u91 91) u96 96),(R Z2484 u128 128),Z3263⟩,⟨⟨Z897,(R Z4088 u43 43),Z897,Z897⟩,Z1866,Z2676,Z3503⟩⟩,⟨⟨⟨Z259,Z3782,Z259,Z259⟩,(R u7 Z1148 7),Z2126,Z2847⟩,⟨⟨Z473,(R Z3923 u43 43),Z473,Z473⟩,Z1476,Z2336,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨(R u7 Z720 7),(R Z3998 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u37 (R u1 Z1672 1) 37),Z2537,Z3335⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z4107 u48 48),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,(R u101 Z1898 101),(R u101 Z2732 101),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1046 u5 5),Z4131,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 Z1939 101),Z2772⟩,⟨⟨(R u71 Z321 71),Z3829,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1196,Z2201,(R Z2906 u128 128)⟩,⟨⟨Z555,(R Z3947 u76 76),Z555,Z555⟩,(R u90 Z1532 90),Z2372,(R u121 Z3150 121)⟩,⟨⟨(R Z780 u48 48),Z4054,(R Z780 u48 48),(R Z780 u48 48)⟩,Z1753,Z2616,Z3408⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1092,(R Z4149 u48 48),Z1092,Z1092⟩,(R Z2033 u48 48),Z2796⟩,⟨⟨(R u71 Z362 71),Z3877,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 (R u27 Z1251 27) 57),Z2251,(R u57 Z2925 57)⟩,⟨⟨Z628,Z3966,Z628,Z628⟩,(R u27 Z1560 27),Z2418,Z3225⟩,⟨⟨(R u65 Z851 65),(R (R Z4071 u43 43) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1825,Z2650,Z3458⟩⟩,⟨⟨⟨Z155,Z3739,Z155,Z155⟩,Z1124,(R u121 Z2096 121),Z2817⟩,⟨⟨(R u65 Z427 65),Z3902,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u27 Z1358 27),Z2299,(R u57 Z2951 57)⟩,⟨⟨Z699,(R Z3985 u84 84),Z699,Z699⟩,Z1614,Z2488,Z3279⟩,⟨⟨(R u90 Z910 90),Z4092,(R u90 Z910 90),(R u90 Z910 90)⟩,(R u37 Z1873 37),Z2685,Z3510⟩⟩,⟨⟨⟨Z267,Z3787,Z267,Z267⟩,(R u71 Z1165 71),Z2138,Z2858⟩,⟨⟨(R u90 Z485 90),Z3927,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1497,Z2348,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z733 71),Z4004,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u101 (R u65 Z1698 65) 101),Z2560,Z3339⟩,⟨⟨Z980,Z4112,Z980,Z980⟩,(R u37 Z1906 37),(R u101 Z2742 101),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3641,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1054,Z4135,Z1054,Z1054⟩,(R u37 (R u7 Z1962 7) 37),Z2780⟩,⟨⟨(R u71 Z332 71),Z3835,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1201,Z2211,(R Z2911 u128 128)⟩,⟨⟨(R Z569 u28 28),(R Z3951 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1536,Z2376,Z3179⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4058 u48 48),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,Z1760,Z2621,Z3433⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1101,Z4154,Z1101,Z1101⟩,Z2051,Z2800⟩,⟨⟨(R u71 Z367 71),Z3881,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 (R u90 Z1271 90) 121),(R u124 Z2257 124),(R u57 Z2929 57)⟩,⟨⟨(R Z647 u69 69),Z3970,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u27 Z1566 27),Z2434,Z3235⟩,⟨⟨Z864,(R Z4075 u96 96),Z864,Z864⟩,Z1842,Z2657,Z3472⟩⟩,⟨⟨⟨Z159,Z3755,Z159,Z159⟩,Z1129,(R u121 Z2109 121),Z2830⟩,⟨⟨Z440,(R Z3910 u96 96),Z440,Z440⟩,(R (R u27 Z1364 27) u28 28),(R u101 Z2311 101),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z704,(R Z3989 u84 84),Z704,Z704⟩,(R Z1627 u28 28),(R u57 Z2499 57),Z3321⟩,⟨⟨(R u27 Z922 27),Z4096,(R u27 Z922 27),(R u27 Z922 27)⟩,(R u37 Z1880 37),Z2700,Z3519⟩⟩,⟨⟨⟨Z287,Z3806,Z287,Z287⟩,(R u71 Z1172 71),Z2142,Z2862⟩,⟨⟨Z494,Z3931,Z494,Z494⟩,Z1502,Z2356,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z742 71),Z4008,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1724,Z2565,Z3359⟩,⟨⟨Z989,(R Z4116 u43 43),Z989,Z989⟩,(R u37 Z1910 37),Z2754,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3652,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1067,(R (R Z4140 u43 43) u48 48),Z1067,Z1067⟩,(R u101 (R u71 Z1988 71) 101),Z2786⟩,⟨⟨(R u7 Z337 7),Z3854,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1224,Z2219,(R u57 Z2917 57)⟩,⟨⟨Z599,(R Z3955 u76 76),Z599,Z599⟩,Z1546,Z2398,Z3183⟩,⟨⟨(R u1 Z814 1),Z4063,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1765,Z2641,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3696,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1106,Z4160,Z1106,Z1106⟩,Z2057,Z2805⟩,⟨⟨Z386,Z3886,Z386,Z386⟩,(R u92 (R u90 Z1316 90) 92),(R u124 Z2266 124),(R u121 Z2938 121)⟩,⟨⟨Z678,Z3974,Z678,Z678⟩,(R u27 Z1572 27),Z2466,(R Z3259 u128 128)⟩,⟨⟨Z877,Z4080,Z877,Z877⟩,Z1847,Z2666,Z3481⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3775,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u7 Z1141 7),Z2119,Z2834⟩,⟨⟨Z453,Z3916,Z453,Z453⟩,Z1468,(R u101 Z2322 101),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u7 Z713 7),(R Z3993 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1631 u28 28),(R u121 Z2523 121),Z3327⟩,⟨⟨(R u27 Z935 27),Z4102,(R u27 Z935 27),(R u27 Z935 27)⟩,(R u101 Z1890 101),(R u37 Z2712 37),Z3528⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3820,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1183,Z2154,Z2882⟩,⟨⟨Z532,Z3937,Z532,Z532⟩,Z1509,Z2362,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z749 71),Z4012,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1729,Z2579,Z3384⟩,⟨⟨(R Z994 u28 28),Z4120,(R Z994 u28 28),(R Z994 u28 28)⟩,(R u37 Z1915 37),Z2762,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1027,Z4128,Z1027,Z1027⟩,(R u101 Z1936 101),Z2768⟩,⟨⟨(R u7 Z316 7),Z3826,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1193,(R Z2168 u122 122),Z2888⟩,⟨⟨Z550,(R Z3944 u76 76),Z550,Z550⟩,Z1520,Z2369,(R u121 Z3143 121)⟩,⟨⟨Z769,Z4051,Z769,Z769⟩,Z1749,(R Z2592 u122 122),Z3395⟩⟩,⟨⟨⟨Z61,Z3660,Z61,Z61⟩,⟨Z1079,(R Z4146 u43 43),Z1079,Z1079⟩,Z2023,Z2793⟩,⟨⟨(R u7 Z342 7),Z3874,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1235,Z2238,(R u57 Z2922 57)⟩,⟨⟨(R Z620 u5 5),Z3961,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1557,Z2412,(R Z3209 u122 122)⟩,⟨⟨(R u65 Z843 65),(R Z4068 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1814,Z2646,Z3451⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3713,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1118,(R u57 Z2074 57),Z2811⟩,⟨⟨(R u65 Z418 65),(R Z3899 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R u90 Z1339 90) u122 122),(R u37 Z2291 37),(R u121 Z2943 121)⟩,⟨⟨Z689,(R Z3980 u84 84),Z689,Z689⟩,(R (R Z1604 u91 91) u96 96),(R Z2485 u128 128),Z3266⟩,⟨⟨(R u90 Z899 90),(R Z4089 u48 48),(R u90 Z899 90),(R u90 Z899 90)⟩,Z1868,(R u124 Z2678 124),Z3505⟩⟩,⟨⟨⟨Z261,Z3783,Z261,Z261⟩,(R u71 Z1158 71),Z2130,Z2850⟩,⟨⟨(R u90 Z476 90),(R Z3924 u43 43),(R u90 Z476 90),(R u90 Z476 90)⟩,Z1494,Z2339,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R u7 Z722 7),Z4001,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u37 (R u1 Z1677 1) 37),Z2541,Z3336⟩,⟨⟨Z971,Z4108,Z971,Z971⟩,(R u101 Z1901 101),(R u101 Z2734 101),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1047 u5 5),(R Z4132 u43 43),(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R u101 Z1940 101),Z2773⟩,⟨⟨(R u71 Z322 71),Z3830,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1197,Z2203,(R Z2907 u128 128)⟩,⟨⟨Z557,(R Z3948 u76 76),Z557,Z557⟩,(R u90 Z1533 90),Z2373,Z3155⟩,⟨⟨Z788,Z4055,Z788,Z788⟩,Z1754,Z2618,Z3424⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3666,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1097,(R Z4151 u48 48),Z1097,Z1097⟩,(R Z2035 u48 48),Z2797⟩,⟨⟨(R u71 Z364 71),Z3878,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1254 57),(R u124 Z2252 124),(R u57 Z2926 57)⟩,⟨⟨Z631,Z3967,Z631,Z631⟩,Z1562,Z2420,Z3232⟩,⟨⟨(R u65 Z853 65),(R (R Z4072 u48 48) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1831,Z2651,Z3463⟩⟩,⟨⟨⟨Z156,Z3746,Z156,Z156⟩,Z1126,(R u121 Z2100 121),Z2819⟩,⟨⟨(R u65 Z428 65),Z3907,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u27 Z1360 27),(R u101 Z2304 101),(R u57 Z2952 57)⟩,⟨⟨Z701,(R Z3986 u84 84),Z701,Z701⟩,Z1615,(R u57 Z2490 57),Z3317⟩,⟨⟨(R Z913 u84 84),Z4093,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u37 Z1874 37),(R u124 Z2687 124),Z3512⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3789,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1167 71),Z2139,Z2859⟩,⟨⟨(R u90 Z486 90),Z3928,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1498,Z2349,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z736 71),Z4005,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u101 (R u65 Z1703 65) 101),Z2562,Z3341⟩,⟨⟨Z982,Z4113,Z982,Z982⟩,(R u37 Z1907 37),(R u101 Z2745 101),Z3578⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3644,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1056,Z4136,Z1056,Z1056⟩,(R u37 (R u7 Z1971 7) 37),Z2781⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3837,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1202,Z2214,(R u57 Z2914 57)⟩,⟨⟨(R Z570 u28 28),(R (R Z3952 u43 43) u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,(R u90 Z1543 90),Z2377,Z3180⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z4059,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,Z1761,Z2623,Z3434⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1102,Z4156,Z1102,Z1102⟩,Z2053,Z2801⟩,⟨⟨(R u71 Z368 71),Z3882,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1279 121),Z2260,(R u121 Z2935 121)⟩,⟨⟨(R Z651 u69 69),Z3971,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1568,Z2462,Z3236⟩,⟨⟨Z865,(R Z4077 u96 96),Z865,Z865⟩,Z1843,Z2659,Z3475⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,(R u7 Z1135 7),Z2112,Z2831⟩,⟨⟨Z441,Z3913,Z441,Z441⟩,(R (R u27 Z1365 27) u28 28),(R u101 Z2313 101),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z705,(R Z3990 u84 84),Z705,Z705⟩,(R Z1628 u28 28),(R u57 Z2506 57),Z3322⟩,⟨⟨(R u27 Z926 27),Z4099,(R u27 Z926 27),(R u27 Z926 27)⟩,(R u37 Z1882 37),(R u37 Z2703 37),Z3524⟩⟩,⟨⟨⟨Z289,Z3813,Z289,Z289⟩,(R u71 Z1174 71),Z2143,Z2866⟩,⟨⟨(R u27 Z496 27),Z3932,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1503,Z2358,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z745 71),(R Z4009 u43 43),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1726,Z2566,Z3372⟩,⟨⟨(R Z991 u28 28),(R Z4117 u43 43),(R Z991 u28 28),(R Z991 u28 28)⟩,(R u37 Z1911 37),Z2755,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3653,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u69 69),(R Z4141 u43 43),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u101 (R u71 Z1997 71) 101),Z2788⟩,⟨⟨(R u7 Z338 7),Z3861,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1229 u84 84) u96 96),Z2220,(R u57 Z2918 57)⟩,⟨⟨Z602,(R Z3956 u76 76),Z602,Z602⟩,(R Z1550 u96 96),(R (R Z2404 u43 43) u48 48),Z3184⟩,⟨⟨(R u1 Z817 1),Z4064,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1787 u43 43),Z2642,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3707,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,Z4161,Z1108,Z1108⟩,Z2058,Z2806⟩,⟨⟨Z387,(R Z3895 u76 76),Z387,Z387⟩,(R u92 (R u90 Z1317 90) 92),(R Z2271 u76 76),(R u121 Z2939 121)⟩,⟨⟨Z679,Z3975,Z679,Z679⟩,Z1577,Z2468,(R Z3260 u128 128)⟩,⟨⟨Z880,Z4085,Z880,Z880⟩,Z1850,(R Z2668 u60 60),Z3483⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3776,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u7 Z1143 7),Z2121,Z2837⟩,⟨⟨Z455,Z3920,Z455,Z455⟩,Z1469,Z2325,(R u121 Z3036 121)⟩,⟨⟨(R u7 Z714 7),(R Z3994 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1632 u28 28),(R u121 Z2525 121),Z3328⟩,⟨⟨Z940,Z4103,Z940,Z940⟩,(R u101 Z1891 101),(R u37 Z2716 37),Z3530⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3821,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1184,Z2161,Z2883⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z3938,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,Z1510,Z2365,(R u121 Z3136 121)⟩,⟨⟨(R u71 Z751 71),Z4013,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1730,Z2583,Z3385⟩,⟨⟨(R Z995 u28 28),Z4121,(R Z995 u28 28),(R Z995 u28 28)⟩,Z1931,Z2764,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1028,Z4129,Z1028,Z1028⟩,(R u101 Z1937 101),Z2770⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3827,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1194,(R Z2169 u122 122),Z2892⟩,⟨⟨Z551,(R (R Z3945 u76 76) u96 96),Z551,Z551⟩,(R Z1525 u26 26),Z2370,(R u121 Z3144 121)⟩,⟨⟨Z770,Z4052,Z770,Z770⟩,Z1750,(R Z2593 u122 122),Z3401⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1083,(R Z4147 u48 48),Z1083,Z1083⟩,Z2030,Z2794⟩,⟨⟨(R u7 Z343 7),Z3875,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 (R u27 Z1248 27) 57),(R (R (R Z2244 u43 43) u48 48) u60 60),(R u57 Z2923 57)⟩,⟨⟨(R Z621 u5 5),Z3964,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u27 Z1558 27),Z2414,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u65 Z847 65),(R Z4069 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1817,Z2647,Z3452⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3715,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1121,(R u57 Z2083 57),Z2813⟩,⟨⟨(R u65 Z422 65),(R Z3900 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u27 Z1353 27),(R u37 Z2294 37),(R u121 Z2944 121)⟩,⟨⟨Z691,(R Z3983 u84 84),Z691,Z691⟩,Z1609,(R Z2486 u128 128),Z3268⟩,⟨⟨(R u90 Z907 90),(R Z4090 u48 48),(R u90 Z907 90),(R u90 Z907 90)⟩,Z1869,(R u124 Z2681 124),Z3508⟩⟩,⟨⟨⟨Z264,Z3784,Z264,Z264⟩,(R u71 Z1161 71),Z2132,Z2855⟩,⟨⟨(R u90 Z483 90),(R Z3925 u48 48),(R u90 Z483 90),(R u90 Z483 90)⟩,Z1495,Z2346,(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨(R u7 Z723 7),(R Z4002 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u37 (R u1 Z1678 1) 37),Z2551,Z3337⟩,⟨⟨Z973,Z4109,Z973,Z973⟩,(R u101 (R Z1904 u69 69) 101),(R u101 Z2736 101),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1050,(R Z4133 u48 48),Z1050,Z1050⟩,(R u101 Z1941 101),Z2776⟩,⟨⟨(R u71 Z330 71),Z3832,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1199,Z2207,(R Z2909 u128 128)⟩,⟨⟨Z564,(R Z3949 u76 76),Z564,Z564⟩,Z1534,Z2374,Z3158⟩,⟨⟨Z799,Z4056,Z799,Z799⟩,Z1755,Z2619,Z3427⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1098,(R Z4152 u48 48),Z1098,Z1098⟩,(R Z2036 u48 48),Z2798⟩,⟨⟨(R u71 Z365 71),Z3879,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 (R u90 Z1268 90) 121),Z2254,(R u57 Z2927 57)⟩,⟨⟨Z635,Z3968,Z635,Z635⟩,(R u27 Z1564 27),Z2430,Z3233⟩,⟨⟨(R u65 Z856 65),(R Z4073 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1836,Z2653,Z3469⟩⟩,⟨⟨⟨Z157,Z3752,Z157,Z157⟩,Z1127,(R u121 Z2102 121),Z2824⟩,⟨⟨(R u65 Z431 65),Z3908,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R u27 Z1362 27) u28 28),(R u101 Z2307 101),(R u57 Z2954 57)⟩,⟨⟨Z702,(R Z3987 u84 84),Z702,Z702⟩,Z1616,(R u57 Z2493 57),Z3318⟩,⟨⟨Z917,Z4094,Z917,Z917⟩,(R u37 Z1876 37),(R u124 Z2690 124),Z3514⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3792,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1169 71),Z2140,Z2860⟩,⟨⟨(R Z488 u76 76),Z3929,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1499,(R Z2351 u48 48),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z739 71),Z4006,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u101 (R u65 Z1704 65) 101),Z2563,Z3351⟩,⟨⟨Z983,Z4114,Z983,Z983⟩,(R u37 Z1908 37),Z2748,Z3579⟩⟩⟩,⟨⟨⟨⟨Z35,Z3645,Z35,Z35⟩,⟨Z1058,Z4138,Z1058,Z1058⟩,(R u37 (R u7 Z1973 7) 37),Z2783⟩,⟨⟨Z334,Z3840,Z334,Z334⟩,Z1205,Z2217,(R u57 Z2915 57)⟩,⟨⟨(R Z571 u28 28),(R (R Z3953 u48 48) u76 76),(R Z571 u28 28),(R Z571 u28 28)⟩,(R u90 Z1544 90),Z2380,Z3181⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4060,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,Z1762,Z2626,Z3436⟩⟩,⟨⟨⟨Z87,Z3690,Z87,Z87⟩,⟨Z1103,Z4157,Z1103,Z1103⟩,Z2054,Z2802⟩,⟨⟨(R u71 Z369 71),Z3883,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1280 121),(R u124 Z2261 124),(R u121 Z2936 121)⟩,⟨⟨Z652,(R Z3972 u43 43),Z652,Z652⟩,Z1569,Z2463,Z3257⟩,⟨⟨Z868,(R Z4078 u96 96),Z868,Z868⟩,Z1844,Z2660,Z3477⟩⟩,⟨⟨⟨Z163,Z3757,Z163,Z163⟩,(R u7 Z1137 7),Z2117,Z2832⟩,⟨⟨Z444,Z3914,Z444,Z444⟩,(R (R u27 Z1366 27) u28 28),(R u101 Z2317 101),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u7 Z707 7),(R (R Z3991 u43 43) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1629 u28 28),(R u121 Z2516 121),Z3324⟩,⟨⟨(R u27 Z928 27),Z4100,(R u27 Z928 27),(R u27 Z928 27)⟩,(R u37 (R Z1888 u5 5) 37),(R u37 Z2706 37),Z3525⟩⟩,⟨⟨⟨Z290,Z3816,Z290,Z290⟩,(R u71 Z1175 71),Z2145,Z2880⟩,⟨⟨(R u27 Z499 27),Z3935,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1504,Z2359,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z746 71),(R Z4010 u48 48),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1727,Z2567,Z3373⟩,⟨⟨(R Z992 u28 28),(R Z4118 u48 48),(R Z992 u28 28),(R Z992 u28 28)⟩,(R u37 Z1912 37),Z2758,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3654,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1072 u69 69),(R Z4142 u43 43),(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 (R u71 Z1999 71) 101),Z2790⟩,⟨⟨(R u7 Z339 7),Z3866,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1230 u84 84) u96 96),Z2221,(R u57 Z2919 57)⟩,⟨⟨Z605,(R Z3958 u76 76),Z605,Z605⟩,Z1553,(R (R Z2407 u43 43) u48 48),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u1 Z823 1),(R Z4065 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1791 u43 43),Z2643,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3708,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1109,Z4163,Z1109,Z1109⟩,Z2060,Z2807⟩,⟨⟨(R u1 Z398 1),(R Z3896 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 (R u90 Z1325 90) 92),(R u37 Z2278 37),(R u121 Z2940 121)⟩,⟨⟨Z680,Z3976,Z680,Z680⟩,Z1594,(R Z2482 u128 128),(R Z3261 u128 128)⟩,⟨⟨Z883,Z4086,Z883,Z883⟩,Z1864,Z2674,Z3485⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3778,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R u7 Z1145 7),Z2122,Z2841⟩,⟨⟨Z458,Z3921,Z458,Z458⟩,Z1470,Z2329,(R u121 Z3037 121)⟩,⟨⟨(R u7 Z716 7),(R Z3995 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1659,(R u121 Z2529 121),Z3331⟩,⟨⟨Z956,Z4105,Z956,Z956⟩,(R u101 Z1892 101),Z2722,Z3531⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3823,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1187,(R Z2164 u122 122),Z2884⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z3939 u76 76),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,Z1514,Z2366,(R u121 Z3137 121)⟩,⟨⟨Z758,Z4015,Z758,Z758⟩,Z1732,(R Z2588 u122 122),Z3386⟩,⟨⟨(R Z996 u28 28),Z4122,(R Z996 u28 28),(R Z996 u28 28)⟩,(R u101 Z1932 101),Z2765,Z3610⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462735 ok2462735)
