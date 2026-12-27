import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2446757 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1466419) (lf 139103053717661) (lf 3416479)) (node (lf 1220629) (lf 1564859) (lf 1071983720075411622) (lf 3539301)) (node (lf 12013838499) (lf 8560226109437932765320) (lf 139104396091621) (lf 126454307012636)) (node (lf 8560118009301034123400) (lf 102762974726246480931749908) (lf 958565) (lf 15302418532))) (node (node (lf 13221666949) (lf 93091568025198314593337364) (lf 123710025212113) (lf 3359011)) (node (lf 117110136283269) (lf 12752126112) (lf 57731139051561) (lf 3539321)) (node (lf 55528894341157) (lf 1053962173398220994) (lf 132507192090855) (lf 138549740404776)) (node (lf 1053944579064430763) (lf 122060287918278) (lf 8389615675) (lf 139651399532616))) (node (node (lf 109962438189188) (lf 3825639465) (lf 15772459235) (lf 3359035)) (node (lf 12483526811) (lf 55531042021381) (lf 1049465172316979368) (lf 15301640199)) (node (lf 125906229502117) (lf 647239) (lf 132507192107241) (lf 12080144436)) (node (lf 3288719399) (lf 123159866671304) (lf 114852565098911132447113276) (lf 126458065109076))) (node (node (lf 1695889) (lf 1126004372998013082) (lf 1062977070778040516) (lf 3195211)) (node (lf 990879889489035404) (lf 8412670172895966150788) (lf 59930565189677) (lf 15435874328)) (node (lf 15503532199) (lf 132506252353681) (lf 974899) (lf 13893058618)) (node (lf 97318524526761) (lf 51132995575837) (lf 8523849841) (lf 138554572243056)))) (node (node (node (lf 13020446852) (lf 3959840803) (lf 9298167940976811344028) (lf 3547567)) (node (lf 46732801122323) (lf 2089151) (lf 57731273498697) (lf 3539303)) (node (lf 15235113123) (lf 647245) (lf 139104396091565) (lf 94569274638376)) (node (lf 32438613270563) (lf 121510599237829) (lf 8389566549) (lf 16912449603))) (node (node (lf 581639) (lf 101167217918116) (lf 123709890896033) (lf 3457321)) (node (lf 116560313360516) (lf 581699) (lf 7047028777) (lf 3391869)) (node (lf 99517145063587) (lf 14027432133) (lf 132507192058031) (lf 13087637548)) (node (lf 90673421238059478307602444) (lf 53332287332377) (lf 16980599019) (lf 15034081376))) (node (node (lf 9887797121270329483268) (lf 12416622761) (lf 15772442787) (lf 3547567)) (node (lf 51131384602653) (lf 125907840344261) (lf 7449960491) (lf 10469212184)) (node (lf 8412490009117514285188) (lf 1827023) (lf 1085498367919587536) (lf 13893009460)) (node (lf 12819243183) (lf 14967087323) (lf 16980590812) (lf 125359358771296))) (node (node (lf 3288604689) (lf 33539064504349) (lf 1062977070777794724) (lf 3424597)) (node (lf 18143888220177) (lf 1035941177416278210) (lf 62129722662957) (lf 92369446043676)) (node (lf 1384489) (lf 6107603027) (lf 811091) (lf 126456320278586)) (node (lf 132503030849705) (lf 123709890977949) (lf 8523751521) (lf 132503030849705)))) (node (node (node (lf 4630683653) (lf 12148170915) (lf 1826911) (lf 3326223)) (node (lf 29138736029701) (lf 140200551866543) (lf 7047274569) (lf 3482023)) (node (lf 55528357404707) (lf 1695949) (lf 130307497500845) (lf 109962437656616)) (node (lf 129204361732267) (lf 990910679573217428) (lf 7852433461) (lf 13422420040))) (node (node (lf 40134926082057) (lf 101167217803412) (lf 1013431976446263456) (lf 3244337)) (node (lf 10330573028832560971784) (lf 1630403) (lf 132506789404873) (lf 3539325)) (node (lf 125906229436579) (lf 14832738501) (lf 140203773452463) (lf 116559775957036)) (node (lf 130303739125925) (lf 6510288969) (lf 17114816731) (lf 16107044943))) (node (node (lf 112710479093893) (lf 94905178124558541550665770) (lf 107598678076773038304280612) (lf 3211591)) (node (lf 88521223397517) (lf 125907571875973) (lf 15906726059) (lf 12482723864)) (node (lf 56627600613411) (lf 132505178579145) (lf 1085497268139327664) (lf 126455917625396)) (node (lf 12819226791) (lf 14967070875) (lf 8523735103) (lf 139653010145376))) (node (node (lf 10805715081) (lf 68723570860061) (lf 108203214755541699262988326) (lf 3359067)) (node (lf 123705863938193) (lf 99135754527527676485877828) (lf 59930162339885) (lf 10469531676)) (node (lf 89464347826474012186542088) (lf 1794259) (lf 2056419) (lf 13423370312)) (node (lf 11879686289) (lf 123709890928845) (lf 925793) (lf 11879686289)))) (node (node (node (lf 13221568645) (lf 1482805) (lf 17114587355) (lf 3490073)) (node (lf 46732801187861) (lf 12416589985) (lf 62129454227529) (lf 3408249)) (node (lf 55528357437477) (lf 1794255) (lf 9298226494919463764140) (lf 123156577386536)) (node (lf 102816082649251) (lf 14967054535) (lf 974953) (lf 125357748158536))) (node (node (lf 110512261111941) (lf 1564839) (lf 7181475939) (lf 3424565)) (node (lf 32437673631771) (lf 55531042054213) (lf 132506789388457) (lf 12482723847)) (node (lf 99517145063557) (lf 14832738445) (lf 9372022478413690945710) (lf 131952938975276)) (node (lf 1062946280693907596) (lf 15101272277) (lf 2072701) (lf 17046683727))) (node (node (lf 647199) (lf 138001260044443) (lf 128108474425541) (lf 3457353)) (node (lf 88521223348365) (lf 8412670172896167502018) (lf 9224444023324234498218) (lf 1695768)) (node (lf 11342766243) (lf 132505178579089) (lf 958547) (lf 12482797626)) (node (lf 1450033) (lf 68725718605909) (lf 140204511707326) (lf 139653278580836))) (node (node (lf 14027071633) (lf 68723570745373) (lf 1071984270166999238) (lf 3391845)) (node (lf 1335331) (lf 128106595147973) (lf 132507057873069) (lf 13892812828)) (node (lf 6789194545579406164104) (lf 102762974726248130400632900) (lf 1859763) (lf 14228676692)) (node (lf 16174686377) (lf 123709890863261) (lf 3227907) (lf 16174686377))))) (node (node (node (node (lf 1335429) (lf 3959857203) (lf 139103053652125) (lf 3449251)) (node (lf 29138736029715) (lf 12819325103) (lf 1908841) (lf 3359079)) (node (lf 15235063971) (lf 8560262138234951729288) (lf 132507057823949) (lf 131951865233436)) (node (lf 8560118009301034107016) (lf 102762974726248130400518164) (lf 958549) (lf 15436636262))) (node (node (lf 13221798021) (lf 93091568007182266614972436) (lf 123710025212065) (lf 3522851)) (node (lf 98966516703364) (lf 104465954111648) (lf 7584161865) (lf 3187075)) (node (lf 55528357404677) (lf 1679437) (lf 140203907735787) (lf 139649252048936)) (node (lf 1053944579064422562) (lf 1777753) (lf 8523833403) (lf 14227767375))) (node (node (lf 1155085) (lf 3825639449) (lf 15369789603) (lf 3244349)) (node (lf 14631010459) (lf 97926090784102505085681668) (lf 1080992019110232232) (lf 16107044871)) (node (lf 125905692565637) (lf 909391) (lf 132507192107217) (lf 13087703092)) (node (lf 7449485359) (lf 1794139) (lf 139105067180253) (lf 131955623329876))) (node (node (lf 1695919) (lf 1126002723126591642) (lf 1062977070778040484) (lf 3244363)) (node (lf 1318945) (lf 1630279) (lf 68726792478765) (lf 16107044888)) (node (lf 11745419427) (lf 8265082710607389065360) (lf 1007715) (lf 116560715481146)) (node (lf 11879702701) (lf 68725718556701) (lf 8523849825) (lf 139654083887216)))) (node (node (node (lf 1089541) (lf 3959840787) (lf 9298167940976811278492) (lf 3211529)) (node (lf 15944596496389) (lf 17114325167) (lf 57731273498665) (lf 3162479)) (node (lf 8338730055520019054755) (lf 745551) (lf 132507057627309) (lf 98967321215016)) (node (lf 58827831877675) (lf 119311307415701) (lf 8389566517) (lf 16913031292))) (node (node (lf 1122313) (lf 101167217918100) (lf 1013431976714764496) (lf 3522857)) (node (lf 10330428900450345582600) (lf 680003) (lf 132506789404901) (lf 3416479)) (node (lf 125905424130211) (lf 14832771277) (lf 140203907735727) (lf 109962706092076)) (node (lf 97318390292645) (lf 5973385289) (lf 16980599003) (lf 15301640271))) (node (node (lf 95117487743109) (lf 1515689) (lf 8634112179769926238370) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 112713432342661) (lf 16040960235) (lf 11274616856)) (node (lf 8412526037914533249156) (lf 1958095) (lf 1085498367919587504) (lf 116560312827956)) (node (lf 16040468655) (lf 14832853203) (lf 139105000063196) (lf 126458870415456))) (node (node (lf 10805715085) (lf 68723570860085) (lf 1892455) (lf 3473749)) (node (lf 53328528777241) (lf 1646665) (lf 68727060930605) (lf 94568469331996)) (node (lf 22542605918217) (lf 5704933395) (lf 811059) (lf 131953878499386)) (node (lf 16174686383) (lf 139103053766869) (lf 1024113) (lf 16174686383)))) (node (node (node (lf 4630814725) (lf 1532083) (lf 15101321435) (lf 3490067)) (node (lf 46730922074117) (lf 17114325167) (lf 7047274537) (lf 3391859)) (node (lf 55528894275619) (lf 1679555) (lf 139104127393965) (lf 11274936360)) (node (lf 102815948431523) (lf 972894631594852500) (lf 1040503) (lf 13893173320))) (node (node (lf 79790579942186610048679940) (lf 12819308711) (lf 1013430876934635680) (lf 3326257)) (node (lf 10330573028833030774792) (lf 1728707) (lf 132506789404841) (lf 3383707)) (node (lf 99517413531813) (lf 15906480325) (lf 9372026984762366017742) (lf 123156845821996)) (node (lf 792728653582860428) (lf 53332287234073) (lf 17114816699) (lf 16107823216))) (node (node (lf 112711552966797) (lf 94905178124558541550665754) (lf 107598382910851810972958756) (lf 3342663)) (node (lf 121506840682651) (lf 125908377247941) (lf 16040943843) (lf 1597464)) (node (lf 56628003282983) (lf 114912724066449) (lf 974965) (lf 131953475846196)) (node (lf 16040452263) (lf 9224371956933029675162) (lf 140204578824415) (lf 126459138850916))) (node (node (lf 11879456905) (lf 33538661785629) (lf 108203214782563847118569510) (lf 3490145)) (node (lf 15100813469) (lf 99135754527527676485877768) (lf 68726792233005) (lf 13087506460)) (node (lf 89464347826477860678582280) (lf 1744981) (lf 2056403) (lf 647235)) (node (lf 16174686381) (lf 139103322218709) (lf 3162371) (lf 16174686381)))) (node (node (node (lf 10000375941) (lf 33538661834773) (lf 1144037465621479630) (lf 3522841)) (node (lf 99516339626117) (lf 104465954111648) (lf 62129454227497) (lf 3449251)) (node (lf 55528894308389) (lf 1925327) (lf 1957999) (lf 125355600674856)) (node (lf 129205167055019) (lf 1827033) (lf 860249) (lf 126457259802696))) (node (node (lf 110512261177481) (lf 104465954128038) (lf 6778806307) (lf 3473717)) (node (lf 32437539397651) (lf 55530236715013) (lf 128108474212521) (lf 647175)) (node (lf 125906229469349) (lf 15906480269) (lf 1974385) (lf 138550008840236)) (node (lf 1062944631225090188) (lf 14564368585) (lf 8389501021) (lf 17047347326))) (node (node (lf 647215) (lf 855786745484361882) (lf 130307766132901) (lf 3490121)) (node (lf 720662262378037388) (lf 7822338331541218279556) (lf 1941613) (lf 14227767320)) (node (lf 127004935774371) (lf 132506252353737) (lf 958515) (lf 13087752250)) (node (lf 26941055115281) (lf 51133398294557) (lf 140204511576254) (lf 131956831289446))) (node (node (lf 14027202705) (lf 11658900734477227884572) (lf 1071984270166999206) (lf 3424613)) (node (lf 87650737709102135901454371) (lf 128107668906181) (lf 139104127639781) (lf 116558702215196)) (node (lf 8560118009301034123428) (lf 102762089264516544363790356) (lf 1728691) (lf 15033172035)) (node (lf 132503030800529) (lf 139103322218653) (lf 3252619) (lf 132503030800529))))) (node (node (node (node (lf 1597573) (lf 3557187619) (lf 9298167940976811344076) (lf 3482023)) (node (lf 46730922074131) (lf 17114325179) (lf 62129454243941) (lf 3408231)) (node (lf 11476983971) (lf 8560262142083443769480) (lf 132507057823917) (lf 138548935098396)) (node (lf 1400875) (lf 121510330785989) (lf 958517) (lf 16107044931))) (node (node (lf 73735) (lf 93091568025196665124454420) (lf 123710025113761) (lf 3211559)) (node (lf 116558702747780) (lf 12349472928) (lf 7584161833) (lf 3219847)) (node (lf 55528894275589) (lf 6241755205) (lf 132507192090799) (lf 98967589650476)) (node (lf 1417261) (lf 53332287332425) (lf 8255135803) (lf 14228774996))) (node (node (lf 24740957888517) (lf 3825541145) (lf 15772475619) (lf 3162431)) (node (lf 14631256219) (lf 97926681079912863791333380) (lf 1080992018976014504) (lf 16912449543)) (node (lf 125906229436549) (lf 1712335) (lf 132507192107185) (lf 109963242962996)) (node (lf 7449468967) (lf 6376104027) (lf 139105000063196) (lf 138552693194836))) (node (node (lf 13825851536) (lf 9224227823600260169882) (lf 1044961022799544484) (lf 3342667)) (node (lf 18144022470681) (lf 12027628456416746422278) (lf 68727060930661) (lf 16912449560)) (node (lf 15503515811) (lf 8855446076609906966672) (lf 1007699) (lf 123157785346106)) (node (lf 132503030849709) (lf 123709890978005) (lf 1040497) (lf 139654889193596)))) (node (node (node (lf 4630585349) (lf 1482931) (lf 9298154428528259072156) (lf 3178765)) (node (lf 29139004497941) (lf 12819325103) (lf 7584161895) (lf 3408241)) (node (lf 1351717) (lf 876623) (lf 139104127590605) (lf 102265856147496)) (node (lf 96218878664867) (lf 121510330671253) (lf 7852564565) (lf 17046683715))) (node (node (lf 22541666164741) (lf 828761849185206420) (lf 1013431976714764448) (lf 3457325)) (node (lf 10330573015638421438472) (lf 811075) (lf 128108608659657) (lf 3441021)) (node (lf 99517413499043) (lf 15906513101) (lf 140203773485287) (lf 11543371820)) (node (lf 130304007577771) (lf 48933972287513) (lf 16980598971) (lf 15302516836))) (node (node (lf 95118293082253) (lf 12416622761) (lf 1876069) (lf 3227973)) (node (lf 85837127663781805736230924) (lf 125908377215173) (lf 15906726115) (lf 11543085080)) (node (lf 8412526040113556504708) (lf 1712209) (lf 1085498367919390896) (lf 123157382692916)) (node (lf 11745452199) (lf 16846135515) (lf 16980476124) (lf 131956428636256))) (node (node (lf 11879456909) (lf 33539064438813) (lf 108203214782563847118798918) (lf 3490133)) (node (lf 53328528744465) (lf 44535120437257) (lf 68726792429645) (lf 98966515908636)) (node (lf 89462576903014139050622984) (lf 1745107) (lf 679987) (lf 138550948364346)) (node (lf 11879686313) (lf 121510733455517) (lf 1024097) (lf 11879686313)))) (node (node (node (lf 10000343173) (lf 1466531) (lf 140202833862875) (lf 3408153)) (node (lf 46732801155093) (lf 12819308721) (lf 57731273269289) (lf 3252619)) (node (lf 29140078370853) (lf 1794253) (lf 8855504637150434525356) (lf 13892911144)) (node (lf 129204227498147) (lf 990909030104334484) (lf 974951) (lf 116561655005256))) (node (node (lf 92918464454789) (lf 1564857) (lf 1859683) (lf 3375413)) (node (lf 84628054252200188107194376) (lf 1859779) (lf 128108608430249) (lf 10469212167)) (node (lf 95119098552453) (lf 13758931085) (lf 8855513644349823500462) (lf 125355869110316)) (node (lf 1062946280693907620) (lf 6510288921) (lf 16846250171) (lf 16912449615))) (node (node (lf 918820095555379332) (lf 105015911211163) (lf 107598678058756990325784612) (lf 3375433)) (node (lf 86322065875085) (lf 125907840311429) (lf 16846282987) (lf 13422362648)) (node (lf 10846892702916925472774) (lf 132506252353741) (lf 1007733) (lf 138550545711156)) (node (lf 16040583343) (lf 1810525) (lf 140203773386943) (lf 131956697071716))) (node (node (lf 14026940553) (lf 68723570810925) (lf 131407277777063) (lf 3514795)) (node (lf 15100813457) (lf 99135754527527676485861384) (lf 132507057873125) (lf 109961632350236)) (node (lf 89464347826477860678565896) (lf 46734814781461) (lf 2056371) (lf 1597519)) (node (lf 132503030833297) (lf 123709890928797) (lf 3187075) (lf 132503030833297)))) (node (node (node (lf 13221601413) (lf 93089501971846011145191444) (lf 1843297) (lf 3490077)) (node (lf 117108525670533) (lf 12752191664) (lf 7047258185) (lf 3473785)) (node (lf 55528088969221) (lf 1794243) (lf 69826572574823) (lf 126455112319016)) (node (lf 129205167022243) (lf 1777863) (lf 13872483031964266987576) (lf 131954818023496))) (node (node (lf 92368641532036) (lf 1515577) (lf 6913024035) (lf 3506485)) (node (lf 50031738724379) (lf 55531042086981) (lf 132506789159081) (lf 14227767303)) (node (lf 125905424130181) (lf 8707854109071898083468) (lf 62129856946225) (lf 139649520484396)) (node (lf 1062946280693858444) (lf 15101272265) (lf 8389369917) (lf 123159530176596))) (node (node (lf 9961593105864873607174) (lf 1126004372998078634) (lf 128108474179749) (lf 3539273)) (node (lf 990879889489084556) (lf 8412634141899923931268) (lf 62129722712165) (lf 15033171992)) (node (lf 11745435815) (lf 123709085524113) (lf 974947) (lf 109963645616186)) (node (lf 62125695672361) (lf 68725987057749) (lf 140203706269886) (lf 138553901154406))) (node (node (lf 7674638256168252833928) (lf 1564735) (lf 1044962122311188646) (lf 3457381)) (node (lf 11208532131) (lf 8560262142083443769540) (lf 130307900350637) (lf 123155772080156)) (node (lf 8560081976655523119240) (lf 102762974726248130400632852) (lf 137454121795762) (lf 15033983072)) (node (lf 16174686353) (lf 139103053717709) (lf 3326211) (lf 16174686353))))) (node (node (node (node (lf 1597603) (lf 3557187603) (lf 8265136760400524181660) (lf 3514795)) (node (lf 46731190509587) (lf 1564847) (lf 7047274597) (lf 3506535)) (node (lf 12013887651) (lf 8560262142083443753096) (lf 139104396091597) (lf 139648446742556)) (node (lf 32438747504683) (lf 117112149942421) (lf 8389566565) (lf 16107724912))) (node (node (lf 319495) (lf 93091568025198314593222676) (lf 123709890961617) (lf 3408169)) (node (lf 116560313417877) (lf 565315) (lf 62129453998121) (lf 3375485)) (node (lf 95119098552483) (lf 7315497029) (lf 140203907735783) (lf 102266124582956)) (node (lf 90673421238059478307651620) (lf 6510288981) (lf 17114833147) (lf 15033172047))) (node (node (lf 42334217805837) (lf 1515701) (lf 15504007331) (lf 3350935)) (node (lf 1286173) (lf 117111747322053) (lf 1925227) (lf 17046683655)) (node (lf 6641602578041397330052) (lf 1695943) (lf 132507192074417) (lf 12080242740)) (node (lf 11879702695) (lf 104576584825608357357961242) (lf 16980590828) (lf 139652204838996))) (node (node (lf 1187857) (lf 33539064504365) (lf 1062975421309026468) (lf 3391829)) (node (lf 53328528793625) (lf 15503794375) (lf 62129722662989) (lf 17046683672)) (node (lf 15503581351) (lf 1728595) (lf 1007667) (lf 125356808634426)) (node (lf 11879702697) (lf 139103322218715) (lf 1040481) (lf 11879702697)))) (node (node (node (lf 2483200005) (lf 12550840499) (lf 9298167940976408625308) (lf 3211535)) (node (lf 46731190542357) (lf 17114325179) (lf 62129454243881) (lf 3457393)) (node (lf 55528088969251) (lf 12175328519692063703106) (lf 139104127590573) (lf 13087604776)) (node (lf 102816082665643) (lf 990910679573217476) (lf 7852564533) (lf 17047249022))) (node (node (lf 22541666230281) (lf 99517749035156) (lf 1013431976714698912) (lf 3211569)) (node (lf 10330573028833030774804) (lf 1614019) (lf 128108608659625) (lf 3473789)) (node (lf 125905692565667) (lf 14027432077) (lf 140203773485231) (lf 13892943916)) (node (lf 95119232770189) (lf 5973385241) (lf 17114816747) (lf 15436734566))) (node (node (lf 95118293049477) (lf 1531963) (lf 107598678076773038304280644) (lf 3342661)) (node (lf 88521223397525) (lf 117111478853765) (lf 16846266603) (lf 12080021528)) (node (lf 1368103) (lf 123709085556937) (lf 1085498367650955440) (lf 125356405981236)) (node (lf 16040452267) (lf 14832853147) (lf 2089087) (lf 138553498501216))) (node (node (lf 14026940557) (lf 68723570860077) (lf 108203214782563847118798886) (lf 3539285)) (node (lf 10805813393) (lf 57729259970569) (lf 68726792429613) (lf 102265050841116)) (node (lf 89464347826477860678582308) (lf 14698586323) (lf 111830139851395718072385586) (lf 139650460008506)) (node (lf 132503030833321) (lf 139103053766813) (lf 8389533793) (lf 132503030833321)))) (node (node (node (lf 11074084997) (lf 12550824099) (lf 17114603743) (lf 3473689)) (node (lf 46731190509573) (lf 12819308705) (lf 7584161893) (lf 3375481)) (node (lf 24741763391493) (lf 1925325) (lf 9298240007368015970476) (lf 116559507521576)) (node (lf 129205167038635) (lf 990910679573102740) (lf 8523800679) (lf 123158724870216))) (node (node (lf 110510650499205) (lf 1515687) (lf 6913040483) (lf 3391797)) (node (lf 1269787) (lf 1613893) (lf 132506789388489) (lf 12080021511)) (node (lf 125905692598437) (lf 15906611405) (lf 9372026984762365821102) (lf 126455380754476)) (node (lf 8707655931444491223180) (lf 5973286937) (lf 16846119099) (lf 16913129596))) (node (node (lf 647185) (lf 102816351084699) (lf 107598678076773038304034852) (lf 3408201)) (node (lf 121506572230805) (lf 125908377182341) (lf 16040943787) (lf 647192)) (node (lf 96218610196643) (lf 123709085556881) (lf 958563) (lf 139650057355316)) (node (lf 8781505959783715651750) (lf 53332555817045) (lf 140204511707358) (lf 138553766936676))) (node (node (lf 11879587985) (lf 68723570810909) (lf 131407143297191) (lf 3375461)) (node (lf 123156108116112) (lf 114912455614661) (lf 139104396091627) (lf 10469629980)) (node (lf 128105521160329) (lf 51133264076869) (lf 1859795) (lf 1695939)) (node (lf 11879653521) (lf 139103322218701) (lf 3195139) (lf 11879653521)))) (node (node (node (lf 11074183301) (lf 93091568025198314593337380) (lf 106389051217826615441096736) (lf 3522845)) (node (lf 117110136348821) (lf 12752191648) (lf 7047258153) (lf 3506553)) (node (lf 29140078338053) (lf 1925339) (lf 110621361578709332567638062) (lf 131952670539816)) (node (lf 1053937981860438178) (lf 1827015) (lf 2056315) (lf 138551887888456))) (node (node (lf 109960827576452) (lf 31339638497305) (lf 15504023779) (lf 3522869)) (node (lf 120409073885339) (lf 46734412128261) (lf 1080992019110461608) (lf 15033171975)) (node (lf 99517413499013) (lf 663631) (lf 111225344864161882050265136) (lf 102266661453876)) (node (lf 1433647) (lf 123709622493385) (lf 68726792364093) (lf 125358553464916))) (node (node (lf 1433745) (lf 1126004372998078618) (lf 130307497435301) (lf 3162443)) (node (lf 990878240020267148) (lf 8412670170696942895236) (lf 68726792478821) (lf 15301640216)) (node (lf 127005338443943) (lf 132505178546321) (lf 974931) (lf 12482895930)) (node (lf 11216124826914795126800) (lf 53332555767837) (lf 1040509) (lf 139653412798566))) (node (node (lf 10109185075051814354963) (lf 1432213954964602910) (lf 1071984270166769830) (lf 3506533)) (node (lf 11476967587) (lf 7969930299079227113608) (lf 139104127639725) (lf 125354795368476)) (node (lf 8560118005452542083208) (lf 102762974708232082422267924) (lf 1024117) (lf 15301640259)) (node (lf 8855234388183685070992) (lf 121510330736797) (lf 3350935) (lf 8855234388183685070992))))))
set_option maxRecDepth 524288 in
private def p2446757 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20042c186fb0b021bfc2bf87050b0a1bb437c86f3122a119c2b88577088621344238394922b20042c186fb0b021bfc2bf87050df21bcc48a491786de0e5248ac4fb0a1a0c8440589118b56172247dc43f059a12b423248e9827a0b5c23248018de61be4400848311d21bf447d86f509461c0c2488701093a1bfc4888355122a1c1c25486e90bbe07e438285010a96148440383210b56171248ac5270fe6105c2eb4913882610aa488c80111f61bd42488701093a1bfc251870309521ba424186f903f2242c2a887070a02243e2ef870491f723a437e83bd11f5242e293890791c6153a47dc80111f6241c381848d05ce1c02483c80111d21bf41ad89070df2238a483c4830df21bcc2a785510996242c38084870dfe140c28083210e0a104c2ef84310e0e03d445248fb900223a437e84830df223ec380848d0926121c38186e90dfe0d6c182803b10c607e42a885010e0a177c452870691f7241c40088e90dfa120c47d835b05fa0c1400c890b0a9e01cc0fc803c92171be437985290a4e1c1c2ef8705100e209c21948fb9002120c3818497094a1bfc374843f11f5241e40088e90dfa120c485835b0e06125c24686ff0e0210fc483490b9002120c4858701091a124c24387030dd21bfc27a890d83f21542485c80109061114483c90708f1242627b8548920f14842968703120b1794383437188260dc41d0490386da20ec166838f08420bf2480c12b08c507a60f4806491ff13d447ec44108c123a647e88e90e0523f64008483092e129424684a30dfe1ba438086f5087e0b9c47dc16108f923a647488f98bda1c1247bc28908f223d62b885d891d323a42d388f091e7202c47548e9900223a4478c5e70e0d23a624186f911e2149c29587010926121c24886e90dfe1bd40fc850111d21542478c5d909061be4145806511c6152c2a7850106be1bfc24e86f491cf149c44948019002164c2ca87070e02239c37e85ed0be21c14477c703051222862d388a091cf20042ca87010b261c1c47384170e06149c470c2890bb9200637c86f30b3a0e8c40087070bce17942ef86fd0e061c1447788f30dea1b241d786fb07e60db4209838f11c20b1c47848f3876e1b22478c5a9064123be1d188ed0df60fcc215835b0d920edc37a48ed875e1b22400c8010b3923ae163838e91c707f40f5806491c30fcc2e284f711c5200640088e10df923a61af806491c7141c190480187461be420b88010e0617ac38285a70bae176c0ea806501ea10c4216835d07e6238a400c3a30df21bcc47487f30bae14ac400806491d30e8c1aa842b07e21b241d786fa91cf179438384170bd61c14472c289118d238e37d83ab0de9197e03b81cb00c917d62fa865f061d23861da86c891bf160421b8450916b17342e484f70a0e22d246ec095075a088446dc56d06fd23662d1825091af1154407c80f043d235629581e90a9d234e35686698d3619a2468c0651193063c46448cf859a1182466c5710b95232e22184628cc3198418748c9851a097230ec6070c39231e2d385da918b105c2ed48c385ce1d42460c19304c522fe1b68390917b16b42d987e491770a0c03248b9869e10ca45bc5a9116b16ac19048b385160192458c83106fd227e44f874b0b1a1d3a457c43f08c122b609682289157140423148a983de14242a848a786660cc42e248a58a560192451c5a70b89228629385d8913f163c2c887be913b181434e46af8d221aba44dc2cd08c9226641e8222912f10dc2438454912b169c449c2890bb12246111888f901e1152335c67d0d2219aa0e4c1c900c922360f3815d0301222e302863a91130d141a383048c3f182430f462d8d2218b23fdc7fb0cf1221e0f38064910b1aac33c4883825208a2440c28504bd21fe108822890fb14242e3487b8b8e17342d4880a90f314140f9887786b6154243ac2e708f921ce1ef83a7070521c60f681f90e7121be34c859c90db143c2e3486b8592119a3bcc779001119ee34d867a90d31d6c004486783f2152a432c74f096e1d4a431c1f90a9d21861b8857c90bf143423383310b992176224857c90b70174187860f0d4a198242cc31f0815215e20085c890ab169c2e3485387e60e42339c6750ce521463f78228909f16b42be484d9016110423382d7070a15f4425c2110011212609881450011211e0508008908b0db42be48438802172a420c50503ea06f40378550907f0fe41f48320907b182431f483b86da0e8241cc0b1106f18dc41ac6ab0c2920ce14485da9063207c31e4611813e08ba2ffc65300ba17fc308482f822a087a416c2751057048410f482981de0192413c0f500c9209631f859d0c121a82411c50508c520863ff86ac903f181c336481d8406088240dc1bd037203fc0d146a98d561aa240cc361085d205e126829c902b19dc341c6b30d05204e25c81fb030601d42a845fb800201742fb86a50c1d17e600085fb0bf12046228880f8c762036348867c90170fac1fe832090131aac333480787ce0fdc190480580020c3c2fc86950cc5200e1f985c490030d8407a84308fff180c31c47fd86c207ec2a747fb8d561a623fcc6990fef1aac31b47f584aa06e23f9c5af0b620c823f8c0f305411fbe094813900111fb6259816103010dee1bd855907051fae1f7840306411fa6166838e8fcf1f9c3e9848d0fa91f9e24b84870fb5) (q (ReplayFast.packedGroup 6 0x260e1108837015525fe08d849b02e925ee05a88370441253e2c8894e92eb0db41dd839092db090c04a80b49293161c2b3856b0b8219f422848f38b120f741be48d38aca0df240ec26b103922de15c896c916b088c445c56d06f918a6445862890f716242e088d306f91abe0f881e300c919f6357867c90170ecc4a4460f8b4e072c30787c68c37169c3c787bb03961f1c43d85a70b521e3c3dd88b7116a1f440e587c7101615cc19983b9071d1826304861a8c1f0e8c1db88f30f410176307805c92bb1fdc32b492b906e02d245ac5a70f7616a43c781cb0f8e202c45a85f10fc5248621b846c913b09042ce486b8b0a24842ce4851813e08aa424c82504411fae2b9843306520e3a33cc89d0c51181e1de84328c0b1814314460182c208ea25fc6010cce19e425f837c839721ac2ba85a703961c8c126878f10a1072e0e585a712e9072e435857512ee21ac12381ca897f15a422841cb8b4e21ac42487d9093e072c2ba822b06e61e3c3dd88b70b520e743dd878f0fd6257445a85130fc6077439e439d803e02920e5c86b048e169c3c787bb116e21ac4a8810d10921f6449581750056181c3d085750456007c0e584bf06660c041ce8306897f169c3c787bb06e616a425f4951865a0cac2e641cb8b4e043442487d9125605bc43585750456007c2d3814f109205a430387a106e61e3c3dd88b70b52072c28384bf92ba02920e5c5a90b4e15c425f82e7090214dc0e581d5053924ae31486050d3a189c30086790b1a169c49584db12a124ae31486050d3a189c300866710d6169c3dd878f0aea173449583d50fa20e9c2ce82470abe08ac040837c909321ac2d386070f421e3c3dd88b70ae21434164884908cd25e609d897a8fdf12ac23146078b4e1e3c3dd88b70fde1f64286886b0b5215c42e6892b07aa1fac19887d10e0e1184233848302761c8c12386068c33023c4a446078756160c2ba822b01021b9c12289490c2a186430086070cce1a7c1be855f0b391fbe24e85a70fde1c8c4ba83ab057225e40868971010225fa4b8c58d12e2180434c859d0aba157c22a866b06fd1fbe43585a70f1e1fba4c0c663061d25fe435857512fb091c11547ef8fde25e24bdc249045125e6435857512ef091c1144975848a1b9a4b9c3d50b9925c62c686670cf225924b7c78f0fdd20d641a866692db10dc22744998572126422b496b818a037a4b4c09907be258a4b3c43709d211424b2c4550ad20dfa4b1c3a51299258607580ae929b0ae41bd494981d621ca496c2b706f524361d68873806202d2435c5a70eae16443c787bb116e16b43b785a90ae2253443987eb121a252434c86010c6e2584496810d12c621ac3ec492d8b22080c4964963821a048408d873d0e46014c0f681bc92c316b42d3876f04061e3c3dd88b70b5225824a4c5a70f1e1eec45a87e3129a16442d6876f040622dc2d489490b9a136c28685130fb21cf424b8121043e18ec302867d12a311442ae89510b39257e2ca87de921b169c3d083ab0f1e16a43dd88730fd61d5c4a685910b5a1dbc10188b7121a22d43f184a30b3a1a64300863712be2586286851312921f64415873c92bf169c439878f0f7616a44aec7eb0b99253e04a837e921b169c2ae87a10f1e16a43dd87eb129a22d43f184a3121924b611180950dcd24362e685910b5a169c3b782030f1e1eec45b85a909b6143428989490fb21cf415c8121101e113a439c5a70eae25342c885ad0ede080c3c787bb116e1c1c1348099044218dc31e86010c0e1a64336894f0fbe21cc3d083ab121a16742af837f057224b43ec490d8b4e1e3c3dd88b70ae2120c24e84a309521f643f187230a1a1184194890c90e7169c37385ad0b4e1dbc13480990b22080c4a682210c7a181c336863b0c0a19f431b86010d3218541d78873090612b425a859d0fb21c8c2ae855f0236256e1be895988a2255e1ea84db0b9921ce1d782e70b4e1e3c3dd88b70b5215c423e847903a614dc28383510aa221cc17e8301077a00ac3e880eb016921ce3dd82b7066221cc3e883bd109622e24a7c5a70eae16b43b7870704d202642c88203129a088431b86010d321e3c3dd88b70ae216544aa87a10dce0ebc2ce8483091a121c3f187d90a0e253a4aac5950756254e248859c92a30ebc373494f859211824a6c5a704861b9a4a5c4bd0aa125263dd878f04d2099c383873d0fd6251e28985cc91e7169c3c787bb116e16a42b988f285970b2c00d833c928b056411d494385a6119a08bc11702e9250602981bc927f15cc16383bb071d24f60e68105034524e649c80b0927702bc49cc69f126f19d430c48078ae2110440385c4926b0b4423246038c7218ec30186050d5a19f4499c5c10ac61142498c267040620ba480c43f095e2402497c8e9027a05fc23184650666006416d492d8a1a10fc3dd878f0b9a24ac19887d108c217c425587e2925717342e385a9100d24a621f82e7095a11f2493c3b10b39249645a85c7066222da491c585100224863fc821e922f0fac48b491f8b220254113491d84260a0412f491b866e13441904919879e030a48ac20f0451213609e817e909701dc032484785a60e3a400c6f3100216142c086ed0dfe212440085830df6160437f857f0e0a1be4379884705a622dc2e488010b021bfc2c186fb108e161437686f305ae212c1c6822e908f) (ReplayFast.packedGroup 6 0x1cca31bc2890acb177c39e44e386e616e42b288f50d5e16e41b988f508120f542c586390bbe27ec4f38825084618dc27185dd0cce103419b8339104e073c0dc44e38bbe1b9c12184e28c6f092c31b85db0aea213611d815d104d18de07186e7075e025412186370d56185405748258b720dcc31c89fb13ce17ac47a840907aa162c151823d0496138c333840d06260cac44588250dc61c7c04a830f0c7e1674254884d0f3920962dc8373081a0cac18988f508120f544df84831049222e1d18417086120964f3858b104a0254187863f0b39199e1e683c90bb518de31b86668c7f1a8434c86490d5618fc333c667107f222c110482593ce162c36486d1135e026441244e393ce177c2dc8373081210741ea858b0dce1a9c3b78723107e0ebc04a820309c60c3c4e287d893f723d420482130542276c413840d031e261619b833903711a6e2ba823a8c7316e41b988f508120f5414089e705020a242c585df0d4e1b9c3b789b3075e02541218361061e207431b86390d561a6c34c86ad0b3a120c4c2483f93ce162c391876f0e0e1e841208099075612a4412c81d061e2092353c5eb0fe515962b286a703e6078c0f8883f00c927e62d985d893a71d8403246a78d4e1fc241fc5eb0f651a9e07986a7047a0a92353c5eb05121a9c3f9c5df0fc51a9e4e9826b0b4203cc4fc828904fa0f542c586a70b82177c26d87bb050220fc4fd89b28d4f09ac2d082030b161a9c35886b30c92190431f8251103a087c0c28095021a1fcc28281b493a70a0406387610ed6274c4d984f913f701341b0854d09ae06e24fcc24b054927d610985b5032e09724ecc5230bb1271e12189c68fe71b2c08d86de8acb17ac2dc837313b21abc2f685df0aca0a243e845658b720dcc4ec8565054203bc4f9806513ea14ac2ec87f313ef0cac19b854c93eb17b43e649f38bda1f424f8c11b0fa927be0fa81e500c927b6282846893d712742ce49e991c627524f3c27704d61bba41fc83f0f1e22cc145804d1035279614285dc93c7149c2a5417782ee0bfa4f0c52d0bb11d6e3ad884c91eb0c4418c840c84c3149c47a899284b709842ba825a93bf0e9c1d786dc93bb046c39a49db879a0f3c12f49d986220c6420249d78a1615324d6c9ad137d0b8615782e093ab0a1415049d38eb620fc37749d18962149c2a749cf818e10324e6c523139713e42a6484d877a21324e4c42301ea209c459852b0bb9271624f811b10d5138e0f98505096e154434a887906be138c3e844f385ce0e821bac56906ea1152177c2ef09e627124e3c2410d9511fe1a5834708fd27162ef86e69387090441749c182ba08ea4dfc54f0aa20cdc2658320937b17ac37149bb891a128c3cd49b987561b524dbc3cb07920e824afc59312bd26d6198832b05f926ce1438064909b105c218832b06ba1fcc42649b19292180c10f499f8242045438d490b8a4e242c1b08421133d26ae4d584a909221c724d7c4830d961b6425484930daa1b841ad890a935b0abc15882fc93571c44249879a933f22cc2ee44f3933e13cc177827507aa162c36986cb0db20a2412084170bba176c2b8859f0b661fcc3688331066e24c431c869b0d5a17042f584ef0dc61b7c2958461104e151c15049a781321b224cfc4f305de1b64144824b133e176c2ba823b02ba209c14f499f88460a8c452c1f7110d213645985da8d2b0d2c1a2854e8cdb07e414282a289e717b427946638426097a326c1f700c913ae27784eb0fa91596189831d080913ce17786dc89c70194295854b0a9a12dc1958362881f12dc2304409881e0c54204438380722132177c3af012a090c177858b07aa09d418785ed0bd61f341c18227103a04543b28719050207e4213c24b05390e0e1ea85df0fa21ea43be83730b7218dc31c863d0d561a6c33a86990d5a19b42ce837d090615942e084db0706109c19587f30bb6175c145852700ca1f2c1af89550f2d109e24185510a9207e4293871909261f2a1c1c419080a238c1958550861f15842af898c85df090c04a83af04ea0f542c588a50c6e18e431e86ab0d3619d430a86990d5a19b41c1837d06ce157c2b283690b3a17042f585df0906136c27784f309c60c3c3dd87e305de10844d342ef875e0f5404a863d0cea19b41be82430c6e1aac34c855f0b3a0e0c30a842705de1e82213c35b133d0c3e1218095075e0a9c20b84270f620c3c33186950c9a26ac162800d016126ae1218095075e0bbe17780b0933f090c31b86ab0d320ebc04a863d0cea19b41be855f0b3a120c4cf4427890626841a2835b06aa109c1d082b105d21fcc29385d6935310fc4c949a791c61542452c27507aa162c1108227103a15842b3856d022a21ec1be84db09d6199c35586990b3a177c24188a50ed61f8c4d2c2810b662312452c9a1068a0d842148355084222943b787231176092c0fc82a2914b268c45285d6934716cc3ad87f2934315442a481fd03d60d2c032499f877a10c407180950c6e18f435586750c2a19b44b6838300560adc183499d89ae067a4cdc193021526660fd8997807606024cac20304d608922f9c6a30be600024c9c52708f1246e2b982b30b92171c1e5891a9323141c2e249858b0a16842e085eb09b626124c7c071002a00fa4c6c22110620df24c5c36d072926261268230930f02344bd46658cca0c3a4c2c5510fc5))) (q (q (ReplayFast.packedGroup 6 0xa9c1bc4a6794ce0b12557c43f095a118a535c02514d6216a556c7ab0efe1b0442d4675826219d2555c28911892aa61de842c954f091c47182a4822f00b408b4aa58aea08ba551c289048e0a7a550c44305692a7e221846681f303e43554a9d841a091c144823a95371edc00380050d55069e3d281a6944716ac2d486d9000a288a54cc5010b892a5e2d485ab151b2a4454641db83b605d254ac02f01d202d2549c5090a262a3a548c5010a1a2a3e3d98007000a0022546c7d50f5a141c00380050d1d29be2848a6e9517053c2374a8986b610ba543c7390a021cd2542c7030a021bfa541c5a90b5628aa540c203145129fe392851309fe28aa53ec289054123d626d850f0ece046c47a4a7b841a25da53cc0c70149288e36c85a90b56288a53bc03102e129d6098868a94e7013c345497d841a25f2538c609015d29be28787d494db0acc15a857c94cf00b40098174864b0df4192837e878f182453343c5803e002205ec369017a0f6c1e283c6873b0834123822b073a08a2535c2ab054e0dfa534c50f0b950f161b483c506f9299e01780b0919b23342334a638e2a298a532c4e71301298e00280070ce9181e1ad860694c3238c1504a5f81d6293a528ca510445297605480e087af0da41eb837c881f0b242074a1b8832175a316c2c9095a1182306c45102de10d40a7847a835316a427d85ca834f001450d407f88aa1a0433f883d103e088c2b6894e808f00c41d680b0808b045411f891f0c7618b431e81a9034e011c022807e8beb17d43064a5b8d5e0a9203fc095040606240c589810bf20dac05d807e94b312043d74a57907228a250ec0051439277608a89dc94ab0d542a84025804a02c2529c8311475294631e8a4f926e02ba526c437091611424b1c08f07be258c1d24a4b910a195a4b1c6151012258a522c62b0c122912524c50d09f628ae3a48a2a948f04642284a45841a05d40868a43845a290604080b0947f132c29a4a3d88360e8251dc3a9011e0f7c1be4a3988f211f40e98536946f128415c88dc946b040c2be4a1f800a287a519c5090b99129e01884a702e928c639787390a0e28960028a24945f0dac1be4a2d8e9217342e484f70a0e16ac515c007000a1a8a510c761144128a62c88095044112662748498944f184c30b4a21944217242e685a90b56144c0024a25800e19c2511c0070d4928862e485cd0b5216ac2898a1f800e21a250ec0070d21286e00387788bf7061c2fd4967823216344b34a1988ca118c19982da942f04640ba4a158a5a11e2509c7c9093e1c62508c5730721283e1b08550941b064c206800694171e4c1d887a8935b1b9c1da87d092cb1acc1da86a491031b9c1db87a08f1f1e2c36e83b70f2d1e2e1da83b10da91e1e220857c8f07085c18e4781817e16dc48e477d840a081c2fc47778eea26140dc833507291dd619b833307291dc62c9895f02ca1a2a3adc2130e870a3c2d9825c8e5316cc440470f8ae60e4a379c57b07291b4e374811b0dfd0c86157839480ab007402a414b837206cc27c8505000e00140a542e98ec21d6a172c34705d10aa61a082a905c9001e0038320800b001419040098f0e0022359c77d00111aae3c580088d4b1b4c00446a38e860022349c78300111a4637980088d1f1e04004468b8f1e002233ac70f001119c639480088cc31dc4004465b8eee0022323c77500110c7618e800885630ac400442b385660022189c31300110abe1578008856b0ad400440018c8e0002319c6470c65196635286608bef1a942fb46498d461a2a322c6a30c8903ee32480fa8c571924315456f8d5615ba03fc67500fd188e33a865a8c431a4434746138d2219621e3c6b3078d17f635985fc8adf1a4c2b743c78ce20f1a07dc62301f517f631080fa80ff184c03f40018bfa0002497c69513592496002892e91bb16344b248d18b22237231fc21311a118662c8863e861f154c18743a5874a1862481c2af1249180e2c386028ab30ef448143758ab20dd224cc58d093125b61d7896c8fd70fc43f54807856a201a416c587105926562c58994933312f44cc481d8b16207246fc48711bd25562c189549193084c464488d8496223243cc4b710f1225e2c0889682ab009c0aa451f8686147a162c2a705890b0e15382c28067009401942e580520b9232fc34b0cbd26761a4884a915b084445642db855e0b6a1b1c34506c50d961a283648a6b0d2c29a441b8692106a16cc2af05b10b7615782dc85bf0abc16f4533869614ca29bc34b0a6d112e15a844a8a730d2c29c42e985620ba248cc1cf1339035e06b89189413090c3644a0785120a8a502c4170859280e1738478940303744ffc3d1018917de2fb800093fb127c25287d493f7146c23746418d3a203422b41c98d66190203bc07703912716221810a937f1ab42e049af8ad61142485c417085d23d6228888b8ad6088a412c4a90b3918e620b863786b60ef421544e383260972206c5b504b906560ca810a881309540d942ef85de138c36682ef09c6103431b86eb013209dc2dc837308121cbc1ea858b075e090c18785df0c7e16742f5873d09061ce4438890b0e12124c39b440d8c6e1bac04c82770e5e1ca41ea83730b1616e43668639075e090c18785df0c7e167439e85eb09061ce4333840d065626fa31bc6370e5e17ac47187388c6f18dc15080f30bda) (ReplayFast.packedGroup 6 0x181a35cc6b90eb32dd43b646b98d4220f447a83870ec21ae4241849d090e125c3ae87690ed60d6c0fc88a916a621dc39385210a52141c1398121143e209c11383e7086602641df87628d731a8441e83870da2023435c83af0ec60fcc5b78a211686089a35cc699101202344ad8121022604943938b0d0ec628841c387610d721d643af83d507ee0f9c1be837b143e0dac1b482bd1675256e34c888510121a8441e8387044e088c5b7856b0ada256c3b148f5870e1c3424f824102361b440468b750eda2d743b28b7716f216743508699107a20244428227044609cc5b7856d0e4e1d8c47a897306f92de6386849f0482046c3688b5d0eca2dd43b680c704320e8c1db83af0eba1d8c1f9836d07220e3c16780a296ef164c3b7861b15552d765ba876d070e0ed42f885e70ed6186c5bb859d0b2a2d743b44b77811a0e1c3508699107a2024113822316de15b451d876296eb09dc3f84b7382de19e42ce4b718a46224a5a7c8a111c62d3a445c38f07220adc040888b08a92dbe1398b0d0e4d17ce2f9864b05852db63fd845096d714c414585d885d30ba45544b69875e1b425b3c3f307220e3c04082b7111e089a5b2c61b0b912d8e20b83a096c3087c2b5845496bf12ac4574b5d8bce239c3b74b5b837a06cc27c81a296b314842228a0296af07e4126817a96ab1484222847a9347268c45985d896a70d6c2a74b4f93a20d7c4594b3d8b9a2cf42a849078ec22d3c5a8876d0bbe1dbc291890696a313dc58b4b4f8ec20d6c1af87650bce17b43b7876d0b4e22cc4ec4b3d8ec20d441ad835f143e1d942f3876f1166199a32fc289053e197c14e49a9895626a2426c3b50da11fc62f687650bd61dac2ef876f0fe21d84471828909b61d841508425904e14ac2a684250bb91fc62ef876f0bd61dac2f687650fe21da41448527116d1fc63b085ed0eca17ac3b585df0ede1fc43b1846b10992cb646f8ac78ff61672426c417077220ec172835b0862272421547f18bd61dac3b088e30bbe1dbc2f68765082e1fc42ef876f0bd61dac2f687650ec221341b0835511662b1a426c5df0ede17ac3b585ed0eca1d842a785510a56209c217833713462aaa3f8c5df0ede0a242f5876b0bda1d942ef876f0fe21d7420b87610bba14ac41382e915111fc636885eb0ed61d844268b2d0fe20a5414c8a60965b091c42647f1847a0eac24185eb0ed61cfc3f88767167e0ae438688b109661a6459687688fe31cfc04a823d0756177c3b785eb0ed617b43b284ab0ed22554144861907c61fc4377484d8bd61dac2ef876f109a149c2ef876f0bda1d9414488b7882e1772426c5ed0eca17ac3b585df0ede2134386824500620eac3b489550d4218243b08289167a238c15180e30169213624183870ec212e40fc84b30ece1da445b88850d322cb439f8289041a21325a6c0f305492d2e15b838e969304342324b478832287a5a2c4df021e20125a1c1210e4d292e2278a4b05e12d064d7821e965f03bc4d98b2e967f0ae403f4a8b8a362a2a59ec081012a1cfc106822a9677131c4024b3396661c9a59cc36d0fd12cde24285970a3a248259ac2b7089d2cce097814310d12cc62a4865f0aa12cbe357829c965b090c4aa4b2b822a05d2594c13304512c7e58f846094cb1cfc08d87668cab0bc423686830ca9137626e8a64964f0db41c74b2587d60e42588c5410a462c42591c2e514792c86046880a949b046c5264b1f80460b6a58ec0010c9d2c6e2d583eb0b912c6601880b296171d8458584f70a0e2bdc4888a1e910f2c644d9888705392c6607781f705492c5e2d485c6962b0774253466b889e19ac1bc4b138c52129a03fc09500fd2c4657b85c4961f007c2324af985ae007c2344387870e2be42c185850ec61cfc0508868960f0eec3f443878b021d9c22185850e7e08442bf876d0b061d8c0988b070afa16043b385850e7e04c422185830ec615fc3b68af906de0e1c5808466961b2c2c51084ff15ed2c2e2e385cd0b522bda584c6a10c12202a583c7610b5616a45808943143d2c1601082b495ef1d841f58af6960714042e389030ae21182580c76109f6143450f4aff887e11f257ec24904592bee30d8a9895f316144be873e95ef0ff450f48ab897222aa57ac55f06d611c4579c5f70ca20aa2468c351067907360e688d095e3163c092822289c7085c27148d1820a067a0f4c1fb03d1213642682a291631fdc40488d080ff163411f811b00fe15ac2b488b1044501fe2c6811b00fd17fe237846d02a617fc1544aef871e0e44576c02105b92bae1f883550865022e016808b01692ba604682690b0a0882564c4e11591275e10a82ae83eb07d41ac89d695cf0b34571846495cb105c41d4ae38aee0e4a570c573074114be29785d895bf07cc1504ad79352149c56b4add83e60a9256dc4ef148d2b660a089ec95af0e642ee4ad5889e15a41bc4ad38e02026c3494ad1817203940654acf827e04b400448f3875223ca566c7d10c0e1e82565c2e70f2d2b2621c8a46958f268c2ed4ac58a4a1532561c29f054a07c4459456f81361de2105c20b06d615ba560c1c5038605ba55fc439089d260629185af0bad17e64c0843b0bf1216e35a86f110b52aa620b8aa8957b111c0b2847a957705041144ab9910a2024160811d11b92ade1b48378956b0edc3ca4ab38dfa026c3594ab18556)) (q (ReplayFast.packedGroup 6 0x2f8a4cdcbdf0326000c460899b17c71abc0dc499b97ba2e8a3bbc5e50e861f920adc15b1335138e14084e300062304492819304b61ddc0678be28eef15cc357877697cb1fec44b4be38d5e0a824f8c71f13e21d4a5f0c5ad10ad250e097851112852f6e27e8bda97bf000c4608053009a001c2da863e97bb144c27f8006829706e4285814a97b714440034bd98bc617825ebc2c707fe0e3a5eac2cf013a0e4a5e9c023055d2f462e383370b91216618b8858918302fc2db878311812f3e2c282e904452f3604a837c9797024c55c4a2f810a28ba5e4c28304b52f1e1fd81cb0b912f160c681b2978716cc5b34bc18a9e0cb42a54bbf901a237a1bfc2b907560dfa44cc8990d412ef627b85cc83370a0c0cd825c97770a9414f81fd11652ee627782b90cd127662d789d8976f1a8434c883d176b20243034bb38206051a5d8c27509de0484410499589ea118a410c5a10b16265441085c0975f09f41284bad8b6e02fc12f440d89a210325d5c4f70b8d2ea628184f515352e9e2c08437158e291a4cdc217088e049c4cd4a178942285a5d2c52b0a952e8e28584f915352e4e0cb84f90a421362571cae308c12bd630d8ae987d6171243ac4db0a121144090873c85570aac43a4a4d8b1e29321c3c58f070d22d61218ae890a70db4429404584e6011243ac56915e919a62c486688c0f164445a45a58962181a1bfc58d06fd02f62d280bc8ab7092c43a42e98ab60ba2582c57716092b5e125864c910f092c44345f3854e17ca506c4ab15ad216e37b885a924b085c5064383870624921c3c23f070d28762578a1c971f092c5c74adb8b0e2b6a574c20315d12d0e5a1888896eb12ec5ba47ef887e1fba316c43f0c59103e281840e94632a445184b5f848a2e4a5acc4b116b12a4e2808b5e8adf027c2b74a9189fe2a4a543c4fb152129be5378a86942b111450a4a258e5e289250fc761143d26362da898c80ab0cd402a4b9994e60382513c7bb000a2e62496c3d5125a1182314c629043d02ce1798a2701652e8603a803c973f0b341c94b9d89fe171a33ec67d0b812e6e1f283f1000d0aee2c782bb024a11525ccc7bb000e1a2a0d8c437091211420d5c04b0046005c0d581b104be01f419e80d30185089e1cf839b05fd067e141826301fe067a10ec21d0ab6089a5cbc1f7167d2dbe1408b6e966b136c59a4b6f842608ea43ac8a502c212d45b78874870712ec1c14b6f8af2058425a8b6e972b0fac1b78b0691fb0b3425d88fc95ff12bc57f4b9384861c2a5c8c4fb0b8d2e3e446815d03ce2e3c00b817a971f017c01f888c82ff2c4401f817e971b04ac349428d84260574146823a971702743514b05871e2c141c84b8988061732242c58f024213a4242403583ee00d40c14b8782721aca5c2c54b0a9e0cb403c8362902b20542364b83854a0a7414588288cd3170435686690cf62b525c0c12902720aca5bfc129027200225bec15d052608ea5bdc17b002e06025bcc4d30af9251610a894496ef2ddc3aa82670e752dde135826f0e492dbe11d8181007626ca326c213050208ec0ae864d16dd2dd601c813d0305220e108888296df20a414d4b6d85ce0c0a5b4c28105392d9e145852b0bb1121621b848508a12d761a583490bad2d1e265853896870c441a2834700320bf259fc03b0305240e28089030b8e15c423348538772214a170c4150b62176a00cc01905c12cf610a82b096770eb42508b3e8bc31f443e785e10f992c460bd807302fd2c3606182629617026404686da943b10fc09e812b056211f237cc6f9143928862f889d38bca1f424d1c36d07720fcc577498d8b5a16dc54d495b8ede09c438349078a1e215247ac5b110c12136098887e8eb309b412946d1800a028a35cc591131917e6144829c870f046c103808304450dfe1bf8569089d0ba62b0856b16da16720afc15f0eca213447a86b90eda057c3b285f10ed60ba40fc83870da21da42ca84870bf212f42ce87590ec602644ad8121120e1c9c2848b3c8eb31ae43b6815f0eca17c4585876a8bf31b443b484870b2a057c3b285e70ede17c43b586b90eda186c3ae85f90eb21a6440489690ec62c4444945f98da21da4243859511ea1ae43b6815f0eca179c30d85f10ed61dbc2fc81f9070e1d6434b86990d0622144d1854b09b614245a184509347121c2ca88f50d721db40af87650bce186c2f8876b0ede17e428d852b08de053c0fc824b140e060403889d28eb30e1c174859c8da3057c3b285f10ed6179c3b786b90eda186c47345f983f21d8421b87690966149c4f185d70a0e13dc5a34439887217e228ec51d08dd1ae60af85ed0ec9181e4f189d10a4e0cb41af89a282bf057c174c2430da1057e47a8761114a1d6435c860711ea057c3b484370da21d645bb86b9070e181c2ce83a3075e1d8c1f98b6f06da28845a18b6682bf2ddc1c3859d0ec22cec174882702be1b441db83af0eba1d8c25a880305ce15c423e42e98ec20ba42f2876b0966152c2a8852106aa287c1f38b0c85d31dbc30d88030ec60eac174875c96772ddc1c3859d16761dac2f2876f0c362dac5ae83f316d21d8a5aec761104e0e8c5024b3b8ec212cc28384f7143e0f9c58688270a521b445a983b70eb92c361d184130859181e47a87590ec2120c24e8487092e1d743b4876b03f221dc5a9850709ee14a450f882707ce) (ReplayFast.packedGroup 6 0x1f3a5cdc5a707e6229a5c9c99f13ba1c225c1c4430d652d7600382b2904704dc21f8822969f0fd4326c36d160d0186030864c829701840a544e380c2138a2adc0610ab52d260308bda968701845c14b2f80c22eea581c0611735212e030884a9207018448146d180c21b422d2c0610b492b5e0308ad695db0184597442580c21092414c06110512b0e0308b4e954f01845614a6180c22c0a0f4c06103d129760308a6094b701845534a5980c2296a002c0610009001e0308006936701844d9407780c201da459c0611165272603089c893d301844f449ef80c227ba48dc0611235238e03088e2900f0184403482780c2209a31fc0610c7d22ee03088ba80cb018403248118aba15842a985c710da136c28487d90fc6046c24d8811043d294639e82750fc9282e06d80e1079e0312272c11b09ca11424cdc0530366261400f80e085ab14440a182d508d1221e1b0843288bb0eb422e8a2890630184443417f895e05fa22ec83108b9261e1c780210721229603088a4914f0e3c1c888a715d905fe21f8a1d070605fa41bc5610aa6025441b855f0aa60eb45e6480b949e18f411047158e2a202a448c55d0ac2154c1c78891072125de22285b51725224604082b71121257604680eb14a124962b0855308c2118c15b810d05ea257410f447f812a157c2b0855308fd23ce2ae85610aa6046c24d84e51022088a32ec8890fad11fe32e8657107a202423f4889823608fc2af85610aa6025459d82230f3e1e5c31e881f11e520de41882228f531f543d4879c8f770b4445747b792e62f32357c0610d5d1ece25584f50a422d54234854b029e04340ec816c8f5f00c405847ad89620d6c17e47a996761f0a314c5610aa618a40ba47a58afa0e3c1c887938042275a3a4ca6f0e7614143f0472f816a1c5641b82228db31f1438283ff07da2a6a32dc40107d60ff437c4607888e15dc17383bb107628f41e48b048bfb1a6440486a1107a157c2b08553012a11fe4a78223056e2d2222ec2b9129d0d2e10689788693008c16e434780aa06f2030c97700c1067e0cf825e80c31edc1a385a700c10d1e5ae80618f761794030434582362f3a18dc131028a0aca18cc43b0bf9018e075898680c3018c2c287490b021eb42bf87b700c2171c2ba8247109a08a40a2865a8623045410e406386960d1403087b300c6152217dc08d043906b61ca839108ba008c17d82dc80c701843d983450696018c38a81f90a99041e07f81b8820b027c4be40638db2041403181070f51042607180ae820f041c2f687b6820f06b42f387ba820b0d1c1a483a3075e041a031c7b3068a01841a5854d03e61cbc03186d91336120c18c831b06920c442ce86a10d3220f440489770f6e249437c85cd07aa0fcc3d2808f073a1d2408a860680c30c645a1806080c70d1c1a4834b0b2616543dd87af0bba2d742b88239090101863d687b3020a120c031806109b60c6418d831114ba28c408c847f0f76164c08487af09621e4c4cd86410f4a268c08c87930b260d1c1a58a0b0b3a1a8434c862b110a291c21a8481029e29640b8410988fe1eec4cd8593068a0d245d385e707461ea421583f3021119061d582b90c82167223fc34906962382082c06300c21ecc5d787ad093e136c18d834506220d2c2a781d903e61cbc28c811908fe1ebc2ca88df0d0222143158699133616740ba83a3020a00ac4448a0a88ff1eb424f8347069623dc23f87bb029e164c2f387a9020a266c5b94105868a0d241d1810507e610aa5d7c31916872a1c52ec9770f6d296601886d880c31ecc030831915222e8c4bbc3490696177c47087ba820f20ec3d2406180c21c52031c319063615fc2c08a8d0f6d0186397806109b61ecc18d834506220d2c0fc81070a9e1eb428c848309661ebc4bb806293cb12e409d8b568ec32efc31d41ad8b4e2d72031c761035a1d241068062835b160421b82030242099c2288681107a06b410f406391820934031822892ef136c2d689770e92083c13185c9049a035c11549778242163c2d6843706320c6c1a2834906220d2c24384510cfe207c43189e5097a1eec3c985e70f52249437c85c907aa0fcc3d2809907562532031c1390cb5018618c80630636018454881a10b5a0c641a28349069627943dd85e70f52249434ac0c3123906b612186d882131e941d786d8820f12e40fc869480c31edc3d9806106920d2c4f285df0f7504163d283a307562d0c3c94061830a0d1c031831b06961d840d181a10006041c07f8105021206b452c850500c225dc3a4499b848a1b62030c7b70f5a161c26d820304d6266c4078715049601824cdc7b704d6080c3d685a109b608f40308715149a19dc0e48baf04750186030817902f612f401f480f8236203c526492581e60fec21748c1849a220a0ebc5ad0b91052e0a581d68eef27f438f475b8bca1f7a299c7bf012a1b7a0ebc19317be1ddc0eb84e393de142c0dc41d783261d6c3bb83170a660a040c98bdf0d5e06cc09680fd0eee2614271800303ae20a452e47778006230414089248bc31f4c08d87508297138c5ef81930006230435781b3025a052c140892501522614070415b8e2e127c3df414b800623040c986af02b62f7c0d9812d0296085c3a187770b7203cc5ec87e30b7217bc2f0477797be064c00188c1042e266c5f3877717ba2f8a5f3c7e11522)))) (q (q (q (ReplayFast.packedGroup 6 0x15842a985e10cba1c0241ac607181a0e9443a465d94a6088a1d2c6070b2a0e943e587cf0512169c44985db0a5a10645e88599800a001c35943a58c0e11fc03183af012a157c2b08599074a17f62d385b30bfa1c121d2c8390be20e9447387e0874b157c2a98c0311de1e7451d8835074916663038599107117f63b683df04d21ae22ccc44d08fe018c1d780950abe15842a9843f095a17f440083df14761ae43378273107a088c08685f10e922aba23fc06308fe16e42cc865d111217b43e4459980c611fc2cc83af012a165410c855f0ac2154c32e88370ae216cc2d785b10bda1f2c3cb8765051212a4018826b103a25ec31e85eb01c6188c40f87cd129e149c2558adf17f60adc55e85031286119241bc5990b2a257232ec47f0b32165432e87cb180e2eba32ec5ed08fd16662c989f288ff018c303847f0b322db449185a7106e1972491cb6d00c6181c23f859906e6248c2f888e70f512db623f8063075e02542af855d0ac2154c4acc7cf0f92284c08d872e8b330ebc04a85950432157c2ae85610aa61f743e985e10b321cba491c607181a11fc43ac60700c60ebc04a82190abe15742b085530be2166460387d513e21cbe111863d0c76207c4068959179911fe3038063075e165439785710b4e16c43e787dd10ea1e7c25480310be21f84255847e90eb1f3c41bcc0717bd1cbe30380630b2a086443a87cb0f9e10fc397886d0b9212b439983d5106e1e5a43ac6071072303422688550b9213ec1f785f1151920e62ca87dd18061ede2f887da8e5f21b442a85c917a213ec1f78005000e051c15784648c0f018c1d780950b26157c2ae85610aa61f9430387d90236127c1118a210c7a18ec3f1881f101a21d43db460780c6164c0e583730c0e1e842e4886d07aa2f9a303c95f0b26072c4308c0a80c7181c39785a700c61ef41ccc5ed0f89018e303872f0b66169c2ca85610732283441c80630bd6279c49185ed011a1d943e6881d180e18f43c78797160f24dc3d749238da6248a031c5950c0e1cbc2d38399141a16cc3e7876d0e0a0ed41348063006217c43cf8c070fc120e6303872f0b5e16c416983990b66169c2b988390bda1bf43b2808d116a18f449b8b070f1e1ebc3cb4b07895a2c1c1dd82e7136a102a41cc7cf0eda1c141da826900c600ac018879f095a0eec5b643998c0e1cbc2d38595141a20e4303872f0b6615742b08553073217b43e48a130eca0a2408d826b043e18f431d8937101a139456d87cd0e66301c56f878f0f2e30560718b1897430d342a646278952127c3cc43999072031c303872f0b6216bc2d985a70ae615c42a987cf0eda2a6c36c87d70be20a2449f811b093e1f843cf88910a4e00c42ee83990902053c0b381711052189c56f87f712621cea41cc6070e5e169c2ca8839141b303c3ee48398c0e1cbc2d785b105a616cc2d385730ae2154c41c85ed0eca0a2413585eb0f9a12ac506846508c21c3c593810d09b602041ea8820928700140a3483985a6031c3e7876d15361b641da8ba1072a1e7c040809d00621aac4a1873b107224c2397c6070b2a1cbc3de87c111ce30462f887c2981f17b43e5495d8bda303a397c72f0c0e16544ae8c0f8f96239c5d7c5eb0f990b4e16b82d3142b001c157495d8bda1cbe3038595142a303c2ae85610aa6215c39786fd0f92284c046811b044618ec406845109b62eba397c8570b2a08642b08553076a25742f887150f3617843808031011a03ac397471591de239c04682190ac2154c3ce89f10e2925762ca821912ba1f4c2f082891126127c1b683bb0bb6224420c83fd0be21f6c2918bdb800e0014349495d876a215c10c85610aa6301c2f889f112ba1c0a50ac6070b2a3044607859517b60ed450a8c1497b7304c3e5843f06da0a24449857d0bb614b410a841917b530562ca85f106da305460187da982b10fc473857d0f3a1c0c10980310ed609a40314c1387fa14344514b958a5a224a50ac5950b2608641668a150be22e543ed88930a022a6425b83bb0a462bd41fe86d115c52e5621f84ad119e2e545434a158f960db458383eb1429297e0468a5e9823165442b8c0f8f9e1f74606c8e717bf17c43f046078b261f443e386070c3626b2303c5930fa2181c4d6c5ed0fc913962ae855309c9181e2c989ad0fa2257c30387a100622f7c03188570e0d2f7e42b85c917a2171c1f58bde981728843f1460786da181c1dd82e70afa28f410a83eb130e1a2a604c2d30a2211a2520ca410725301e1738527096223da602c1fd06be24ba279c3bd09e511fe23f8ba917f5300e2d38c018a02171a5ffc5a707e6172259cc3bd07e62ce25fec2cd06b612dc183836d169e0e4c00a80a297f7149c25589a90a920b8c1a682f297f320e41104bd58a4e12c42a44ba186da0b3425683bb05ce0c0c17e8bd517412fde003866097eb12a4252879c942b0b9c1dd836d059a2c1c256839307fa100450a86d097e70ef41738b590f5a0b1c513486196b22a4c21f840f05a2289c4eb886097e322cc2ec8bef8a5601925f6c2e507412fae3908be90f3d2f8e5f187a097d31f5c59d87c480c715842a980628cbf197c4494be78b261c8c3e3873d106f045441b4be38e461f6459d87c697bf1c1c513827309fe1cf25eec61b10ad2f6e00286b297b31ef41fd86fa977f1f441fd8706977702040574baf90aa) (ReplayFast.packedGroup 6 0x169c36e88e7121717c437148f3800a001c35248ef8a4e1b8a46bc5af0b62001a45cc593007e1b9a450c35f13a122461f189be80c716c403148898b5e2782443c1fd0aa121d616b814308cd21ce1a682f490c316c450d468f800a001c347483987da0b4a41bc5a70bb11ea62d782d280f701ec2a545618a1e119a22ec5b105a50e0e3c382d283ef12bc1c141818b560b4a01fc243007d018e20c85da807f018c0c081f70302018c2c9895f02c2156c22e87c7077215843f285eb0fc612cc5aa8b8f104e00fc5758413144d00fe2ad84b3171e209c1258161114a1fb45bd803f00ea10c22b0c59308ba1f1c4af861b0f5111762c980630496257c0b08b6f0ede156c41c88370fb21e842af856108b920e613488310e0d20de12581610ab605fa0fbc4170512092c2ed857516fa019441381f7140d20d609e8b8c90230ebc55a47eb8a5a111424047a9830211fc2bc83f307720db42be84471609060603181810b2a1ea41258a0d0f67169c32f47af8f761f123d6c63d011a293a3d4c18100c60584144824b047615d432f47a589f6119a397c57902c211f45bd8b3c8db316bc3c34553895e10fc47485528c7f0ff42cc45fd8bfa1f5424e879c8c0f02fc2cc45fd8946125c3cc45538afa13960b08b3d15fd0d5e1b9865b0db10c3e16984648303257c031855b0496058418784b303f206045bd803f00e20a92187c59318150b861b683bb17ad02ce1f58a2680c7164c03187230b2a1c7414480b3082e23142ee85a70a4e1c842f5871e8167018c38c85ed00c61c642c987230512165438e8721114217c438f406380c60c3c059835705120bbc2ca82e1082e23142ee85af09ca1fac3e044e587e20ee45818005056220ea1abc0b30512018c059830f0b2a13941ab80950f8217ac303435780c60c3c1ab80b30b2a139420b85dd118a16cc2a988f30c0e1f041d785fd0f49181e03180b306ae139420b85dd0a62149c3d488271551154e3e9852709e717ac3ea44e585c2086420b88c5077217742d78a05142203cc3688573082e0ee438a86070a62209a1b8c5af172902ce1ab830f00c6164c2b0855312be1f6408d837101660fd41f28707011a23cc11187e30c7a2fcc31f40b38b260ee424f811b0ac2154c059828113661dbc07a826b043e18ec40684e5110e1f8a1b8c59306ae1f6424f811b12be0c3c03187c717c602541d783bd05ce23cc4b887e3056e1eb2059c593093e257c1dc84f30e5e104c1b882e305ce1e844408031085a10ac071834d01651cbe2c983b9144e1cbc040808d072e1c1c19480f308651cbe2c983b90236257c2b0855311e6088c3f1863d15d62fcc49b80e30f42220443944f38b26127c08d895f0ac2154c27988f304461f8c31e8b590c7f24dc3d088810f5d13ce2c9855d0ac2154c0408397056e1cbc46b435789e60a24279863f0b6216bc2b98595061e018c10c835705de1ecc3e084170bba1fae29387bb8bd61f0a3d9c3f107ea0ee416987718da20e4a1abc06309e618fc2d885af0b6616541878771012a0ebc2fe83570f4b1c043b480f3103a2aa431e8b070f350d5e20b85dd0a62149c413890b0bd60d5c54747718ee2105c2ee87c1034e14c41ab8827085d1dc61dc82d3164d18fe0318aab09e5181e1d0842b069e0b922acc3f1164d13ce18785b900c6164c2b0895f09e615643e38095075e0bbc2fe870701e61eec30387a100621a9c56f8a5114ad181e1de88b90c7d15662c983b90ab21c1c07983f50c0e10cc4d983610d4d15662c9895f0ab21e8401888810ac2154c046827717f1156625682e70ab1181e2c983b901e62d3c1fa871511021dc2279c59312be0c3c03185610c0e1f1c04a83af05de17f438380f30f7613cc514863d126e1fac3d287b28fd7164c30387c7012a0ebc31f87a5877a1ebc3d0463f8b26257c219842d082618fc51387a50f411eee4d986a7095607f41b088190a9e154420985210a06289a2fec55f0ac217f2279c5b904d6294415084f30edd1ece07987c705de10cc1aa86a68f4b00c42c983af12be157c2b0872f145218f431d86a7103e18144a782b70f651dc62c9895f087e10cc216834d0826289c31f87a1095200c439786a7095613d4492472f8b7209ac52889f50edd18fe494835d02ce0192303c59312be10fc1b683b90afa1a9c10a84ab0d160b5c587839289e707c431f430f80c60c3c3038595074a1f741448417118a0b842ee85730b5e14c454d88270e2a13cc5f5471587721faa32ec3bd0861181e031830f0b26157c2ae85610aa61f943ec811b093e181c3e38095075e1cba303c3f306da0ee4448430f8abe15842ca830f0c0e02541d78aab0b4e16cc2d785b10fba1db454d8289082e1774298882706ae242c1ea83f90d7218a6134870486af0d5c0324607955615cc2d385af0b621f1454d82d307720fc41c7430f8b26257c3f2843f0c3611fc3e38095075e2f1c38386070f4212a4018865d10220c3c39e83d5022a18a457d81dd0fc5197630d827310da1cf2303c61b12be10fc43084ad12520b9c51c877109f61eea23fc3f306da0ee43d243a58b4e2aaa031c55f0ac2018c04a83af08fe0e942f686fd0bfb0f8c13b86b8874b018c1d780950abe15742b08553074a2564303847f00c60ebc04a855f0ac217f42ca806308fe0e9432e860706e620d45f585f10e29197604a82190abe)) (q (ReplayFast.packedGroup 6 0x16a427b8802993f0b1c59383f10bce1f2a64ecbc901b9326e2ef87de993316c42d78bda992f050c3494c9583520b5c48b800496932d2454f4c21876a0edc3e58b390f351dc61f2877092670844094861091b3221435489328107020c6104035827a00d2397c4b30e5e180233ec5870cfa295a2fdc5a304a6236405c80bb0bf52de619583628cfb13bc33e417782ee0bf250ac5af16f217624f3c2cf142914be2d7852e8c5332544f38628992b1d5413886ec992716142c0874e889315dc2248c5097c70fcc5b2477587e60efc30d880317c613dc3ba8913800e001415782b3071d1dd61df83f306b6244a16ec5730b5616a41ca8775000a0b72648c11502dd20ae2c7882a97e7293c22a488f896e2982180c49f0b3901ce0398300892b12545f94815807e10dc2458815149908962c7888f044924ae08a892a839f16cc12e81cf0bb1323e1af854e917f0e8c45f4c8d84060484133821e991722ec2064bc99052063c5e4492b806224aa644c3f318f506760ce825c990f1fdc34c8c85876a1672641c3b713d5320600f80a298ff1fe410e4c7d8b92179430d40ad806202b263dc3b9164d31e61f9838e8937077424d4c77893a31d612183b710d527de25c89f68db30db43ba445d872a1b6422e857c94db08345364a3591ae28d2639c36f018931c609d81838972060a637c1f9140e03d44138bf10aea2df2080c0fd020208ea636c20d048e08ea635c11b02e90b86170836d0f0e19341f68c2698d3140c2a84839872620e41c84c1f8b16163c3eb4a05877228120bdcb11183e05ea624cc490d1131161698c4498cf04ac0bd4bed87fe0fb42cc41b1824206c2572c3b915c92a4601580b094632a4451884f70e7122c601f8583075e127415c859d11621a62496ca990a02201c25b892c87830f045f6494b86be252a5f7c8b317de17725f1c50717c531761098c5c98cb166427b87cc92cf2a1c54684f70fa919761ad84170cb9123e247896698c7140c25b85488d73080c35c47fb8b0612742ce87fb06fd318628386f898bf0ba44354c5998b2172207cc0f90bed31762ec85c90cce2f442e384cb184d073e26b81cf0a69316e1b4837c98b323145e88667080d126e24d811902dd315e38283f90f9d313e4f7854c981b0f4406142bf81260afa104c209031223625a2c87d17f6303255bc5b5189d0ab655b82ad08aa2d142274c558b7e0dea4acc04f027e256258fc4db14de127c1a243358ae2103c4c6401d866a007252aca5508c72c7c2314c538b560f9c54c4c478592311a55bc3d9156d30be61785cc98a3261c1c78a15858e2852181c2cd06060bf403a803d002e0054573447f9866110c23f4c4f89a2098a619c5730b5216ac6194c4d8b5218fa625c08d1255312641e821c925724ac10e4c478a0611a23c3c5b50f0d31162818460988702843594c418b6e15f261fc09d01c130f604e86b298770e3c4c382ae987302840044c379606038261ac987014515be1188229042215ba4cac44113292fee2848bfa98670b4c1c74c31888213d44674c2f8a0e288a616c885148d30ae24884870f3100a6014802708e130a6276844e984f00140038a6c857f0afc1bd41ab862a06aa320c49d0c8110e62ca8438974f169c42b488b8b1e222a320c5810c8110e62458ba6855b0ab421c480f8b1e203a5ccc14b173121ae01f886a984b2f84583411d8b1a0472410c26b104102262c880888aaf10fc2ab48238956208a5aac41d16a9308e0b489aa8c7f0fcc31f4749889a1d225d1c50917452ea62808ba896070cd458143818ad20e02044c0891843081c1104c1f83c2019260ec509129d306e26d8548983314345124c17800a2fda606c947181716a42d586f8928f0fdc4a34bfb87f617325fcc3fb03ad2fce018817297d708a4115884d07892f9e2a7855109ee14e25f2c4bd03d22cfc0ae817a967f12f40f48b3f00c92f8e1fb85c497af12e4280880708c12f360988145001122ae280880711552f1e37481390d2119d609d8674919713e42cc42db8262232a04dc09b0e09007600e82da92bb050c4ae49f78a0a154204dc09b0d55206e01884a902e90ce64c2833913ee073c40d45cb8806172a469c09b001115562aa88d2976b073c29c4b95811e02ba321c5070b99172e28685ca84f7190c13d4b078b5a2c1a272ca9909ca2a4a5c6c40307de23ca5c3c5130b952db63fb8bb496ab0ed44ef86da964b188c17947a588821e92490c36f1649155e257846488af121c490445388a6155c22b45158666145259ec21913e52c3e0a1812f055d2c1e2e48bd10b8e0fbc575c4f7034d047608e8aea8c7f0fac31f4b0585a60e52581c01d05b92bfe107822a95d70b0422a4675828a19d255ac95505722f92555c1210439184e309869c9553160c2c2874a94af10dc2458ada94a70b3425b82fc949f0c9c2f94a3b82ba05e251cc129170d286e2fb862502a9284609481390ef128362bf85810fad27ce2bf85850ea90c86159832093c31f244dfc14502621aca4aec50512b327bc0de494f8b5a171a41fc5910fee202441f49238806289a477c507145522e60af876689cb0cc4549850105b6008c3f743a5814229b201fc03f0b2a0e9437041f78af205840fb84e4874b22e401f8923074a0a2437284170bd623bc2ee43a592460e9445c4923924600fc36e89258bda1b92491c8b9007e) (ReplayFast.packedGroup 6 0x177c32e87de85f71c7431c87db08fe1d442c2882b0dc203dc3e5803f07e60bec3fb86990cda1f4c641879b0c6e31ea336c71d05f61fdc34c80f70f960fcc31c87db08fe1d442c2882b0dc200fc6108a99186616741df89aa85f703dc3e583f30c721f6c4e4882b0dc211fc3a8814d122a1cdc380811505f518e62f587b70fb9053607b87cb029a251c0cf406180c203dc3e5847f0ea218e442983f3139118e603080f70f9618e441381e7114e1f741f987b70fb619b428084b9106919b6336876900c21b8423f875101ee1f2c31c80f3114e1f743db87db0eb60fcc5198737104e079c10187d3024231dc3cd83bf097a327c5a988770996074c5ed8b7b014624823adc0f717c61f2a31cc0f70f9618e403080f70f960fcc3ad483597ae2a642a88329033d1ede07b87cb0bca2ffa3adc2a50b9207e43ad861a8cdb018407b87cb0f6e19b43ee83f303ad19b62f585df0fb619b43ef47b781ee1f2c14688268c731f742f585df0fb631bc3ef40618f82018441a86388d271404403887714a918e603080f70f9618e445587dd193603dc63787ca8c73018437083af08fe1d442c2882b007e1f6c2f587dd050616744dd87db0bd61f7403085e503961f7c07b87cb09762e5c45988c4850732ac37083af08fe1d4404a882b0d42186441e83d503a32a040eb8768829b03dc3e58b9d128e2ada030c7d30dc20ebc23f8751012a1614415803f00c205343ed87e70b3a1a8441e860903a207b439b84e90d250746370847f0ea202542c2882b01ee1f2c3db82a5053a088c0718827021a25b40e8802b02f1053607b87cb08fe1d440fc8ad3054a2d344138701050632a2030c7d300c21f74370882b01ee1f2c23f875111621e6c31c81f906b612f42a888a910c613dc25e81f901ee1f2c23f8c6f15f614e44d9888d128a2f9401c814c8f6f11fc3a88203192d18e63e986e1075e11fc3a88585105600fc3ed87e70b3a1a8434c883d110a32b43db81ed0e6d0186370847f0ea220ac03088b10f3618e4658c5eb0fb518e623f875105de03dc3e585df0c721f7a656c6e1105603dc3e5847f0ea22a043b48281051a209c151406188fe1d4413b826b0e0201843b440a781c2029c64e4bff97fe1f7a55bcab70b9132ae07b87cb194227224d7c3d5139120ae370847f04861d423dbc58f1056048427489ae81ef03dc3db4c598fce1a4e0908bce8ac30a04109825c8813052c34940d5826e1582053c0a7019e035405486af003e102415040cf819e2f2261fc2a5053e07c445d49c988fe1d442e481d70b9a067c3b4851304ce1cda1e0c443042a15f20cdc20304d6087a07bc47f0ea20f0407b871d0236163c01f819b0ed2080c61f870104d2272410f87f70d32328c3704c3f995603dc38e83c1093e11fc3a8824103361da4101811b0b1e00fc48a87c1074e1674350883d0446025437049c981ee32b438e49158802272442b43b3847203bc41488bb187d08e614f83b30549066e48a82390b6a084c0cd423984721e045ed8cab0a0e2e2248ac23900ca07f407785e385020a821d9c1fd117508e611c87df0bc61f742d685c917a2171c27b8bdb079e247211cc5b3047217b43ee85c917a224542e34239995616cc1428c5881ef092c0fc82a504721074418870101ee0ecc03281f9170a20c407b824b00f2154426585f90a7132be121849d05d231da1d9c6e104721e6c1d9824b03f211fc3a883c10b1e00fc24182430b3a1a8441e88b5192f2da43b44b478406048463b4239849607e411c829c95f70d7c02f84bd15f508e612589b30472266257dc54f168e252a1e0c47f0ea21f4c57d8c97078132b623f82410ea1325e12186e098cf05646334afb88fe1d4464b87dd0a022bec4a78701195309a43b44c9788fe1d4413b827504d61c0439b87690296325c349c04f0d25325e28281f30296325c0de4c2390522f240c780d103712bee2808b89033e171a57ac401079714042e643c18fa60f043cd84b70bda29843ee43c18bce308c38e84b90bda1f7428081f90a961544175841d0fbe2bec291832b17b62bd41e483cb0781308e175847f0ea2308c1d88ca910d604344818cab8bda1f72654c47f0ea2080c2f687690fba14044a74ca7876600c46254ca5896e233a08bc1dd022d005e00b807c81ef017c07b4ca38b02127c6424ca187ee0f9c0cf8b9117b52726321819e8cbb19744e4863895ff14042e385cd07ee067a55bc3e717b524561f584f717b5067e2d585a917b5035e1078aff122a035c55b819e987f07ac14e4c0f8b02320a5cdc0a104612c8e45282a495a70a7414f81eb104d11fe4be847f14f5229e2ef85ed0bd61f7c3e58c6f0fb511fe23f801f0d2511fe23f82470006029406388a702020a244d987df01de179452d87da88ff091c23f83b90f962b4c3ee87b30bce1f7a569c47f0772303a23fc97d01421a4c1b686e1048e083411488830202040c38e82890afa09143ef85df0fba16ac2d48bdb07fa24fc23f8b229347177c3ee48a7846208a41088ad290a71f7413a827704d61cdc380876901e60fd40a586930e2b013c61f447f86da30ec38a847f0fa51c563708c7b06da113438a86a110a62f8c31b875b8b9e1d6c3ed48538b0211343cd8b9b12be320a38ac8530dc2020463d836d0c12328431b88a70f36268c38a83b7021132863ed85e517c518de31b841313ce))) (q (q (ReplayFast.packedGroup 6 0x18f43fb89370d3223dc24184ab090e12443e4879712ef319c5ba86b289572a4425542bf87c20afa12fc8bb04bd109e3e68a2105122294213496584e62aaa4b0c29f054a07f44d9495f8d4220f434c894701320c445b6873307aa28ca4abc40f0b31251e086811b12061f223f5c947090a053c3a887ea929313ec451494783ba3242496c4cb112524a614280f68363163c0d8490185022da40e3c29f038e212a268c90109a22462490c19302962c32268c76b1242133c26885609243075c1fe83eb151d246635387e092031dac14289a50f9a240448ac5ed0fc124062d98c5c8bf709b42fd48fb807e08343a948f78b060ebc2ce431184e60c42473c40110ae2a5c2e647f584ce2d1a12cc2670406045412bc4a918e906ae2c4880917960a0c517880481a70cac19b804f01a61abc4cd81bd0fea063c12c82570356019246ac3bb0741231604689608d47169c01f8a6d0d4522be15982b107462d8c4b248ab841a309a454c4b302c211f2453c24d0549228635282af05660e8c1d7896518f21de22b3c52b051617722aac5550b8111ae2b3856d10f50536235814c911311ac57d472f88d62ed20e7c46b039d0186397806090f311ac51f487788d62f9a300c60100c1155e2ab806089cb139403041f783ee0182429c8a100c1208e4118060906b11ac4af482b911201821b8c37100c120665ea80608fd71fac03045538aa60182403cc0700c11fee473806082ff05fc030455b8ab601823f7c8f700c11fb64bb80608fcf287403047df96d601822d2c5a500c11f76501806084c3098403047db915e01823e9cb5900c11f2e3f780608f832a4c030479b958601823b4c9a900c11d4656580608c5b18b40304737955e018238ec9e300c11c0655e80608c1b183403046e188d626aa336c9d100c118e64c980608c6f240403045e191f601822eac92900c1059e0b3806088ef11dc030416582ca0182173c2e700c114a6294806088eb11d403045318a620182296c52d00c114862908060888f111c030416182c20182259c4b300c112be2578060896b12d403044c188d61302256c4ad00c112c625880608a6b11ac29a44818902018223dc47b00c111f623e806088f311e4030453988d61f9a293c52700c1112e235844a888b1114030443f887e0182261c46b0a710b9623582e489571fb4030447f89560182204c46b09850f6614289f88767083c39442fb89ea152214bc1f909721542141c3d918b507960488af083a3001c0d1419f89de162c3018949105d03de2d985d90bb603dc48c8c0d04b503de10b8c0d04bd029e0f28ba480c3029c3e080610c721f6a030c06101ee1f7c05387c104960bec4d1414d83aa14e207bc28901ee1f2c0cf814d104e14ac45b419f81ee1f2c05387c107e207420a6c0f70f96029c50287c0814f01840a687dd0bd61f6c0cf80a7052a0a6452e419f829a1f7423f87510bbe1f7c2f587db033e0bbc03080f70f96140c27a8c9917b610544628297103222ca053c14d0fba1b84415847f0ea2161401f80a70bbe1f7c2f587db075e167424180f70f96154450783551166074664c88c4814f1a8441e81d1014e1cda0e8c14d0fba1b84030882b08fe1d4413a891f022a0a0a0cfc47f0ea21b84415814d0fba1f4c0cf879b05de0ebc2c280f70f9600fc0e8859d0bbe120c3f3849f0fbe0d6c38e88d503f2209c5a982a10baa2a220e8c7d3029a1f7441586e108fe1d44350883d014e1cdc0908275123d029e37080f70f9611fc3a8882b012a0ebc0a687dd0d321d6c38080f30d4220f440e876905de0dcc20480a6833f0ebc04a8585007e320c45882b90d32202462a87fa829b067c370882b08fe1d440a683b3195607421d9c14d033e1b841d7847f0ea20254030882b0fa60ecc51987370242092c2e6871d09b6127c5e743b38fa6067c37083af08fe1d4404a806110561f9c2e684db179e046c141414d81ee1f2c370819f08fe1d441fd8701116a1da41d987d307ee0f9c5ed83af012a20ac0a6894f0e6e136c27b8c58876703dc65087ca833f1b841d7882b00c211fc3a88585007e1fdc34c859d033e1f6c2528282833f11fc3a8858510561b841d7803f0fee1a642ce8061033e1f4c24f828384961c720cfc0f715fe1f2a030c47f0ea2161441586e101ee1f2c01f80610e3a19b43e08095075e0a0c2ce84a5093e26ac3ed87d310f21cdc08a83b30fba14046558807123e103c31e819f103e24b21d9c0610e3a11fc3a886e10cda1f042c2882b075e00fc141859d135603dc3e584a50c6e1f6a141c6e10cda1f041d7847f0ea2025441586a10d3220f414183b30fb90a0e350883d0d321b8433687c1075e11fc3a8809500c21c7441582830bc22db44d7891e8f6f127c2ce86a10d3220f45b68957179d0ece3ad8701076632c23adc27707c620fa336c66d00c20bec3ee86390fb603dc3e5875b0f6e120c4d582cd18f60fc41f28c3117b51ede23f87510b0a20ac37080f70f9600fc2ce85df076e1f7c32e879a8eb71a8441e847f0ea203dc3e586390fb61b841d98701116a1da41408ad2876703dc3e580610e3a11fc3a8858510560ecc3b489310e6e07cc5a6466d88fe1d4407b87cb00c20bec42987dd0e3a18e43ed858510561b843e985e10cda1a8441e821d033602343b483b30e0119b623f87510b0a20ac37080f70f9600fc641879b0c6f) (ReplayFast.packedGroup 6 0x8be01181030e9a08bc09482c702b2040c3a6824d03d207e40bc8b57097a263c503422f8f9208bc081874d00461ccc36e8719048a10e41d9c16515390b1e108812915f908be0f481030e9a008c1088733017609e4063857f0b720e8c3c7836d045e0b1c1c783d50896102c1a8833710321654243843705120ecc2ee85db0a36167c2e086a911aa1a142e843b383d2206439980bb04f2031c081874d181a0ecc47187650aa2168425e867d0e31112e1448666858f0db41c682c711ae15f42248419106508be1088393058e28d41174023818e040c3a686dd017616e462185df0fa2008c1d1878f076e22fc1b6885907260b3416789e7093226dc47a844b0ea1008e3ff80bb0bbe1f44081874d041a091c3568a3902061d3410682470d5a0a243e48c4303d21b7439987190292091421c80230a4e1fec2ee839b0e1d1ffe081874d041a091c4df86ac8ed307a4081874d027612e412686ad0af223a424c476183d2164c2ca87d10ed2149c144839f873e1772356cc43045911a6126887e85c312ec49a42378bbe02ea081c6dd01761ccc13a8219048623f41d189df0f1e1ef41b681030e3204542f587cd046e12dc166864d0726020410e87ff0d5a0b8426d8ca508d22be45d9423781761c642f587cd022a090c3e484ef0bbe1f444e98761100d040e08181e990961f32081c3a30f1e277c3de81e90ffe1ab431d880d017609d42c582370f9219341ea85df0fa2040c26d84f50a0617042cc85a10cce0a143b241038746277c3de836d0f1e0b341c984bd194a11a457c8103115d0b8605d858b07aa177c3e885c11042167c3b28bf1051e199c6024237817613bc09088df133107a636e8243017609d42c5884b0f9a07a43e48121191a08743b2808d15ae1bf20f4c4bd06da02ec2c58219059a0e4c0408221103a08741008765021a226c2b882e1014600540f48be5046e05f247ec0bb175e1b7412180bb0b1600fc39989af0e32177c3e8828913a61fdc34c859d104a284c2498797087e23f43fd49d3822a02ec13a858b126208743b2808d17861bf44e8c82913d126be36e824301761ccc13a89570f9213bc0908caf18be1e5c243899982c2092c0fc8999136601824bbc5df0fa1255e25c824b03f2319c4ab8b8f00ca00d43594957849607e425c8976929702ec2ef89d90fa11fae198832b060d0dde3fb86990c76203405d858b007e177c2ce84530c061f441ea83770fd61f3a47ec82b0b62255a425c5eb017520be297852b178216623f5c7bd0ae60be23e7c5270bb11e9621f857c8d2b2f4c1c9449984221aca213c119093102ee3e780bb0d2a109c20183ef0b32319458b475988fe298234ac7cf01761d642e485cd0b56319205dc7cf01761d3412387b313a5109e21380bb073a1d3231fc2450db9109e21387cf0b5216ac2cc863f0d2a1d6632187cc8d2b1f3c21385a71441109e05d874d12fa02ec3a68c43042229ec0818844881b149c2eb40bb8f9e109c58d80ba85f3317c22983a3169502ee4d784270f9e1ccc05d82f90e31079e1258b6905020a7c0f3884a85f31b74121858506da0be4350883d081a1bf42008ad70eca080c1338c8d04421f2404081a91609103606388b50eca16b434a42f986da092c36e82430b0a00fc17c87cd03f220c45b486fd0eca023445a86350c7a1a0c49b840d07461e3c4fc855b097a16a427b88fd13a2252c2a587c917e2146c21b8a3d0ba30b8c236440d8f9a0db42ce84ab0922121c3cb87c912ce0eec47e89f885f3092c3d98a2081771b7412182f9040215d42bd8213042a1d94359825910ae1bf43cb82cf0b0a24c431d880d0c0a18d434181c9001604540b48373007e0eec4fc8393003e1e943e48a130176224c3f585230f9902ee35f87d1147a168c1718751086e225c46f847108da13c40a885d10be602ec3ac42f982d21b741218585007e0be43e6840d0fee1a6441783a30f1e0db45a889f885f30be408a86dd0486161401f84a503ba103431d87f70c0a1a6425385e50b3a1e5c3e883a306da28544fcc63f18a1278e471829c928f30d41c842f982d21b741218585007e086435f877b0f4e09f41448281050e26cc3e8876500ce106c101893104ce096431a87f70f2e072434c85e50f9a07f41af882f07460db41d0875110ee0be4593839308021bf4051800b041120be38c859d104a124c5098797059a1f02206c931105e1d941008281129e075c206863e905f24c4417876504e6251a4e8c491090e1e5c47e87c88bf712cc0fc84f70a42152a104c2090bf52336286812b153d060628788cd030229a24d7c4270f9e26bc4e4c509146631342e349af8f9a26bc42a89d29377080c134821e935f13fc289863f1222166209ac0810445049e09a81270d6526ae36e89a9916a268e3fc8c82932716ac574495f829630f24a3cbe10df9109e21387190dba090c3de83af012a161401f87cf128e1f3425288f70d4220f44c9822312e608044af4993884e1c643e7811b022a1f243998907144125ce34c897316d9257e2c284db068a1f2428784fb0a1a1ccc2cc893106221d944d186fc928f1c6412187bd075e02542c2803f0a76251c4c986a10d32257c41e8b6d0dfa088c1ea8201040617343b2850718ca268e1408bac93271ef447b848314c2284a213c6dd04861ef41d78095007e109c0fc883104961bf45b48765116a)) (q (ReplayFast.packedGroup 6 0x7640a8854b0aa21b741c38805078625dc42587cd0b66148c5f883590b31032e02f8719003602de3cb80310db9024e2ca809280eb25f405b80750e9902de040801b0f92017c38c806b007e046c093821d0fee1a64049c7970176161c0358c830db9006e065801b00eb0124049802280371b74011884b0f9a07cc06580810f920bac21b805f0e32122c05d804906e601ac3a6811b024e02dc10e87650c6a18f42d082030392187440782250bbe136c27685bb0fa20a244a58075018e2b4464080030146002c00d82c3036e192c0c281a30c8a09440df827e8007000c05140758046212c3e681f300921bf461e8b4315be01d406c8106824f012401180bb04ee09ac37e895f0ec9032e3e4884b0f9a008c05d81f312fa1d34065827704d61bf43b281bb05022b7a065c6dd016e1d942ca82eb086e017c38c848b0176161c42587cd009201ac3d386bf0236080c0cd886b101e18d431e863b07461a0c30e880d08aa177c15b85bb0fa20e5c387828911262fc44a5851b00ce2fb42ff86fd011a2b4205bc02310961f340f9805f0e3202ec035828104260a74150824701c606ec3a686fd0236023410e863d0c7618744068a4d0bbe16ec3e880cb016e1ca2049cc43025a29ea042c1970b6a1582024c0bb00922eba03ac2990311012603a80490f7a1b7437e80bb13be049c41489770a52008c0f980bb0b1201ac02f87190f4e1dec35f828b0fbe14bc2d88599105e0c8c2858941090612c423f854d021a1e5c3e4834d00620ae417a89710cae024c0428809110a0ab2093c02303e608dc53e87d080eb02ec4bb87bd00d61b7402f87190926165447b86a1107a008c02481f30dfa2d0c01181f300d602ec12382890e9a2b7c04a881d03761d92024c0bb004601d43a6804904e21d940f982370fa20a14123829c80931ef403a874d0dba02ec1f180c70b12008c04783af0bbe07cc3e881270906199c3e48049021a05f425885270f2e0f6415c87650b4219a426d81ab037905f6024810d018e02ec1f1808f024e120c01181f3075e1624035859502fa16740218699037a202435484db0aa9012633387c901760f8c035808f018e049c24183af0bbe1f442c4805f0e32008c0d287a70ef625c415e82c105721e5c403859502fa167435086990c12202446c8a950506137c2fa80488357120c05d85df0fa2008c0f9804302fa12c4293854d00df01bc0f4417d80d616542ce86a10c3e03340718a5a8267050453d4127875e008c0f981270282141456c8841068d049e03580bb0bbe1f4401181f300be1c643d3877b0d7e1f2450981270a4e1c744308bc11195049e2c48595086e167434b86990d062024354837b0aaa0c9c26d84df0356152c0a889fa80eb02ec3de83e304ee026436e802303e600fc05d858900d6017c38c83af0bbe18642ce87d10906284c24985050e3901ae02f863f0e31017e011805f0dba090c3a6813314f5017e05d8baf0046049c4ab87c9058e02ec2bf81cf0eca20c437e802303da01d402f824d0e9a1b7401f88b5045e18d43cb8683097a00ec1af88530a9e05f424384371515017e03a805f12ae1f2416380bb0afe073c3b288310dfa008c0f68b3f0f2e1b74117874d154e11a40358b5a845f00fc4d44075858e01d401184f90a1616642d88bf080eb0b1c01181ed045e01d43a6824d037a01ac553407580ea12f43cb89570f9212cc2ca80bb0afe073c3b2883113561bf2117c075097a1e5c259859512ae1f2416380bb0afe073c3b288310dfa008c459822f13561d32117c1ed102d07a61978362814f1fe445a4075858e073c01181ed014e152c2a8852300ca01bc03a81b7127a05f20e7c023049607b45b441bb8046308c5e4850b09f2181a0c4c82901b22f120abc213051e073a081cbed131503ee0cb84fd0375008e081874d048e040c3a680bb0046083411d828912ed008e39980bb02ae1d9413785a101f6112c081874d00461ef40f4816515660f8c11785df0fa2149c144839f0fdd055e0f480bb050203dc4bb40fb82ae03ec3b281030e9a1ab412681e903f22da20abc1030e9a1ab412681e903f2112c6388979002a126207dc733017609bc2d086ad0896008c3de81030e9a15fc3e484ef01f6055c086812911be2acc33d889082af040c3a686ad049a07a40fc844b02f22d5c25e898f054903ee081874d090e02ec39986ad049a112c04086dd00461ef41d781e90afe1afc0a780fb0dfa2acc11b81570fa220a459740fb886e13bc13785a107c617443348bb910f61704235868505821ac41558189022203ea356c1030e9a1ccc38c80bb0b2a1b7401187bd075e124c2bf82450b3a1a644428a570f92199e4df8a7a8ba31aa4404827907c61552225c10305b725f43a640f79786274407b422d841a091c116422f8dba0ebc0f487330176120c23f84b10f922ee43cb402382061d3401181050df9008e081874d0dba008c1178719048a02ec39984ef0f921d840f4857f041a091c16d86ad045a110c040844b0f2e1e3c2cfc0311272209216dc1030e9a008c05d873309de2782117c0bb0e6613bc3e484db03d2040c3a684b905b61da2011c1030e9a07a4011822f0b3e07e425c824d18cd167e081874d03d208bc01181310886112c3c7879701761d8410886dd0afe1c641228031104a1a8430482471485112e25b889a845f08bc163c2370fa1) (ReplayFast.packedGroup 6 0x1ac05b87b900be10dc3d5843d0ad60d0c1a0803f0dae024c34b86a10d0620f423980df0e5a241c081c5eb0f69037e2c2877300b61aec06c89c3043e020c08f8a1a81b309d413382730f6a1d7c5fc86f68197241c3da40b7816e03162f287b0816f017c21b87ab00d602cc2c2803f0a0202dc3898493129e1d7c06285e700361b5c03788f70f222ce43d140c58b0a1a8441e89310bce1cb400d8903168a04344dd40b780be10dc3d580758972298202fc06b016e1ec401f805f0f56121c02486830d2e16142ce80750166179c062872d13921e8c1d786d6818b017c3d58487007e01242c28685110a1a2441e8121191a237c3af80bb89b6253a03ac05f0f56121c01f80490b0a02dc3d88685110a1a2441e87b901761ed42f6801b00ea1cb4277812108a101d61a1834103e60a2403a8713023620540cd84db0ebe10944ea40bb807e017c3d5848700921a0c34b80b70f6216142ce87b901761e8c3428885018a006c64286d6818b186c20e88030eea272426d879103621cb205dc3a712aa006c32e879080bf017c3d880b7807e123402486830d2e1b5c049c48d0b0a00fc1218c8511ee17ac2f2801b0f462f8c3da405f80be01ae12186d680bf017c38984b9007e01ac34b8683009212443c8809314c202ce2ef87b481271ee432e87b9003617b4049406b8dae01ac00d85e70bda1ee4049cc030f6901ae01f858500de1e4425c8219012601ac16683bf0ab1024e25c81f90d261ed42ef87b900eb092c637406f876e254a035c2cd077e23fc1b6864d169e1dc202fc585007e0864249824100921a0c34b859d07461b5c64288f7076e006c3d18bfd0f2101261a0834308d9008e5e885c909fe02ca00dc01b0e9a01bc4be401b8036212c3e680930962017c03a8a1300de02ec3e48587009201ac011803f03e602dc2ef859d0fa20e8c293836d0cda1fbc17b8392816f008c42587cd03e6017c38c80750f92046c05d8587003601ac350883d033616944bb409380de1e3c04986fd0046212c3e681f30f2e02ec03a87c900d6017c38c86dd0062031414082a101c602da062c6dd0dfa01d403780bb0f92161c0358765045e0b6a05bc2db023609dc6254093812601bc03a801b10961f3402480b70a422fb461b898a816f008c42587cd03e601bc03a8049018a013458180b71315031642587cd0046024c037801b0092038406d8bed07da1fb406240938046212c3e681f300ea01bc00d8049017620a407781bb0a522e1405b898b1606037c63980cb012621844bb40cb837a153419481ac816f212c3e6804900462fb45bc89ca80df01bc3b280bb0036212c3e685df0fa216cc14287ce80df08dc3e88049016e1d340118c43025a006c22380a10932212c3e6852706da15f446b850b03ea032c06c854d00de06dc0c6806481b3212c3e681f30045032e1a88818816f020405d80750f92006c42587cd00d6017c38c80230236049c40e8a130bbe1f440f980b70962214c38e88b309b60dda05bc0bb00d6020440e87f70d32017c03a8a130f92161c01f878f0b39024e42587cd004613e4285859880eb006c42587cd0046141423f87cb161e1f6a034c0690c62077a00dc84b0f9a0124011801b0a0a01d41d1878f096e0b346528ae315f22e0a03ac05f0e3201d400d84930b2a02ec2bf806b0b3a1a8441e809302d6032c05b802310961f34282804900d612dc1668ae315b202043a681270439032e024805f0e320eec05b40938036008c04981330e99024e02f87190036124c2ca806b017615fc2ce86a10c12032c06c801b0b2a017c38c849300ea032c03580bb0afe16743508609029e01241b6802305ae275c36e809301621acc37e8081025e110c0ca883881b301241b6806b0726020405886dc819701ac05d857f0b3a1a84304883d00920db401186dd01261bf406580d90eca052c1098c3d0f0e040a06cc0bb0afe0124011884b0f9a1414035819b103a04340408467131611045f640cb80920eec3cb806b017615fc2ce869f0c460adc17a8389071602ec1a6804905ae275c1b6802310961f3428289ef0aa211642ef845d0fa1024e04680b080eb017c38c804900ea0eec3cb86dd0062006c249806b0b2a02ec2bf83a30b3a1a843158171021a12540ec869f0c461a5c341802310961f34282839b012611bc28d854d069a0bd415b84670ae2175c4bb4093809201d41dd879700be1c6436e80310036124c2ca806b017615fc1d1859d0d42182405880810c5605c4086849503b21a7c311836d0046212c3e68505086a119c15b82d707120bd44eb834d08ba15f4359854d09aa1cbc26181d3138901d602f87190036124c03a82e30b2a02ec2bf804906da008c42587cd0a0a01ac04987970dba1e3c018859d0d421a7c304862b0c4612540ec80cb056e0b5c17a834d0aa21164058808113ae0e444db857d0f5228f2065c36d1481024e25b830280eb006c2ca802310961f34282804900d601d43cb84b7059a32941dd8ad913da2b8c21a874d021a02040938c4908e101d602f871905d61b74018802310961f3400d850500d602ec2bf878f0b3a1a5c350869f0d0618ac3118473092a0bcc28d81d91741006e00d87970f9210dc02f8719091602ec2c3884b0f9a01ac3d3877b0d7e130403a874d0236024c3508699107a18ac442819b149a0aec3b284db09da137c065817502e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc06287b50bbe1ee41f8852710c61c4a039c07700d600843d580c50f6a02cc3d1858906820cfc2ae859300e61ee43c88527093a0ae460d8a4a80ef00843d580c50f6a02cc3d1858906820cfc24184b109661e4438982b905e2022432b880907e215742af859307a6292c1bc87b909b60f5429382f50a9a01dc2ee406b80421eac06287b501661e8c186830b0612016c02c805706820cfc15b808904c2120c25884b30f220b6416f871300d6106c17883330e8e046432b872d1012256442d83e306f6023c36b4261804202cc13082d9003208dc173830484c303143da83330a92149c1fd40d988521e42039c4b10b261ee429382e70fa6218413080d911660d440398bc0883b12c405987a3074e1072214c089084b07a4211c4b108430b9c11b82fc883b0b9c11b81e905f9106e06287b501661e8c2c48341067e0eac24e82b905e2195c404888511ba114c1ba85bb06f1008621f841b0f2201ac3a381030f6211fc060879100d61d1c05984651432008411640c1828a030220dc0c50f6a0fec06287b5100e0fa2059c0b30113031404444178962149c3ee4049890e012220ac4b103d205d415e82e70fa6279c17e40b3816603143da8413836e0fea024c4370091040e0628102880b1c4c1f8c6d7018a1ed42bf8341067e02de12280b687a7164c0db87b8816710143c8806b01661d1a060c1310c8d02ce1f8827107f202cc3dc80c10333260406c40c18b620dbc13f8c3b072205c41e98211013e030403281990e85101620283f104e20fe40f482cd096e0b6c47f827f01b102ce06280b2880b1014138841305ca20ea209c0c5080a16543d58487086e012405987b90d0a22141f8827107f21ed40f482db003609fc06c85230bba01dc4e6854f0e5a12f452b8712880b0fc413883f9080a07a416d827f0fa60362202c27107e20fe42028406881702cc3dc440786da2bba202c3f104e20fe406287b504fe03644c083fb8bbe1ee21fcc1b1035a0b6a1fbc5dd07eb089445943f3895a10fc46743f1818a1ed41f4c5eb0f610f9e17388d482e30bcc03c82da823f06dc4c040df86ee032c27b85c4818b03143d885e501bd0316062811f0b520fc209cc1a30b99047e0628bab07cd037e06287b90c3621540db83e70996175a062c0c500661d1c06f88c10c8e0314019874701be04e453d40df8e26031408f85f10f62179c3dc861b10fa21545b38c010e5a136c03287ab087207f411e85f881ab07a42a840c5818a1ee42d380d50f2201ac3a382470cbd031606280d50f2201ac3a38341067e164c2c0849d0bca1ec42f380df07d2167434f862305e20ae43d1817d177a17242e685ab02e10fa611e813394b603d447189b305390316186805700b60c241858059155a1d6406240d581aa049c3d183e90bca1ec425881e902660f9c1f8c5ab01b2068c32143e98f72072c1b883e78b922f4414580d887cb06dc2eb43d982fa17221dfc4b103d20ef611b82c7077303d403288e30a52153a156c587055908261368208833f04540cf439f847e329a1cdc58f16c10e2e2c388d887130c5462240f7850a03da1bbc17513f10d9611f8b208337162c0cd436384962c8a1b0c58f19190d761a88c62819705d4065424f849e18a21adc17d17b10d662dc89f286ab1074205434f883a101a1a3c41d08090cbe20e8362864710741b24303883a106a00dc43100350bd6217801a85e710b400d42db8856006a163c433003503d607a801a857b104c00d429987d2006a145c3e7003509fe1f2801a84e30ee400d4237877a006a117c429003508961b0801a83eb0d7400d41e986b6006a0e7c423003506fe210801a8377105400d41b7882e006a0d8c355003506b61f8801a83570fe400d41a387ee006a0cac34f003506261fa801a81e303c400d418587f6006a0bec3f3003503ce079801a82eb0efc00d41718a0e0362099c5211211049e00d83f3077e032c2e4411f876a1b5a083c50d0c59036600380050c8d03562f385f10f721e6c3d840cb8ae616a42d589f881270b9c23e406b8dae047c3d1806b0946024c00d803f0486025447b86a1107a032c3da80b3103a041c3dc40cb8066047c3d183ab067e0d0403584a3048600fc47b869f0c460bc415c87ab087e0adc350883d012a024c00d80cb0e2603542ab872d021a036410e411f80d6024c00d80330bca17ac3dc87b50b4e0fcc3ef88271409041e4d2875e80d7024c00d80cb0e2600cc3d884b300d61ee429387fd1166149c45b406b80d6037e1db86d680d71ec401f80330b0a032c3898093003601ac06f80b30d3e188c2598341067e17ec08387ab093a0bc415b82b919121e8a083c1f90d262f5c62982d281bf12cc2ce85df093a1ed43d581f917ae314c2fd82d30d25024e2f380930f7200cc29385ed112a1ed2065c58506820cfc01f82410dae02de25483b700620bcc309859c80bf0d0c1a0833f086e122415c8654806702dc3dc805f086e00cc00d85ed0f6a169c3d585f118021ec2049c5f10f6102262f687b4806702dc3dc80930f62197402f84370f5602dc3dc80930f62032c035843d0ad616143b980570d760d0c1a0833f007e0b943c8849115ca1e8c4aa83ab0d2e1a8434f886b0d0620f43118473044228a404482f3001e17dc0b5860b0065032e06c872d01be1bdc13b80ca81bf2fec3da826b0ebe03cc4f44093891a) (ReplayFast.packedGroup 6 0x1f1c30d8855125a10b222ec8a50539116e079839c867b2a8c144833d105111660db83a0868316041a084508897091436d4057848e015a224c23705b510d614082470d5e0a72219c0f500c910c615e82da885f141c57543fb8f86171c2e48bd109ee0fea216c5a70b922f441fd442b91c62da2214c1b710650a162d982850829107628584f9034d106e1d1801a81ab12f406a4415836e176a209cc3f053a03d445d440d80be1392205c7d3034d0fee14581a6861710fc290899511fe13d42da84d901fe2f4a107c6e7008717b412280430bbe15fc353820f07f60c2c01f8a5b0ead0c2e1f3859d104a120c24f87a10fb205d40f4843f06160b1a1fdc3e701ea0194205803f07f61d5a205c3e70b3a209424187a1080b07a41dc43fb93660cf2107c6a7048a010c2ef857f07ce1f1c10787d9093e23dc2af803f0bda1d5c123830f0f420ae41f8870707c6023c1bc89710cde0464304873d121a038c56e43f181e6296a187c1e9096208dc17383b908420b1c18289b50031083e2f6857f048a010c1f386a708fe177c10787a1104a00fc3ab830f044a26cc032833d82ce31b2187c3b914b5083e2bf824500860f9c2ef8169095a07a417d823705ce108418282c905a2289c01e82bd00d5010e1d7804307f5067e4ca830e81cb0dbc13f87e88087010c1da85df0d4e2204066c4b7059a193447f80ab835a09fc5134043876e0ebc1da83a3048a15fc1fd83f1092620d42ef86a70d8e22043ec81e9086e067c15e88e3041e1d5c08d804307aa06240d68707144e023413b821d0c6a18f431d86030d0624dc40684db08aa153415b851b0a4a11b403282e300ce0bfc0fa802b01ca02aa021c75711c62b3407180f501e60194383808d04ee087431e863b0c3a2034228845509b616ec15b854d019a0e5c2928043067a1b42107c6a70926067c47182bd06da07a41078c3b159a2c9c108844901ea279c03285250a9a133c2be420f8d4e073c52d419f83d201ac16d83f907aa062413f8707144e238c03285250a9a13e439e82790cfa067c2d087570ede083c64543fb8bbe1f1a1f8c5eb076a177c44087e307d30db4173841511a90f9e24988350b390f4e3f1834380be30021a0c43506190cfe3f181cb067e21f439e433f875e160c0e582450b92171c5e883d509b6140427b87d9144e046424f83ef05161c1c075808f015e12fc30a4077811a01da186c20d0af90bee29082fa861706b4467827f09ea289a104c36d07cd00860108208855b008426e426180420ab2118c021100907d601085fe808b00840224159804229aa084c0210cb10366010866480bb008402e405f82b2043402f861b0b5616a42d681091552098406c859703ea069c50f8a2b040609042498a230333025444c88f681b3036411881990c3508c60ac861b0b5616a40038bd30f8208c2184c6090062023c05842f1902226e216fc1b1058d09860fa80d902b2186c2d585a90ae2001c5318bd308c212e4118c5e5151d07d630d80d90333179c09c414189461c42084c1590cea05640a08131028a19c40fa82310332042411881590262051413080310d49098612381f504620eac30d85930332120c130824511ee291435042d981ea26ca130c0d900be0982084c1dd0906036402f810904c3288c5c4839c82130eac30d859302b2091447b86a10c122f344be8a5b01020422118c19902b204c40a2861b046212dc33042318bca2f320fac1590262051402f87788333056409880d90ae22f4c23040d98b5616a430d844d01b106065af86ce82b3186c2d585a90ae211340ac8007000a0abc06c846682f320043fc810282b315c442f41038df628a4364405f8b5616a42b882d30206119c02f8a7b149104a609883128207040c22d861b01821732081c5a90b560b4c30d8571089a118406cc5e5151903161fe83948183179c0be4089818e028a02fc0c10b5216ac16985ad0ae2086432d80d900be02240628467030214345808a63144a096451140c58b5216ac169865b04320364062805e81b316a42d582d30ae6196c1ca85711062302c28688cd08ce007c34840c588b61732060c0c70c3608642f385a90b560b4c2b9817d072a1b4428685cc811315c42d485ab05a6086404480c70182119c08685ad0ae6120c0628393072a0e8c1fe8af7000e001410182690cc221ac25d89c6818b15c42d485ab05a6086404480c70182320423340c18b5216ac16985730a1a170c00280a30729022630d80890dea2bd4059c5e50f3902262d4865b0c9901de11f81dd022a2c4c18840738bca1f0a02fc5ab0b5215c423084650a1a143c02dc007128501660478245161223da02bcaed14b101260db840c806702041184021818a1ed42f680c50f6a104c010859500921e44202830d00ae016c184830b00b202cc3d180210b2a0eac02f8aad092200cc3a3834306820cfc12681030f6227940fc814f18e211cc0158b250d0d012611b802100661d1c024871300d601944d9815d18d901ae0fa80f5003500ee124812902b225144d988a5007605e2024c049004200cc53d87468093008401987470b2a03143da80c10f560124342888514ae1cb4096813f0c8d008606287b507d2008405987a300d60e8c1d383ab0f220b9c25881e9083a0c1400c833106662cc4163406b818a102c03580890362149c0db8861033101ae03580d900e6)) (q (ReplayFast.packedGroup 6 0x28b404f82dc8353100464a81a9122e2d741ca42dd8802018c2e682dd10ad17be2db80610bde17d22fbc5ad00be1d9a2fac5f111cd17be5d38be10bde12741b087f70d32163c01f89268bdf179c3b745bd8242114a2dbc38100c116d604f83950de62e0430843818802031c07983d900c60e042d485ab0676287c00380050642027c34788f30fea2e2a19dc4010b9a254419d8a0105e915a61eb8230833b16d410b819c8acb08dc0db8415882a01ac4594405859e02841c9439182fa101427140e586da09c41c8401182ea0392006c2c30022003405a4517830a172228ac487158e225a27dc09f12662f4c4c44261887e1194233847f0a2d071e1ec85cd0ae616a428a838e81ef15a41b58c2904c1018e02f85c880c303dc39e85e50bbe1cec030874900be171a030c0f70e7a177c39d806100c6091c39286cd012a00fc1258709047a071c2c1873513ba1eda1aec4db12e503de0308063048e1c94366809504961c2411e81c706ba1a8434c883d01ee1cd44ee849f179e08745b684db0b7a25cc39d40f78b9e018407b87390be217ac39d81cb11ca13ec2e340f786ba1a8441e806100c6091c39286cd012a08f42c180f70e4e080c540822316ee0434481435d8512018c1238725007e1b341258709047a071c030858311ee209424f8493094a1cac39a83710e721f3c29385b106ba289225ac289018b0314636421f8952091453b41c78c0e0182031c06305121cf414385e50bce1ce4219896080c7018c2ba823b018b071c14e4063853a197c39e85e501890186030872500c6087c636442986da1a5210fc73100c21c944be8a7b01fa17d2062c8e30e71018e030872505121cf414385e70bca10cc52d873880c31cc430180630e7a018414389b308521cac06285e70866179439c85df0e7605f42c2803f044a0f2c1638735074627aa062c73d05021c9c10f86a1107a1b3445a86eb0bde215c4188b93018910a639e82870bca1cf439c85df0e76179c0be843309c5029e0b084b50b6d018639880630e7a17dc2b2873b00c2179c39c817d02ea07a406585c505b60af451840618e72180c2c2803f0e56018438486cd076e2094350883d0c12029c5c980c510ae1bac0468365163e1262053c585007e0edc41286a10c1220f402f8af508520d9437540618e72180c2c2803f10e2092c0f388310d9a018439386eb014e01ba2b2c0630ac90c0e1dd83028bff03cc0c484e28bef018c2f2873c885305f442b81d70dd617fc39340c58b5216ac51283fd0ae215cc2ba884f0e4e080c02f86030b0a26ec11186eb010203141ca8b0312d5018e031842888db2df445285ba88531ce414485f10bd61cec2d384148667161401f8395071e02041d1884880c7180c398846d0e76018c2388a250bda10a40d681b10c4a15cc2d986130e4e140c19985f70e6918962b3861f88660bd2309c5d30c17238c2a645f78b0a00fc1ca838f010205d440e86cd13461caa238c5af16e1018e144806288db14ec2d388e51126148c20c8a31144a0ff42e241c584e22c9a0aac5f70ca21894154846d08e207140aa421f8bbe1cea009c21f07362d0410282070026293a27dc1bb09f503162b985a90b56279c0628a248887059422384b101250f8622183e08c0f0ebc366460384861b322ffc8b50d9917e62008c3a86070b9c181883a8beb028433845ef80be171c2e483ef09f713ec60c45c387760c1a2ddc06501ea0a8a0a6c4b9044a153c2a884cb029916de12589b3114a265a0f0c1e1147516962f285998d4e1f922cbc5f10bce1f8a2c5c5810b0a1f541a587528b0f19343ce445984e20db422c413d825604f4004455983460a2c5474557822a12a443544e382ea11ae0f482c688bb06c417a43818b5a0d6c2e4432d83d21522170c0a11929097e09e82e0835f0284189411d915a04720cbc24b08d611720a5c24b03f211ac14e411d8d2204fc5cd40fb849605845b740d38b7209ac13b8a510ede02143834097812e0b041c0811c819f07c402581bc80ab065c27e844101f606d423381f100a9021604280d30d5e06bc067814b144e16dc05f8c9d009a013c3c1825e8297052c029868b003e266c00a81bd031e0cb403e8064835f034c3578b99179203cc611882901a202fc0c78a2709c6144c3f185ef0fc9034e06983370f02289a069c0d30d5e155a069c28101a6096c0d7855881a702fc0698a268ab31abc611855881a7052c069868a8ab3052c06d801f0d15155e0a58a730379008e30d80230b8d155630d85c709ee2d94297c3ef124513963508609118913760468277007e0f8c1d7843b8c3223da1f0c4bb11350dfe418837f07390f6e4d989c100c90dfe126888312de2e6c345411183121c1a06cc4f109c20442007c3ab093a0ae42c6844f06fe114c55f85690876003c043837900020f6c1f080d889b31634404888506f20dec1b4836b012e0dd4088c111046112fe404888515a9004e0098011043912660be85c4892b0894032432988c20ca42a4442f846e10ba0fec1fd00c910ae123842a8917177c3e243fb8a760fea244c28b0346069a217c1b700d62fba0fdc1fb11110fee1fd85a90b5610bc09c81a688b70bcc195801a885b091c21684890f8e179c22d448991c617e223ec1a30b89116e216845b14b511ce45282a288d726cc07a836288d328442b7442d8f8630442f587c50bca) (ReplayFast.packedGroup 6 0x5fc3ea40158dc6162c010876b10621c0c2ba857b041a23ec3a98243116a1fdc34c8c8300de154c3ea40038102092c010876b106205d400185790af608343c9875301460e3c00f825f002a0f540be87d50fc22ec403088711232078414485ba800700842368159000630e43a9803b0906029c2de857711d20aca01dc6e310621c0c3b588b50fee1a6431d880d04861f8c2c982eb0b1600842ce80670ab5000e418803b0005056623687e3004205f42ef87e080cf1e741b682711232166c2c3817d01961f542e2838f086e2cd2010c8310e061dac3e186e30042019c05380b9073a1d4a05cc03f0cb5019e3ea86e30ed620c4381820d11f61d4c12182691162196c3ce85390ab500863e186e304961dac4188703004215e4106821511f607dc3a980090cb6097c03340218f8620c438186e3011e0ebc125876b04da00841ef80b90fc20d2c3a982430bce1ae43f1836705122df418f856e817317b4010406789221e72010c76b049609b441887030dc6023c1d785830f0a1b0c23687e31232168c250834b00c21d4c1218203116a18d431e81c9126e207c05e865d04fa26cc128825300ce062c0c380b900420afc0ac465d8dc620c4381876b08da0d2c3a988b50c7a24dc3f185930cb6120c12588a50b760a8c44680e3005625b2236c24b051211b232dc243116a17f63fc88f684db20c4381826d04d201845948752814f092c2fe8539014e180232cc8c118722dfc4c44657894201820c7c18f00c106ce0d9806085ef0bdc36746558fe21db2328cadd00c1191e0f484b70aa1191627e8511151d15661088558885b10b43a5463f96920182318c79f0c9a1f12316c8f70b3a10b4554458782fa0f2c2c340df82fa0db406f460f8c1e0ebc1ec87c70aca20420f9c51303e60ce451945cb8d96127c36d85830bde2d542e5862d0dce1ecc238823d048e16743678699110a237c26d85cd12e62e344d3460d8c1a1b9c316c5e70bdd18362f7860d12150c7e2d385d90a6a21e418b831f142a17141b6834e8c43029c1bb4607837623922f7c5ef0dc6181c2f286e6877307a425883b88bdf17bc3104629832e271a310cc2f0b9108d61508235054917be2f784f70346288c2e346138972118a2f7c28b0bdd180e301860d0dc918461d5861912a9183647284710c1a1064479460d8b4e2f42303c1b711c9180e2f6828908e206dc2ed85670b6210cc47981b10c4a06b436d82ef0d9e091c59745f988fe0ca628183288bdf068c47945cb8b26165437385cb0dc6149c2f788950dc917be2c986e70b2a172c371852711c2164c37385ed036d172e2c986e70b96164c37382890bdd17d61d586da8bdf164c37385db0b4e17ac37245e9828a12b449a45cb8be206da2dec1750fd116de45680608b6b28cc03045058a0a018222bc59508ad15be2d387a48aaf0a2c347451d853210c2097c12f00c113ee0038005056110562d881bb0829136622382b48943017c4364137826e0182189c313063a0d1a218c4310346315a218ca9b030a1be21bbc1f70c010bde1d183b5075e1d2c1db874509b20bdc1bb40df83d210c406f42f7819605f42e284db09f61d5c326874f09422c9c15b8c9306da0b8c46182f7086e0b6c22782bd0cee037c3418b370ea50dde0be8b2712ea032c1b683a1057a251c3c9837710ba17e227dc17d164e06dc41d82f705b513661db8745075e1d2c1da84c50eae15942d785b1145606b449f44a1890e1282262c5df0ea912861f484970ea510f621e81510a3911a64f68060875b2964030417f82c205fa07bc4a1075a0ae44048885179603dc1bc445f83e60182225c4f711dd108e1fe8990881707a422988df056e108a1f0c16911060f821cac39507f717ac38243e1978e2e6c348439584961ecc47881968703179c03c433b916a22e203cc1e7032e092c3d9837f0dce1dbc3ab803f067607e42aa8363053a1c1c14389b300f221dc24188b504860d262c28c868677092c3d98597032d0c86046896485db13c427088090b02127415c8ab109b101ee03d832e85bb0db417c415b82b60604176832101e60f645f082dd0b5216ac04e833b17ed0c865d385e70f410bb60ad8bdd0bce049a095c12b07c106a621c870a82b706a40c0879500c20bb43e1888f085a1efc3a5889f007e04840ad84870642061407981e90b9a0b1c26d83a316590c863e18795111e1efc243842d0e9600fc44f832116aa1672190c795111e1efc216874b0d4220f41b08b070ec5056e3ca815b09b62e242e683ef0815056e3ca888f0f7e0184216874b024220c436d815b160e1d8c1338c5f076a0c3a176c1810f2a17943e3861b0be21592170c69d0c421a6444286a10c560464175853b03ba13a424284c512fe16f4176860c83030604030883103521c5c216874b15520b82176c51b05da14fa170c2e10f8630941fd87630762099c101855685c312a401f82e10b3a31f41d8818485c31a8441e89310ec6075c2f88184842316a45c841a98352112c38b41a9847a1b6c12184690e95060610881811062271a0c0c06107022e9c20082eb072a060427d87570bd21d4a0c0c401030206a44c54181813e06020d4c23d035221440c041a985d608f42ba88430db206040d483490add084617585ef072a2e9c2cb85b68353017c42184010b96027c17081a908be1844108832089f713ec2da43958802))) (q (q (ReplayFast.packedGroup 6 0x220458c41f7893e046422982b70389060e06f81778c360f62051c0830eae037c4be8a7b0142028c3454155848a2c62072c0830eae037c0c4809f01c9037e04187570f8e037c092c3f10e0d037e041875706fe1c8c29d833f0fca010c3508609075e09145ca40838106034c3f285550e0e186c13982148107020c4d685550e0e0494391808301be090c0aa8a5f0c79055645a81e70edd04960418243007e14ec2f687e50aaa1c1c04683d30fb2046c63f8ca28227087440e81128107037c121853b01061f1c04a814b0e460cfc3f280430d421a6441e875b123e2a043838113822a02143b7408381be161412180830ede080c092880a822306c46344083824a055408981110fb2020c3d080df0b0a090c01f892b0e4607e425c886702ee1fdc34c806f087e18dc3ed852111d20c741694155822604443ec80830f42037c12184f501560554140817b12561c8a0bdc1f90972092c5c785ba82ef037c2c28243007e08740868177022a24dc391869f00de03ea0bbc0ad016a1c8c015824b0305055604080e4824b0204046870703120392089c1110fb2141404187a101be090c32b845f0fca044c383808d024a207410e876f021a0a040f68433031e04f2092c585048600fc31e87f7126e1a64056806f03ee1c8a089c6570fca14142c28243007e0624079808504da1dbc0898081103a1a2c3fb812f0d3201bc3e5411381e607b4089804d1365044e07980e08223161401f80830f42090c6418699110a1a8441e849d04e2044408d814b0e4504461cd821d056e0442041c37301be1614121803f0f1a1b1c17580cd0fb20fa424384370b3a1a5c35086990d0620f444280830026046c089812502a90446040808d02220e5a06fc3b5075e22043e380cd07460ed444083af0f8e037c3f2823911020ed41d787c707d21f6421b848703d20e8c2c285ff11c61c1c16786350c761fdc341880d0d32083c39184bd01aa07ec2a784db00ca146c0e988df089e115c0868121056e0b8c0bb817a859f1f64121821d0676259408d82cf04961c8a11cc881076a0ebc3e3808d0bfe1c1a07ac8bb01ea08e21c9c11507250e7e30a88c4872703ac139839e86cf000c38f434b89722652043c36b010e0df213ec5a904f90186322806083e707cc03041a5834a24a20e3c1a5038d056e0d2815a830306940c04261834a098219cc33900c102160428060867b06945bb431f989e0182173c41d00c10b565c38060859f104c030411d823a018202ac05500c10afe43a80608047008c03040cf819e018214dcc1d00c10a1e21a806085072484030405b834a016a06bc1a501ad09f65ce806084db1c54030425f987e0182129c9f700c105ee0bd806084a32574030421590fa01820ffcc0900c107de411806083e30b5403041ef974601820e6c1a5039907b656f806083c72aec03041e18d5e01820edc98500c107264fa8060837b2324030404d809a0182025c04b00c106460c88060831b063403041b983c601820dac4ff00c1068627e80608327069428c404f809e01820c5c19300c1061e0f68060829306940a44147834a051a0b7c1a5034105660dc806080a7014c03041438a22018209fc51300c104f60da8060825b06f4030410989f20182080c50b00c103f62848060814f143c03040a3825a0182036c13f00c1019e0a18060806707bc030402183e2018200ac6e30f8600543f0802100ce00cc21b80030e3e09142ca849311ee1a64442858314f6043422884db0b8d019e001871f048a1f0c0108595092623dc34c8885002a1f842c185a700be16a42d587d5151e10dc53d810d08a2136c2cb8138804300543f080210f8500be01781da8043000c38f8245075e091c53d897d0f66043404087e30b260f14223813101fa04043ea8287004227f447b402180061c7c34c8809110a28dc3ce82e7090214dc26a84cb0b8d0056001871f048e005425a8042802b000c38f87c3048e0834010806700c22aec3ea85830f0a1b0c34c806d0e060f8c07b879d0fe617b400a406d8f860084033805780ae0182033c067011e1c0c2f685df01e62a8c3f14067834a000c38f8245075e028c0218289153a0ecc0b380a700ce185405880af0062038c3ce806d0e0603ac00a406d848e000c469829b03fe01b450540a7953a091c48040a38d32019e40483af0b06019c38183e30ba20dec2f686a709b613ac15b8289036e2a743ed84750bb9019e19e86a680431f0c001871f048a124c2ca88f70d3222140108a5700671f54106824717d500860308acf0f86091c106806115761f54001871f048a165424988f70d32221401d88df09da137c1d78bcb086e2024350862b0d2e1a0c2c1878500660a0c1e381090c5e00840a8846f02de2b040ef40218f86160c40483af048e00cc14187850d8608c40108a2e8077043453d40218f860f8c02b8702802b06dc11b82e715c21592004cb9707b5000e0f388310006002412585ed0bce1f843f1828916fa0c7c300400980061dac4188703041a1b8c3a983b501d6090c3d688b480070084001803b0af6085400a80090f3a0b3c0ba8392807711b4001802100ce1e740ba80a30ea600ec24180a7027a2b9a051c00312f9019e236800305d6019c4be875280070084001879d002a11b403386590ea5019e3f185930ed6092c3ce86e30b1620c43818243116a1fdc34c8c8300de) (ReplayFast.packedGroup 6 0x28c38385df01ad03d621981ec81af1c1401d86fb01ae171c2e484f706ad035e382803b0df616a460583570c85028e051828913b2035c07a85d308321be45e887050bda028a07ac0a30bb6169c47c40d7906e23e2051c03b0df611c406b870506ae181c05140d7836e238c144804301062004350883d0ace176c2dd85b30496091c37786ed0da6066a021c0d70e0a17ac38188e301ea035c38285eb0e06177c38385ed00761bec07b804281eb03d406b87050bd61c0c2ef87070bda00ec37d85030df209fc0dd86250a860fda07bc459085e0b9207ac0d70e0a17ac38185df08e21c1a06bc44d00be035c54285c681af00ec37d85e50be21c1c1ad8c131292181c37c40d38b0a24c205dc0f513c502ae0d681c4810700ec37d8a090dda08f41f080828147228c27b8c6080af0514094403b80ae1c142f5803b0e06028c37484b303f202ec3838527178202aa05dc057121d028e05d870301461bfc01d843f00ae1c142ef87070a4e17e4055c2890f9e20ac2d886f88147200434c88850e06015c382803b093e17b42ef87070a4e0a2405187cf10562b6c08c84ef0b62157432086f911c61bd42588bc08147149c3e7882b0b621be408081b1063d015e01d80570b5a02ac40086a1107a084c05186ed01f61584374891b0d921e941d780950dfe1b4c4b9849f09b60d12055c08303ce015e02b870301a61bbc05186ed141202aa069c5b504fa117c07e83391816171a066c62102fd015e02b8904818310fc02f8a7b06360c3202bc5a70b922f4401d85b900ae0a2c1b8843080af0dcc1a783c911c900ee01d87050bbe1c1c02b870300760fea05dc2450d91015e144805713c5020e36482450dd1015e02b82470dd9015e01d870501061bbc2f685df00ad020e50488010d4220f401d821906e6093c10181028077020c37780a30dda28240558657007502ae133820306e605e2051c3730739020e01d805f0502075c1088bd10df2084c4ed403b8106079c01d86ed01061bfc37486d30482200434c88850176237a01dc0830b5a00ec38186ff03ae253c5e8829b09b613dc37c828b01ae0e9c11e824d08721ba2041c0830dd200ec38183810295020e476803b0e061bfc243837301061c1c37780a308e223942da81f307921be2041c1690dde00ec38186ff090e16542c183730106179c05180550dda172c31482030331028e37f8083073a1bb4120820304ce21aa041c10d023629ec376403b80760e54374403b8dfe020c37a86c916760914376803b1569020e17586c902d214ec37f84870b2a160c37886b5075e09142ce86970d321a0c442848f01061c1c59b843d01461bbc14386ed0da602541ae8a4c81472f2c21b85a304162bca041c6ff090e16542c187b302ae091c37786ed04061b4c0cc4057850a1c1a02ac05500ae0e7202ac0fd0b8e186c06085b4808711fc38e40238046020c4d6402381061f942bf80550fb2052c3918245093e010c3508699107a2214011875701a6046c5a0821d033613bc046876f010a1c1a011c02301061f9402a814b0e46010c34c87d901c6028c1ea83f1093e091c215865112b60464277838a8147008c04187e500aa052c39180430d3e188c3ec849f01c60fc438380a30f8e138c3d08881006202aa051c02301061f9402a814b0e46010c34c87d90afe038c3c686c707c603dc566405581461f1c06680550e4607e4125817b136605340bf4113850207b202ac02301c6015405187c7019a1e8444080310952020c3f280430d3e188c05540e5825e18fa055c271038a0b1c15b88728147020c3f283af0146023c08980ab0eae090c3ad84dd0c2a12a424880e48227015401180e31599028e02a802301c62b3438383af01061f942bf82eb07e21d5c01f8243012a028c31e87f7126e1a64107806f01cb1c8c06fc1f9049612aa051c0d3103a044c3b78723050205ea050c2bd05e9015602a875701421f1c051812501570dfc39183af01061f9402186a1048a0c22051c8e301421f1c1d780830fca01543ab837f0e46010c34c857f0f420fc4323870709b6141404785d0814301543ab80ab088213d40508467071a08b2050c14514e90156121803f01061f942bf82ef0f8e03340c480ab0f42220427a80550fee1a64107859d00de1c8c241852110cd0156383808d01061f940698243116a08743b7810d00aa0d2c1888722810714ec04187c7067e1c8c01185550e0e03ac0a540838046155438380eb02ed008e0518023135901b6036868a80470284041875706fe1c8c29d833f00461f1a050c0a10fca17b405140a181421f6429d83d28143028c1da80830eae0dfc39182450a76160406f84ef0fca0cfc3e380e5126e1a7c1f3897d0142186c10684d910890396041875706fe1c8c12280a3076a2eec4be40df81061d5c1bf872301460ed4122853b087217b43f2833f0f8e0394340860901be1e8410684430c360e944be40e58a76020c3ab837f0e46028c2f687e5067e1f1c1da82450872046424f8581148e15742ce86a10c12037c072836f0b560d02072c7a10a76020c3ab837f0e460cfc3e383030145037e1bf81550e45028e0418757014610ac3b740a381061d5c1bf872303061f9402186990d52221405180e50e0e09e42bf80df0b4207ec3ec84ef0b820f540fb41fb83061f94041875706fe1c8c02186a10c12037c12280cd0f42)) (q (ReplayFast.packedGroup 6 0xfbc01d415b82b600ea105c213188108262548bf503f706943cf417187da00ea059c4a5122a124c0b484a50eee041c0b484a50eee165c1088a8f0832239202ac05502e2000202ac0b300aa20441b683b5074605f4203898700be0f04450405582e2000402a80b38bbe1e7a02ac17100020ed418a8055016507de0d68846836f059c23d4171876e0ed41d181b703ee204422c82e503f605c413f81ad182d05c60b882f3116610cc29885dc83f716bc29683e483ef0ed40db83af0746159421784150ae6169c2d783a103e613ec0d687ae83e70b6c0ca8913034d079e0db800083531e0401d41a580aa0636145891082f30af42244149811e02343a541238bfa247a06cc74f05ee06a2007c3ab1012221400740cb82460362052c0cb0931015602a853b014a052424386e101e6259c471864682930d0c0528055029205e438d830f0c4d05e605280550292127c24e830f0e210526241817d079603cc1c886270e22127438d40f3890e124c38d40a580aa14ec052817d079603cc248848712ce01d43cc40f3814a05f402a84830bf60e442e6853b0a0e03cc54640a580aa14ec05285fb0292141c5468007000a0abc24e84250cc1052605285fb03f2015424180750aa210340d8868f01e7127460b40a583f20154241853b0922121c4b380750aa21e640d880a5182d01560798054827305e438b411f82322ad2079c8e309ee173411a80d5886608bc56240a589ee0c5c220861280eb07e406a405581e601d40b4811f0b9a01540c281a302fa001c0028a2b0686171c0a480a5154901562da81a300aa28aa08fc139047a01d4079811f0002164c0d285b50cae068c0c6868f0236079a0d2c075022a04e411e80f3023e00042c981a503cf17bc0e5c3af11ee02544b941a58b9a06360be848882c70b7c16381e9182d04e6079813901e6173407981630aea171a0b1c17d0912160c2dc8431030a0f54002800700ea047c00085930bde2284052808f048a167434c822b1456060c5b680b90176195c532407581e601d42e385cd027215d40c2817d000a298c12680a5045501d603a80f3027101d65318a2b00ea090c2f7407583f203cc06a8c170b0a0014003811f0002164c0b185ef114201bc34c880903f2035460b85b90b9a01d41ea843102fa1224347808f1299058e003800505620ad445440f3823e00042c98507000e00142f788a102c603cc2838005000e0ac415a853b151a160407e850109b622a45318149023229ec174844b031a21aa0b1c507048a052c53140f38a0e001400388a10a762a3407e84db02c610e4086812114c628ac12681f904522624453857501e60f64052411f836e047a0c6c1990109047e08f862507ea231a08fc85501fa141c08f853b05162a340038005056a0ac430188a1031a120c2438638831b0a2c00380050d4605f424485b908620f542d38183115628aa0c1c08f048609cc21d417981721c320bbc48702c716542c08b2c82ab00540aa415b818e14720aac7530fc20bbc3e1414d8eaa2cac390409f813e00ea094c5ed0e41049622c8000823b0db41dd8b9e81ef0b3400880e4801f0bb400740d78b1e00fc1208300819b02644b240a384fa03dc2ab85c8810b09cc0ad803a8003053400040778be20d9a036c24b0199008e0c4803a800300040cb872280030534036876f00021b9c011860f0b3101b60368757029a01dc10180d700da1d5c1208585007e186c32b83d90dce1f643e3811b093e0662000c06d0eae09042c2814d00ee00fc042828100761b9c0e48023011a1f8c35385a5094a22f432b83d90b3a1f643e386a10d3220f43048809110a2ae400040778dce04a403b803b00da1d5c08a803f0dce08fc01187e301461f1c2c885a5094a2efc0cc88f70b9a018c2b5869909b630b43ec40a38fc62f742d240778dce008c3f185a500da1d5c11f808d06221fdc34c863b101a008c3f180770f4209cc08a803f0c36165c25288f70f8e05f424c864d06da136c17c87d8801b058c0c689c4800301b43ab808d094a09042c2878d0d8e046c1c382230ad608143be845108aa000426d82ad09ce193c1e18a270272028c1b283b501d60032051c585074e02641eb406d81ae1b9c011806d00be17240518211144e165c145406d86fe1c8c3ec806d0f42035c08e81cb024a1b9c122827d0b922f442978a270076258c145412586fe1c8c3ec811901ae04740e5806d0f420eac15c849f0b92171c1ea84db08a619fc40f837b010225f208ec7c70dce035c011859702ed01b61bf87230fb2127c0368119023a00ec09287c702aa1f94277820f04f21a64442838b0d4e17b452b83d502af05d41dc846a82ab04943e38127029b1b9c094c0230b2d04961b9839d023b04143e380d7039615542cb851680db091c53d85b700d9040e079803a81ef068c16a40d78fca1a9c01186e68147017c5e8408382be046c4dd403b81ae00ec374404383c20a8201dc1030e0e03dc37680a30e06010c37f808310021a84315803b0df6091c54e814f09360472081c0a30bca1c0a07bc0430dfe028c38184970b02020c4008699110a1a8441e803b0df6035c37486d301ee0d8424285eb0dde1c142d682e1034a0f6408186f481ef028c38180f70e0a17c401d86fb07b20d6c605813f0b99040e1b683bb04120c0c1e4888a81ef028c2f5870281af028c1ca87028147) (ReplayFast.packedGroup 6 0x7a400781a5016a02dc065c3af0dc902de24385950b021674350883d019a1d54305837f03a60754636400f834a11343c486c507aa02dc3e280cb067614842c9815b001e0c043cf400f8b0212741d5800f10dd032e0d280b70f8a160422687890d8a02d41ea82e70b260cb43cf83e9093a0eac15c859d0d322024442837906f60da41b580cb06e902de0d281ad04fe2a6c05b831f071902de0d281ad04fe2a6c29080b50326069437281a5035a09fc54d8593016a1484196879f0232111460786a10c5605ac10f81d9029e15341a680b70901064e39084b310cd02de3cf858105c602dc372416b823206943cf82830dc902d60d2810f0dca043c0d281eb00461f1405a81ef0a7608bc3eb83371536132c0b583f50e42046424f81930b260f8c26d83af05d204cc0cc875483d702d408781ef034a14ec11787d7066e2a6c265816b07ea1c8408c849f09b604cc3aa86e504fa18ec406840a82d7069405a810f0a7608bc3eb81ef07c6136c1ea879f07d2008c099875504e6048418186e4821f177c0c940df91c624ba05ac29904fe064c2c983e309b60f540d2853b016a122c17885df02660fa437287550a0a0c24047818304e6082441f87210c2a037a05ac27f0326069424581a5016a1b9417783e0816b07a414c819307c6136c1ea808f060e0fd405a854f03d60fc205ac3af0bbe069439086c50b0607a41758593090612c425b859d0fae1a5c350869902ee093c341860910122f2c08780e3016a0df40b582aa860f0f8c0c983d5075e177c14c808f0b0607a413f8593034a1504099875507fe14a411b824f01c629c433786a106fa0dec316856d056e121c13683070a0a00ac139897a87ff07a41f8c433049d064e20382e7026615142658541032607a419b81a5153624bc515817506370bbc0d341cf88660a4c0e7419383260b9e0f382890695064e0c9850507c6069429d813306760b9418482e709ea0cdc2038125034d0c263cf822f0eaa0a6413983fe85cf0cec0998193063613d428283e3066e136c17382ef14550b9e4aa869907560dcc14c82e106120524367419387c60cdc26d83d5034a064c1f482e70f321efc1d583f1099604cc19d868f0e9e255414c82e10d310fc619b82e707ce0d52173c33705ce120c615849d0c4e0cec1e983f10e210b9e0c982e70f2a06941ea84db07c60fa4099831b85de1d12173c1a507aa136c1f1819307d2283417380550be90b9e1f184db07aa0c6c2ce86a10d3220f444286a908060ae4216840108a20484173840787920f341f2440187c6136c1ea856b0ac620b420044038d52221426d83d5097e113c229842d0ac60484200c5c105ce09dc14c431b8aba157c01f842d05720c6a1f4ca0d0f3e1f5c3e2849d07560ae425f86990b3a15742af831a832709fc19b8193021213ec0924193834a0cdc1f4819287db0a141ae41cf839e0fb421943ff87aa09fc14c87c5013218421fdc1e706950fde149806487eb12f40f4886287e312cc00081bf10c50f8e0a583e287df0a2415185bb039e0fb61a0834a87d7177c37243e9899e132c1aa43e786720c7c34743e585120d721f1c9c707b60f8609986ce87b704cc5af43d38ae20ce418f84fb08f10f1e1d2861b078b0cec17ec28906b5006617e801906090f0e51683fd07d62a0c22585c68783090c36f43b7841e17321d9c0bf12390e962f381a4873b0e042e6436f8962323a105c36f04150bce0f382f281bb013406e439b8fee202446d8222865b12c419643958d421a6441e888500250e4604e82b284c70c74142835a842f062c10b80bf04c50e361a2835583ce0002078c0f105320bd21a7c34106b5031e063834e81b7031c1aa40c3818e030a01dc0db0075037606e803a81e303c401d4185830a00ea0d5c1ab00750a6614c803a809b013401d404f809e00ea04ec09d007503be077803a8717100401d405380a600ea028c05100750e261ff803a8703100c01d40bf817e00ea068c0d100750dfe2e784c286e3173c29b40018bae00021aec5db00010d6e2ec80008697177400043458a5a0002148c29100010a4e1498000868714c40004289851200021a0c52b00010cfe29180008677149c00043398b62000218fc5af00010c762d980008027163c00941f5805207d20e5c03f0395060e1d781828637163433541c780c6071a18bc3170671025e2c680968333160c0cc431584820d12187c5810a290c2e23f830a861316242e8405989520162181c3b7195d0c061f4830e8107163c04142fb887e17e217cc24309b902b61db80ac80df165403742ed848a328a170c0990eb50a0e122881a84fb08fc13e41d7834a075a069c24101a50036097800c842f085c14142df887e17a2129c47f05f500ce0198252845f113411742d5896e311a030c50500c10b3e0018776856b000c4f84055876e0152158c1a5055b00543a94189831200ea0ddc1bb0001031612380c485370c5c1c4428f88320002143c41700010a161478000838b00440ba82cd03d212dc1b68a5311fe07dc27d4049809200020c4c189038906060468095030200ea13ec08d062109e64b385c684db179c2ef81a50fad01ee03d854881c3038401d424f846e0af400d4133848e04ca126c35f110d08e61f583ca820b041401d42358a5212544d0422f92ce2ea43f04229834a13120ebc55903ad08562f6879e841f)))) (q (q (q (ReplayFast.packedGroup 6 0xd9c0f481e706960d0419d8433083605da087c03b020213bc0f682450bd60a240f3834b07ca0ce418f810f06820cec2198439047e0e8c02a82790035043e1f2831f06720c74144834b0bd6091408c849f09de1dac137810f0872317c3a9801518da11dc092410f951e0e8c1d780550f8606b40f94101820217ac1b381e705120d2c1a080f4820307b401d849f048a17ac06281e707ca0c7419c810108be1d4c15a876b021e09ac10187c304ae093c3ce410187ca0c7c19c82890696031401d8267039e1d4c5158341067604040d884330aa2006c11b84c0839f0c7c19c831d048a127c08d827705f2057c101886b074601540f982790036073c12787c284f30cac0f48a8e842f078413341ed82c607b401d8217018a1b3a10bc6cb0bd61b8c1448119093e13bc2c089c704ea26c462f83d5047e085c219423f87460bca0f6c163051217ac11f82890bd607b4371426782060a8212ec31f068a0d6a127c573063e2a3c4f381ad066508fe21986e3042f0d041fd41db845a09c421441bf863a0fb20ddc1030512010a066c0cd00c906d60da8a628347132428f418b875e046c24f80d70d4225cc41e84db0629058e2f786e482bb0c7c19f8354821f00fc04a83af024623dc0cc869905d216fc5b64109863a0a441a7403b847e00ea051c4b106de2f040df403b81461f5c2ef803b01f7092c07d8289049610cc0ae869b060d00ee01d825d0e9e028c60f87d7007e1c6c14482410bd6085c08486df04fa0be43fb87bf0d3216741d181e7049d042612e874f01461f5c01d871b0bd61f5414482170dbe0be43df810f05d605d40f4824f021206ec1a0833f08661a3c0d68162821f00ec12e874f011a028c3eb82410bd61f5460f803f0f32015441286a10c1202b407181ec8213028c3eb845f0a9a043c084810103460b6a01dc03b0146177c3eb403b847e00ea05fc1030512092c239403b81461f5c14485eb05721f5200bc04d01c200ec05f834703b6005c0c58312847f028c2f687d684132c6c13c41a383761a3a0cbc4cd09961f72051c0a30bce028c0d1861b07ca17c4147896681e70a2430d82fd07ca092c1b180790686267414e40a3832e09743a7803f0e36099c051899f0dbe08fc64980f302461efc10483b5190a21ac3508203107a17dc13e8096841309743a782670146267c36f871b047e03cc09187bf024e0f643cc82590bed048e01f812281471c6c12e874f0dbe08fc0d181b5027e1a3c58d85330f7e16ac13385c9014608241ea83a9107e0e7a133c71b034609743a7803f0efe1b04649824101e60b64042899f04e6099c3b385f70dbe02541d788f703321a8434c856d040a081c315880907360c941d9896703ba129c08b8b1d14cd0b660d18a6f0be2068c0da813f0d1e16ac16c8a6e85cf0f440f080dd07ee0a82079c9fd01e60f1a0c8c45f027a04b40c8804d00c90a2e0c285cc83472c5c0d187bf05161a3c1fe85c50c360b9c0d187bf05161a3c1fe85c5074a186a183c1e707c9068e0d185e7034a0b9e2f287d483470a2c347839d129e1d9c30d85c507aa068c195825d0e9e0f041d3825d0e9e09a42c88099007e18642f8859d0faa120c4d0428b8b560a2c14783e48517179c2d5828b0b890b662f2826d83760f9212ec25d0fae09b40d287d50bca03120dcc3ad05b206e2136c26d0be21f52136c26d01890ae60818a5c8557019407782a0853f0e2402980e081f7229407d421793fa238c10b40c58512031212ec5ed04b909fe077806483730a7414f81b90865097609984f2849f1f541ae83f907cd085e0b484830c4e03cc0f4833b0a9d033618e8291019908262e385c917a206d4107868e83eb0c7c1ae41ef86be15320f5c289067e0d6a0eac38505ae275c1c141bf86760fdc1e9816a8327079c1ae404b806209146078679142d005e02583370656005c0964037809a008414486e50426072418e8217123a02fc3558a9b006e1e7c0678be9013a0d5c07040cf80ce050c0674037806e0d4c03e416b86760d6a07dc2890545035601f889c819b063c12e40cb8dca090c46240b789461e7c24b87d7091a10fc2418093094a1c842468160813f080c07d876c812f0e2c2e44019813e0062017c1750ae626340d688ea8033008c4ba400f834a02d437283db001e07a400c87c5046e0db40d6827f012e238c54d84d509a6035400d802f061a1d52007c1a50dca0f6c00785950e4216043cf8055023e20943e286a1004620f413e81330ea9025e05a81e90c1500be0d286e507b61c84226802f00461f145f480190f3d00be0d286e507b6003c21b87210232127c05a81bf012e164c2c083d504e609f404686350c7a18ec3fb86830c3a181434c802f00de238c2a6851b09aa135c0fa8ad1016d025e19f860a803308dc1b9809703d2003c22680b5019a00641718075019618d447186830a9a146c22b40cd834a12f40f484870b2a032c3fb869911ee1b92065c60b034a1c842c084d509ae04cc3aa8931016f15843b6409786e607a400781a5090e16542c0844d02b602dc065859d0d2e1a84341883d019a1d5404b851b08ae0b8c11b80190a8e091c1f74019936a006204bc3d5016a032c0d2858102b6003c2ca84870b3a1a644048087110a07a43c486c50a92153425e81d90e42046421c809715922dcc27881510462316c04786e48197069406540b782b6) (ReplayFast.packedGroup 6 0x238c26d82b70a9a0e5c292808905962a6a042c03b00ea136c46f83008097004c2ef804b0ea6004c1d287548097004c2ef80130b2600ec042824100f2058c02587e105160604268812704b21e72025c1630206127c120816902420694007808b0f8a138c3cf825900961db40ec85e2811706940b1819904061db414082b8810b0d9c03c807f834a052c39040798bce004a038c28103b2099a02ec339051e0d72014c0d104b5006e22f80288027006c2f68012806f0d042a54013818a004a016c2891289004e00d803b00e20dcc03c87550d8a00fc2c78013005a127c120811b0dca0ed4075808d01160bb2016c07100f21d5401682430dc900b6038807900261d5400d802d076a00dc027c0c30d4100de016803b00e201e43aa858f007e006c6428c0f090e04d40d6402d80e201e43724013807601c403c87550b1e00fc009801b0dca090c03f811b05da1a8441e8387006e0794111802d01020a2417686a10c5618241da825d00ba087c14181c1009e2c6202ec79f010a2f7a016c7550dca00fc17683b5005900de10082030eda03340778036805b1d54372824302360a24350862b0c120dcc016828303b23054150402d8eaa046c372824302ee00fc1878327086e1a8441e83870c121a5c341849f0b1e1b141ca802d0122086c16185f30c9605443248b7308de0c640e1853d034500b611180b1040a00b42f9404f86ae1e2436280e301da039c070805d009e03e203fc01300e2028c03cc0130036186c58d85c70be228c2038c01b0076227c03c80710eaa1f1437282430196127c03f40cb8486006c1d4803f00761c84061866f0d4225a4642879f090e26640d640c38c12032a03fc11b03d901c603c889f003600ec5aa807f093e01c43a586db0d7a2c2c08f80d5023603ac045c6a10d3220f43048885070e0c54111808b06ca15ac1028bf280e300ec03c807f0036004c30d82890c1a0f94122818b12c61d142f8828f0ea6238c2da824f0542031c032807106a20cc4113407f803600ec30680f30e1601fc1e3807680ff186c1f280f30512121c09c8663051e030a03cc013003600ec03c87c5074e1d5401f87890d8a1b9412180a3093e046c03f812303320b0407ec2030efa09ea051c721030e092c01440858676117c0514079802600ec30d807901fa046414483e504ba073c042823d0c1a04f40c581a7027e0e72042c20f010904f653f839d145504660f0802881fb006c5aa803b00f2186c07e874b023e046c0bb84db073a0edc0d385f103d61f0a07ec03b0026006c08c85f10c361d4c07e839d076e07ac5154119823e062c30640798c36004c03c80f305120f9412e81cf0232083c1c08a628233173404281b480f3006c5aa8013007601e438587170d96072c086807701fa117c127825703220e741db81d10279043e10781a6810b09fc1734013818a006c0428013010d027e1e982fc80270214009801b012f0f1c2f88752810b00ec009801b0242025c0428273013e127c12085ed0be21f8419d8263021e080c43583b50dc9027e04280970026006c01d811904e604842f883670bda1c8409a809f093a0ec4435413586761c843cf81f90145021604b803f0076004c00d8085048217b437282ed0d4220f41b0876d063a0a140b58bde810b025c00d80850233090c4924085812e00ec009801b00ee048408c85ed0e421b9404f8085076a04d443541198676120c24e83c50ae20f4c1438bc103f21c4204bc03b024200fc2c0801300360f1c0d6809704e6047c2f883670d861b8c0f682ed07260e5204bc013078e186c01d801b012e047c08c85f103031b8c0c587c2823f090c306411980260f1c0f9836681b30cec47180a280530a7401482a480270314009402981de0fda009c01b0076004c01480878bda1d52042c1f904ad00a62ca84870b0217c42f686e504863214350883d06c21db419081fd0fc1004e2ca803b090e160421b801b0c3600a40b480130d6e1d0417b86cf0be20914176875301b21a5c350869909b613c427086830c12202404280eb01160bf428d833f08de0544043874b0846264c515408787be023c0438568810b186c1ce83b7078628ac216833f06b6047c0f787448027006c01d860d048204642ca8487086e062c00982ec805300ec00d802900f21c2a014c595090e160421b81210c1a0ed41218c850396004e34b86a10d320214341883d110a08740148181002507f612b810903f9095e14281090555093e30d8293069d07be1fb88e303dd072e121848702ee136c0e541b5827e06d20c5c095031507ce2f8801a83db0e9c04c83df176e03520e7c34306b506c605480e08037006c30d8306835b00ec24b82ce803703ec00d4135867a1db2087c15f0e7d04064ff80dc803700ec080813503ce0a241f2834b06720c7c54d801b0fc2003c1a081b10c3d006e0f6810103ce00ec09a83e506720c7c0878a9b05120d2c28d8721023209142748177068610cc22d803b09d2077424f801b046e09c4346879f0f8a2214213410f95360ebc08781ad0f8904d60f681010e42091401d849f0b0203143aa803f0236079c1f2831d06720c7c3b68a9b040606643e281ad021e167443586a104d220f40818135053d043e1d181f300a9006e29f834d00360bd411b827107aa0fa2080c1ed00760404277810f051203145af870b024209d418185eb0e22)) (q (ReplayFast.packedGroup 6 0x28aa030c1e908be03242a84049809206c419d81c107a5016e02f8bd100be070c2e4820f14550076098801d0259010e0738119153500a61428042804f17c406e4025804e03e401385f10049009e0a080270dca0a242f586e30676062c0b581eb07a5009e013802904320504144804b00c201b412e816f0156016c0e54061828217b40bf81c70be203f2013c029167a0504144804b00ce01b4013825d00f6039c03085eb153501ee0b780e50052090c01f81b1038e07b402a80690b3a1a8441e86ab02de034408680e503da0acc0cd807b0afa0c7443440678282067c0c8812f00ce17b4355419f8bda05fe2f880008283050402f85e707b1050e13e88b50e1905061f585e7005206c40a185df02821e7c0e38197038a02420a0c04b0e4208640d885e50281050e2f385df004e01fa0a0c2590fc21db40c58201041606d402d819e821704bc5e9407b93ae084c0688143021a066a012c05f004900063f0833b031607ac1e9807b00020a3c0fd40fd8fc207ec19c83c481f3017c1ec40dd8f3a0d9c1c987528187030c001406997ea01a41b340bb822a2c52034cbf5028100be124817e805301a40d1820d00520a246368165005e1f842f8825d00da2a6c0d781da805300a403fc5e50fc100a60d8818b01ba062c106824703be06c42f380bb0d5603e40b28701021600a403f40dd81ba03f408741d583a21aaa0d1c0690bbe0a246368165041a00bc2f58c39034608b2007c1d5001d0826550800e819f033c0074025804a0822108c2d5001d080614d800e83ef07dc00741ff8472003a0e2c1c5001d075e0eb800e83f708bc00741f3852e003a060c0c1001d0446088800e823b047400740f781ee003a0bdc17b001d0036006800e80cf019c0074137826e003a053c0a7001d07c632b800e83df191c00741ed857e003a0f5c2fb001d07960ff800e80c30184007412f825e003a0f1c631001d077e0f1800e82ff05fc00741d185be003a0e7c377001d018e031800e83970984007412b8256003a0e3c3f3001d070e108800e80bf017c00741c18652003a008c011001d067e0cf800e8373094c00741b58616003a083c107001d015e02b800e836712bc00741b1887e003a0d6c7db001d068e5e6800e83431cdc0074197895a003a0c8c5e1001d063e2ea800e831711fc00740e581ca003a019c033001d00d601a800e830f2a7c007418188c6003a0bec335001d05de128800e82df0b4c007415f8c9a003a0acc1f1001d055e5d4800e82a7213400741518fce003a0a2cb75001d050e599800e827f2be4007413d8796003a09dc40f001d04e6524800e826b2a1c007413188d2003a090c02510c9046e27a800e82330684007410f88ca003a07ec145001d03e6098800e81e712dc00740ed85a2003a074c0250589039e0a1800e81c3143400740dd85ae003a06bc461001d0346233800e8197110400740c98a0a003a061c4b9001d02be280800e814b04ec007409f8592003a042c2cd001d020e25d800e8103204c007407f8a5205ba034c75500d201e62f5875280db0ce41364069801e10fc23f829b0bbe0cec04f404b80da003a01dc339063e28aa017c00f087e11fc19d829b07a62112014c00f08fe2652013c00f08fe141422f82350a950096226800e803f03bc0f088bb00ca063c0148158801f01e400740138206097c10b82951176013406e81b101c2095400f81b2801f009c03f8013001e0202009c04b019600ec052802702c6004c0c582b0802700ec052849f02c60ebc01380130b2618b434c86a10c12032c03481030f121f840128a5b005d009601d811b093e004c2c9800f075e2f2c04a80930246009407e4081847a06e2034c069004e01fe00985df0f8a0694039406980d2009c0658133002901a602580130b26009c01d8163075e023c034849f048a23dc34c807f019600bc08d8b6c80ff058c009859300d2091401d849f11ee1a84304808f075e009c065802f0236048c06480ae80d3032c03f402f85621d52013c0130bbe009c00780c3048e06e2013c0130bbe032c01381270fc2021401380cb001e049c3f081e908be05d417581630076029408d8169138e127c00985930b020234017808302be18d431d820304d21a0c302880d0602102c21b889709b60adc2a6851b08de115c0a982e305520bfc329802b0c66260c63580e903bd00be14080f5005e06f2013c0cb02c600ec052811b02d2271c24f8581001e015406a86a10c56033414181d9004e020404680230206038402689b304cd009e01d811b0d4218ac10f8027107a16040348222819b07ec3ce40698076127c34c8885023616042b58455054e1a843158609001e0a0c10f80ad057607043be8068813b027435540a5814a032e2f2801281871d540be8b1b14fe1732052c0130bbe01fe03f836681470e04087400f80261794007409384860662048c7dd032e024c0e98370801f004c2ef800e810b040c01184e2801f01e40078085002a1f840be8271038d021603c8133001d012e2ef8012801f004c03c800f04521d4a007c0130bbe012c139803b024201e4009859302c6090c190863b0fee203434c8c0f001e1f840d683670f3a0604052817d09b60b72007c163048600ec009859306421fdc34c8c0f0c76203409081a50f3e07a40428721001e127c06b88f707461f1416382db02ae10cc15e840b112e) (ReplayFast.packedGroup 6 0x1a8402e80f3107a036c602831102b200f43f54009841a091c04180a500110066042836d02be04741dd840504120c341e680db035e0cdc02b8186802f03cc1268036802704740af80850106092c044813f0072051401a83370b8607e4191400b8016004c00b8019043204cc2f582ac8027000400582eb0b2a27cc00986c50f121b943aa824300461c8424980270fc2011408a8043075e025447b81990d421a642b68205040e18ac404839b022e0c9400f404380861f12022c0130016009c3f085e50375009e000875500461c8424986e5048616540e2803f0f8a045404540238206008c3f085e5017d008e0f48075016a02840ab40138002002c01381690926040400980230bd609d408a80450dc6048c02187ba808f1fdc34c80d4808b000408a82750926040c00387f10bbe080c036886b074607a407980df047d008e00585eb0ea604842ef806d11c607bc088811b1455004e011803f00f2011c17785df002601ec03683e5063e0112023c03f00461eea013c00b004e17ac1b385df01e601b447181ef0222046c5314043810a062201fc0f300c1008e0428175004603dc1cb8391071d009e2ef80be8017009c005403791c600dc03240278bda005e123897d02a6026a005c001002e002c0138373155216542f686e50eaa1db404a824304060cf411085f10bce1fdc3f0869911ee124c390824b005b07e401681450d55005e2f68bdf0192117c07985e7002d007e58e80e8802f0a242a582a1068209fa005c001002e009c1b98aa90b2a0e9c0d4801f020217b437287550e420254249811511ee024c34c856d040a081c4048b6d07360c941eb83d5056e002c2f887e103f605f410888d10ac2014407f814680171e2436281a905022a6c263819d0462002c355402b8ae204ea00fc24b051a09fc1b14017804e0dcc14081a9039217b40218a9b003e005c2f388bc804f0e64082800105d600ac2f686e50eaa1c842ca810113e60ed4249859d0d4220f401389310eda0a0408e809d033a0d5c0f14027810a0bac01380e502e2078a017c5710af2032c613402b825617b4013c09d0239005e0de801700c9001e1408a5c8003001c0608000804b0d9c498876a800f000430680251552012c1e381010056001c034803f005e0a2412e802700da03f40708a2b143e02e40d3402f878e01a401288110292164c039859d0d4220f4304802f04fa011c3a2403f83e20002003c001009606c40cb810703e20124144825d007e01b4003403f800200ac0f8860d078e016c1ef807700c600fc059818280c7025c000405b804a3042017c5e506cd00ae000804b02020f1c30680251552017c0738b55005601a40f8805b0386018c5e8803f07aa083c051859d14c6025434c811516d900ae000804b0362065c083802b0386018c1078007800e00140174049809205940c740498002012c0158197078e06c401780ed0122035a017c147055e043a015c197014e06b408581a08003027c015820d004a00bc05480490f8a1b94390824703be0a241d7808f048a08ec0a78167016e1e7c25480310162185c302817303b207741518001086502de1068289048e08ec0b281d4809300ac04f80a9004a17b402440a98b2600bc01285df0f8a1b943908583075e023c12280a90b3e1e7a054c5df03a2063c0b286aa813f00ac04f80c4809301242f58014813f027c015402f82c2063c017409f841a091c11581530bbe026a015c02b004a2aa414480cf01521f143aa86e5007e0ebc04f80b7021a1e7c39088250952016435080b9107a1db4131827d0686034205bc0250f8a0ebc0cb80d90ab602f43f08721016e035405c86a10eda20f4304827d118a034204fc02501521f1437283af0eaa00ac14480cf155203740368049017e1f8412e8721016e2a6c06a86a10c56027c3cf80bb03750376372875501ba043439080250f8a02543cf83af007e167a06ec0d917bd02f60d88343036d02a601580a9025e17b402480bd021a01a406e82f9137902f6144825d009201b40cb80bc819f08f40e78100813f065c04f40a9805600940968119021a04bc2f6804900d206ec13a87bb0bd60d9c3718021822a048a00bc021019e02a400b412f8bda012403c412d80560a240cb80d90bda01b412e80bd8bd6027c54740ab8512026618e8192808b040c014807b05ea06542f58a8e805702ac2f38593004a2aa40158119021a177c3e2875502c61e7c39082f11616167a015c0ab0bce0094554855b0202177c3e2875502c602641d7812d0eda09a454080b90c6a18f405b881f0fc202f41dc8961005608cc0c7402b8ab61c840cb80250f8a02e405b87e100c204541dc81e904d22a0431d86050f121b1415081d9008a136c196818f029e11dc0b6802b046e0c12096c025032e084c14085e50fc205f403081e90372063c0e68265077e0f3c05a8237139e0cb423b89b48157179c2c98025155202ac08c84c50bbe1f140b1879f05e20254086859f0e4102ae2f38025032e13142ef85e50fc207a40dc80ab0779027e04f8195084104360b081b3171e092c0868064823308f408081cf02c206cc4d9810d82a22c42080cb5f138e1b3a070c05f01c211f207ec05f050a064a073c05f030a172206ec02500921eea00ec0c900390346219802881570a640d5831b02b501260c5804880f7040c08081e107ee099a033c2990356))) (q (q (ReplayFast.packedGroup 5 0x3543508609107a023445a80ad0eda038c089400f8daa22d43ae40098bca0022006c05505e21b6a004c00306ce0694004800b8006052a004c5df0e41000e2f880010b2a000c2f3800903e2017c0028015015e04f44a7860d05fa0f9419f83c9001a161408f800b0dc23214350883d001d002e09e80af0012002c0f9832b018d0036000813d015e1654002874514560ff4195874b03e601643854003800227cc002878b0006021c10a85ed0dca090c027806e8007179c1448003000a021c10a85ed0fc21b940fe800d0eda0964390400d800a092c06181f905462e3c13f4003800200143c589f30b2a179c009837300061b84080859d0d421a6434f86090ce60034043812905c208541b286e4801b245414480050192117c15080e301de09fc1a082fd0a9a0d2c2ba834d065e10440068053083e05dc1ee86aa80272454000800500261e2c0438215073227cc2ca80170dc20404094859d0d4218241b28924802f0324002824b018604dc019808103ca0cba009c0010bce00143c589f3010e004c249824101aa1a84304891505120014064845f04ae0a8407180ef04fe0d042a6832f062e17b40f18b190dc9004e1b3801b049604a2001c005000607e4009400f916a0082005c05f0006030c09e81ff001e002a009c1370006030c00e400980be17242e3820f02690016004801301ce038400b8019031a070c0028a7912f90066009801f0031008639f827d0e19007e00480130bde005c2f2800101ce06940eb83670ea61f0c3b5849301710066004805f046e079c0c9806b07ed005e09380088027004c2f380c4802700242f3801303e217c400a8009015e005a00ac0010b2a000c1b386e30ea60404249834904f9004e02f85c90b8e083c2f881348017017c057842301ae264c017400980160314005801300320024008c5e50029002600480f303d2238c00f85508017000400986e50012002c3aa802300421f8424680110f8a02e4055876c8023008c00480108043004c00481c500421f12011c01300321f1403f80218002004c372875504860024005803f04e6008c39084930041008e00481e900ea007e05a817902ad00660098009038a01fa009c5eb0bbe004c004823703ce01ac1fb805d032615cc18f83a109f60654015815505b5004e00485df002305d41b681f7002204940f3806b09f60fdc0fa40098002002c2f686e50b2a0ed4075801300121c84122849300321f14316808f1275004e00086e5076a165400587550486004c3e2801f0e42124c27288f6803f092c2f885e7005a1f82009c00100161b943aa808d048627cc1da815f0776004c39084930bce17c406a82890fc2) (ReplayFast.packedGroup 4 0x1400685950b3a1a6417086a1107a0b9400d800f0032007609286da803300042ca84930b3a1a8430480310031006e144801c800f000400b800905120d640028003001a165400581690202124c2ce86a1107a001c0dd80990049001e000810305120014006859509261674350883d0b72006c13a80d3000e195200dc45f04cd005e000800900060d64002800d0b2a002c0b4810109261674350860905ca1d1436787530062006400180090206079c0ae801700ce117200cc125029202c2005c00106b200140018009001a165400c801b04ea002c37081010d961674350883d00020014172812503ce1c5c0df8a810e19002e0058366803f0014144817a801b000417281250019006e000801906ce0d640018009000a117c00d87110d96040403782890d42099c41e88b50e1a007608480f4803703240618033044a00da00cc003001203ec38540178076079c0c9815d07ee28ac11280f0801300242ef85e5002500563aa80bb0f3d004e00080050006058c02a84930026005400b8585008e09f200bc755034a1d4a00ac0010006004c0b18005019a00c402a81690202124c07389f30eaa035412c86a10eda18ac038814c80270014066816903e21f8422f80130206099c4d98225009a01f40bb80408027000424981f10eaa00140b1805513e6)) (q (ReplayFast.packedGroup 3 0x40f3819306960c7c0e98534801300141448003048e079c1a588e3068216ea003c0050266000a002c5e7018a000e00080090b2a000c002800d000e058c00585850486003c246859d0d4220f4304862b01f6004c00a80e701fa050a00ac0150e41004e00281f103761e7c390808d116a02b400e876c801f001c004800300260d9c0d2801f0e41002e000800300da00143aa805f034a038409c80fb005e12642048180800f17ac0008359000a000c004800d0b2a0b940058169092604042ce8699002e001c170801b001e1e7400c86e2803b038c014401b800200342ca84930b3a1a8441e82e504fa0072007c0010926) (ReplayFast.packedGroup 1 0xa000c106824700020024003801100050026004800501f2001c03f4009800a000c10682470bbe0006144823b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446757 : (runProg 6 (evenMask 217) (s2446757,get4 s2446757 0) p2446757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  intro h60 h64 h75 h91 h94 h96 h107 h122
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2446757 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1235,Z2374,Z3331⟩,⟨Z440,(R u96 (R u91 Z1580 91) 96),(R Z2646 u123 123),Z3783⟩,⟨(R u65 Z845 65),Z1867,Z2790,Z3975⟩,⟨Z1021,Z2142,(R u60 (R u57 Z2948 57) 60),Z4092⟩⟩,⟨⟨(R u65 Z70 65),Z1311,Z2463,Z3477⟩,⟨Z486,(R (R u96 (R Z1656 u94 94) 96) u128 128),Z2663,Z3864⟩,⟨Z882,(R u101 (R Z1904 u69 69) 101),Z2833,Z3997⟩,⟨(R Z1073 u69 69),(R (R u107 Z2217 107) u123 123),(R u57 Z3112 57),Z4113⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),(R u60 Z1409 60),(R u121 Z2519 121),Z3589⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z1732,(R Z2697 u124 124),Z3927⟩,⟨Z908,(R u37 (R u7 Z1971 7) 37),Z2886,Z4020⟩,⟨(R u7 Z1135 7),(R (R Z2275 u76 76) u124 124),Z3183,Z4135⟩⟩,⟨⟨(R u71 Z322 71),(R Z1497 u94 94),(R Z2588 u122 122),Z3663⟩,⟨(R Z704 u94 94),Z1763,Z2760,(R Z3955 u76 76)⟩,⟨(R u91 Z952 91),Z2057,(R u57 Z2922 57),Z4055⟩,⟨Z1209,Z2347,(R u64 Z3266 64),Z4163⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u57 Z1253 57),Z2378,Z3339⟩,⟨Z450,(R u96 (R u91 Z1586 91) 96),Z2650,Z3792⟩,⟨(R u65 Z856 65),(R u37 Z1873 37),Z2794,Z3980⟩,⟨Z1028,Z2154,(R u57 Z2952 57),Z4099⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1336 u94 94) u122 122),Z2476,Z3512⟩,⟨(R (R Z490 u73 73) u76 76),(R u37 (R u1 Z1672 1) 37),(R u60 Z2667 60),Z3874⟩,⟨Z892,(R u101 Z1932 101),Z2839,Z4004⟩,⟨Z1102,Z2236,(R u121 Z3136 121),Z4119⟩⟩,⟨⟨(R Z270 u5 5),(R u91 Z1422 91),(R u121 Z2532 121),Z3620⟩,⟨Z668,Z1750,(R u37 Z2716 37),(R Z3939 u76 76)⟩,⟨Z913,(R u101 (R u71 Z1999 71) 101),(R Z2906 u128 128),Z4024⟩,⟨(R u71 Z1163 71),(R u101 Z2304 101),(R (R (R Z3207 u94 94) u122 122) u128 128),Z4147⟩⟩,⟨⟨(R u7 Z342 7),Z1506,(R Z2593 u122 122),Z3710⟩,⟨Z769,(R Z1814 u67 67),Z2766,Z3960⟩,⟨Z970,(R u57 Z2070 57),(R u57 Z2926 57),Z4060⟩,⟨Z1215,Z2359,(R u64 Z3272 64),Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1270 121),Z2382,Z3390⟩,⟨Z454,Z1594,(R u60 Z2655 60),Z3830⟩,⟨Z871,(R u101 Z1889 101),Z2798,Z3987⟩,⟨Z1053,(R Z2166 u122 122),(R u57 Z2956 57),Z4103⟩⟩,⟨⟨Z161,(R (R Z1340 u94 94) u122 122),(R Z2486 u128 128),Z3547⟩,⟨(R Z570 u11 11),(R u101 (R u65 Z1698 65) 101),Z2679,Z3879⟩,⟨Z899,(R u101 Z1936 101),Z2850,Z4008⟩,⟨Z1109,(R u60 Z2240 60),(R u121 Z3143 121),Z4124⟩⟩,⟨⟨Z291,Z1469,Z2563,Z3644⟩,⟨Z680,Z1754,(R u101 Z2736 101),(R Z3944 u76 76)⟩,⟨Z921,Z2049,(R Z2911 u128 128),Z4029⟩,⟨(R u71 Z1172 71),(R u101 Z2317 101),(R u64 Z3220 64),Z4152⟩⟩,⟨⟨(R u71 Z365 71),Z1510,Z2618,Z3733⟩,⟨Z799,Z1839,Z2772,Z3966⟩,⟨Z994,(R u121 (R u107 Z2102 107) 121),(R u121 Z2939 121),Z4080⟩,⟨(R u96 Z1222 96),Z2366,(R u64 (R u60 Z3281 60) 64),(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1288,(R u107 Z2420 107),Z3437⟩,⟨Z459,(R u96 Z1649 96),Z2659,Z3859⟩,⟨Z877,(R u101 Z1895 101),Z2804,Z3992⟩,⟨Z1060,(R u107 Z2201 107),(R u64 (R u60 Z3057 60) 64),Z4108⟩⟩,⟨⟨Z183,(R u91 (R u75 Z1384 75) 91),(R u57 Z2493 57),Z3566⟩,⟨Z602,Z1726,Z2686,Z3907⟩,⟨Z904,(R u101 Z1940 101),Z2858,Z4013⟩,⟨(R Z1126 u94 94),(R u107 Z2250 107),Z3158,Z4130⟩⟩,⟨⟨(R u7 Z315 7),Z1493,Z2570,Z3656⟩,⟨Z689,Z1759,Z2748,(R Z3950 u76 76)⟩,⟨(R u91 Z945 91),Z2053,(R u57 Z2917 57),Z4051⟩,⟨Z1182,Z2335,(R (R Z3259 u123 123) u128 128),Z4157⟩⟩,⟨⟨(R u71 Z369 71),Z1520,(R Z2641 u123 123),Z3776⟩,⟨Z811,Z1847,Z2783,Z3970⟩,⟨Z1017,Z2138,(R u121 Z2943 121),Z4086⟩,⟨(R u96 Z1226 96),Z2370,Z3321,(R u96 Z1226 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z1242 57),Z2375,Z3333⟩,⟨Z443,(R u96 Z1581 96),Z2647,Z3784⟩,⟨(R u65 Z847 65),Z1868,Z2791,Z3976⟩,⟨Z1022,Z2143,(R u60 (R u57 Z2949 57) 60),Z4094⟩⟩,⟨⟨(R u65 Z71 65),Z1312,Z2465,Z3486⟩,⟨(R (R Z487 u73 73) u76 76),(R (R u96 Z1657 96) u128 128),(R u60 Z2664 60),Z3866⟩,⟨Z883,Z1905,Z2834,Z3998⟩,⟨(R Z1075 u69 69),Z2223,(R u57 Z3118 57),Z4114⟩⟩,⟨⟨Z247,(R u60 Z1410 60),(R u121 Z2523 121),Z3601⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1734,(R Z2698 u124 124),Z3931⟩,⟨Z909,(R u37 (R u7 Z1974 7) 37),Z2888,Z4021⟩,⟨(R u7 Z1139 7),Z2276,Z3192,Z4136⟩⟩,⟨⟨(R u71 Z332 71),(R Z1498 u94 94),(R Z2589 u122 122),Z3665⟩,⟨Z758,Z1765,Z2762,(R Z3956 u76 76)⟩,⟨(R u91 Z954 91),Z2059,(R u57 Z2923 57),Z4056⟩,⟨(R u96 Z1210 96),Z2348,(R u64 Z3267 64),Z4164⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1254 57),Z2379,Z3352⟩,⟨Z451,(R u96 Z1588 96),Z2651,Z3818⟩,⟨Z859,(R u37 Z1879 37),Z2795,Z3981⟩,⟨Z1032,Z2158,(R u57 Z2953 57),Z4100⟩⟩,⟨⟨Z141,(R (R Z1337 u94 94) u122 122),(R Z2482 u128 128),Z3515⟩,⟨(R Z567 u11 11),(R u37 (R u1 Z1677 1) 37),Z2674,Z3875⟩,⟨Z894,(R u101 Z1933 101),Z2841,Z4005⟩,⟨Z1103,(R u60 Z2237 60),(R u121 Z3137 121),Z4120⟩⟩,⟨⟨Z285,(R u96 (R u91 Z1425 91) 96),Z2537,Z3632⟩,⟨Z675,Z1751,(R u101 Z2729 101),(R Z3940 u76 76)⟩,⟨Z914,(R u101 (R u71 Z2000 71) 101),(R Z2907 u128 128),Z4025⟩,⟨(R u71 Z1165 71),(R u101 Z2307 101),(R (R Z3209 u94 94) u122 122),Z4148⟩⟩,⟨⟨(R u71 Z362 71),Z1507,Z2594,Z3712⟩,⟨Z771,Z1818,Z2768,Z3961⟩,⟨Z973,(R u57 Z2074 57),(R u57 Z2927 57),Z4061⟩,⟨(R u96 Z1217 96),Z2361,(R u64 (R u60 Z3275 60) 64),(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 (R u91 Z1274 91) 121),(R u107 Z2409 107),Z3408⟩,⟨Z455,(R u91 Z1597 91),(R u60 Z2656 60),Z3835⟩,⟨Z873,(R u101 Z1890 101),Z2799,Z3988⟩,⟨Z1054,(R Z2167 u122 122),(R u60 (R u57 Z3000 57) 60),Z4104⟩⟩,⟨⟨Z162,(R u91 Z1372 91),(R Z2487 u128 128),Z3551⟩,⟨(R Z571 u11 11),(R u101 (R u65 Z1703 65) 101),Z2680,Z3881⟩,⟨Z901,(R u101 Z1937 101),Z2853,Z4010⟩,⟨(R Z1123 u94 94),Z2241,(R u121 Z3144 121),Z4125⟩⟩,⟨⟨Z293,Z1470,Z2564,Z3651⟩,⟨Z682,Z1755,(R u101 Z2738 101),(R Z3947 u76 76)⟩,⟨Z924,Z2050,(R u57 Z2914 57),Z4030⟩,⟨(R u71 Z1174 71),Z2325,Z3251,Z4153⟩⟩,⟨⟨(R u71 Z366 71),Z1517,Z2619,Z3762⟩,⟨(R u96 Z800 96),Z1843,Z2773,Z3967⟩,⟨Z995,Z2117,(R u121 Z2940 121),Z4081⟩,⟨(R u96 Z1223 96),Z2367,Z3317,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1294,(R Z2432 u79 79),Z3439⟩,⟨Z483,(R u96 (R Z1653 u94 94) 96),Z2660,Z3861⟩,⟨Z879,(R u101 Z1896 101),Z2806,Z3993⟩,⟨Z1064,(R u107 (R u75 Z2203 75) 107),(R u64 (R u60 Z3069 60) 64),Z4109⟩⟩,⟨⟨Z186,(R (R u91 Z1389 91) u123 123),(R u57 Z2497 57),Z3568⟩,⟨Z605,Z1728,Z2689,Z3917⟩,⟨Z905,(R u101 Z1941 101),Z2859,Z4015⟩,⟨(R Z1127 u94 94),(R u107 Z2251 107),(R u64 Z3172 64),Z4131⟩⟩,⟨⟨(R u7 Z316 7),(R Z1494 u94 94),Z2580,Z3658⟩,⟨(R Z699 u94 94),Z1760,Z2753,(R Z3951 u76 76)⟩,⟨Z947,Z2054,(R u57 Z2918 57),Z4052⟩,⟨Z1194,Z2336,(R (R Z3260 u123 123) u128 128),Z4158⟩⟩,⟨⟨(R u71 Z370 71),(R Z1524 u32 32),(R Z2642 u123 123),Z3778⟩,⟨Z833,Z1858,Z2784,Z3971⟩,⟨Z1018,Z2139,(R u121 Z2944 121),Z4089⟩,⟨Z1227,Z2371,Z3322,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z1244 57),Z2376,Z3335⟩,⟨Z444,(R u96 Z1583 96),Z2648,Z3786⟩,⟨(R u65 Z849 65),Z1869,Z2792,Z3978⟩,⟨Z1023,Z2148,(R u60 (R u57 Z2950 57) 60),Z4095⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1313,Z2470,Z3500⟩,⟨(R (R Z488 u73 73) u76 76),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R u60 Z2665 60),Z3868⟩,⟨Z884,(R u37 Z1910 37),Z2836,Z3999⟩,⟨Z1076,Z2234,(R u57 Z3124 57),Z4115⟩⟩,⟨⟨Z264,(R u60 Z1414 60),(R u121 Z2525 121),Z3606⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1735,(R Z2699 u124 124),Z3935⟩,⟨Z910,(R u101 (R u71 Z1988 71) 101),Z2889,Z4022⟩,⟨(R u7 Z1148 7),(R u37 Z2278 37),(R (R Z3205 u122 122) u128 128),Z4138⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1499,(R Z2591 u122 122),Z3670⟩,⟨Z759,(R Z1787 u43 43),Z2764,(R Z3958 u76 76)⟩,⟨(R u91 Z958 91),Z2061,(R u57 Z2924 57),Z4058⟩,⟨Z1212,Z2356,(R u64 (R u60 Z3269 60) 64),Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 (R u91 Z1265 91) 121),Z2380,Z3372⟩,⟨Z452,(R u91 Z1590 91),(R u60 Z2652 60),Z3827⟩,⟨Z864,(R u37 Z1880 37),Z2796,Z3983⟩,⟨Z1050,Z2161,(R u57 Z2954 57),Z4101⟩⟩,⟨⟨Z155,(R Z1338 u122 122),(R Z2484 u128 128),Z3531⟩,⟨(R Z568 u11 11),(R u37 (R u1 Z1678 1) 37),Z2676,Z3876⟩,⟨Z895,(R u101 Z1934 101),Z2843,Z4006⟩,⟨Z1106,Z2238,(R u121 Z3138 121),Z4121⟩⟩,⟨⟨Z287,(R u96 Z1431 96),Z2541,Z3635⟩,⟨Z678,Z1752,(R u101 Z2732 101),(R Z3941 u76 76)⟩,⟨Z915,Z2011,(R Z2909 u128 128),Z4027⟩,⟨(R u71 Z1167 71),(R u101 Z2310 101),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4149⟩⟩,⟨⟨(R u71 Z363 71),Z1508,Z2615,Z3713⟩,⟨Z776,Z1831,Z2770,Z3962⟩,⟨Z991,(R u121 (R u107 Z2093 107) 121),(R u57 Z2928 57),Z4063⟩,⟨(R u96 Z1219 96),Z2362,(R u64 (R u60 Z3276 60) 64),(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 (R u91 Z1276 91) 121),Z2411,Z3433⟩,⟨Z456,(R u96 Z1637 96),Z2657,Z3854⟩,⟨Z875,(R u101 Z1891 101),Z2802,Z3989⟩,⟨Z1056,(R Z2168 u122 122),(R u60 (R u57 Z3001 57) 60),Z4105⟩⟩,⟨⟨Z179,(R u91 (R u75 Z1373 75) 91),Z2488,Z3563⟩,⟨Z572,(R u101 (R u65 Z1704 65) 101),Z2683,Z3897⟩,⟨Z902,(R u101 Z1938 101),Z2855,Z4011⟩,⟨(R Z1124 u94 94),(R u60 Z2242 60),(R u121 Z3149 121),Z4128⟩⟩,⟨⟨(R Z295 u69 69),Z1487,Z2565,Z3652⟩,⟨Z683,Z1757,(R u101 Z2740 101),(R Z3948 u76 76)⟩,⟨(R Z938 u27 27),Z2051,(R u57 Z2915 57),Z4032⟩,⟨(R u71 Z1175 71),Z2329,Z3257,Z4154⟩⟩,⟨⟨(R u71 Z367 71),Z1518,Z2627,Z3763⟩,⟨(R u96 Z804 96),Z1844,Z2780,Z3968⟩,⟨Z996,Z2126,(R u121 Z2941 121),Z4083⟩,⟨Z1224,Z2368,Z3318,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1309,Z2435,Z3456⟩,⟨Z484,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R u60 Z2661 60),Z3862⟩,⟨Z880,(R u101 Z1898 101),Z2811,Z3994⟩,⟨Z1067,(R u107 (R u75 Z2205 75) 107),(R u60 Z3076 60),Z4110⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z1394,(R u57 Z2503 57),Z3569⟩,⟨Z609,Z1729,Z2692,Z3921⟩,⟨Z906,Z1957,Z2863,Z4016⟩,⟨(R Z1128 u94 94),(R u107 Z2254 107),(R u64 Z3174 64),Z4133⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1495 u94 94),Z2583,Z3660⟩,⟨(R Z702 u94 94),Z1761,Z2754,(R Z3953 u76 76)⟩,⟨(R u91 Z948 91),Z2055,(R u57 Z2920 57),Z4053⟩,⟨Z1195,Z2341,(R (R Z3262 u123 123) u128 128),Z4160⟩⟩,⟨⟨Z386,Z1553,(R Z2644 u123 123),Z3780⟩,⟨(R u65 Z840 65),Z1865,Z2786,Z3973⟩,⟨Z1019,Z2140,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4090⟩,⟨(R u96 Z1228 96),Z2372,Z3327,(R u96 Z1228 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z1245 57),Z2377,Z3337⟩,⟨Z447,(R u96 (R u91 Z1584 91) 96),(R u60 Z2649 60),Z3791⟩,⟨(R u65 Z854 65),Z1870,Z2793,Z3979⟩,⟨Z1025,Z2152,(R u57 Z2951 57),Z4096⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1314,Z2472,Z3509⟩,⟨(R (R Z489 u73 73) u76 76),(R u37 (R u1 Z1666 1) 37),Z2666,Z3873⟩,⟨Z891,(R u37 Z1911 37),Z2837,Z4001⟩,⟨Z1098,(R u60 Z2235 60),(R u121 Z3132 121),Z4118⟩⟩,⟨⟨Z267,(R u96 (R u91 Z1421 91) 96),(R u121 Z2529 121),Z3613⟩,⟨Z652,Z1749,Z2700,Z3937⟩,⟨Z911,(R u101 (R u71 Z1997 71) 101),Z2892,Z4023⟩,⟨(R u71 Z1161 71),Z2299,(R (R (R Z3206 u94 94) u122 122) u128 128),Z4139⟩⟩,⟨⟨Z334,Z1505,(R Z2592 u122 122),Z3708⟩,⟨Z765,(R u107 Z1799 107),Z2765,(R Z3959 u76 76)⟩,⟨(R u91 Z961 91),Z2064,(R u57 Z2925 57),Z4059⟩,⟨(R u96 Z1213 96),Z2358,(R u64 (R u60 Z3270 60) 64),(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1268 121),Z2381,Z3384⟩,⟨Z453,(R u91 Z1592 91),Z2654,Z3829⟩,⟨Z868,(R u37 (R Z1888 u5 5) 37),Z2797,Z3986⟩,⟨Z1051,(R Z2164 u122 122),(R u57 Z2955 57),Z4102⟩⟩,⟨⟨Z158,(R (R Z1339 u94 94) u122 122),(R Z2485 u128 128),Z3546⟩,⟨(R Z569 u11 11),(R u101 (R u65 Z1692 65) 101),Z2677,Z3877⟩,⟨Z897,(R u101 Z1935 101),Z2847,Z4007⟩,⟨Z1108,(R u60 Z2239 60),(R u121 Z3142 121),Z4123⟩⟩,⟨⟨Z290,Z1447,Z2562,Z3641⟩,⟨Z679,Z1753,(R u101 Z2734 101),(R Z3942 u76 76)⟩,⟨Z917,Z2048,(R Z2910 u128 128),Z4028⟩,⟨(R u71 Z1171 71),(R u101 Z2311 101),Z3211,Z4151⟩⟩,⟨⟨(R u71 Z364 71),Z1509,Z2616,Z3715⟩,⟨(R u96 Z798 96),Z1834,Z2771,Z3964⟩,⟨Z992,(R u121 Z2096 121),(R u57 Z2929 57),Z4064⟩,⟨Z1221,Z2365,(R u64 Z3278 64),Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1279 121),(R u107 Z2414 107),Z3436⟩,⟨Z458,(R u96 Z1638 96),(R u60 Z2658 60),Z3858⟩,⟨Z876,(R u101 Z1892 101),Z2803,Z3990⟩,⟨Z1058,(R Z2169 u122 122),(R u57 Z3010 57),Z4107⟩⟩,⟨⟨Z180,(R u91 (R u75 Z1375 75) 91),(R u57 Z2490 57),Z3564⟩,⟨Z599,Z1712,Z2685,Z3903⟩,⟨Z903,(R u101 Z1939 101),Z2856,Z4012⟩,⟨Z1125,(R u60 Z2243 60),(R u121 Z3150 121),Z4129⟩⟩,⟨⟨(R u7 Z306 7),Z1490,Z2567,Z3653⟩,⟨Z685,Z1758,(R u101 Z2742 101),(R Z3949 u76 76)⟩,⟨Z944,Z2052,(R u57 Z2916 57),Z4033⟩,⟨Z1177,Z2330,(R (R Z3258 u123 123) u128 128),Z4156⟩⟩,⟨⟨(R u71 Z368 71),Z1519,Z2639,Z3775⟩,⟨(R (R Z806 u76 76) u79 79),Z1845,Z2781,Z3969⟩,⟨Z1016,Z2128,(R u121 Z2942 121),Z4084⟩,⟨(R u96 Z1225 96),Z2369,Z3319,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1310,Z2457,Z3458⟩,⟨Z485,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R u60 Z2662 60),Z3863⟩,⟨Z881,(R u101 Z1901 101),Z2830,Z3995⟩,⟨(R Z1072 u69 69),(R u107 (R u75 Z2214 75) 107),Z3105,Z4112⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),Z1408,(R u121 Z2516 121),Z3570⟩,⟨Z635,Z1730,(R Z2695 u124 124),Z3925⟩,⟨Z907,(R u37 (R u7 Z1962 7) 37),Z2882,Z4018⟩,⟨Z1129,Z2260,Z3178,Z4134⟩⟩,⟨⟨(R u71 Z321 71),(R Z1496 u94 94),Z2586,Z3661⟩,⟨(R Z703 u94 94),Z1762,Z2758,(R Z3954 u76 76)⟩,⟨Z950,Z2056,(R u57 Z2921 57),Z4054⟩,⟨(R Z1206 u32 32),Z2342,(R u64 (R u60 Z3265 60) 64),Z4161⟩⟩,⟨⟨(R Z410 u11 11),(R (R Z1578 u27 27) u32 32),(R Z2645 u123 123),Z3782⟩,⟨(R u65 Z843 65),Z1866,Z2788,Z3974⟩,⟨Z1020,Z2141,(R u60 (R u57 Z2947 57) 60),Z4091⟩,⟨Z1231,Z2373,Z3328,Z1231⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446757 ok2446757)
