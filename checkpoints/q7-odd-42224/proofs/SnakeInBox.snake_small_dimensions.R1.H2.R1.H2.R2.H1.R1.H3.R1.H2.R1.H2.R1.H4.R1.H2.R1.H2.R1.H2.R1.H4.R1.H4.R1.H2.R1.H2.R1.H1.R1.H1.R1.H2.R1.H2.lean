import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2483662 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 94568469331996) (lf 1204357) (lf 1204357)) (lf 15570616456) (lf 132506252353681) (lf 1144046262788374702)) (node (node (lf 46732801187861) (lf 109964048269376) (lf 46732801187861) (lf 46732801187861)) (lf 1098981675319574692) (lf 14967070931) (lf 16577781975)) (node (lf 102815008776339) (lf 106115557187741) (lf 141302345474209) (lf 141304358904001)) (node (lf 106113677910169) (lf 1153027620231151776) (lf 7047258185) (lf 3440993))) (node (node (node (lf 84122371432581) (lf 100067101294636) (lf 84122371432581) (lf 84122371432581)) (lf 59927477723173) (lf 22817710100) (lf 141303419347153)) (node (node (lf 117110136283269) (lf 2064508) (lf 117110136283269) (lf 117110136283269)) (lf 135801968320663) (lf 139103053766813) (lf 17114816699)) (node (lf 88521223397525) (lf 139100905971869) (lf 15772442787) (lf 3326217)) (node (lf 8265006124671624741008) (lf 15436677319) (lf 15906726059) (lf 3375473))) (node (node (node (lf 112711552966797) (lf 109963242962996) (lf 112711552966797) (lf 112711552966797)) (lf 11745452199) (lf 1761367) (lf 2007219)) (node (node (lf 118208171532435) (lf 139652204838996) (lf 118208171532435) (lf 118208171532435)) (lf 94905178124558541550600218) (lf 9298167940976408625308) (lf 139104127525053)) (node (lf 121508719730829) (lf 106115691405487) (lf 134705543946405) (lf 3473717)) (node (lf 125906229436579) (lf 128107668971721) (lf 139104127639725) (lf 3539321))) (node (node (node (lf 14026940553) (lf 126456051843126) (lf 14026940553) (lf 14026940553)) (lf 12550856883) (lf 123709622509769) (lf 16443547829)) (node (node (lf 119307280507017) (lf 131956831289446) (lf 119307280507017) (lf 119307280507017)) (lf 68723570860085) (lf 53332555735073) (lf 141304358756543)) (node (lf 12819095707) (lf 9371810785588751483038) (lf 131407143297191) (lf 3490121)) (node (lf 15503515811) (lf 13758931085) (lf 9298240007367613317292) (lf 85772107743256)))) (node (node (node (node (lf 9463472261) (lf 105563585773596) (lf 9463472261) (lf 9463472261)) (lf 102816082665643) (lf 1080987069898653840) (lf 62129856946257)) (node (node (lf 99516339626131) (lf 125357211287616) (lf 99516339626131) (lf 99516339626131)) (lf 1098981675319459988) (lf 16846119067) (lf 974953)) (node (lf 981871590655615122) (lf 139100906021045) (lf 141302345375905) (lf 141304224555201)) (node (lf 106113677893785) (lf 125907840344261) (lf 15638257893) (lf 3391845))) (node (node (node (lf 13490004101) (lf 109962706092076) (lf 13490004101) (lf 13490004101)) (lf 130303739125901) (lf 119311307530437) (lf 1085498367919587536)) (node (node (lf 7822230218758660702340) (lf 123158724870216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1107986125593821334) (lf 139103322218701) (lf 1711436586065690716)) (node (lf 103914386186389) (lf 9298010295745849426076) (lf 1603340847951945764) (lf 3260687)) (node (lf 15235063971) (lf 180326886875144) (lf 16846250155) (lf 3482023))) (node (node (node (lf 148437157003280) (lf 126455917625396) (lf 148437157003280) (lf 148437157003280)) (lf 16040452263) (lf 1540295950055694358) (lf 2023603)) (node (node (lf 963857191877664914) (lf 131955757547606) (lf 963857191877664914) (lf 963857191877664914)) (lf 9224227824150620029098) (lf 123710025195735) (lf 9445872513899808129212)) (node (lf 8117414157133615939724) (lf 106115691372703) (lf 9003056068993060733092) (lf 3506487)) (node (lf 12148056197) (lf 8560262138234951729288) (lf 139104396091597) (lf 3391869))) (node (node (node (lf 10403094675) (lf 105565599039546) (lf 10403094675) (lf 10403094675)) (lf 12550824083) (lf 123709622493337) (lf 1040503)) (node (node (lf 7969714099905612644488) (lf 139654083887216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738221977645) (lf 123710025212121) (lf 140204310257855)) (node (lf 14966841503) (lf 4362592317) (lf 9076843046387410583718) (lf 3424597)) (node (lf 100617059360931) (lf 1712209) (lf 132507192090855) (lf 102264782405656)))) (node (node (node (node (lf 10000375941) (lf 117658213859356) (lf 10000375941) (lf 10000375941)) (lf 129204361715875) (lf 14698602707) (lf 13577312605488510992432)) (node (node (lf 99516339658901) (lf 139650862661696) (lf 99516339658901) (lf 99516339658901)) (lf 3691307031) (lf 53332555767837) (lf 8389615675)) (node (lf 18143888236565) (lf 106115557138605) (lf 9445746397716005126304) (lf 1157564758318907584)) (node (lf 123708011454621) (lf 125907571875973) (lf 132506789388489) (lf 3539301))) (node (node (node (lf 13490135177) (lf 126455380754476) (lf 13490135177) (lf 13490135177)) (lf 846771849111306380) (lf 119311307415701) (lf 1007735)) (node (node (lf 1252030385236410391) (lf 138551887888456) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 450585) (lf 121510330736797) (lf 1711436585126035516)) (node (lf 121508719730843) (lf 69823350956087) (lf 1603340847951945764) (lf 3522845)) (node (lf 8338730055520019054755) (lf 114912455614601) (lf 62129722662957) (lf 3506547))) (node (node (node (lf 11678236816) (lf 102266795671606) (lf 11678236816) (lf 11678236816)) (lf 1466419) (lf 8191327264458147414166) (lf 1859795)) (node (node (lf 1677910037) (lf 126458870415456) (lf 1677910037) (lf 1677910037)) (lf 9224227823600260169882) (lf 140202833862815) (lf 69827243663423)) (node (lf 6375612447) (lf 105015911309487) (lf 1612353545167503463) (lf 3277119)) (node (lf 125906229502117) (lf 1925325) (lf 139104127590573) (lf 3506557))) (node (node (node (lf 12013723795) (lf 117660227125306) (lf 12013723795) (lf 12013723795)) (lf 4094074901) (lf 1008925627905638552) (lf 8523800679)) (node (lf 972865490711117960) (lf 68723839311917) (lf 123710025179345) (lf 9445881521099733975230)) (node (lf 53328528777241) (lf 4362575905) (lf 62129454243941) (lf 3359063)) (node (lf 11208532105) (lf 132505178579145) (lf 132507192058031) (lf 116558433779736)))) (node (node (node (node (lf 13221666949) (lf 131951865233436) (lf 13221666949) (lf 13221666949)) (lf 1053944578930204834) (lf 1744981) (lf 141303419363565)) (node (node (lf 117110136316053) (lf 1835104) (lf 117110136316053) (lf 117110136316053)) (lf 100617327796375) (lf 139103322218715) (lf 16980599003)) (node (lf 33537319477269) (lf 139101174472877) (lf 15772459235) (lf 3514795)) (node (lf 123708011454609) (lf 1026932878649892996) (lf 1080992019110461640) (lf 3457383))) (node (node (node (lf 95118293082253) (lf 100067638165556) (lf 95118293082253) (lf 95118293082253)) (lf 1062952877763625100) (lf 9003002018649834406036) (lf 2023669)) (node (node (lf 100615985504407) (lf 125358553464916) (lf 100615985504407) (lf 100615985504407)) (lf 1405158271735988248) (lf 8265136760400524181660) (lf 141304224653501)) (node (lf 121508719763613) (lf 69823216672815) (lf 134706081112293) (lf 3522861)) (node (lf 12148056227) (lf 128107132035269) (lf 139104396091627) (lf 3424633))) (node (node (node (lf 9731940489) (lf 116560447045686) (lf 9731940489) (lf 9731940489)) (lf 12282405043) (lf 9076798001593970114710) (lf 16980549861)) (node (node (lf 84122774184073) (lf 126459138850916) (lf 84122774184073) (lf 84122774184073)) (lf 35738222026781) (lf 1008928926708973726) (lf 14093884496544902398014)) (node (lf 10805829783) (lf 140200551866527) (lf 131407277777063) (lf 3547567)) (node (lf 1368103) (lf 14832771277) (lf 9298240007368016167084) (lf 3408255))) (node (node (node (lf 1220629) (lf 131953878499386) (lf 1220629) (lf 1220629)) (lf 103915996881045) (lf 14967087323) (lf 7986798647)) (node (lf 102815008792731) (lf 68723570810909) (lf 141302345474265) (lf 141304359002353)) (node (lf 87045020344130017658339344) (lf 141300197744801) (lf 62129454243913) (lf 3490135)) (node (lf 11141415048) (lf 132505178579089) (lf 140203773485231) (lf 126454038577176))))) (node (node (node (node (node (lf 1335429) (lf 98966515908636) (lf 1335429) (lf 1335429)) (lf 15570600072) (lf 1080987069898653896) (lf 1144046262788341934)) (node (node (lf 86321931657363) (lf 116561118134336) (lf 86321931657363) (lf 86321931657363)) (lf 1098981675319574676) (lf 16846151899) (lf 16577781943)) (node (lf 120407194820755) (lf 139101174472891) (lf 141302345441489) (lf 141304358772929)) (node (lf 123705863954585) (lf 140750441922720) (lf 7584161865) (lf 3490145))) (node (node (node (lf 9731907717) (lf 102266124582956) (lf 9731907717) (lf 9731907717)) (lf 59926403915789) (lf 186923151433748) (lf 141303419314385)) (node (node (lf 6641530511650192507012) (lf 2080894) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 855784546461073558) (lf 123709890928845) (lf 16846250171)) (node (lf 88521223397517) (lf 139100905906333) (lf 1053968771944571042) (lf 3162383)) (node (lf 11208532131) (lf 15436792007) (lf 16040943843) (lf 3408241))) (node (node (node (lf 918820095555379332) (lf 116560312827956) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819226795) (lf 188024407965783) (lf 2056439)) (node (node (lf 118209782145171) (lf 123159664394326) (lf 118209782145171) (lf 118209782145171)) (lf 105016045559979) (lf 1826911) (lf 9445872513900345131228)) (node (lf 6936696433977169445004) (lf 106115691405471) (lf 9003074085041039229124) (lf 3506485)) (node (lf 12148121765) (lf 8560262142083443769540) (lf 139104396091621) (lf 3187075))) (node (node (node (lf 14027071633) (lf 131953610063926) (lf 14027071633) (lf 14027071633)) (lf 12282388643) (lf 123709622509721) (lf 16443416757)) (node (node (lf 88520954912905) (lf 138553901154406) (lf 88520954912905) (lf 88520954912905)) (lf 33539064438813) (lf 1585320401457348688) (lf 140204578824383)) (node (lf 14966579355) (lf 9371810785588483047582) (lf 9076870068535266394310) (lf 3342673)) (node (lf 12282355879) (lf 15906611405) (lf 1957999) (lf 94568200896536)))) (node (node (node (node (lf 10000343173) (lf 1277980) (lf 10000343173) (lf 10000343173)) (lf 102815948431523) (lf 14430150867) (lf 62129722695761)) (node (node (lf 117108525670547) (lf 126456722931776) (lf 117108525670547) (lf 117108525670547)) (lf 1499191) (lf 9224371956933029675162) (lf 25233899624)) (node (lf 981886983952629915) (lf 103916399599773) (lf 9445746397716005191888) (lf 141303419248833)) (node (lf 123705863938201) (lf 112713432342661) (lf 132506789404873) (lf 3424613))) (node (node (node (lf 10268844169) (lf 116559775957036) (lf 10268844169) (lf 10268844169)) (lf 103915460010125) (lf 121510330785989) (lf 1153054011731837136)) (node (node (lf 7822230220957683957892) (lf 125357748158536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1107989974220062870) (lf 123709890863261) (lf 1711436586065690684)) (node (lf 121506572230805) (lf 9298023808193998979228) (lf 1603340847951945764) (lf 3293455)) (node (lf 11476983971) (lf 1477237857751474184) (lf 9224444023324234498218) (lf 3506545))) (node (node (node (lf 1302673) (lf 131953475846196) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 122610110881943) (lf 2056419)) (node (node (lf 963870386419859607) (lf 138552827412566) (lf 963870386419859607) (lf 963870386419859607)) (lf 9224227824150620029082) (lf 140202833862875) (lf 9335178535360133824700)) (node (lf 8117414155484147122316) (lf 140200686117047) (lf 9003074083391570215076) (lf 3178809)) (node (lf 15369412773) (lf 8560262142083443769480) (lf 139104396091565) (lf 3416479))) (node (node (node (lf 12013707411) (lf 1523770) (lf 12013707411) (lf 12013707411)) (lf 6863008549520194945170) (lf 119311307448473) (lf 974951)) (node (node (lf 972865490711134356) (lf 139654889193596) (lf 972865490711134356) (lf 972865490711134356)) (lf 35738221977629) (lf 123710025212113) (lf 140203773386943)) (node (lf 8191210140627843104918) (lf 35738356260897) (lf 9076870068535266164902) (lf 3473749)) (node (lf 127005875298467) (lf 62128917192777) (lf 140203907735787) (lf 105563317338136)))) (node (node (node (node (lf 11074117765) (lf 123155772080156) (lf 11074117765) (lf 11074117765)) (lf 837765199746654370) (lf 14430134419) (lf 13577312605488510795824)) (node (node (lf 117108525703317) (lf 1638472) (lf 117108525703317) (lf 117108525703317)) (lf 93696104730988573316399126) (lf 68725987057693) (lf 8523833403)) (node (lf 51129505521691) (lf 106115557138589) (lf 9445746397715736690848) (lf 1157563658807279808)) (node (lf 106113677861009) (lf 125908377247941) (lf 16175145189) (lf 3359079))) (node (node (node (lf 900803498022609028) (lf 131952938975276) (lf 900803498022609028) (lf 900803498022609028)) (lf 1062952877763674276) (lf 121510330671253) (lf 974899)) (node (node (lf 87421443301523) (lf 139651399532616) (lf 87421443301523) (lf 87421443301523)) (lf 532533) (lf 139103053717661) (lf 141304224768189)) (node (lf 103914654638229) (lf 69823216705591) (lf 130307766132963) (lf 3178785)) (node (lf 1351717) (lf 128107668906183) (lf 68727060930605) (lf 3252619))) (node (node (node (lf 1187857) (lf 105565330604086) (lf 1187857) (lf 1187857)) (lf 3691421747) (lf 9076798002144061571222) (lf 1859763)) (node (node (lf 2214797335) (lf 131956428636256) (lf 2214797335) (lf 2214797335)) (lf 1548349) (lf 140202699612375) (lf 69826438225983)) (node (lf 6375596055) (lf 105015911309471) (lf 13208400242012188368934) (lf 3350935)) (node (lf 125905692565637) (lf 1925339) (lf 130307497500845) (lf 3539325))) (node (node (node (lf 14161207443) (lf 123157785346106) (lf 14161207443) (lf 14161207443)) (lf 3557072917) (lf 977398781112287384) (lf 8523800663)) (node (lf 1269787) (lf 68723839311901) (lf 123710025179297) (lf 9445881521099197104318)) (node (lf 53328528777233) (lf 11806208975238779502624) (lf 7047274597) (lf 3408215)) (node (lf 15637733541) (lf 114912724066449) (lf 140203907735727) (lf 117657945423896)))) (node (node (node (node (lf 13221798021) (lf 138548935098396) (lf 13221798021) (lf 13221798021)) (lf 1053944579064422562) (lf 22817767509) (lf 132507192107217)) (node (node (lf 99516339626117) (lf 1867876) (lf 99516339626117) (lf 99516339626117)) (lf 105015642742935) (lf 123709890977949) (lf 16980598971)) (node (lf 51131384602653) (lf 139101174472861) (lf 15369789603) (lf 3547567)) (node (lf 7084274890716363292816) (lf 1026937276964839556) (lf 16040960235) (lf 3506535))) (node (node (node (lf 112710479126669) (lf 102266661453876) (lf 112710479126669) (lf 112710479126669)) (lf 7449468971) (lf 9002984002601856041108) (lf 2056437)) (node (node (lf 118208171548823) (lf 126458065109076) (lf 118208171548823) (lf 118208171548823)) (lf 1531963) (lf 9298167940976811344028) (lf 141304224522429)) (node (lf 103914386137229) (lf 69823216672799) (lf 130307766132901) (lf 3375413)) (node (lf 15369281699) (lf 114912455598217) (lf 132507057873069) (lf 3449251))) (node (node (node (lf 10805715085) (lf 117659958689846) (lf 10805715085) (lf 10805715085)) (lf 12550840499) (lf 123709622509781) (lf 16980549845)) (node (node (lf 119307280507029) (lf 131956697071716) (lf 119307280507029) (lf 119307280507029)) (lf 68723839311931) (lf 1144037465621479582) (lf 14093884496544365527102)) (node (lf 12819112095) (lf 140200551833775) (lf 131407143526599) (lf 3375433)) (node (lf 161631833538599) (lf 15906513101) (lf 8855504637150434525356) (lf 3441023))) (node (node (node (lf 29139004497941) (lf 138550948364346) (lf 29139004497941) (lf 29139004497941)) (lf 134702859460773) (lf 14832853203) (lf 17114783975)) (node (lf 102814874558611) (lf 68723570745373) (lf 123709890961569) (lf 141304359002337)) (node (lf 88521357631641) (lf 106115624304800) (lf 7047274569) (lf 3318163)) (node (lf 15570616484) (lf 132506252353737) (lf 140203773452463) (lf 131951596797976))))) (node (node (node (node (node (lf 1335443) (lf 100066027552796) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 1008921229187940496) (lf 1144045712696983726)) (node (node (lf 99516071190675) (lf 117660629778496) (lf 99516071190675) (lf 99516071190675)) (lf 1098977826827436180) (lf 14967070875) (lf 16577650871)) (node (lf 120409073868947) (lf 103916399665325) (lf 123709622460577) (lf 141304224686305)) (node (lf 123708011454623) (lf 140750441906336) (lf 132506789404901) (lf 3514795))) (node (node (node (lf 10268778629) (lf 105564659515436) (lf 10268778629) (lf 10268778629)) (lf 90673421238059478307651620) (lf 186923151433748) (lf 9445818464107210014928)) (node (node (lf 7822122132367603810436) (lf 116561655005256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1107989974220161190) (lf 139103322218709) (lf 16846119099)) (node (lf 103914654638235) (lf 7084401006900703232156) (lf 1876069) (lf 3211535)) (node (lf 11476967587) (lf 1646665) (lf 16846282987) (lf 3441009))) (node (node (node (lf 918828891648401540) (lf 117659824472116) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452267) (lf 1540295950055694358) (lf 2023651)) (node (node (lf 118209782210711) (lf 125358687682646) (lf 118209782210711) (lf 118209782210711)) (lf 105015911211163) (lf 69825498701911) (lf 9445872513900345131196)) (node (lf 8117288054694580748428) (lf 140200686117051) (lf 9003074085041039229092) (lf 3522869)) (node (lf 11611185285) (lf 7969930299079227113608) (lf 132507057823949) (lf 3219847))) (node (node (node (lf 936836693155217544) (lf 138550679928886) (lf 936836693155217544) (lf 936836693155217544)) (lf 12282388627) (lf 119311441666201) (lf 1135041811574325428)) (node (node (lf 119307280490633) (lf 139653412798566) (lf 119307280490633) (lf 119307280490633)) (lf 68723570860077) (lf 1585320401457348640) (lf 140204578693311)) (node (lf 12819095703) (lf 9371806279240076607646) (lf 9076870068535266394278) (lf 3375445)) (node (lf 15503581351) (lf 14832738445) (lf 69826572574823) (lf 98966247473176)))) (node (node (node (node (lf 11074084997) (lf 109961632350236) (lf 11074084997) (lf 11074084997)) (lf 129205167038635) (lf 14698586323) (lf 62129454063665)) (node (node (lf 117110136283283) (lf 131954281152576) (lf 117110136283283) (lf 117110136283283)) (lf 3691405351) (lf 1810525) (lf 2056315)) (node (lf 981886983952621714) (lf 139100906021037) (lf 8302034753247350751392) (lf 1157564759124345056)) (node (lf 106113677893777) (lf 125908377215173) (lf 16175145191) (lf 3457381))) (node (node (node (lf 110511187435657) (lf 117659287601196) (lf 110511187435657) (lf 110511187435657)) (lf 130304812884133) (lf 121510599237829) (lf 1153054011731804368)) (node (node (lf 7822230220957885309060) (lf 126457259802696) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 450613) (lf 139103322218653) (lf 1711436586065559612)) (node (lf 103914386186381) (lf 1564735) (lf 195720049893412) (lf 3227927)) (node (lf 12013854883) (lf 119310502125765) (lf 1941613) (lf 3359091))) (node (node (node (lf 1433745) (lf 138550545711156) (lf 1433745) (lf 1433745)) (lf 1071961176664260774) (lf 122609976533143) (lf 2056403)) (node (node (lf 963870386419851410) (lf 139652339056726) (lf 963870386419851410) (lf 963870386419851410)) (lf 9224227824150619963546) (lf 140202833862871) (lf 9445872510601273245884)) (node (lf 8117414157133615890572) (lf 140200686117039) (lf 9003074085041038983332) (lf 3359035)) (node (lf 15369281669) (lf 8560262142083443753096) (lf 132507057627309) (lf 3441021))) (node (node (node (lf 14161191059) (lf 109963645616186) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 123709622395033) (lf 974935)) (node (lf 972861642219094152) (lf 68723839311925) (lf 141302345490653) (lf 9445881521099734106334)) (node (lf 1318945) (lf 4362592305) (lf 9076870067985174806694) (lf 3490133)) (node (lf 127005875364007) (lf 53331750363153) (lf 132507192090799) (lf 1245208)))) (node (node (node (node (lf 13221601413) (lf 125354795368476) (lf 13221601413) (lf 13221601413)) (lf 1053937981860438178) (lf 14698569875) (lf 13577312604388730732592)) (node (node (lf 99516071190661) (lf 1736788) (lf 99516071190661) (lf 99516071190661)) (lf 105015642841255) (lf 68725718556701) (lf 17114833147)) (node (lf 51129237069845) (lf 139101174472885) (lf 9445746396616225063072) (lf 3416479)) (node (lf 123705863905425) (lf 125908377182341) (lf 15638241481) (lf 3408231))) (node (node (node (lf 86321394720901) (lf 138550008840236) (lf 86321394720901) (lf 86321394720901)) (lf 1062944631225090188) (lf 9003002018649834406084) (lf 1007667)) (node (node (lf 100615582834835) (lf 117661971955796) (lf 100615582834835) (lf 100615582834835)) (lf 434201) (lf 139103053652125) (lf 139105067180221)) (node (lf 121506840682645) (lf 69823216705583) (lf 128108474425541) (lf 3309863)) (node (lf 55528894341157) (lf 119310502125705) (lf 68726792429613) (lf 3375481))) (node (node (node (lf 5435957257) (lf 1490998) (lf 5435957257) (lf 5435957257)) (lf 3959857203) (lf 9076770979996205891734) (lf 1728691)) (node (node (lf 2214797333) (lf 138553498501216) (lf 2214797333) (lf 2214797333)) (lf 35738222026805) (lf 122610245099679) (lf 14093884496544902529118)) (node (lf 6375858207) (lf 140200551866551) (lf 1612353544764842022) (lf 3506497)) (node (lf 125906229436549) (lf 15705260236) (lf 139104127393965) (lf 3359103))) (node (node (node (lf 12013756563) (lf 125356808634426) (lf 12013756563) (lf 12013756563)) (lf 33538661720085) (lf 1008925627905540248) (lf 8523800631)) (node (lf 155033153011739) (lf 33538661785629) (lf 123710025113761) (lf 9445881518900173848766)) (node (lf 53330676293661) (lf 106115691421857) (lf 57731273498697) (lf 3424599)) (node (lf 15637733513) (lf 132506252353741) (lf 140203773485287) (lf 123155503644696)))) (node (node (node (node (lf 1122313) (lf 139648446742556) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 186923151433748) (lf 141303419347177)) (node (node (lf 117108525670533) (lf 1884262) (lf 117108525670533) (lf 117108525670533)) (lf 135802505322663) (lf 139103053766869) (lf 17114816747)) (node (lf 51131384569877) (lf 103915996946589) (lf 15772475619) (lf 3383707)) (node (lf 8264866511433774596240) (lf 127008023060679) (lf 15906726115) (lf 3285391))) (node (node (node (lf 112711552868493) (lf 105565196386356) (lf 112711552868493) (lf 112711552868493)) (lf 7449468967) (lf 9003002017000365523092) (lf 2007267)) (node (node (lf 118209782161559) (lf 131955623329876) (lf 118209782161559) (lf 118209782161559)) (lf 94905178124558541550665770) (lf 9298167940976811278492) (lf 139104664527037)) (node (lf 121506572181645) (lf 96111964126363120197550110) (lf 128108474179749) (lf 3391797)) (node (lf 99517413499043) (lf 128107668906181) (lf 139104127639781) (lf 3473785))) (node (node (node (lf 14026940557) (lf 123157516910646) (lf 14026940557) (lf 14026940557)) (lf 12148170915) (lf 119311441764553) (lf 16980549813)) (node (node (lf 88520954929289) (lf 138553766936676) (lf 88520954929289) (lf 88520954929289)) (lf 33539064504365) (lf 1144036915530088606) (lf 14093884494345342271550)) (node (lf 14966595743) (lf 140200551833759) (lf 131407143526567) (lf 3408201)) (node (lf 11745419427) (lf 14832738501) (lf 9298240007368015970476) (lf 3506559))) (node (node (node (lf 46731190542357) (lf 139650460008506) (lf 46731190542357) (lf 46731190542357)) (lf 134702322458773) (lf 16846135515) (lf 17114783959)) (node (lf 120407060603027) (lf 106115557187765) (lf 141302345474257) (lf 141304359002305)) (node (lf 106113677910173) (lf 140750441922748) (lf 7584161893) (lf 3375457)) (node (lf 127554490237064) (lf 123709085524113) (lf 1144046262788374758) (lf 138548666662936))))) (node (node (node (node (node (lf 10872832132) (lf 102265050841116) (lf 10872832132) (lf 10872832132)) (lf 96218878664867) (lf 1080978823225868432) (lf 1974385)) (node (node (lf 117108257235091) (lf 123158187999296) (lf 117108257235091) (lf 117108257235091)) (lf 9002857884217955877012) (lf 14698569883) (lf 1144050110474928310)) (node (lf 837756402579759250) (lf 103916399665309) (lf 141302345441441) (lf 141304224686273)) (node (lf 88521223381137) (lf 117111747322053) (lf 128108608659657) (lf 3375461))) (node (node (node (lf 110511187370117) (lf 1409068) (lf 110511187370117) (lf 110511187370117)) (lf 90673421238059478307602444) (lf 121510599237843) (lf 1153054011731837160)) (node (node (lf 7822230220957885309074) (lf 117661166649416) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1107989974220161174) (lf 123709890928797) (lf 2072701)) (node (lf 121506840682651) (lf 9298023808194401632412) (lf 195720318353509) (lf 3244303)) (node (lf 12013838499) (lf 180326886932553) (lf 16040943787) (lf 3457393))) (node (node (node (lf 918828892453707908) (lf 125356405981236) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 188024407908374) (lf 2023635)) (node (node (lf 819742003801809042) (lf 126458199326806) (lf 819742003801809042) (lf 819742003801809042)) (lf 7010609527555859234970) (lf 69825498701855) (lf 9445872513900345000124)) (node (lf 8117414157133615939732) (lf 106115691372719) (lf 8707908163813707907236) (lf 3359031)) (node (lf 15369347237) (lf 8560226109437932765320) (lf 132507057823917) (lf 3375485))) (node (node (node (lf 10134659219) (lf 139650191573046) (lf 10134659219) (lf 10134659219)) (lf 12550824099) (lf 123709622493385) (lf 2023543)) (node (node (lf 720660063086346376) (lf 138554572243056) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570860061) (lf 1585320401323032608) (lf 140204310388927)) (node (lf 14966579351) (lf 1581121) (lf 8781695141208057757862) (lf 3391829)) (node (lf 15503646887) (lf 15906480269) (lf 1648386740367253550) (lf 100065759117336)))) (node (node (node (node (lf 13221568645) (lf 116558702215196) (lf 13221568645) (lf 13221568645)) (lf 102816082649251) (lf 14295916691) (lf 13577312605488510992464)) (node (node (lf 86321931657349) (lf 138551351017536) (lf 86321931657349) (lf 86321931657349)) (lf 4228309015) (lf 68725987057749) (lf 8523849851)) (node (lf 1286173) (lf 139100906021021) (lf 9445746397716005191840) (lf 1157564759124345024)) (node (lf 123705863938193) (lf 117111478853765) (lf 15638257865) (lf 3506533))) (node (node (node (lf 13490069641) (lf 125355869110316) (lf 13490069641) (lf 13490069641)) (lf 130304812884109) (lf 121510599237781) (lf 1153054011597586640)) (node (node (lf 1237015) (lf 131954818023496) (lf 1237015) (lf 1237015)) (lf 532535) (lf 139103053717709) (lf 14020088513050138345532)) (node (lf 121506572230797) (lf 69823350956091) (lf 195720318328868) (lf 3195163)) (node (lf 15235080355) (lf 119311039013063) (lf 68727060930661) (lf 3391859))) (node (node (node (lf 1433759) (lf 139650057355316) (lf 1433759) (lf 1433759)) (lf 62126769446957) (lf 9076798002144061571270) (lf 2056371)) (node (node (lf 1253401) (lf 125359358771296) (lf 1253401) (lf 1253401)) (lf 9224218816401005428890) (lf 123710025162911) (lf 2089087)) (node (lf 4228128799) (lf 140200686117023) (lf 1892455) (lf 3522875)) (node (lf 99517413499013) (lf 1794253) (lf 139104127590605) (lf 3473789))) (node (node (node (lf 10403111059) (lf 116560715481146) (lf 10403111059) (lf 10403111059)) (lf 3557187605) (lf 1008925627905638600) (lf 974903)) (node (lf 972865490711134344) (lf 35738221912093) (lf 123710025212065) (lf 9445881521099734106302)) (node (lf 53328528793629) (lf 4362575921) (lf 1908841) (lf 3539285)) (node (lf 1035927981531652258) (lf 1513271053890756624) (lf 140203907735783) (lf 109961363914776)))) (node (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (lf 1053944579064430763) (lf 981902380739747986) (lf 132507192107241)) (node (node (lf 117108257235077) (lf 1753174) (lf 117108257235077) (lf 117108257235077)) (lf 105015642841239) (lf 123709890978005) (lf 16980599019)) (node (lf 18143888187405) (lf 106115557073053) (lf 15504023779) (lf 3449251)) (node (lf 123708011454617) (lf 954875284611965060) (lf 16175145161) (lf 3424615))) (node (node (node (lf 95117487743109) (lf 139649520484396) (lf 95117487743109) (lf 95117487743109)) (lf 1062952877763674252) (lf 8117540287063797563540) (lf 203417839386674)) (node (node (lf 118207768879251) (lf 123159530176596) (lf 118207768879251) (lf 118207768879251)) (lf 532505) (lf 9298167940976811344076) (lf 141304224719085)) (node (lf 121506840682637) (lf 69823216705567) (lf 125909316706469) (lf 3375405)) (node (lf 11611185315) (lf 119311039013061) (lf 132507057873125) (lf 3408249))) (node (node (node (lf 5436088337) (lf 109963377180726) (lf 5436088337) (lf 5436088337)) (lf 3959873587) (lf 9076798002144061472918) (lf 9224480056518695862450)) (node (node (lf 88520954929301) (lf 139653010145376) (lf 88520954929301) (lf 88520954929301)) (lf 35738222026797) (lf 140202699579551) (lf 14093884496544902529086)) (node (lf 10805829787) (lf 140200551866543) (lf 13208400242012188368934) (lf 3522881)) (node (lf 8412526040113556504708) (lf 14027432133) (lf 9298240007368016167116) (lf 3383707))) (node (node (node (lf 7748434236364146507923) (lf 126456320278586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11363464594523139899412) (lf 1008925627771322520) (lf 7986798679)) (node (lf 87421711769747) (lf 68723570810925) (lf 123709890961617) (lf 9408965512754617893054)) (node (lf 53330676293649) (lf 141300197744829) (lf 7584161895) (lf 3473751)) (node (lf 15637717129) (lf 123709085556881) (lf 131407411994799) (lf 125354526933016)))) (node (node (node (node (lf 145137145610249) (lf 98967589650476) (lf 145137145610249) (lf 145137145610249)) (lf 59926672416805) (lf 186923151433748) (lf 132507057856721)) (node (node (lf 117110136348821) (lf 1966192) (lf 117110136348821) (lf 117110136348821)) (lf 135802505322647) (lf 121510733455517) (lf 17114816731)) (node (lf 85837127663781805736230924) (lf 139100905971885) (lf 15504007331) (lf 3293449)) (node (lf 8265006124671624773776) (lf 14362935495) (lf 16846266603) (lf 3309935))) (node (node (node (lf 95118293049477) (lf 1474612) (lf 95118293049477) (lf 95118293049477)) (lf 7449600047) (lf 9003002018649834291348) (lf 2007251)) (node (node (lf 100615985488019) (lf 138552693194836) (lf 100615985488019) (lf 100615985488019)) (lf 94905178124558541550665754) (lf 9298154428528259072156) (lf 139104664395965)) (node (lf 121508719730837) (lf 106115691405495) (lf 130307497435301) (lf 3424565)) (node (lf 125905692565667) (lf 119310502109321) (lf 130307900350637) (lf 3506553))) (node (node (node (lf 10805715081) (lf 125356540198966) (lf 10805715081) (lf 10805715081)) (lf 12148170899) (lf 119311441764505) (lf 16443547861)) (node (node (lf 119307817394327) (lf 139653278580836) (lf 119307817394327) (lf 119307817394327)) (lf 33539064504349) (lf 1843297) (lf 141304358887615)) (node (lf 10671579287) (lf 7084410014100092207262) (lf 135805726941383) (lf 3457353)) (node (lf 12282290339) (lf 15906480325) (lf 9298226494919463764140) (lf 3539327))) (node (node (node (lf 46732801155093) (lf 1572928) (lf 46732801155093) (lf 46732801155093)) (lf 846776247694688404) (lf 14832853147) (lf 17114783927)) (node (lf 120409073885339) (lf 106115557187757) (lf 123709890896033) (lf 141304358904033)) (node (lf 123705863954589) (lf 1153027620231151776) (lf 62129454227529) (lf 3408225)) (node (lf 127554490237064) (lf 132505178546321) (lf 1080995317913796782) (lf 139648178307096))))))
set_option maxRecDepth 524288 in
private def p2483662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15f42d7868b160b243c35541d3839a07fa0dfc1d3037e001a581c39308692c06206843c95ff0c543634afd87260f5257dc65f039a0e542a44af98176114a57bc16900a12bd632c86950a2e17d42de85650dde16ac2a281e103ca0d140e3821295e716e43124af18bd214742b14aef89922bb6208844e95d702e40284ae983761512573c5b715cb14642a14ae383ce15a2570c09708752b7e013838f07912b764928adc81d3004400a80e9089a0f1256ec38708692b6e2dc8ad98b920f5256bc0bd073a115256ac5e5098a1b6a569c3a30b1e0e7a568c68f0d551cfe12a82e104ee1cfc3554acf8d921b1c2dc85c914f12b360b1848509b501561d48055074d2b2e0bd80508dbb01fc21046db8dba18c436d4ac98c6618d436c4ac78c8218ec01c8ab2958b17cc3164ac1891e2b02561c24904012b0649182770c6a2afe3568abd88462aee3e686cd8f761da2364c6c90c761b3255cc0b5000e077c5444ab78c6a1ab255ac4cf00a12ace54f805101f20d4c1654a9f84122a7a545c20915152ac60c8870b07052abe1bd8aad848e0802555c5e50c1d2aa632586ca954f1a141534aa5873a1162551c51b0a892a8618282ca953f0d441644a9d86a6014254dc2d710f52a660e58284952f19fc1534a958ade1a2a549c35706b20142548c97304ed2a3e444857d11192a361318982951703e40284a89836e07e2543c0930966196c2058438950b03fc1ea4a3b84c203e41a98a3a944f0d045134a83898a1b6252ec15b14b904a6164812905a12a061aa82a694ff078c1a882a294fb02244804a7b8d2e29e634c83d494ef196c53ac4b306361b1a539c2e905aa208a538c9a90f8d29be1a6834f00a129b610081a3040529ae19f82a694d3077c1544a6783c60142532c20b0465298e17482ed106929860e3820294bf09a4133800694bb090c0284a5b837607fa52cc1bd050d295e2e88544949b19740de8a4c94ab170c2a24a5387be0f743614a5183ce07fa527c65d149b0c7c1404a4b8d2a1b0a38ac71514931edc3454a478d420b42522c39d0d021152521c68f0b6a1aaa520c1df000d28fe49b8554947b1a443564a3b854e28e632182ca946f1ea43e74a358386080a519c38502b60df2518c65f071a1522517c1df04c60aa2516c1df03f128ae2b9852c94530d2c33f86ee8e331db434587190f7d289e1a18050944b1e343d4876a9447078c50cca19068e288632482aa943f077c13182a2943b1e143e84a1b82b6014250cc34705451cc60f182008e371c6c3984a17921a1e223d1c7a3142b1f2c3c44a138376001a508c2030402068c0eb4a0f83720a02506c25d0501282e206843894130f2c1e483d707351c5e38b8780940f1b143668a058d2e2492501c65f0ca2146c4f1843a9403171c1fd870b0c5d27fe33e845293fb0e742b449fb892210924fcc08d13c127de32e8315050527d612f8085050526f64de876693e7070c0fc49f18cb2174436249ef88d6021c07649ed884227ae48f87b693d3193c36549e787f60f2a4f2c841039622aa4f1c087000d2786207807693bf1eec3c549dd8df6221a4edc46d032e03ba4ecc8ab0b2622ba4ebc09908d603b24eac65d0cc622fa4e9c595039607fa4e8c5bd12f1273e4d4877c939b058c08449cb8132192414149c986661b624e3c2a50552059406449c58ca210a42a449c389661b1a3aac7550f071e143c149c189ca26fe3e489bd8f961dfa4ddc40b08a926e649e87a28f4326a43d049b784be023414149b5811a001a4d9c25f000d1e5e3dd8796936302d415349af901a26b6248817509c926ae4c5828493531f5c3ea49a78f761f6a4d2c7bb0f71268e3c985529343103c003499f8a2e16242b2499d8aa6266e49a87b493330e544cbc25f132b0974003499382be01bc063499188a6114434083a0931f131438ec71d0ee211124c6c4c509c9262e0e081d5000d262604689878142001a4c2c1a713070994003498189661b2a4bfc44512fb1f6c4bdc7bb0ee925e62e783d492ef03ec16749758956126c1ea49738e361d124b8c40b089d25be3e6896d8e2e1da420d496b810e103c21c49698032001a4b3c6610132025404280070a3625862a489610a89259624a86ac92c706cc101496187be0e5a4afc19500a125761a5891292b706041c14959813e0a1a4abc1d90aa5255633180990511254e0c0819300a1254624984e4929f00e4032494d80561fba4a5c1ab03dd25260c68050928f1c743d68636928b06140cc805092270d3c028802b1225250e01582008e7f1cfc3e649418e321db249fc239046e069410d493d8f961f2249dc1cb126524e60e781bd000d24de3c389358fae1e4a3a3c7d70e8d24ce2c9820300c218ba498c68b125f1edc496c7150ece107a495c52912531d04493c7a90f191d5e38d8756924b127425783d492471d0c490c7190eda107a48fc7cb0ecd2476025804d06bd246e3db89198e2a1e242934917862a1b1248ac3d3097d244e1008203034607ba39fc7170e7d244634886aa921f1f24486c7cb0f6d242e3db873d8f961cf2484c30b058a08da483c69d0d3e0f52482c18f02fe0142481c57303ce22b2480c1b911ff072400348fd8b1a23ee0f3820091f3069400348f7810a001a47ac8610aee218a479c38d086923c647888d90aee236a478c57d0ae62382477c85f0afa218a476c1b9000d) (ReplayFast.packedGroup 6 0xf52379c6f50c861bca48ac4ff122729bc1c148f587a224523c5c6390dd9008615a848d08321a9c25d80210f1623d43f58bb3174619fc2c9891306b60d745de8051011e020c0158ac194da001a489cbcd111619ac345857b110200c45dd8a6d039a001c4c289b091eb1a9c20c84bb11ea2b043bac701070a04fc0a087010b260e0c1a7834b069a01444898bd90056145c3ba80f100ca0ebc1cf4ac18e020e0c1a58a1d855a1f9a47ac701097606340be805117aa0d342f985c5096e241c23c86f28f17008424686a7083212ec15a88f50e021e2c15687e706960e0c09c837c8f171c04246878b17a20ab442f478b85ee06d42da86b10a5f1f343dd878b0a5d23d617b87eb111206d42da86b1055a1f3442987bb0f1614a42b785730b021a2644588f5110100862468021111a109617b8be88043123415a82f700422fa43fd40218d4e106424684bb03120084212834b0d1124ae130830105951a2617b84c117021ac42d9887906020dea212c2f7055a09cc43184250b6615663b68a1d0d6115362a6863d0a8d13063e687bb0ed209cc20f4021891a0bdc20c80210ab20d2c33f87890d621f1c3e487d70f961dc43db84c10ade1a2447882ab0afa160c45588f583ce2ea2155c1e7055602bc05e844711911e262da85b311b513062ac867f091a0bdc5db868b0c6618c433586ad0fa61f343ac87bb0e8a1e2c13b80790981156624682f7055a218c477885f0b6624ac5ba86b10f1209dc3e687cb00f21eec3db878b0ab10086156802110a915662ac867b0a9e2edc5ed455991ea2184335868a8043226435384190976062410e8be1069619fc2ac80210c7a194c28d82a7054a02f405a8007011e2b042a681f50312023c078859508dd2b060078bee8ab3156415382a5016a068c5eb4559839a2a32010c48d05ee0ab43538419043a2f8401083cf07a20f742a585470c8218e431d8be70ab20d2c15380bd017213622acc56f17c9008624682f7055a1a9c20c84bb031208745f084b707a61a7c23c8be7158201e401085450ade2f941a5867f0dee2f8c2ac85ff04922a345f5c00f03f115662c38559072e0aac00780bd17d9008620c86410c722fac1a582a7054a1bdc05e80b50172092402885ff03d6001c0108bef87222fb623780f097d7218c5f4c5b312de1ac25f3c54b0a8e190431c856f17c62f9643185b30b121ac443087c90cd61c525f1c34b054a1bdc12485590bfd2f861f185dd07a612da260c34b0d4e12ec0c484c117c202f446488c70b662f3429488c497c3288c0738bdf80560142260c34b031202e42604bdb8d4e12ec0c4886310c2216c2d9852910be162428b8bd917b601441a780bb09831304098837a97bb0fac30a4bdb83ca17ec2b24bd98056039c1018a6d016e2f5e0e6800697ab01442f986270c5616441ec840497a716442a144c182d603ac07384d7006211ba25dc4c1079e12ea5e8c34b0f3a2f440f1895b00a12f4633f82a50556193c05e80b90de211e426c4bcf8afa14c25e6c58903ce145c15282ab0ad22a3405e839f03a700a40e94bcb8a2e14643024bc98b4e08525e3c039178a001c01181c500ca08c41fb820d07a92f160db820b04612f0e10581b0978318e431e81e50be215925dfc02f04012ef61ae835b00a2061c01580e7053608025ddc2b5040600c43f54ae38c7218f45714bb98d1e1b625dbc66d0d152ed601c8bb4958f18ec3208ab3158e2ed60c3814c97670ab44294bb18cda2ebe2be868a975b03bc5d5c0f100ce03325d4c03104012e9e3dc87bb0f492e960578446974727ac20d47758cf617bc2b147178e2e1dd25d0c147028611ec1f284b6973f190c31c8b9d8b921b0a5cdc45508ae104426d4b9991ca19e44334b9780be002c0718032972b0f940214b938102107a5c8c691171f124c3564b8d84b60c141434b8b8c8e10d25c4c4b308712e1e205845d08712e1624e848a94370aa4153824714350ed622983b508b12e0e15182a703e218e41424abb96de2aec3564b8185c228f25bfc663050a195421d443f862609fa21bc4370c7e10fa5bec64305492dee018818901e229b45bcc08f16ef020c0034b758c6a1abc5b9c78d0a512dc601883c896df123c20f4b6d873a2bbc2b1851d07a92dae3308b4a96d32af43574b6783be271a5b2c78d0a4d28de0b884e68f1b28dc3c64b6386220a025b0c5af0d552d7e1eb862e96bb02641414b5b8a5a24a6494827696b3027c1414b5782d213725aac69511452d4e0b1810c96a31d5c1b94b4f8d162d3650b85289697072c1404b4987c2152a5a3c5850a892d161f584e6968714b45a0ca2508412cfe06182a8967b19bc4334b3b817a115259cc57f0a612c960378b24966f02044fd4b3583120532599c66b11c92cc6325863b0b2a1512597c0bd054d2cb62c4854481bb03740fc4b2b8b2e18ba56eca7b0d2e193431d8adc9653077c1524b27848206ac10d4b2582be0432591c3910a912ba628b858915d12c8657d81cd163f07fc2a2854907be003c1cb4b1d81862c6e0fd8b19839a284a4afc18312bd2c5e05e82a9162b03ac077800b15192c4e05e82a8851316240fd427f84fe190414447898f1214a2588cacf0d8a0f7453d4b01893a2c02587c7d70ee12c36130833f05952c2e1f185a107a92c26034847f02111e760c983828ea30bf412d82808e531ca43ce8750960f)) (q (ReplayFast.packedGroup 6 0x229c2378ba0956315bc1008a6d0406240c0d98ab511552616246868f0d5a1f343dd876904de19a43e487cb0f6e1a2c2b782ad0fa61d643a287c70fae1dc420c86a70af616044c287e710be21845fa8ab1040229b410181e50366073413b800700f2020407880e7100a02cc05b805108de1004385849b0f592ac628b848d0d1e1ab43e987590e8a1f1c3eb87d50832009455b86390d022f6c1cf885b036607c42b382770bc6020436a86d7100a13141968ab110b92ade012802b0a2e1a9c20c8bf5091a1a3c35687d30eb21d143e387d70faa2adc0f881e503c2014400380b317b619045fd863f072e2fbc2a3847f0b5a01dc03c8b6897f70f741f1854697df0f541cb85b70a8d2f6e2a2854907c60e5a55bc0250056145c0fd85690aca06cc0dd839f0bc617c413b8007016e1b5436b80510102130c1968bfd1009261655b87f90fee1a0c0f388fd0a2e07ec2b4800d130a06ec1cf8b3f000d2ade20c86a717ea2f6c55b426f84de107a5edc02b004a2f6c3418689151a2dea5edc025005610645fa8a8d0d120e0c1bd8b7b0e161a1425d88d108de231c5d0c13f01d613145b64ab791fa29b410188d903662ad60e68277000e01e458e47678bee1ffc45982ad10ce1a9c20c8bf5091a2adc5d088fd11ca15ec34587b90f6e1eec3e587cd0ece2e0443e841f067e020455a837a97432adc3538bf5091a00ac0128a8d0d120e0c1bd870b09762dec180868310fa23945c0857b0e2b1c543e44b7b854e0a9405c8a66956f199c3368b33119a079c47e80bd004a2fba55ac30110391db63eb8771088517de35384190bee2adc3b645f78cce19a4336866f16661ffc46688670b162fd42328bdb073a02f42fb8b1708ae00b40f68ab4956f0bdc24686a70f721f043dd87590f9a1d1455b86ad0d621a3c2da87ff11be2fd42c8803114da080c0d981cd04ee001c156807910ce2c7605a80e68edb0bdc10e876d0ffe2c741fd870b091a1a3c35687c70fae1f54353826d0b2e18b43d685e3093611f423f86d7065a0e0c1be89450652091456182d10052297a58ec48d05ee1db43ff868f0d5a1f243e5877f0f8e1f5c3ea877108321a9c25d87f5055a1a2c3f3856f16f630043fc8573163a1fdc238868518062fec5d04c0382fa03141a48bfd86f604c40b54ba1897601440c68bbf005e0ffc5fe81df052a080c032829b039a050409e812f000e2e8403b4c0191fa079c341802f00522a345ffc68905492c762b787f50ffe10642a785730fee2c743f98bf7898a110a58ec4bb0d0a2fdc58e818d02fa01445fdc34717f61cc25fbc68507b20ffc25b847b08a6113c06283b10e62014258ec68509762fdc25b847b08a603145fe829b16392ff61bd814117f61cc4032805097f700bc0148051151a2fe60f182a497ef0f441ee83e3079a1534314802903e21814546834705492dee24684c308f21b5427184b70bc60fa41f186288edb0bdc20c876d0d160ab43538bf50ade2fdc25d803114da080c5bd846510b623f44638573118a073400380b50106039a5fbc46d0e160fec28984790f5b18b431783e30b360f523b6c68b00620ab4353841917ea12343d689db01ce12ec03c813f0256107c3b687850fa21ab45c0868d0d1e21f4586886697eb06240cb84ba8f5b15bc24684190d4e09b43d68203097611b4078806717e7005c05547ad815e15bc1568a6d04061eb447e886716f61a3c23686ad10ba263c3e347ad815e0ab43d6868f0d5a1f1c5f6c7d70ee2111a3d6c86711ca02d42b98007039a237a212c02105ee123421288e90d1e19a435687c70f9a1f5c3dd87ad0ed2107c1378636855719a434582ad0ade15ec2c0886311c2236c34181e70556145c5f64bf18aee160c4564bef951a0aa25f6c56517cb0cb42f186d6884b12342124bdb88ca1a041ce8913096e2f5623d8479089d2cce3348b3296db02bc2224aef8aee1a2a2fbc46d0d020e74577891307962db41ea84eb07fa17dc5ea845692270f741ec83c28d130d241a3805086ff11e41ea402180420ad417b821d0d4e09b4489867f17b61a243f5834b17ca1bc432786a1120e0a9425581e3065225141bf4be589de0e0a344c689032e0d2c1c145a58cfe1bcc378864f0b4a0a940f385fe8d1319fc344866d0cd622144458463099a02f40f384530caa0aa2344c21d091a1a245f284ef032a2fb25f2cbe90cfe12345f284f709d22fb45ba83e5120e1bc437685eb07aa126c02380110026039c14d81f897db19fc5f386f30de217cc327805101720a9a5f4c67f005600945468be7054e0a9405a8a4097cf0d6c1ae805097cb19fc07880ef00f202bc05e80b9110a107c3b287d70ee21114261851308020fd4028890706b61bc2344c88d0b661ac43e487cb0f6e1a2c2b785770b061a225f1c3fd0a252f6e33f848d0dfe1c0c27c85010fd622342d986b10f921f2c3db891517b61a2a5f0c0bd01dd2f6e33f856f0afa15dc444888b0a2e079c5e686df0ac92456336866b110a222c0f38b169227008448987031765244e01082b5122628745d9821d0d4e09b448a4bad809600ac5d64bd9855a216a48ac4f709fe2454015879d070a03c41a2813f06512f5605d805092270ad450e8021043a244c5d94bd18d16111c5decb0f0f69244e353826d12252eee4878b809227065c1c18385068a0ca40a0891316eb00ac03246f58bd6) (ReplayFast.packedGroup 6 0x1d643b887d50f6e1d14260868f0cd21dd412a868b1562160c155477590f2242443644c18fa61d643a2887d103a095404084c104ed1cfe015834706961c2c20088fd070a2dd4302822f0c55151e2f9862a826b1edc54a412f8fae1e4c2a8403f859a04d4097803e826f02f4228412f862e06441bd83170322123419682b5070a13f409b82550d220b845c087c70fae1d3415f82bd01e608140978691028608dc11880790b5a06cc39f4137867e1fa42a38688825f00e4344403f826a25d4166848d056a1fac0c5803f130a21a434882e10eea04bc4468bbb026d04be1668135056a1fac0c5877512ea00fc4c28869091a04bc5c0813f0f921f2c3db868b182e220423687ff806203c23bac6670cda24542318884826f30645838c14825f0b3409a8975056a1fac01f898510d21a44255848d17021f1c3e487d70f961f543db812f112219fc37f87fe825f25d42dd818b0cd22a5409b85e30b4e17b436a8237098600e40978051017205aa09bc62709fa18a201fc18b12ea12341968137111a00fc1858141027e21a43488b810f8e1f5c3ea877511222f9c5f48b7509ee03c23bac6690dae178c2f2888b0d06079c28e856d0aca2b4c2318b16807f0cb40c58975093612ac246877510d2095434882e117021f1c3eb874d057a081401f88910cfe2f9c483803916ea08dc27e84eb0b361bb201fc137111a126c4ba877510d20b84348832d0cd200fc2df8b07111125de56985648eeb062c13086a3041a2a744bb8bc6826f0cb44ba848d0b7604dc448868f0cd200fc169830b028204c409f86ad10d21f1c12a87d70e9a1f5415e86d7040a178c11a81b7038a2c2a01fc68f12ea12343ba886904aa0b845c087c70fae1d343ea82bf057a1b5c07982050bc608dc119813d007e06dc585ca8d000e02d403b86510c9a16aa4c2c26106161a8c10682c88fff241c2f586ee8ecf243c35441378dfe1d9c5f34135826a181c43f83170d4e0b343ff837b06fa04dc0c6817d0e1a014433f81e3054a193c54681c5047208c4585824508f21bda09ac87f059a1a9c20c82b5026a0c5c24687ff06f60df45fa818d02fa1fa43fd805105c22e0438081e30f92306c3e58669130a1edc60085970d161fe40fd8573038e1fda3ffc6a708320ad409a831706960d1c344818d00720e143868c1f00ca30843f487ff05c200bc4c24c218d1206345ba4c1f87b2188425b83d3127d04d618b833f026a0dea60ec3d907c618aa60dc2b50ffd30663358aee953b0c2c1308a9c982f15ec2c08c15911622245e6c68317992a76559864316f60d4454e4c0b8b8e1532166c021059a209a0d6c1af035a195a5edc2f905c2201a500c10905951d9e2008bda859b2ff41668a01091a10643538bb317ea0ab43b3885117021f243e687cb0f761edc3b48c0b17262012605c85718160c5c1c24c0b8e061c2c55788631213160c34547678d4e10645fa826d05fe1d9c1bd8385144e13f427c802b16ea03c4077803718151d9e17f8975041a1a8c3b3837b070a289c27e8b748eeb25d410686a3046e1d9e1858766859b1dd40108826826b063409a82cc8eeb1a9c20c84bb10fe0c5c5008775155e2ff45fa838506f61c04537803916ea0f64201477590fe280435384190976123415682b517fa215c5fa890910a20b845c087c90f961edc34585830b02218c42f8775130a219a484c31706f60e141a28a270e1a00e40158b75178a188c3108203121207145bb81428e6707140034179809205e439187c30e652cf6340899e9517171c0e3854c9403008443f8b3d17fa209c3538419140211b45fa826d006203c44ed8067151623d40558003038a004410181f90b2a163c0f78241046a0f8c2eb4a8b80620c5c09e808f06f6001c54582471511304e48786ac88af17942ab445188a2191c22b4bef891a2e045f7887d05f2304634786ac981f11b45fa83fd005a019401c803713b603c4605c06701552cf65fe8021104e21fc353841917ea00845008b3d09760c5c1bd47298e52012259ecb3d0d4e106425d83170d4e10645fa8a6f0e1a0e1259ec6a7083212ec18b8bf5009a00b401c806507b212dc23f81430106023c0038a8b836e29b454482310b1e252a500ca0117f90b3625d83171516049c0be805104120b1e166864f058d2abe3348b3c940300c420c8a01155d2a2e25d8c0b15160f8c25b4c0d80f224b2545c4bb181612dc1f28143151608da605c47f1812050c01f8a5e981311f423f82ca980f19b4337885a97f721cc43e84c510e1253e1ff894e955f1a9c5fa84bb0b2e080c5368c07155e0dec5fd81c5000e020c073816500de014401c8142980f0c5c5fd4a019402209a602c5cd0c552806500803117fb0ab415a87e694031c2c2cb8a0117fa300e0e2820297fb0fec2cb862f07c610645fe846107360f1c31683a30ac208025fec39b07992fee156882097df25d440349a38fae268a25fc10f097d2f6e2f585bb0c5525162778199128a29bc2f986f29743107c3b68764956b02cc0754767807e04bc52f82ce8bef02dc229454780722dd2212c1c70a2e151a010c2b50042109443f85f7156a1d9a55bc00f0a912ad617b8985891a1a3c35687cd0f761da43e987590e8a1f243e587b70f8e1f5c3b8866908321a9c34582ad04de26143f7885717ea2ac401580250d122a341c1837b16f61c2c34284bb1152))) (q (q (ReplayFast.packedGroup 6 0x131436a4c918d5626e43074c8f86220e12646c803062e207a645cabd0d51322620a825f0cad321e03e8495157a31f2642c48f12de1aa2641c5e30da932064b786ac98ff130c5dc4c7d8d220b9c4b24c7b8cde215263cc5eb0d3a1bb263bc58b18eb1a0c28f81eb0ac931ce140827f04be09746254b638cc207445b14c71818a0142637c2db05c220f2385c70b113131b644c870b113d31ae40c831d10652a5e1a58a9698d30c4c188880098cf123c20d4c65891e2e8a631c07908412bfe32e8afe954b1a045524c618a36152a62fc591072d317633088dc98b719642e186c298b30f542e4888c98af212c2e1884698ab19b42224c538642202a628c66f1071313e12c8280989b0224625c09b000d1c2638488989893251c12b8854988f172c4134c45862a0c844044c438dfa228a620c2590505235e37e870911ad27764ee8890987f1bec37c88d28237046c20f4c3d9876224437c888c98771bf438388e89873213c37e883c986f174432c86ca986b1ed4619c69302a309544a3414f829e054436c43378d26131c19b4aa99552152a618c1cf04fd30be19786d8985b0cbc5e64c2b86320e12614c51b000d309e3be84e4984b179433886d4866f0cdc36c4bd387122f4a611c3890b0e150a610c0f30986122a60fc7a10c21305e34b85bd0d9529e653c86c68ebb28543ae4c158d260cbc5414c0f8b3617fa600c2a50552059403380c897eb1e0c3d54bf180ce001a5f7c07d13f501ce039865697d31a4c5414bcd8d262efa5e4c31b02992f1e4be8442978b1d7c1d34a838ce62a0a5e0c49102ea139a5dfc6710bca1b5a5ddc1a90cad2ed60b0816909152e4e18c8b858b961b225c0c6970d3225e25b8c5d50b820f5258bc5b116712c2e12e81bd05012c2612f808905052c064d486d695eb093c30a4adf8cf617d42b14ad382be01bc0664ac78c76193421c4ab984c2082c0db81df0362191415482a501720d440288ab3805607e254fc33f05fe0dea523c65f0a32195a51cc26106aa291a495c02d07fe0192479c65f11e51a9607f86a5125525761f183df08791f2e01180648f87192451c47b38cbe152a3d8c269081e02cc08080768f5f190432a843c8acf159c322856a820b041400347a98b760f523c2c34d12b9002623280088ef7162455c475986162aca3a9c699153d1b7e12586de8e431d4c39040498ef6012238fc77b0e3d1cb63d9872c8e471f0c39147398eb21ce2395c7cb0e551de63c287788ec31e143b047a78f521e9a3ccc7a90f311d7e3d4875e8c6f1ec431b472b8f5e18da024c72b00911c8e39180488e4f1c9c02446df8dbe166c30c860081d30c2c5634009801203a255cc67b15e92ace1308ab292570cfc4954ab18b2e2efa212c58908492a7e2068b84953b11ac56f4a958ae614a253fc261153d29861308a7e949b164c53049d38062274a481c5811205276e2c68bc08e530d5439449b78cb62c024d3c25d1499258e33189b6929709044a547c9848a2f22137c12b161100fe43f803f0f9209ba497c34b0e020e0a137c2b510161254040826f12c61fa2137cbdb0e8a269c497834b07061c04137492f97b6276c3ddc68f157d1da62bd886c8e8b18c455f426f925e1a2c4d38a9517021f4c3e687590f761d143b48be904dd2a562b7887917d215f410181c710e9276e4b1887c934f0ab44288963957a2e02433c02b0d111f2601f887f05fe0ab41bd833f06820d0c1a28bfd100a0144557886705f21254040802b0d1e1ab43e487d30f9a1f2c3ac87bb0f6e1d143b4826f8d1609bc2b7896304ed2516340839d0ac506fe1ce8b708153178c37b403f90fe008420c826d062e06fc5fe837b007e02a2394c67f0d421bda19ec729067902a618b834706921a2401c8149029a01a4054810d0006005c1e9894492eb191431c854a928b086c11847c5804607e201fc317007e289a0dfc87f00420c5c1bd83850d4e1f144a78689068e0d2401c8bb50292020c047810d079e0f4c49f800712ea1c2c2eb81bf046206ac4a2497580720d2c353870d0c422dd24a7c2ad10a91f1618b837b0f8a289a3dcc7b9134e1b5a4a2c02b15111f5e03c8b6e8e9f1d643a7473b928e1cea3a6c7d70e9924363e4890d1831245628d81b091eb030c153403f807200fc0a68149002e03ec05447d597461a2a3e2c039176a2f145bc47758af61a2a397c20b05911c9635182c88b7f00b44a742cd8ba616fc1ea42c593521ed201fc30b02920b141184021804200fc41342ab80562dd407883e50022011a07ac0490e4a1f1439780f4807f0b3401f82ab10fd1dc634280c5054d1cfe32786f089830f8c1f2823685570aac353841911ea12ec3b886cf09820aac39f86a7083212ec17f87748ee30aac39f86a7083212ec3b88c1b0e0619fc1c184ef0f27169437881e30c9e0a923bac37b0a020df23b8c2ab0e7e1a9c20c84bb0e160e0c4a28c1a8e7f0cfc1a586a7083223d425d84c1891a2fbc3e687bb0ed20ad45c987e085571a9c20c88f5097612345fa873f06f60e0c17f870309fa13e45f787c90f961edc3e387d70faa1dc41c1870b0e060dec17f82d3098219a4345856f055600c44ed83cd0406006c55c42ab8cd21a2c34782ab160e160c5f88bcd11550aae15588ae8e7f1a2419f8bdb06961a9c20c8bf511ea12ec246826d0056303c39f8bef0f8e1f243e987d70f96) (ReplayFast.packedGroup 6 0x79c2c78da89be324f43544def8b2a150a572c38d0b2a2b92669c37d19a61a2265fc589197d37b62de86c49bd70cb45f44de98caa0a6422c4de78e62078c6f3800d03f51e8e2d88d7f0f462aaa6f3c04d00661cc26f2c6890ee201421a8c26103c60d441524de38caa113a6bfc1b50b6235fa6f0c31906f9008e01182029bbf0ad41588838815b15e42f280ac9bbb002c1014ddb94e22f326ecc51f03c215926b9cd730fb12d9e0028b6687db104c061845882ef0fb40bb84e69baf15d42aa4291852215526eac2a902ca0a926e9c019072d374634786d49b9f247c4fd4637888e1de431b4dcd85a620f44048277036a0c8c4124dcb8ef21e3a494c5b1036a24a46bf4dbd87d636f26e4cb650d5d371e40883171059371620789010caa0a124dfc49302ea26fa1d5c7610755370e21c848d1b83149c3c686b09b7f10ec21c83dd073125a64b485489b7b05c424989bf89ce26fc3584dbb83c60d6c1524db98cee15546dbcbf5088d36d60fd800d04012d9e1318b669b67098c5944db18ca210f26d7c067054d36b60148391078d36ae0f382a89ac701bc6b14da9854a369e100802f0d11363e130833f054a078c6c746138b5a184a6d2c0291b4707341014cef82ea12446774da1891e131434787cd0f021f6c35484e30c12324a068c67301a1367e4b189009b3b001c507c25d141d034626280d09b370ccc5f44d8b860e0a0a2acc07d092a156420f40d5892a2afa069c69b04b60c2416540d181a203540698d8b16dd36661788a4281a3123c272877d0efe2c3c48f844501a2107a6cbc3df0735365633b8d6f898a35bc2f281d919b5364e1898c409b23222c12788309b1f0c044a4837a9adf17943398d6b1ade1e5c05787db054e0cb456a4d8d924609da6c5ccd1088926d64da84389b130fa42714d87867e0df26c2c34b054a0e0c0f189489b070d342f986ee9b0316bc6bfc5710a5133be67784e49afb19cc2628b0f135211141478a829af719c422b4d79817e001a6b4c2651ad135c63388d709ad31a246b44d77863a09fa6b4cd6900a135d62cd86049ae724f45214d718bca1f1c49a8d6a9adf13142f28ce51ad535b61698ad09ad715c42a94d69817e0a9a6b3c0310405359601782029ac7057c0644d61812611ac21b4d5f84c607ac1544d5d841e06c26adc0eb001603ba580ca711771184634786710bca2b4430887c706da2c026acc00f0735355e24a841e9aab098c0034d53810201ec3f84d518d1e353e24989c09a9b0be4175888e9a971a3c5c74b3f84ca2cfa550c25b154128864de84e28547288415140ad8ce61314056456b8d02163c1ce856a9a93090c12381b096930f9c5a44a0d8cc207045064d478e02345a6a2c64d0879350e05a89ee9a8302f4342845f137534fe0c9868896e72dcc5214d3d892a1f52699c67b1a6534ee24686c899431a0c6504d398f6e28545154d37921e2b4269ac5b1104534ce2fd834d0ddd34c604b80069a5f02e40774d2d81e205640764d2b804a001a694c1e70d060a924ffc2a90caa27fa693c031079534962c28d238a2e348632c85429a3f12d42e486ca9a3b17a428e8564929305f44a44a078cb6281a68dc2f71a36198441d4d1b85a60bdc17d883b100e072c6394b118cb22c4268cc1890709345e1a5837c8edb1db43da4d158cda110a689c3e90c59344609787b49a1f2e5c1424a7d94fa31ca686c8230b6a21d2685c4cd089e11443268413018e05943784d098db2273c2724c1f983e1b5a683c093086d1d76293875d074d34160ec81b303f5340e28b851b03dd34062f2887899ff191c21d4cfd865a05b41bd4cfb82ce033267cc7990ed533de05782a8992b130c64a473f82b2057439f49578bc6255a55dc48f157533d634789c193821ab2679c3eb0af22aaa678c08b013a001a4a8c17112a133be496877e875715e41d5472d817a2cec22886550dc20a9a38bc717088502c639680b099db15c43388cec88af15c422b4ced8bca15423b3c7670d1533ae057816d01dd33a604c8b7e99cf0c44627473f8e7e0a9a672cbf50891338e28d85490a8a173c1cb4ce188aa113c0b38067018d337e1ee839a99bb02540034b9b88a211545cd865502d21dc2527c1c3149d336e15282a9065a02bc4bf86da94f329e42a149bd937a106a66cc0910505335e28e865699ab127421c4ae1871e2b8264dc12f0f0d29e600d8396940f281c2dc85c9124a29e2056cc9b0aa1029e05380010159334e0c6838499a3247c3b94ccf8b720f52666c527144b289420d4ccb82ba1372664c09713c5331e4e8854a8c2b12441f581750c29331618a8b6a998709745b34cc193522a0a588c5c30d8a2c44325854297eb1de43cd461589ce2fd430a4c95992a1bb24ccc28513322dfa65fc5170ad132f632a843899770f541ca89b69973072c13f4cb7887a14fc3654a558b26295265ac9350aa932ce235843a996321443488864995f0b441648301021132b617682db107532a61208ca88e5f099c3974cab84d203ec1654ca983560852653c1c304b60c141404a6b84c229aa652c4350872328e00c839880e301c40664ca18d120a9415381ed15d5327e12c82a8993b1a241c147498e921de42224c9b8f361de42214c0587f2301264cc66301322e3264bc65f071a152431e8651087526e618988068c232b444dc8610992b178c2a84c938ce6)) (q (ReplayFast.packedGroup 6 0x20941f585b10eb92f162b78ea31d89074e320865303ce074c5464b159dfe3af405e8efc930b2f143de4759817a117c58a46a586960d9c16982e105f20bdc3f487e10fc61a843528bc3130a32ac53f83d5000e1d644a4803f1c461fc2781c31913e13c0603086289dff0ad43f641ed92a607b450c4efd83ce0a8a26bc4d700a111362b6844d0ded32ae3508caa9df710ec77cc00f1b7d3bde2c686269deb1a7c26986ec9de705a41af4a578cb2071c52b4a8788be2a1a05dc0eb01e202ec5ef4ef1830e0142777c30d0d893bb6327864d054e1b942294eeb83ce3b8402886531dd317ec4bb4d078966341a2dfc1870b7d3b9e34f8afc9dcb023c0034ee380a22f9c3b84ee197ce2dea52dc1df14b53b7e026819e948f291c57e4b99805a2e6276ec02d00a12e660c380f090c32e64338867510c13b6e0f387530551074e2c481d29db30094076801703f13b5e4b78c1091cb23943388673118d3b460f38b3f163525de4bb856c85db09b47688c6f05da21a2768ced1111d3b3e7678ed585d60b544034d178dfa345a769c8cb05c221c2768c2d510f53b3e43482df1011334e18d8cd29d9b19ac44e4ecb8b7a152a75bc66b0cda231a3bdc94902991d4e0f38db5151901d620585890a2e197c57d8ecb10ca1bf434a8a750ef63adc32b83d509a61d4c52f80749d97079c1a58a8d054901d6378816100e93b2634e8a469d8f00741d443ad88720eb421e4ec59d8a236c2c088ae9d8b160c2be88aa9d8726dc4e84ec18d3a17ac37b4e45881611747224ebf8826195a711c09d0962388a75ec66d112d3aee16f881a80eb01d40834eb98cda301c4648a298e0217bc5144eb78cbe12bc2e78a4a9d6b26dc1ea4a758dfa29d22e9c3930ba61532759c3ff0f592a061308a809d63019c05149c783d6271a757c38f086d3ab63df87610751316644685b918b13aae1c383d49d5319a445149c396aa270a753c8b7095a203a472c8e50cee2332752c07509153a8e2f785649d4319e47504d0b90ba21846858ea18cee216a2d4c5a903612e3e3188b8e9d33102c74c4a6394c6223c17b88249a9b353440d82ed1011302660483d495c7163c1ce8ae29637162458d4e9f886a006421c4ca3886a10e45298ca29d3b01841004e9b8906195a74cc45d11e53a5e00c83c49d2b0e440034e9380322a32748c38d086d3a3e0578e8d84c20aa2745c25919891d2626287489d130c343654e7f864239fa597c68504c22cba743c01b07313a162d7857d1c5d37f62d986aa92b3198c4ac411d9bfa0b2a08cc11d023213926d4c2a51b520a8a741c18906f53a0626284448237046408d4e7f8cba39f60488c409cf7025413f437186e20da46844e79839629525acc66316b139de12c82849ceb02d41544e738d0a2cba738c309050539be33081d1171914f621e84390a7a006c1de83989cdb070c13f4d93813e198c6c94cfd898a2a0c67e84e49cd7198c6204d0b8cfa342a734ca3f1b59399e2c981cb03f5399632e8a0e9c03236470088ce9cc737541a880509cc3247c72fc4211129397601088829cb719cc4224ced926a33b272cc6a30d42180272bc57d0a59144628888989cab21341568864978707845e14e53942e2a52728c69b1c9f196c4e14e4d93523922725c8e911ce39263478a829c8f212c5df88488a6316bc2984e45870e12c421a4e438d8a0f8c36349e993d20a1a720c6310d5532d665a87b48297051c0a5805b008938fe15386410c9e0964361884c9c7b0d041634e3b88862ef43454e39978e2a0a71bc64f1a4938d61ca87ae9c6718b41ed86269c6315cc3454e2f891e1d9a716c5b70bd618aa715c5b90d9138a64d2868a847f1b6411f86d48f3f01243cf4dc98b6a372262fc54b0a8a0f7462f4e278b6e1512712c02110b11c962d087249c47063401a814c9c431b1468f84a1199d17de20985f69c3f375415281b104860d826c5c0911b152f0e133851f036e2f0a3d4c5cd0f51387632d849d0d85385e01580e6998719646614ad78d0a2b5a39fc67f0e7d3736247868f0d5a1f1c2f0cb0f19c517662ec83d10bc1336e3398cda9b0b19fc6c24c45988a37326f4c6771c2d338e3398bf6996f196465b4bed8cee2fb24dac663136926fe17989be9987000c6714b21800a330a4ccc65f1331074e0e98b2095af119456b4b9185ce2e4268dc2e51a351cfe1ae873e95531964554477b8dfa1dea572c65f15c936ee3248de89b5b15d42934da58b2a36b26c1c5951b4934963808d82991b19fc6dd4b3b8d0a2cea5a3c517168d295632c8a549847145c6114bd38b8a2f4a59fc685167d0fb634283ec98d3170c6924c1798d232324eec659182d235e46b89dc97271c1c5c94adf8a3a2b7a3d8c0870f61386e32186450486092c2d54e1988f2137267cc55519f2108270bc5750a5a1e1c3c78b0f0ec2250422383a9084202bc00e8e1580f203b2709c6390c8a2582708c08109223632707c0951c1b07241424e0b9a5a0332094c6430c9204a2704c38d0875381e2e086c49c0b0fac2bc83a69c070fac1d34e01915602b44624dff8aea14a2657c2d102be32ba6fec341059e069410a4dfb8c8a18e42a24df9856a20fa6fbc1e70d0632fa2e8c5d1047137d619f8261054937ce0e287c49b531a146b149fd8d0627f21d9c4590766114a4fec1e70b1e36a44fe41d38b2a074a6d4c6530c8a) (q (ReplayFast.packedGroup 6 0x18fc684c901000e26be04a82848db30cb444a86d9102e05d42488d090d1e1a4c4718ef510ed1b6636c87dd0fb61e0c4d2868b0af626ba36cc6d90d263c4477a886a9e232ee445049fd84b202444fe46db8e323c6c41e888b0db6130c26288850d0a02f422f8465145e220c1d0888108b20fb42bd8655000e1a2c78887b710123c3648f8b368db73c6c38c888b0db602bc05e80b501c222145bb888308d63c744404b77910a106462a846f161e1ed4345856f0ae63c3444446db9e3620f438c888b0db620245bb88851e52220c2358f229e532214793c49101022e825bbc45f16ee220a36dcf1b0e32222c36d888308be11ac792c8851e47220478fc57b1c751b6e78d883d0e32222c20c8b77110a11bc0188acb0f6a26a42df832d143e0a8c0f186da95971a2c2b785731112296c39886db9e42001c0418aca8b7f00c45f486db15aa2ee443485e3111a223c530830f0b2e3c8451d80510b7e28441ff85c30c512dde38c888b0d0a119451788810af61a2c3da87b71352247c5bb832d05460a9c0f18265000e3c7c790c025011e2b2e78c8acb01cd2dde38c846507421b64349886916ee3c7e59b880896ef1a141308a61165e0d4c0288a2f1e323c445bb4f1d8af62ef65de868a9e370acc41f4f198056061c0734f178566210a617c9a9185d3c561798dcc9e271a2c2b988469de305ec7784f11811e27f2787c68b0ade15cc15988471e1b296c6c180069c5338a43ed4f0b89221c5c2724f098ade1a2c3da89a90b2e34042628bfb185a2322533ca67054534062b785970d161ed44d486d90db61a4c6804f078922202a782c9ed0d15355615988028223020c0478d550d0a044273ec2b3108130be3498c2e94530acc41d49fd817a1a141548a2913fa077c6954b5d82361392512ca250a5903a612c82d301d20dae3318b5c81d30b4c3da89a9182a1efc3c184c5117e21bc1b582f305e21234407882b012203a473e4ef58cba096418482830502036c64f81a31c993bbe6e6848f06d53bae34d8eee86d72ee41b584e49da70acc4224bbd977a1112768c32f10d52f1617588008e331a0c38c81e7193e02d4480868303ce327c07080db017a09645e24ecd92020a1275ec68f098a3ae60ba82f31a9d3a3e2628c549ca30b4c13f4e4d8cba0c246208d5f810a33725fbc7b50f6e26a449e8e031abe36644628aed982a21d238cc68303ce2bb441e8891110e2fdc40487190daa1d943da868b197e11ac59b88828dab221426281e70d062c3c4d486d50d26111474788688e33079c34180bd08be119415488831102074c2488081111210742c0871897ef2bb444388911d72221472688690d261b543ee877917ed3936576888711223ae444284c503ce1a0c1308e8d054a02bc05a80e1065a23f4388888d1c9a163c0fd8c5516322c3c44487b5176139364428887197e3944345830f1c993ae60f38683017a119459f82a91922220400381d3004a3b6c444856f0b1a1a2c44681f90f6e06cc0e28a15162e209265fc881073e160465f88889ca32214443888108de160c728868b1c9b223c72687b495db2bb444c4ea98f062d12751c7b50d152bb60f386830566213c5768845098a3aa47518aed8d0602f423288411db615bc2c6868b15da212a754c46b10820e7c65f88470b021a2c3da8b0f1352305441d8b6d1d193a8e0f3846f0062163c10046d5898a079c3418a830daa0cb42f182a50ca625da695cd2b01cd39c63da8e5b961e388e5fb88969c23204460a880698f70f7463d4e039196305443d4d5f905a30544114d338f6a26a460a4cad89b61162648c6831abd29ce539883b05ae207a176ccad05da213263dcc690b860e5c00d8b46978b2944142858f0cc611ba58ac65d1ce12b7e34d86c4937b13146e6881b02ea12444de84e492ff13144bf8be895af13144bf8c14959b079c341858d0ad2194c15480e111f929a634780d49453037c4ffc187143527f620980c300ee2b341f649c78cc60a140e48dbe90bb079c12c851f0372387a3fac69719ad1e46006801b078d1e3e00289c68d4b01d472d884e80eb01d4766463393de03b404b844d951a0446534800680eb31ec03a8ea90cce079c75e84cd1dfe02f423189fe80eb19bc03a885481f703ec03b4075822201d475482b50c62199c0f38ad706960a8c15280bd1da227f4329864f0fea1ff43fb87ef178a28a435287fb0b5e0fac64885e30899135e47e888c822b0ad415987ea803f0ea402a801e822301d4754866d056a18c433387f31196079c088834b1bea3bf46d982a51da602d405c8eeb0ca6193c0e9800703261f143a989771d722314009856f0bc616bc5ba83e91921044633682b3110901d63378b150cce3aa460382b50fce2b7c42b885d1c06218c1f585830d2a1a9c31886330566214c37e8d3312a6135c196834514de2144015838505a60c6418d8821100a01d442f85b1036a14a43c387910f1e1d344b98783057e09dc08a811109cd01d633786671d52301c319858900ea080c42c81b31c21135e3ce84d70de1380e2f7858d0df238cc77a8ccf0c4d2bb63df87611c052b7e232839d0062163c0df8adf07960f5c1ea84d315d92c5675486951dfe2b5c37e834b1a66254c1c14ad79dfe3aa43338ebd017a2c540f38b3f0552194c32a826315ae074c5e282b3110e001c4408889004a2f9c47e8df3111a) (ReplayFast.packedGroup 6 0xe8c44284c51b9a2edc61284e31e3e220c2b9888d07d22204766888884e31a1405e8e09173601e41d08acb157e220a0bdc88b0d1e20f407489ef07462214262817b1e3e02bc05a8881006209c44418f411e8e23c4446868b058a3092138c4c51b9a11143b9891f04e22dba4f7c6851e5d16fe0748f1b107a16fc34181e71e92221426286d50f6a1a2c65f8031151e20246758883159602d44f74a8f9e5a27be52888fd151d16fe41e80e91116362c1d18885098a3c7c44080310b7e20245de86390c8e33ac4418f4115c222242b9868b0f6a2c3c4d48b6d006227bc0038a1f065a2b547a3888c99d7124459b87650d9a2c3c3c08c5519d613925dec4c51e3e220479888890ae61a2c3da87b7161e247c59b888316da2b2e01886328b7f131478f888100622ef40bd80af0542111458787b50d1615bc100417b898a3c7c4408031159603bc3da818702f626a4533832d0b7d2ef60188f311dca2224057857317792e2632d8b889dcb3cb47724d8b911603a434280bd1c122e6c79783a1101200c4077816d1b1618fc32d865908a6220c44484c3092215cc7a6c4e51e731b643454d8b8d0a02f4074803101de3ce40ec8d8b1e762222528c589163229427a5c1e70d06074c4cf85e319b53d260f38683017a2cfc5178ed9000d3cbe70480831e5d3d1e01885971e8b2a745604f4380623d061c6859507913a5646c85950792296e52d8e949e7f15ec71d4b8981262e2279eca5b000d3c762cb8f1c9e7715cc76f4f399d1a27f64fe82a29e6f3c840034ee5945e3b940764f35836a28aa799c5731c77131471d4f318062165452d83cb07920e440038a8d016a03bc0318a1a9b1700c405e80ef1e6627f47988d8313de362a799c0bd054e360c5464f318b2a00c405e80ef04c21a6c50d80631b06080c1e680ab0a6e01b432b4f2f817a38245178ee49e5b02d404180ec9e570acc4234f2983b23392792c49109c533966728dd69e47205c40c80ad10193c761ff83ca9e2b02b445a4b9b817a2e6a648c259017a380c6488d5e9cc339843db4f11860a20d275cc10f11960bcc75c4f0b8922106a784c0790122026440488831ddf12444984edf996a1a2a704c685017a2e6c70180ed1c120e826c5c2610d0a02f42058e8d000e06bc6c54ecd871a16441e14eb9919638c66a588109c23197418482809c13009c5464e038d0a02f407680eb00be286a700cd4d1a95362e34d865b0cad340632f8e0899eb0fa4273412f8bca04ba617c7150d5903a607488a296ef23a46bf883693ff131477749fd82b63b7c1b042d585b20b5440149cf9c02236a3bfc0251e4207140f181f88e331a4c36b46db9a721a2a074c0e9113104d653080250056001c0288353143d03a638c86db04b203a44458135015e02f405a80db01c222142628b770efe220a09ac0e90e32222c36d89cf110a1314792846b0062220c4fe8079010a024404a8809000e12440ef81b9083e07fc48f813493fb11ac4418031098a039c0b689fd1e1620224fec03101ce3c64788817b14ce27fc1968d00939f1c64445845f08ca220c1d0888113fa15ec404868b09222e8a074c6db0e3203a405780bd016a036c12c89cf08d62b5c61684c5185e2404407828504fe05d44ea82d31aa130be262825918aa2c3c4bd877d0f6a1f6c4d6868b102e38442b98e031e463caa616c8c7116a2404408828504fe124432e866105a6232c462868f17f71ab45fbc5730e292b5e12c8e7f13ca2fdc480827f060e2b5c4374bf7898a3154587897b0f6a1f6c3458c151c06238c43d857318ba362a4f2c8c712020a1413f8661060e0c744628bf71c61273e12c846f0eff198c76646d98f061efa1b8c4c319e903a636d87190db22794235803106e222ec46384c501d21a2c2b7877f10ee27fc60a89cf102d1dfe45d8f111e46205c78a88e286e300c423587190db20e8c12c8371098a22d43bf8bfb065e3c244ff881102ea1244616868b0ae623140e586611e3930b619786930f6a1efc4d48783185a1b5c27388c90bc60fa41018629078e07240e58d968eff11ac45a803104b23c4440884911e46232c34782f30d5a1f3436689a50d1615cc46281cb0cc23ca420e4371806211ac12c80e90d1615bc2b9877f13fe30bc1b8803104b219747978eb91e5a22e275cceb9139f273c4d64f2f8cba00c412c88151e5b072c78eca5b1abe0a1275cce11182a33bc43a8079153130be78e8871185e1df24ffc25901223c64073817b13fe299c14e82008eff0964788877f1e460dc61b888bf101e1a3c75c43719e561a3c24783711b993cae40d88dd19de072c3308f2980f20a12701cbb906d237323bfc8b510223c7446284910efe28d40e58661127a20b414082ef0612304446540e98f6a1efc4d4878301d2380c78e8e11182a26b44374e03812239fc78c80e71c0605ec5dc832d14cd03a63df87830f6e24f47888f1d1e463ca445f880f01d2352a794c7bf0f061ed44d489ad1dde206a791c65d061231045078d5e9e3b22d44d688109e2309640488d8b01ce18e44ff4e71918e20c446c868b0f6a1edc4d4893d182a366443b830911c5279638c86db04da1b64237866304b2026414281cb13ca39c43454ef583b2375a738c6db0db239c24f2c9e5115a160446c49e58af615cc4f246d984b21c64342845f08ca28bc15383a113fa1b64261845907da))))) (q (q (q (ReplayFast.packedGroup 6 0x24fe2b985810ff22b8c3f744c189820f9460e8245127d1d8e25a87629c0331344054de984b2293a53ec65d064229f26f1c0e90fd931ee159887e8ec7173c36547218e421d8a454c69b061e22a22e0cc5b18f631a2106c5c1041a08ca6e7c7b7123e1b7644a86dd0fd935de0488d769b8b001c04a81d504fd368604b8a029b2b194c142472b941e2db231bc9f517790a462ba872b0c6e1e541484d8b84be02141424d6f8a323b2a66ac65b081a3352677c66305a633ba6a6c6631b8935263318cef84fe258c50788fe99d7026446a840f138d33967918810938f0a140e589c699bb218c42d80ad10ad336e1698ed686c70abc432420b8c76190431e820b0e5e0b3c6a4816106c53366157887e992316047774af58afe16c41f58af4986315cc2a84c2d8b021f5260ac7b7178316043454755849e2d143aa8372977b240413f4b9b941e28240e48b6d932e2db2504ca0905012e1604a899696db23dc1414b158cba336256bcd5f04fd2996246841c94b7021420980b701da00c44c84a099cf6265a4ffc65d0612096c5078b151c1e23da4fec44504fd27a62628e3893cb12cc40549bd8036001a4d1c83505b6208a4bfc49d15f9234e2f289a291a31d9420d48c786462e1245dcb1505920a04042809511f122b604a8c309153388436340e981d221fa445c1bd14c9221e03c89fa81d30abc07443c99412006c1e448738c92378a42ec25b1abe2c52409c0790da903a607488548e2f00541cc46d584b62c5207dc26901f516fe0d9852c89af0cc41978850889b19744f440fb882603ea222cdbf003610ea0bdc1b70e6504d66f488de81d3228c074817b026a09c612c827113de235209ac135110e05ec07484450d0632440f386d5110a1ed4262868b1e9632fc44480311762135a222c135110e03a44458445006222041d08f3f110a1a145cd4445826a221c0bd825901d227bc22286391c1e001c0ef81b903fe0a142b78f08888b03a40bd89ef026a222c4438259089a0e8c44284c51e3e22042df8f3110263654446413582f609640748445004a00ac13881350d06079c64f8e63016a217400342718062009404c8663050a06e40e589a11b7d04d6222802b02f6096407487170c72191c09a8085016a01dc075828302ae04940cf41358d0a18e40188025003a04d4454827104b221cc79988bb000e22b40dc8a0f0b020a141698e710122293c4de4873918e22d44808573050a1a2c03c80910f6e373c40841358d0a18e43228031004a09640e58e1314420a140fa807901220364151832d12fe23444698135183221cc3da89a9179925fe4bf84c5177a22ec677881692ff231c45a88a71192204460c81750922233e75487be8e2f1114015817b04b203a438b8085016a286c075471781d2111401883a1173600740bd89fd0e2e22a646888a9119e15cc756868a8ee71d7c3de4717806200ac01289ff098a1c5c45d8f1f11491c5e12c8b7b065a1c5c00381df145e398c057897f10ed1c5e26287171e3e26b400389e5101a1dcc517427184e223624ffc02504b2001c51780af01b22b5c61649fd804a09640e5866116da0a02222c17b04b203a44f788d5088a079c4f78a8e91ab026433188c3850a383c476444581d205ec4f78259088a18e47078007120228b245bc9ef0792296c5044445888a03a40bd89ef089a0e8c79885bf116e233c46988d1120215dc2f2868b0f6a24d46b581d903f122de1d189ef112e131445b8e95117623845e08bb0916f131412c8813116e35bc45e48b7898a09646ca88f10d161ed43df8b0f13521e0c62a8c1513fe02bc43c88e7145e3932409c25911b623c42f28c1919b61ed40ec89a28b7f3cc42cb8a090392080a226c0bd139e3822222c0e902f627bc12c844d0c721a1422288d1116e22a446189010af60a14140868b00f2024404a82d30f6a204c0038b0f14d2077c22388d5015e0c244fe80ee888b1a142df8445098a2ef445d88ad11c2160c3458bc18f7e26943c18da1135a33aa5decf3f115e15dc71d49e580f20244677880c888b231c45a88a7119230641f584450f7e20443c18bc08b7f1a1431c864504b216fc2628a21177a236445d88ad0b0227925decf3304e128860e58593050a02544b045bf8d0a18e44f78259120216fc14288c5012a164c709444d874203a40bd89ef1736113446888a9118615ec34587b5161e111c05780ed139f28bc66e444d81d20e845cd817b13de09642268bbd139e16fc2628ce5117622b447083eb144212442478ceb902e39fc4714ce59e7e365445745bf918e15cc2df4bbd84b2072c3308285050202545b6c0071597077c6d9851b1c3e0b0c0d8444d93de1134480820293df021405a80ec889b15bc22688c7117613144f2c68b0f6a1edc587891f18aa10840578e14889b164c2b782710b7e13144f2844d101a229479c89ac889b27bc5b68085089a02bc5654b6d81da02bc05a8acb99ca0764547c90103f127be04a81c901da02bc79481f893cb024479680ed0ee702bc56b45bf84b222d434587b7123e285449e852d0366111440889fb1d7201e432e8284888b09640488e7f1e5a2792138c8c51e7e22aa0bdc89901d216fc78d883d111e05ec34181e71e92221436a87b50f8e2edc65f8031151e3804404417b911e1a3c41e80e9111605ec4048d4d1a96124c3e387cd0fa226a44d2878304e2) (ReplayFast.packedGroup 6 0x3c40ca8e630c72230a309c46d006227bc04a8007037207e21b6c54f15920e8c449846d0062155c478868b0f6a26a45df889e82bf0da412c87ed159215ec34587b7123e16fc1b681cb0cc2057a2dfc25908c61a1405e8e03145e357a1b6c57b0d161ed449a8b0f04b2225c22380af0b7e15ec34587b7142a247c1b645bf8c72197464f8ef511b90db60af81b31456226a1b4c2590fda03541b4836d0b7e072c3308e0f050a021429280310b2a3cf2292c52513b2259a2dfc68f0a9e0964564861304161e34236803113de20842df85569043236c40c89011b320244635827e8f1b22ac4068d99065e20a2309c54f04b21f344d2868b0ade15cc47888ab07f611b401883cb13de16fe1d18685017a273c70145578b2e279a1b6c0d50fda0da4347825908320e941b681cb0cc2383c1428091010a15ec34587b7127a082c40c80070a3628821b6c54f074a0e8434787ed01aa2b242bd868b0f6a1edc3df8b0f1352285449e87611772082c261836d1016062c0488557088e02bc76380e68aaf23145158d99036635dc4164509942a16fa1b6c463026d0da63478bbf0fb62694577432f838635da105c2f312c9057e63182848253005c00340d58662057c08080d502be082c159832f14520cb41308b2f06d20a9434183a3054602d405786430c723b4c1b68ac9109221340948557108211b40188f0f01e21ed43db87bd161e28543d38c550da61e340d9882107d2142427f83fb0d86184c42548218796165451588468f1b00c40fc45578af61a2c5f687b48253106406c812903f10da6196832f14522cbc7698ac903b2077c0f381e307460da415985568c2315d467c455790920cac420436992be11b40188d2f01e203bc028806707fa3a5c003432b9e3e15ec3698225933a1a2a06ac15f06620354080c2b310710356353832f02be28a41b4832d159210641b3822504c22cbc08081b301aa0a9415186430d0602d41d181290c22001c55c81bb034a155c164846d00620cac0c580f08c2306cc00681c5039a155c23683c90ade165c30845578566212440f8841108e290c2da878d1bfd04a600b80ab000e069409440d58202057c112832f14520cb45978ed306d22b240ec81e703c607c44af80d50aad04060af8225065e28a41968b2f1da60da45648821117607640ef81e703c6257c0808007004a155e07380f1015e11b41598556917728a413082a50546191405a80b903f2009401580071aba0142308c2b31092207c308884a8aaf21244208f1f0af61b4c2ab410184c202d415380e70c8e00ac03b810100a1208606a89a70545035603c868f1042020c15980d5100520860ef8079000e023c1598a6910051fe665483d30d462802112c15f04170acc3f2415f86620cb4112815f09ae1f9c432825b0cba0c2434d88ba82bf0894197832d159209640af820b1c2a0cb413c8901016a0a8c0f881e31c41082e3f487fd0daa0c2434d80d3002e0b2403488f882bf0964112820b043a0cbc196815f0ff234f4140865d10f51fe61968259065e2b243fc887b0cba0a147078abc8ff309641848ad7050a18e433082a7054a208446e81d903ce11b449f88e311621a2c4cd8dd68aaf111c5fa855682bf1fa43fe830902bd08961988855044a0cb43fc8aa1120208943fc8b2904fd1fe6112820b06d20cbc1968ac906ce1fe46268683039606cc530830710ea21dc71cca430b6a1e3454a4a6184f21a9c10e83270372072400380b5054629840f88e2192be039a626c259054e0a9405a81a311fd1fe61968259044a1a9c105821d065e2b241b387f9064e024414286390cc20a9c152882110ea07640f3846d127e16d443b8e6910d91fe61968259044a082c56483070ff22ca414286390cc20a9c1528821102a07640f3846d127e16d440b8e6910192ca61968ad7812a2af6042800703be287c4d3c0d903f11fe61968259044a1a3c1b48ac9092a1ab43e689a50ff20a1431c82a70d16208449fc56f01c2080a410cb7b0056065407847f98d1e125455e86ac884736cc00342258d1e082c1b48331065e0cb43f487e704b6089418387e1092a1ab43e689df084606cc0e587f70b6a2a5469487f888470da4347832f0fd2082c11283070fc2125435687cd13be1b3412d83310fce0cb42118079050a18e433082a50fee079c2da87f90e7315cc29346118b661842112c32f0fd2096c19887e7043a0da41b6832d02be06cc0e587f7148616d43e987cd0e72277c1128a95040a1fe416381e71b51057e12d828104fe18e431d82a7054a0b2c164806702be077c6548c4d07a60422105c32f065a082c49f8821165223dc43d831f104523de1848f1090430cc426b88651042382436a89a7039e23da49fc3310fce1f8c6f487fc8417082c197886b0d1e0da4182830710021254640420b86620cb43678367127e2ca426b8821194e070c1058ad6965309645508e15050209fc31c80951652001a70acaa1120134f65508259050209fc31c863b012a0a9416481ab000d2a8612c80b513ea18e4153493f865a0cbc19887e90fce1f8c12d8ca7038618e431d866104fe0a9c6d98aa10fee31346b1893f1a7a1f82551c1c11545312e625881a9c230adc3fe4e0984b63842571c015072d2af603c8abc95931b3c1b38ae283a30c140e8828092fb25f45644de38b8e18ba60ec4130186114a571c2b71bc5)) (q (ReplayFast.packedGroup 6 0x1c4c2d186ec8deb127c25386f49777241c5dd4ead86ba096404f8663081e2f9c21e843b1d5a3abc06189e102622c22757c09f0cc6310412c84a7013e04c44f080b508e93ab604f8663081e10f4258849f07aa19fc12c869d0cae168c25384b30876364c092845d09b21bb438983ff1d5a050454d4ead8cc62c2237ac6f70de212cc25886f50e25335e0ac80c8920b0c3400343bd945621d20d0c69d19ad049604f8d930cfe09643318c41191a0a14190812502723bc44828d4d039206e421c843d000e278418680c3034211d402f83bd070e080414d81e70906387c7548ec107a93aa634f848a9c3f1c4c2d2448389b2120c1e98e1e9d2f19fc12c8145164a0a9c1548be703e2019274ac5370cad3a260e585930405304e6098c189cff068c0d382a49ce306544a980e89cd319b42bd85548f3f0964152443f856e223c03c807d087e206a2f3c79f0bcd39962e2862e842b085451c4e6383ce34a4329856891eb099447a4e05837607ea62ec8931c0a22725e2cde9104520066f4880085d30ba45e2881e85d30bbc174880295932b2462e884c9cb301f46ab4b2b87fe2caa72bca171b590ece22c83b307412ce60da8b389c9b094c12a88509c4f056c1af4e21805e0f1a691c5c50b221892529ca530b9e348a70fc5230cad385e2e484b51495169e2d382450bfd27c618f89f09c2b09644104ddd81862a9a4e6c48513991a8635088a29bab0c1c4054dab8cc225826d0c67f1b6536662d38ca89b23170c3624a9b805e0192351c1dd03610b3e35182ce9347268c1788a9a95c70f845714a7994f215126bbc0251519342e1c48d0a9abb165c6ae4bbd8cba27d45078d7701222ef26bbc80711fe3822424c849073a21126b7c5970c59035644a866901a935760188a348a5f16d452181b50a5d354612c8e728d971a6c18486ca9a7b1a3c5b042cf8b420b3a4c9c4591326122a685c5c50a99342602c814499f306d45b94ceb83b235ea4dace9f1369328e12d830716b12dce2da8b7298d714647134c4d8e2e0e641ef823498970e342ca8a311b42325a624c69b1d11307e0f482a2983b025c757423f935208fa5fac71702892f8e01880251b7d2f1e331809f09660c8421c865505052e3e2bd857311552e3646580bd0ff92d46435869318912d2e72b889a96531a0c6d54b158612034e12d80d30cba0a041418a0f002e2c4e034800695df070c5c64ae18f6e2b5e48f807d084103ee06180fa8c2719a4309487790ee208a565cb150122097c5de4ac98cb2197442349ff93fe20e2418c589106121de2b785770afa21dc4188874957b079c341864b0c9e2c4c4bb4ab9825e1ed2551c527108d28962ba8a2485db0bc41764aa18cc633aa540c0751e4d29f63418eda938b1a0c4e24a7584c2398a4e1c6771385298633f8ee08f1f1a0c3c741bf8b1e06fa0e8c25b03a124fe34a893e94af0f641ed86c8852319dc1484a2984c6387a4e3c663138d288617c8d5090c3342c4304a018cb6328a176c2f305d9279e33888d2825f19c409749cf8cee2f1a4e2c5891db5270e2ba8e68934f07346ee47a38ae21e8a396c6850e591e3e131878e933b19fc77641bf88ca06fa308c6770c21105e3808384861b099420b41d18cc20742106c30d0419110e33b8442933711ac570498b805e3c72445c6771bad0c16182888a92cf197c4e2496585e62e3a4afc65b138524fe32d8a7491f3064c70b48f78d0a3072471c6611545238632c8d6e91b319fc54048c3862a399245dc3111cd91c5e1f08716916f29f436a48318a2e295a3b1c6590ec52086694889c865f070c41342ed86ce0b6c1768807065e268a40bc68516251e362e58eea8e1f206c0448c4a8c270adc06a45bf94a60e6a292c62d0c5e16e430244578b2e0dbc0f181fa882f02fc07b807686df165c6b2805086db077c0fd40d581aa0d86157885485830abc42b420b855e216a0afc02b01e1044e76c8a8c81ab3c6c3f680d515921b3c20c836704b2057c08985bf113a1a0c0f382a50552375405a836912ee178c125895f06c2014401588fd14a2180472c83d3082e137432b865d0e1e082c45888ab115e3b1434785af183e0dbc583420b88da2f8a102cb510f81044e12c8ac90d9e10641b383a5041619842df81cb1696383c1cf828505a601e404880851bee205c0038a6903be2b2c28d81b111c6384c5108205149e115c2b788e110ee1a2c6c886930f6a1f043db874d0eae247c16083730226107a105c3a504b22b24367841906ce16fc1cf820b113a1a0c0f382a50552375405a836912ee15a4125856f0b1a0d8434586011cb21edc1e9891f142a105c32b865d11ba239c2968527084206cc2d8807911ee09fa105c3a5159216fc1cf82590d1e082c34181e7055202d41b489770ad2178c2b78e290dad0da631e851f1a11082e34788d90b021a2c10587b7102e24f46cc832f1061082e24a896f0415057e12c87ed01aa2b2420c854f06d2057c1b686610b7e072c70783a3050a021430984570f1a21b434985248f1b11b40188595116d14962ab85248c2722c400381df13a5155e5df82c51831115e33083091c1227d44c5436d959209642df836d0d26115c32e8e0f0aae11b401889ef1202382443545578cba21b4184872a88af1a4c2a785bf0746096446e88b110f615cc23680310d1627bc2ab87b511ce24d422b81d90c26) (q (ReplayFast.packedGroup 6 0x16bc7ae454f8a9e3d525e5c54f1ae922762a78bca8687153c1a145a78a9e169a098c1311139068e0d1889c965b2cb444e4ef59dea2272694cd291139303e2a78c0e8767153c1d94c5d8a9e3172731ce631139294e529889c967b2cf444e4af195e22272292c54f0a4937666ec889c957b2af444e436986d22272594cb29113937de6fb889c906320c444e45c18b822272672c54f19c92b36566889c997f32fc44e4a5194a222723fac7f511391e3e3c7889c9d6f153c75b499f933e22720e9c1d3113921862a788608ea71d4c44e4ef79dee2272599c54f166523962a788e49dfb3bf444e41ed83da22720dfc1bf113929f653e889c91f723ec44e49c5938a22724bbc97711392c6e58d889c954b2a9444e4e478a9e391a5e1cbc3113915ae2b5889c928b251444e4d1d9a3a22725a3cb47113931a6634889c9943328444e4c239846227263bcc77113931d663a889c93b7276c44e4425884a2272574cae911390a26144889c948b291444e41e583ca22722b0c561113907860f0889c83d707ac44e439d873a22722f8c5f1113917ee2fd889c8beb17d444e45e98bd222722adc55b1139147e28f889c83cf079c44e467b8cf62272340c681113916362c6889c8b13162444e458f8b1e2272341c6831139161e2c3889c8b17162c44e494b8a9e252a2ffc54f0bfd07be2a781ee8adb15b444e45678ace22722b2c565113915a62b4889c8ac7158c44e45fd8a9e17f2478c54f11e117be2f7889c8abf157c44e46038a9e180a2aec55d1139148e2a785228a3b147444e45178a2e22721d1c54f074518162a786048b33153c2cc43a18a9e0e8247ec8fd113916162c2889c8d0f153c3434f5d891e333248bc65d122d3d6e2db86249eb3164c3174f578d221e127aac24b0c093d4e24a892c9ea332a46d44f4f806202f45f08a2312a529fe18c869b153e29fc4a9442d885a10cc0784f4b867e09841644e078632381a7a4c48f147909d603a868b0f6e24f450a891f091e16bc5b7852904ea1ac2516c1bb1459037e4a980df14453d0e2358f42986f0c6461b4111817a04425f0c46517c13d1e133833f1e462c32624c65b1891346618d8d189aeb0ffc02685970c5a35d45954f3f8456004c0eb4e37802e039a702c701125e19fc3ce89531c6e29826c3c3031b0d368e0128da29bfb077c7024bcb8e0e170c2c986270cb202d45118953125e0e0c3028bcb0d120f4447c8b2b010e29e267ac9490616082409182369683102c22f84389303196c4c04ac58df2292a4fcc25f13f1272634989c88f0b0b946fe43438f0a1c044ad879d070601440b68cf5158909be5a08b16823b096c36a8e09068609bc167811c9273258c33189391616261e4c3827e9e7b096c5b54f39892228da757c6cd1d5d241e4ae89069e67288c4a980e69e5f2d945214f2d8b6a149a58ec08516393ca65b389889e4f02d41328f1914c13c8e0ef8da89e3b0adc06a4cbb93ba32ea5e4c093179108fe3478c11047e1f1a788c5c706513c3e12e81b912b13c2648786b09ac312c41c38d609deb00c42c781fe965b145c59646338062117c34280bd0c652d4e2428b52802b00541f0839a9de301d46194eef839a008a694c58d0ea634a2776c413016e1152775c4931d2d26c61a589b09dd3198c1ca81d51b2a1eca4e5c63913953b9e1c2837d0326289a772c193070935ce6b98e489d5b36fc21d80011d5937fe72482f90fb224f46a54937911624dc6ff4c5f8006070462f4ee184be02344e34b8b8c722e2a76dcc4b0b2a2bec5094ebb9db62f6c75d4edb909a0b9c4014ed780ea19b44224bcf924e2f3a0d1c1a312ed3b2e29085a103613b2666a83d49d8f19cc38e4ec18dde090c2d54921892a1aa43e8807d12413ae63488946962316445884eaf8f02263252cc25d14b10c1e18388089d5b003c2144ea98816370a74bc5b305f61ac271ec3ff0c592b7e1818ade86170c2c4a482091c7936c66d887b29533096454c497992f2152a19ac2c30486084a15ecd7f19da1e1a11dc335057a08ec36b4e7f987a257a70fc3cf07a6176a706c69b0d8d382e6f588849bc70f3c1e985de9bbb124c6174d938b26378a5ddc0010022033447c453d84b2377229bc6631b3e313a241c5b50a5110a670580ec82630794774412d9e320142092c09f0cc604c40928d4d0879049633f8259013e198c1428131024a070429b89bd081e3832092c09f04b2198c1428283064219fc0988d931d2e0e1c21489bd191a04946a6830d087214f4028845d077e119c1db820103ce120c032812d13c23aa414d83d51d82387a214c3870cfe096404f8663050a001473f81a317760d745f382a9081610a45cc80c89d2f027c12c8663050a006c141830702621c5c1cc83cf07ae049474b4e0d887a3b2477386569347268c447882505ca21a2098c131013e3532686c68b121e168a098c4b1093e19fc12c81311d920f5237ac6630343096470641318cc6096433f849f096204c40d083d48263198c04f82590dea04c414245a38d5a1ac43488d0c8263198c04f843b1d5e04c4258849f094e12cc33f8d9304b22eec222801b120a001c1ea89e1191a1a7406180510cae0e8c241898b0b451bd6331809f04b219fc24f84b1085a0f5434e86570a420a144808eaf0262129c33f8d9304b2027c331830d13c23ab406184830de93abe12c8b588b47) (ReplayFast.packedGroup 6 0xadc3f6471b8d2237722d1cd65129a080a111c5a304450d0e1738c2e8447088c1a1873e844721541a583430445168e1a588548447088c42a866b04b22a5c5b580af11e22f421a1c48f05a60c4418982fd0686168c60c8c130f6e1a4438d88228b4719ac431881910f2096433f879f03be321c34887fb185e29844d8856f0ae63f3a1a1c2fd06260c44169822308821c041a183831d1205b402f85a304b219fc54b8c8d1c0a35a466b45a385fa0b4c3538cb10ed50d0e247866b0b4634343e687d10ade15cc3668783102a2fbc1a187f68ed7399c330848f157e270403c84c31f3a36340f7473f8e020df238dc93d142a123c77585b31eae1ac449682d300f209fc65c81b3039206e46c08007102a32ac43a422390aa047e08f88ff0cfe1e7c0ef8259152e19ac1118cc50cc22a6403c80670b4a2e34473870f000e05c42488d830d16233c45845a5891e24c2111c11f11fe19ac11186fd0d161edc48f8c67114110fe35881b31ca1088e12c8c8d1f5616941c1837d1b0a130c0b682d3062a0bf4686881b09223d3208fc8ff04b2323454b866b0e02351c4978fab1b0a0b4c18a82fd02da1cfc028805f1d123b8c29e8d0d171a240446e8835103610fc1b7849111622fbc3b7876b0e36249c08f8dad044628aa686c48f1a193b8e40888cb092a343247fc259191a15bc2bd85770ae623fc45388c51192072c380892f0e7e0dba47fc67f0f3e077c12c8c8d1dc614f47e7892f00be23fc1014fcf91b63bbc0034fcd87fa06642894fcb8b12072c0f381fa9f93072c6c547738ee61a2a7e3c479090210d27e2c3f50946142a7e1c40114dd113e1ce844e9f83143c031850a9f7f12a43644e7b839239ea7dec3fb0c5d3eee18a8b6b19721624461825f134e001a7dcc4cd0dd93ede56e8f8b894a1b1a78fc0510be218b2430c46d032e1452195c67106551d263388f1e8a5f0bdc297423b8d2608ea01fc367007d19e633c88608ce719cc3a44c4b88d6312a5e4c18917912ce62d88b389d77165c5d44ea788ca3e2a4e4c6751391348e1f88d229c2f1be470b42ed8d4e0bb256ec46715b936363808d8c9ce301347384c1d85763aea545c593151522662358c1c8e1b129475340e98e0e03a226fc4df0e1911be26f846e88ef137c23b447189be11c20cec4df0339067e26f819e897b137c25e44b989be12e225bc4df096d11d626f84748e23137c388471389be1c4a202c4df0809102626f84088807137c20144db89be136a26cc4df09b112ee26f84ba8a27144c44c450d8a1a2262287c50f1131142e28588988a2b145444c4195832a22620ccc199113105fe0bf88988307060c44c4185830a2262264c4c91131126e24d88988933126444c45018a02226224bc497113113ee27d8898832f065c44c44f389e6226222dc45b1131141e283889888c7118c44c446188c22262236c46d113113f627e889889e313c444c44ff89fe226227bc4f711311416282889887ef0fdc44c44018802226227ac4f51131140e281889887fb0ff444c43fb87f62262277c4ef113113ae2758898899f133c44c44d189a22262265c4cb11311336266889889db13b444c43f587ea2262251c4a3113112ae2558898895312a444c46ff8dfe2262253c4a71131062e0c58898831f063c44c44ad895a2262274c4e9113113e627c889888d311a444c44a5894a2262382c70511311bee37d88988e071c0c44c419183222262233c46711312bce2f48af281d31be438280e89f6b0c0c3838ee69f671a041ce85689f6301e45d040e980ea03a408a4faf85fe3b9a501c38d08d6280a7d6c66304b20c441414cff8c7233fa20bc701082d03764a981e301ba288a433c86711f93eae188837c8a6f0c4429b4ce18d020e746704fa9849207ba7d3c5971acd3e9659382349ceb099473a4fa38d0637d27d0c1b903c23e7e2c681fa9f3b09740dc82849f370c4c5ac4f998c622d3a77ac1e11de91e163488785121e24227cbc5951645057e0c9815e882f105c1be819314dd3e5622f8aa08ff31fe47a54b8384b2288c47c89530d122e0c0734cf985ee15cc67c4db98b1e00c447d45798af236e27c9c1e715621a246944d2587ba0f641e64c4b871a197c6258f43037607341d180070816021c21d4c979a4a01424b3c65f071a325c4b3843c9f23145c32b4f8f85c224426e4c4951b913e3621882849f170e747764b478b862d1a7c4c5ef0dd9081612782050d15291622e8a449f0f1a5c28e85e90b553e166508f8383262dd25f5c9bd17d53a8e7ae8ea29f0316343838f7f8b723df62f486269ef700ac0774f7986f61aec1c14f778d122dea76dc46b1db53dd64a980ee98c3173c0dd8c60973b1c1c5ce46338c660e846a04f73861e260261fc607187e17bc77b40c7818e3dc60b2815907010b2e51382ca9edf1a4c2ab4d3f870a34fc1be4f6d86063b9a433c8671a513dae1a58e049bdb19646f64c7581720a8a5f2c1e71de90b7e16f827683d707ac63a8be505493da604c8b408d470be46a5426784ce083c35145d9843a17627b3c40b0d02195a7b2c2b50ff53d8e54680bd1ab53d8603a866f109609644314f5f83c2159a263c4c7029e1392227c45d089d32b61848e0c96771a1459d80bd08c632b2710c59707fe38827aec57b025d3d5618a83849b1b17cc1a686f29aeb125404082f91b1a18d45b4457f8afe)))) (q (q (ReplayFast.packedGroup 6 0x2d0417e83150fb2237443d869304ae366c3ef87db0e9e269415f868b178203cc2b788b1182f01dc018846b01663efa3ecc2d317721f6449e8d4b15a2305c2da881496db00143f8888316da2e6c6638dc510560b4c6b988b89ff719bc15782b108823fdc711c7dd0ef2388a7fccd4b101d3fde6cd8e491fe63fd47fb87f1198e220a7fbc0990142001c46187ea9feb1b54434890114a93fce44789010ea221ea7f8c70719b93fbe220866f1cb5015e02b84e29fdb1c2c0cb83829fd71c24751cea306f93f9e7f38fe98e160df27f3c70b1d453e8e38586269d7f079c7d14b3d8b1206645c0818507f601442f881e50ace2cf41cf405d84be3afa02cc05d00b20f1a7f2c9f5115a2c2c0034fe381d21c427f0c581185d18a62b086289f7f3ef47df4fdf806222ca7eec33f161a3a0c6d44fdb8b2a28c27ecc6630002001404689b5087a119c1cc4bf98d0a1a245fc8de48a0b1c2c2824fd7966615ec6ee4fd58b6a1ac27e9c3151f9d1eb61fd87ac9fa3072c6354fcf8cc6258c50789879202261a7e4c70b191d18263da87b70f7e2c3c49a8a150ec2110c223888b0aa236b402a83a702a608f430485e697c3165c1fd83cc8a532f8405e8e71143510fe21f85289f7f03c473880509f7b079410049318cba24c268ec58d03ce34727cfc25d05093e2604280b517050c3605a80831e320c340284dc58cc23f22528c65b094a1b0a312c9c5016a29422a1ca0d0cc227d46e243d78a860f5c3124f158af63c5205fc349017e0a8a7c2c4cb155d3dde0c284cf0a253d6e2cb87ac966b2cd41ea4f4d85ca244278fc50f07b2144a78ac4c3099a05d47a644778d0a126423c841117aa116405e84769df312a43614aab898a1d223d0caab0f422f32771c27904053a8e3448e9b83320e12728c1c31c7f079c7cf4e05847208cc02d8a5c96db0c444568b6c8baf0f3c1e985d69bdf2e5c1c24d9188c2142a6c2c63b050d351e0c2819900a127c65aa89f099bb01fc62d4cc7917e275458fc3151735274e28b81cb0cc216244e98b1e995719b45e04c8d87f60f2a633c66118cd31e6200851298cf0c5403f8d908a0b10042828c9c98c3165c7de4c2585fe0e141be8199144d2536341894c97e3126425483d496ff0264331844501e23be45bf4bed890a136a5c0c70b0332061478f4b5f881a125c4794b49871a3a645738a1296830c4c5844b318bd23d6a557c67b1f112a46261844f8d02102c2274a55862a09fa3c5c78b0d89199e3338aaf180e133437f8c789427128c502c49707a9233e5a0896b08511dee26583d489130ab44c2885280ff01fc244887e8e7b0134302862a89132d542448f1c8d672d443da438987ea145203fcb3114f601fc5c0864b0cb21acc1c48dee8d671acc3bd873d107d1dee5c0864b0b262d7c690473d86360b4c46781b309122d5434d873d0ef60ab442b477b8ef626c62c1889e8ef73934334868b055a1f044028a908e7b2d5433488cf039a06ec003831b05a606cc244869b0ef622bc45e88791032095404082770e7a1edc3ba89859bee079c59f839e8ef72d5434a86970d1a190c327877b065a0d1c3008557129b079c4cf477b8cd2208447a82a70aee02bc05a868b056a1ed45f687f280ff2cc446781cd0376001c5c08b3509122d54325807f10861dec69083e107ae0ad41568a130fe11dee2c485950b2607cc49688a5117a2cfc78a407f96aa19a403f877b0ade16242ca85930d1629543da477b97022cd45aa86690c9634841ee83890d922104383884b0767160c4c2407f97022d54334864f0c9601fc15a868b055a15bc69083e107ba0e241eb86c9140a03a42c1857b0ff63e14431407f97022cd45aa88cf039a06ec00384890d1a190c326864f0c961ed44d489ed00f201fc04083b31a420f841ee838907ae25344d88de70ef61f821d9c5890b2a164c5a483b3055a218a1d9cc25055a130c66e87e7016e0eca5a4c58903e60aa415280b5065a155c3fd4b358e123efa598c1cb119d2afe03c8f0492630c5462748cf919e24c441f4a5590823d74425498587d6261434549318d321a5c49883d4929b01e41568bfd100a0c6c59a4931929e253432c864b1692173c2a583d7056a0ab41c48a0516aa26c452a8b2d0ff624c460c4a1393622162502c8570fde26c67c189798c86193c7bb4805900a020442c494d89122d5478e864b14aa2d5433486990d2e19641ea888d0b9e2cc42a28b2d110215bc75149319eba1ed2496c843124f0ab442c48cf8c9e1964467828491ff0ccc2ab48cf8c9e196414083150d66192c53d85cf0a9600641ee826d09122d5434d868d0c861a9c78e886914aa2cb44468557065a0ccc4298db317e238fa3d9cf1d10fd1dae6fc87e489131a5c34c8afd0c9612243b540a3821e028a244c6970d322bf4325865912f207340dd81f30396122450288ce89131a5c49286970d322bf4321864d0c9e196421e8489000e1f9403382a91bbd122615a86970d322bf43258b810f6607340dd81f30912043c34b869915fa190c326864f0cb209b4502843d119e028c03382ad05521f9a467c6970d322bf4326865913c610f2244c6590d2e1a6457e864d124a10f4325848914f6173c63087b3002e001c04382b50fc11dae4e88d208913196434b869915fa1934492843d0c96331c045809d142512062408e9a890f121c24486568e7f) (ReplayFast.packedGroup 6 0x36e444f86a502a20aa4459883707ef1a2c50b8b1685531a2c3da89a90dae3e643498d3482a3237c43a868b0d261ee2098c1e7052e205c410834b0d4a1a0c15480b5065a04c40c9804d11f615bc31281b310ce3afc6dc89bd000e005c00981c50f9603c41f481510bc618041e883d308062c9423484f7028a227c34587b50f7a26a43d3860f07ee237c38c887487ef1a941fb85b10dae1a4c41143f7903a213c45988c1106e09be040826e82a3064c078862510ce079c3418db9157a25dc31e851d07ee176c201850309ee1b0c35288fb0ade189475f8db9019e05443f188dd10ea22ac3c2882e8fc71f8c2d78b4e8fc723ac5c6884d10f630d45d843f78ca218f41ec83f7087a11ba14bc131032609941318297017a1ffa14bc26304ca04c40c987e3052e1ffe09480e68fc7099413189bd0262064c31288671b723bf43ce837b1e7e2dd43ff80db0a0611bc20183d90f5d04c60d9868319421a2432982591dfa02e405e805102621f8a3c4c84711ba21d441787891f1d1ffe09480f082a3219c6dc81508fc73bf405e88fb0ade18944338db902a21a943acc68b0f6e28545a5450983f203740f6c02b1939054645787e10fc61a2c3da868303ce3afc43c81ed10423284154834b005602d447481f90d2624040a8884a83db22bc3f087e30d161edc48f81ed073e37dc46d81e704ca098c00380250a1207e20f6c1e7102e02f459f875904b2098c51181ed117a212c0038f631e42118c59b88188fc719ac3368f6103ce205c4644759902e02f40f687588fc33b142bd87dd9bee18944a689c503a620841cf802b049631c23bcc59512cd1da632f81cd072a36c23b2c1950306014239bc49510311c7615b841901aa2d52386c65b1f151b4637686f117ce2a4c1258e268ce7147c0f08fb28c1b1374288460b88ce172e1fd851489c70f3c1fa8b570a2111263f282e10ff90cee34d870d0673196c363433188d212944b5430788da1ffa147c15f144d04662c681e503f503ce15680d3907e046406980f306720c1a079c4930d1e13146e68d7d0eca1df45ae40d38232034c079833306620cb4262888f10f60bf41838491051e31541bd8b0f02da309a19cc0f3066621ac169811901a603cc19884c50cde0bf44478d4b0f8e0a3c38e43079f9e225208cc80b01e60ccc19881790232198c4b18227920231ca08cc44901e60c1c11386d106660cc40bc832d06f6062406980f306720cec19884c505621fc43fe8dcd1afa0462224c0f3066221fa183c0f3098a19bc3ee8779051e1122113c0f306660cc40bc80d3065a13143378dd1111e206c74182b10ff905e60bc82fd060d05e64dc88688233123c3b2877d16de015c272811902f1045e0508cba81a719bc71d80d303660ac407983330662070c32e876904fe38241408b850fd1034e15880f306660cc419684c50cde0ab4147898f0e6e1d943be81c30ed2045c06985ca822f1da408b80d310d221e408dc70706f9045e339849109ca138c20f811b0c1a182c03c8117044e1b5443b47d9839a3e5a02bc05709c9151628b85448ea31fa44348879100e1c1c68c45e18fca1f6441e45cb907621bc3f487690132258c7fa427d8e0e319a079c27d088203cc1d182b1055a0abc33785e10d1e1a4c3a8868b0f6a26a43f085cb10991f86349868f13aa3fdc5b689630ed21f7c447476986120c5443447518af615cc3f08ac90ae61d44478888911ba1fdc7da88748ea3072c3b48e090ea2223a3b4c56f0ed21fa401881cb04051f8642187e510823d0c423427d855a1f843f1884d0d1e09f23f1c0f3098a19bc3f1868b0f6a2c3c22147e38fc203cc15882ad055e15cc13e868f111e2b243ef47e18b9619bc15782b110fe11047f787651c460c546cd8f0b0ce5172e07982b1055a0abc3f2883d0b961ed44d48d9b15aa20ec3eccfb51095172e337828b0d1630642b7857b0ae6212c62b884103ff3aec3838627006229b47d440f3855a20fc13e868f114209f4349868d03fe03cc33782af056221fc18a8fbb0ce612442e58ec50d161edc48f841f102621aa2e5c3150cba1c1c1be8aff0d8a172c08e886a84fb2a0c3ee877919c507fe33784411cb619bc15782b103fe21fc22087d904fa1f7e34786930ffa21ec7f982fd13e91f663b282af056203cc0ff887f062a178434986730922107c03c828304be3fd2339cbbd0fc222dc3f445e18cde27a213ece23150507fe07982af0cba07fc13e888e83ff07fc2f087b483ff197407982b103fe1ff413ec68f091e35f446841ff8cba0ab436781ff19c625ec3ed8e491c962ec456441ff8062131433789db1d763e9c4a981d904fa039c0578c550ce625f414940f381e607fc331889483ff03cc15882ad055e1314337828b10861f9441e865b0cbe21344238bb90fb626945e08bb11082212c0ff89db010e254c3a740f381e6070a0ffc4410b1e00c42358429012e001c0f0851f151207fc75d8edb103e06cc4258847176216c42be87b51f3233023a7c03108d603c20e1c2ad107d03ce7fd825f05620abc5b68963011a0b4c14281cb038603cc3f587f70fc60c546b987fc81e7097c04682850386072c4b182d3081e19bc15786cf0fb222244128d73111e0c24434869304ae366c3ef87db0e9e269415f868b178203cc2b78c1711011f6612f808d050a072c4b182d3081e19bc15684c50d9e)) (q (ReplayFast.packedGroup 6 0x57c57580ea803b00d40a88131019e07ec40b80dd03f200740188025005629843448b7b11ca0a8c3228639016a02e406c828500a20eac4518417114e21140038267036221c4103882d19f223142c987851191105e0988151102e07ec2b781f9006200940158a610d122dec32282a3016a03741bd80d90c720a1405c8051019e00d400e83ab1146191c4728417000e210413381b110da081c4148cf913b21c547ab44178d1e1a9c169813115561a2c617870b0f6a12340818f5d087222f21d5c8e50ade0d9c20b88b311d61c2461e868b07d60eac3df44178c720a14057864706f623942b783a9171a211418d87070e123de4672868b08721edc78688b487530ea445887070e1222bc2628c191d8e1ed21d4c8e5006e1a2c55587b50e16189201bcaab0e1100d606f81310cd600d401b87030e1611b4234870906f61a2401581f90406077c14d856f01ce01e434587b50f6e189448f8b79025e229445e8f5d118104be6ab881d025e206208fc8c9119a2f344384037823e04c401b83a1006a037c0a8837b0d120d241a5802b09be07e410181df05360a742cc80e700fe19641d4800700da195c29985351552021c237847716750ea600c80110f96100c1ed83d91551047e01b80350262037c0a8837b082e1c1c3448349005607e410181df05360a742c9862301ce2dd400889e3023e088e7c48006823f0e842378665000e01b41f68b3b07a6148c24040379f4e11ac7a78031006a04c433580df06ce033c1bd8d6703f20cb4344834b067e0a6c2b7859503b2077c47c84df12621a2c3da87b7126a26a448f803701520ea456a8be9021e1d42054cc3911822de428f4037919210c44664035826219ac06f815105160b4c1bb8e73006e00c4235846d1ace0f047d3859503f215bc0ec81df0a72298454b867f0dfa2dd405780b501b61a2c3db893d006a1ae4054811f119223144658275108900d601a8006815319ac34587b7127a247c3da8935161e1ae462a85790986088c14288dd11ce18ec0548d6a8d7322f445c880f117e16bc24986b08af315e440d8803103209d440a457989222cdc4258847109a16bc35845398cd60d9c26f831506361a2c3da87b7123e0ea461c88c10a3f2cdc40e44319af623121d4c9e7117a206459b884a806f05441bb8e73026200dc20c846f0e063fb43848103115e22cc195c57715723062081ce7305a604c433587e10d161ed43db8625127a228c5688c11092a040c46485b31b8d040e58781310cd63d742238819015e288c1538a1f1e42191c1868006806f05441bb8e7305a604c433580df019e0cac08180b5017203840fc820303b2078c0ef856f0f721664028892f0e0e188c5ba80070d1600d401b87b50f6e24d449e8539075210c445588b3148620a2218c88b1556237a1d4ce311199040e195815106ee39cc0988431020611bc14ccfed0e120a62081c377143e33242348377054607640a882a70c8e18e454b8a1f144604c433580df1706039c47c801d004a001c081870711e21a2c3da87bf126a1d841d4821b915e22ac6bd88b2820701443d8830d0652040c21e8399189a0f4410d4103861a01440818b9507a23e92218c37702a20a9c3238639143e288c1958e7302621ae414c8fed0c3a11bc101802500560394028895d073210f40038103861a01dc08184bc86570ddc0a88131065607ec6fe82031b46078c01580e101ca01445bd8b830c8e384c6fd86b9000e241414c87b11e210cae0a883771ce6037c09885930a3e0cac15382a3053225d40fa870901ce10c4237432b8a3e164c0a883771ce6037c09880af016a02e407080db03f228b40ec81e305420cac234865f0af210b42a587191ef2192c28c84df0bfe1bda38cc47909b115e63b480068a732e3473488b08a3f164c0a883771ce604c435c85390a660a6405780b901c2036c0fc81d903c60a84607832b08d2137c28f864d120d147e32b86f7081a1362195c8a5117a15e445a42999ce62a5c15184df03b211a446088bf114a22f445a868f0656155a0a8c1310ca61904324864f04ca09841318d7703f2080c06e81d903c60a6414a856f07060dec07780e705a63a4c0a885950b26152c2d68c0f0d72147c3de866b0d161edc49e86ab0d2234c4437451f8d7216b4169851f08c61c0c47280790d161ed43db893d0c4a2b447a98b791039189647388eb1eba22c228fc6b900f2137c37b84c30cd61a2c2d287bf11ce22c45bc878307d63c9440d415182621ee4098825904c2098c38c8b3300f215bc128868b0f6a1f043db893512e6247c0a885a50a3e1c1c312451f85a604c42cc84df06320c6c28f8753109635ec4234753826209dc0d18d7b036a20ca0d1c1a31029054612c813104c2098c1698719166615bc34587b7127a01e413282510ea61ef418c87070b32147c23588bd1086054445c47bd9a6222fa3dccfed08da16623a9cb79000e025c7fc88c08e3315bc09887010e061bf42cc8f4f08d63adc34587b7123e24f4352886f16f2203c5c888be8d4b01e42d2862596f2213459b881a8a3f23a4427887d11be20dc14bc2dd1251068e59b846c82a304c42f28d6b0f2a28546bf88268263079c09881f9004a00ac5468ca0826304c401581f70ea63282098c1311f122402098c8fb0ade18940d981e70d060a5c4108817065a0d2c09881b70a3e068c2f188671d7e) (q (ReplayFast.packedGroup 6 0x2304098866b003a06cc19f886f04aa086c349873a8533118c0a8416f803a076454b81b302620a2c739838306f622d4169816f07560a620b7c8c100f219ac1b380d9098a22f438388bf1bfe352c2498a210fa608fc0b9816f12e6086c19e42bd802a06943988953003a04c40e6801b002e004c7998207017202f402883a304021f2c14d879d0a0611bc710851e834b29b43988953003a06cc098863309c606944de82bd0392073400b8013038a3ccc28480af0172014410087cb03b20a6c15083e90f3a0dec16983a91ed6100c1e783d107b213642ff86f70c7635121d4c3a9114e211446688c5105a15ec5b987a311961c1c46443a984ce210441488ab116633e42b983a887730d2463a42bd89c6001a154c1d904cd069609886330746138c7a24015826200742b784311e9e165c2ca83a30a3e00542358d43034a0f141f483b9057a108c003815f012601e4138801d036604c40db842d065a0cfc28685230a661a942d882a9106d1a96098866b003a06cc42588791032188e34585799216086a154c66b0bca0aa2299c8df11b63dbc43a4523952a237c46d87a110e914363358a15149110b60c9879d06f636cc26f86bb1715108e3448409000e0f645c58db2877304c47a783a308d60f146a1819707fa1a241c184fd1716108a15ec34b0cfe108a0d2cd4308d616542cb8f4f003a07cc2b789bd151a0ee41c381a5036e0af4216834b1b4110b66a18f4f026219ac00e81b3085a064c4a989790d12288c12685e30bfa0f4c657850d11be231443a86931c52324a286c66b193628aa216c46b04e204c4335801d03661d3c03c8093008e3e0c344838306f6137c18183bd0d150a5e12a8296877b1f043db8973142a28ac1de88470436205215ec131032e1424697842d0126145428680470e0613747c183d30d1201442fe824c802b04c400e84311e9e165c2ca851f03e622d445e88b90a46065c1d5846d057a02e454683b9002a0e6c7c183cf07ba298426e850c8a4700740d9813117621ed43db89a9142a2a546c085b1117e20ac53f81b7063221bc0038d17016a23046f582a2857b04c400e84311e9e165c2ca851f0746065c1d5846d016a0f14480800707fa069c0db8a61057a230228fc3a30392006c00b81c50a3e22d445e88b9108620ac6bf8a150f6e2ec228fc46b113214240af83c507b2102215ec8bd1172210c15e882a886300740f981311126147c2918431039a005c00985991e663dac05e88c1116a2aac0cb8fed01e21a242828b7488630074480884303e604c400381a7036e06ec40b882b1172166445a8f6b11822aac67c81971fda1c2c45f868919a610042188f828a4704c413280b5167e288c1518a97116a254c196833f118203bc4378aab0d2605442ab88bc8a3f138c28f85330a46001a29ac67f06963dac3c9838309b2065a291c131003a06ec29185988a67147c09883a11a82224c44b84e30a6611a42848093000e065c00e8131036e06ec2cc8fed0e161a2420082ab85561452299caab0261147e449801d002e1424098801d039a166428f85239ed6228a28fc131003a07341d08d410ade19ac0d98aab0d1634e44624509832e11a407844e3816a021c79942df94463dd210dc25505bd07b62238dcb0aea14b20a8c689003a288c4a980dd01ce005c7f3870b0a0a2dd4115813b0861037600e81f100561a2415140358aee07b200ec131006a037410d81df02a2007407382030ade11de5998079199239843454431808e105e1f284e283db1794112401d81ba00740f643ab806211b407742c58d160b145f441518436078c00e815084370074284415181720a6c3ce805081b315dc33b868b0f6a1edc48f89e71abe2de4460851f109d00d600e815114c20d2c3ce401d8262054401a801d03c6254c20b83a3040e077c10d80d90756233220bc0bd1ef62fe21d5c1310cd601e43808a970e061bf439688c9016a232c2bb80070b4a025c45a40d9843604c43358035003a078c103807912a6077c0a883ab086202d406c82030ade105c00388b3012e1c0c37e88a50b4a22c220bc035003a078c103815112a6086c1d5843101b202e4101856f05360dec1698051054202d40988441074619ac0ef81d91e623e9c20b87030dfa332434587b7127a247c0038095011e1a9435c441788820e8c0038097082d10c654b8fdf01dd0eae10d81310cd600d400e81e3040e254c0ef81d902a20e942bd8267015e2a5c0778d5b005607d4003868916f6021c709868b0c12237a133c66b1b6e39a210dc035003a078c103821b01b2080c2b781310756099a20bc019082d0eae057866b17a1086e36781310cd600d400e81e3040e254c0ef81d902a203bc6ad8031005607d43448b7b0756001c7c48087010621044528e13101a22ac2b9868b0f6a1edc49a891f04362cdc7f643ab803a078c4a9803501de00ac344837b0062099c36781310cd6081c0ef81510af600dc555868b0e161ed40818f5d199222f2133c6cf04ce00d400e81e3040e254c0ef81d902a204c41d580ef1a5e02d405e829b00a20e8c453800706f6359c4c58097003215bc20bc3c50a720ff21d5c03100562fe44534267806a00740f1895302a2099c077802b17f2225a133c1310af619ac01a801d03c6081c4a981df03b202d405c80bd01b20144003820300221f2c34586230f6a234c464420792a6) (ReplayFast.packedGroup 6 0x300a00ec56f0af615cc4558dfd003a368c003401d8af615cc45580151102371473e40158262007400a8031006a06ec5c780598262005406e80af017a007401a81bb01b500d600e801501ba02d40068006802b007401a8015017a1a1459f8f33145e04a200ac01d00b20b7c05a80df0252037c02c82df016a00745eb8014815327ac59b401580b203c40c480df002a02a416f80b5015e00d4100856f026219ac00e81b3023e3aec7b580070392071406c8845119a2044416808105ea05bc3458fb50779047e02c815f12f203c40c4816d040e007416f80b501be26f400a80a902620e8c01a83b9040215bc3358599078a0fa420483cf07a2001c08481c5023e14d437e868b0f7e1e0c2738491091e206a08fc3470cd617f4345824d0f7e08643c182610596139c169830309220ea206fc01d0376016416f80af006a08042b7813101b719ac0d9868b0f6a1edc5878a15088e14b446240d981b22aac09a40d9908222cc4068e8f19a22cda054c059002a00d4100819701e201e42b781310cd63c1202cc035040215bc00a81310cd6007406c805904ca02d473a8a231e660a8c54b86450c72190c03c8083067e036c30180a908da16640e3853b042616ac06f868b0f6a1edc312891f025d037e38484228153036c01a80d900b202d4151833f065a3ccc04180790772288c0288265152e3e2400080df040215bc00a8419026219ac00e836708de16541e0868b0d4a075c5ba87b50f6e08ac4d4891f070a047c26f8ad50151036e06c805904ca02d454b80350546005420c8ebb08de054206cc0df006a0ee41008015083200740988003034e06dc0dd81b90352036475d8f6b08de1ee428281510e163f9c344829f16ea105c0238d1902821994288848109b9036600e81b9037606dc06f8035040215bc00a81310cd606cc2cc846d01b20cb41a5833f0a66143434587b51352047c06d8be915aa21e206dcb77109d036633582a31b660e0c1bd80af0cfe137c345830306361ed43db8b0f142a036c06c8e8f034a213a06cc84510e22044462882d01020a5a02cc0df006a08042b78015083204c4335801d0366016400381cd002e071479980af01b21a243dc838306f611bc16985970d161ed43db8b0f123e285449e80db03da0c6c0d281a31d1e35fc41641ed84da19ac26f867f1bea34343c48d7f1069069637e830306362074040841c81b720cc46488db09063a3c61d88e681b3073408183c108de10042cc4059800e00d4098866b003a06cc0e481cd002e071442288471e66207c05781ed108208042cb81a5109500d600a8419003a06cc09881e303be00d405a80b9017a0a6c4de80510746036c06c8059000e07240e681c51096211c40f81a5983216c472940db803a078c01a81df016a04a41034059803a078c4a9803505360e0c09880bd074602e402881df016a26f415080150832036402c80db0e061c240d240db883200740ef89bd03c6014409883a301b2254c1bd838303b2036c00381cd11e214e206dc26d003a078c4a9838306f6077c09886fd01b6136408482150e660ca210aca9f1472366439440db87a61a7c00385ff0dee07144e682150651016600a8419003a00d405e829b03be02d44de81e30172014409883a301b2036c4a9837b07060a840f98d8f06360694381846f078e01641f9829907a61a7c2ff86f716a61c640a24299821a12dc0a241a58706007426f8503000e040e00987ca81b30a647f6403583c6254c0ef80151e6603bc03c8103034a0e1406c8b7900690a66710846e806b0cfc19681d90262088c01a8707057900d609881d9065a0cfc111803505320b8c47340358cd600d2171cbdb0d1e1eec2ab873685330d2c19f822305320b8c5ed848f0f750b8e00e81b3103621ec10d84911245088e1a588a281b3007400b81df16f20364111833f06960cb4098866b109e20ec42386930ae6155c345884b0f6e0a64383893d183a3d2442640d983be2de419f834b065a076400e81310396071c427883b1006207c34982e30aae212c14c870701b221344228fd71e9e21020d2c103067e0d2c344832d003a3ccc0ef813106ee09e40d2884f10761a4c2ab884b179621042bd847688472fc436141a582060ddc19f81e312a63ccc03c81df002a04c4335801d036606945bc8423038e30ac46e881b10f615cc31144239e66007413c80150832077c0818b7917e60cfc1a5832d002e01e40f981d9026206cc5088329113a0af420ec8e9103a21f42bc8c18857b19ac15e803510f10af63498557113d069600e8279067e078c4a981df0d4e00fc5bc832882073ccc0d28a970205069600e801703be260a081c01d1e66078c4a9837b04f20b4c1c181df03b200540988e73057a069442280d907563fb438481031081036642784191b9a0364426870710950af673981e312a60dec169838303be076420c8131057a2de440883a901b21c1c40c43a9902220746e6881a857b00740f1895307060dec00b81df07563fb43848103000e020c40641a59ce6007479981e312a60dec169838300f2005409881a507563fb43848103116229a445941a585a606cc24881a509be0c0c20e876f123e25cc3db821b183221e20d2c707114605be24887bb119613145404015802a1cc44a98a6d034a0af40038f8904ca02d44218f3301de2a5c03c8083101e0ea40b782a28753)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c9c2d68c59126e26dc0ec8399052b000c5f5414b8cb60a645638c590d85045e049865b09660a540c5846906622d4c5fa8d0681fb01fc4c084b313ba1d8c04f81170a52052c57e853f01fa26544ac4475887a11d421b43f387e6141a29ac65b09661c1c567453383ca07e2298c7bf0ec23172294c4b313ba3ad2292c65b09660f7c1f3895d086e2f2423a4523836a14aa283c09f087a1ebc207890112b10cee7278705130212cc04f833b0bb60f542068cb704fd0cee1ef83e7086e141c0a642df821e1c240c882df0676193434b869907aa12cc364865b14ae25741f3851101162d4c0a44475881611d223bc65b08ed147e32e8a550506097c48045098c9614743628e430bb5140e0f28ba889cf095c1998693057e30844e444e38cba0c5450444b7836614c2241c493146d12065ea8b8688ef1c247db446f8cc60e3c050843a82c712140b184d888a7165c313443188462742216c40b08b610e2211c46716bd107604c874e841f00c41074417877a2352204c7090d910fce04f86631e1e09fc5a089bc878b10f44ae8e87050d0f0628b85490a9616142ee43bd8c8232f21dcc0e919b90ea67cc8b0686a7096c1434325862a197462042a180fe0a82186c639050504c6236804d02610bb61328c4f04fe18e46d742eb9e9609844a482411fb90ba60f3858f1b4d0b8e3858c6085bf1c2438642dd8e0236346a3851085b703a445442d983b2154c0f341db8aa2155411e81da85af196c1988469094a1bec386832501262e2414a818b0caa2d4c0788d0914c10b56205840f0c8e198c12c8901050a026479442bd8b1e19ca155c51b1fb50a8632c8f90853705a438c4299893a1a642068a00852b062c23484a70a1d08563838524841f165410142078e16351c1c141ed8d120ddc5e541b787fe2a6a0d4c6550c8e103c2058cd7054d069e6b88d3c834b0c642e841a389f213ec1c141879d3e3ac421c416f9b521f0a0b6cddb1ead0546151838319ae06640ac8001000a075c0fc8457006504f61c1837d03220ca209bc5210b52195a088c597022104d65598a608263014476e8195174a03ba089c1950056019407882ab027a1452088c03108da323207dce2100360dba071c48b07a9036e0678897017a1a1409a80e308ca117c06d83a103ce327c06a82b3109e225c05e868501c6119406d83a103ce327c5178b3f000e29f42c680fb026a05b4196816f08be0acc425884110862f9c1ad8df31e42200c40f817509221d5206dc131112e05b41328b3f03c6044404280db01c6117c09a82b3112a044c4014131912e02f43428a2f000e225c05e81371e4204c209bc89701c6117c0b68135019e0d6c06a88a28263225c071845f112a04d40898d55112e02f409a80fb01c6117c78e881d11b2201c232880d02de096406c81311652205440d866b091e1a447f04113912e038c2328113112504b612c8b28822705bc24881350566225c071845f1e3a02f4342811308b205b409b884f0dd604b40f3856d0ca6205a09bc2591652228c096c66b1e29044e44b80e308be195431f84130d0a02f451780071c1e205c0f18f2103ce11940b781350cd6007434587b7123e0acc4218f0b1005038e44b8685017a28bc0d180e31dda001a071c1a3112e044c40b81e70c6604dc34280bd1436018c0c38e0301c605b40b78135145e0e84003841313de17dc33581510a5215bc4ce86e10dd604b431688f08347225c089881703ce04dc70180e303b2005c101856f0cd63b7a0a8c4c30cd61a2c3df88950f060542089c16d112e02f414a8112826f05b444b80bd01de356c018802b151a205c0f181e7026e01420b7c16d112e1a1405e846302de2a3440b81e303ce068450d8051075604de0b483a1026d0686015819501dd05be44b846302da1a1405e8d5b1db2065414a8a1a82db225c34280bd1ce619540b68463151a114c6ad84cf032a299a0b6c897017a3bf415181d902da19ac79d416d82da225c73986410ca6354409a8a8d0fb23caa0b6c135112e02f477e866b1aa218cc15181e31ce61a1447a8a2f074200743458dbb0f7e130c3c18f171e6e05464d68d54826b005443f412d8b2a080c1e685411d2904467018463017a104c186807707da05842428bed11b2042a07dc685017a28bc00a82d3022204b45cd865d111e357c736827f104a268c48082fb01f62022096c1110d0a02f400a883d00ea04b44348261165e23641a88e8d06a6079c0288633005639c4441852901ce01e400e8f04825b044434280bd145e005415d82dd1d9e04d4412411185a61a1405e8a2f02220aec16c82db05ae04b416a813514e504b60968acb100104b641a870f1cd9044616980bd019e04b4088825906d6035445188d9178a0bb443d41118d0a02f45178111107629cc76a813581b61dfc00341118d0a02f406788d91d1a079c319811105d6035442741118d0a02f474681e70c662cbc1a9835100a200ac46c8a2f026a01d473880e70222203c309881c826b200c5bc8f18825b0b4c34280bd145e087417782f1026a29cc174835114762de40964135817a033c12c836b177a2a9c06a887b06aa23aa098c65d1c1d04be04389e082530f441ef803d1f49047e3318e7681bf30645d38af481bb03c45ef81df04c60d4410786450c72191c0d881bb17c5036e13288170826078c18640d9812a19840d04035804a) (ReplayFast.packedGroup 6 0x33744bf823c87df0fec43043e18d1e05c42628d4e87270adc3fb438f80ea3ae21c3c8a5091e22c21bcc1c7104d0dce3168e330677101474e804d00c20c3e53681ee85ff0bec2ac42258cd608920e9c1d310410bae3348bf714850b7e2c18909174e2f7216dc3fb0dfe142a167c7650a250a564238581108109066058826847b01fc2e04221891e1aa210fc677161e24d464a8442841b12bc5ce41db85fe209a0d2ccf1100505563e482130482159208bc319104d041668b88a2806f3fac68b801504c2361c19f8ebf0d362c547a58b0d022e36a40d2815519520f441e985bd13ba146425c810515ca00dc60d884e806f224c01b8896834b361c3838015067e098434d8b0d1b52076468b8ebf166623c434587b51146279c44f4105802a0cfc130869b161a36a40f18d87022e3d1c6f286850ee223d41bd81090ff2016c0828487038a1adc11c4155986e071c0d283e504c20cfc1068c0882a721342f0883a809319ac2c0815300921ddc3af82af056e05520a9c0df0b021e6c49a87610f6a0e9c02a8c19056e007e1f78721003d0126335858100921dcc02a404991161604157866b0aa208f40ed8735088e01240a98442843329ec52841a98f6e285479a417788b625c206fc5810cd61a2c3db8a1501be149a0aac1db003e1c7c39a40df8b6a16b433585810d161efc3b087b7142a1f043ab80df113e228429683a7036a087c110883f0cba055424684e1158a1b2c1b98ed11145055633585810d161edc50a852d036a20fc0d985b5114216b448f81550836202c44a8321013e12cc22641558cd6160434587bf0f0605dc3da89350f6e28543e0875701be05d417784e50aa2375c296823d043e0dcc0aa86d30bcd03f633f867d10b501664138059112a03f41878321063620f444088690432119c16780e911ae223414a88890b6206a47788786852b12cc14a8e90859f086456e831b14a20b3c2188888859f086418d8321107a0b3c08a818b060d0b3e18d8321107a06d410c8add14a216b4187886904aa12cc0878079026631143058741179e223210cc2cf06360c8441e865b0966086416b86c305b622241c68ec285b70c6c32d84b3064220f410c8b87110a0b3c16b86c300ea0b6c5d8868b022a0ab44468573006223f442942db8b5a0c6c190883d0cb612cc3db8a15022a11ac50581a918b10b3e18d8321107a3f8c5d9831b064220f410c831b064220f4259811508d622645468b9914c103f602c80fd11250aae15687ef021b005442b40fd912a043407e8a7b1c9d03f644a80fd08ee119c5e3883d04320ad43f5818b0e9d0866049811481fb21fc07e810d112a12cc413870704320aac16782d71302176c44f84b305ae26042d0859d0b5a1c1c49f82db0caa196c2598b871dae24fc16f82eb11be217c46284c50eda0ad460c87f708d62e6465042eb8afa1a2c3db8a1503510b7e76b8c39108e21142be8e3a85b70b5c32d8b87087a0e3c42a8f4b151a195c34188f118321edc16d8a1515450b6e3da87b7135228540d488df10ea23142f2869319250b5e32d864d0d2e1a64755843c859f0aac42a8a7b104e1c1c44f808b013a024c4c085db0b3616840038f4b0ed6098c03c82b50fee1fa40ef82970ad61a0c60042ab871a14a414accf1049b06ec155421981fa070a0a5c2b50fed049615887e481fb225432d84b307e6225432d809f01fa043453d8889130216b40928c4110a5049632d84b3013e2e1c44280f31cfe15f45d887b71e1e141c50a838f0a56001c0d9825f12b1043644a8d61070e04343f5814b04320494113c2b110a508666b087eb07a22b7419d8218824b049410cc2b51079049632d84b3013e049421e87110c9a347a0d4c57d0a45052e32d8e45110a35841c384b312be393c7db80f304322152086c3871ac2196c72284b30352043453b8219028d043625981a907a2052c08681468353027c3d78b58821b1c1c49f83cf0cb612cc10c898107ce06a41bc8349029a0524045810c8433193c3268643087a30040ef8cf083530f440d48cf104c608620d4c43d0352053210cc2190f1e17f41138f230291089e4a481e90499086610b821906f6307c0028cd682971a6c6518147161a3d2c130833f1ea1051e5fe883e826b06d45a6405980b2225208bc2eb067e0dea06ec6971bd9016606e831b05be016403a83a5022e2ff46698707056a0ecc3fd41178636196c2598a87179206240498015028e2b4c47c80e7004a01141f08525087a19344c0405986360b7c49f865b096614d41f9884f109637e42c187e500b22a1c069c83901a6211206ec65b01ba20f41908b09044d037632d84b3104e01d408b80dd022a2a1c0498d07110a10f43d784690c8e160c15688530d161ed45878135112229845d28f18826b2c3c7ae8e8103ce33da06ec82701ba0454045865b074a2a1c1988885055a0b6c2448853015a3c9c44840dd904e052c0038115074a2a1c1cf8885012609b44138295055a214c54682db00fe0e4c28d81bb1bee04d40c5846905ae0374764830f1ee603e41674135837602b409a889085af11a416b8b890c8e28a216dc07511122ce450a8c14852b077c5d9414b872a222459c8787126a0a540ec8115150e221444581e71765045e32d84b3074a223407483b905b622241568115036a214c543809301b60e7c08b814b159a2aac4488e17158a)) (q (ReplayFast.packedGroup 6 0x18aa07ec7050d2a171c12186f301fa221453781990802144431585b917e1090e265870504860f542e483f50c55090e382869509a216e44568ac50c7a18e42d586ef04860144200862a915b16e438284eb0c5503f638286950dda0abc07e48ab8aee344434548a9934a242244ec0f101ce112c67d400d8c82194c0068ab6912330b442b488d907a3974447467580ea19d441c488b855a0acc42945658be21592441c07518a11596324865303ca16342b240d59146035443f487d90fa0404429487d855e0ab441e487990a6184c42c409f813e202a172c2e51e911ce62da873890ef102c22e8d0087170f0c1e5838b1ab121d603c80911e0e107a438c66113551d6e7c288a28e8706d43ad463585ea06d431a82770e8625044fd8a6507dd18d617a81b5002a0ab442b858116b618d47268dc91f6a2192433c84f114521867108050909f10643d94837802a219241ac68f0b6a32120c5c18b101502b645880ad119520ce08b83849063145470c85128127024c4054317862e202a417c65f071a3b6c043840f196507f612481fc857b1a0415e482d92a61502098c46d006234bc09844a7894e202a415c76501e203ac0158aea9053064440547738cba08763b9821c904f16cc17d8dbc904b0b9c51e482385ce244240fc19918f120762cb8e3c90371c2452847c38e161f0c7f447158cd616d42b987151e99206671985d4902f0bc47ea481588d609c2409c5ad0465204604c832f023d203e37d8a50901b102c52244b780f212dc13f42bd857a3a9c0034809812a009407848078cd21a3c2f185f10dae0cb410348038cba32b2400c32f0cba362c3b08d9c82631ed4587813100a11d0638583ee8e3b092c3b245cd85f2202a185c2f705c20b4c01f81890e3a1fa42dd85cd150a0c2a38ec1890e821fa210ecc47063e19743628801112a1c7434b869910fe08741ea4801863e281a3ffc5150a22132423947fb814202343ab80068ff317c40f2899e8fc70fd473247e18b26379c10347c988ce0fec32f8591071a3b3421187c915ce0f541d185c518451f2632f8b48886b1f2421a47d39f1a15223e4ce9f07320f3c1fa8fc5199614523e1ce9b144d1f0617d83e08c2315d43088d0516851ef612383828f730bf4773475b8b6a35d21d3c5cd07a9087e06d885a80ab0adc3f7401f8aea087c3ad8055003e0e9a1c3c8b1070e124c7cd880c861f0c3c10040fb80962cac71080fb1b2d1ec62c98c6a8f5310cc00c8cde8f4715cc2be8771113d152e2a4854b0ade16b471747a184b2265c04a87e68f373abc20f472f90a60adc3f341bd839e06f44d042878e5e0a1c0e789a087270e4c44447518d2e1d42036c65100da25a23c9c1bd137915b61ef83e3086908461088826863315b4413421d8632209a0e3c1c7104d00d601a882682ab08740aa478f843a387a02cc21d00b104f610e813c8a1308742844113843a044a1e0c21d0781054610e8150825304a441344c18982209a3c6caef104d1e2661288268eff24e441347738f1a209a3b8ce51104d1db670288268ed33ebc41347639f5a209a3b0c8ad104d14de29b88268ebf3eac4134425884a209a3abcb0b104d1d4e5e18826823b087408e47519c0e209a3a0ccf5104d1cee62488268e6f08746f1430b8616209a39acd93104d1cce10e89a28e5f2964413472d9516209a394c8c7104d1c866ae88268e3f20c441341d183a2209a0bdc17b104d1c466f488268e1b087453145d38ba6209a37ec8bb104d1b8673788268da71ea441346cb96e2209a166c2cd104d1ae639788268d6f339c41346a59bc2209a33bca4f104d19ce64788268c67329c413462596c6209a311cc99104d182e5c988268c0708743e445fd9512209a2f3ca4d104d178651a88268bbf27cc41345dd843a284201cc039104d08a61148826808f087402345db843a1772117c22f104d175610e85de8ba308742ed43238646209a022c21d0089084e10e8212842f087410b4235846a209a11bc237104d01060208826807b00f441341d7843a075a119c233104d08e611c8826864f08741934329843a0ca22ddc5bb104d17362e68826845b08b441341c5838a209a0dec1bd104d073e0e78826845708ac4134317862e209a18ec31d104d0c461888826887f2854606843e8b8f19f47dc45c1880e144a182c305104d16fe6a68b7e8b53072c4cc458788c6143a2bcc24b0bfd0da63298368807f00fc41345218396096c142421180fe3c0a0eec52103ba08440d842098412209a2b6c085117515ae0fc81fb00621662118c231104d15661ce86810b1e0af47538a9d000d155e06d88528aa702642164551904e197418a8fe48a8303bc03380f08a73065c29acfc9104d14b632f86511336280a294c3fb08da1c1425280990c16142c66a818309b90cd628c870516aa17ac2d5865913e2317c19a86f309d638b21c5c38b0b7d0c662ea83190e0e13045c9431f863e209a01bc303006d0fde2be83f685d30ff423941d385d2074a292c4c9082223dc245850f030a041a291c3fb0b162e020f6c1ed05d1146e2c98a78888f178c22343d78b8a0f5a283cc05104d13862c589448967198c7b341d583aa161c591448988ce23ca243c3eb0b5e26fa23bc5c7104d11365ec8844888f19ac61842cf87f60b3a0e3c595038e359a221c463032e102c5bf443188f2144a1f9cc690cb2) (ReplayFast.packedGroup 6 0x127e3858242886b3e7400342bf8c9e2df211dc1c904fd03d611d80f5057d10b61888230850f198c21c83bd050d0fd63278d84829b053440543ef86fa0ee62f882470acd0e261ff862e8617033c18585cc868712741dc4335813211a44cc4321907203cc42442dd8cc21f5c14242c38942202a0dec793037a10ea113c49f1015086617e87c2839f073c18a851f0016004410ac5df164e08c20c8c691092a0d0a086c2ad0219035632f84a31605031642d8857000e102c23740379c22223a00fc4c90b0d00260048219042a0b0c01b847301aa007c382804b08020664418400985861fb400486990e0a126406a8aff018a1a246ef41518be2189a062c0370586002434c87050932035457f860b19ba03146a3815105861fb400486990e0a126406a8aff1bbd0316382838301a900de16187ed00121a64382849901aa2bfc6ef80d5006e031406a800909321a640c887050a0a1492062c2dd01aa1c1410a800909320b0c20886990992122c0c887ed15fe16341d08ddf044e031216ec0d50e0a0854004849904320b0c3ff8d470d321fb457f8de71bbd085600484990e0a0fec10a84c91b21085616187ed00121a64382849901aa2bfc6ef83fb0586002434c87050932035457f860b19ba007c2cb8fe71f2607b410a815183c6054203dc07d00f6210a148c2b51085064606a831b03220a42161c0d5032e0b0c18d82908587202c10c800909320354305870519ba089c16182ad002a393442f821d10b10b0e004849901aa1a64382829995fe20fa148c0d50e0a0e12113c0d506061f0a10ec0810c69086606a87050012126466e821907de11a414c421980121a64382849901aa2bfc0cdcdf90fd9035606a818798f620fa062c68508b20fb4062810681ab03540a9c2b710fd035632e87050012126466e801f0fda035420684690aa614a421a40d5803e0352099c1e10361016615b822680131c1456d800904320fd402c81018b1a18ba004c0090201035e6ec8f5f0d020e7a02cc0590e0a002400f88a319ba12943d9405980b216e4382800902a5016602c80090e0a0f542e4810115ba294202cc01f00121c141d0821d07aa2fc42e48b9f0d920b0c44a865b14a2193414880d7086a11a43f681330e520adc02c41338e0a0e84004801f043a0f545f88b9f0b921b2416188950cb62944326829101ae0fd43158605009a013c0cd40d788b610b44dd83890266035c0c342918012007c10e83d50b921c14161889514a2193432d83f517e21b24190862b0c0a0134027819b1ed2116c148419b8cb6002400f8705086a11a40cd860c8587002400f886685230fd42e4801f17e21c141c4850b02ba1cf40cd421d8e0a16e40a9c3d10432040600f87b31145038e3b28463017502f678e88888013038c2dc869700121fb415a8705122e20fa004c0e31f02065c071821d0586045c18185b90d2e206c1e8870502a6118c05e83fb1eee144c31585ed00a224ac0048046817b202c2dc8697122e0e8405e8895052220e44028e4d0b721a5c48b810110710a462dc8697122e070a05ec685017a3bb40758d5b0155054e0718015019e0b0c08b8303043a202c2dc869710361c1448b8153107221640408e4d18c20406080863510bd054e00f88a30b721a5c40d8705122e0d9c3538607055a054c4228c610d26095c08088410522211a16dc4630c7e18e42678af885871c142dc8697122e3fac0a38243832e0e1210ec705095a0c6c71541018b720f4428c86590a3503f618a883e81c72b6c07183151669038e41f83d515b60fd4382801f0c5e18ac2c6854f056a3fb43f6401f8202038c2e4877b0586007c38282dd1f860872071c10101fa04045f88705003e151c07182dd09a2014431586eb0f39038e00f8695101e1c1412185471a8e0b0c17180e2858704045f84243820203f65f8801f080229bc34a8705158a087431c84d1192d038e16e8515099a11ca00fc705003e090c07184a907ea0e2456285470cba1d9407e42438b92038e00f81010d2a1c1412183d509961264449850b0a1e3f04071424382021dec5f882da81c70fa412186d0803f040407184cb15b2038c2748ac50cba007c07ec7ed056e045441e401f987e038c2748ac50cba133400f8ed31109007e382869501c613a45628c5b0d4e007c44482b31591007e382869501c611b406784e9158a1974303801f1cfa220200fc639003d038e08086950e0a03f41f483f508020fec27b8893043a090c376861b0be62b14028863f02c2038a121c7050d2a316c5578639149616b444d85750eb9087634a86f10de618e430d8a4a81fb1c14080821d0d2a03f438286f10de6090c2f987650e7d090e2f9867f0e0a04045f888530a221d940cac2b10fd903f643f80fd0e0a040415b87ed032a08765f8851081fb04045f886950e0a2abc43f82b70fda11b44498be718b6144436886e70c5603f46238049055e217a080c6950e0a17ac2dc85c70dda18e4525810109ee090a02ac055110104062f587050b8e1bcc080881f14dd040638285b90bd61a542e386ed0de61e2c32285ab0586386c33f8e270a260fec4498cd910a604042f586950e0a171c376867f01fa16e431c8a4b0f162abc40786cf043a0cd4024885e8b8f16e42f587050b8e18aa456c7ed05621cba2e3c4d10b721a5438284eb08022b14028863d0c723b02121c7050b72))) (q (q (ReplayFast.packedGroup 6 0x95410e8bfc814f029c09a8707070a0df40ad858b018e18b41d886fb0181031e2f8856115620142053c2ab0d32052c09a87071622162c00480a70c721a041f780c1071611c44a9838481830ffc2b440a7826a162c060863d0ac617c405389530e0e0e12053c1350b16030431e85630be20c9438380a703e228cc1b740a7829604d42c587071622030431e8563014e186c1e38d970036080a053c1350b160304192814b055618fc32e863d0ac607842f886410e0e2c4400488670d92029c23f8479018e01dc22c800708e200a41e4820287370f0c6ac83ca823731c455240c181821c1c0a581351622079408d80fb00a1046e38383f30235031e07d8f7100a1030615587070d321b1c23c847b0d8a0f3c0a581351622162c00485670be2186c1c58f931d7611c455280c7000203041cd88608ad328cc02843f382b60e12192c63d0c7215a2155c1350b161c1c15583f11efe0f52155c58b0e0e2bcc1ea85c9020108f64068805089d052e3838a06826b1c1c09a8a0701fa04d411e814b11250a661f985c30b0a3df211ec7071f020fcc44d414b80ea2f043da814b060630cc435414b9f02196c3838925159d04d6383823d11260a6415585ad188e225400480750e0e0c9418d814b0b0204d45e0414b8aca052a192c075010216e2155c00911260aac14c80750e0e08f44338325112a16e664882b5055a1fdc00a885e864b1c1c43380811aa60054493429985321c1c44a823d0cd20c9414a8f04864b1c1c1558699062a1dcc57f85b9122d0a663838895055608f403c8299064a0a5214cc6990e0e22cc16182989167002424886690fa9219e18d82c30d9116e67aa832506fa2e5c0ad811d11fa1bec1b2456583120e12192c707062a0c9436a8f5513ee0df42b2815b06c90aae44a87070cd2002415585b90bd2189c2b7868b0f6e212648f84b59092106a155c2ab07aa1c1c11e88930cba1c1c18a8e430c9e172425a8009112a212433489f70502005c6168867114727d4461800690cf005c3f680a50562019c096885e855720fc43382b50555219e41f88950e0e08f444d83d500121c1c2e4884900ea30b225ac31b096a1b22424c48d09220c6c36448318b1638f2417c1df006217f240fc5811231203e32d8e0c901700e40a446f788d2024c25384388117022c04e8006886f024c25384368b4f0d5437b85a705911bde35083550ded059e205880d089e33840b38cd509b520160b384da804f009c04780f086670ff4032416d866605b22bcc6ed0af21bc23ffc2c307a91f86268805082ff143c7e0817f00a112ae25583d4831f063c24d85108fbf16ec31546cf8b6a3332193c5f30ddd043e0878326833b043c0ce419f821e067a25cc10f097112f608784bc8653043c19440a5821e0292055c10f015512ee08784ba808f043c0234043821e010a084c10f0211042e087810a820f043c08340a7821e029a0a1c143101505260a4880a828b0514405431d863a202a191c323101505fe0bf880a831f063c40544ad895a202a255c4ab1015126e24d880a82fb05f440540398072202a0a0c141101504e609c880a825704ac405408f811e202a04ec09d1015026e04d880a82430484405413b8276202a09fc13f101506360c6880a8313062440543018602202a18dc31b10150c4e189880a8107020c405408b8116202a044c08910150246048880a807700ec40540418082202a258c4b1101512d625a880a81ff03fc4054127824e202a07cc0f9101503de07b880a8247048c40544df8d9e137a1b2c6cf06c91a1e367868689b71b3c26d46058d9e1812300c6cf0c01137636784dc8def1bdc45146ed8dda228a378c6f111451bbe37788a28de71bcc45144d189a2228a381c703114517d62fa88a28bf317e4451435786ae228a1acc35911450d3e1a788a2869b0d34451435b86b6228a1aec35d1145134e26988a28bf717ec4514345868a228a374c6e911451b9637288a28be717cc45145eb8bd6228a2f7c5ef11451b9e37388a28dd71bac45146e38dc6228a1aac35511451c0638088a28df31be4451467b8cf6228a34fc69f11451a7634e88a28cfb19f4451467f8cfe228a21fc93d087d07ae13181ea878b198c1e2411d860604723e9c6610fa513061e884c08faf0d9c3ef47c385f637221b4c68106d11eb600a87e0858b19b416245098c7a14221a5c01517750b3e23682ce83db0d2c0f6479d8b26368a3c9c40f1fb11b5e34786d68f171a0c731477b8cb2294a3aec40f1dc11cf63348bae847b196411e45539e36154a216c32f0859083632d820c80db18fc03645218cc214820eac51703a91ca62c98dfc841f072c10742fd85fa0df2382c58516611bfe2c98fd08df716347de46f581423ba2368c66313691a5e00a8de689c3126427046958b22342a349c2fd1e7918d63318f688c1b028437a43318cb60cc2304c6831a3917b63408ea68b9b0c443b045c78cb22d1a2d5c5b91f0d161e3308a988aeb1a1447a4553907a0ab42ab454f84e20b545908989138d151e442888911022e3c3048bc08a5b219442f871510a101ce066807100e514a631c864905091496004889e8a3f14b441744cb8996228a28dc6fb1145141633189b51dc2125c3d644e18e121a6457f44cf929608d2148c2910fe10da6753836909c113362c6803489931bfc451438f84aa0e3a250c4cd1145) (ReplayFast.packedGroup 6 0x166c316800907c603840d0847907aa16ec30480370ade165c3358479098616b424681ed094207c6347876683db19ac1f183d50b5a12340e982d305e21ccc440888504c21c943a4835483a73c2434541a1817e03841f1848d00121c2c7f382d30342074c3448349067e0dd40f68401042638fc1d0821b08f213a426e868503e2030c2098454843b2c04608421b9fce038405f81d306ea1a24200870b0a26002419f821303da068416983e3091a0e840f883ed08e6125c253842f07aa047c19485ba83e329040f8421387c6008c3e58593028208bc00883290e6e047c25f41f38af605520f8c7c503f615bc2c981550ffa001c15a8263109a19cc76585d483a71c2c69481a30706081c0cc818509de078c50c845703f20e840198001019221cc5fc41a18e16074a05fc1a10e1602fc0e9c2230706052e10384ef0be61bca05fc1a11fce08b41f18009017e17540e5853f0296074c0f389851635052e2c9870b0012050c0d183830f5a04f40cc84ff078609845fc83a2817f06847f3822d05a606cc07083e300120f4c2db860903e20ad405f84bf0626226c175884c817f002407081b303423f9c169822d0b6e18240f882b50b3a166c2cf83d30e1616b4246814b18221f344ef8a95108e183410c82590cc60b540dc8279017e001a0a5c41903423f9c3858009109a275410c825905aa06e413c8901017f195c05f861f09ee141205fc4a70e16052c31680bf0b2e042c2228077053e068a0f8c7fd1c721fda0d0c1b301c20f8c00481a1092e129c1ea85b70c1216ec0f8873f111e222417d8e3883e319fc26480e10b6e167c2cd85bb0dde1bb41ad835d09d613bc27484a100a235bc5b3810303ae09642a741a1836603841f185ad0012059c19781cb0baa0e4c304816b8ae6143454a414b83e618b2070c3e3001200540a5816b02ce038419781b90392072c39b8007097e021405a818b01d505ae0a5801504e2061a070c14b01c200541f1848d001222540b3816b0ee22f9430487dd0ba905ae06d866d088200542d680090746044400e818309920d6c0b5882b09863ec20a5c0e101b619b4220801507c616b4246800909d213e4234846d112a059c1cf8acd003a224c0a5816b0307184c345888f0f6e1a3c6f8416b8cfe0d6c1ae80510056080c30b8157818e1bb20a5c89503660cbc0e58a250baa02f42cf859b025719fc37640e181b6110400a8009025634a41d181111126055c0a584fb09ee13e4234816702d6014453381e3016a0384547416b81b6005469485ad00563a2458e816b040607e430b81d90de6270c05e416b820623b20b3cf1b1119052e095814b015e34a406d84410746044400e866d17a1055e09580db088213b423c84eb09d2137433f86d3022601445bd85f30c9e1bba0a5c1a114cd04ae06d866d091a013c0c180b9143e052c2538895025605ac26184e9174201e4415412b825603dc695414b8172060c1f1800902ae13a4234814b02d5055e05c8a1f1dfa0a8c0c1804f105634bc6ad81f5162605ac276804f09d61344316859b0c090556334868f185d054621f8a48829711fc25f41438d120d1c20086050c5904d633f82230de1046e1fd858b079904062cb8e670baa1bf45cb85de81f709fc0a180130089031e34f869d07a9029e053870700d617bc33d8b550dde0d3c1a6805110621bb4063847909a61b1c1cf863d0b1a158a063c70700d617bc33d8b550dde0d3c1a68051018e3e041ea40c78b920fe431540a78b1a01ac33d870716aa17bc3778375062a045c1a7834d00a220c414c82230dda18b403085dd0406000400b889d028d01ae38381350b1601ac0538adb0c4d03060aa85aa814f01ac09a858b0e0e029c418862d00a2162c0f2856707621bea053c0a702ca031a053c04b00d603047f880a7062a045c09a858b0e0e03ec32886470ac6031c1ba86890c5a0ebc1d885dd1bbe356c3f640fb8d3203045da80c7814e0c5409a87071f26256c0a3406b81821c1c035861b0be204d41ff805107e217a41ea86990d8618fc5da80c7018217c409a806b07fe01441f885e907aa1a6430d87070d8618fc5da848b02ae0e0a063c15d070501ae07d80a7018e1af435a85c901820c5418d8303026a162c035810108d6349a080c1351f260024080845d02cd040609a8f93014e0c545fe80d3001101ae7c985e907aa157c2b0855b081a3aec1d6865700d6028c001826a81f7029c18a81351f2603ec2b08ebb028d03ee09a80c7014e1ad42e485f10bd203047f88315022e162c0048707073603ec0808d6700621e442ee410187aa014423886810822135408d8992818f1c1c08040c1814e04d42c587070d82054406080a7022e0c0c06382130b562492063c13501821274257858b07aa17a42d58c770356159c42a8135014e0c5400482ad0641030644a8009026a029c169830306360c5406085c7036631a41c8858b0e0e1b041c486bf018e04040a58ae90c4e0edc1dd87e5000e17c441640c781020ad44fd876f12e609dc10d82511c9a32843f440c1912a029c44d831b022e0c0c060886b04aa031a060c135018200242c580a706361a041ce81f108ca0c540a587e483e32f5448984b88297029c18a81351f26377a063c707056a08743f640c1814e0c5409a80c11f261132060c009014e0c5409a831b022e0c0c0798f930e0e216442f88511072)) (q (ReplayFast.packedGroup 6 0x39c23c847d0dda18e43ab82d303a5023e02a808500120f8c00080d71f4e0e8404780370b5a123431681fb040613ac20084f7048e009402881ef02ca06bc1ea80eb08a2125c03c8ea1112a36ac5c780e70a8e0abc160885b0c22217a06bc1cb0baa0cba059c08f010a000402a83e30b5a1234004856f0c3e164c2ea832f03f219ac50980e707aa11e423e85130dda0394294408f810a000402a83e30b5a123400484ef0316065c06b87650ade165c2c985d5065e19ac50980e7097e1bcc23e82470dda07e432486391a1d02160008055006e0f8c00488ad0e1602146a384ff0c5a164c08085d5048e1d7a042c0870e1600241c185350baa164c0e58e670426091c00181ee8003015401b83e300120f4c2cf85bb0b3a00040428147115a1c2c0508047097e198c04784fb09ee068c22d842f084e18b47ce800704be0a1432b81f70d0e019407d40a190520c4c1c2408f806e0214456870b028e16dc04780010b4216742dd83e3094e1d74023800704ba06e410981b103ba187c0fa82071a8e019457b8512810b16dc1f18001006e023c1cc85bb07a6015400480850ade187430f80b30142062c27d8119097d02861f183d30b6e00dc04780550b7602142b7861d0c3e02cc05080010732167c2d68009022604ac2748469017a12fc37680910c920c32095c119097e024407881f704fd044e1f183d30b6e00dc04780550b7602142b7861d0c3e02cc05080090cce044a08cc0990cc635342228ce882270b4c2d6848d03a6040e1b1888e8143002424f81970626028423484be816700dc1f185ad091a002443e849f1fda065c16980b308d2118c25f8ea102822dd407d81f11ca903ee1a7834d00a102ce19681970a26044c261816900a20d34338821d1ca9021601b85b7011e16ec1e9805507c60024042870b093e3fb40cb862d080213dc51380a1065204fc075816500a20d3412381fb03660b4c5c78e5516e6226a050c313097e02642df4085806e16dc047800100aa16b4246800910fa021426484f90a0219c45c7809701ce026433180b2810b00dc2db85bb10fa0f8c000808f0732167c1e980550b5a123400480d70c5a13ac20084f70142001c042875d14b603ac25f8ad301f637547508b8f01ce151c157852c81cf060c44a40a184ba06e40508ce9050a18e43d986ec819b3c6c5d940a1954212fc04840978a822b02047c597010e22b40818058810f165c1fd870b0c5901662368031060e1ea45f0400180b2165c02c861d000216dc1e98055006e0f8c2d68009074202844568025012e021c274846908c602f425f86f3011e039c0b280cc810f021c4564097915a009400084ef031613ec25f80970852110443988d50aa5028602a83a100b218742b7859f07a600dc1f185ad091a002408c84ef105213ec0cb84bf0cf2051c33180a103920a14324812b0dd9046600180370706059c0f781a1004a04640fc81651c6d0686001803703de16b42468009028e07243e28051069e19c40954167806e16b42468009009e0d341238671023204ae0f8811b8ffa0ac44324119800200940fc801701e2039c23180cc80b3000c02a803700b21c2c3168db509fe1ef40f74059806e016427b84f90c59016602c80090fda021c081c50101af13fc3164087804a2024078809702cd015601b80090b1a015408c870b0c4213e428080590fda046c04380d70056040c101411b80620c1c3d4811a81af01643f680d7010e001c0158540823304ac2dd83d300aa163401b83e3001204bc27f840109ee0fec06b8087070a0e0c51381a1000e086c0a381d7065204640418ab500a1086e189875d097d06866da81e500a205946ad81470626072425f82030cc60284059cd4d1df5021e06b80590fda021c003802501e2005c1014087810e03ac05980b700a20e7c0f28566810f02140438166825f163431640bd80b21fb4334848d025e11a42368895017a3c7444788810b020542097c14708d2059a095c3e3017e015400483e30baa163401b812b03f60794097870b0f12351c103862d06ca0e1429a84f702ca0b4c0a380eb00f23954509848d182206843e641ed855a38920d0c6cd1cbd04be50987b2825700dc1f18009045a0cbc0a3849f01c328140b340558b1a0f8c00484770b6e01540e581870e162cf41c283830c5a1004513832909360f5202ac3e30b1a16dc05f8477006e002410181fb03c20154385805901c2198432f816681c30f04007800707aa125c44a81670c26362c3f540558b1a07ec0f081e50406145c05f80090c5a015427584ff080213dc1fd838300a205940b080e10ac6192431c83c1001e084c4b0812f000d03861ea839f08f6264205fc4c9018e1d6c1ea405580b20f540048479092e126c44a81670c2619843f58b9b07820b3c087839704b626ba01bc0bf1c7e07b400480e1034200dc05f83e30b5a015423b85b707aa11f423f8497093622540b382590cc20a04087821b02561a3c78e89210fd5086e2db84770b2637f40fd860303c60b44302835480ab19ac0f6800901c2068401b80bf07c616b424683930ae6098c1ea847d0436178c30b861903f6078c16c86050f2a19fc50a86f11b5a0d7422b805484c715cc00480370b5a167c2cd812b0d1e09465b286a882571324095421b843607c4095421b83e21322109c62d0406100401941ed87c613b423c84eb07aa) (q (ReplayFast.packedGroup 6 0x228443f889b0222036c336839318f620fc12c829f0eca04c444f84c9112601641cd413184b20a7c06d866d176204c444941118416227c2648111180e224c1c9c58107261a2a105cc07056620fc105818b01220c1c160878507ee0abc42881b31baa09fa088c3fb022235bc1d185ee825f17bc09743ef92de1aba1d5c03108da2eac1d5410182020f1639f887e8203226c43f88a107de225408084c9113e15f42d783f905e612546e0410188c6128444a8411113e0d6c1fc849511261604616866b020216b41e2435b87f60d6c6304411912a15f42d783f9092a04021f7c895056e1044264889f0fda10ac45080db1e360fbc1f9442b9142301c1fc82f3092a109a208c2b70fda2254208842b114104c63b2813101b510ae06d866d07f20bcc24a8c2d084e227c21585ad03a61e8c78d442b98c2224a213c57d0b5e074a208c8a1180e0fe424a8c2d1e36082c44f83b18e42224a105c57d0762082a1fccf1b07e70cbc1f8c31d045d0a7e33f829e84df06d413743ad8012146c5aa867d0942118c1d680d70de212a41258e27123a17021f7c57d07610f8e018858f04050d7e24a86ce82cb19f425080d70de2092c713835f02ca0eaa14fc1e3053d0f365938234879319b43378556878f15f42d7849500fa05443188c8a878b17bc77b43c18316024418343bd9d52301a1ddc52511410ede1ae8050876312541d841bd8cc606f21d8c66d0b5e05421acc7df06b10ebe1738868875b146c5aa84a101ae143c38e86f0873711b42e543998136001a090c12100a10e4e3db8a151e590d6628383d486af0d6402843278d420d5c19343918e02162c418838b9c6607b21c4c015067e076c1bd80c11a8d0dfe02c874086db0774064c2230e06005433f81851a8e078c51182a5057e099409a84a101910d6e000850a86ab1c0c414822307050b3e2c681278e060b3a090c6a10d7208240dc82c704d2049c0918121000e1ebc00d8230816b129c2348093016908a62ce859b1289052607f880b0292289c11482c6868f0d14377401f8932065c00f4325868a1bc2190c6991c39047634d8803023a2b7a186c23b136627da0a5c14b0a290c2638083130ac90b66375851085ab1444000862a82c7096c0dc414d8d421bcc377867d02c50106258804102990b2e0c6837a81f30b2c07c8050859f17bc3168e33080207b2164c22306f90aae0c6805085471e3c25c429f86b60a9214cc1c904fe202409c83bc850f0cbc3318e77030626220dcc6a106ae06e2021c5530229004e11b82330026010a092c0fb0446100441c851508d20492140cfa3093e16b46b642798e06065c13bc02b01f60e0a138c69d0de109ae111867f0ddd098e2158395151a291a0f6c67b01f6031c0f6422f812209fa10ec0010bb1086e25086f0842717bc37741f78a2e19ec2a285db0bea1a740fac56301ae0e7a0f6c5ef0e021bba0eec22303af1c0c1c141b984120b220d1c67f0d0a02b20b7c50312a5030613081e302de0d4205ac1a3086d012678d8f1d06ce198c45082af056e3f3c3f6830918a602646a6804908d610740188815133610e40768d2d09ae21444cb84a50d761b0446a819f016e2cac42d88ef0589012678e8fcf18a60c7c18482d3056e1fb41578049091a1294257849d02ea0f5405a8aa104e2194c324825d0582135c42f875501be218c2c680c0816b3c747e78c5306120c7c02484a502ea123415b87ed0132117c0eb860d023e036c0dc84c5000e139405a877d025a26a444980df15d9012678e82b70fda02646a686630c6a10e423481d70c1a047c06d81b9098a001c05a812d112601244e78aec83af0abc160885110b6217c6998caa8383193c32683c4836315f444f41af813e0c74253828683471c5c0a641a185a6198c6778a0f1311060e0dc836c82ef3844235836704e2040a0b3c4331ba5052e00085130c5611e426e86ea828314bc44d412b8062107437d876482270ca40238a2708023e0a059cd47069a02ca080cccd1129038645888dd117e160466640d7894219f437640bd894219f40bb40b38e16052a042c009114100de33080a5000e07047cf402586223f9a000c3e3001200dc00086170c32166c30d808501ae07ec1018249004a175404788ad14261d94059809101ca10c425f40b38002185c00483e30b36021406b81fb049200dc30c861b004a175404788ad0eca3e9c50981030b5a123413f80e305a60c7460384bf08f2144c05e85ef171e074a012c20303f600243308025115a284c6a380a1097e11e42898d030a92003c3308549077e36aa012c66104063e9c6c58025066a02ca047cd470a690216000859b0c2e178c01b83e3091a00240a380e1093e3fb4169832d00aa17bc33a8e550dae29c4608405584961814187802b01f500061f18009000202140708087006e02140a3800907c60004070849f05a63fb41b38055091a395450983d50936023c608890f03da039e33587751081023e24f8009068a03ec1948401045e3e0a042c00100aa0f8c004808501ae023c38584c91f4e039a047c00907c6000406b80851f4e023c29c85d50b260cd46d18dc50165023e042800907c6000406b8fa700aa023c073837f0de5039e2d6848d0ce2284c44a8613110215ec0c140b3985236aa047c00907c6000402a80370b5a1234047856f0b2602cc2ea824703de19ac0818a1307aa) (ReplayFast.packedGroup 6 0x22543318d4d0272336444d8003005203f444f887f1e3602440c788951a9a198c17885b51126055c2c080df043e0e7c33d858d0bde19b42b1813b036636520c7c48f102e1f34247896c82771a2c7cc8b0481fb0f140018029113616c407e82b3049e20fc09d80911a9a198c157818f02731074235899b0872265c09c836a831f02446a68157043e19b416f88928277228444a857d0b620bc42478dc081fb226c44783c901fa22540c7883d0cc62e6c169813b02f1063e2be85b10e1a06d41d4417f883a11ac09c843882af198c048845f1f2a0a646df414b83b20a4a014c87f005233640a58f1b0e221cba0a5c0cf1e360cbc18f86770f4209fa08fc32f12a900a643f82b70051031619786228053228443f80031136031444f8029023e15bc2c082af1e360ec414387e6827b224c2ac8896823f00a444f8f1b03420abc3f686630c660cbc1f88099023e0a1465889971bba19ac2664029913e225478d832f027a0ec445687ef0cfe096422b859706ba060c10182a7005235e209ec2af065e123c616866b083638fc36687e70f9a25941f940c590fe000c44d87ed0afa16bc15982af107e0cbc1f9849305e61ac43e689a5176e036c10f813d112a198c04c845f1b160a141de825d1212031209ec2af0afa124c2d782f30d621f344d28bb7043e036c2bf89bf18320b041f4839d0062163c23283ca821712c411383d481fb123c1e4857d0b5e1a2c13a87b7087e20f2071cef30dd9035e2f7801f05361bb2064ce430d8a0a8c36340598586333a00fc67b0425000e02c8003024e0c5400f80d70192377a06bc0590006077400f8127062a377a00fc00300122d5402c87030fda00540cb801f08d2206c252851507b6143c26884a107562eb4203401f80b21fb438181970706016444d8003003e03f4093403d802a065c5d684f709d200f200fc34d069e1c0c3f68f6d024e0c6c43581971066002444f8b55027a007c250846301c6035c78f807902160f5209ec197002a0eac156885904de215a093c7031d3603ec381837c824b1c0c1ad410b852e17d2059c6c51c86166c2e840738362226a001c003114100f60cc8f830a220d2c1f28046807719f410d400380b20db400180590e06226c01d889f024e00f410383830be6019441480b30de613cc27a862b00e604f41af88950cc60494323810a824b15b4652410b8c9a1bba039c7030c561bcc2658358807b1c0c17e8fed028d00ee00180590e06226c01d8073007a042c6a381250de617ec38a886a824b0bec25081908217000c0eb8058807b1d7c01e40738e060bf401ec383032e051a01dc70310520e0a001c89b00b21c0c07d81990076052c01e8003113e049c20082d50a2217ac50982468007052c01e82fb113616d401d805901f606641a6834f04460d14381857d0006055c22d82468007226c74d83290332000c569810b020e0f3c23f80690f26143c28888f905d100f60a5803b00b203ec0cc834f069a088c1a2870300e60b3c20082d50a26144437186e70bd600041718535142600f42318146807b3a6c092819900560e6c5ba8665007a08ac1ea81f908f606b40f74073829600ec02c80fb0332088c1a287031136227c2be85af02fe3a6c169831102ae116c039883e82af19f47e08f1f0a2612341f486b10f9e1e9c30785e302ad05fe44f889b10d60b9c0c8414b8076016407d8199069e0d3411183450e06052c44f840105aa14440c785eb0955052e1c08e9b0142051c09fc46301c604fc0bf403b80b203ec0cc834f069a088c1a2889b0e06128426586eb0076042c0a58003113e100431580cb074f1fb4192c2b110a9032e5ba834b07ce011a001ce9b06520b4c6038003160e0ac465840038b6a301c0cc8325112a0e6c06587e913f20e9c48083a508ce0ff401780030b450e9e3c287ee873706641cd43258afa301c24a81508297016407d87031d360b4c2508223068a226c0c88325113d04960cc812508e610040a5439b88d22eb20c8cc0710d604ee3488b06824b301c76280731076064444a4073807e225201dc0590e06088c0508ddf00b203ec3818e9b069e028437286eb0dd212840cc8223068a0e0444f8401010e18ac0a58001007611a450e812480770c5c332847316ea00ec09d85d511f2167403943819d360c5c0508c070332051c1d5838110760e4e3c2884087030ab45fe810d06c71e14428435b90520c041c040658be6021a001c51500ca07e42c784a303de000c02341278ade15cc09343598fbe0e9a192c40109961bac1ac424786be2252121c67b0d3a17d4377421d86221c0c121420b89960f520b2c3110e060d140b18d4707010446350832480b321fc02c81110e7e0acc252833108d220fc04c8416822321fc15b87ed10fe3c6c02c84690cc602646a68be3087203c450987650a0213bc34e85f90de61bb41238e1b139607e410e822c80b321fc15b805916aa146c3f682b30222110406d816482230164004889f113615f4088887f0b620adc3f682af043e246c5d84165855e27fc0b283ac822321fc02c82b70fda0acc41f8101863e200202cc87f0e7e040444a887f00b2110406d836300b2118c250887f113604c4088889f09920d6c4494111913621fc09880591e3619f423184a10bee224c1e0890102220f8a098c2f10b6a16041c98b651c81044624a889b0b6a15c45b28e9680b3))))) (q (q (q (ReplayFast.packedGroup 6 0x40c0774041825e1a9c02e801f0006226c0e7805f0e02227c02087f10fca01d409087e90d2211245834121862e0d14090837a8083227c10a807500821a44137c2e1160d01060c48317048e062418b8040848f21bc1a2837a842b062418b884300830dec04980df01f6010420180391f0504861a2831702fa063409041cf913604bc02e801f0006073c02f8701113e09d441f41cf825e017400f889b0ade15cc2c08073048e038401f884080bf0c5c0ee405b865e0c443af8385068a03ec3b6805b00be10b42d08214835b088c6d9412f825e06b445041c9932e0daa0d6c65d00ba007c62187510cee18cc0e78996825f22840d6805d003e045c082814681fb11e42bc40e18bde0e42064c3170ac902ce3ff86c680bb226c059805d113e16c403980c9003e038407e81b1000604bc45082fb1dd61f343e889a50f060724137827b0fce36f442b427b8cde0ac448487ee84df2edc13787e710b62164548895084df19bc01441c985fe054433787e680bb03f400f80e10cf61c047d085ef0b1a0e443138e330c5a17540f680c700c60184578851d070a080c1cf81c904f60174003412f8192226c0598003025e227c03985b111420bec2498dc08457117c2228be301e214cc4a94095812a081445a8465044f00c42c7816f01e1025604c8095057a22d2102c58f02de1d3a097c0fd003e038438085ef0b1a05dc719862d03da018c0308ee3025d032600f80e101fa06c444d80b30006084c380889f00e616c406488550cde2284158822a8363088c70a40c99136007c07e82130e02227c2d88073062600541178855036619bc5a740b381fa038433d801f0006310c5aa865d15fe0c54053850901661bbc376834f0e3201740d880c9096609744c3413b82fa0aaa07ec83f0276081403a80e1003e000c44d822700e603f2113c67b0e0217bc113832902ee051c1118d28844f1a841a3413b840a226c0da807501c2007c11382b5028e1ff411185b505ee34a4039813a848f17bc380818d0715089e102889b036a01d4070801f044e01cc44f85b11f32228417b8b06844f06240da80750e0217bc11383910706043411185811caa16d409d422785a61592102c0e1003e029c039889b036a01d444f85b1169d04c600a8858825f038433d801f00061c042c685ef025e38cc1c88627070610140638737069e23e40af86ed08961362070c0031136007c0708205044e227c2d8889b0ae604c444f422b862605443f8809f1a9105462478150844f1c04109866b0ae603f210dc1fb12ae0dca109c31303bb0df40ee8384840b2d5400f80e11886245c44d866b0ae616b40c741dd831a03ea0d8c3151186380418640f986020d14350867f06a2098416580f881c303840cd419f868a0c041be40e18cd6226c0d8889f0b62038472b890882730c4c11740e1800606c444f889b0b6219ac2b981ad033e03844588029003e226c1898139045d06c600f866b113615cc0d6819f000603f418441ad833e007c18a8c4302ef05dc1be41a18b6a05aa0cfc83f003e066600a894e82ef3b9407d414b93ca0ce2070c89b01c2227c2d885710263246c60c4103815e052a07ec0291141038e00a81931759038644d801f0062005438085971d763e9c18781d9036617cc31385ad0ae619ac51f8a9481bf024c3a740d798860c6c2b240718e02165c0ab8382805316d417d8198803f21fc07e80290006226c78d8071003e0adc3f6824f0afa16c4177817501ae0abc06f885715ea18543d287ab112a26943c1809912122d146a68c07091a117c24389d50871037e06d8259104219b41968204803f227c39f80710006226c78d8029003e035c070819f01bd038612c88fd10420a7c1ae8bde81bf226c001802901fa0bbc78d8071003e037c44a80990cc6353416081030b02124c0e98dc308be301a06fc0fd0006124420c889b00523c6c038801f01c204c4449401f96aa1be406b867b0b1a17bc00f8dd910ba04bc7198405005623f448e40d781be224a038c2b70fda035c3038f1b01fa00a4001889b006201c438980e30cf6163c0d688950132198c40a846b0ab234b44678d2508521c6425e869f191208042ae86ec81c715f42d882ef01c6225404c866308d605dc6a68dc280e300c478d80d701fa00a4001889b0cba068433d858f035a225404c881508d6275c2ac8d4d19aa34b44678d2500e21fd41ea41ad8afa16c42488ccc8343197444d85b101c6225404c846b1a9a11bc4cb8285027306cc0b540e389222e8c60c40d78006226c78d80fd0052227c06b80e30272067e2da88a0827304e417785730cd622840ccc49303a5038e44d8003005203f478d80d7113e00c40c8889501c616d40cc88fd0205064601885970132198c20e881508d634b44678d25033e12f4100804d07fe262c39b830f0c51038e018889f032223f41b040d7913e1cfc37c865d0b2e00c406b8895013210742358d4d19aa10e46968eb3033d035e37c865d16aa038c2d686c3033219ec2f7836901ad066624885730cd61f520c8c5730cd6063e48d868a81c700c437c8b550b2e08047d381b302d619ec2f781e7031e007c37d80e2831f1a842f7801f0df620741ab4157955a0c3a07ec87f0e7e21fc07e8f1b0cba314c048863681fb21fc07e873e827322b412c88fd1c2a0a7c01783b681fb228444d8003005221fc78d8091031e) (ReplayFast.packedGroup 6 0x1be3f6806f0052010c38580a10432005400186691136015c17d8a43010b2d443e3406f8fda015c3538029008601bc04288950cc611a404c8aa11a9a3f3c12d810f0ded021602b80030cd21a3c44d85b50086106478e88810b021f0c34587b7142a24f42958ad103660b4c117406f808601bc00180570d1e226c2da8029078204ac17d8895092a0fba037c89b0ae6015c2da8029008601bc04288950cc611a404c811d1a9a27f2042c89b0ae6000c33484191e3a220472b868a80df010c44d80570b6a00a400183c105f63cba02bc057113d017610c870b07f6148c04382e31f260e0c00085f10a2205a41b24059813235345f14057810a00a644f804300b201bc02e80a711360bec0018d4b0fa21e0c24986690d1e3f8402b87c1056200a417589511f42130c04a8123114e215c481860d167e001a091cf93089e216a04ac8a51f26216202bc0a706ce226c17d80031a961f443c187cd13be1f1c4d484930cd21a3c7f085b504da048c0968fa11312025407984c5057208fc02b84c70e461d2a04acd4d0cc6000c04a87ef0456229a04ac663012a1fcc22e8681047a0e74240412d91360bec0018d4b0f9a277c39c41238006226c3f888a50262165c6b380f303662a5404a40a7912a048c05387ec8247226c17d80031a961f443c184930cd21a3c7f082b70f822204175895115222212053c493000619a417d889b0d1e3f84353819111023f3c087825b1f2a3af4453405d814e010c0378059008227544508003019e0c54461805d1882262444a405d862a1c1c02e40a7808601bc4ea800300b222540208fd30ffa029c00a809910ca08146a680f30456232a053c0030ffa005404c88651a9a03cc465863508be10ec5f183dd01da12f405b8479120223547d383a110e501be02c80031136029c03785b50d1e2482037c06f00b2000c09784910207000c334889b0ae61f52053c0590922000c05382fb12de352a03bcfa11abe39ec453800704be27d420980b713b623e403b895300a205841bd40a78fda01bc021810311421c1c0538d3f0f72226c00186690ae61acc34541038122010a07bce7b0cba228a048c31511410166021810302460c4c02c8091112a39ac19240918086027c44a40598086048c081805901220c4c13f8d9f0626024413f81b30006226c3f8890103122e6c00a813104be0dec31f80f3116a02dc47c8077144e03dc0d089db06c90246048809f0fe1048e0818059008622547e7812300061a3c334889b05a6290c3e389a90b1a05043f682b7115a05e4341860d03d604b470a80070186382a0a0c0030cd2226c1698a430f9a26945e08893013e3534331817e8247027c33186a70006226c08e81a105d606cc1a98732823b226c00182d305d5040e001889b106a0162058cfa1000d01be427800280b3010c020805911420c4c3838895013e27940a586c905ae070202cc003008204bc450804300820c4c32e870700de02c40d983f500b102c644d8573000619a436d406f913615cc0018669157d016657f8e4300b2245a02ecf5506fa04740ad8365009a0672021c83f02460eec41f800300ba19a444d82f500de1a3c67c8493056a3f8444f82ad0e8600a42b780b10086040c0a081468207010c098810d08d6040a058c68f0d461f443c184930f8e26a42638b0f098a08fc02b872701623a3a081c2270062359c00b85dc80df0ad444f87ed055a000c081806f00d620da037c0030cd2226c081806f03521a2a037c2ad0006226c2b9858100d6043403788648207000c44d81b50cd2060436d81028303226c2b9810282ef1a2c44d85731f260a520b5c8190c4d006e44d8573052a0af41f1801b037d058e22f828f06f5017641f812300b905067c987ee82470504001405d8246017444f8003022a01ac0acc2b50ff904be03588a08247226c02e889f000606d43348115024605ac2d688a106361c1c36489e51129048e2b984190213373c3454103800601242c682ad10a6155c0f386830882250c53a886900de0e7c65f878b065a0b12077c6690d163bc43da406f806223f202ec1990083000c024887e803f19f434f84d30de1000e081801f00ba0104188812f0006226c084877f0246227c1e38493056221640d8806f0cd603bc4374109803e04bc020810311360564039889f0b5e246c1588c1902110566380821282a31c040bb4103825e000c081805d0082226c00f812300e6227c3f68493062217340a8816302b20b9c337842682a316bc2bf81510cd619bc197801507c6215a0b1c5cd0622265c1b5824710de058c4a94159839204c2091c70100b5048604f87628207000c097805d0082007c44d807500e6227c2d7810302a219ac337810983622152081c3f30fe2027c37e4041808220fa037c2230cfe1a840ed8a6b04c23afc586837b02b2169c242806f0211010615a804081c3048c1634075862e1c040ee404180821fb409786a700ba007c001889b00ea0384081886b068a076c1bd8953030206e41048a5f04d20b1c0e281090bae08ca081c12f1136000c00f805d00ea038444f80151106124c077c2e7084d038600a888309261c040bb876905a621ac3488fe1108200c42cb8ebb1f4e03841878249045a114a03ac49305f201d4077889e80eb01d421340ef85f201d424987010ed221ac3488fe117f60384086405f87060cb407d802b03f2)) (q (ReplayFast.packedGroup 6 0x215400186690026225401480510f6a251c5a882530ea620fc02086630f190146001802501e619a444d8013112a0ac45e0813d0fd9010604f81a480370c5c0be818d144e014410480e1046d004e01284190036004c00186690036106444d80290afa1a2c3db891f00ba033c02088a10dba1c4441f405d8006106478e887f0fda0054020c0030cd2226c2be868b0f6e247c2108003113619a42be868b0f6a010402e8079107e1b545a8405d812a09cc0018669113615f43ac40419142006e001868f0832009444d801b0cd23a12012c041004a225202cc4070a21009602c805d004a20a40588029007e20fa058c025105200a418b805d011e005475187ed0e12028615a884c811f02c472a405d80b2009402e80a1113d017601280290006017444d857d063a1cf43db891f142a12dc210405d8052009445084ad01ed0096020889500b200a40748311018a125401280df011d0096062849500060174334889b004a30b43f74025818a125400180e900b219a4014889b05620f1c44f80251121023e44f8fe9011e092c04340f786221384365840881d3031424a800300ba0164334889b005203a444f870b028e1e244358c7d185a1f344d280f702020ad40bb41018e163a8c3f2803f05c60614116845681ef1fbc15a884081d3125406fc0030cd2226c2be85af03e103161dd805d0fda01f404ac89b000627b439e405d80b2000c44d802900ba14e444f8073012a1a3c24a85af04a1025602c802900ba1544450405d80b2017404a80c5107e000c17c8154818b065c0148073007e03a414a4095822a016202ec059005212540814059800601043d940438cc60c4404c89f5037a09fa020c0590052000c44d804108ce01740188043012a1a3c07b80c501be2d843e38101065e10743b28ced0a65040678d883c818b00a4062883e81ef010c63d40958006010c01480490202223c25283311132001c417888a8087065c18384670062150404a80430c0e00a4001889b022a1a3c08b8cc901ee17f40ec8d7b034e1e5c16987db06f60cb4723411780061a3c44d80290c0e0be45b087c702f624d41f18ceb0ad5037e05381af18de20ea053c2f3075d010602c86070052226c02e84691d8a029c02085af030e198c04c811f1a9a0b4c6e140a78006017400a846901be029c0cb80590c0e226c08a85af022e20e408c883b104604743e341198052076c1bd8a270056057c66487530b3229b208bc19900b904560148103832e02c405ac0151ca902c6384883280bb1cfc058887f00b2000c44d857d0cd21a2c3da80030cd200a445081170e123fac252805d16a102c6058887f0052026a058c0030cd2016444d868f0052051c41f8115056a0e2413787e8814f00a418b80b480b3227c01480a701620164390818680b304ac05884690052227c0818f1b0cc60264197811900b2353421c87170bc207e400082351296163205ac18b016904ae05880291022029c0c3411d8cd21a3c12b89468207029c43f40b1878a029e44f80b1014d03a60cb837e816300544a780290a7220fa053ceff005220fc04dc3110efd019e2ba83ed065a31fa00dc013091e000c334889b185a004c053801b113e019c449809b1f26215204dc48f020501de6b4800680cf019c035c2b10fdd019e77f889f0562165c00180f3051600a43f287f306221bf419785e1001607ec03580b10d0207942098067023901ae001868f0cd200a444d85731296204c717401b814e004c2478003113e19a444d806b003630b403580150052123c001868f0cd2226c420885706220cbc2e68319027203cc03b80070ae638bc61785ad05ce0c14436401b802a00a400186690e42165c0188ebb107200d453681d901e6001c42285ed003632d4789406b8052123c001868f0cd2226c01f830b1fc20554086856f0ae605ba009c89500063c74074889f000619a4014889b00d60e945e087b7123e004c097812d0ffa21340958bef06221bf419785ad0e1e026c11c8233035600e401985de825b000c334889b17821edc0148c470e0e2122009c0290202004c42688750df901ae014889f025a04bc03587fd116221342cb83110dfa0cbc2f0800b1aca0ac443281830d120bb4003406b800619a4014889b188e1c1c03587731e2621043da8453126a111a097c029111e20f438888ac825b040400988b10e422132009c117188e004a080c88f020220f2074c0030cd2226c78e82ad025a2f043db891f0dba226c001866917821edc48f8b37113e00a409585ad01d2005442a40e9911e03a41918d3b083504b615680031e3a227c77f8029000604b400a886510ae1c1c03586a50062165c0ab412d913600a4447888110a6311c07480310b2e114c47e82010bc615cc0ec82248257207c44d41239aca2fe208ec36f076a05740b4837a821f014410482c681ef07842fe40138c161c1c7da84c101921a94419819314ba004a06fc663002a2a8422180990caa3ab2053c7b3000502560cb841c80df0c5407b405d8606203a014c89b005216c43038073000619a40c74057928a08a47d982490c01010e0c480de8053227c44d80570b6a1a9c014800300de025438580430cd2029c17d8ad105d61f1c3e689a9134a1a2c158856f0b02215c403860902d5010e44d80570006029c17d80950052010c175805c814f00a404a804301431c2c050409582a6) (q (ReplayFast.packedGroup 6 0x8c03c8147055a065c0868859092a00fc0aa89b10e160a2424f8fed0432044a03cc68f107e006c17c80430046020c44f8147055a071c23688590b6601e424a8b6880f3010c03c82271aa5020e011870b18c200043a08146809703ec12140458e160fec080862e8037006c43e4021804218ec0f585ef0992091c06340218cf607ac2f784c903e9006e011802102f2220c381801b059e227c0a380c9114200d6449878510d5009642683930049008602187b302f2008c07f8147107e395401a802102fa227a010c367031a008401a8829040a1c2c24f83830512086409f839f07720d94025816902c201142878145010603940bf8202806b20a4102804303d6043c13a831701920dec36f8035039e069c0c781e50ac60d9416d839e827f1a04149836502d204fa07fc02302f20c0407f8147093e227c41f817d1141061e1a0837a82fb220c34782f70b661aac3e689a51212224a07fc30101fe05f20bcc87d0046051c414846d006215040138007024a3bd207fc1bf0602126c07f402382f2008c11088ac82f3061c011c14904de008a02bc31104a61d844cb40238292015c0218205052e07c40f085ad02ee0c4c011885910ca32c449087e68047081406f81eb01c204b40bb831305a607c41ef80430b5a228424986b100a21f345d186cd0546097412f800703aa008c13d81ed113d05de0a9816b030605e2059cc4300fe036c18d8e4300fe036c18d80dd016503ce2d981d2810b19ec2fd820080af021416a82d70086225433481eb02ee07c443c889f01e6184c44280570766220216bc18705ab02140a4826f862a0814114c163118605ac0bcc25f02f2001a042c0430f6605240428221840a0786021811b845208ac0f08219000d02160f885ad0086014408d82970cd21a3c042822083e3037c07081f0831b010c44a410f8086081413a826f021e07ec57183d1079905f6021827505aa09ba0a4c94f107d043e0e38043040a09bc10c839681ff03fc0a4818d02fa289c087405783d6163c02b415b82b60b5657182388403079410042cd86c6215a165c38f10d5010e021809d051e0a82104c68b0b6634da021c855013a010c0e1409d8fda0ad41d38209107d01ce08b809d00e508466218210858f04bc1ea42bb81ee227a131c32905760cf2001c26300050b166148002858736ac0014037806e000a160cff1000507de0fb8002857b1a5400142b9866a000a06ac0d500050ade1a1800285671f24001400d801a000a155ce3500050a8e16e800285431f74001429b9eb2000a14cc7b100050a5e3498002852b21c400142938ff2000a147c51f00050a362a5800285131f8c00142878fa6000a13ec877000501b6036800284ef16a4001427586f2000a0e3c1c7000509ce38f800284230844001426f884a000a136c5d3000507460e8800284d31484001425b8912000a129c625000507560ea800284a31ca4001424d849a000a107c20f0005092e150800281bb0374001407f80fe000a123c3d70005090613e8002847b1e7400142378846000a11acfdb000508ce3828002845f1bfc001422d8ef2000a115cdc5000508a64e98002844b1f6400142199b46000a10acc4b0005084e573800281b3036400142099f96000a102c589000508064cf800283e32cb400141eb8a2e000a0f3c77b000507767488002839f0a2400141cd9bfa000a0e5c915000507266908002838b1bd400141c18b0e000a0dfc2cd000506f6744800283771cd400141b99dde000a0dace8b000506ce6918002836324ec00141af8e5a000a0d5ca79000506a67a08002834f258400141a591c2000a0d0ce990005066637080028327399c001419195ca000a0c7ce130005062e51880028307283400141819b4a000a0bfcb19000505ee6c1800282f3269c00141779cf2000a0bacd1b000505be661800282d732e40014163998a000a0afcbd3000505764e8800282b70904001415396d6000a0a5cafb000505062f38002827b16dc001412f8b7a000a096c549000504ae29d8002824b06ec0014121839a000a08fc591000504762e280028233173c0014117872a000a08ac54d0005040e28c8002820311dc00140f78b26000a074c5c3000503860e5800281bf198400140db8cb2000a062c38d000502c62ca8002813f24cc00140958cbe000a02ec00315a201742d688e30da101ce001865f08e901762468825094d012600183130a85010e00180990a2e197c2c48afb1b8a10d2020c0030b120de413b8202805316cc17d8ad0804b20ec00dc3450249004e001809f062632e2001c01b10fe000c00980150fd9004e00d802910fe004c44a80030a6e37e2001c0130036225443f8025000600a442a80f3112e0c943f6845f0086070a00dc0250006006c02482b705e605d424987ed1a961f443c1804101b60d82028c7f10562216200dc01b10fe3c6c028802907e5014600d83c4808300944c680028037004c44a80290006226c334801b13ca182c039868b0f6a1edc50a85270b5a1cec5a8886b02423bc441f401b914200a400988950036048441f80151dfd006e001868f0cd2226c42a80410ae6006c2938787126a251c14685548037226c001868f0082215433485ad0b5e227c00d8b510f0e1ed451582b1178206cc3f68fa71125006e001802510aa03cc44b8013112a00a418b801b064a1fb404981628083) (ReplayFast.packedGroup 6 0x3f9c0168e21010e0ca41ba81851a8e299c122824904c2358c15f82d0805f009c00984951129009e020801b006e0e8c01180130092009c01184a30e06119c11b80c5016206a41e1802f09d603ec37983d50b360642024c01b00460acc44f80370746004c3478027091a20fc17c86ad0f8e26a45df832d08ce031405883c309fe13f41c1402788ce025412d81dd0ca2103c01340378046119c15982370026102c13e80d500a600dc2378048806f0684246827d012a227c01b883e80a7119c20580d5046e1c0c250867d1f9a0f5407d8270806f006c34782f918221f1c4d48bbf065a0f540a381030aea009e11280a280472284011820f0046005442a801b0026008c0e382fb006202c424980271d6e014c027889f1d761c0401b81511296055c18786490c860ca4561814d05a1014e15680d2804f2284011820f003619ac0098493016200c40e382fb004e19f401b804f113d00de00d801502a21c041948327061d009e0e382fb006202c400a849308ca30443e686cd014208645368007016e221c07640239142006c01b80271d6e010414b80130926014c3f880230fd1014e0098041097602c40708d65052e124c06f817100e2070435b82fb009e227c1178193057a078c0ef817b00da02946b4806907aa190c33f83710915010607080df049a01043298989050900de450801b0026124c01383a3006e0a44238814700a61f943f982f91aa6373402c8abb0cfe06b42bb8691113e1fa44c5835102f601da029c01b092605c415a807b108a107c3cd86cd123e321c3c087b71076254460c86a10986227c3808134806f006c12680c50026124c01383a31d6e051c145809d05f6013c44f8e2102f600dc3f287f3000e0994029867f053e35a2029c2fb09260d9c3478c111bfe13143e387d1138208fc4d48783029e05cc1318cfc806f006c04e82fb07460ad442283e1006d013e00d857701e500de111867f049a03143808e2102f60e0c003819d009e35a2013c8a1004e00dc12c80b101c2048a01bc053004e0a5c070801300e21fc43f48c7d0f9a1b340bd803704be0a8a038c0510562321c4284053804e1174205846f04fa012604682c50083038411a4027804e051c009849301620a440208d53039a05ec003857500f2088a020c01b0cd602c434287e500fa16942bb884b019a04940908007018629ac643883a804f051c009845d04fa0314013817b0145009e04a857511ee0d241118fc709b5004e02080491142004c020801510aa11b44148053004e09e4058809680a7006c0e38053113e05b403882ad107501c600d8829060202c40188187061d014e3a083fb0e16126c7ad404180822284009883f028e022417b801b0cd620a41aa802d113e15dc1044045823e0112016c01b01620b8c385813d02860e0a009c0130092004c01688a1002a006c029889f18ca3062029c18900a60b4c00d811f006201c41018a6d0432373405c82ad02fe024c10f40b9908a001c049c4650a81014e0c48052805b0624050828b02620254062846b012632cc67f802701d603c432a89a1017200b476e81e917fd0286147892c80a7006c08f803102ae0dea009c041002602843fe40138036004c0448147017e123c41f82f7056a02c43f4825505ca1a443e38c130e9a26a444f81cd02f6001c13280d100360994348866b066e37343f98bf90aea014c19680f481a3088c380829f02760e0a066c17b039a001c1328d6508ae2fe402788451ad2034433f4089828e0c5c058827503f635940f18689011102fe05f81468183192c31d815e817f0cfc18080c1011304ec1bd404181620102009c89500260222045c10307a902260a388a1013a093405880c50ed60bdc15a808b011202fc347869101f21fa205fc01b012a12340858c130426227a04ec24d016209d40bd81fb0316359400381e30c8a35a2044c24d018a0254116843d02422682042c8bf114a209c3f8407985f21eea021c25f01120a0a00dc01b0086027202cc7450b49008612c80df06260082021cdb90541008e34882e71901006e011801b017e0334004807f01b607ac13981f1023204bc021867b0a36021403c821701ca03bc00381d507aa126426586f1123a389c02c40ef80fe036c644815c81cb03840f5825d026501e603c88028087006c05f804300461ecc066c709062a138406480c781ba0f5205fc87d0046006c05f80c6819301fc06d81191df1031e02582110a3619ec03f80db008607ac102808503ce351c06480fb019a031c0d5812f07aa126426581b9000e1054752824a819b0894023802f0665032628d867b00fe1bc4121820a817f010c05f87b2818f04940b740bf8046006c02587090012036c44f8147032e3db405f81c31072215c428858301dd02fe02181eb044a11b4018830701031504055407989320572025c70900fe036c256831b0d8d00860c18e010505006e00d8043040a046c011801b00f222b40f880df040a07ac070812d07be0084381805b03ee359402585da80f3228400d8079031a12541028cdb02ed01e600d80e103d608140118043008222b41e08219058501061898176804317bc2c684c900420fec0d98233017d006e03c883f003622840218023028e033415681970e060b3c42c8041113e020424a8e970f9a1b346ab40838202056a03cc8a1008620fc78e8bb3107e006c17c82050086)))) (q (q (ReplayFast.packedGroup 6 0x7c1668056803f006c0018297003219c40098023005205b43e688a910d9001600d8005001219c400180df0026007c42b87e7052e014c42888590f0a0c443fd86fc803f006c00182970d1e23fc15887e8801f011400d40058036001444f870b00121a3c33880030026003c42b857b01c20a5c15d868b10a21edc173893d0d5631f42d688590362189c00f8114801f006c44f8009001e0bec012857b002e0014385800301be038415d829905120ac43f483d5003619c40aa868b091a12543da87b70fe21d344d4893d081a139c02e864b0c9e0a1a012c01300d5005e14b8002800b006c01880170012124c00c80050047015c0014019800608ac07080df0026227c15d823d058a069c003809904ee09741434017803600c40048493002e0064002ce970b66001200cc01b0ce21a3c001800901be0cbc12986fd0ca6097c01180a5112a006414640238136000a00bc009092600c444f800f05f600460f9801a801f000c06f832f062204043ab82530dfa08e412f8011000d002600180df0626010c0c18901073209fa002c7cf0f4e33ca001c023002a006c00180090046003c0128607032e1c0c009827900560d141a780fb069a055c72a808f01ae036c03f80c9002e038c01e86c3025e032c607812b07aa13c437681f90c8e07bc2458005020d005e00d80c900fe0e8405e84a10cfa118c05d8fc10af23bb400b81670349003e00180230012003c012801b0cd6004c013802b068a00d2013c01b032e1c0c00983a1007e0e0c07d82ad005a04c2012c1970e060aec44f80010705003e01386a70e06003c012802b068a03ec1948e9a8057065c0eb4025803619ac0098024801f006c41c87030cd6004c00782750f1220ec01580e6805b02f41cd402b84ae065c38187b50f6e1d1c49e805f18fa11a442140279096065c15d80011fd9008e0018009006d000638180fb08020a6c316800105b1002600d800303360cac004401d927a00a2004c89f001202d444f883f0576007400d866b0026011c345401d80363fb4196866b0f6a1edc4d4893d003a1b5a00fc01b012a045c14c803303fa181200ec5e30501000e001801b006219ac48480130a61003e00d827503120c5c1bd80fb005600e40fc894b0461000e0018015004e003a001c00f0006310c03f889f0582051c13581350bd611e416080e907aa0f6414d400f801e005444f8003001e006c3808013057600741b985f312a5007600d870100260aec1c183730bd60152007c01b0006004c00781470cfe007444f801f112615ec0ac801b05ea1c0433584931bba1a2c0e9868d0f7e16b409a87830536130c6c4401d8036004c41f88930af6056400d866b0d161ed444f800305961c040cf400f803a1064007401d8006051c33f801d003e3d9400182910e02040400982bb04ea06ec04f826d0809007e00d866b00262134420884b0fca15ec380868b0f6e1efc49e87831722254441d84c3022100760018075113d000e00d8671005e006c001801f0ce2004c0cd8027003a1a2c3db891f113e1c1c07484b4803f006c338802f0046000c016883f1142006c009801f008f15ec086402d8006008c00a84190036004c44f82bb04ea06bc08081fb15c6133a011c01b000610643388013107e224c2bd8108803f123c17b8154801f004c44f82bb04ea06bc00f814103f6003c0ed803302520e5a00fc0130045000e44a802d0292006c338883f005e01fc009889f05761c1c07482c1056e083400f862f000610140318e9d053a3de2018c013112500b6018802d112900c6195801a805f1794455402d8036004c0a480150ce20e8444f82bb0d2e0734016802f112615ec555868b0f6a1edc4d4893d056a1ff43f986a305ee019c6088007091a01ca017c01b012a09d40d7814102020a6408b80330c0a3c02016c01b05760734338801307422134420857b15561a2c42287b51352019c00381b90296194c5fc40278036004c44f82bb0e0e03a4160862f07b20cea011c275113e0aec0414013802600c438480c9005e008a00bc0170155008e018802d0046065c0098027009500c6011803100de004a018c023002a008c00d8013008e00c4059883f014202a460c405180360f4c07e404780360cac018c89f0036047c00980e903fd00be18a84e1018d00b60098709019201fc11b82c71035008e0cd8013062a02c4114401f80fe1c1c074820d03920c8404540139142007c107801f0046065c009828f004f11b40588031060e0864040401f804e00b4023801b112a007c01787b7183100be0098495004624f474b882502ca2b5c3f4401f8036227c00f83a300460b8c000802e808f00b4013801b0d1e004c023889f00a2125402c82fb1825016606f86fd04a6194c12f82250149014e00d8ae11831014600d805104b2094c4868028809307443f440478046006c06f822f0326021c022c2490c0900b6011802d006f0db40a3402f80460fec02287030026019417181811a8e04740238511036e1f8200fc0230e0611842508fcd01f6007c01d869d07aa030444f402d8026009c347802f005a006c60c8c130f6e0be448f87e51cb2210a016c02f0d1e008c009802d113e01141fd811f05f630443e389a9006e0004171403780361c2c338850b0986320c316402d8046227c08f8037077e051c01687311a8d00de00d802308c20e8c0098045028e) (ReplayFast.packedGroup 5 0xb4c0278252801f006c250803b0de61a7412485fe801b002c00280030cfe07040d689888003002430380008017003444f800b001a0024636400d8036000c002825904a630643db801d0041002600d800d000a002411180031aa2007c00c80110cfe096415380af05521e7a006c009003e0014001800d01220b22006c01b0cd6002400680050cfe000c12c8223054e02bc3cf81d904a6004c62180170ffa22c42bb83eb04ce232c007802301090036002800306260414006401f800a0024111801f0e02000c0028013037a07045cb8382803f006c3358003000a002433f82230f3e076400f857b1dbd007e00d866b0d4e000c002825904a6004c1c388af009e0b4c0a94011800a000c06c80df002622c418a872a8013001400a8008801b000c189800c8013007c008800b113e006c2bb80090ce200140018013036a1ff445880ad03460fac007889500471a2c36c8f38801f000c002825917f201340e0829701c2094c06f840b0c1a023400381df026e085c0e5400b8006001406f801301c20a640c980f7037a0704007800b0c5a01840194011803619c4001800504b2094c06f80130d1e002417d84931a96377460980110fa215bc3f788af0f061a5c070829909061814689401f8006001412c8025003e058c26f401f8036000c3038241003e008c46584c51a2a1ddc3cc8e6903b2064a011c003000a09640c981bd0382054c0ef800b06ee008a012c0130006001412c82530d4e137c00482fb092600443f78193037a07040a987c103be002c1bb88a7004714f400340198006037c58f88ca801b060c06f8043000e1c3c11d40058046003400280030122049a006c01b000a000c00680e10572225409c812705a6087400c866b092a013a011c00d0006038401184e31141008e00d800d0032000c0708139052e19ac249802302ea013a006c0050006037c006819510ca01fc621831504822bfc06e8e4307aa01443248162802f310c38088e6801b21540068005003619ac00180250e0630643db893d004e005c3c2805a802f005c4354027800600a47ab805a804b004c13d80250f6e1efc1f5893d0f06009c5c88008804f000c00484831dd60122006c005113e009c000c7010006037c00980e1057606f40008207070601345cb8033001a0a12000c701000606f40158375000100ae00180131bde05aa013c01b113e19ac012857b0d161ed449a801b000a1c0433580030026038415d821a800b0e9c013800510aa000c037801b00060a5c06780df0fae23fc43d40298006004c14b886c804f227c00280030482228200fc003002622c412088ae800b006c0018005052e006400486710026)) (q (ReplayFast.packedGroup 3 0x600280010012026411580e1052a09fc4cb81c50d820aaa000c8a1003600342bb866b0012002c249800105e6013c00d800500160024006857700020bcc33580990d4e20440cc82af19623772000c00500360004335809904d221a4053871a8017006c006866b0012002c00785b3049e0b7c0208892801f0fcc002400b80360014000866b0132002c13483f30f0a21a2006c00500120264002889f045608f44ca829480170004002801b042a2202004cf1b0005001639f800390fe00060008003000a06d44504001800a005400d80090016001411187030006096433f82a50002003c75b837d0626003444a8495113e) (q (ReplayFast.packedGroup 1 0x24001800d113e0014128800680070d8400140018f6e247c6318000800b08ac002400d81b20012005cc190035000644a8009000a0264000846904ed) (ReplayFast.packedGroup 0 0x48003000a0704000800a800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483662 : (runProg 6 (evenMask 217) (s2483662,get4 s2483662 0) p2483662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h33 h44 h58 h64 h84 h88 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have good : Claims4 f s2483662 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3961,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R u84 Z1021 84) u88 88) u92 92),Z2057,(R Z2856 u103 103)⟩,⟨⟨Z459,Z4067,Z459,Z459⟩,(R Z1336 u92 92),(R u101 Z2313 101),(R u121 Z3039 121)⟩,⟨Z637,Z1529,Z2477,Z3299⟩,⟨Z790,(R Z1656 u88 88),(R u60 Z2661 60),Z3760⟩⟩,⟨⟨⟨Z178,Z4000,Z178,Z178⟩,Z1094,(R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58),Z2899⟩,⟨⟨Z486,(R u33 Z4099 33),Z486,Z486⟩,Z1387,Z2365,(R u121 Z3144 121)⟩,⟨Z679,Z1545,(R u121 Z2532 121),Z3359⟩,⟨Z809,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u101 Z2736 101),Z3826⟩⟩,⟨⟨⟨Z293,Z4022,Z293,Z293⟩,(R u71 Z1167 71),Z2170,(R u121 Z2934 121)⟩,⟨⟨Z532,Z4139,Z532,Z532⟩,Z1471,Z2381,Z3204⟩,⟨Z698,Z1581,Z2587,Z3568⟩,⟨Z899,Z1861,Z2788,Z3864⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4045,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1274 121),Z2254,(R u121 Z2981 121)⟩,⟨⟨Z581,Z4158,Z581,Z581⟩,Z1507,Z2450,Z3247⟩,⟨(R u71 Z745 71),Z1603,Z2639,Z3658⟩,⟨(R u84 Z947 84),(R u101 Z1938 101),Z2805,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3965,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1051,(R Z2061 u103 103),Z2862⟩,⟨⟨Z472,Z4073,Z472,Z472⟩,(R Z1340 u92 92),(R u101 Z2322 101),(R u60 (R u28 Z3061 28) 60)⟩,⟨(R Z647 u69 69),Z1533,Z2481,Z3306⟩,⟨Z796,Z1750,(R u84 Z2677 84),Z3776⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4005,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1112,Z2145,(R Z2908 u88 88)⟩,⟨⟨Z490,Z4107,Z490,Z490⟩,(R Z1391 u92 92),Z2369,(R (R Z3179 u58 58) u64 64)⟩,⟨Z684,Z1551,(R (R Z2563 u49 49) u58 58),Z3386⟩,⟨(R u65 Z847 65),(R (R (R Z1842 u34 34) u35 35) u44 44),(R u101 Z2746 101),Z3830⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4029,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u71 Z1174 71),(R (R Z2195 u35 35) u44 44),(R u121 Z2938 121)⟩,⟨⟨(R Z541 u67 67),Z4143,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1495,Z2409,Z3208⟩,⟨Z702,Z1585,Z2591,Z3578⟩,⟨(R u84 Z904 84),Z1868,Z2793,Z3874⟩⟩,⟨⟨⟨(R u65 Z418 65),Z4050,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1280 121),Z2262,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z594,Z4164,Z594,Z594⟩,Z1511,Z2462,Z3256⟩,⟨(R u71 Z751 71),(R u28 Z1607 28),Z2644,Z3710⟩,⟨Z954,Z2011,Z2833,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3972,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1062,(R u121 Z2102 121),(R Z2881 u64 64)⟩,⟨⟨Z478,Z4078,Z478,Z478⟩,(R u28 Z1349 28),Z2342,(R u57 Z3112 57)⟩,⟨Z653,Z1537,Z2485,(R Z3315 u124 124)⟩,⟨Z800,Z1754,Z2685,Z3783⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4012,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1123 u88 88),Z2158,(R u57 Z2919 57)⟩,⟨⟨(R (R Z514 u3 3) u9 9),Z4112,(R (R Z514 u3 3) u9 9),(R (R Z514 u3 3) u9 9)⟩,(R u60 (R u28 Z1404 28) 60),Z2373,(R (R Z3184 u58 58) u64 64)⟩,⟨Z688,Z1560,(R (R Z2567 u34 34) u58 58),Z3458⟩,⟨Z859,Z1851,Z2766,Z3840⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4034,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1235,Z2218,(R u121 Z2942 121)⟩,⟨⟨(R u28 Z549 28),Z4148,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1499,Z2418,Z3226⟩,⟨(R u7 Z714 7),Z1590,(R (R Z2615 u35 35) u49 49),Z3610⟩,⟨Z908,(R u101 Z1892 101),Z2797,Z3878⟩⟩,⟨⟨⟨(R u65 Z427 65),Z4057,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u28 Z1300 28),(R Z2272 u124 124),(R u57 Z3010 57)⟩,⟨(R Z598 u92 92),Z1515,Z2466,Z3260⟩,⟨Z771,(R u28 Z1618 28),Z2648,Z3716⟩,⟨(R u84 Z999 84),Z2049,Z2839,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3976,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1074 u69 69),Z2117,Z2887⟩,⟨⟨Z482,(R u33 Z4089 33),Z482,Z482⟩,Z1381,Z2358,(R u121 Z3137 121)⟩,⟨Z664,Z1541,(R u121 Z2519 121),Z3337⟩,⟨Z804,(R Z1761 u97 97),(R Z2694 u124 124),Z3789⟩⟩,⟨⟨⟨Z287,Z4017,Z287,Z287⟩,(R Z1128 u88 88),Z2166,(R u121 Z2930 121)⟩,⟨⟨Z525,Z4134,Z525,Z525⟩,(R u28 (R Z1415 u20 20) 28),Z2377,Z3199⟩,⟨Z694,Z1571,Z2578,Z3534⟩,⟨(R u84 Z892 84),Z1856,Z2781,Z3860⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4041,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 Z1265 121),Z2222,(R u121 Z2977 121)⟩,⟨⟨Z574,Z4153,Z574,Z574⟩,Z1503,(R Z2430 u103 103),(R Z3234 u64 64)⟩,⟨(R u71 Z736 71),Z1595,Z2627,Z3620⟩,⟨Z917,(R u101 Z1933 101),Z2801,Z3882⟩⟩,⟨⟨⟨Z440,Z4061,Z440,Z440⟩,Z1331,(R u101 Z2304 101),(R u57 Z3014 57)⟩,⟨Z628,Z1519,Z2473,Z3292⟩,⟨Z779,Z1642,Z2653,Z3722⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),Z2053,Z2847,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3962,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R u84 Z1022 84) u88 88) u92 92),(R Z2058 u103 103),(R Z2857 u103 103)⟩,⟨⟨Z467,Z4070,Z467,Z467⟩,(R Z1337 u92 92),(R u101 Z2316 101),(R u121 Z3040 121)⟩,⟨Z638,Z1530,Z2478,Z3300⟩,⟨Z791,(R (R Z1657 u88 88) u92 92),(R u60 Z2664 60),Z3762⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4001,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1095,(R (R (R Z2142 u34 34) u41 41) u58 58),Z2902⟩,⟨⟨Z487,(R u33 Z4101 33),Z487,Z487⟩,(R Z1388 u92 92),Z2366,(R u121 Z3149 121)⟩,⟨Z680,Z1546,(R Z2537 u97 97),Z3382⟩,⟨(R u65 Z840 65),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u101 Z2738 101),Z3827⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4025,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1169 71),(R (R (R Z2191 u35 35) u41 41) u44 44),(R u121 Z2935 121)⟩,⟨⟨Z535,Z4140,Z535,Z535⟩,Z1475,Z2382,Z3205⟩,⟨Z699,Z1582,Z2588,Z3569⟩,⟨(R u84 Z901 84),Z1865,Z2790,Z3866⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4046,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1276 121),Z2256,(R u121 Z2982 121)⟩,⟨⟨Z583,Z4160,Z583,Z583⟩,Z1508,(R (R Z2456 u44 44) u64 64),Z3252⟩,⟨(R u71 Z746 71),Z1604,Z2641,Z3696⟩,⟨(R u84 Z948 84),(R u101 Z1939 101),Z2806,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R u33 Z3966 33),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1054,(R u121 Z2093 121),Z2871⟩,⟨⟨Z473,Z4074,Z473,Z473⟩,Z1341,Z2325,(R (R u60 (R (R Z3073 u44 44) u58 58) 60) u64 64)⟩,⟨(R Z649 u69 69),Z1534,Z2482,Z3310⟩,⟨Z797,Z1751,Z2679,Z3778⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4008,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1119,Z2148,(R Z2909 u88 88)⟩,⟨⟨Z491,Z4108,Z491,Z491⟩,(R Z1392 u92 92),Z2370,(R (R Z3180 u58 58) u64 64)⟩,⟨Z685,Z1552,(R (R Z2564 u34 34) u49 49),Z3388⟩,⟨(R u65 Z849 65),(R (R Z1843 u35 35) u44 44),Z2748,Z3831⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4030,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1175 71),Z2203,(R u121 Z2939 121)⟩,⟨⟨(R Z544 u67 67),Z4145,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1496,Z2411,Z3209⟩,⟨Z703,Z1586,Z2592,Z3581⟩,⟨(R u84 Z905 84),Z1869,Z2794,Z3875⟩⟩,⟨⟨⟨(R u65 Z421 65),(R u33 Z4051 33),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1282,Z2264,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z595 u92 92),Z4167,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1512,Z2463,Z3257⟩,⟨Z754,Z1609,Z2645,Z3712⟩,⟨Z958,Z2028,Z2834,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3973,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1070 u69 69),(R u121 Z2106 121),(R Z2883 u64 64)⟩,⟨⟨Z479,(R u33 Z4079 33),Z479,Z479⟩,Z1367,Z2345,(R u57 Z3118 57)⟩,⟨Z656,Z1538,Z2486,(R Z3316 u124 124)⟩,⟨Z801,Z1755,(R u84 Z2686 84),Z3784⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4013,(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z1124 u88 88),Z2161,(R u57 Z2922 57)⟩,⟨⟨Z520,Z4113,Z520,Z520⟩,(R u60 (R u28 Z1407 28) 60),Z2374,Z3188⟩,⟨Z690,Z1566,Z2568,Z3469⟩,⟨Z864,Z1852,Z2768,Z3854⟩⟩,⟨⟨⟨Z334,Z4035,Z334,Z334⟩,(R u57 Z1239 57),Z2219,(R u121 Z2943 121)⟩,⟨⟨(R u28 Z552 28),Z4149,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1500,Z2420,Z3231⟩,⟨(R u7 Z723 7),Z1591,(R Z2616 u49 49),Z3613⟩,⟨Z909,(R u101 Z1901 101),Z2798,Z3879⟩⟩,⟨⟨⟨(R u65 Z428 65),Z4058,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u28 Z1302 28),(R Z2273 u124 124),(R u57 Z3011 57)⟩,⟨Z599,Z1516,Z2468,Z3261⟩,⟨Z773,(R Z1630 u64 64),(R u60 Z2649 60),Z3718⟩,⟨(R u84 Z1000 84),Z2050,Z2841,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3978,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1075 u69 69),(R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58),Z2888⟩,⟨⟨Z483,(R u33 Z4091 33),Z483,Z483⟩,Z1384,Z2359,(R u121 Z3138 121)⟩,⟨Z668,Z1542,(R u121 Z2523 121),Z3339⟩,⟨Z805,(R Z1763 u97 97),(R u101 Z2729 101),Z3791⟩⟩,⟨⟨⟨Z288,Z4018,Z288,Z288⟩,(R u7 Z1145 7),Z2167,(R u121 Z2931 121)⟩,⟨⟨Z526,Z4135,Z526,Z526⟩,Z1447,Z2378,Z3200⟩,⟨Z695,Z1572,Z2580,Z3563⟩,⟨(R u84 Z894 84),Z1857,Z2783,Z3861⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4042,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1268 121),Z2250,(R u121 Z2978 121)⟩,⟨⟨Z576,Z4154,Z576,Z576⟩,Z1504,(R Z2432 u103 103),(R Z3235 u64 64)⟩,⟨(R u71 Z739 71),Z1597,Z2632,Z3652⟩,⟨(R (R (R Z938 u3 3) u17 17) u20 20),(R u101 Z1934 101),Z2802,Z3883⟩⟩,⟨⟨⟨Z452,Z4063,Z452,Z452⟩,Z1332,(R u101 Z2307 101),(R u121 Z3036 121)⟩,⟨Z631,Z1520,Z2474,Z3293⟩,⟨Z785,(R (R Z1653 u88 88) u92 92),(R u60 Z2655 60),Z3756⟩,⟨(R (R (R u84 Z1018 84) u88 88) u92 92),Z2054,Z2850,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3963,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,(R Z2059 u103 103),(R Z2858 u103 103)⟩,⟨⟨Z469,Z4071,Z469,Z469⟩,(R Z1338 u92 92),(R u101 Z2317 101),(R u121 Z3041 121)⟩,⟨Z644,Z1531,Z2479,Z3304⟩,⟨Z794,(R (R Z1658 u88 88) u92 92),Z2674,Z3763⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4002,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1098,(R (R (R Z2143 u34 34) u44 44) u58 58),Z2906⟩,⟨⟨Z488,Z4105,Z488,Z488⟩,(R Z1389 u92 92),Z2367,(R u121 Z3150 121)⟩,⟨Z681,Z1547,Z2541,Z3384⟩,⟨(R u65 Z843 65),Z1818,(R u101 Z2740 101),Z3828⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4026,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1171 71),(R (R Z2193 u41 41) u44 44),(R u121 Z2936 121)⟩,⟨⟨Z538,Z4141,Z538,Z538⟩,Z1487,Z2388,Z3206⟩,⟨Z700,Z1583,Z2589,Z3570⟩,⟨(R u84 Z902 84),Z1866,Z2791,Z3868⟩⟩,⟨⟨⟨(R Z386 u88 88),Z4048,(R Z386 u88 88),(R Z386 u88 88)⟩,(R u121 Z1277 121),Z2258,(R Z2998 u124 124)⟩,⟨⟨Z587,Z4161,Z587,Z587⟩,Z1509,(R (R Z2458 u44 44) u64 64),Z3253⟩,⟨(R u71 Z748 71),Z1605,Z2642,Z3707⟩,⟨(R u84 Z950 84),(R u101 Z1940 101),Z2811,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3968,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1058,(R u121 Z2096 121),Z2878⟩,⟨⟨Z476,Z4075,Z476,Z476⟩,(R u28 Z1343 28),Z2329,Z3105⟩,⟨(R Z651 u69 69),Z1535,Z2483,(R Z3311 u124 124)⟩,⟨Z798,Z1752,(R u84 Z2680 84),Z3780⟩⟩,⟨⟨⟨Z185,Z4009,Z185,Z185⟩,Z1120,Z2154,(R Z2910 u88 88)⟩,⟨⟨Z492,Z4109,Z492,Z492⟩,(R u60 (R u28 Z1398 28) 60),Z2371,(R (R Z3181 u58 58) u64 64)⟩,⟨Z686,Z1553,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3425⟩,⟨(R u65 Z851 65),Z1846,Z2753,Z3833⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4032,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1177 u88 88),Z2214,(R u121 Z2940 121)⟩,⟨⟨(R Z545 u67 67),Z4146,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1497,Z2414,Z3210⟩,⟨Z704,Z1588,Z2593,Z3589⟩,⟨(R u84 Z906 84),Z1870,Z2795,Z3876⟩⟩,⟨⟨⟨(R u65 Z422 65),Z4053,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1288,Z2267,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z596 u92 92),Z1513,Z2464,Z3258⟩,⟨Z758,(R u28 Z1611 28),Z2646,Z3713⟩,⟨Z961,Z2029,Z2836,(R u33 Z3946 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3974,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1072 u69 69),(R u121 Z2109 121),(R Z2885 u64 64)⟩,⟨⟨Z480,(R u33 Z4085 33),Z480,Z480⟩,Z1378,Z2348,(R u121 Z3132 121)⟩,⟨Z659,Z1539,Z2487,Z3331⟩,⟨Z802,Z1758,(R u84 Z2689 84),Z3786⟩⟩,⟨⟨⟨Z284,Z4015,Z284,Z284⟩,(R Z1125 u88 88),Z2164,(R u57 Z2925 57)⟩,⟨⟨Z522,Z4132,Z522,Z522⟩,(R u60 (R u28 Z1410 28) 60),Z2375,Z3193⟩,⟨Z691,Z1568,Z2570,Z3505⟩,⟨Z882,Z1853,Z2771,Z3858⟩⟩,⟨⟨⟨(R u7 Z341 7),(R u33 Z4036 33),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1242 57),Z2220,(R u121 Z2944 121)⟩,⟨⟨(R u28 Z558 28),Z4151,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1501,Z2421,(R Z3232 u64 64)⟩,⟨(R u7 Z725 7),Z1592,(R (R Z2618 u35 35) u49 49),Z3618⟩,⟨Z910,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2799,Z3880⟩⟩,⟨⟨⟨(R u65 Z430 65),Z4059,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1305,(R Z2274 u124 124),(R u57 Z3012 57)⟩,⟨(R (R (R Z621 u5 5) u9 9) u45 45),Z1517,Z2470,Z3262⟩,⟨Z774,Z1635,Z2650,Z3719⟩,⟨(R u84 Z1006 84),Z2051,Z2843,Z3953⟩⟩⟩,⟨⟨⟨⟨Z141,Z3979,Z141,Z141⟩,Z1076,(R (R (R Z2139 u34 34) u41 41) u44 44),Z2896⟩,⟨⟨Z484,(R u33 Z4093 33),Z484,Z484⟩,Z1385,Z2361,(R u121 Z3142 121)⟩,⟨Z671,Z1543,(R u121 Z2525 121),Z3341⟩,⟨Z806,Z1799,(R u101 Z2732 101),Z3823⟩⟩,⟨⟨⟨Z289,Z4019,Z289,Z289⟩,(R u7 Z1148 7),Z2168,(R u121 Z2932 121)⟩,⟨⟨Z529,Z4136,Z529,Z529⟩,Z1469,Z2379,Z3202⟩,⟨Z696,Z1574,Z2583,Z3564⟩,⟨Z895,Z1858,Z2784,Z3862⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4043,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1270 121),Z2251,(R u121 Z2979 121)⟩,⟨⟨Z577,Z4156,Z577,Z577⟩,Z1505,(R Z2434 u103 103),(R Z3236 u64 64)⟩,⟨(R u71 Z740 71),Z1598,Z2633,Z3653⟩,⟨(R u84 Z944 84),(R u101 Z1936 101),Z2803,Z3885⟩⟩,⟨⟨⟨Z453,Z4064,Z453,Z453⟩,Z1334,(R u101 Z2310 101),(R u121 Z3037 121)⟩,⟨Z632,Z1527,Z2475,Z3294⟩,⟨Z787,(R (R Z1654 u88 88) u92 92),(R u60 Z2658 60),Z3758⟩,⟨(R (R u84 Z1019 84) u88 88),Z2055,(R Z2853 u103 103),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3964,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1050,(R Z2060 u103 103),Z2859⟩,⟨⟨Z470,Z4072,Z470,Z470⟩,Z1339,(R u101 Z2320 101),(R Z3050 u124 124)⟩,⟨(R Z646 u69 69),Z1532,Z2480,Z3305⟩,⟨Z795,Z1749,Z2676,Z3775⟩⟩,⟨⟨⟨Z182,(R u33 Z4003 33),Z182,Z182⟩,Z1102,Z2144,(R Z2907 u88 88)⟩,⟨⟨Z489,Z4106,Z489,Z489⟩,(R Z1390 u92 92),Z2368,Z3158⟩,⟨Z682,Z1550,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3385⟩,⟨(R u65 Z845 65),(R (R (R Z1839 u34 34) u35 35) u44 44),(R u101 Z2742 101),Z3829⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4028,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1172 71),(R (R (R Z2194 u35 35) u41 41) u44 44),(R u121 Z2937 121)⟩,⟨⟨(R Z540 u67 67),Z4142,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1494,Z2392,Z3207⟩,⟨Z701,Z1584,Z2590,Z3572⟩,⟨(R u84 Z903 84),Z1867,Z2792,Z3873⟩⟩,⟨⟨⟨(R u65 Z415 65),Z4049,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1279 121),Z2260,Z2999⟩,⟨⟨(R Z593 u92 92),Z4163,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1510,(R (R Z2461 u44 44) u64 64),Z3255⟩,⟨(R u71 Z749 71),Z1606,Z2643,Z3708⟩,⟨(R u84 Z952 84),(R u101 Z1941 101),(R (R Z2830 u39 39) u53 53),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3971,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1060,(R u121 Z2100 121),(R Z2880 u64 64)⟩,⟨⟨Z477,Z4077,Z477,Z477⟩,(R u28 Z1347 28),Z2341,(R u57 Z3106 57)⟩,⟨Z652,Z1536,Z2484,(R Z3312 u124 124)⟩,⟨Z799,Z1753,(R u84 Z2683 84),Z3782⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4011,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1122,Z2156,(R Z2911 u88 88)⟩,⟨⟨Z493,Z4110,Z493,Z493⟩,(R u60 (R u28 Z1401 28) 60),Z2372,(R Z3183 u58 58)⟩,⟨Z687,Z1557,(R (R (R Z2566 u34 34) u49 49) u58 58),Z3443⟩,⟨(R u65 Z853 65),Z1849,Z2764,Z3835⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4033,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1197,Z2217,(R u121 Z2941 121)⟩,⟨⟨Z546,Z4147,Z546,Z546⟩,Z1498,Z2415,Z3211⟩,⟨(R u7 Z713 7),Z1589,Z2594,Z3596⟩,⟨Z907,(R u101 Z1891 101),Z2796,Z3877⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4056,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u28 Z1291 28),(R Z2270 u124 124),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z597 u92 92),Z1514,Z2465,Z3259⟩,⟨Z762,(R u28 Z1617 28),Z2647,Z3715⟩,⟨(R Z969 u67 67),(R (R Z2035 u38 38) u39 39),Z2837,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3975,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1073 u69 69),(R Z2112 u97 97),Z2886⟩,⟨⟨Z481,(R u33 Z4087 33),Z481,Z481⟩,Z1379,Z2356,(R u121 Z3136 121)⟩,⟨Z663,Z1540,(R u121 Z2516 121),Z3333⟩,⟨Z803,(R Z1760 u97 97),(R u84 Z2692 84),Z3787⟩⟩,⟨⟨⟨Z285,Z4016,Z285,Z285⟩,(R Z1126 u88 88),Z2165,(R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58)⟩,⟨⟨Z523,Z4133,Z523,Z523⟩,(R u60 (R u28 Z1413 28) 60),Z2376,Z3195⟩,⟨Z693,Z1569,Z2577,Z3527⟩,⟨(R u84 Z891 84),Z1855,Z2780,Z3859⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4038,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1248 57),Z2221,(R u121 Z2945 121)⟩,⟨⟨Z573,Z4152,Z573,Z573⟩,Z1502,Z2427,(R Z3233 u64 64)⟩,⟨(R u71 Z733 71),Z1594,(R Z2619 u35 35),Z3619⟩,⟨Z915,(R u101 Z1932 101),Z2800,Z3881⟩⟩,⟨⟨⟨Z436,Z4060,Z436,Z436⟩,(R Z1313 u58 58),(R Z2275 u124 124),(R u57 Z3013 57)⟩,⟨Z626,Z1518,Z2472,Z3263⟩,⟨Z778,Z1636,(R u60 Z2652 60),Z3721⟩,⟨(R u84 Z1012 84),Z2052,Z2845,Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),Z3999,(R (R (R Z162 u2 2) u3 3) u20 20),(R (R (R Z162 u2 2) u3 3) u20 20)⟩,Z1089,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2897⟩,⟨⟨Z485,(R u33 Z4095 33),Z485,Z485⟩,Z1386,Z2362,(R u121 Z3143 121)⟩,⟨Z678,Z1544,(R u121 Z2529 121),Z3357⟩,⟨Z808,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u101 Z2734 101),Z3824⟩⟩,⟨⟨⟨Z290,(R u33 Z4020 33),Z290,Z290⟩,(R u7 Z1149 7),Z2169,(R u121 Z2933 121)⟩,⟨⟨Z531,Z4138,Z531,Z531⟩,Z1470,Z2380,Z3203⟩,⟨Z697,Z1580,Z2586,Z3566⟩,⟨Z897,Z1859,Z2786,Z3863⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4044,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1271 121),Z2253,(R u121 Z2980 121)⟩,⟨⟨Z579,Z4157,Z579,Z579⟩,Z1506,Z2435,Z3246⟩,⟨(R u71 Z742 71),Z1600,Z2637,Z3656⟩,⟨(R u84 Z945 84),(R u101 Z1937 101),Z2804,Z3886⟩⟩,⟨⟨⟨Z456,(R u33 Z4065 33),Z456,Z456⟩,(R Z1335 u92 92),(R u101 Z2311 101),(R u121 Z3038 121)⟩,⟨Z635,Z1528,Z2476,Z3298⟩,⟨Z788,(R Z1655 u92 92),Z2659,Z3759⟩,⟨(R (R u84 Z1020 84) u92 92),Z2056,(R Z2855 u103 103),Z3959⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483662 ok2483662)
