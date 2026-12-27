import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2471839 : Store4 := (node (node (node (node (node (lf 1204357) (lf 1441187619047669792) (lf 3473785) (lf 1204357)) (node (lf 14966595743) (lf 140752388325584) (lf 14966595743) (lf 14966595743)) (node (lf 8560118009301034123400) (lf 139104396091565) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9076653869361651925142) (lf 16846250171) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 1433759) (lf 114362498449544) (lf 1376296) (lf 1433759)) (node (lf 1581217) (lf 195720318328868) (lf 1581217) (lf 1581217)) (node (lf 12819226791) (lf 140203773485231) (lf 12819226791) (lf 12819226791)) (node (lf 12416639145) (lf 9445881521099197104318) (lf 12416639145) (lf 12416639145))) (node (node (lf 12147925139) (lf 16174948497) (lf 125356540198966) (lf 12147925139)) (node (lf 125906229436579) (lf 7584161895) (lf 125906229436579) (lf 125906229436579)) (node (lf 132503030849705) (lf 2023669) (lf 132503030849705) (lf 132503030849705)) (node (lf 12953493677) (lf 3178785) (lf 12953493677) (lf 12953493677))) (node (node (lf 101165808402568) (lf 16980353243) (lf 131956697071716) (lf 101165808402568)) (node (lf 127005875314855) (lf 15906726059) (lf 127005875314855) (lf 127005875314855)) (node (lf 12282405043) (lf 2007269) (lf 12282405043) (lf 12282405043)) (node (lf 69823216705583) (lf 3522881) (lf 69823216705583) (lf 69823216705583)))) (node (node (node (lf 13221666949) (lf 12953575585) (lf 3391869) (lf 13221666949)) (node (lf 8191210140627843104918) (lf 140752254009504) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 129205167038635) (lf 9298240007368016167084) (lf 129205167038635) (lf 129205167038635)) (node (lf 31339772813353) (lf 208915598884956) (lf 31339772813353) (lf 31339772813353))) (node (node (lf 3288604689) (lf 1794253) (lf 1409068) (lf 3288604689)) (node (lf 11476983971) (lf 9003056068993060733092) (lf 11476983971) (lf 11476983971)) (node (lf 62125695688749) (lf 13577312605488510992464) (lf 62125695688749) (lf 62125695688749)) (node (lf 1531963) (lf 141304358904001) (lf 1531963) (lf 1531963))) (node (node (lf 1220741) (lf 14832672917) (lf 1523770) (lf 1220741)) (node (lf 125905424130181) (lf 7047258153) (lf 125905424130181) (lf 125905424130181)) (node (lf 132503030833321) (lf 2007219) (lf 132503030833321) (lf 132503030833321)) (node (lf 16980123821) (lf 3178801) (lf 16980123821) (lf 16980123821))) (node (node (lf 981871590655615122) (lf 1810589) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1384489) (lf 68727060930661) (lf 1384489) (lf 1384489)) (node (lf 12282388643) (lf 16577781943) (lf 12282388643) (lf 12282388643)) (node (lf 106115691405495) (lf 3457381) (lf 106115691405495) (lf 106115691405495)))) (node (node (node (lf 1187977) (lf 15369609413) (lf 3539325) (lf 1187977)) (node (lf 1297054836638056464) (lf 15772475619) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15906218149) (lf 69826572574823) (lf 15906218149) (lf 15906218149)) (node (lf 35737953542185) (lf 2089087) (lf 35737953542185) (lf 35737953542185))) (node (node (lf 11879587985) (lf 15906513101) (lf 105565196386356) (lf 11879587985)) (node (lf 55528357437477) (lf 1612349146718330918) (lf 55528357437477) (lf 55528357437477)) (node (lf 62125695672337) (lf 132507057660081) (lf 62125695672337) (lf 62125695672337)) (node (lf 12953542837) (lf 17248952513) (lf 12953542837) (lf 12953542837))) (node (node (lf 12282159251) (lf 134154513055892) (lf 1572928) (lf 12282159251)) (node (lf 125906229436549) (lf 132506789404841) (lf 125906229436549) (lf 125906229436549)) (node (lf 106114751733905) (lf 2023603) (lf 106114751733905) (lf 106114751733905)) (node (lf 1135012671697289372) (lf 3522869) (lf 1135012671697289372) (lf 1135012671697289372))) (node (node (lf 10478164982626875768844) (lf 17114587355) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 89464347826477860678565896) (lf 132507057873125) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1387139475112755220) (lf 8389615675) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 140200686117047) (lf 3408241) (lf 140200686117047) (lf 140200686117047)))) (node (node (node (lf 918828892453707908) (lf 1884359) (lf 98967321215016) (lf 918828892453707908)) (node (lf 1319069) (lf 195720318353509) (lf 1319069) (lf 1319069)) (node (lf 12819243183) (lf 140203907735783) (lf 12819243183) (lf 12819243183)) (node (lf 101717107974313) (lf 140203773386943) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 7748434236364146507923) (lf 1712333) (lf 138550545711156) (lf 7748434236364146507923)) (node (lf 99517145063587) (lf 1908841) (lf 99517145063587) (lf 99517145063587)) (node (lf 97318524526761) (lf 9445818464106941382832) (lf 97318524526761) (lf 97318524526761)) (node (lf 12550840493) (lf 3383707) (lf 12550840493) (lf 12550840493))) (node (node (lf 10805747849) (lf 14967070875) (lf 1884262) (lf 10805747849)) (node (lf 100616656707747) (lf 16175145129) (lf 100616656707747) (lf 100616656707747)) (node (lf 8855234388183685070992) (lf 1728691) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 35738356244511) (lf 3522875) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 6375596059) (lf 14967087265) (lf 6375596059) (lf 6375596059)) (node (lf 128104984289445) (lf 130307900350637) (lf 128104984289445) (lf 128104984289445)) (node (lf 11437260579666835947542) (lf 16980599003) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 140200551833775) (lf 3375481) (lf 140200551833775) (lf 140200551833775))))) (node (node (node (node (lf 1335443) (lf 1441187618644951072) (lf 3539321) (lf 1335443)) (node (lf 14966579355) (lf 122060556337312) (lf 14966579355) (lf 14966579355)) (node (lf 8560118009301034107016) (lf 139104127590605) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9076626847213796245654) (lf 2072701) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 11678236816) (lf 127556637982856) (lf 125355600674856) (lf 11678236816)) (node (lf 12953329809) (lf 1603340847951945764) (lf 12953329809) (lf 12953329809)) (node (lf 16040583343) (lf 1144046262788374758) (lf 16040583343) (lf 16040583343)) (node (lf 12953526453) (lf 9445881518900173848766) (lf 12953526453) (lf 12953526453))) (node (node (lf 10537312389) (lf 1794259) (lf 131953610063926) (lf 10537312389)) (node (lf 99517413531813) (lf 7047274537) (lf 99517413531813) (lf 99517413531813)) (node (lf 132504104607919) (lf 2056437) (lf 132504104607919) (lf 132504104607919)) (node (lf 12953493661) (lf 3277089) (lf 12953493661) (lf 12953493661))) (node (node (lf 101165808386184) (lf 16980353243) (lf 138553766936676) (lf 101165808386184)) (node (lf 127005875298467) (lf 16040943787) (lf 127005875298467) (lf 127005875298467)) (node (lf 12148170915) (lf 2007221) (lf 12148170915) (lf 12148170915)) (node (lf 69823216705567) (lf 3547567) (lf 69823216705567) (lf 69823216705567)))) (node (node (node (lf 13221798021) (lf 141300197744817) (lf 3416479) (lf 13221798021)) (node (lf 1318945) (lf 15504023779) (lf 1318945) (lf 1318945)) (node (lf 1053937981860438178) (lf 8855504637150434525356) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 3825655861) (lf 1711436586065690716) (lf 3825655861) (lf 3825655861))) (node (node (lf 10805715081) (lf 1925325) (lf 138550008840236) (lf 10805715081)) (node (lf 8338730055520019054755) (lf 9003074083391570215076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35737416605737) (lf 13577312605488510992432) (lf 35737416605737) (lf 35737416605737)) (node (lf 11585104751532957909034) (lf 17249067201) (lf 11585104751532957909034) (lf 11585104751532957909034))) (node (node (lf 1482901) (lf 134155184259268) (lf 125356808634426) (lf 1482901)) (node (lf 99517413499013) (lf 7584161833) (lf 99517413499013) (lf 99517413499013)) (node (lf 106114751766673) (lf 2056439) (lf 106114751766673) (lf 106114751766673)) (node (lf 16980025517) (lf 3375413) (lf 16980025517) (lf 16980025517))) (node (node (lf 981886983818403986) (lf 16980353229) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31338833174565) (lf 62129722662957) (lf 31338833174565) (lf 31338833174565)) (node (lf 1482805) (lf 25233784888) (lf 1482805) (lf 1482805)) (node (lf 140200686117051) (lf 3539301) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 11342585993) (lf 1876165) (lf 3359103) (lf 11342585993)) (node (lf 1297071879269629968) (lf 15504007331) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 3288719403) (lf 69826572574767) (lf 3288719403) (lf 3288719403)) (node (lf 4362543157) (lf 1720444884832075870) (lf 4362543157) (lf 4362543157))) (node (node (lf 14027202705) (lf 15906480325) (lf 1474612) (lf 14027202705)) (node (lf 55528894308389) (lf 196819561537574) (lf 55528894308389) (lf 55528894308389)) (node (lf 62126769446953) (lf 9445818464107210014928) (lf 62126769446953) (lf 62126769446953)) (node (lf 12953542829) (lf 3416479) (lf 12953542829) (lf 12953542829))) (node (node (lf 12282224791) (lf 134155184144532) (lf 125357211287616) (lf 12282224791)) (node (lf 8412490009117514285188) (lf 15638257833) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 132504104607913) (lf 2056403) (lf 132504104607913) (lf 132504104607913)) (node (lf 1135009372759752860) (lf 3359031) (lf 1135009372759752860) (lf 1135009372759752860))) (node (node (lf 14832345237) (lf 17114587295) (lf 14832345237) (lf 14832345237)) (node (lf 128104447402149) (lf 139104396091627) (lf 128104447402149) (lf 128104447402149)) (node (lf 9002839869819446395028) (lf 8523833403) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140200686117039) (lf 3457393) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 148437157003280) (lf 15638077637) (lf 100066832859176) (lf 148437157003280)) (node (lf 12953329821) (lf 1603340847951945764) (lf 12953329821) (lf 12953329821)) (node (lf 16040468655) (lf 132507192058031) (lf 16040468655) (lf 16040468655)) (node (lf 12416639157) (lf 9445881521099734106334) (lf 12416639157) (lf 12416639157))) (node (node (lf 1220629) (lf 16174948557) (lf 102266795671606) (lf 1220629)) (node (lf 125905424130211) (lf 62129454243941) (lf 125905424130211) (lf 125905424130211)) (node (lf 106114751783085) (lf 9445818463007429755056) (lf 106114751783085) (lf 106114751783085)) (node (lf 16980074677) (lf 3162383) (lf 16980074677) (lf 16980074677))) (node (node (lf 12416458901) (lf 9224371956933029675162) (lf 1966192) (lf 12416458901)) (node (lf 127004935774371) (lf 16040960235) (lf 127004935774371) (lf 127004935774371)) (node (lf 3691421747) (lf 9224480056518695862450) (lf 3691421747) (lf 3691421747)) (node (lf 69823350956091) (lf 3277119) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 6375858207) (lf 17248788689) (lf 6375858207) (lf 6375858207)) (node (lf 128104984289417) (lf 139104127639725) (lf 128104984289417) (lf 128104984289417)) (node (lf 105015642742935) (lf 17114816747) (lf 105015642742935) (lf 105015642742935)) (node (lf 9371810785588483047582) (lf 3408249) (lf 9371810785588483047582) (lf 9371810785588483047582))))) (node (node (node (node (lf 10872832132) (lf 12953575609) (lf 3187075) (lf 10872832132)) (node (lf 14966579351) (lf 140752388325536) (lf 14966579351) (lf 14966579351)) (node (lf 1400875) (lf 130307497500845) (lf 1400875) (lf 1400875)) (node (lf 9076653869361651826838) (lf 1711436586065690716) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 1187857) (lf 127557309087880) (lf 138549740404776) (lf 1187857)) (node (lf 11208532131) (lf 9003074085041039229124) (lf 11208532131) (lf 11208532131)) (node (lf 8781505959783715651750) (lf 1080995317913796782) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12416622761) (lf 17249067261) (lf 12416622761) (lf 12416622761))) (node (node (lf 1286293) (lf 1728659) (lf 138550679928886) (lf 1286293)) (node (lf 99517145063557) (lf 7584161893) (lf 99517145063557) (lf 99517145063557)) (node (lf 106114751766697) (lf 2007267) (lf 106114751766697) (lf 106114751766697)) (node (lf 16980123829) (lf 3408169) (lf 16980123829) (lf 16980123829))) (node (node (lf 120407194820755) (lf 1810637) (lf 138554572243056) (lf 120407194820755)) (node (lf 127005875364007) (lf 9224444023324234498218) (lf 127005875364007) (lf 127005875364007)) (node (lf 12148170899) (lf 17114783975) (lf 12148170899) (lf 12148170899)) (node (lf 96111964126363120197550110) (lf 3391845) (lf 96111964126363120197550110) (lf 96111964126363120197550110)))) (node (node (node (lf 1122437) (lf 9445602264933327044768) (lf 3441021) (lf 1122437)) (node (lf 35736342749213) (lf 15772459235) (lf 35736342749213) (lf 35736342749213)) (node (lf 1417261) (lf 9298240007367613317292) (lf 1417261) (lf 1417261)) (node (lf 4362543159) (lf 208915598770268) (lf 4362543159) (lf 4362543159))) (node (node (lf 11879456905) (lf 1925339) (lf 100067638165556) (lf 11879456905)) (node (lf 1351717) (lf 1892455) (lf 1351717) (lf 1351717)) (node (lf 62125695672361) (lf 13577312604388730732592) (lf 62125695672361) (lf 62125695672361)) (node (lf 11585104751532957909018) (lf 17249050865) (lf 11585104751532957909018) (lf 11585104751532957909018))) (node (node (lf 12147925125) (lf 120960373522580) (lf 131953878499386) (lf 12147925125)) (node (lf 125906229502117) (lf 15638257893) (lf 125906229502117) (lf 125906229502117)) (node (lf 132504104607917) (lf 2023651) (lf 132504104607917) (lf 132504104607917)) (node (lf 16980025501) (lf 3391797) (lf 16980025501) (lf 16980025501))) (node (node (lf 1286173) (lf 16980353229) (lf 1286173) (lf 1286173)) (node (lf 31339370061861) (lf 68727060930605) (lf 31339370061861) (lf 31339370061861)) (node (lf 1387139475112869924) (lf 2056315) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 106115691372719) (lf 3359079) (lf 106115691372719) (lf 106115691372719)))) (node (node (node (lf 1384585) (lf 1613957) (lf 3383707) (lf 1384585)) (node (lf 12953329823) (lf 15772442787) (lf 12953329823) (lf 12953329823)) (node (lf 4228243495) (lf 132507192090855) (lf 4228243495) (lf 4228243495)) (node (lf 3825639465) (lf 1720444884832075838) (lf 3825639465) (lf 3825639465))) (node (node (lf 7674638256168252833928) (lf 15906611405) (lf 125356405981236) (lf 7674638256168252833928)) (node (lf 55528894341157) (lf 1612349146718330918) (lf 55528894341157) (lf 55528894341157)) (node (lf 62126769446929) (lf 8892402629997261095088) (lf 62126769446929) (lf 62126769446929)) (node (lf 12953542813) (lf 3482023) (lf 12953542813) (lf 12953542813))) (node (node (lf 100066162565266) (lf 778263) (lf 138551351017536) (lf 100066162565266)) (node (lf 1368103) (lf 16175145189) (lf 1368103) (lf 1368103)) (node (lf 132503030800529) (lf 2056371) (lf 132503030800529) (lf 132503030800529)) (node (lf 1564735) (lf 3522871) (lf 1564735) (lf 1564735))) (node (node (lf 2214846491) (lf 139652943790238) (lf 2214846491) (lf 2214846491)) (node (lf 97318121824393) (lf 132507057873069) (lf 97318121824393) (lf 97318121824393)) (node (lf 1499191) (lf 17114833147) (lf 1499191) (lf 1499191)) (node (lf 140200686117023) (lf 3482023) (lf 140200686117023) (lf 140200686117023)))) (node (node (node (lf 1302673) (lf 14027366537) (lf 102265856147496) (lf 1302673)) (node (lf 12953329809) (lf 1603340847951945764) (lf 12953329809) (lf 12953329809)) (node (lf 11745452199) (lf 140203907735727) (lf 11745452199) (lf 11745452199)) (node (lf 106115288719529) (lf 9445881521099734106302) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 12147925139) (lf 1974481) (lf 105565330604086) (lf 12147925139)) (node (lf 99517413499043) (lf 7047274597) (lf 99517413499043) (lf 99517413499043)) (node (lf 132503030849709) (lf 1007667) (lf 132503030849709) (lf 132503030849709)) (node (lf 16980074669) (lf 3260687) (lf 16980074669) (lf 16980074669))) (node (node (lf 101165808402580) (lf 1810525) (lf 2064508) (lf 101165808402580)) (node (lf 100617059377319) (lf 15906726115) (lf 100617059377319) (lf 100617059377319)) (node (lf 3959857203) (lf 16980549861) (lf 3959857203) (lf 3959857203)) (node (lf 69823350956087) (lf 3375425) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 10805829783) (lf 14832771233) (lf 10805829783) (lf 10805829783)) (node (lf 6789194545579406164104) (lf 132507057823949) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7010591510958326464662) (lf 17114816731) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1581121) (lf 3424633) (lf 1581121) (lf 1581121))))) (node (node (node (node (lf 11074183301) (lf 12953575601) (lf 3375485) (lf 11074183301)) (node (lf 14966841503) (lf 140752388227232) (lf 14966841503) (lf 14966841503)) (node (lf 129204227498147) (lf 139104127393965) (lf 129204227498147) (lf 129204227498147)) (node (lf 1515577) (lf 208915598884972) (lf 1515577) (lf 1515577))) (node (node (lf 2214731785) (lf 127557309071496) (lf 102266124582956) (lf 2214731785)) (node (lf 11476967587) (lf 9003074085041039229092) (lf 11476967587) (lf 11476967587)) (node (lf 1450033) (lf 1974385) (lf 1450033) (lf 1450033)) (node (lf 12953526441) (lf 17249067249) (lf 12953526441) (lf 12953526441))) (node (node (lf 12147925125) (lf 14698569875) (lf 105565599039546) (lf 12147925125)) (node (lf 125906229469349) (lf 62129454227497) (lf 125906229469349) (lf 125906229469349)) (node (lf 97318390276241) (lf 2007251) (lf 97318390276241) (lf 97318390276241)) (node (lf 12953428125) (lf 3522857) (lf 12953428125) (lf 12953428125))) (node (node (lf 837756402579759250) (lf 2072797) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1035923583082487970) (lf 1941613) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 12550856883) (lf 17114783927) (lf 12550856883) (lf 12550856883)) (node (lf 96114251522628260181950494) (lf 3424613) (lf 96114251522628260181950494) (lf 96114251522628260181950494)))) (node (node (node (lf 11342585993) (lf 1679557) (lf 3473789) (lf 11342585993)) (node (lf 35736342732817) (lf 15369789603) (lf 35736342732817) (lf 35736342732817)) (node (lf 11611234445) (lf 1957999) (lf 11611234445) (lf 11611234445)) (node (lf 3825655849) (lf 9445872513900345131228) (lf 3825655849) (lf 3825655849))) (node (node (lf 14026940553) (lf 15705260236) (lf 102266661453876) (lf 14026940553)) (node (lf 29140078370853) (lf 196819964199015) (lf 29140078370853) (lf 29140078370853)) (node (lf 62126769446957) (lf 132507191877809) (lf 62126769446957) (lf 62126769446957)) (node (lf 9224227823600260169882) (lf 17249050817) (lf 9224227823600260169882) (lf 9224227823600260169882))) (node (node (lf 10671546515) (lf 134155184259220) (lf 138550948364346) (lf 10671546515)) (node (lf 125905692565637) (lf 16175145191) (lf 125905692565637) (lf 125905692565637)) (node (lf 132503030833297) (lf 2023635) (lf 132503030833297) (lf 132503030833297)) (node (lf 16979959965) (lf 3473717) (lf 16979959965) (lf 16979959965))) (node (node (lf 18143888236565) (lf 1826911) (lf 18143888236565) (lf 18143888236565)) (node (lf 89464347826477860678582308) (lf 68726792429613) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1387139475112869908) (lf 8523849851) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 106115691372703) (lf 3285391) (lf 106115691372703) (lf 106115691372703)))) (node (node (node (lf 1155085) (lf 15369543813) (lf 1277980) (lf 1155085)) (node (lf 1319071) (lf 59930430971941) (lf 1319071) (lf 1319071)) (node (lf 7449600047) (lf 140203907735787) (lf 7449600047) (lf 7449600047)) (node (lf 4362543145) (lf 1720444884831944766) (lf 4362543145) (lf 4362543145))) (node (node (lf 10134659219) (lf 1712209) (lf 131953475846196) (lf 10134659219)) (node (lf 95119098552483) (lf 9076870068535266394278) (lf 95119098552483) (lf 95119098552483)) (node (lf 91882494582086001678942224) (lf 9445818464107209818288) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16980123835) (lf 3547567) (lf 16980123835) (lf 16980123835))) (node (node (lf 10805764233) (lf 14967087323) (lf 1867876) (lf 10805764233)) (node (lf 56628540153895) (lf 15638241449) (lf 56628540153895) (lf 56628540153895)) (node (lf 132504104607889) (lf 1859795) (lf 132504104607889) (lf 132504104607889)) (node (lf 35738356244535) (lf 3359035) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 4228128799) (lf 14967087313) (lf 4228128799) (lf 4228128799)) (node (lf 97318121808009) (lf 139104127639781) (lf 97318121808009) (lf 97318121808009)) (node (lf 11437260579666835947558) (lf 16980599019) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 140200551866551) (lf 3359091) (lf 140200551866551) (lf 140200551866551)))) (node (node (node (lf 1433745) (lf 127557309087940) (lf 105564391079976) (lf 1433745)) (node (lf 1319057) (lf 195720049893412) (lf 1319057) (lf 1319057)) (node (lf 12819226795) (lf 140203773485287) (lf 12819226795) (lf 12819226795)) (node (lf 12953526455) (lf 9445881521099733975230) (lf 12953526455) (lf 12953526455))) (node (node (lf 1220755) (lf 1712273) (lf 1490998) (lf 1220755)) (node (lf 125905692565667) (lf 57731273498665) (lf 125905692565667) (lf 125905692565667)) (node (lf 106114751783081) (lf 24831279154) (lf 106114751783081) (lf 106114751783081)) (node (lf 16980074653) (lf 3522845) (lf 16980074653) (lf 16980074653))) (node (node (lf 101165137297544) (lf 1810651) (lf 2080894) (lf 101165137297544)) (node (lf 127005338443943) (lf 16846266603) (lf 127005338443943) (lf 127005338443943)) (node (lf 3959873587) (lf 2072821) (lf 3959873587) (lf 3959873587)) (node (lf 69823216705591) (lf 3408193) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 12819112095) (lf 17248788641) (lf 12819112095) (lf 12819112095)) (node (lf 8560081976655523119240) (lf 139104396091597) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9076653869361651925158) (lf 17114816699) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1441187619047669808) (lf 3449251) (lf 1441187619047669808) (lf 1441187619047669808))))))
set_option maxRecDepth 524288 in
private def p2471839 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xafe0dc842a843f0afc270418384260b5410f402b80be01740158182837b0d842854171837a10a208ec0b7027203f2048c0d50239009e0138090825704ac0b842f9816611da0c2c2f906f1040607081850201085e10b80cf06f1121e0088022870f121c1c34505842a0932125c20f045d00261258009049d0806109824c83af076c100418d831a075c0ff44fd858a13e2234c2ed070d0f9612e83ee877705840cd817284570af411541fb872207ea1bbc3d309f90d361bb80ee8697064c186c50506d50c261ef81fe84570dac1f283d68423067c0c04091877602420c4c18908d1058e184822b0619048e1b08162823f0a2c10840c586960d3408f812305c9011e02380c502e5142e109825087170fa41c5450980aa0182153c34d06820a9a009c151002512d605a82eb0a11118625a846086b3091405c835902e511d617484750a15133e0b484ce8a1b0bb425e450b85d2142615d829a8a0f0c4420383d305760ac2081c0150205004e009810286a304cc0c881fe82fb0d440be4185834e054409f81ed0046014c0c2449380a2124a072c36901c9141623684bc8a070684029806080fb018c03e805e8a030c5414882b689730d8425c43ed87da0fe227fc40b09c10a661748298896f02cc151c2a3096e11d227ec2bb09f50ad615d82b489f70c4415744f9831a0daa261c04b049d098e131824e891f0854261447f85d60caa234c15b08fd0a7e059829e87930124247416382e6058c129415586b2093a08ec3d30565042e21d8371088902a608e80a9021505060aa8140853311a414c41e982ce07a20b7c3c902dd03960cf81ed02fe060407284c689ef07b4106449b816204b4175849a868b0d8410982a9068a0d5c12844f5897a121e243832a88eb11d4207838686530e1c243832889c30bbc1f141d984de138203ac1d9040201d40d6439586d20a4c07182b68557077c1ca428f851e0aaa279c2cb053507360e6841689c705740d6433f83b60fca189c33f02be10fa180c301085107861b981e106260e52264c1db072d0a9618883928423084416682a482e302bc0b8449785b60c92234c497065511861b9841586220e521fac30705f608ba1f9c12b03fd0f8e058829a865b04b4196434385ce0a6a0acc01d02b1051e1a18353049d04e60a3813887b70d84234437986c20aaa12dc37904b50f1e1f183c687b30fd41f9425b8486096a1ebc2bd053505e60af8178877f06741df43bd85a2138a123c3610991006e1de801a83cb0f6c0f2414f85920b2c230413d87c60f6208cc41507ad00c60188118809f053c09e80228073013c1238038820f041c0554305860a0be4117440588260fe21f6c41507da0aba1e0c01500c50eee00d83bb080a0f0215ac31105690fbe1b7838887b70f6c00d43bd87de0ef2278c195084113be11a82db045d13b60ea830f072913ae0ca84e483db07bc0f6802289d3062c0ca841a89bb136423b4499846a08ba1ffc15109310f9e00e800f09b90e8e007803487430e8c1a583a0854310341ff83e70541139e176845a89cb0b2c1b544e386820d1406f831b056d13861b7839689bf062c21e44dd80c2136e031803700a911ae0ce846a899b0b6c19c449b857e0ddc2664347869e092a12dc26304b5060e0c181810242126a129c36302e60d64128424d849a0d1c12944d9867a0e2c1f4829a89af0e1c243832c89ab052c09d802289470a641f4c4a307d1134e174838689a30dd422f43c587ca0a6a1bbc2a308160f1202bc05701f9055e24f837706a60d0c0ab44cf81b205fa266c2bf01ae03ba265c09d02a2069c10641e78036079c1edc3bd07de0f6a264c28b04260b3415440c986c2032410b82a8898f014c01141dd83ba07fa0a0c14100451316178828d0549130e024825082af09b4107824a8287055c0a1802289830bcc17f822e897f05740b644bd86de0e1a25dc373035512de19e829f079e05b20a2c145096d05e60ef81788973084c15244b7816e03f209cc1390045127e1bb8379045d0ed61da849e896b104c20344b38202029408141e983d20602258c14102010f261e6836a82e3080c1e48170895f030c0a48102876b0fa41b583b5080112b61b782ef070d12ae00284a9807e129e1228250894b0f7c10144a387ea103a250c36104260aa224fc2bd053d12761e7829e88d7037423581ed06a30d440c241198232126e03f802288d707b40be43bf827e037408043b7876e0efa1f2c46b07c9126609f8022892f0fc4205c40b07c9125605d80048903090c12743e186c20d5c147848f04a10f7e1f0848106d50f261e483de892700fc02f449185820daa247c03f000912361ff83e68917068c0d2841e8913077c1cb448788120fc21eac3b707a9104e20a841287fb0ffc1fe4485848a00120b1c21702ca058c002448381820344002404d8082013400243d1876e0f421fbc03f048a093a04ac095013a008a1dcc0b502d90cfe1dc83f7067d12061db840288ff02cc0b6447d82ba05ba23dc3df0813102c2044479819602f400243d3882a0fb2001c41507a50006000800301a511de0b6829b079f0f3c23ac3f507d111ce1db83e084db098c136822e87670fec1d983e5053111c61b8838688df0e1c1b5846d881211ae20583fa879b0fec1e4c40b079904de00d8137077610141e440b98172031400244698426092a233c0b90009) (ReplayFast.packedGroup 6 0x10a20a4c1490851052e0a58428830b071c214416d82da0daa091c1b90851031e0638122820f0a5408340cd819a012c1098217030a06f41bc403780c200dc03141c1838210a205fc305017d085e1b08357091e0e2a05fc36106f2085c05f84aa841708f41d68267009612dc1408263012e09d2077c0ef085106060d1804b0906094a09bc2c3031e0fb2089c113026d024e11e81808037006c1e18092840f0b2422b41f1847a05420e4c0bf085106f60de8201048612620d9c29300090666176832a832308f41d38280830312e4143414d829a10a20bdc1b3085105560e48428824b127c1c74117832210ea081c117056102ae1b980aa82030b1405ac2eb06d602d41e240df81be03f207cc1a30096004424440f588f60ba416283b281e7012c0d283c0808f011c05cc34902a90296122836302c2066405c80a481cf141c23340d188c20b2a053c28d05c9025616c8094813b0524081402b83360584015407f80a600840cd816106c601fc04e80a5809605ca03fc04b00fe014c0cd805c813b05f40c080e70649025600a822480df100c1e8847307f204640c981d7012a01bc23e409586e6076c2714007802a001a02bc241051100660f8845e800f068400c83bf012a0274003800500a20182003c019077e015c0038100813b015c0d080a5040e12ca00cc057034203d400c80d1043208840d08493014208fc0f684eb04f606b421340198342124c16c805701e603e4005821b041e029c05b80d10342028406e850305560114144828300320eac13a809d045a07b40118319024903d600380dd8142018a02bc1a100ae0374030836900ae082c0d0800f01ea13da06ec36901ba082c0bd436984160684267820787fe081c1b4417b80a605ec265802280af12c402b44eb8342083428183fe8417082c06e84eb0202014406c8049000913ae10580dd012a0684263c01500c1040604a81a10202131c02e420b8342082c00a80fc899f068407e8057001e13da0b7c18b02dd12e604f8097004512de11e8288896b099c1fb4333847a0cca258c13f0129125e1d8849581420832244c09500c511be16c823d044d0d9606f84b081c30b440708364871f0d7c133838e84d709ac1c7446b831e0dfa234c2eb07650dfe162836b07f6102c1bf420383b6080a042c0850509089611e822486770b6419d445982820ce2202c04b034601721f0c24304be0f6a1eac265079f097c11743c784e208ba184c30907f1039e05280e6877b07540ef842d033e05fa11dc23b0511056601081588747065c1b5439581420172166c2cd051612e219dc23d06750c6e14082890102028c011814306360ce20a8c0a1051104561b7811480f30dcc03c4057834e015a080c1a70201027604e815086870654164836b07f6102c0598343071d0e361ae8303023d02ae0ef80aa8717084c1f042c785d20b1c25b4057812a037402b846a82070b6408142d382c206640b94101813a133a068c2d3002a0402060c355042101c610c80d0808301c402080c086b70a4c192816906b5082e0d3820b07fe0da6029817c82ef0c440c58177080a12421a3c0e3068e13b40bf415182a20e8a0b1c10d02c501c60388458855b0ab424b40c1818211620b2c16508b10406080845886cb140422c40e581ca116208fc11f08b10d1e1ca8458868b0ef422c40df81be116206dc0db08b1038e071845886370c6c22c431f863e116218ac31508b10a4e149845881c3038422c433d86ca1162168c2d108b10b4e1698458864b0da422c42cd859a1162167c2cf08b1039e15680e686470ab419242b7856e116218cc2ad06450a4618c8458851b0a4422c428b8516116210cc2ad04310616066828d030905be0ad816e865b0b0423740af89d60f3405742cb86e211a2155c24900c5057e1fc815f06d50a5e176832c851f0dcc244401d803a00b4284411585de11ba078c4a3095903be182828e804f0f1c23981ff01de03c403b8115004d05b6236838c815f0b2c0ca80af05da05b419e846e843f087c177838a83c705740c9816e835b0d041a340c9868a0b5c0648494835712d41e784ae82ef0dcc155415f8796101c14b816c8157057c09e83d502ee06ac06a80aa80f3078c0d68079072d12be0ae83b8876b0af41da447b858a0daa123c229045a0c2a087c10f035d01c62418246802f005c03843e388f60e321bfc2eb07c5013e027833686270dc418942e386fe117a054c2e301510a5e14b84bc84070b14101447f834a0b6423f41cb839610a2250c2d906710a7e164829e88ff005425742a185de12b405a82a085770aec188847e88cf0dbc269434584260b5c25084670689141616c8141096513860248504861311241b98312833b121c1104191837610b2080c369020104ae0c8812a8203067408040c186c20302101c12f061104d609a808f04050fb61f6836a8187030c21444cf801e018a23fc12f08fd11de0c98432889f065c2104427899e001215fc2bf089e072c21342bf83760afa158c1150561030610980c1048d119e02483e082cb02dc06d80fe807b059401e817284c70d7c121826286b30d8c1ac4047834a011a157c2bd055d002e005800488570b241b54223831e10f202fc1610342005402f804780960d8c0b9804708cd017e01e805100bd0416174846e81a3005410982d7044502ae08280aa81830344060848504a1)) (q (ReplayFast.packedGroup 6 0xa1404b806681ef04940be4087810e0a22070c29505e609cc11340a9861e04dc14840a7815205fa014c0a708a2000c22b816b08ee00a2053c16b01ee114c053819505a2038420f40a7862a0dac15c82c9083e0024053845481ef05ac23b84570856000c1b582b9062a1084053c23d054206e40a4833480530fec20484bd05ce102c2018315095a029c14f832700521122039c0a100e5003e17280a1001e07cc106815307fe04fc07d80f704e60bcc1568323054e094417d41138032090c17a407581ea116a032c06502c5017e0ca828d079a10aa026c01905ca0832001c00308b900a60ae837303b611cc1e8813d03ae07fc03a83b9097600a408940038006002422d804d022e017c0b84117809a002422d843502e201be23b82c508d20daa026c00908b611dc026805f086a080c217405f816a115a026c4570012116c23b82c506d610cc0e7806f0891000e1b1845d0006061c227804b06b2099c127400388ba053c026800908b606ec0e5844b025e076c1b981ff07ba000c209839704aa05e402f8440809b002422d82c506d610041ec83fb0816100c239815706c605ac0e58203057604bc17581dd009a045a0f8c2c508b5053e22e81cb001206ec210814f03e20f7c19f41f188960dfc226409581061192043c065050e0cdc12b827505350196004845d00bb017403282e704ba0dbc1c2840d07fa0dac12f8235023e021c13182190129021e173836f070a10341fe836b010e047c11781b9038610cc0eac2a108ad070e00a81a501e6070c25c4087823e081c114842280cb097c277825f05e208f40828499060a0ce403281b905be002402e82e7010e07540f8822b08c507c6161830683ab08f40828339024e0b740dc82df05ce09740048271056e0bd406a81d506160b24231845307c607c2185c1b900ba0b9c004830708c602c41a6430780ba0b9c12e816c810f041402e82e704ba00241838087084a108c114816c860f086404a8420860b0b3c16c849903720bc402e82e70842115c115c0b1045507e612181f905e90a06121828085e30bc424c42e185ce0c3213ec1a3092d020e004845c80bb017416d808280bb09f402e41f383ea07cc01142d188ee137a13ec18705b209f4124c01507820924237427d812e09fc13e8458810f0b4413882fd05ea09dc0438458810708d41e7407387620a1a02ec421030e0c040c7843f01420ec411a800903de125c113814d0662014c143805d04ae020c039804b045e06f416f82e102ce06ba0f7c3b1014200640f681ef04820a1c12b82748603113c228417d8486006417d4065828607d413982f2807308bc0328038823b13a421940d981b2005408e80fd00a6140c018817c85ff0b3c199428183ee0bd20dfc1cf037e12bc22341df861e0bca021c00d0086018a068c1df01a1071e18782fc82830504250404f8372013a040c23d096e0b641408081024a0504266824a80db01b40e341bd80da06f2034c06d00d1019e036806680d701b403540438086105a039c073082d06fe0df8416836b06d420b4275872209d217ec39b08bd0bee1cf845e85eb0e7422f42f38742117a139c27308bd0b961d5845e85ab0c7c22f42d38642117a0fac1f508bd07ce0f9845e83f307e422f41eb83d6117a158c31d08bd0aae18b845e85230a4422f429b8732117a0fbc1f708bd0a561d4845e84e30cf422f426186fa117a128c37b08bd090e1b3845e84530b24210420b832e13920f8c19707e5029e1c080a681df0d8407741c385a20d920c9c35f0969038619280e0832310b405a843c82bf002422d412b869e0d0426140c9842e0322092c27108bd04261d2845e816b0b140c980b4814f04240534105874e117a06ec24304be093a04fc011013e018a05ec19f01b900061b181a30001022e0e18416807b00f405e825080b70dbc264815d0826057a02cc2c50209002600483ad052a09840f84009832210cc2288295075a08a4092830104860d7c13083f70902002400284b70076016c02c808b012e04ac2828420832306441054295875a1304149c157071d098e15e82c3084506461ba826305fe0a4c1e3826d03210a4e179837504c503be10983e101dd089e0a1849681a70c941b1804b02c2066c01583bb068e0144069800b001a089a00ec0370039026604c8416808b011420b4185830a105a064c361042612a4064426984d2105a013c4e5094a009c20141cf839e105a04dc09b082d0a3e147842e851b112405984be84f707f40d3848b083106061d7838e81f3084c1b0804b094e060200fc01f01f1098e1d2838e84a7052419d41c9876207c20c1c2e909a60fa427940ef839203ba08fc23d06c20b54109818307c21314117821905fa047a065c2b30842035c21f40a580b60a22026c0a506b60a6c02680ad05a502f606580bd090900f605e800a8003000401e40cd819a10a205fc0bf0851091e23c8428821b0434123409d813a10a2027c04f085105660868158827304e4214416582ca10a2000c10d0001043e0878428820f041c21440a9821a02a2122c47f0851047608e8428845b0fd4214422589aa10a20a2c145085104ee09d842882130424214421b85f610a20e9c10d0615073e0e7842881a7043406941d1860e10a20e3c10d03a106f608681d283730bd42144111822210a205bc0b7085102f605e84288197032c21440cf819e) (ReplayFast.packedGroup 6 0x402011c0a1098e021404a402188b6115c0118001005e00841d884ad080e104c050836f047a0724143825d04de0e4c18780fb043e1082010c02f0002008c22b8229004e107c016836f004208f416784ad080e103420983fd01a6088c1b5402f8042070c016c457057a115c01182ef01e20002013c00108ae113c08a4023803a00840e2845c804310cc05381d500010076000800308a1002e259800a8013008c2438034800300240108001004e0b9400380a104ce0a1413980948013009c0508001038a10cc27884570002009c0db844902aa0084004804d05ca13440be82730226046c0118033061e00b425783cb07a60a2413682af00dd002601382e500021344016815500420024050820d02b2099c0c9801d051201540118061023608740d682f4805b00040138021003207d40f9820905ca099c0c9828900aa00bc0304021804e069c013819f0002009c02784570042068c0c3800904e206dc224802d088606ac2164021804e0084000804f09a20b9417a80090302099c04b82db03a5013e0008155004d00b60c38009005a057c0c3849b035609ea016c44d0936107200fc1f108ad000622e801f0002009c016845b02a6125c01381a7000100b600f8001004e115c172802d092a0b94162812707fe09cc179830f053100b617482c5030e01fa00fc02703e6000400c80a3003d00861028026803f069c1f3400188ba1084013802d0002115c00f8021009e01940348243033e011c0b0821100a6089c22d4069885a110c0d1827d044e0384139832f00e5019605882c905de05ac0ca804709ba0974034404f81620b2417782e5015e04b427f83f1052e0cac11b830f009e044c1b68182809f0284172842d03620a2408583d508ea01ba010c01f005a009c00082e500ca01b4027819f011610dc010822680db115c05882c905de065415140698392110a032c457005a02c401380af036a022c21783710305013e045842c803f000400f8026805b0004013802d009e1172016c2e50836090c00c819f014200b2027c001004e115c0e08065009d019e216806d086d013e03380a105ca013c179828500d2067c0be804d06aa09440a5813b029a0c8c072406988860aac1ea404f81420b941398125044a08340cf844300d2013a036c14d022d019e0e080a105920b941748067030e065408e817b009a10bc093822506e209cc0ef838680cf0ba40e080a105ca0b1c216819f02f60134217814b044a0dc419680e504e60d540be406583d60064085811d00b20194221401f803210fa000c45d084201b400f8457031e009c1bf8087000202a407081a30865000601380a102ea0b9421b8067000210141398054803f01b422b818f0592009c0f9807506fe019400f843680cb07d40a18064810f0b240c7807585de056c17c406d80da1172037c27104a20b5417a406d804e07040ba802705ca115c08e80f50142116c0a6806500d201b4179828505560f3a036c02705ca01a4092804f845e013c25b406984ca08ea032c0a105ca07d403281f280cf0bcc142830f04ca097c09b82d5045d0196120808680c708fc0a8405d84e6077a023c2e50142067c00c820d048604bc0de815905c6059c0f4809301ee0144034403184e60222016c04d044a09cc02980c102f90076016801c804f115c013845100620174031800908b602d413381930866012c023406389a204241c781d1043605c4033405d8012116c0e781cd00dd00c6228802708ae00c4219806d08a200c423b845d004e115c07a845b020a0172018c02706c606940258359002a093c03183d5097209fc13c825105a60bcc17e80310242031407e8065022101b605a845b020a01d40364067845e0494033825a80db08f40364095802a136c263407f876611ea036c0210281019e133819300cd009e210845708a2009c227806d00fe057c2288027089e01b422b809500ff0d8c02580dd064e01fc05284d102120e3c1bf822c814b012c1b18445048600ac1dd8051029e091a03fc13309fa11ac2018473031a0afa036c45708a2009c03680a680eb041415582b109720f5425b406d8592113c099820b06fe100c200847307b201b422e84d10212099c1af838f06860b9c116842d0656049412181c680db04cc164818d00da10bc0b8843880db02cc24e8188804f11440138457089e01fc036810500e901b61b1804b01ba0e0c036843f059213e41fc83fb09fe048c189844880db012c1b18243005601b41dd8051007901fe228844f08ae01fc22d810508ae0b241b5840307a2057409f843f027a0a4410c80a482bb0a34219413f85920dac20183d1031210ca03fc44f01e901b60258161033601fc121802b00a201b40348092814f057c22e409384860b8c09e81f7014e06ba01ec3630079013e155827304ee013a010c0210125026601182d303f1009e1808457013204fc013841f084a002422d81cd016a1062013c0990106115c09f80b1059205740e6845b05d60a7401383eb08620f440df415d88ae04fc04c814f86fe119209fc099039e1172013c133004d026622b807504d2026408284b6827b0b8c14040818492072202ec253002a0174040846e825f067c11381bd00a607a208bc19f092d03ee11e82cf05fe017418d409384e6024a052c23d04860b8c0fb828105f60ac41558273024a092c0ce4097846608c4052824c80cf))) (q (q (ReplayFast.packedGroup 5 0x9617b800080470aa400040218176000200fc303000100761ae80008037084c000401785ae0002008c3610001002e172826101ed001e020800080070324000c0010022000c22b82c90016001c2288015874611b41f2400788ae0b24003845107460fec205829f0865001e0008457000e0d8c02583f7017200f40b981230776061c184842a80230074005c007030a0054008800703820284001845702ea05ec02f843700ce0ec4005401580020054008800308ae0b2400381c101d204741b583f908060fec21f841307a210240c4843707ca0ec400381c101420004142817b04de0a3a00ac011000e020c00a40118006115c1648001000e0704074802306de0ba40108027003e10bc0cf800908e20164203840d07a6104c246802904be09941178011017a027c006800502d200b41eb80e48023001c0e084570006008c010800101d20b241748027003e10bc238840707a6104c206848d0052097c132822f04ba078420883b702320dbc02c80a103fa00ec1e48169005a0f5c26c80e500f200940a58011047e006c00b8034805b05a4003800108ae02b40758107056a038a014c19f0012115c1748001000e0704050800309c200140b4802d07ae039419280e3047e00a2016c16900020dbc22b805905d20b2405080eb01da0ad426b832501c608dc014c3bd03b20a0a010c195058d007e08e830c802b05542324009807e01441ca400388420024003800108ae005400f82c500060dbc1748021061a134c0c384070052012c06180f300fa12e409c837701bd00a623b84308043000422b801f058a000c17480288007115c000801f058a001c001802108aa099c0c984e1000a02dc0168447005e068406c402f800a05ac21e82d102de05dc1b5803b0366100c05c80aa805b001c0b8401f8142069c1e08015000e000422b80230792007c0a280d501cd00a61a58450804f001c0bd4023800e055422e400980121082005c1ed03de015a004c0a708b6001c00084570292008c0058245047a0b6400a846f041e08542288477004e0594002803f005a00a4117825f090202e40a38345007212e40fd8283001209bc12c805b021e1122016c45b000e09142194027857a0ed41b580ad07f2024407f400b800e116c0a481a105b2005404e8493001611ba011c45b034e0284040402188aa072c218401f81b60512003c4570002001c1b7802109a60bac193801f0945001e22e8007038a0072003c4330042115c003819506fd001e01384570042008c00e8021064e0004003819f014210941d782670526018c142810d03da09d40ac820c8047064420d8445075e099c08081870045009e01084570316) (ReplayFast.packedGroup 4 0x3405e8221009208dc00282ed06510036003800f005a05d400582c106220dbc00081fd001a0014176850d09ea101c098812908260a9420a81bd00f6008a002c187005a002402d8004801f001c02a801b001612441fd84090a1a016c00783ef00b2097424280268017018422d40018116117404d806108b60614176800100260b9400580308027001c160809b06de0c4425e8329080e08dc20982a504de09a41414001887e001c0c2806108b60b0404d802905ca06d40198187023a062c0218001002e10bc01b82cb000a103c01084b307b2004c09383ff03e601740cc4033800e12441fd840905961122014c007030a018422d82c101a206d4217818b005100c61348027050a0a241a98273047208fc04c822e805b000c08e402b844a01ac0298030803f0eec0158051005900760ab801d003e09aa003c03500661174003800300c2116c0578420806700cc00d803d0081001e0038432806b00fc01e8035004b0094117402989ce0c32011c1a903c9003e008802300520ae41704001801e0002030c11f0001017e07c800080b703bc0004059819e000202bc0c70001015610b8000809f03340004041817e000201fc2cd000100f61f08000807301c40004035871a0002019c28b000100be1008000805b120c000402986f20002013c3db0001)) (q (ReplayFast.packedGroup 3 0xf4c095801f0195003e02780048013012c0044005800e000423b80050076011400182c3001604cc21981e302de082c25283f90806023404783d308e60d4408184fb03cd00160068003001600bc22e8007000204cc23b820b080611cc0ff82c3094a01dc134813504ba0fec20483f907a600541c482b301ae0012006c267005d000e00184208013069402b4005800e0dc408181e68003114400083af003a055c01e80250301000622e805f000a001c0008039007a0024016800c801302840cf80190012011c026817b00550036003803900c2116c160836b07f20f4c0654005800e002c160831106de006c10c800f005a) (ReplayFast.packedGroup 1 0x14025800d000211740038003032e003c002800900160b04025801106d60bb40b683f904ba))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471839 : (runProg 5 (evenMask 217) (s2471839,get4 s2471839 0) p2471839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h33 h44 h58 h64 h94 h107 h124
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u43 := (R (R u33 Z4087 33) u107 107)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u42 := (R u60 (R u44 (R u43 Z2226 43) 44) 60)
  have u48 := (R u60 (R u44 (R u43 Z2229 43) 44) 60)
  have u36 := (R u60 (R u44 (R u43 Z2231 43) 44) 60)
  have u12 := (R u60 (R u44 (R u43 Z2233 43) 44) 60)
  have u59 := (R u60 (R u57 (R u43 Z3002 43) 57) 60)
  have u76 := (R u33 (R Z3946 u12 12) 33)
  have u100 := (R (R u33 Z4079 33) u36 36)
  have u106 := (R (R u33 Z4085 33) u42 42)
  have u112 := (R (R u33 Z4089 33) u48 48)
  have good : Claims4 f s2471839 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1629 u30 30) u64 64),Z3862,(R u65 Z21 65)⟩,⟨(R u71 Z740 71),(R u112 (R Z2482 u108 108) 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1021,Z2794,Z1021,Z1021⟩,⟨Z1390,(R u121 Z3149 121),Z1390,Z1390⟩⟩,⟨⟨(R u71 Z330 71),(R (R u100 Z1866 100) u108 108),(R u33 Z3985 33),(R u71 Z330 71)⟩,⟨(R u112 (R u76 Z803 76) 112),(R (R (R Z2566 u34 34) u49 49) u58 58),(R u112 (R u76 Z803 76) 112),(R u112 (R u76 Z803 76) 112)⟩,⟨(R u71 Z1172 71),Z2847,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z1428 76),Z3261,(R u76 Z1428 76),(R u76 Z1428 76)⟩⟩,⟨⟨(R u106 Z476 106),(R u112 Z2057 112),Z4044,(R u106 Z476 106)⟩,⟨Z899,(R u60 Z2652 60),Z899,Z899⟩,⟨Z1215,(R u121 Z2930 121),Z1215,Z1215⟩,⟨(R u94 Z1537 94),Z3469,(R u94 Z1537 94),(R u94 Z1537 94)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R u112 Z2358 112),Z4154,(R (R u76 Z597 76) u108 108)⟩,⟨Z952,(R u101 Z2736 101),Z952,Z952⟩,⟨(R u121 Z1265 121),(R u121 (R u106 Z2980 106) 121),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1568,Z3619,Z1568,Z1568⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u94 Z1635 94),Z3874,(R u65 Z70 65)⟩,⟨Z754,(R u112 (R Z2487 u108 108) 112),Z754,Z754⟩,⟨Z1058,Z2801,Z1058,Z1058⟩,⟨Z1396,(R (R (R Z3181 u30 30) u58 58) u64 64),Z1396,Z1396⟩⟩,⟨⟨(R u7 Z342 7),(R u101 Z1891 101),(R u33 Z4003 33),(R u7 Z342 7)⟩,⟨(R u65 Z849 65),Z2591,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1186,(R Z2880 u64 64),Z1186,Z1186⟩,⟨Z1447,Z3299,Z1447,Z1447⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R u106 Z2161 106),(R u33 Z4051 33),(R u106 (R u76 Z481 76) 106)⟩,⟨Z906,(R u60 Z2662 60),Z906,Z906⟩,⟨Z1221,(R u121 Z2934 121),Z1221,Z1221⟩,⟨(R u94 Z1541 94),Z3545,(R u94 Z1541 94),(R u94 Z1541 94)⟩⟩,⟨⟨(R Z647 u69 69),(R u112 (R u106 Z2368 106) 112),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z970,Z2764,Z970,Z970⟩,⟨(R u121 Z1276 121),(R u121 Z3040 121),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1580,Z3780,Z1580,Z1580⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R u100 Z1750 100),Z3879,(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z780 u12 12) u48 48),(R u121 Z2525 121),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u94 Z1120 94),Z2811,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z1405,Z3211,Z1405,Z1405⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1934 101),Z4019,(R u71 Z368 71)⟩,⟨Z877,(R (R Z2616 u49 49) u59 59),Z877,Z877⟩,⟨Z1198,Z2901,Z1198,Z1198⟩,⟨(R u94 Z1527 94),(R u112 Z3310 112),(R u94 Z1527 94),(R u94 Z1527 94)⟩⟩,⟨⟨(R u76 Z522 76),(R (R u106 Z2167 106) u108 108),(R u33 Z4065 33),(R u76 Z522 76)⟩,⟨Z910,Z2680,Z910,Z910⟩,⟨Z1225,(R u121 Z2938 121),Z1225,Z1225⟩,⟨(R u94 Z1550 94),Z3570,(R u94 Z1550 94),(R u94 Z1550 94)⟩⟩,⟨⟨(R Z678 u30 30),(R u112 Z2411 112),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z996,Z2780,Z996,Z996⟩,⟨(R (R Z1314 u30 30) u58 58),(R u57 Z3112 57),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z1586,Z3827,Z1586,Z1586⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z3981,(R Z298 u69 69)⟩,⟨(R u112 (R u76 Z797 76) 112),(R (R (R Z2562 u34 34) u49 49) u58 58),(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,⟨(R u71 Z1163 71),Z2837,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1422,Z3257,Z1422,Z1422⟩⟩,⟨⟨Z436,(R u112 (R u100 Z2048 100) 112),Z4032,Z436⟩,⟨Z892,Z2647,Z892,Z892⟩,⟨Z1209,Z2910,Z1209,Z1209⟩,⟨(R u94 Z1531 94),Z3341,(R u94 Z1531 94),(R u94 Z1531 94)⟩⟩,⟨⟨(R u76 Z583 76),(R u101 Z2317 101),(R u33 Z4093 33),(R u76 Z583 76)⟩,⟨Z945,(R u100 Z2692 100),Z945,Z945⟩,⟨Z1231,(R u121 Z2944 121),Z1231,Z1231⟩,⟨Z1556,Z3596,Z1556,Z1556⟩⟩,⟨⟨(R u7 Z720 7),(R u112 Z2465 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1009,Z2786,Z1009,Z1009⟩,⟨(R Z1364 u59 59),(R u121 Z3137 121),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z1597,Z3858,Z1597,Z1597⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1632 u30 30) u64 64),Z3864,(R u65 Z31 65)⟩,⟨(R u71 Z746 71),(R u112 (R Z2483 u108 108) 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1022,Z2796,Z1022,Z1022⟩,⟨Z1391,Z3158,Z1391,Z1391⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u100 Z1868 100) u108 108),Z3993,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u112 Z804 112),(R (R Z2567 u34 34) u58 58),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u71 Z1175 71),(R Z2853 u103 103),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z1432 76),Z3262,(R u76 Z1432 76),(R u76 Z1432 76)⟩⟩,⟨⟨(R u76 Z477 76),(R u121 (R u106 Z2096 106) 121),Z4046,(R u76 Z477 76)⟩,⟨Z901,(R u60 Z2656 60),Z901,Z901⟩,⟨Z1217,(R u121 Z2931 121),Z1217,Z1217⟩,⟨(R u94 Z1538 94),Z3472,(R u94 Z1538 94),(R u94 Z1538 94)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R u106 Z2361 106),Z4156,(R (R u76 Z598 76) u108 108)⟩,⟨Z958,(R u101 Z2742 101),Z958,Z958⟩,⟨(R u121 Z1270 121),(R u121 (R u106 Z2982 106) 121),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1569,Z3620,Z1569,Z1569⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1641,Z3875,(R u65 Z71 65)⟩,⟨Z758,(R u121 Z2516 121),Z758,Z758⟩,⟨(R Z1072 u69 69),Z2802,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u60 Z1398 60),(R (R Z3183 u30 30) u58 58),(R u60 Z1398 60),(R u60 Z1398 60)⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z1892 101),Z4015,(R u71 Z365 71)⟩,⟨Z859,Z2592,Z859,Z859⟩,⟨Z1193,(R Z2881 u64 64),Z1193,Z1193⟩,⟨(R Z1469 u30 30),(R u112 Z3300 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩⟩,⟨⟨(R u106 (R u76 Z482 76) 106),(R (R u106 Z2164 106) u108 108),Z4059,(R u106 (R u76 Z482 76) 106)⟩,⟨Z907,(R u60 Z2665 60),Z907,Z907⟩,⟨Z1222,(R u121 Z2935 121),Z1222,Z1222⟩,⟨(R u94 Z1544 94),Z3563,(R u94 Z1544 94),(R u94 Z1544 94)⟩⟩,⟨⟨(R Z650 u69 69),(R u112 Z2369 112),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z972,Z2766,Z972,Z972⟩,⟨Z1288,(R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64),Z1288,Z1288⟩,⟨Z1583,Z3783,Z1583,Z1583⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),(R u106 (R u100 Z1752 100) 106),Z3880,(R u100 Z186 100)⟩,⟨(R (R Z783 u12 12) u48 48),(R u121 Z2529 121),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u7 Z1132 7),Z2815,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u60 Z1407 60),(R (R Z3232 u59 59) u64 64),(R u60 Z1407 60),(R u60 Z1407 60)⟩⟩,⟨⟨(R u71 Z370 71),(R u101 Z1937 101),(R u33 Z4020 33),(R u71 Z370 71)⟩,⟨Z879,(R (R (R Z2618 u35 35) u49 49) u59 59),Z879,Z879⟩,⟨Z1200,Z2906,Z1200,Z1200⟩,⟨(R u94 Z1528 94),Z3331,(R u94 Z1528 94),(R u94 Z1528 94)⟩⟩,⟨⟨(R u76 Z525 76),(R (R u106 Z2169 106) u108 108),Z4073,(R u76 Z525 76)⟩,⟨Z913,(R u100 Z2683 100),Z913,Z913⟩,⟨Z1226,(R u121 Z2940 121),Z1226,Z1226⟩,⟨(R u94 Z1551 94),Z3572,(R u94 Z1551 94),(R u94 Z1551 94)⟩⟩,⟨⟨(R u94 Z697 94),(R u112 Z2418 112),(R u94 Z697 94),(R u94 Z697 94)⟩,⟨Z1000,Z2781,Z1000,Z1000⟩,⟨Z1338,(R u57 Z3118 57),Z1338,Z1338⟩,⟨Z1588,Z3829,Z1588,Z1588⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u100 Z1856 100),Z3982,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u112 Z800 112),(R (R Z2563 u49 49) u58 58),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u71 Z1165 71),Z2839,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z1423 76),Z3258,(R u76 Z1423 76),(R u76 Z1423 76)⟩⟩,⟨⟨Z440,(R u112 Z2051 112),Z4034,Z440⟩,⟨Z894,Z2648,Z894,Z894⟩,⟨Z1210,Z2911,Z1210,Z1210⟩,⟨(R u94 Z1533 94),Z3382,(R u94 Z1533 94),(R u94 Z1533 94)⟩⟩,⟨⟨(R u76 Z584 76),Z2325,(R u33 Z4095 33),(R u76 Z584 76)⟩,⟨Z947,(R u101 Z2729 101),Z947,Z947⟩,⟨(R u57 Z1239 57),(R u121 Z2945 121),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1557,Z3610,Z1557,Z1557⟩⟩,⟨⟨(R u7 Z725 7),(R u112 Z2475 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1015,Z2788,Z1015,Z1015⟩,⟨Z1384,(R u121 Z3142 121),Z1384,Z1384⟩,⟨Z1604,Z3859,Z1604,Z1604⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u94 Z1633 94),Z3866,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u71 Z749 71),(R u112 (R Z2484 u108 108) 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1023,Z2798,Z1023,Z1023⟩,⟨Z1392,(R (R Z3179 u58 58) u64 64),Z1392,Z1392⟩⟩,⟨⟨Z334,(R (R u100 Z1869 100) u108 108),Z3997,Z334⟩,⟨(R u65 Z840 65),Z2588,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1177,(R Z2855 u103 103),Z1177,Z1177⟩,⟨(R u76 Z1434 76),(R u112 Z3293 112),(R u76 Z1434 76),(R u76 Z1434 76)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R u121 (R u106 Z2100 106) 121),Z4048,(R u106 (R u76 Z479 76) 106)⟩,⟨Z904,(R u60 Z2658 60),Z904,Z904⟩,⟨Z1219,(R u121 Z2932 121),Z1219,Z1219⟩,⟨(R u94 Z1539 94),Z3509,(R u94 Z1539 94),(R u94 Z1539 94)⟩⟩,⟨⟨Z638,(R u112 (R u106 Z2366 106) 112),Z4163,Z638⟩,⟨Z961,Z2748,Z961,Z961⟩,⟨(R u121 Z1271 121),(R u121 Z3036 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1574,Z3776,Z1574,Z1574⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z1657,Z3876,(R u100 (R u76 Z182 76) 100)⟩,⟨Z761,(R u121 Z2519 121),Z761,Z761⟩,⟨Z1076,Z2805,Z1076,Z1076⟩,⟨(R u60 Z1401 60),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u60 Z1401 60),(R u60 Z1401 60)⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1901 101),Z4017,(R u71 Z366 71)⟩,⟨Z864,Z2594,Z864,Z864⟩,⟨Z1195,(R Z2885 u64 64),Z1195,Z1195⟩,⟨(R Z1470 u30 30),(R u112 Z3304 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩⟩,⟨⟨(R u106 Z486 106),(R (R u106 Z2165 106) u108 108),Z4061,(R u106 Z486 106)⟩,⟨Z908,(R u100 Z2676 100),Z908,Z908⟩,⟨Z1223,(R u121 Z2936 121),Z1223,Z1223⟩,⟨(R u94 Z1545 94),Z3564,(R u94 Z1545 94),(R u94 Z1545 94)⟩⟩,⟨⟨Z652,(R u106 Z2372 106),Z652,Z652⟩,⟨Z981,Z2768,Z981,Z981⟩,⟨(R (R Z1310 u30 30) u58 58),Z3105,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z1584,Z3784,Z1584,Z1584⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),(R u106 (R u100 Z1753 100) 106),Z3881,(R u100 (R u76 Z187 76) 100)⟩,⟨(R u76 Z790 76),(R u121 Z2532 121),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u7 Z1146 7),Z2833,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u60 Z1409 60),(R (R Z3233 u59 59) u64 64),(R u60 Z1409 60),(R u60 Z1409 60)⟩⟩,⟨⟨Z386,(R u101 Z1939 101),Z4028,Z386⟩,⟨Z882,(R (R Z2619 u35 35) u59 59),Z882,Z882⟩,⟨Z1202,Z2908,Z1202,Z1202⟩,⟨(R u94 Z1529 94),Z3335,(R u94 Z1529 94),(R u94 Z1529 94)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R u44 (R u43 Z2177 43) 44),Z4077,(R (R Z545 u67 67) u107 107)⟩,⟨Z917,(R u100 Z2685 100),Z917,Z917⟩,⟨Z1227,(R u121 Z2941 121),Z1227,Z1227⟩,⟨Z1553,Z3579,Z1553,Z1553⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z2434 u103 103) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1002,Z2783,Z1002,Z1002⟩,⟨Z1341,(R u121 Z3132 121),Z1341,Z1341⟩,⟨Z1589,Z3830,Z1589,Z1589⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),(R u100 Z1857 100),Z3983,(R u71 Z320 71)⟩,⟨(R u76 Z801 76),(R (R Z2564 u34 34) u49 49),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u71 Z1167 71),Z2841,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1425,Z3259,Z1425,Z1425⟩⟩,⟨⟨(R u76 Z469 76),(R u112 (R u100 Z2054 100) 112),Z4035,(R u76 Z469 76)⟩,⟨Z895,(R u60 Z2649 60),Z895,Z895⟩,⟨Z1212,(R u57 Z2925 57),Z1212,Z1212⟩,⟨(R u94 Z1535 94),Z3386,(R u94 Z1535 94),(R u94 Z1535 94)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z2329,(R u33 Z4099 33),(R (R u76 Z595 76) u108 108)⟩,⟨Z948,(R u101 Z2732 101),Z948,Z948⟩,⟨(R u57 Z1242 57),(R u121 Z2977 121),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1560,Z3614,Z1560,Z1560⟩⟩,⟨⟨(R u71 Z736 71),(R u112 Z2476 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1017,Z2791,Z1017,Z1017⟩,⟨Z1388,(R u121 Z3143 121),Z1388,Z1388⟩,⟨Z1606,Z3860,Z1606,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R u94 Z1634 94),Z3873,(R u65 Z69 65)⟩,⟨(R u71 Z751 71),(R u112 (R Z2486 u108 108) 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1056,Z2799,Z1056,Z1056⟩,⟨Z1394,(R (R (R Z3180 u30 30) u58 58) u64 64),Z1394,Z1394⟩⟩,⟨⟨(R u7 Z339 7),(R (R u100 Z1870 100) u108 108),Z4001,(R u7 Z339 7)⟩,⟨(R u65 Z843 65),Z2589,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1182,Z2859,Z1182,Z1182⟩,⟨(R u76 Z1437 76),(R u112 Z3298 112),(R u76 Z1437 76),(R u76 Z1437 76)⟩⟩,⟨⟨(R u76 Z480 76),(R u121 Z2109 121),Z4050,(R u76 Z480 76)⟩,⟨Z905,Z2660,Z905,Z905⟩,⟨Z1220,(R u121 Z2933 121),Z1220,Z1220⟩,⟨(R u94 Z1540 94),Z3515,(R u94 Z1540 94),(R u94 Z1540 94)⟩⟩,⟨⟨(R Z646 u69 69),(R u112 (R u106 Z2367 106) 112),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z966 u67 67),Z2753,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u121 Z1274 121),(R u121 Z3038 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1579,Z3778,Z1579,Z1579⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R u106 (R u100 Z1749 100) 106),Z3877,(R u76 Z184 76)⟩,⟨Z772,(R u121 Z2523 121),Z772,Z772⟩,⟨(R u94 Z1110 94),Z2806,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u60 Z1403 60),Z3205,(R u60 Z1403 60),(R u60 Z1403 60)⟩⟩,⟨⟨(R u71 Z367 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z4018,(R u71 Z367 71)⟩,⟨Z875,(R (R (R Z2615 u35 35) u49 49) u59 59),Z875,Z875⟩,⟨Z1197,Z2895,Z1197,Z1197⟩,⟨Z1499,(R u112 Z3306 112),Z1499,Z1499⟩⟩,⟨⟨(R u76 Z520 76),(R (R u106 Z2166 106) u108 108),Z4063,(R u76 Z520 76)⟩,⟨Z909,(R u100 Z2679 100),Z909,Z909⟩,⟨Z1224,(R u121 Z2937 121),Z1224,Z1224⟩,⟨(R u94 Z1546 94),Z3568,(R u94 Z1546 94),(R u94 Z1546 94)⟩⟩,⟨⟨Z653,Z2382,Z653,Z653⟩,⟨Z992,Z2771,Z992,Z992⟩,⟨(R (R Z1311 u30 30) u58 58),(R u57 Z3106 57),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z1585,Z3823,Z1585,Z1585⟩⟩⟩,⟨⟨⟨Z247,(R u106 Z1758 106),(R u33 Z3966 33),Z247⟩,⟨(R u112 (R u76 Z791 76) 112),Z2554,(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,⟨(R u7 Z1149 7),Z2834,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u60 Z1412 60),(R (R Z3234 u59 59) u64 64),(R u60 Z1412 60),(R u60 Z1412 60)⟩⟩,⟨⟨(R u65 Z415 65),Z2011,Z4030,(R u65 Z415 65)⟩,⟨Z891,Z2642,Z891,Z891⟩,⟨Z1205,Z2909,Z1205,Z1205⟩,⟨(R u94 Z1530 94),Z3339,(R u94 Z1530 94),(R u94 Z1530 94)⟩⟩,⟨⟨(R u76 Z577 76),(R u101 Z2304 101),(R u33 Z4091 33),(R u76 Z577 76)⟩,⟨Z926,(R u100 Z2689 100),Z926,Z926⟩,⟨Z1228,(R u121 Z2942 121),Z1228,Z1228⟩,⟨Z1554,Z3589,Z1554,Z1554⟩⟩,⟨⟨(R u7 Z713 7),(R u112 Z2463 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1008,Z2784,Z1008,Z1008⟩,⟨(R Z1363 u59 59),(R u121 Z3136 121),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z1592,Z3833,Z1592,Z1592⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R u100 Z1865 100) u108 108),Z3984,(R u71 Z321 71)⟩,⟨(R u112 (R u76 Z802 76) 112),(R (R (R Z2565 u34 34) u49 49) u58 58),(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,⟨(R u71 Z1169 71),Z2843,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z1426 76),Z3260,(R u76 Z1426 76),(R u76 Z1426 76)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R u112 (R u100 Z2055 100) 112),(R u33 Z4036 33),(R u106 (R u76 Z470 76) 106)⟩,⟨Z897,Z2651,Z897,Z897⟩,⟨Z1213,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59),Z1213,Z1213⟩,⟨(R u94 Z1536 94),Z3458,(R u94 Z1536 94),(R u94 Z1536 94)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R u112 (R u106 Z2356 106) 112),(R u33 Z4101 33),(R (R u76 Z596 76) u108 108)⟩,⟨Z950,(R u101 Z2734 101),Z950,Z950⟩,⟨(R u57 Z1248 57),(R u121 (R u106 Z2978 106) 121),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1566,Z3615,Z1566,Z1566⟩⟩,⟨⟨(R u71 Z739 71),(R u112 Z2477 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1019,Z2793,Z1019,Z1019⟩,⟨Z1389,(R u121 Z3144 121),Z1389,Z1389⟩,⟨(R (R Z1628 u30 30) u64 64),Z3861,(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2471839 ok2471839)
