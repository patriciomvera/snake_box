import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2460308 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 123157785346106) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318390292645) (lf 53332287332377) (lf 16980476124)) (node (node (lf 11879456909) (lf 16912449615) (lf 11879456909) (lf 11879456909)) (lf 35737953558553) (lf 9298167940976811278492) (lf 3440961)) (node (lf 972865490711134356) (lf 117111747322053) (lf 131407277777123) (lf 3383707)) (node (lf 8265006124671624741008) (lf 1695943) (lf 7584211053) (lf 123155772080156))) (node (node (node (lf 10000343173) (lf 12885819456) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 136904298930377) (lf 8389533761)) (node (node (lf 1220629) (lf 138552827412566) (lf 1220629) (lf 1220629)) (lf 35738356244535) (lf 9371954918371161129118) (lf 3391829)) (node (lf 85837127663781805736230924) (lf 8486466157489704943750) (lf 57731273269289) (lf 1695751)) (node (lf 125905424130211) (lf 1728595) (lf 1007715) (lf 117659019165736))) (node (node (node (lf 1122313) (lf 917571) (lf 1122313) (lf 1122313)) (lf 3959873587) (lf 14967070875) (lf 3293455)) (node (node (lf 1237015) (lf 139653412798566) (lf 1237015) (lf 1237015)) (lf 140200551866527) (lf 6913040483) (lf 3440993)) (node (lf 12819112095) (lf 745551) (lf 7181459499) (lf 16912449543)) (node (lf 30239724216359) (lf 102762974726248130400632852) (lf 8523800679) (lf 14362706006))) (node (node (node (lf 647199) (lf 138551887888456) (lf 647199) (lf 647199)) (lf 11946721428) (lf 139103053766869) (lf 3457321)) (node (lf 18143619751945) (lf 106115624206496) (lf 107598382910851810972958756) (lf 3309935)) (node (lf 53330676293657) (lf 14027432133) (lf 139104127639725) (lf 125354526933016)) (node (lf 89464347826474012186542088) (lf 103367511432038939215052822) (lf 17114833147) (lf 117659958689846)))) (node (node (node (node (lf 1597573) (lf 16644522042) (lf 1597573) (lf 1597573)) (lf 130303739125901) (lf 136903762043093) (lf 115457101795695841518534718)) (node (node (lf 14027202705) (lf 117661971955796) (lf 14027202705) (lf 14027202705)) (lf 94905178124558541550665770) (lf 69825498701915) (lf 3342663)) (node (lf 32437673631771) (lf 125908377182341) (lf 131407143526599) (lf 11275395112)) (node (lf 6644129827) (lf 62127843418185) (lf 7584194641) (lf 16644276252))) (node (node (node (lf 11074183301) (lf 13423370312) (lf 11074183301) (lf 11074183301)) (lf 12819226791) (lf 8265118743802991411352) (lf 3227907)) (node (node (lf 46731190542357) (lf 15033303136) (lf 46731190542357) (lf 46731190542357)) (lf 69823216705591) (lf 106389051217826615441096736) (lf 3539285)) (node (lf 990879889489084556) (lf 99135754527523827993837576) (lf 62129453998121) (lf 14362001415)) (node (lf 11611218085) (lf 14430150867) (lf 679987) (lf 11275206696))) (node (node (node (lf 40133852274697) (lf 16912449603) (lf 40133852274697) (lf 40133852274697)) (lf 1532083) (lf 1810525) (lf 3408153)) (node (node (lf 47830836387863) (lf 16913465468) (lf 47830836387863) (lf 47830836387863)) (lf 9371810785588751483038) (lf 6913024035) (lf 3375461)) (node (lf 14966579355) (lf 1679555) (lf 16040943843) (lf 92369177608216)) (node (lf 100616656707747) (lf 117112149942421) (lf 7986798647) (lf 1409136))) (node (node (node (lf 1302673) (lf 14362001487) (lf 1302673) (lf 1302673)) (lf 93696104730989123407855654) (lf 139103322218709) (lf 3359031)) (node (lf 84628054144109948558278664) (lf 581699) (lf 128108474425509) (lf 3359091)) (node (lf 123708011454623) (lf 14832738501) (lf 139104127393965) (lf 138548666662936)) (node (lf 128104447402149) (lf 999917878962176198) (lf 17114816747) (lf 12214730806)))) (node (node (node (node (lf 1597587) (lf 109964048269376) (lf 1597587) (lf 1597587)) (lf 1062946280693907620) (lf 119311441666201) (lf 140203706269886)) (node (node (lf 10134659219) (lf 16644735060) (lf 10134659219) (lf 10134659219)) (lf 1126004372998078618) (lf 105785658228184424664121374) (lf 3457353)) (node (lf 102814874558611) (lf 1630279) (lf 1071984270166769830) (lf 12214919222)) (node (lf 11476983971) (lf 62128917192721) (lf 974965) (lf 100066832859176))) (node (node (node (lf 73735) (lf 14362001475) (lf 73735) (lf 73735)) (lf 62126769446953) (lf 6376087579) (lf 3416479)) (node (node (lf 14295408787) (lf 126459138850916) (lf 14295408787) (lf 14295408787)) (lf 140200686117051) (lf 123710025179297) (lf 3473751)) (node (lf 4228128799) (lf 128107668906183) (lf 136904835915945) (lf 15301640199)) (node (lf 11611185285) (lf 14430134419) (lf 2056371) (lf 12215222326))) (node (node (node (lf 7379382255801213173892) (lf 13893173320) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12282388643) (lf 53332555767885) (lf 3522841)) (node (lf 118209782161559) (lf 4362592317) (lf 15772475619) (lf 3506533)) (node (lf 1318945) (lf 1925327) (lf 62129722712165) (lf 105563317338136)) (node (lf 127005875364007) (lf 990910679573217476) (lf 2040024) (lf 102266795671606))) (node (node (node (lf 1433735) (lf 15301640271) (lf 1433735) (lf 1433735)) (lf 93696104730988573316399126) (lf 139103322218653) (lf 3522871)) (node (lf 84628054252200188107194376) (lf 1630403) (lf 1044961022799544484) (lf 3449251)) (node (lf 123705863938193) (lf 14832738445) (lf 62129856929839) (lf 100066027552796)) (node (lf 792726454291169416) (lf 999917328870719638) (lf 16846119099) (lf 105565599039546)))) (node (node (node (node (lf 872488965) (lf 117660629778496) (lf 872488965) (lf 872488965)) (lf 7449468967) (lf 123709622493337) (lf 8523751521)) (node (node (lf 10403111059) (lf 125358687682646) (lf 10403111059) (lf 10403111059)) (lf 68723839311931) (lf 140202833862815) (lf 3244363)) (node (lf 981871590655615122) (lf 98531217821735768159698950) (lf 57731273498697) (lf 1597447)) (node (lf 1351717) (lf 123709085524113) (lf 958515) (lf 109962437656616))) (node (node (node (lf 1122439) (lf 15301640259) (lf 1122439) (lf 1122439)) (lf 106114751766673) (lf 16846135515) (lf 3162383)) (node (node (lf 10537312389) (lf 139653278580836) (lf 10537312389) (lf 10537312389)) (lf 140200686117039) (lf 1013431976714698912) (lf 3162463)) (node (lf 6375596055) (lf 8560226109437932765320) (lf 136904835670185) (lf 917511)) (node (lf 8412490009117514285188) (lf 46734814781461) (lf 137454121795762) (lf 13423181896))) (node (node (node (lf 95118293082253) (lf 125357748158536) (lf 95118293082253) (lf 95118293082253)) (lf 12013838485) (lf 68725718556701) (lf 3178785)) (node (lf 7895918115861830975622) (lf 96716463925156082222497824) (lf 64328745918501) (lf 3457383)) (node (lf 35736342732825) (lf 1053962173398220994) (lf 62129722662989) (lf 13892780056)) (node (lf 1384489) (lf 1761367) (lf 8523849851) (lf 109963377180726))) (node (node (node (lf 927837191354318982) (lf 917583) (lf 927837191354318982) (lf 927837191354318982)) (lf 104465887019158) (lf 139103053652125) (lf 3277119)) (node (lf 119307817394327) (lf 46734412161093) (lf 108203214782563847118798918) (lf 3391869)) (node (lf 123708011454609) (lf 647239) (lf 140203773485287) (lf 13087506460)) (node (lf 102815948431523) (lf 48934106603545) (lf 139105000063196) (lf 12482895930))))) (node (node (node (node (node (lf 1106053) (lf 125356808634426) (lf 1106053) (lf 1106053)) (lf 130304007577771) (lf 48933972287513) (lf 2089087)) (node (node (lf 14026940557) (lf 16913129596) (lf 14026940557) (lf 14026940557)) (lf 31339772715033) (lf 9298154428528259072156) (lf 3547567)) (node (lf 972861642219094152) (lf 125907840344261) (lf 128108608643239) (lf 10201653272)) (node (lf 8265006124671490523280) (lf 1827023) (lf 62129856946257) (lf 125354795368476))) (node (node (node (lf 11074084997) (lf 16644571200) (lf 11074084997) (lf 11074084997)) (lf 11745452199) (lf 136904298930329) (lf 8389402689)) (node (node (lf 15944596496403) (lf 139652339056726) (lf 15944596496403) (lf 15944596496403)) (lf 69823350956087) (lf 9371950412022486253726) (lf 3424597)) (node (lf 121506840682645) (lf 1646665) (lf 62129454227529) (lf 1105999)) (node (lf 11611185315) (lf 5839167571) (lf 1007699) (lf 123156577386536))) (node (node (node (lf 22541666164741) (lf 1597552) (lf 22541666164741) (lf 22541666164741)) (lf 3691405347) (lf 14698569883) (lf 3326223)) (node (node (lf 30238247673875) (lf 2031728) (lf 30238247673875) (lf 30238247673875)) (lf 140200551833775) (lf 7181475939) (lf 3490145)) (node (lf 14966595743) (lf 876623) (lf 16040960235) (lf 16912539772)) (node (lf 56628540153895) (lf 102762974708232082422267924) (lf 8523800663) (lf 15033794656))) (node (node (node (lf 647215) (lf 139651399532616) (lf 647215) (lf 647215)) (lf 1343636) (lf 121510733455517) (lf 3506473)) (node (lf 31338296188949) (lf 12953452704) (lf 107598678058756990325784612) (lf 3441009)) (node (lf 87046201075363972919820304) (lf 14832771277) (lf 139104127590605) (lf 126454038577176)) (node (lf 89464347826477860678582280) (lf 119311441748119) (lf 16980599019) (lf 123157516910646)))) (node (node (node (node (lf 1204359) (lf 138550948364346) (lf 1204359) (lf 1204359)) (lf 97318390243469) (lf 123709622509769) (lf 140204511707358)) (node (node (lf 7674638256168252833928) (lf 123159530176596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 94905178124558541550665754) (lf 69825498701911) (lf 3375433)) (node (lf 32437539397651) (lf 7822338331541218279556) (lf 1071984270166999238) (lf 1409031)) (node (lf 11208532131) (lf 62128917192777) (lf 62129722499121) (lf 138548935098396))) (node (node (node (lf 13221666949) (lf 1597519) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 9150562459341049888920) (lf 3252619)) (node (node (lf 46730922074117) (lf 16644833376) (lf 46730922074117) (lf 46730922074117)) (lf 96114251527134608856825886) (lf 123710025212121) (lf 3359063)) (node (lf 990878240020267148) (lf 99135754527527676485877768) (lf 136904835916005) (lf 14362402902)) (node (lf 11342749829) (lf 14698586323) (lf 111830139851395718072385586) (lf 16644374568))) (node (node (node (lf 40134926082057) (lf 16913031292) (lf 40134926082057) (lf 40134926082057)) (lf 1466531) (lf 53332555817045) (lf 3424537)) (node (node (lf 47832447000599) (lf 17047683198) (lf 47832447000599) (lf 47832447000599)) (lf 9371810785588483047582) (lf 15504023779) (lf 3391845)) (node (lf 12819095703) (lf 1794253) (lf 16846282987) (lf 11543969816)) (node (lf 100617059377319) (lf 121510599237829) (lf 7986667575) (lf 2031788))) (node (node (node (lf 1433745) (lf 14362992726) (lf 1433745) (lf 1433745)) (lf 93696104730989123407855638) (lf 123709890928797) (lf 3408183)) (node (lf 84628054252200188107210772) (lf 680003) (lf 130307766132901) (lf 3473779)) (node (lf 106113677893785) (lf 15906480325) (lf 1067481769849749676) (lf 139648178307096)) (node (lf 128104984289447) (lf 999917878962176150) (lf 17114816731) (lf 16644489270)))) (node (node (node (node (lf 1597603) (lf 12885549120) (lf 1597603) (lf 1597603)) (lf 1062946280693907596) (lf 136903762043033) (lf 8523849841)) (node (node (lf 10403094675) (lf 138552693194836) (lf 10403094675) (lf 10403094675)) (lf 1126004372998013082) (lf 123710025195735) (lf 3490121)) (node (lf 120409073885339) (lf 56630687899719) (lf 1071983720075411622) (lf 12482723847)) (node (lf 12013854883) (lf 101553901350691461298487312) (lf 1007733) (lf 102265856147496))) (node (node (node (lf 188423) (lf 14362894422) (lf 188423) (lf 188423)) (lf 106114751783085) (lf 104576584825608357357961242) (lf 3482023)) (node (node (lf 10537345173) (lf 15301738596) (lf 10537345173) (lf 10537345173)) (lf 106115691372719) (lf 123709890961569) (lf 3490135)) (node (lf 6375612447) (lf 128107668971721) (lf 128108608430249) (lf 15301927012)) (node (lf 15369347237) (lf 14698569875) (lf 1859795) (lf 12483657786))) (node (node (node (lf 7379454313395251101828) (lf 116561655005256) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12282388627) (lf 68725987057749) (lf 3391773)) (node (lf 118209782145171) (lf 4362592313) (lf 15504007331) (lf 3539301)) (node (lf 18144022470681) (lf 1794243) (lf 68727060930667) (lf 13087473688)) (node (lf 6715398561535624495238) (lf 990910679573217428) (lf 16712007896) (lf 105565330604086))) (node (node (node (lf 1433759) (lf 15302516836) (lf 1433759) (lf 1433759)) (lf 105015642742935) (lf 139103053717709) (lf 3359035)) (node (lf 88520954929301) (lf 1728707) (lf 1062975421309026468) (lf 3187075)) (node (lf 123708011454621) (lf 15906480269) (lf 69826572574823) (lf 102265050841116)) (node (lf 32438747488291) (lf 1777753) (lf 2072701) (lf 12482797626)))) (node (node (node (node (lf 1409359877) (lf 123158187999296) (lf 1409359877) (lf 1409359877)) (lf 11879702699) (lf 136903762026697) (lf 8523751489)) (node (node (lf 14161207443) (lf 126458199326806) (lf 14161207443) (lf 14161207443)) (lf 68723570860061) (lf 140202699612375) (lf 3342667)) (node (lf 981886983952621714) (lf 127008023060679) (lf 57731273498665) (lf 1105987)) (node (lf 55528088969251) (lf 1008921229322191048) (lf 974947) (lf 11274936360))) (node (node (node (lf 1237127) (lf 15302418532) (lf 1237127) (lf 1237127)) (lf 106114751733905) (lf 14832853147) (lf 3211535)) (node (node (lf 14295474325) (lf 15435956326) (lf 14295474325) (lf 14295474325)) (lf 140200686117023) (lf 1013431976446263456) (lf 3211615)) (node (lf 86441664369572614550798358) (lf 8560262138234951729288) (lf 1049465172316979368) (lf 1106032)) (node (lf 1368103) (lf 51132995510293) (lf 8389566565) (lf 1409103))) (node (node (node (lf 112711552868493) (lf 126457259802696) (lf 112711552868493) (lf 112711552868493)) (lf 1458340) (lf 123709890978005) (lf 3375401)) (node (lf 7896026205551489900678) (lf 12953567408) (lf 59930162274341) (lf 3506535)) (node (lf 53328528777241) (lf 1679437) (lf 68726792429645) (lf 116558433779736)) (node (lf 26940786663461) (lf 103367511432038939215151174) (lf 8389615675) (lf 12214460470))) (node (node (node (lf 1187857) (lf 1695856) (lf 1187857) (lf 1187857)) (lf 100617260679318) (lf 9298167940976811344076) (lf 3350935)) (node (lf 88520954912905) (lf 55531042054213) (lf 108203214782563847118798886) (lf 3416479)) (node (lf 8264866511433774596240) (lf 778319) (lf 140203773452463) (lf 10469629980)) (node (lf 129205167038635) (lf 53332287348761) (lf 16980590828) (lf 13893058618))))) (node (node (node (node (node (lf 1204357) (lf 126456320278586) (lf 1204357) (lf 1204357)) (lf 95119232770189) (lf 53332287234073) (lf 8523833455)) (node (node (lf 10805715081) (lf 17046683727) (lf 10805715081) (lf 10805715081)) (lf 35737953443865) (lf 9298167940976408625308) (lf 3211591)) (node (lf 972865490711134344) (lf 125907571875973) (lf 131407277777095) (lf 10469212167)) (node (lf 1335331) (lf 1958095) (lf 7584211025) (lf 126454307012636))) (node (node (node (lf 10000375941) (lf 138551351017536) (lf 10000375941) (lf 10000375941)) (lf 12819226795) (lf 136903761928345) (lf 7584096321)) (node (node (lf 46730922074131) (lf 125359358771296) (lf 46730922074131) (lf 46730922074131)) (lf 34638576148527) (lf 1843297) (lf 3473749)) (node (lf 720662262378037388) (lf 40136939708425) (lf 62129454227497) (lf 1695879)) (node (lf 125905692565667) (lf 6107603027) (lf 811091) (lf 125355600674856))) (node (node (node (lf 40133852209157) (lf 2031683) (lf 40133852209157) (lf 40133852209157)) (lf 3691405331) (lf 16846119067) (lf 3358995)) (node (node (lf 47830433718291) (lf 16912449648) (lf 47830433718291) (lf 47830433718291)) (lf 140200551833759) (lf 6778806307) (lf 3514795)) (node (lf 10671579287) (lf 12175328519692063703106) (lf 15906726115) (lf 17046757502)) (node (lf 56628540137507) (lf 102762974726246480931749908) (lf 8523800631) (lf 15302230116))) (node (node (node (lf 9961593105864873607174) (lf 14227767375) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1499191) (lf 139103053766813) (lf 3522857)) (node (lf 31337759285257) (lf 1597507) (lf 107598678076773038304034852) (lf 3457393)) (node (lf 106113677910173) (lf 15906513101) (lf 139104127590573) (lf 10201464856)) (node (lf 89464347826477860678565896) (lf 122610110881943) (lf 16980599003) (lf 125356540198966)))) (node (node (node (node (lf 1335431) (lf 139650460008506) (lf 1335431) (lf 1335431)) (lf 130304007577765) (lf 136904298930391) (lf 140204511707326)) (node (node (lf 1204243) (lf 126458065109076) (lf 1204243) (lf 1204243)) (lf 855786745484361882) (lf 53332690001951) (lf 3408201)) (node (lf 50031738724379) (lf 8412634141899923931268) (lf 1071984270166999206) (lf 1409159)) (node (lf 11476967587) (lf 53331750363153) (lf 7583965233) (lf 139648446742556))) (node (node (node (lf 13221798021) (lf 1695939) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 1794139) (lf 3326211)) (node (node (lf 10268876947) (lf 138553498501216) (lf 10268876947) (lf 10268876947)) (lf 106115691405487) (lf 123710025212065) (lf 3408215)) (node (lf 990879889489035404) (lf 99135754527527676485861384) (lf 128108608659657) (lf 15033171975)) (node (lf 15369314469) (lf 14295916691) (lf 2056419) (lf 138549740404776))) (node (node (node (lf 92919001391241) (lf 17047249022) (lf 92919001391241) (lf 92919001391241)) (lf 1466515) (lf 68725718605909) (lf 3473689)) (node (node (lf 100615582834835) (lf 139654889193596) (lf 100615582834835) (lf 100615582834835)) (lf 9371806279240076607646) (lf 15772459235) (lf 3424613)) (node (lf 14966579351) (lf 1925325) (lf 16040943787) (lf 100065759117336)) (node (lf 127005875314855) (lf 121510599237781) (lf 16712007896) (lf 16912842876))) (node (node (node (lf 1695889) (lf 15033172047) (lf 1695889) (lf 1695889)) (lf 93696104703966975552176150) (lf 139103322218701) (lf 3473719)) (node (lf 84628054252196339615170568) (lf 811075) (lf 1062977070778040516) (lf 3539315)) (node (lf 123705863938201) (lf 13758931085) (lf 1957999) (lf 92369446043676)) (node (lf 128104447402121) (lf 972895731106496662) (lf 17114816699) (lf 138550679928886)))) (node (node (node (node (lf 873787397950718084) (lf 13893107776) (lf 873787397950718084) (lf 873787397950718084)) (lf 1062946280693858444) (lf 123709622493385) (lf 8523849825)) (node (node (lf 12013707411) (lf 139652204838996) (lf 12013707411) (lf 12013707411)) (lf 1126002723126591642) (lf 140202833862875) (lf 3539273)) (node (lf 120409073868947) (lf 98530627489893313900199942) (lf 1908841) (lf 12483354682)) (node (lf 15235080355) (lf 123709085556937) (lf 958563) (lf 105564391079976))) (node (node (node (lf 319495) (lf 15033172035) (lf 319495) (lf 319495)) (lf 106114751783081) (lf 14967087323) (lf 3514795)) (node (node (lf 10268876933) (lf 16644866148) (lf 10268876933) (lf 10268876933)) (lf 106115691372703) (lf 1013431976714764496) (lf 3539287)) (node (lf 6375596059) (lf 128107132035209) (lf 136904835899593) (lf 15435874311)) (node (lf 125905692565637) (lf 8043744303020015894674) (lf 1859763) (lf 12886310976))) (node (node (node (lf 7379454317793297612932) (lf 117661166649416) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12550824099) (lf 53332555767837) (lf 3440925)) (node (lf 118209782210711) (lf 4362592305) (lf 8634112179769926238370) (lf 3359079)) (node (lf 35736342749209) (lf 1925315) (lf 68726792478821) (lf 109961363914776)) (node (lf 8486285992611741450374) (lf 972894631594852500) (lf 16712007896) (lf 12214362166))) (node (node (node (lf 1695903) (lf 15435874383) (lf 1695903) (lf 1695903)) (lf 855784546461073558) (lf 121510330736797) (lf 3391803)) (node (lf 119307280507029) (lf 1859779) (lf 1892455) (lf 3219847)) (node (lf 106113677861009) (lf 1695823) (lf 62129856897071) (lf 105563585773596)) (node (lf 1342130966160039970) (lf 53332287348821) (lf 114852565098911132447113276) (lf 13087752250)))) (node (node (node (node (lf 2483101701) (lf 125357211287616) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 119311307448473) (lf 8523620417)) (node (node (lf 14161240211) (lf 14362214486) (lf 14161240211) (lf 14161240211)) (lf 68723839311901) (lf 140202699579551) (lf 3178833)) (node (lf 1286173) (lf 7896134315035445444742) (lf 62129454243913) (lf 1597575)) (node (lf 55528088969221) (lf 941365585509941392) (lf 974931) (lf 13892911144))) (node (node (node (lf 1368199) (lf 15435874371) (lf 1368199) (lf 1368199)) (lf 797232803100295312) (lf 14967070931) (lf 3244303)) (node (node (lf 14295408773) (lf 16644882534) (lf 14295408773) (lf 14295408773)) (lf 140200551866551) (lf 1013430876934635680) (lf 3318163)) (node (lf 10805829787) (lf 8560262142083443769480) (lf 1117020816129196200) (lf 2031623)) (node (lf 30239321546787) (lf 102762974726248130400632900) (lf 8389566549) (lf 1695916))) (node (node (node (lf 112711552966797) (lf 13422690376) (lf 112711552966797) (lf 112711552966797)) (lf 1458324) (lf 139103322218715) (lf 3408169)) (node (lf 1253401) (lf 12953567392) (lf 107598678076773038304280644) (lf 3539303)) (node (lf 35736342700049) (lf 6241755205) (lf 139104127639781) (lf 117657945423896)) (node (lf 89464347826477860678582308) (lf 103367511432038939215151126) (lf 8523833403) (lf 13893025846))) (node (node (node (lf 5435957257) (lf 2031695) (lf 5435957257) (lf 5435957257)) (lf 104465886920854) (lf 8265136760400524181660) (lf 3375425)) (node (lf 119307817394325) (lf 46734143692805) (lf 108203214755541699262988326) (lf 3441021)) (node (lf 8265006124671624773784) (lf 909391) (lf 1076488969238724782) (lf 13892812828)) (node (lf 1053937981860438178) (lf 48934106505241) (lf 16980590812) (lf 116560715481146))))) (node (node (node (node (node (lf 1335429) (lf 12483166266) (lf 1335429) (lf 1335429)) (lf 130303739125925) (lf 123709622509781) (lf 8523833439)) (node (node (lf 11879587985) (lf 17047347326) (lf 11879587985) (lf 11879587985)) (lf 1531963) (lf 1826911) (lf 3227975)) (node (lf 1269787) (lf 125908377247941) (lf 131407277777063) (lf 10470088732)) (node (lf 2617548835) (lf 1712209) (lf 7584210993) (lf 10469900316))) (node (node (node (lf 13221601413) (lf 139650862661696) (lf 13221601413) (lf 13221601413)) (lf 16040452267) (lf 9150593986187843240136) (lf 3195139)) (node (node (lf 15944596496389) (lf 126458870415456) (lf 15944596496389) (lf 15944596496389)) (lf 34638576148511) (lf 6510338141) (lf 3490133)) (node (lf 990879889489084564) (lf 99135754527527676485877828) (lf 57731139051561) (lf 14228185172)) (node (lf 15369281699) (lf 5704933395) (lf 811059) (lf 126455112319016))) (node (node (node (lf 22541666230281) (lf 2031811) (lf 22541666230281) (lf 22541666230281)) (lf 1499315) (lf 9224371956933029675162) (lf 3375385)) (node (node (lf 30238650343447) (lf 17046683760) (lf 30238650343447) (lf 30238650343447)) (lf 7084410014100092207262) (lf 7181492323) (lf 3539297)) (node (lf 12819095707) (lf 1695949) (lf 15906726059) (lf 85772107743256)) (node (lf 56628540203047) (lf 102762974726248130400518164) (lf 7986798679) (lf 15436447846))) (node (node (node (lf 1187975) (lf 14228774996) (lf 1187975) (lf 1187975)) (lf 93694038668630720082395158) (lf 123709890928845) (lf 3326251)) (node (lf 31338296188937) (lf 565315) (lf 130307766132963) (lf 3482023)) (node (lf 106113677910169) (lf 14027432077) (lf 130307497500845) (lf 16644243480)) (node (lf 92919941079177) (lf 119311441649815) (lf 16980598971) (lf 126456051843126)))) (node (node (node (node (lf 1335443) (lf 13087801408) (lf 1335443) (lf 1335443)) (lf 792728653582860428) (lf 136903762043081) (lf 140204511576254)) (node (node (lf 82814444134824463330082835) (lf 14227996756) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1126004372998078634) (lf 69825364451415) (lf 3424585)) (node (lf 102815008792731) (lf 8412670172895966150788) (lf 1044962122311188646) (lf 12214255623)) (node (lf 15235063971) (lf 62127843385361) (lf 111225344864161882050265136) (lf 11544100904))) (node (node (node (lf 1105927) (lf 14228676692) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 6376104027) (lf 3350935)) (node (node (lf 10537312403) (lf 139653010145376) (lf 10537312403) (lf 10537312403)) (lf 106115691405471) (lf 123710025179345) (lf 3424599)) (node (lf 1302559) (lf 119310502125765) (lf 136904835915977) (lf 15033491552)) (node (lf 125905424130181) (lf 14698602707) (lf 2056403) (lf 139649252048936))) (node (node (node (lf 110512261243017) (lf 13422420040) (lf 110512261243017) (lf 110512261243017)) (lf 12550856883) (lf 51133398294557) (lf 3490073)) (node (lf 100615985504407) (lf 1581121) (lf 15369789603) (lf 3457381)) (node (lf 14966841503) (lf 1794255) (lf 1941613) (lf 102264782405656)) (node (lf 127005875298467) (lf 121510330671253) (lf 2040040) (lf 17047060606))) (node (node (node (lf 1302663) (lf 15034081376) (lf 1302663) (lf 1302663)) (lf 93696104730989123407757334) (lf 123709890863261) (lf 3506487)) (node (lf 84628054252200188107210760) (lf 1614019) (lf 1062977070778040484) (lf 3252619)) (node (lf 106113677893777) (lf 15906611405) (lf 62129856929895) (lf 11544002588)) (node (lf 128104984289445) (lf 999917878962077846) (lf 16846250171) (lf 139650191573046)))) (node (node (node (node (lf 1089541) (lf 116561118134336) (lf 1089541) (lf 1089541)) (lf 3154468903) (lf 136904298930389) (lf 8523849793)) (node (node (lf 14161191059) (lf 123159664394326) (lf 14161191059) (lf 14161191059)) (lf 35738222026781) (lf 140202833862871) (lf 3195211)) (node (lf 837756402579759250) (lf 98531217785703672605851654) (lf 62129454243941) (lf 12886007872)) (node (lf 15235113123) (lf 123709085556881) (lf 958547) (lf 13087604776))) (node (node (node (lf 581639) (lf 15033983072) (lf 581639) (lf 581639)) (lf 106114751766697) (lf 14832853203) (lf 3547567)) (node (node (lf 14295441557) (lf 138553766936676) (lf 14295441557) (lf 14295441557)) (lf 140200686117047) (lf 1013431976714764448) (lf 3359067)) (node (lf 4228112407) (lf 7969930299079227113608) (lf 136904835899561) (lf 15436144742)) (node (lf 15369281669) (lf 1744981) (lf 1728691) (lf 1597612))) (node (node (node (lf 95117487743109) (lf 123158724870216) (lf 95117487743109) (lf 95117487743109)) (lf 12550824083) (lf 68725718556749) (lf 3440927)) (node (lf 6715326495144419672198) (lf 4362592289) (lf 1876069) (lf 3408231)) (node (lf 18143888220177) (lf 1925339) (lf 68727060930661) (lf 10201194520)) (node (lf 8486322024707295297670) (lf 990909030104334484) (lf 2056315) (lf 13087719478))) (node (node (node (lf 1695919) (lf 15436734566) (lf 1695919) (lf 1695919)) (lf 104465887019174) (lf 139103053717661) (lf 3244351)) (node (lf 88520954929289) (lf 1613893) (lf 61029808136231) (lf 3375485)) (node (lf 123708011454617) (lf 663631) (lf 110621361578709332567638062) (lf 10469531676)) (node (lf 102816082665643) (lf 48934106603593) (lf 139105067180253) (lf 109963645616186)))) (node (node (node (node (lf 4630618117) (lf 126456722931776) (lf 4630618117) (lf 4630618117)) (lf 12819243183) (lf 136903762026649) (lf 8389533793)) (node (node (lf 7748434236364146507923) (lf 16644751446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1564735) (lf 8265145767599913156766) (lf 3375445)) (node (lf 85837127663781805736280084) (lf 8486430125394151096454) (lf 62129454243881) (lf 13422878792)) (node (lf 11342749859) (lf 1008921229322190992) (lf 974899) (lf 116559507521576))) (node (node (node (lf 1630343) (lf 15436636262) (lf 1630343) (lf 1630343)) (lf 1466419) (lf 16846151899) (lf 3260687)) (node (node (lf 7822122132367603810436) (lf 138553901154406) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 140200551866543) (lf 1859683) (lf 3408225)) (node (lf 10805829783) (lf 647245) (lf 1925227) (lf 2031751)) (node (lf 56627600613411) (lf 102762089264516544363790356) (lf 7852564565) (lf 14228488276))) (node (node (node (lf 647185) (lf 16644636744) (lf 647185) (lf 647185)) (lf 11946721428) (lf 123709890977949) (lf 3424553)) (node (lf 31337759301653) (lf 106115624206496) (lf 107598678076773038304280612) (lf 3285391)) (node (lf 53328528744465) (lf 5167947789) (lf 130307900350637) (lf 123155503644696)) (node (lf 89464347790445215167578120) (lf 103367511405016791359471638) (lf 8255135803) (lf 116560447045686))) (node (node (node (lf 10805715085) (lf 2031823) (lf 10805715085) (lf 10805715085)) (lf 35737953558569) (lf 9298167940976811344028) (lf 3408193)) (node (lf 720660063086346376) (lf 55531042021381) (lf 108203214782563847118569510) (lf 3359103)) (node (lf 8265006124671624773776) (lf 1712335) (lf 1144045712696787118) (lf 117658213859356)) (node (lf 1053944579064422562) (lf 53332287332425) (lf 139105000063196) (lf 117660227125306))))))
set_option maxRecDepth 524288 in
private def p2460308 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9da1b8c5e10b620dc43d7825b11a306a43e743718bc20f1c4318745109a16c40ec837104b6097401488cb0b9e1744297840f084a1dac14187ef0c620054350c18b123d18c62d8800f012223b413d822904f10dc62d8825b0bc21a8431883c710c6232c11785e1109a221c4bc85e70bc6174416d82e3084210940a087cf0ad21804468837102f601ac10946a18bc214542e788ca8c6306642f088cb0bc2275445c863103ba06ec1e388630e8a16c42e785d10a5e103c21288c1120e263448f87ee8c6316fc2f087cf0cba18c435085e111961784426888712f215a41e388630b6218042e8825d08920fcc20780a1136927562f083c710c6213444389790b5a27462b1830309da14d446549078b6206ec0e187ef04f6024412e49058b62096a32fc6f10cbd1b3e0d98260878f17841e388ca8c9f02a44d743c78bc20f1c45c8323076e213444387450bca16c42d785cf0a6e14ac18f85d10c9e209c482825b04ba1b3c2148907036602441f884a1127f01a4039814f047a0b6a367c5b1127d193e2f088c70ba2193c3b584230d9d193e2f083c71172213444389790b9e231c29b87af0ba20fcc28a856313a118d632781e30c6a198a4e8c5e1110e21342d8825b04ba265c0cc80a113a222ba4e9c2410542070c4ca892503c5239e473865e878f178446585cf0bc20f1c46546998d320d124e8c161139f08c4142804b03ca03c44e6c6610dce193247fc8ff0d41272e2b487ce937b252c32e492d8332096a46ac4c109b91b3e31288ae878f145417d85bf0bc2213444387450b62174412e825b07e602840cc802911aa265c30088af089226e435086a50c6218cc34686cf09c6130446085310f5e231c1c5832d0f9e012c4b383c70ed523561f982fb0b7e1d14426854f09ca231c36586cf0c6218cc34686a507860efc4de83a3115e228c1c5845508260cb43c6876b11aa012c3d746e989820e8c2e383c3125a1a7c38086e893930bec29184e4938f10040b080ea938b11544dc49c389c616941e149bd87e626f24dac9b5078126e61ff89b89383189446349bf890e12a24dec421081a218c45189bb85f625024dcc2fb077d23464688600936f104c2e849af82b626ba4dac3a3114526ce21089349363100c4d7c04b01e126b621185d09357017409649a982d618041b9812c81ef03dc0f849a7860e13ca152c1bb09f9088e0e082a504d10646111819103fd2696362864e91bb16b426688dd0bf10c1618284f0934709ec13b80c1053e03ac16c89a191ce192a4cfc24704f52676294838b0655266e068827a920b265c48285e5133311742fe49978c0217ec2f188dc932b17240e18268932701ac11c82cd05c1263628d81c303b91b7e230898c8d571c0435546798492096a31fc63f0dbe19e24c8c143131f021c03c498d87560f5a249c493075e0fa24c5c0cf00f114ce043822100f1060e1908533063905f60be8069030501f6194807d064d262637e86a38de21a8a4c3c5c5055209aa4c2c31b07e11a5e34b83449307091c12e4981857e0b0403c497f892e183a317c5e70bda2332157c62f0d350ab615682ae92df0a4414a814112dd25f615e827892f714e44b848d584ba096c05788d492f3178c2f2835892ef11dc2fe497585ba25ce15c82bb00f125c621285d492df089403c496d899613b24b5c1a304c125a60d9856509dd259e0d1825a8ca71bec329496586d60da42fc49638bc217e219ec94f06760cf4181839e86030c044a146558d461bc432a49618392094413d4301867a0cec180839e92bf05dc211810492bb0adc306495b85de0bc419d42af855e01e24acc6cf0dce1a924abc1cb056609f24aac9170951254e10f8951828201e24a7c37f07020cf24a6c23500f1252e37d86ca9293067c12d494785620a424a2c24b04b5250e19e833b06c20c3a470c5fb0c02178c470494187460f0a49fc25b04ba02b4483493d849a02b412e4917922e1a8249dc237035207c249cc7c9046e208249bc5650bf524d629a85d2926708dc0f84931883624be29c85d4905f20bc00a492d874616fc2d5492b8e4e219c03c492990521c7c46a46cd8de21b323fac7f50e2a005220ec0b7083a040a482c55d1209249e29585cc9217242c2fd492591de196a491c4090ba119a633487010c8d248603283450c761bd434b491f84ee09ec0a580d89237105c48d491d8bc217ea48dc46907a5246629585ce8d871b1436149178df61afa48ac3a907d9244e12680b104b919c631b86708dff1c0437f4911817a098a487c24704f124362f385b8921715943dc4909828a026406b4907834e06dc00a46af8de21aba482c56306b1240e2ca8591038613ea480c3a907d123fe37d864891fb0adc30748fb8dd216aa321c68900ca18bc32148f982d205e403c48f781420972353c6350d4d084e10a8213031a07fa37cc6fb0df123d620f85d091e71b2436ac7010da923c633e88ef8e0219a2476c01503aa23ae048827a91d3001400781b8831f063c26a48e78de21a02315c00100ca189c37a863a8c530004315862891cb1b9c36748e3875e0fc2470c46108e60d6246fc6fb0d41237622e846d06b1236e00083450c521bbc34c48d986ae120a46bc1a904b523560cf81ab0029234e3fb88030ffa0bec1de435586aa00521e3c0ad00290efe1df8597078d2346232847906b1233e0e3857509f5) (ReplayFast.packedGroup 6 0x28de320864c909728cc4254a35849a02bc12e4a218a4e2882519c5fd0c02178c2f285690011289e00880130d7128762fe86010bc617942b48832933b265449281dc92b722842078860928f004c00886f4909b0c6c19b484b8bfa18042f185e50ad2211e00980110fe9210e00980110dc920fe0258405133920ee2fe86010bc617942b4871980261c62417c1c1105d20de4ec8707053e121c307483380260044379482f837a2792416c0ed0cd2261a415c66f0d260f7a174c3790c860ba23ebc7d70edd20a629584cb101f13c4277836b06151f5e14b87b28f6f17f416e82e30bc2087c166806904791e5e2e2826885cb0b94359862a8ef3095c50e80108ea717b414747258bda251a08ac43b0be2045412a82948e3b16dc1eb41158be20d4c08a82570529045608a83528e330044376433d80221bba180c33d060118c600586308e0f172c51340158e760052380c72f0e011bee3a186fa8deb1c0c37a46f38e7e1bca378c7110de11bbe38b86ee8ddb1c9c41746eb8e561bb2373c7370dd51b9638386e68db31ccc37246c58e8a1b6235ec7090d891ae638686bc8d6f1c7c35c41838702060a1acc72506b11ace39186b28cf700bc33d42f1807e0bc2172c71b05c90c861c08320863b0e0418e431f87020c7a18cc7250d6d0ba61bc82e8862f0de418b431586f20c52174c2e906310c5e1748316862b0ba418a43598e3a0d62009c01306b100260048358802300441ac401590860052380c83700291bee42580148deb1d4c00a46f3908e0052378c7d700291bbe40780148ddb20cc00a46eb907e0052373c77900291b9641d80148db3213400a46c58f2e005235ec7b700291ae641480148d6f20b400a46b39056005233dc71900290d4e1a9801485e30bc400a42e585ca0052179c2f300290d261a4801485df0bbc00a42f585ea0052000c67b0001019635e80648d0f1bbc34346978dea1a5a313c6f50c4d18e637986388d071bcc35c46658d061992347c6f10d1d19d637d86748d271b1435946918d8a1a4a32bc6e70dc9191637386d88c831b9c34844338e0210ca047c701011d16ae37585aa8c7b1bb42d544338d6e10ca09dc6570275023e322808e80cb190403246398c720192316c63d00c9000631680008603256c1804631802218c24f2c03313c91ba62df86e8939f14a44e7499380d2264a4e1c5bf1385284e11c8a12898f0bb4263464f87fe193a264c5bf0991274e13f89d29287256c4a14a2787f2289a4e4c5bf1391237617a88dc935311e44d448cf8b92233a0c1c2f1030525ae125896a930f09044c3457786fa15da248c37b09210c6601b8318862f00dc18b4315806e0c521c9c377072514ce1c2853293230e0c4c84a318496259a185c2ef0615014e01c8052873b0dfc1ce439f86fe0e7a1cdc37f0735036601d80d881af00ec06b40db8076036a0eac03d03a915f61c2857c83a700f40e941d7807a075a250c38309410ed617983b4861b0bbc186457f870a15fa0c7c2f5031d135617a84d489470e0c251449f8706127a190c2f106410c76178831c863f0bc418f4055807201524fec22713f919462f0865080a300e4028490980762422517c573145b130427d4a2b856e0b82514c497096d289e1d18a2581960f72313c6270001288e0ff820e94430bec194495383860782339c7010ce523ee04389528ccf1c0447d41f983f20a3a1a2c5ef051d0abe1a282af0ccd035606a8278943f16c43074439887210d430749ff8ff627fa50ec5ef03f60a3a365c6fb0d9613921dcc3b90779286e0358069059928662bc860c8c7f0e0c1bf84ba89ff15cc27f4293855618fc032428d852616c41464a17887210ec1484a159002203424587fe942705e4171430f85de0c3a241c11d09050ee62d283b909c528461d183c0941f10dc21a83e8941b0ad41598078941708ec4a64a098c22183c1c285b10a9609dc0e6857c940f0b0c1628078940b034408248d9869a2362501c23b00f128061d183de890b132c285447f890a0d2c23f49ff8e2a01e24fec54d03f927ee06083de93f3030c07644d389a616e24fbc32707b627d6355868a93e70fb41f783af094127c645185cb0fdd03ee29885ce80a3021401080fb00a127be4ec866901dd27b620683ea8d371a6c1a249bd849209824c6c4c10a3626344de84de93d710842e84335866a17324a8c27b04f208a44a8427584ea079c12f44c987460fdc17d83c312b21372263c4c70992236a4f4c5bd08a60f02478c2810542090416c88f113b1279e21085d48b47168c1e049e5818e030c31549e3837609ea46ac2fb11a926262de85f513120f024f0c40d0ba1277e30f88c693bb073c48f49db8392247a4ecc0cb0b9609aa4ebc31309f9272e11c823300f126be20b85d092f310144d746518b621d144268371112a02c405e801512ce1f3a325c6f10c9518de31b86508c7718ec03248e18bc2221c426897913961784426888706e2238444a49d58626130427c49d1817609724dac14902350dc62d8837104b5265e29785cc8cc310942e846338c6619821e3c40f0ba10dc62d8825d0bc221343a2802906e200540d187ce86e317841e38863109a221c4bc85ad06e2274445c43718bc226d40078029109a221c4bc84d7037215a42f08371104e221c42689971383270445749b58bc20f1c43188cb120f14e42e748ed839a)) (q (ReplayFast.packedGroup 6 0x12c4bc86470c92193436a88df0c66078c2c3890309f61694526418588aa02a40c3895a818b22b4462845502b6100405480dd07221eb40c280c50d7e2bdc1c588610a5e14d445b895b0d5218dc07580c1048e295456246c7848e2b14487827b03160acc0ea4391918a100429c853710c222dc1c5895b122e2bda0c2c8c508aa056c20080a90a2a0a144128247030a21842978535117e22dc26085bf12b629fc35286a311ca1b0426f858915ed0616462840100960e2c57b86c70c6e03a40608279056e186446640c58ed20284456815b08aa2bd43d686bf08020edc28a888110921d044628af707160e44430852f0a6a103c45f88b7114213044ad85c70d3e1aa457986d50c6e03ac05380c104f209ec0dd822909f607542ba818501891afe36386bf0c6e237c4d8895b10c214d445b4af7918a12a424386250c32209446682b70c1e18442d8854b04ee141c115857c95eb22b422a876902b610041db80a10a7214dc4628861116e26e43548af30c6e03ac06086250c3209e441282b71199061e20086a90c6e056c07880eb0d4a239434f86d50b7e1454440884901962284207886112f20bec02480450f5a14c446288bf0982172426e88cf09c616044f2818709f52bce35186c10d5218dc3b488ad02b602843a185b7012a091c3f68af301d6030406588a1081e21844bc87ad0a62231418f838b137e0fc2579c7ed115a1da43a18281050620943d685390a6223144308429063e0e2c254848715e30fc456acad515df04fc06b495b8b7e28444dc895a9317191433640a78086029c07840c9941a09dc13c81d11315031606480c50c552bb612182450c4d2bae2a7855715d31ecc40186830366098c2da824d049613cc01587f48ae316bc1f442fd8ff61c5455887b2837f1ffc189840300961a5435a86dd06520cac50084fd09f20bf417c838f018a03240df857095cf0a743d98773128e06c40d187f515222b96126825c95c7091c343825d03462a42570c56d09f12b7e287850b0456074a56ec40d0b992b6e1e188ff01d92b6626e85a507792b5e14280a902b226c2514c40d14512b561f880d702960b72415c82b04d92b4e349866e95a30974131824d049606cc0db86b8959f229c4f0889a959b091c2958687130606dc27480bf0c6216e2565c76f146a1ae2559c78501722aca564c77101721bc24a0c3f912812b1e0578260958b091c12f4ac38c821a92560c283050a1f4a55fc24d04961bca508c3f914212af60848153023d2aee15b82dc9573283416e4ab78d461b3427284dd0332169413180a107851226123868704ba06c40d18488866712e419984b6956b0ecc12685b8886704342194ab38f0a02bc3734ab185ba0b8c11c8972955f02e405786ec8eef130c26e42238482088a153c241018e0a9a34cc699098a18a2382c7050eee24824a3c25b04c609341258946955b252c46f82ff033a270a555c24d0de92aa61d283bc954f0adc13c4aa58f0202bc05c87009547091c4c1825b036e06cc0d386b9015e1dba549c24d0de129ae2628a929073132c29684ee85cf29ac17389208e6321c441c8731124120be1d785b88d3709a4417826a8ab307940c381e2854f0a9c1354551848e0adc13b44db8ab2154426d869b00020e9c05283c29543220c009800900221bea54fc5e50e33219c38c41dd8bca178c3ac800903b92a7606089e29537011c0ab80f0953315a454bc87b002600240088014867b0cf43da4a9584621ed2549c19b09bd2a46057894781721fd20eec7590bc617944a3401d83ba00740f14a8f815e02e437a45718c4e18a431d85710d312a363e181b311492a2e2b288b28d2f0bcc17a85b886bb1a5c1e0835d07851226057801485cf0bac17383c288670e94225848908652a1e3ce8a86951306c41314a878012004c00886bc950b08bc1714a838842265a540c247052e1a1c12e87cd0f1606c40d180af0df529fe0cc868694fb053406c4a7b860614b42764a79845a15fa38cc0090e3129de2b6860c94eb0b8c16e82b5139529ce29784c1100929b64538a6d113528fe40a8a3e94e3144c43b4a6f8806290a536c3a31499210e004884294d700cc01880ec898f02a422a84c70c9d29a64a5868c94cf1a9447284e2898f192446f89b8871315cc18985c707461a5435a86dd06560ca41ed83df09f20e2417e848f018a131a0b1c5cf048e1c5442586010d0e058c12e4a65848e07940f181990376097c13d80a1018203b2531c5430af9298613b827b0296297e04880d894bb1f74009800900221bc252dc3a30802271c1ee8a598d56191a52bc8df077d295613c827b0452294e0c581d494a31fd4527ca310f65293620080a908aa0f02525c4cb0a5613ba524c1d50d43003c00380be8d0f091c12d46838366096a32cc50b0a1e08ac2bf442f844215f20b1c02909d606e400786a08267032c1d183f9050619ac33788df134a1a4c1e080ed01d61c1c21780470266058c24886830cb118b63168687062d291e2e481c30a36291626084fc926b103c49a4a438a4e0bec4e148478012211a419c0091065287643f8a3314392906023815f01e1030e025852903c9023e1d380c3011d20ee4338a331075289e0048a26947f004c00880090ddd28f63328694867b17f42f286010ad2158440a8a3300260cf251dc0b9015e1bca425c7fb109528e6297840f0b99) (q (ReplayFast.packedGroup 6 0x17941d782830b72091c3e847b78d821fdc1e58801071617441f985cf09ea186440683710f6e1dcc0ad84550952121c307860b0572298a3dbc7fb0e2a1edc2fe853b08ca11e44bc884712e6150c30645878b9e14541e58801012a1fec38a87f30ff2161c3c985370a7214c440188070fee201449187fd11d61f4455c877312f21864406897512e62532571c7fb0c0217ec2328479160d2ae62e482fb09821014054815b08aa26e434f86a90d4a1b5431b88e5119e03c407584dd009201144f28581038a13ea475c8eb0b9d2a4648e880c942b25e455c8a0d129b05944a682da92f305bc4a3c23b05c523ae3438247130607a447583d48c9b02844c145878b0e1f442e8840f08121fdc3fe8af50c9a1dcc57187b28f6f1edc2fe86010bca20aa3dbc7fb08ca11e441588470bc617ea365c687142a069c548464d8ba20fcc1e5880102b625e422a864b0d82201c1c584a90c32121c406837111f9161e2e785150796200404a82650ba2248c1f9840f0ffa1fdc0258af50d961dcc4bc84c708aa191c324864d10061b5446f863312320f0440288070b3a16940e184fb0b0e078a365caf503b2173c28a8095128e0664580884b0f6e18040a8854f09d626c4401864905f61b2a580c1990b9e0f2c40087fb0892119423c88470bc617ec2a784eb0c86200a57ac0a104ba098c126824b0fea06c43d94af184da19a40764ae987460f041ed8ae791be1ab2539c6a70cdd294628a80951392137c53987f687970f2c42587b287970f2c3fd846d08ba211c2b087b2949f212c2fe85e30ad5234e0ac83c10e2723fc075442d87460edc04a87f707ee234a1e5c7fb0bf618042f285e308da211a04ac09516021ff42df8ae8837f14d4276409596021ff42df88030b7a202c4158b010ffa16f440585e5161216fc40183cb149e2a444048b0514a21c540df87f10bfa2b9c2e785d1123210d421b8535159a0c7c2dc8429012a2bc20dfcb010ffa10b42df88030796293c548877310122c143a7880714a21e4c2ca85910e261fcc3fc8b0d13662bd43fb85150a562b5c40289e10c6e06fa586caf9100d2c2658087fd0b7e200c2de880b16122c2e2b287b296132c043fe85ad0b7a17ec4054b078bc6211a582ca4f07962c0e05a80ad0fe92c0652783cb15ff02c405e87f494b3201c30f89af1001256e3d98a59109615844ad4a598bf618042f1895a87bb0f7452c80ea94a3294440449db8496276a528c3cb0b9e14dc40185bf0ffa02c405e8a5092b71fec230895a95fb17842dc4afb82b603aa57cc62510012bde34986da87970f2c3fe85bf142a200a57ac5cf10112bce29b85ce95cf1fec57385e50bc620ac423846d0c012b9e2fe85fb08ba20aa570c5430bf52b4e293804b139b07944e680ee87970f2c2cbc5b704b90f560d5819f0fe90f2e50a880307aa1e4c2dd880b07960f5c3fd86df08e6211c38a8597049a092c1aa891b8356098a2cbc3d50f26165c12f4917958a165e0d487b287ab0f544c187d087ab20241e583d5083e1d3c20d87f70096285440185bb10161fec36f83d708e6211c2f1891b100211dc3b9815b08121ffc1f9859901960a0c2cb80ef100a191c47786ab13b2245c14f8a1892cb106c2e843cb9012174450a88030b76202c1e58965150b17942fe4a65850a08c406149658796285440185bb10161fec4b288470bc617f24b2ca15100616ec40589650b620972524cae10c1520ae3fd855d0ac6211a2cbc5990b2e16440e183131055239e47381e2942b28541314a258996143a50ac1b30f65256e2398846922f165c2c887ff142a2892481c29915cd1b1e47782688d7f08a4115860c8c8716fc17d852713722564272458b830e1bec0fcc25503f1061e12b8111052106164ec8ad30e0d010628a80a9008223140c287ad0a7214c429b8861117e22dc27f81868b07052c06b44ff85f616fc26084030b8e0c4c26489410d3e1a9436a864109f2160c193444f835219e21c8c029017d0ace1238276830b076402083b7023a03741c888b70a5614d445f8861080606144d2869315ae20944f088a10b8e0c4c50080c101961fb412386c7121e09ec1598a48830b198c1c888b70a6a218402584030a5622fc46280a90a2a0614412828502b208c44e781e30332070c34387ec830b1b6c1c888b70a6a2184201852b117e2314020851513c222842e38313030a191c3558a010182032c27f87ec830b22843318391116e14d443080a90a2a113c1c888b7050606143f644ff848e243c13d82b7037613fc4664391918a0104054851501ba1d0c44088490e8216fc32188bf0a5e2184201804b05f61afc33186d107221aa435286370c822b5c196882513c2228422782830fda091c53f89c90b16077c0dd898311d6247a227c04b080626c40768151150a032c53287ec87230bec20185bf01520efc1e18a6f089e16940ce83908d7f02a43538941030d190e26b81d9008213d44f5853a872313740cd84da830f27844504185848e1a0c3e6404180821742062c1c30b921a7c35486d50c6e233c27e80eb1536032c0638643062901064568455080202a428a88c5018a1fb40c387ad0a7214c429b8861117e22dc1c584c10b9216fc4ad82fb030a1a7c35282810daa19044728825065a137402085810f9a13ec0dd893a830f231405485150506061445b852b0a6a22fc43085c90386) (ReplayFast.packedGroup 6 0x11f2594c249089e097412d8029033e2b2a593c421125d23464688686964b1b6405787829007179c4014b238ee228d4591824b0de22b2448d4b238ee228d412d825d033e2b22590c4490bf9276e4ed86fa963f06a43e64b1d904e0a043f74b198b76155c26fc4c10a2e137a57fc5c1145d2be61c283830c152a4603c897305c2050c307427184820aa41384a5988020fe444b4145828a03624e1c4950bd6183a4c7c251039e09ea496c0530209040608080210209245e22c8a10908722bc4568613115120be31186251189202646f894b1385200e124829090031df4421413d827a263a166c07500ee0b323ffc5eb105d1ff60d389448ff726544ec87628fef0d4c37582f10076238a3f8c3c30b4a137234cc4c30d311f4611d8235141a01e4067827c8f2715ec15c860c8e9f05bc0b280788a670adc16e82db143e14ca27dc435087224b430543d5812a202217ec9950386169c27d41638b9e14e407d8237156206a412d826305b6092c02882b903ae07c204ac2fd0f261d3c2e885cf0a6e14e440187f702c61ff41ea809505f62be20b1c16314b2202a38ac23b046a25cc16e89910c1e18442f480fb0af916a60b982e2812b0bf43c980950a2a14c45488539100a23543fb43d585fa1e4c050826304ba09341ea442d87e6174217ec1631016201c309880d16321fc457f88010e9e1ffc2d4842d0fa20a0c3fd871505fa191c47789d9053e1ecc55882db02d2272a17ec917100a173c0b1880b100e184c4068b190fe21d3c3ff852f0fee0ff4025842d0fa2032c14180ef02a20bf2315c2b911f106f60e081bd0c552c0e0a680d68b5316a43ffc7ff13c22c0a2d4c42d0fa216a411f8917100a1d3c141809501962c0c54189190ba21fdc40183f3082e012c3fe82fb11ef23dc56d4aeb8b9e17442978428922f058c40585d1122e10845754917900e1fdc2e8842d0fa21d3c14181c30a422c6c3ff81631016103448b4b1b8b92032c1fe831316360f7c2d485a504da262c27e4b1b8b921ad435886710c8a09b42d384fc9633058c4058621100d0fbe24b83e907de16bc1d880d70296183a58bc24b049a1fd234dc2830d352bb6576863a962b08a40e94b138b520f7a2aac5550336236a588c5c901960c4c500492583c624941374b0f814a02ac3134b0d8a5e25c2585c53512e12c263558a0094d3137453483269523058c40585371522201a582c8df07791d3e582874e95d72bac4004b0785f627da582c5d108462c0e4008aff82c6202c575c61f100d292632286a493bb121c524442d8ba2058c4058807085a1fdc2108916885b201c21685cf06462c14401853b15d62c0c3a785d113061a1c050819913ba1ff417d89c915f3256457c49dd848e1c54491891313ba2bfa582c7b3048e1a0a581c1631016174421189178c3e2002216c5cf0a2a17440b1880b012a14e407d8af30fee20144018557122e1ff446a86d10d4e2c0c3a7841308461ffc400845308592c0e04a80fb100a173c29c87f715e6200c0b1880b0aae145448b87fd11aa1b4435382fb0ba2193457c491791ea248c48b871515fe02c44ed4b018b6217a42f58277093e1844283857c943f04fc0a18a1e95f30fcc0b1880b012a25041df87ff08a610344004af587ca09e2152c6d5054a09ea4fac9f506512bae0b18aeb10152b0e561832c95c7103c4974ab98a3a0c4c1954a2f8a2e28ba4eac5c30ae62752548c5571005287e50f827894a32bdc1f04a4f87da0fa40a6809101ad292e190840f063d211e525884709d90f9e1f3850e935308fc4f1497587460f6a4adc32709f21b5434548eb8b4a13e2425c4d10b71058e0b188068d3716a42ce869a908f00b41854773890e182a1e5c8ff138d058e0b187f107962be20b1c95b02c5161e0658283139a07940a8865b0cba0b74477894b053e137c2d389d882c7161c1e587730b9e058c3c986cb8a7223aa0b1c7730b0e173c1e581630a6a23aa0b1c8030b9e0f2c2c38773129a1fdc297880509821ffc2e387fd100e1d3c28a809502c61f440e180cb05061ecc42584490d9613ec36e86d70ce2237c1368a11047e23da365c84b0ff615b42b9880d06e2247430585610ad210d442341639006173c1e585870ee625343fb852f100a13040ec87fd0e9e1ffc28a80950c9a058c4c18687048e11240148a110d4a2394365854f0bf62b8c31880be929b0c8c475c4290ba11dce3b98803161623aa496c2b90af923ae1e588010ba2107c3fe892d100d1dce2e8841f0ffa173c1e58801100e1dcc35288e511d629442a7892d8bf618641b848eb83321ecc5188b0304c51dce2e8841f0ffa10943fb82fb09ae161c3ff83a307e60f2c4008095085a0f0c224845501421dcc4d48a4f0c0120ae2e884250b9e1fe627a853a8f6f15b430546cb812a24b426f45878b0e26dc3a745878b0e174449183f3081e1fdc3db854f0d961ecc0d487f3920a17ea365c7fd0d96200c17d85cf0a2a0f2c40087930506012c3e8864d0c0211244dc86a50c821fe2365c0dd0d96173a3dbc7b70fe51b2e29b879305061f443658acd0b5e17ea3f9c3cb1002201c30c8a908f6f161c2e8840f0fee248c3fe83f30b9e145404a87f3100620ac2988807100a1edc36688d490570bec2e785150796200404a87930506012c3e886870332139436886910ff30cb41c588068fe714dc41584e70f26)))) (q (q (ReplayFast.packedGroup 6 0x292652483c2960b2c14346438d871a057c1958a37946e03ba58ec1fb05292c262b085fa95f7032c1fd8afa94ef06e41304a738386148458d4a45910e004c00886c493eb29cc4ec49db8c6e03aa46cca351292246c36241718afa0c7c1cc84bb096a05c446c491f89160612475c6ab0daa23ac1ef484784a61bca198c3f106620faa32cc05d042518ae2ae85fa8a172cdc48f431d8996142c32c834d0a86211a073c03f0639035650680d500f1039623c860081bf038c4838b31163a276c07d862b15e6039406f86191665037e28e85c113c2039c4ea831301be26bc59540df87fa16fc17d80de938b02a44e249db8fd20a0441049d78a322912069c3b101a60fc24bcc11102551c9e28c84c113ad1606260851905f616fc58882a585c2138a0ebc2fb0b7e138a0a2c31305f616fc28c84c109fa037e36b86db11be1a4c4a080df1401039640e82810fc9038e0a280e30e7621ec4628b3b01c6051446280fb0b02241c410828101ca1fa20a2c0e303ae0514410862311510516071814483af038c0eb8145828a1cec43d81630f91075e0718af3116616ec579858101c622cc48385cf0ba203ec4f0882110ba14541f9841711762274140888f0982171c18987e905f6091c0eb8ac5014225e44a082c50d3e297c15241d78a2a06640f484e304f61b240608b0881c72bcc07181d70e4e188440e49558f0602e4592472783ae038c2e88727081a1d3a393c0e303ae174439384170e9f187c310881a8e4f038c0eb89070e4e188440847278b02075c07187270c42205a393c7270c422062393c5570ba20fcc2e7851501f62554310881e8c57207c14087e683af038c2e883f30b9e145407d8581120e05140eb85570e9e105c4f089db0e4e18ac43b886712aa21aa393c7370e4e255439549db90a21c7c315495591aa171c27f83130d92037c584474f8c3e1b06437872f02c61f0a2a4c2e305b60ae43a7425f807200f449d870c83af2bcc399887302c61f120e4c3a308b202a44c440e395e6038c3998873116e2cec57980e3116e03ec2c08907103a0a043f280e58392152458f40e38ba20fcc2e7851501f6160448381d704be276c59880e301ce255440f87d30b8e0c4c06586c11036105c59582fb09fe280407289f48d83207c26085e107e6129421486c115c2121c24f8a51029e29da4aac0fb01c6039c2e785150ba20a043f38b2316021f7c20b862516651b0623085fc81cf206414087e081c717842e883f30b9e14542068409163e121c5958b3316420e2c07180e501ce25544dc40e387160bec561832d01c61a3c254c6c109512cce3f1828110352b0e17d838b158626e2595c7df0502205a58fc5e115c3183c55bc60b045a2b824edc5e101f6241c12381c9165e1524570860a8a93174412385cf07ca09ec0f4868683db2cbc48783e5141107ae1a68b2a8393091c12e8247165e178457c80fb0ba2173c5798979058a297c13d803d039207b40f58a0713b61a5c05e8025085212bc305857d06ae1524258c3b50b7112be25884af0115276e2f080b1012e10a42dc84d50a92151430584ab0bf125e61238b2f121e28240a68a5e84bf075c2e780fb0b02241c43088bf1666097c4508687048e07a40cf81ab04f6034c37d425f848e14544bc8b1f04bd25e61ec8743014213fc44980b1017a276a170c6930da1075e2e780fb0b02241c0a282e105720aec55b8743110625cc4bc878b0082224c11d82e31292244c04281d70df606ac0f84ab78ba20fcc2e7851501f62bcc2f08af9167617f42fd8039007a019c38f87370892153c1b7893b0ad60d5c2a1860b090e12ac24f872f08120e2c49585bf05f6235455b86d10d821a4425480e706591dce2b68772960302a427f42e1828a160448382e1046a0b6a170c0fb1602180c17088e11106058c3e642e181f62c042e883f30b9e145457c860f0c1a121c2b68b3910c222fc3f684c114a22284204849d112601e4020823b0f161d3c1704a518b920c4c0658a5109f12ce657c8b3a960301c43a185e10c1a2b86570857c828b0adc0a28af58076280e01e827c828b0adc2e88af514120e0c2e78a0302892bd615b807312ae2cbc2d882530c1e0f9406c4a038ba22784501807312ae2cbc12980d894070adc5048383096212645018a2a828b051411d81eb00f2053413e4145856e28242e885cf05c2287c0a285b115ea2c020a2c2b705c2287c50480fb0ba225742be8357028a127a56cc5f50dfa1a8c3668ad88c571c5416d862b05c516064838755167216043b448d58b7e235259dc5e10ba22bcc38a891d0bfa0b8c16d836f09662cea2c0c5e101f61d8c2e887650b9e145457987610eb21c0c2c0875f0c4a1d4438a891d0bfa0b8c16d836f167705044b982b712f22cec0b1856a96770dbc1ab854308fa182c491849e8b0b1834305814f093d160626083f3082e27843ad875d05f6171c18985850b0216244ad458585f616fc260858511a92ce6579876101f61d8c26085d107e61d942e78515120e1d542dd85570c3e1d7c20b89e10eb61d7417d88d50b8e0c4c2c2c6c914d21b542c284f895ef2bdc27c4b37807600f413d4b3585361dd2563c24d158d2cce3f6828110492cc640882810fb12cbe0e582c304ed05161f2890e813302640a24aab84c609740cf81ab15552cb60cf81ab0d8925261258948923702e448d4b2b86ae) (q (ReplayFast.packedGroup 6 0x121603688f887fb01b44b742ad80da0ab203cc06d00f10f9e23285611489046e092812d0876046a1c2c7710b961dfa1c1c7ed0b9622821c0c06d142e004400483590d2d0d461a887ca86ff14c429587a486eb0f9c13d4351943a11b422e88330bc62c221a7ca8b11890d1e54c85fa863322642b287c0859b11dc2308473100105b6127827a80db01b443f40e9943e1ad435886710c8a27642d384f880db0c6443d806d0c362052036c06d059a21aa036c31910f601b45ae89e280db05b4441806d01f621dc18c887b06fe0e0c3ac80e910e6173c29c88510c3221bc5ab877d0a2e26bc43342cd90f60c644f089e282db21fc0368319059a21bc4f0886b164e21440b6887b135e2bcc43388730aae275447988d4863301b41c18385110e182c3de85b111ad0b3630f887a82db01b407d887681d32bcc036c06d0f39031618983da80db01b443f4035806a09b203bc1c3145d01d605a826280db01b440a807516ca186c43d407581d221bc4f0806d102a0d1c1a78351018a200443d816d0eb205642e883f3048e173c0ec807700ea1a1c12e82cd14be214413d852f14a505b643d89ad0c4a21ba062c0c510de03a643d806d16d10316036881513c221ac074816d0eb203144f58850818b054443d83fd018a0b3612d825d033202844e740e993c221ac036881506fe0e0c31f84b90842105c211847110a2219c3ac8883018a16f443d844904b609740cc80a114ca167c50840c583b20e0403b83850b6a091c12587dd03a629cc538406d83b20d3c03b806d06a20d1c0748af9018a20040b985a9146a0b7411e831904b619e42d882cc818b2d6c3ac8af913c221ac5b3886707f203a43ee80cb0b1202a4062804b14e603b443b8649090a237c43985bf05f62502062cb5b0eb22d9c43380a915f2278443583f901d21f7443d872106ea0dfc1c1885108422a0c4d984bb096a21dc4398151089216fc26080c514212d9e4d78af896bf08f417140e981d21d645adcb5d15f32be443740e996b6221c43d80e913c7186443740e996b6221c2e883f30b9e14540ec89e1135e1084435886710a20e8c02580e88b132db43ac8285050620543ee8b5f15f221bc4f0886b16da1d64142881505061f744d7886707462d9c42883fd009621ec29481d901d303a424288730b7e0bec2c48867048e076403b806d06fe0e0c25c82e3089208bc11e83bd0d0e0c6435489830332024433289e303bd16264d7886705f616fc1fe887b069e0d441a38173100202a44a086a50c822394196868703320e262c489c881d326bc43382470b9e21444f0886b07fa21ec390837500ee01b443b853b07121a0c31b823d05c605444d78867048e0d3c03b8351068e05cc40080a901d2030413d87fd03a92db657c89ad10dd2d9e57c89eb10dd2be643d8b67110e2be42f0861f11052dae059826296d3189440a4b678c3221ea242c52b09092d965b2888696bb108c5ae4b6580ee01d41c183850c222be42f682c696c706cc4de4b618386099a3cbc2410f2d0c660d181b106310e46343839113052d7e4438b5b87060e145ad4b5d82ee18fa5adc2b70c2112161c0838509092d660ac88f0859b2be41664b5782e611c425c4b5588e217f209bc13701d526365aa88c70c2e20824b3ca7310b9189e2ab898c895712ac305459f8d4e198a137c5250b76067417f862684cf09bc2cf826684ab09544b346e18dc2231c2f9861f10852d563108613104d2d4e110857e909b103c4264b51916a230c2ab88c8934f06942b389a6969f1e8c11888a89697157c5a54b4d8ad215840094b4b8ace004a370c6151085189e2ab84e48aef1784032c5fb06de17f200ec37d0c76019431386e1003a08c42bb479785521e5a5a2c24904b92cee230847314b92ab60558aac9593047451a8ac9168a097405c8b3b0f611d4e1588752969311c45a3c3710bf92d1608e8a3515922a4c0d887b09593098c12d824b15912d0e184871c9683008402a4b3f834e0982549c24b15252cf602380ee967702bc0d186f0967317c40898290868b151c1a24b3384960972588c8b905461f92580c66904d52b6651a894912361bea566c5cf00821e2c561c7cd0d0e28d4548c1a303621bea528c29f0542183c2f683d4929f16cc27648d3809a03fa062c51f018905c60358170871314741c4467b8152234a1c6c049071905162e3814489b70ffc33d41bd8bd606f2047c0a5011d031614180c489b3136426d4171807e05c21c4c3f7071123ae29b8acc91a716f446947f195f22a42021c5bd15b100c60188042871b10141c6414587fa051234dc3fd14a119ee2918ac289f716fc3f841bd86ae13ea01ac03503790bae175869a85fb172417e42e58cf60b92180c94f06011dee2e388ea8b030ff42c045178a2e2c0227fc51d09fd1c163bd870492a32cdc4a849d58a2e275250fc3f71621177e1628a1e8867177c219408f848a023a318c0050c6129ce1418a7291ab146446a42718b8a09c206fc0dd01bd29ee2658a7a95030a6454042e9806e0ba258bca990f912abe05d8aae951f02cc5474a998ac22a62545ca8b0f91289e3de8a26906721fc4194aed84922c5a525c03f1495060e01f8182864300fc190431f807e0c7a522c88700122912021c04700862bb2598c9d9165719c431e48d388b2234a592c449077913f626085bf07460c4c1fb82fb09fa) (ReplayFast.packedGroup 6 0x2fa63b68bc7946a283412d826304962f1a152c4890f9109fe13f82a50b470a143d582810b461faa152c2cf04fe0a1414080df0c3a17442e789e107e6108428a8be901f62bcc30d824701ba22ec42e889d11660c4c2df82fb098205140dd827b14c203045628a0103320a925f4c27f050a26e630d87a88c2f185c30d88c48c771174004427f97ce18ec13f89b90ecd18ee5f3863b0ecd2f9e30d8765135a187213fc2cf04fd275e46b87c693531b5426089d71352199a5f2c7cb17c706c40d186f297c3067c37d4bdf834e06dc00a40c587460fdc0624bdd8052024405f4bdb921a19e45a2809700520bca27ec51909f92f665b787aa8c7718ec3434a0d941a06a40cf81ab0d7128363c781b103461af231dc7cb03462dcc4c1415d82ba18ea1d9c111141a25e404f805d0b5e0ecc12b4bd58d0e243c4c18277005202440c5870094af295c3244bc38f162b1c131894916e32dc43c54b958f962f543c44903853a2e545e1890297af252456540538b7e014a5eac25514752f4e329864896e302e437d461d8c3a2dc25e8c2470bce200c0b6828e974f1f0c5188ba6979306ac0cf801481bf037c3c84bc5978a1e3c3c8876d14622f244c14bc5978a2c8a0b6c98301261a1c0b68029031a1a5a5e7c0af017200525e6c0b90d2d2f0e5e58949089e2f0c12d4bcb8eda1e3c12a8bc9815e2f1e05c86bc978b2f044a48687177e2f0e0148aca97832524131825d035606a412686b8977f091c46b4bbd8f56168e12388d70f95164e2c985a2977706b445a40538a4e014a5dcc6250ec92ede0cf81ab0de92aae5558949151d2ed62b48a3e9767179c2fe4bb18bfa019450b847c975f11e42328b4c899b13342774bad88f215a42ff4b7b927a2eb405a8b7b0d892eb649e826304ba092c5d5c6c503621f3a03ac949127a2cb403a86c48d0b02b405a86c4862f280434283169753050c25049b992922dcc131825d049a2dba4b5c7c312d6098c48989b8974f1e045528a350b2b26e413144e58a9e2722102c125024e0174102811508f51386270859509c92e8e1478ba305292e963e682990f652c1629182fb160a0c9a5ccca311732096a5d1c14702312e8605a8a88973f039c287425784ae044458e8010973b08941654a2d838628b25cdc1b30f950cee4a1802d06750bfe0ce82fe973306c43734727834e06dc373462d83861c9a186c2490bce18b412e4027804e0c325cbc1b10f852e565a289028a1f14ac287427f8f56208c13f87ea859705041654b93836e1c025c8c19909c52e3e27585fa921b09244864b8d8ac2004400486b6905315843d8450f89962b7c2878007031620a25c5c56516ed2de60d8826085ff0bfc2714af58f8a0bec3dc49bb96f22242164c5bf1375040e01c810282db00ec01e806f00e22bd40b682c8971300241854b87966e1a5a5c2c6190f91292622183b493ab0e8c17d8a4913a916ae4ea86450b552e0e30c888e9703067c0d5870096ff02b405a870096fb067c0d586ea96f728c43e74b798b7e22d25bbc5e70bf52dd623c8a448237046c0a38124937306c4380462d815a02d434b43b98dd606c43e0406986f218b2019c033006e2804394405385f6252c46f83b91371008e034814101fe008c0294b73815a02d43794b718c3622a218ec52b06392dbe0cf81ab0de5212e2f1884a839f003c0e7449d893a183a5b6c02b09e128ce15b8af514652d36004801316992da62f485eb00251f460e687d0943317a450c449d893a01e2184c5ed030d06d618481b509e52d9e0ba816700f12d962b481dc96bb231c2e1889c96b717ac24d860a943b28743c44b578ace157c4194b4d80221bd25a5c55d144d2c0e004801100261b624f1c7c30ac2278a4acc5e10c1916762ce859b0b2213744ac83c495f30a7c2b684870c2127c64f885c50b861f821f3c5fd00ca17ec3c683e70f9d25064a085c10b86226a55dc5e10c15060e28981830a192ac631088c294eb15e44194a718af213442894a538ac220ca519c5e10a6528be232847914b9287623284791065285644f85c711792836093812b027e01fc0c04a0b88ca17f2503c47308c22912501c011002927ce004801100261baa4f1c0110012004c38049cf86120c1c1ac801100260bba4e5c011002600243734981899e16e24bec5fd00ca1184419424f849e25f20e7c1cf0a1525ce236845d106525be00986b6908f0944423417182e201e2299c53312b9220e4a080e31105035615b8abb05b6021c4b785b1166e09dc10e80d492df0adc4ae860f0a660f94501495190c614e43d7487f889221fa485c90b10c1250646085c7114523ee31088a891c7126c47148f98b921f8a479c18b03a521fe2a7896290f7103c210887e90e721cc43d44a98716101441f868f02b612a246ec8bb110f171c44e48838f4e171c3d0487f914e171c44b48738b9221ca43dc7e70b96226a43bc7e90b962272439c5c70fc121be58183e880db01b4505486b80da2d32433c06d169515260368548827b01b409e47d180da1f4206ac06d01a921460368a1482c701b40b1471580da1c5240ac06d14e91f760368ab0819301b4064400980da0022008c06d00211ef60368a328ef301b43bc479d80da272a009c06d00251df60368a0c8eb301b447d472180da281a358c06d130118fe03689728b4f01b44a8459f80da27ca2c4c06d11b9))) (q (ReplayFast.packedGroup 6 0x10341f741198fd2243c4f082770f522cbc08c414996ae1f2a08cc5cf141207a424c8a5f1589016e167898d00aa0f54150829f01ba1884461860f0c1a1fa4123890f0b9e02640a682770a0e297c06c86bf158a003c02d409d801e06542584099921e183c1f285d080b707a40ea405581d2188459482cf131a0b5c16882d30c42188c14f809904920374148828f020e07e4307860d08820524113854d0232003c0fe80050016024c04e8779089e01e436782610b72016c100818f0a021734454842100aa12ba0fcc5bd0f1222ac05484591796047c32a8a108133092414f80e9059e037408e8b39030e0a44087830903f2026434b860f0dc21bac24f86390de10c2612483b717aa25fc45440db818217b406e830911962f8413280db15a6218c42688c10c4e231a370c0b916f118e6124829f051e07ec0fc83b705220f6451685cb01960fe41d180e9061218e42dc8a510c1a121c38383dd0d6a028431b86cf04c203bc26a81b10096140417a89e70e3d05b6418872912410266124828f05220994370816d12fe0264487469783f209244bf87810e5e2a940c38b790d2d18e6124863911552f8612485ed0fde1e3413b8a350d0e0974014818b0d892f562f68b39030e183414783b513fa065c2dc40c5850203143f54bcb92fe227a0b6c16d0fdd1b8637087e2965317b4463430996520c2258ecbef11510c263b687af061228345e54aa98d32138a4bcc5e500211556226869909c6155426e42578bde2c72093c249001602bc4bc8257024d11362268aa8977b06c449e8b30972b002c00186f4972309a413581c7038a27925c5c18b14c12db61188bbc96b3091c51a850a966300540d187c8960b091c53080730452297c487461b8a6a173a074c0e90c36230a30ec3cd0bf903a630e89e10c3a26bc30d80e8953f178c54f40e9960a03a4447469d817a02c437946398f961e245ca8b30872718e434e839296632ce441989bd08de01744bc8be2965702f405887009647215c44b87e314e6229a28ec51d0f4e14a442d451d8a3a147c3cc4b13819623bc3558b12818b0b3c14080c496272c4c4ec4a7794ee1ea2588c0bd01620052557c26304b6092c5574b058c06186c5ae4b01805a0bba57bc4c1165626522cbc59707a52a4e54887cc949302f405886f4947706ac5f048098ab6137227dc28116020ff226cc7ab129228d451d8bd904c50f0e31287e282ab2c3c0aa419d8332098a0cdc0a90a4a100c17d8ad7101219240cd819d11be252c1e184fb074a1362516c09d1491285600480130d2d203e5b6880e93ab18dc56b48838b7e220a316c5c90c59269e2f0897692df172c598416d848e05b2469c5bf1609220e1fb89d48e272e2c4b7469985da1a62011c14b00451b861238bd485ff16fc17f462d8a3628b2128c5cb0c59073e12881ce8c77220c50a44fd852e2d6203bc5c100ed037e2e384fc818b2b0406f40698b8e031201bc03700d1185e2f085fc8c0f05d44694605899e269a1a7c4d7069d0db62f986e0804f0db40134573848e2a4a1fec159015203aa151c3fd0f91076e14e878705321f241fe880681d3076c57980e884ff13bc40785670abe0022074c2a304fe22c407488b284ff03ec0ed40e98ae60a8c30e81db04fe180c4f08b2711322164189851d135a1d8430287e5162203a2302cbbf0f890a8e15186048593100c0ac80a90e260b22302c1db01f6186c45d42a38c2e2f9c30e89e10b7e076c13f861d0c0a181c31d83a309822c9c3ec82a30bba025422787b89353151426a42a385462cc411f88d70f7118ee59388548c0f18140ed827f0c3a181c31d80cb143e160435a81990ce219e44c380948c77100c2df87e9164602a44ea46078f82235c5188bfd0b6209342fd85fd0dd6158431d46058c3a076c5938605177e1ee2302c1db0ba20fcc2e78515098227ec189815d0c0e181457b80c482bb0e8c17d84c10b7e26a40ae80a10d922e4456249fb977e1f024d4c3a30b7e0b2434f815d86261aac4fd89a882ab05540ae4ba387ee0b2253bc787137325245e78bc083b726e430e89eb03b516262c4856100222e8c10386788b1315ac2a38249052a2e8c002800f012629da0edc61d0c2e16240ed4b8f8bce2e3a5c4c563144d25be2f38bf28b130edc4b7856503662ff449b858909e6178c2f28b8892df186c3e44489802200244b741db83b612225c6c5e70bfa17ec032845d14cb1ee44358b8c8913186c42e41db97ce18742448bf90c3a185c17d81db0c36299404a829717f52ffe3eb8bfd17fe2fd62fe8bf50bf52ffe2f185e510012ff623685690c01076e17d861d04fe186c532809503b62fee3c3847116aa18042f28b1683b70a8c0ac80a915ae191c324864b11de237c4a586810f2e29bc0ed82d894cb100c2f38a650bfa1e1c22480a914ae2b5a244c48917f3186c45944898912186c3f44bf78ad22972414c5e70bfa17ec032845d10522972244c9e10806186c44e87c909121e1c0548ad711fe0b225fac56108ba20025f9c5fb0bfa01942ae845d144d2e3e5c7867897e32e7c206892694cb11c45d948098a4a100c17d8a65101219725b8c78b015e2dc25f7c78707fb092412a83fc97972f2c4de412782222fac0934bed8096078a1fecbcf137a06c400a800b02222fac4bc812704af017402c83fd0be2095a5f5c45f08de095e12b85ef0021) (q (ReplayFast.packedGroup 6 0xfe41f1c0cb0b9613ec1fe85990c920d7646f8b2114210d164618333092e2aec074837113320e02199c62111910126477863700910bf616c89a115ad012602480f085db0e8c065867a808f011c14280dd05da038c5f442ed808e0a1426c878881c3002c001800d0fee0d62023c0e1008e0b5e3c086250f0d011e070804685a3172c5894047808e03a41b885fd0bf6019423282a5962e0a8e31289e28543189400a40e181d20384023428b81d203861b88b4900b71dbc2bb8bf4809301240228b90808f016c3c58ac300b61e2c04c80e106110076118805501d2070c28f899516c20bf40ca82450486031c2b78575008e00720cac8e705b103863f6884911021d0402a8ad90f5a2314118812b101609040b888a107060fe406588f1030a27640a884870cd619b433788df0c6626940aa886113ce10844d989970666145445b88bf089216fc4e980e1142105561188055009614a4492855901da07040aa41718f5a1fb41db80dd15ba125c0c785150622062445b81fb117e28e4282886116b6182c201804b05f616bc2f489ed15420304237819502a228a2095c2490f9a095437086fb024f04445f5812680b7016c0958170826b091c59b85ed057a0a3c0c38687130606345e6412b8c420a92083cb0503a9016e0b8805d00b6026408386210fd1041e0748055094a00cc08380948067172c2de8032820f1884151405b82e2016c02ec62311f5016e0838099026a076402a83b701ba044c2068add092e063c1ea8311031218843f488b3048207ec45d85050c1618442d7805b07d611bc3e489090296035c02e80af025507ee4ca898b148d065651b8328831326cc5f8831e82e318843c340338bb600ca0aec3d91166217445d88dd02b9041e310889c80670fe41d183d901960904135818512de19ac337837b05da19d446f869305120a2c0198106828b18843d441358c4229da089c5ed12fe2b742068497031e0b0415f860b007e14140b84107886204d42a0818909221aec587835c81332ac4464405585a206540748099053e0d1402a8285018a1ebc12380fb120e09dc46088630376051457988b880ab044c08e80e900aa02644668371053e0edc06e8107115e1a5c0fd41078226047404c829f01d20edc06e810703f7203415087ef121e1a1c5ee8982820f044c0ca83f901d2015404c88cd053e0b3c4018bd1020e1fbc06582d682270264074878d03f606541ec8055119a0dc41db829f16aa17f4032811308ca203452282a10a8a1fbc12385b9146a0ed20fdc0e901320154466819507b20dc43a2829f076e03742ff847903f611944068a4505421fbc123868713062d6451a8029013a0d520fdc249119a0a3c50b8479148a07ec3e74345813203a4465411f82b202a408f419581d2026402a88cd06e20a7c1a282471146232c2e885cf121e0f8c13b85b90a06065435f84e713511afe04c80e900aa23341b885fa87cf0a5c1f346b593c2232a1a2c0e901321fbc150880d00aa23341b8829f076e1ad4089c24910062ec40898065068a17ea35ac0e901321fbc150880d00aa23341b8829f0d2f09242fe80650bf611741a2c34514891956236856912c518e6200889f12fe22aa04cc0e901ba015404c82850c6a0dc4062829f048e153231ac8c901c61eb21a8c35111550fbe1f785fc85ab1e2c169c0410b9d026604c82d505a5162e36585ce8a9b18342fe8439064b01942fd85430649089e2a682270af90b5616a80dd053e0f642c5462781ba162e0748371095d0f0e371858e870301942fd854310650b5e0b080a907fa2f4c16b42d585aa03a41b883f907460a7c307860d090e0f0c1ea82a10b161dc40ac80a907fa0f74324859111be29341c087e287870924401828f088201942a6832586b20c9216ac2d501960f0c06580e906e20a7c4ac8381938601941c0458b8bfa17ec2a18a2e85ab03a41b883d9053e037425782d48963075400781950b7210f41da42d585aa0a7c1ec887701d20dc4258858b11521e1c30780a9090e296a2c5c371053e0edc3f482a10bfa17ec1ea8465153209245ea44b1853e0f6443b80e906e20fe41d1860f1692121c3c3815901520f7216ac0cb0fd10b4e04c82d300aa232402a8acc85a701543f680550542202c124813701960fe41ec829f076e183c24387070d6a18dc1fe878b17aa1b842c5409985a60a8414f80e901ba0b541b880990fc212be487860f029a297c4c1409985aa0b4c14f82a101310e961d283c087df25fc032843908f90c960088a14813303a41b8897f064a0fbc04c862511550fbe074837112b2183c24d8577070317ec2a18a5c864b03a41b887e90132230a16ac0551142232402a89e106110b4e1ea824900aa04dc14f82d311420a3c4ac85770bfa153450b89f285a70b4c14f8055026e0b52169c2d300aa0c2641788ac85a7015409b829f0612092445080650bf617f4147854705a50c2602a8137053e25fa16ac24905a90b5e22a811e85ab0a3c307860d00ca17f424d854d00260e02169c45d13e504de2f085ed101500de243849912ea01e4192807b006d04c6098813683f32e8c573806882db21a40b6405580aa0466167898c80b717a42f5800916d2280a02ac05b00aa0a7c1ea82a10c46188416982d705aa2ac445485b101ba04643f4890f0b9e174406082770a2a0fcc21081bb10ba012c31a80ee831f) (ReplayFast.packedGroup 6 0xbec56d411f8f86046631287c881b3076448140478196271c52d8647094e23bc35580470b3220da023c3cb142100660748019008e026e14280c511a21eba023c0e90032270400c80e9118e232c02387af013623345a4878d023e27ac4314047803203a402388a3118e232c04d88cd16922bcc59380fb0f1a22e443185171181026e00c8118808f006407486b4806f17f45fe856108ba291200ec43f0945006607483b701ba011c0548019003a0a1406280e301b21ea401b809b0c6a2bac1b880e30f42091c54185cf0f320dfc5d186a511ca096c0a2c5fb0332139204dc01901ba00740718285028900de00c80dd003a038c142804701b21ea401b86250f4500de06e83b7023a03a406280e3006e030414287a70c761e841fc82470ba2173c210853b0f320c4c50086ad11be034c31a8371095e0b1404d40d98032007406e80e3050a27843d186250f51007600e815d00320edc06e8aeb02b200640fd824702ba00740748047023a0edc06e882f06e212bc2c585d10b9e2c7c1628037085214d424f80d906ae10f400784d515f9056600c81fb048e011c0ac80a9003a057452c805d01d20edc06e88ad06e212bc2c585cf058606545a7852f134612c458f415d808e007400c815d01f628e40c4819483f7007413981fb0032011c02e819b01f6062429785ce84e707ec00e8019008e09cc1648a390313062416c862510b90b6631287a9098e22cc265852b12d21f22164c1fb01f60062139c1fb003a00640238a3901f606520fdc047003a057452c805d033620bc0f9c6250fd2048444e419b94b21f8c44b81211159057600e80e903120dc458f849b02ba18941a387c8832b215c3d1811f1151062602e830882bb17ec03289e2803b0064216801c821b192446f80d3815216f448b401d803a00640748047015205642e885cf048e2784210810d01f614ac08b80d306e205740c487990462268c2838abb095612544b187b90ad229920c4c047003200742e88421021a03ec2e7852b13c2045c0ae80e9048e034c1b8811f0f4a0b24060827b0a0e12ac2fe411f82b2015408f415d8152217445987a915ae23fc5d140d38152010406985bd08b21884508885d13aa1aa2086c01d01d2006412385cf0ba210844f08047023a0edc06e810d02ba01041b884af058a062429d80370137297c06c8ac5013613a457e4189848e2bcc5df81890f7202a43e284ff0f8d0626054885d117622cc1648a9d01bd05761d180190b9e1454023811d076e0374310867b0182093c01b83d515e6176c0ae410d803200744f082470b9e03a402380a902b204741db80dd113a18840208371095e27ec01b87a104e608c44d14037848e243c13d82c303aa003c003818b017e2b1200ec0370032011c1db80dd003a03ec5418bf10092045c09087d50e1e1f6c3ec87910fd204343f2412181d20dc4054805507c5045e39488691062227442a87a1113204362df819a8093125c0c78add0a0a2aea00ec0e9006e0dc400c80470152056402a811310e6012421089b3125e007408b87910fd21f9411885bf05b20d7433f401d80aa1f843948831113a226c3d0823105b219f434088ef0daa197c00e404981d200dc1b8811310e6011c0ac80550092043408b87d90f221fa408fc23105f9045e1d180e906e202a40ac80cb07ba121c570410d8fc2227442a889b0f4214740e1823100960652024c01901d200dc1b8811310e6011c0548af3009204343f387e90fb213fc3f2410d81d20dc4065810d07fa025432381170d561cdc50f871e809303a44398371008e02a40ac80550fc221a4395883110aa226c44c82fb022e0f5412085fd08920efc34f80490d51045e4a48bdb135217ea089c497156e25fa086c0550482032c27d40378032011c0ac8055006e034c0868041118a279c11882fd10c1043602a80470152006401b80d3076e037422c86210fd20bb444e818f021a062445d88b31506217456b82fb14ad04363f4818f02260c440c483d5116609040fd40d38f5218843d640378b9e010429b853913c218843f488b310ba227406582c88033168c00c88ab003f1894461401981d20d14461833306e21cfc00f801907e6100c1fc863910be227c390831b0732125c24984b50c1611b453a4019803e13d4422887d0e7e1cf40748047068a230c19983710152056408e8055076e034c44f83a3022e1124236845d106614fc2bc8a190c160b0c15e83d5048e2db442582d9076a19f433f8681011a19cc355865311be192c08f8121157a0f042c983bf01e2043400c85910b320a241af88db03e600da08bc8c3066603a45a340d3892e182c2bc8973092e182c2bc897f057a0b1422380d31065007e074834511860ccc1b8801f07f218e444f82c3092e045c305401f908a21f439f873d008e0d1446183330152056402a8381113e10c415e872107aa01ec23c844908da1174419853f16da0b6433e867f0ce6194c46f8abd023e04845088593077e042c086801f0b320d7c46d828903e6248223cc34508620b0c07488c306660dc44b184790922298c3054491892a20cc2b087ca88f3230c19984478caa1f2a218c381068a230c3138332870303a41a288c306660dc424b897f0c160b0c08bc57d06ae0e02069c3af088e045c12980d30a121ffa198c3f106620c7a1a2c04711860ccc1a280e906e202a402a87eb113e))))) (q (q (q (ReplayFast.packedGroup 6 0xa5e3e382970ec6093e49e8a310412093a14bc8bd0f8e0a5c10242a387f210045674205840a1e1214bc7a703d21f9c14187c704aa22342df82dd0e6e0a5c24288a7098e0a041e3885a852f08cc16d4281894a226c53688ff02a9095e24588c084ab095451887c684ab244c37380bd04aa098a113c8b10f0a089c51a872684371c9c3fe824e801f0b740f487e7001e201412085b104ba096c2d780f305b60a5c12b88bf11c217842f282a905021d8c151878513a205940b9888d0942086c45342a38b62275c08e82db001e201412b88bf0502178c2f289cb03d223842f087e70b62096c12e82970b5e0a8c5fe87c685471d8c0f487e70552021c0798241114e05ec5d480730546244c446821b923e086a151c20904790a062d8825d01fa174445e42578b62096c12b81e90fce16c412d825d052e03cc2d7873705021e743e3428183d21f9c0b2814302d21e1445382a305022232151c10d0437086c44d4297852e1e9c0f785cf11790a5e14188bd0ec60a2e07e85d084370fc41f58a4b1179003e2d8825d04b617bc145800f01260a3416d81fd8402086c0fe428b8b62095412d428585c60b7415a806c84e702f4373404787560f2402341e9917a091c12d8285111a07a440f801904af095c3b141e9850a091c12d825d0052173c2e882730516047405f809104f607a409d428b8ba209cc2e7824704ba096c39b87851566214451a87fd0316142c207853a850b091c12d828192260952139c24704b6097449e802901ea1b9c4a4813a84af24f412ac2090f8d093e13180b50dcd089e131825b04962aca104c1b103461b9a102ca3514622acc54486e6808f16cc1d6804705e5080e2dd85570a4613720fdc441136905d617182db02ea0ab2080c101125907ce3e48bbd04c5076e06589da81e703cc0488aee83370d64009800900220bbc17983d0831313040e181888277091c52a4109891a04241f086af0275014e2b08bb4806b090415380348093149c55685bf1296237c0298a43014a01220cbc3a301960554323864911de237c1368599149906562908bec831318f4338826c830f299c5d1418581961aac168877b15f20f82086c10d02a906060a0811a82fb29c458a8a1882e305c43da8a31127a098c0d886ee82e302b405a86ef14621ed20b0c5ed051e089c306415d94e62222083c247020e29820aac0a915f504de074889500321daa095c6010bfa179443541278ca217f2081c03b020504860db81a705e5045e2e887ca81b7091c5c34037803200dc06d809f0f3e03862f085770bf617f42b08461150d027e04f80db006e0384089c5e10352174430e826281c300642f080fb0aee17ec2fe856101c21c62088c55f0999036e04f80db022226bc1844111813e036c4d7805c81b70064449801901b3188444740c58ad2294a04fc019112200dc04c85e101372c244be40378f961f24312803680b7222c2048896803f183400f860e806f00dc4d787c2806f00643df401f890e15b434d401981d2007c04d80e9003e006401b880d053223341b883e6806f007c07489c101d2007c00c805b0f1a0a7446687cf0c5e00dc5bb408b817202bc362405b81d2016c1b88b5501d2007c4e0405b803e03a408e82490e8a00641db82cf01ba23342de80d90f9e1ebc12a86e10d8a02bc5638111024e0ecc4c18b630332095c457820511720584200805b0b5e17c404f8a45027e0da41b18181010a01ac46382cb0462036a02dc111030e2e7414a401f8032037400f8281050a03141238bc5052e0a741ea8635026e0af42a6405581722b2a024c45108960eec554404790ce13ca00fc01f02aa03a402a837100320f5414b805b05ad007e0aa80e900aa0dc400f85fb0bfa15dc09585f3076e0374124854d057e0af40458049022611f452c8357086e10ec4868295032e07f410389bd0142045c0f9815500aa03a41b887710efe0e14023411783361e02089c2490bf617f42bb89b308ba1622024ca39009211f4070c435163d022e074805506e2007c124854d02aa17ec2fe857702560edc16780dd0116038423e8429086a10dc2e6860b121a139c280853a81c3037416783b700aa03a41b8812b003e0554124854d01160af43898b8d051620a42018121022d022e15e82bf049217ec2fe857707b201240be847d06ae10d421d87ff052a03840cb86b103fa08241038203073626f45a0808a80930124089415580aa03a41b885fd08ca2d542fd8577054904d63128b168257015400f8019076e0374095813502aa0f5414b85cf17fe1b2a0aac90701d20dc41db80dd089e17ec2fe857715e617442b584290a8612aa09ac0e906e200642fd8577026a0f543eb82970ac203ec400849b163d04d607483710bf617f42bb83b7129203ec579824913c226a43ff847c8257015407483710bfa11945aa85fb0aee047c1518a98823f047448d8bd6803f015400f835080ab00641db80dd00aa2a04343898307aa093c0148091026a02fa02ac11f119223143a088491102006402a87ed02562e941ea829704821e2c0ae87ad02e222841c183a307f2032c4ec81850cda19bc24386330c8a26940aa8861061226cc54188b7117e16fc57b862d0bae1eda0aac04b02aa03ba0b8c05502e20c220aec1a9178504ae184812b05a9047e00c829907aa057408f882f00320a743108b1c82bb006431081da82b3) (q (ReplayFast.packedGroup 6 0x2c00180ef0dde040c00c892b0e7603a436286250e5e119c4b186210e85040e00680ef0e7e01bc033803900761c0c0c789ad020a040c547817e831f1cec006800b00061cfc2118701001a002c001815f8c4a1bba077c15f01de1c0c39f803b0072257c006800300161c040ca873a82a70dc414040ef8e7e057c1a6834b00e203bc38f81530e6629ec4d98535060624d42be84ed0b5a16120a9c0ef0e3e1cfc038806f00ce054c4b2892a82a703bc38f873f13d60d340af8239050603bc38f85bf031e1cac1d180cb0b961cfc1a58071001a000c00585cf0a5e003c2be858502a6175c3fa82410311063e1e3873e81df037439f815f0e7608e4132803f001a000c00580ef031e1c040cac61f123a1d0a077c1950e660a9c1f9804b064608e414180dd03b20034001800b0e56032c07786ed085216fc17d83a315b6028405486e508de05cc13185a9025a082c0dc40ef8e560a9c1f9815f06961cfc11c807100de019c00680030016105c380849f01de09044ff82b10bda183a077c73b0472032c2e5804b05061c34077864711de09ac14f860f055f1784140c61f0e8503be1a6800d0006002c07780ed02a2056c05086e5050226aa0cac32303b21cfc11c8265032a1cac5398737173e14ac183896c832b0a9c19182390506037439f815f03b20d341328071007e0034001800b031e102438086ed0a1e003c2be82ab0fea09040ca8995053e18342d886830d71065611c81c305060d34038800d0006002c336866f0c6626940ca864f045e1b9432c86b885570ac42f6860c854f174439f415f8e760d3439f80710afe057c2e8873f054e1cdc297871f001a14ac39982c5172a012c11c8283007e00f428985b50006002c1f982ab13c226bc39586ed019616fc17d83a311ed0aae00687450006002c15542a78e8a1cfc01c800d000600ec00582a705861c0a153c7450e7e08e4006800300160a0c15e87330a6a1c7c539872b054e103415542a78e7e08e4539872b00de00fc01d89e10b3d057e39d8071069a15fc153874506961cfc11c803f007a0034288800f055e1c7c1628b9505060af439985cd0e7e08e4539872b00960a0c037803f001a000c01d800b07e6103438084a107160fc42d9894f09de0bdc0cc832d147a057a162c7450e7e00e400680030076002c161c95f05550abe038834d0afe00fc01e8511001e1d1439d873f047200e4001803b055e1ccc15e82830e0610742128942857b08e40e18aff0dae252c36e867100e201bc03380030f2e27fc5bb874316320664576825a855f00fc3a2873b00720034001800b06060ce41ca82ab8c321c02153c03f007a145428f85110e6d0a9628a803f007a14842938737144a1cca151c5cf0e7d0a5e4d6870284ab118412a429386ce0e72144c16b007200ec05980fe8503118c23a835884e70f044f48449168e1d0a138c72b007e0034001803b00161b141b887f707e2182c2db832482bf012c4a9401b8e361c8c01782930556057c33b80eb01de006c3144257975a17f4584846506b109562398358849f27dc3b9895a84731c440018573166d089e3b287a9113a259c3f44221850600ca10dc4850f3a0b8a0fdc09303f505d60ba82dd04760ab2102c04f01a208144ab8b66842f178447e4209854e290411182e9107d03e65b380f912ad08162088a0483d30b8c16e82390559058631f849c801f058445f800f103e188445d41618f8e003c40f80e9118217840b085fd0bf615dc230829682c3223445e800f103e00643b189ad114e189445d415384920ac40b0410b84921d4a047c10b011d029e0ab8b3c811b031c0a980ea801f0234458800f03661f1a007c08d04b622c413185b11176029c00788a7044e047430f8619117e23040938065037a11f2053c7fd12261c9c127400f894a023411388b104360374007829f03d21f9c44680a9014e1e9c14188bd13662b3c15185cf10b6032c02580ed0c8e192447788df0ff6034c12088bf171e20120fac26304b616d440740a7811a22c457988bc811b1f1c104888d117a081404688bf08b2003c11085bf04360a7c0f487e710ea20f439b80a7094a278412a8acf10e6230450980cb0746034c156869f0d46201447786730d561bf4120829b04e21c1c33382890bea123c26284c3042e07d42ad82ae814f229c30f88ba811b22f410d8209111a0a8c2df8205023a28c426b80dd001e07a43f388750e6a0a94453815b04ae173c2e88515081e216c17d89c50d3e1aa4352863711ca0a042d885e711c209cc12d88d7173220141ad81990f4e02342198aa90506029a140c5fd0bf6019423e89a9086a10dc15e4257914e07a43f3873711360a0453682830d3e1e9c355816304ae1c1a15ec5cf0b720cc41268582854b2ff413985fd0bf6117414bc561139509ce2f285e31395095615c84850fb9082648982091462093e13982628443176c2ec88050562230210dc763049e1f1a039c54f0c85003e14b88b1001e1d8c49e821a801f22f414b822704aa223405488b105ba05440f487e70e6e0a8c00788a7159e12144d985cb01960e8c16d885b15e608bc11088bb0f4e1474141804b07ba273424381990c2219e4460882d1009003e14b822701ba047445882dd001e129416d808702f601cc579823d117624dc30f88be852f0b7439b829705b601b445d8169114e22f438a86191181) (ReplayFast.packedGroup 6 0x1bac0658b1b0626187c00f838d038e07140c286fb053e0ac4323868b134e0f5455c86e5008a056c57d810901460b92033c0ef0bd217ac1ac403f8e7e0a8c006800b0006006c29b86d90e7600fc2a785570bf61bea01fc00d0006002c362803f00361cfc151853902be00f421483d900ce01c4037892b03b21bd40c786ef0e021adc202873b071614dc36c85150076235430f86d10d9a1bec36186e30b1e08bc17185fd04e2054422489be807f0034001800b00361cfc15185390d6e14dc36c806700e201bc49582fb0b7e057c01e842901c6076437a818f0dde1c04202873b071600ec260851504721724077856d16b60aac1ac83d50bd20904306829f007e235453486c909ee1b1a01fc73f054600340058003003614dc36c873b0aae1bec58486b8807b0034001800b02be1c0400d873b0e7e0a8c29c86b7071600ec29b86d90982145411c85c900e201bc03382a707e6104c20f86eb1256186418982fb02a60e8c12786c48077006c39f82d50545006e00d873f001a000c005803b12ca1ada01dc00b001a000c00a8003001a002c0af870102620034005800302be1c0430c800d0016000c00d80390dd61af439f8239007e00f436288e111ea1bd4539834d04aa17f201cc73f007e00ec20489148037006c006800300161bbc0af82a10e01006e00680030016019c038806f1256006c37a80390d6e03bc18586bd0e7e051436c89b70dd60034001800b02be1c041ff873f07461744568800302fe2bb42da800d0016057c38082890dca11540388067014203f412c82e309e608f42a785650df6176c14d898882ff01c4033825d0d0603f45af4145801a000c005806700e201bc49580390d6e0a9c39f800d0016000c20986eb07460bec2df815f0e020ffc15280ef047200fc01e82890dca11541de869f0d4a1b54472865704a200541c586190d8a054c1a68359028a0b8c117861f0df617ec2fe854f086a1edc2c74145801a000c005815f0e0203f430f8263028a1bea01cc73f01de000c2128971007214d4187402f85060b8c16d8151053e26c433482688037000c006800b0d7a006c375802f0d720034001800b02be1c0400a86830b6224dc098c61f0df500be006800b0006019c038806f125603bc36c830f02621adc00a80030016003411c828302be1c0426386e505f6012c15284010e4600bc1c5861f065a1bec34680490332096c35c85b104ad04c639f840f0071006e0068003001605fc35b873f0c360034001800b02fe1adc033807100de24ac35e873f0db2173c39f800b000600340af8701047216fc1d180cb0b96006420082830a2a0b4400a81c3098218640cb86b90dca0cdc12e80a104e61a7c35488ef0daa18dc1368267119e090c12282410262006a19bc239001a000c005823f0b622bb40c482570bb61bea01cc15f01de019c01f8039073e0cda0bfc3d901ba057c4a6873e82bf1cfc11c807100de019c006800300160a9c1f9840d082e108421186eb12561adc37a80cb00320e8c377817f0d7a057c02582830db20bec2df8adb014202a4372826302e606e412e85a905ba0924105811a82ff1cfc006800b00060a9c21186f500ce01c4037841702fe24aa0bec4f5085d003e0be800e827713d409d4381961a003a083c4f5020d0cc627a833086ff13d45914375932e003a1b9c8ed001d0dae5cf800e863b0c740074367931e003a1b1c84b001d0d7e3e8800e839f073c007435d89ea21ea1adc4f512810d36538800e8307060c007434b86ea003a1a3c985001d0d163c9800e867313d458f41bd89ea06f2199c4f5149503ee07d800e864b2b7c00740c98192003a190c839001d0c7e269800e863713d43184309924e003a0e8c1d1001d0c1e18d800e8603141c00742fd8af6003a176c579001d07360e6800e85b3141400742d78a56003a16ac531001d0b46297800e859714b400741d589ea0752164c4f50af90b16289800e8587143400742bd8a02003a157c4f509a90a5e268800e8503132c007425f89ea0c820cec4f5063d065627a853c8207246400740ef82061cfc006800300160a9c2118417172a1bb4077817f0e1103be00681030e7e108c5ca800b0006105c37680190e2e103439583a30472032c1f981950e3e03bc1b9836f0506012c0af873305f616fc56d80a101521b940b9812c832b040c077836506d61cfc01f803908420cda0afc3230e7e08e4132803f03b229cc287873682070034001800b0e021cec077861f0e8615a438640ef801a000c005873b02061c04077815e831f0034001800b01d200dc36240ef82060d2c0378195093e03bc384800d0006002c380873b069a01c40c7819d0afa0abc305419581de1c2439f8103033a097c38f81950e06104c153425f8e7e019c01f8039000614e42078300833b03ec39f41958e761cfc077870915e61ccc291800d0016000c49186ed05f616fc01e8039001e13040ca84e3033224cc35c4195801a000c005873f0e7603bc3848af30e66248c37681030e021b4435389c50dca0394140418f8e7618643a241038e7e278407787090e761cfc39589af0e7e0034001800b0dda040c2118b9502ff006412f87168207003400580030dda1cfc11c80390076040c38b895f164e17545ca871f0a6214dc007873309fe1604050819c8207003400580030dda1cfc00c829681df019c038806f001a))) (q (ReplayFast.packedGroup 6 0x5ce0b98016831f105400b418d8026004400486b282fb108400b415787462c1a09ec423002e04ee30f887880bb108c02e412b86fa0de41bb84c10a320bec4ad40f786f60de41bb804b0a420cac34586ab0daa0f6c2d280c786f20df427c40a782c6072c07b895680b70bec1e285a50405010e11b82da802f005c4554035843a23ca017c24712ae181c0b1804504ea03fa011c4cf01b5007e17d86e8802f005c3af801f04b6098c05a8022803f005c3af893d172e029c38040178086229400b828105ae00d4184805b03b21ff4017801f0d0e07d41978324805f010c54640178086229402d80351116006440d801710da1ff409d87e311f2070c454851f025622bc2e885cf021605141f98535012a215c0178781048628d45c9402f8096090414185bd08b202a414d802f15e208bc06381e30cb6197433188ef11be1be44d28223077e0e942fa8a9b05f2154c173412b825622a209dc043114a1ff402d81d913061a1c09d802901221c02021c0170086180c1b64043802e00d44458019103622bc0a285d107e6016c021851b0b7a1cb441a886d0216025409e829f056e1f8c47c828304822bdc4ca83a3074e19ac44b88df12962ab41e3885705f623542ad8554827b0b6c16e87c3046600ec30786110bd205f2085c6790562042c2f6813c828b175c2ed83d50cf20ac4085813d85b618340c6820113f9010e01a888b0032206c00b80430bae17642ed88af07aa0d1412482b10e4a0b6c09e82dc808700d444580191036005c45485570086090c0cc805b0a4a03742e885cf07e60b4442b842905f6012c4e486d30da21994348832d002e17cc421858d01aa079414187e2808700d444580a9002e11642e885cf07e60b4442b82fb077e1a94472851508b2010c14d83d509c2066433c405b80b60db400b405b8f4600d44458019103603742e885cf0a7210a43608247056e07b201ac03500b61e8a01ac5d1006a106c20480dd06fe091c489825d04b6142c0c58b2a80b725240ab40358ba200d402d80a794621f0a02dcb2b04b900d6204841b01ce215c1db805b07e6005c01a88a50b6a16c412382490496008c3f18b2b014e145416a88a90f4604ac457800f0e9e005c2dd8557025622bc025834503fe05140c2c2630332161a0a2c22f028a1f0c02b81b1041d04ae3098016814f03ec192403582062bcc2e8841b08121e8c1bf82470d061f0a011c24b049a1c0200bc7c31156005c40d80e9115a238445786170aee17ec4f18461086a10e444583390c1608b400c80fb0ebe093c1c08a3116fe06141318023058d005e00b893d04a1005e45585d11156005c30d88ad115604ac12a875f04ae07ac00b89070f460f1c44b8781111602a41f98449106a21b445285bf14221a7c35486a50c6e239412c851505a20d7426082ff0f8628c4157818f012a00d43f18107130500d647780cb0506023c053803484b3173c455401784aa1e043af8257111602a41f9812b089222ac45688570b9e145400b853705aa229426085bf05f60efc35288e511aa138c078c54f03321fca00bc8ab115a1d7c12b84290b9e145442b888b07e604ac22482550f0220d443687a304b209b412d86790d0e16c42db824d012a1f8c2fd8065017e153c23e8017086a03c4452810306662b5419840f18506012c05485bf05f60efc2ce869f0d521a94477863711ca088c53580f084db1d7c12b8857115622b421485cf0f460964025851504aa1e0444580a907e604ac2248199005202fc048809704da229417d83bf11521a9432088e507120cb2136c5cf020613ac198891d086a2ea42508269829e0b7212cc12b04aa07ac456825d04c616c4125824d0bf6019438084eb036215aa12bc12b079a25aa095c8ad0bfa178c09587c28373096c12e802911d206e41c8818b1246142a12ac11d174d09463e18a3116fe1652127c98314622dfa0abc9130e022e0448840f181e203b40ab89e4827f035c0a5813f05bd09161c782e8837f0c0c0df412b82561ef430085fd0e0215a44bc424384c6096c1258aa484730c4c2e38a0105c22352043c2dd043a04fc04380368007208400188a8846302d449e8014843711cc2308a968007000c10d420580060a120bac00302e907a6001820481f3000c07c41c7800607a20b0c00302c1011e00180468243000c09041c580062c020c7c00317b50616001830c82ff000c1af416380062d9a0afc0030a6501b6001806c82a7000c2a4413d800604f20a2c0030fe104c60018162822b000c40a410980061f72064c003019103be001879c81c7000c17740db80060bd2051c00306a501e6001835480e3000c179406f80060452033c00306910116001877c807f000c3ac403d800618fa01dc003132100e600182ac806f000c03c401f85020b5c278401b817202bc5e78b3112890036001834906a60d54419800301d21b1401b82f505e6006c37d8afd0bc2006437680dd06aa0bc406d8aed0ae6185c00682cd0dd613f4118801480371bcc00c86ed0c4626bc380400d881221bc1f6400b80061774154824105e60bd417888ef0dfe1e5c4c3899513b206ec06082c50dd60fc42b684870c11000e39f85d1001a002c001815f0e021cec30c82a30e7e003400580030036076401e86f5031e1bbc0af87010a721adc202873b071600ec29b86d90982145411c85c90d8a038c033803f0072) (q (ReplayFast.packedGroup 6 0x237c10cc8d90f1a02a41df844908b22d1c466413982720864139430d95e6232a017c0ad019a00ba185c2d70d0e260c3fe88eb036e041c1d880be860705040bd42ff84a217e208dc53902fa175206cc0d90f7d02ce02281790409020616d82dd02d201b201ec16b01662dac0a982dd057600f4036808111d2046a17bc56b06ae0bca108c1b3064103660ae80d9102e223c1088895123a0424449861f042b05a40bc80ef007a0b6a108c6130c32224c0af8a9f0bf50366074815d112a247406c889283bf05b417141a7856e177c07782da82632efc098416d842a084403f8141034d05760ef815d112615a42b087190bca17f421b82a7086a223c0b686190c4a225440b860f0c1604240de803d14620af403f829515fa06c412686ec852b042415c803f1445077e2e7889082bb223c06c8817112228c40ef875b052a1bb40d8868704b61f7c2d885d10c26225409881090f3e187c0ae817902d20d1401b429581b2205c447824d04b6083416d82e3052a00f430f817883bf2e8417b416d911e077c0b682958c2622520efc2491126077c2f28b77107610ec14a820704b505b6124825b0216205c0d880d91126077c0b68617040e01ba17bc93d0dd908960b48179006d077e44985e7112617ec03285610e3106fe470893682bb05f40f5815d10a5069e112803682db2ddc4494039838e0b6c0bc803882af05f40f580e682770a9c128813a828717842fe8b09167504f62b08bf6818724140d6815711c203a409e8905028617842f285e30b5e16c40db81a7036606fc0618795150e09742e88103033a0c0a061c905034e06fc0d9815711c203a409e8199028617842d885ad05fe0c2c410817110222a5429487510096100c0b682d7063a13b418880e705ee0ca434a86650186077c56081bb0696174a0b6c15711c203a448281a7037e0c2c40881710ea2208429481b3152a06dc37785e7012a06642d8816d0fa60c6c12e430b920a069c0df81b3036e055c09e81430bc217942f185af0b62097408185d1033a289c181c06702be24f404882e907e224fc17342ff91c204f40a185e50bc61c645c1815e837f055c09e89050bca178c2d68535037e13b400881c483bb094413881dc837f055c09e85ad037d017e02f82fe85d7017c46d427380be0e4a134c05f0d3100c602f80308403017c175416d84820aa40e182831339055e5cd8904828716c412d85e30bca273c2d7814302ae11cc1eb81a70162019a0abc5e30bca06cc51341438bca178c2d78029001211cc1eb413d8bca178c2b18565144d04ee0748a3e8093017c3e285250e162bd43dc804b07160124346832c81ef02bc05c80b3018e03dc51886ee8257110c22285b881ef02cc06380b3003202e40578a310de9031e3a580190f69018e050826280bf017c43e406184e605e400b405f818e22041a18341067e018c030805f0ba2173c1f9851501ee21c409d884f027a04ac0b6413b8ba2031c440813b02f904f60638881040221942de837906ee055c17d859b14d2155c43c40f78b9e14d416b813d109e21a42e380f6827b031c44085d1025704ec0f540f784022194216834306820cfc031806100be04f409580f7028504f61008865085a173c081851502ae21c207bc42d018e220407b8757027a1742100c0c7110204ec43e811383961742063c113018e21f40c6c1eb0ba1057e1288600822721f4100815f031a031c5718af30ba2248c43c884f10e20fcc43286190256221447085c902261f6a0c6c15f018e21f40748885013e26dc3ab415f818e080443e887902be204c2e783c70ff2186444288e10319057e31288788227057c40940c7860621a410085c704d20c2c18788710982031c36d8693061a219443c887d0c32221408987ba8607080418783030ff221a410085c704d20c2c18788710982031c36d8693061a21944b2887c861f21e413482010c32221447086251026063648e85fd00ca15740de818c861b0dec1bc83f512e90c2e28a83038b9e21f2134c87d10d209a43ab827183da1742134c2010b8e0d0c1a0833f00c6018402f85d107e605f40e5884f10ca03dc09581438f362bcc398401d84e217f400e814304d109c6153827104d2128a0abc37b06f20ddc0ab420190fa0c2c44285e10606213c1a18341067e018c030805f0c2e112407d85fb0f36153c100886510f214a4216830d02061cc2186c5bf05f60de41bb88d30b4a29a2100c44906860d0419f806300c2017c1bd837911ea080423b87570e0a12a443c430b86160c0c427887d0ba2173c28a88790c320fcc1bd837906ee072c0f5886510d20e8c17d85c313ed0c2e1a1805f00c60cfc1a080610e62040c43e430390fa0b442e742ff8b761552005c5c5001506262e48188832f172c0cb42f9894a109a0bdc4a502f50bd6252848085e7129423e42ef894a11ea174c4a508510b9e25284a085cb129424f42d5894a11fa00bc4bb002d0b3625c8016858f12dc00b42ad897a005a0bcc179002d05a60b480168557117c00b42a788ba005a152c45b002d0a8e259801682ef05dc00b4289880e005a142c40b002d09d61cb801684e70e6400b4271895a005a136c499002d096624a801684af125c00b425588de005a128c46d002d093e1ca8016848711ac00b422388e2005a10ec419002d0806234801683db108c00b41eb881a005a0e5c417002d) (ReplayFast.packedGroup 6 0xb6a002c7c9000a1f3430f801c800b00143da80e9005e037406387bf11c21f3c00e86170bf6118409a40058f960074017804f0f8a00f43b780050f1e03ec4a48bc1000e1efc00789070f71003e4e286a511ca075c07888d4800f244c05e86b8800b00bc00e803d0ede056c3e5804f0f8a03740ec8049000e00143dc804b080a1f242e8806b0f7e102405e87c101ce260c12e8263168a1ec42d88199005a0a0c53980cb00ca1b7c5698009045e003c16d82e314360c0a035c4550152136a002c049000a00bc00e803d0ede056c3e5804f0f8a03741e387c107f625943df839108aa02a42df8a110f621aa414181da809300f43e5804f003a1f242e8804900ab186447040498bf617f4032856b06ae0bcc48983cd16661ae201ec04f003a00bc51a811f0f1e00f43dc840500aa02ec05c87bf0d72092c12d819900921f2202ac02f003a047c3c7803d0f721014027825d04c616c40cc89770bf6282c3df8049162d00f63e583c7003a1f2430c87cf11c200f2027c7cb0be6030c00e85fd020617ec1a780cf037a18643e7401d8f9603fc081801d0f96045c0e587bf03d61f041f980d10a9e01543e680a701fe01ac3c7802f009e1ee402580dd0f8a2bd429385bf0bfa033411187b1048e06e200ec7cb022e072c0f580d1014e01543e680ff00d600bc06e85b10bc2030c2f185e50bee289c1b2825d04b6007401488e9059a05cc05f40d180aa1f3408c80d081ff01543e680ff0bf601543e680ff0233178c2f2815f144d03fe2a787cb022e07ac3e081cb0f7e05f43dc80ff0f62173c28a81190f8a130432684c882331f2c07f87b10b9e13ac34340ff8a9e1f2c08b81cb0f7e05f43dc81eb0f820fcc01780cb14e608e43c78af30f89034602a85fb0f99033e2ae8b8880ab045c3e487cb014e00bc1f981eb02fa072c3e087b90f7e16f402a81030b8e0c4c068878f14e61ec4551845901522ba424380cf0c261f3a068c7cb15e601563e581eb0f82072c3df817d0f720fcc3e4802f0f8a155c02a878f01a21ec4065823901f503463e581eb0f82072c3df817d0f7200bc07d864d09fd01563e487c50aae1f2c0be87b90a46072c3df8af50b7a07ac3e083f3014e00bc06e81d9009603343d885cf0ff2073c02a80d30d4a239453f89c880ab1dbc02a8982819b0e8c14180cb15b60284054876f02e60b8c1178184819307641ec832314e60c240e5836a814f00bc06e87cb018e044c3df403d8c2e15dc2fd8465144e150c4ac860b029e0322017c02f0f6a0464068402f814e1efc3a587cb019a03fc3e785cf0cc20dc4068802f02ea1fe40b3803d02ef185c2bb82f7123900f616e82b1007905d608181630c2e15dc48e84651695058e2fe8577037a0bca07fcb8501a103e65d98b7706de0bda068c74b04e21f2a066c7cb0e96033413840cf856e183c30885b10bd20b241158276819b1f2430f87cc814f1d2c47a87ca805f1f2c053806b0f96033429b87c50a721ee43e480e90f6a2e140bb88f50f7e16fc01787b10b8213040ba89b70f661f0412085dd074616aa053c0a70f9d03362e787ca814f03ec57987c512f61ee428c84c111ea1efc2df8af5136e17443e487c107e607b430f831307460e2c3e688d310fe29a2035c0fb0f95013e0be8374809b0e1c1e1404584a20a9c008402f809a013c02280a7005e24a2027c0a700d6013c0f4853912622c2c212825f067501360ec80a7005e2f62022c04d01a2255c022896102c604140c180fe809b029c0ec804d019a2f64026819f01f2033c03680cd014e07b451581ab035e06840bf801483570134067819f01f201ac0368a2b06b607b420f83f30182029c0cc81cd035606b41898a0105c2075e260851903ad073602680cd16fa029a0cfc5d1033d06ae45c86191165066e03c80a300ce0bd40cd419f814e01340668b6e809b255c0b18045020a013444f819f043a2244053895702c6011407f8029108e2a9c46580a100d6230c4418bba833f01344ab8163008a03fc19180b705f10136022841f033e07b2022c0a703ce0134022827c833f255c0b180ff014e255c0b181ab133e06ec0cf41ad970622520d5ca2b03de173a0cfc96100ea01ac19180a70142067c30c81ad01bd067e0538029005e1baa0c1c41316e5037e42e888f01be22ca053c0a7040905fe30c86c4814f08d405340c9886a0b92035c1cd02fe01ac0f8804d019101ae0e680c900d6091c1b9802f033e06ac4cd82b703050a3646586131191060e03c80db0afe060a064c247019101c61d68070846b08d40b142738bb217743b4893d0f5a28ec33c880a81670814059816900da0b6a0fec29105b60a342f781fc83e72b243b8416782c6059c17e8345057217ac30889b705c903f608480fd03e508663e788cd064608641868895119a23842fe8b0904e61e340548937117216fc0328a45086e0a9c22485cf14620f1c16888a3055e28442dc86a9048e18dc3f7828315f50c364708b09140e17f2139c46516e901d646888cb00ea22542e88273119a23842fe8913079a2cb41314273918e174430f81ca80eb01d41f985d1119501d603a830d117101d60ec807505f6232c10cc9510b9d01d603a88cd06e2086435288e503b217ec2a788cb0b9e03ec46a895080eb277c13986ad00ea1dac3f788cb0236063407d8863143e228a10cc07504321daa139c0750ed6)))) (q (q (ReplayFast.packedGroup 6 0x7608480048007230c44782710eca006400188208037231c0a580e900361fa4001c8c30ba207b412385cf031a003c4c18687005229840c58015179e041c048830b03a209e447482b50005006e461814b031a2d7444e888f001e1ea442080b30eca0fe40658283003a0f54124867904ba0284014801b0f0e1a8405f80d301261a7c35481fd11de18dc14f826b04ce03b404681c10061006e124801b04b9007600787a90506063444e80cb04ca231c14389870cd6237c069878702e628d400e82dd043e286c11e8a31019d02ce002893d174228c400a40a58402293204fc1d1044901f605289f880d308b4164400f801e230a02ec1a5162e0392007c069001e20840a5809f0eca01742e84069801e20840a5809f0eca23142e785d10bc223d407d897b136e2bcc28a83f3111e217444e88b3074605fc2df82fb0982153c03489630d3e2c92007c00f0eca252449e82310305003e0078af31165003e0cf89b90f0e03ec05483b70e72135c2df84c1001e231422c80b3031a046c44e888710ba0fe41d18a1101be07e418982fb0a321a7c35284c90d561b54320855b07be13e403e8139064d02ce0cf89b90f0e03ec167890710ba271435288e503ae23540cc854f000a24e40ef8042801f067c4dc878701f606b434f86ab0166003c483885c8167067c07d818d023602cc44e885d143e1fa20d6c19f13721e1c07d80a9035a063408d889d174621720d6c5bf015211540078a11035721741e3889c834b179450541a18c2a231a0cfc88f1292244c58881839792098a072c0e50bf6178c2f28a9682f707dc0024177841e0012029c91d0bfa0a9c02941619142226418c80c30bf505062af8567152d01de1258b3e807b068403280770306050401e8b4c80ef06842fe846100ed05060cf81a100ca17ec5a685430a8a1d9c2e8802f0b9e106c0d283cd12461fe413180e7058a23cc01a822905b501de3b3802f834201942fe85cf00ee00bc16b803d037a2d32017c077021617440c2817b05d21d940d08761005e0d140b081ab01f205dc1f7835714620504084807f052906ae0d085fd175e2c243a5417b8b9e1d941688535005e1d8203bc76b030a18643b2402f89ae06140178749155606b40d5402f8b9e1d6c2df84d7033e1d340d085fb0a9e17f40c281d90ff20f1c0bd819909be1b2436a80770c5a1dac2b681bd005d05ee3ad85cf09ae07643fc83c70eba0e8c2e883f30b7e067c3a681a10bfa0614590825b04c6092c0508a8f078203e434f81bd0daa01dc3b541419462173c0cf81a10bfa10d450585fb06ae06140d8820d0dea0b6c1718ab502820abc15e817b0c16286a07cc5fd00ca0bca037c67901f22ddc5d981b10ad2081c03782f2835b04c40bb41a59292244c5248bb704c506863b285e10ed618640c2419f830a1d9c0cf81a10ba2173c3b281a5035718643b541a58bc2085c15b895d060209dc13e825307ca29f20d0c76503421d420cfc19f019a1d820d0c625030903360668004833f1d9c2e885cf0336135c3fc840f048e096c12e8b8b020d066e5df8004830b05d43b3417f898205fa0bac175030700143008b650bf905d60ba81dd03032c24002417f91aa01a43644175854e09445a641718a9e047c2794169836e0b2c1824167946200120afc0cb161e0c5a0a7c93d0ffa2f7c118826280c702a4459878700c628d45ef40ed81960fe4076414b918e03a441041478aca001209ac2110009004e0d280048023004c004801105e1049630f88c2823f06cc00241178ace0012082c0190ec1025614180dd04ca04142e785d101421454168889d10aa039c02581170b5a16c42f185e704b602540cc85e1023227c41f982830cb6197433188ef11be252c4d28691041229bc0e58888823307840f281bb045e0b1453c82da822f17f403285fb079a0ba415389f30ac21f02082c25d04c6092c12683b8820306c400240ff84660012066c0c3126d02ae0b8875080bf23d448986f5001a1bba01dc05f007602ac16a82a30ba102ae5188173146a048c13181b1015500ee02f8a31076e244c01d80cd02e62abc0a981b1152203c630a86c4819b0334068c3cd0ba103364898a3104c606c403380a305ea044a01dc913146203bc119803f007605a40b280d104ba16c430780f080bf042417182dd01de051c02f80cd022603c64898a3101a2098c0d88a910d8a184c00a40d1817a0f340cd40cd8176034202fc2dd05c603bc0a38a3100be0b5451a80d1017202ae03380a305dd017e08a805f01b228c4171823705ba03bc0a3829f038e04240c680ab019a047451a80cf01a2022c3098b7081a3098c1058124819f2f3c5448014819b025412080cd118a1e1c3d4889d050627d406940cd819a1e2c309878c819b0b4c063c0950536184c3d78221114502ae3f487ed0c261fba02fc2dd05c6071c05582d500bd02ae0778a31146a2a3c0c0820b04c5017e0e3810900be264c171823705ba03bc0a780ab0ed21d94309876a815707b40828101066a005a016c52708060bec46f894b155a00b41de40698b8e0c4c35586d513ba01a2053c2fb0746237c4a58ba3077a113410180ab014a115c13440878096148c2018a21048a0cb202fc2dd05c6286c0a5821f006d013e46b800480930a24480403d8bc618aa017c60b0c1a0aec172402d8b4a0e9c404805e803b05cc1714007810e) (q (ReplayFast.packedGroup 6 0x334048891d007a09740a1826312461fe41f981510aee03842308b03021608fc141809514ca0b6c065804b053e27ba022c61f1049005600a801f122601bc131401f8e3a007c1eb4015805a185c00a80b10006096c0b38a930c3e2c4200ac0b1017a000c12586fb0c3e0052020c16700be02f401cc10104c500b601681a1000602440b389130c32005410d8140805b000c016810101be244c0788a92805b000c4a2891304c602f436286150df5007e599801f04c100a63f680290ed100ae00686f4805322845398860803f0404038400585f6012c20185bd0cba198c46f894b005a2ab44d2844d14d61ddc22b807d05d5000e00f81130ba2173c0b380d907e607ac0be81ed0a2a00a40cc811f020200e400180050dea1da41268a3504ba028402040058032208440c8811104a1bbc2ab89c9146a1b443ba86a701a5000e00185d103da044c06c801f0c060dc40024029800617440f6811301b2007c12d85b1005200160ba8019000900a612d82630ba207b4089801f01b203dc12680bf005609241ea85b503d6059c2e780090bb602341f980d9006200a42ab8171007100a601486210ea101063a8875d0eaa1d1c14e83a3022a11642d089890aae00c201cc105103900a600c881903921dd200fc003001706a400e400380061742004c76900822dc2001c1cb03da055c0be80c7013e00e40c6802909ae173c00580510006002400f875d0f4222843fc8094801300e40c6809f018e05f40ab81ed0016000c0b388610122011435b8141054e09440044045812207b40e58a35008a025a005c5cf0a2a059c131825d168a066408085b5049a0f5450680790dea1adc375828314e6012c005865b0231000e06381cb0c26000a063c0810191027e2e8818d039605f40f6809f0fc21f6400f825d04c604042b9409f807206344c1819b013d00e607a8038805303d401480398072209a014c167005209745688263049a040436c4029805202060be85d0805306340648051010222643d2885904e2044c01485d0810303240c680cd00c616c408985d1006207b4040801f0c26242a040c61302c1007e06480f5003e00e6076898d1049007e0f583f301b202840648029003e00e4028809f178e1db43d280c70f22040c3d68a1f15ce034a028c0cf010203f4171822500a208a40f8403981b202845d1869f0d5600e406380fb0336287c44187e8818f02445e38097054e09445434097828218042fe80bf01ca04244bc4039807203ec01886130f5900e606c88830061007e06481850e9209cc06780fb15e6096c3b0823f003d00a601481850ed200d63098030805307ac0ec809f07e60364050804b005216c412485cf07aa031c0f987e90c2601042fe85fb054e04f2014c25b0332018c06c80a10b9e14540148a730fca130408a40298b9e145412d80290332018c02581d902ce055c1f980d9014200e40c582e307aa00d406387e50de2045404b84bf0b720b142a58b52818f0a0c065882c8073173c28a825b0332018c0ab81eb01b205cc151822501fe00e416d829f045208b416284bf0b5a17f401881150f061f9406388b6822b16fc17d8186813f059c04f40c981ea01d441387af10c6044c2e8818d112a0fcc0f688a302ce1dac09b80a10192027e1238115020e027c53040c980960e8c3f780c90506032c45c85bf02b104de0b3825d04c609345d540f5822617440f6813681db0cf409d80918bc60602043c2fb010d023614c8b3480e7053c277406f81be071202ec8c500de231c1b880b30eca003c3d483b7118600644108a330fd20a0c2e7891d00ba2a2c3c38163098e0232037c8c50037006c02e878680370edc46186030296003c3d4811d08aa0334459806f00361fa412385cf0d0e260c0cc80a101ea0e443508091012e045413d8279007e169c114807f03aa0b441b1885d00e603b207ac9830ba2003c07a823110560d9a00dc3b711860474066806f100e22cc12082a90036003c3d48283098e247c0d540538506070c0cb400580a6001201dc03b000906a610a8004834f069c002413d827a00120a1c143000904c60988004834b06fc0024039807200120d1c1b5000905760ae800483430c34002416d82da00120cfcba10009010e0218004808f011c002418b838e001204dc09b0009031606280048223044400240e181c200120c1c27f000905fe3678004829f219c00241458c0a001208ac115000905063de800481df03bc00241399276001202cc0590009015e02b80048237082c002410b841a0012084c561000903f611b800481db084c00240e58ad2001206fc1a30009033e0d480048063231400180310341018e34180048063223c46280030b7a00c40a280df0fd2018c00288b31186173c2e8800f0f5203f4518876502160a0c1ea824101ca0b4442e84c70f0e28d406740e5801e1ea414188b30ff2103c44e83a301960622031c88f1186173c29a885d0206067400787a901be1fa40e185c909ae17441f9810b029e1ff41ea8765044e0904141806300962bc406088e3000a2b4434181b3028216d412684f30056005206fc247056e15440038aa6811b0b4442e4031918a000c4178820803702cc3b240039186223c00d80030062208400c82710ec900c63f485bd001e1ea42e8818d07e607b40be889d0eca21741d180cb0506012c06488b305f62b6c054878702e6) (ReplayFast.packedGroup 6 0x1061d780bb068d00e6001809a806f000c3f54001800223840468003018a17ea013c1fb00490006013800100860032013c001001a0324084401f8156035407440018002001600588c88003044c00280030f5626ec4648115001a046400387eb003e0f545a885db053622440548459012e17d437b86fd0daa023c35186cd1186227c03a873d108a149402d826f14d6217c00082850d12018418a8109148e03b41838570803f02d4013822505be034401c4017814e0112002c00d0076007c00680050006001c3f54005822a003400180d9119200dc1ea82410bb6010400b80051185005e03a803b050a018400b82c70212093c07c810501d9001600187ab023214944648557022a003406c803707aa09042ed804100ea0f64141873d108a00ec42f804b000a01f416f80ed01c208bc07780ff015a02ac2b682c903c604bc41981c101f6021c166868f009901f600680c701de042a020c7ab1376003401d8119113e01f402088c280fb1cf4422803b064601f414f82df01de037c07680ad015620cc07d824f059901f614183a3019606241fc89d912de19bc04f84c50d26028201bc0b5006d0106292889f07f21cf406e885f0856012c17d809d0d5a1a34383832d090e043a006c05f00de046c03e800d0081046e02f80d90033006408ac06f00f9043e1c3801681e706143b440e78156039a068c0df01dd02c608480ec808b02d40764039814e03b2013c24901a1007e029810f008a007c0c78026806f0924068803901de00dc07a82de800f02c400340c982f2251a01cc0a7019200e2068c0a701a2045201cc0f3052100ae03a80ec801b006406c80dd04960934015800d0071046600188b4822b05ec147410f80a601142cb4027804e0092086c0750069012603a8048821700ec1714109818e02fc01b4107815a0416055883280b3016401740f187da053407841038b7228b414840e7852e035401a82c500ea039a034c03500d203b2017c129005d03ee12a802e81f30aac01740f782ca00ba02cc059005d02e605c802e81eb05bc01740af815e00ba079c10f005d03c630182e6806b182c01a40ed8c1e00d2074c60d00690386308803481bf09b401a40d585da00d2068c2bf006903261608034818f0aec01a40bf857200d205dc49b006902de17e8034816b0ac401a40b1856e00d2056c5eb006902ae2f48034814f17b401a400585060012050c5cb02bd027e00c8132813b0fdc053405b8b7a016a04bc3f9039101ce0c9809c8027004c039400f801e089a038c0cf00e102561408168807f00fc0b6408d854e2a12037c00300dd020e04182928117096401a407d80061d9a003c2470566001c13c407584ae00d2038c0fd02ed002e4618ab1104617cc30f800b051901be0b38b7304ba067c55f4025825a00ba010c10117820084012806b827203f40c8817680bf000c4114055854e09444f94053817600ba028c0030f550116121802e808309740b3800c807705cc01740358006232a017c0030f1100b61258980801b02dc05880bd001a2922014c0bd034616d40bf401d849a02c40bf401b80521eb200acae70e0d002608f814709e5000e0168009051600b400180090076059c00e86850c3202ca004c02d0076059c004801501b2000c2e7802f008100262e780450006005406c80dd02ce00b400d80350011006e30c801a808b03740b3801501b200b400185cf00aa011445c81a5118e187c004404580aa014401d85cf0ba203740b3801501b200b4001801d034e03cc02982e900be0b5c02288b312aa047430f88b711c203e202fc00301ba005401d802d01b2059c2e7805100aa00740d380530ff206940204053878e0b4429a895511321e9402987e480ab014401d85cf0ba203740b3801501b200b4001806b05d20b4402a801d0082049c091805e80830104004406b8006005403585f3008101ae1e384d7000600b400a80d902ce03742e7806b00a20284004812711c21fe402e806f0f5e218c02584da80df00ec2e785d1005a0054001801d01aa03cc091804501f101ae2248453024e002202fc8e102c5015606e85cf05a2041c10c87af01161fbc451878d05060432028c03b026201d2022cb5b05b2238a01dc0030076208402280030076208402a803b0006208430c803b00062084055801501b20cf401680f700ca0bcc21a85fb0212033440e8775104e10e4305822d059203ec3ca85cf05a22044025806a8077005406c802d01ee0064028876501d200b400180b5015a00ec31181670df50146312800280772dec01680ad016a005400181670aee185c05182f2805b098c080825d049a2ccc02f86fb17821af42b980510dea0a0c56886d9002a1bb4001802d0dca131c08686b7078e1baa016c02d00be00ec131806f023603bc0b2812c80df00b45998bc104ba093413181010d7a15cc02886f505060bc405180150dda16dc11f898300060b8c16d8153027e059414f813705ce247c1f886ea80bf00b412e824d04c60404599806700f2028c2d88015000603e42fd8a970216054c30c813680a300b459982630202097412680a30b620054001805101f217ec0b5810b05c5014637d80418c3e00c201ec01901b100b600a80d9005a00640018bb91666000c49e819f054100b6599826302022b943774015802a034400a88f5005a2f044c180410b9e174400e89650076))) (q (ReplayFast.packedGroup 5 0x660018086802b153c0234011802616d401c803f01b5002e0018023013a0d44008882300160064448401180de027402c88c90fd6002c448807b0ece004400f8015004a00ac241836f06d2009a015c00b112202743f58059002a01ec02d82cd020e0d941b08027812a010a00ac48700ea227c00a80d2804b05e41128109016e038200fc011013a016400687ab0fd61d9c14188c90016224403d8357015a022c55a803501da2f9405b829f016a031c08483d501ae0a6c019889f075e0fc401681ff05e2015c07781768023027402c800d0016018c008802501f6041c41980d500da007c0868073017e074a012c09d00b200ac01d800b004a01d421582ad0106009c017402580f6027402c806300760b3402d8083020e00bc012836506c2024c5f280428023027402c800d0021018e01d80ad011603e407682cd02120224085405b80b2027401a80ed059a035408482751065016604788c90c26230a027c07f01ca0bfa015c00b00f6029c12480b50056040a009c24d015e026a008c077007601ec008824b002604ac056808b01f20164058401180fa013c03b807b012a016c035808500c6038c00880ad156902760478087824a2322036c0e700ee01b2031c07b0649002e001800b013a2322004c097010e018c004409d812a01ec04b80870086018e04b807f122617fc07183cf1665002e2f980030015008e12380628003008c000402980520002016c02d000100260048000813705fc0004097828e000204ac11f0001023e0668000810f068c000401380260002031c0630001021604a800080ff030c000407d826a000203dc281000101e60fa800080ef0b2c000407182420002035c111000101a60c1800080cb2bcc000405b89e20002027c1170001011e2778000808713cc0004039899e000200ec5370001002e464801d1186187c000811f00161a7405e804704960c7c0a28106803b185401c800b800201dc00e817f0de600a45a182a502910006001800b00021864461400b8006002c020c00306a2232201fc1010172098201cc1670d39001e50780f107d1000600080070c3e008600188c2800f000c00388c8801b033c07e804305c602d4084803f00fe0214038854700d5001e01088e1001a01942fe8091000e17ec0018001023200e4419811500b6230c3f5815d137610d414185250802131c42f806901da0a7c084807b0082191c32488ef11be2ab40524041815210040ad815501d6227c060804080430034048800300a2033c027867900422afa036c29701aa0b0a030c43500d1016e0488a1d0bf90136026823b00da042407b82dc809b0b6c17180f50211011605780b900f1) (q (ReplayFast.packedGroup 3 0xfc42d983a1076201c400a8988801b001c00640118006002c0078013000e0134002819d0ece217c539889f0092065400280950022018c034400f801e000c00cc08f119100260038065119201fc2fd85fd00120312007c61f001e17cc018400f8c3e002c00288c31246003a003c00700321864020401b80160014464818d003500760028861009e02340488488800f02cc0058019000a067400788c3031a017400380d88033184c0104013800a004c0b38a0d04c6014c05c804500f21af403380a3003a20ca003c3a90812001c52783d28013002c1ab8060800b023c0024001812e002448980290001001600c80810009) (ReplayFast.packedGroup 2 0x50006045401e80010131001602f802300de00dc005800f000a03cc0048019003a014400d818d14e601fc2fe809100a90016001800b0022001c00785c9000a06743b3885f001a01440ca81c30506012c539889f009201d406c80170152100c22c83d50482176c14d8af10182))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460308 : (runProg 6 (evenMask 217) (s2460308,get4 s2460308 0) p2460308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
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
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h60 h64 h90 h92 h94 h120 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460308 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4058,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1103,Z2236,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R u71 Z363 71),Z4128,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1400,Z2379,Z3616⟩,⟨(R Z595 u92 92),Z1749,Z2621,Z3881⟩,⟨Z809,(R u101 (R u71 Z1997 71) 101),(R u64 Z2861 64),Z3973⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4075 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1165 71),Z2266,(R u64 Z3279 64)⟩,⟨⟨Z440,Z4145,Z440,Z440⟩,Z1554,Z2432,Z3708⟩,⟨Z678,Z1817,Z2657,Z3918⟩,⟨Z894,Z2064,(R u57 Z2923 57),Z3991⟩⟩,⟨⟨⟨Z141,(R Z4095 u120 120),Z141,Z141⟩,(R u57 Z1248 57),(R u101 Z2317 101),Z3388⟩,⟨⟨Z493,Z4161,Z493,Z493⟩,Z1595,(R u57 Z2490 57),Z3760⟩,⟨(R u71 Z739 71),(R u37 Z1879 37),(R u37 Z2719 37),Z3935⟩,⟨Z922,Z2140,(R u57 Z3010 57),(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4112,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R u90 Z1339 90) u94 94) u122 122),Z2361,Z3512⟩,⟨Z557,(R (R Z1657 u92 92) u128 128),Z2564,Z3824⟩,⟨Z777,(R u101 Z1932 101),Z2788,Z3954⟩,⟨Z994,Z2195,(R u121 Z3132 121),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4062 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1112,Z2252,Z3237⟩,⟨⟨(R u71 Z370 71),Z4132,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1469,Z2385,Z3651⟩,⟨Z602,Z1758,Z2632,Z3900⟩,⟨(R u1 Z830 1),Z2023,(R u64 Z2873 64),(R Z3977 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4080,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1172 71),Z2271,Z3321⟩,⟨⟨Z453,(R Z4149 u120 120),Z453,Z453⟩,Z1566,Z2457,Z3715⟩,⟨(R Z702 u94 94),Z1842,Z2666,Z3923⟩,⟨(R u90 Z901 90),(R u121 Z2093 121),(R u57 Z2928 57),(R Z3995 u120 120)⟩⟩,⟨⟨⟨Z159,Z4099,Z159,Z159⟩,(R u121 (R u90 Z1268 90) 121),Z2329,Z3433⟩,⟨⟨Z500,(R Z4165 u60 60),Z500,Z500⟩,Z1603,(R u57 Z2503 57),Z3775⟩,⟨(R u71 Z746 71),(R u101 Z1890 101),(R u101 Z2738 101),Z3940⟩,⟨Z945,Z2152,(R u57 Z3014 57),(R (R Z4013 u22 22) u120 120)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4116,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1363,Z2367,Z3572⟩,⟨Z568,(R u37 (R u1 Z1672 1) 37),Z2571,Z3833⟩,⟨Z794,(R u101 Z1936 101),Z2799,Z3958⟩,⟨Z1000,(R Z2217 u123 123),(R u121 Z3142 121),(R Z4046 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4067,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1124 u94 94),Z2258,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u65 Z415 65),(R Z4137 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1496 u94 94),Z2406,Z3656⟩,⟨Z631,Z1765,(R Z2645 u123 123),Z3906⟩,⟨(R u65 Z849 65),Z2031,(R u57 Z2914 57),Z3982⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4087,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1200,(R u37 Z2291 37),Z3331⟩,⟨⟨(R u90 Z476 90),Z4153,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1583,Z2468,Z3721⟩,⟨(R u7 Z713 7),Z1852,Z2682,Z3927⟩,⟨(R u90 Z907 90),(R u121 Z2106 121),(R u121 Z2941 121),(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z189,Z4104,Z189,Z189⟩,(R u121 Z1276 121),Z2340,Z3439⟩,⟨Z529,(R u64 Z1610 64),(R u121 Z2525 121),Z3782⟩,⟨Z758,(R u101 Z1896 101),Z2754,Z3945⟩,⟨Z961,(R Z2164 u122 122),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4034⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4120,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1367,Z2371,Z3579⟩,⟨Z572,(R u101 (R u65 Z1698 65) 101),(R Z2591 u122 122),Z3861⟩,⟨Z799,(R u101 Z1940 101),Z2810,Z3963⟩,⟨(R Z1017 u92 92),(R Z2222 u123 123),(R u121 Z3150 121),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4071,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1148 7),Z2262,(R u64 Z3272 64)⟩,⟨⟨(R u65 Z424 65),Z4141,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1504,Z2418,Z3665⟩,⟨(R Z647 u69 69),Z1791,Z2650,Z3912⟩,⟨Z864,Z2055,(R u57 Z2918 57),Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4091,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1222,(R u101 Z2310 101),Z3382⟩,⟨⟨(R u90 Z483 90),Z4157,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1588,(R Z2485 u128 128),Z3750⟩,⟨(R u7 Z723 7),Z1867,Z2693,(R Z3931 u120 120)⟩,⟨Z913,Z2126,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z287,Z4108,Z287,Z287⟩,(R u90 Z1322 90),Z2348,Z3469⟩,⟨Z541,Z1627,Z2559,Z3789⟩,⟨Z770,(R u101 (R Z1904 u69 69) 101),Z2765,Z3950⟩,⟨Z970,Z2170,(R u57 Z3106 57),Z4038⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4124 u120 120),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1390 u92 92) u123 123),Z2375,Z3610⟩,⟨Z579,Z1723,Z2615,Z3874⟩,⟨Z804,(R u37 (R u7 Z1971 7) 37),Z2843,Z3967⟩,⟨Z1054,Z2227,(R (R Z3205 u122 122) u128 128),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4059,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1106,Z2238,Z3211⟩,⟨⟨(R u71 Z364 71),Z4129,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1402,Z2380,Z3620⟩,⟨(R Z596 u92 92),Z1750,Z2624,Z3896⟩,⟨Z810,(R u101 (R u71 Z1999 71) 101),Z2862,Z3974⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4076 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1167 71),Z2268,(R u64 Z3280 64)⟩,⟨⟨Z441,Z4146,Z441,Z441⟩,Z1560,Z2434,Z3710⟩,⟨Z691,Z1818,Z2659,Z3919⟩,⟨(R u90 Z895 90),(R u57 Z2067 57),(R u57 Z2924 57),Z3992⟩⟩,⟨⟨⟨Z155,(R Z4096 u120 120),Z155,Z155⟩,(R u57 Z1250 57),(R u101 Z2320 101),Z3390⟩,⟨⟨Z496,(R (R Z4162 u60 60) u120 120),Z496,Z496⟩,Z1597,(R u57 Z2493 57),Z3762⟩,⟨(R u71 Z740 71),(R u37 Z1880 37),(R u101 Z2729 101),Z3936⟩,⟨Z926,Z2141,(R u57 Z3011 57),(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4113,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),Z2362,Z3514⟩,⟨Z558,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2565,Z3828⟩,⟨Z782,(R u101 Z1933 101),Z2796,Z3955⟩,⟨Z995,Z2200,(R u121 Z3136 121),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1114,Z2254,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z386,Z4133,Z386,Z386⟩,Z1470,Z2388,Z3652⟩,⟨Z605,Z1760,(R Z2641 u123 123),(R Z3901 u22 22)⟩,⟨(R u65 Z840 65),Z2028,Z2875,Z3978⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4083,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1174 71),Z2273,Z3322⟩,⟨⟨Z455,(R Z4150 u60 60),Z455,Z455⟩,Z1577,Z2462,Z3716⟩,⟨(R Z703 u94 94),Z1843,Z2675,Z3924⟩,⟨(R u90 Z904 90),(R u121 Z2096 121),(R u57 Z2929 57),(R Z3996 u60 60)⟩⟩,⟨⟨⟨Z161,Z4100,Z161,Z161⟩,(R u121 (R u90 Z1270 90) 121),Z2330,Z3434⟩,⟨⟨Z503,(R Z4166 u60 60),Z503,Z503⟩,Z1604,(R u121 Z2516 121),Z3776⟩,⟨(R u71 Z748 71),(R u101 Z1891 101),(R u101 Z2740 101),(R Z3941 u22 22)⟩,⟨Z948,Z2154,(R u57 Z3015 57),(R (R Z4014 u22 22) u60 60)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4117,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1364,Z2368,Z3574⟩,⟨Z569,(R u37 (R u1 Z1677 1) 37),Z2580,Z3839⟩,⟨Z796,(R u101 Z1937 101),(R Z2802 u120 120),Z3959⟩,⟨Z1003,(R Z2219 u123 123),(R u121 Z3143 121),(R Z4047 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4068,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1126 u94 94),Z2259,(R u64 Z3266 64)⟩,⟨⟨(R u65 Z418 65),Z4138,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1497 u94 94),Z2409,Z3658⟩,⟨Z635,Z1773,(R Z2646 u123 123),Z3907⟩,⟨(R u65 Z851 65),Z2035,(R u57 Z2915 57),Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4088,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1210,Z2299,Z3335⟩,⟨⟨(R u90 Z478 90),(R Z4154 u120 120),(R u90 Z478 90),(R u90 Z478 90)⟩,Z1584,Z2474,Z3722⟩,⟨(R u7 Z714 7),Z1861,Z2683,Z3928⟩,⟨(R u90 Z908 90),(R u121 Z2109 121),(R u121 Z2942 121),(R Z4001 u22 22)⟩⟩,⟨⟨⟨Z190,Z4105,Z190,Z190⟩,(R u121 Z1277 121),Z2341,Z3452⟩,⟨Z535,(R u64 Z1613 64),(R u121 Z2529 121),Z3783⟩,⟨Z759,(R u101 Z1898 101),Z2755,Z3947⟩,⟨Z964,(R Z2166 u122 122),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4035⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4121,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1384,Z2372,Z3589⟩,⟨Z573,(R u101 (R u65 Z1703 65) 101),(R Z2592 u122 122),Z3866⟩,⟨Z800,(R u101 Z1941 101),Z2811,Z3964⟩,⟨Z1034,Z2223,Z3158,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4072,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1158 71),Z2263,(R u64 Z3273 64)⟩,⟨⟨(R u65 Z428 65),Z4142,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1510,Z2420,Z3670⟩,⟨(R Z651 u69 69),Z1799,Z2651,Z3913⟩,⟨Z868,(R Z2058 u120 120),(R u57 Z2920 57),Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4092,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1225,(R u101 Z2311 101),Z3384⟩,⟨⟨(R u90 Z485 90),(R Z4158 u120 120),(R u90 Z485 90),(R u90 Z485 90)⟩,Z1589,(R Z2486 u128 128),Z3752⟩,⟨Z728,Z1868,(R Z2696 u120 120),(R Z3932 u120 120)⟩,⟨Z917,Z2135,(R u57 Z2951 57),(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z289,Z4109,Z289,Z289⟩,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),Z2356,Z3508⟩,⟨Z544,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2560,Z3791⟩,⟨Z771,Z1905,Z2770,Z3951⟩,⟨Z971,Z2191,(R u57 Z3112 57),Z4039⟩⟩,⟨⟨⟨Z334,(R Z4125 u120 120),Z334,Z334⟩,(R (R Z1391 u92 92) u123 123),Z2376,Z3613⟩,⟨Z583,Z1726,Z2616,Z3875⟩,⟨Z806,(R u37 (R u7 Z1973 7) 37),Z2850,Z3969⟩,⟨Z1058,Z2230,(R (R (R Z3206 u94 94) u122 122) u128 128),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4060,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1108,Z2241,(R u64 Z3213 64)⟩,⟨⟨(R u71 Z365 71),Z4130,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1411,Z2381,Z3644⟩,⟨(R Z597 u92 92),Z1754,Z2626,Z3897⟩,⟨Z811,(R u101 (R u71 Z2000 71) 101),(R u64 Z2867 64),Z3975⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4077,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1169 71),Z2269,(R u64 Z3284 64)⟩,⟨⟨Z444,Z4147,Z444,Z444⟩,Z1564,Z2435,Z3712⟩,⟨(R Z699 u94 94),Z1822,Z2660,Z3920⟩,⟨Z897,(R u57 Z2070 57),(R u57 Z2926 57),Z3993⟩⟩,⟨⟨⟨Z156,(R Z4097 u60 60),Z156,Z156⟩,(R u57 Z1251 57),(R u101 Z2322 101),Z3401⟩,⟨⟨Z497,(R Z4163 u120 120),Z497,Z497⟩,Z1598,(R u57 Z2497 57),Z3763⟩,⟨(R u71 Z742 71),(R u37 (R Z1888 u5 5) 37),(R u101 Z2732 101),Z3938⟩,⟨Z932,Z2142,(R u57 Z3012 57),(R Z4011 u22 22)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4114,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1341,Z2365,Z3515⟩,⟨Z560,Z1659,Z2567,Z3829⟩,⟨Z787,(R u101 Z1934 101),Z2797,(R Z3956 u120 120)⟩,⟨Z996,Z2203,(R u121 Z3137 121),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4064,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1115,Z2255,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z387,Z4135,Z387,Z387⟩,(R Z1494 u94 94),Z2389,Z3653⟩,⟨Z609,Z1761,(R Z2642 u123 123),(R Z3902 u22 22)⟩,⟨(R u65 Z843 65),Z2029,(R u64 Z2879 64),Z3979⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1175 71),Z2276,Z3327⟩,⟨⟨(R u90 Z469 90),Z4151,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1581,Z2465,Z3718⟩,⟨(R Z704 u94 94),Z1844,Z2676,Z3925⟩,⟨(R u90 Z905 90),(R u121 Z2100 121),(R u121 Z2939 121),Z3997⟩⟩,⟨⟨⟨Z184,Z4102,Z184,Z184⟩,(R u121 (R u90 Z1271 90) 121),Z2335,Z3436⟩,⟨⟨Z522,Z4167,Z522,Z522⟩,Z1605,(R u121 Z2519 121),Z3778⟩,⟨(R u71 Z749 71),(R u101 Z1892 101),(R u101 Z2742 101),Z3943⟩,⟨Z952,Z2156,(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z4015 u22 22)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4118,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1365,Z2369,Z3577⟩,⟨Z570,(R u37 (R u1 Z1678 1) 37),(R Z2588 u122 122),Z3841⟩,⟨Z797,(R u101 Z1938 101),Z2806,Z3960⟩,⟨Z1006,(R Z2220 u123 123),(R u121 Z3144 121),Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4069,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1128 u94 94),Z2260,(R u64 Z3267 64)⟩,⟨⟨(R u65 Z421 65),Z4139,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1498 u94 94),Z2411,Z3660⟩,⟨Z644,Z1787,Z2647,Z3908⟩,⟨(R u65 Z853 65),Z2048,(R u57 Z2916 57),Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4089,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1213,(R u101 Z2304 101),Z3337⟩,⟨⟨(R u90 Z480 90),(R Z4155 u60 60),(R u90 Z480 90),(R u90 Z480 90)⟩,Z1585,(R Z2482 u128 128),Z3724⟩,⟨(R u7 Z720 7),Z1863,Z2687,Z3929⟩,⟨Z909,Z2112,(R u121 Z2943 121),(R Z4002 u22 22)⟩⟩,⟨⟨⟨Z191,Z4106,Z191,Z191⟩,(R u121 Z1279 121),Z2342,Z3454⟩,⟨Z538,(R u64 Z1615 64),Z2537,Z3784⟩,⟨Z764,(R u101 Z1899 101),Z2758,Z3948⟩,⟨Z966,(R Z2167 u122 122),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4036⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4122,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1388 u92 92),Z2373,Z3591⟩,⟨Z576,(R u101 (R u65 Z1704 65) 101),Z2594,Z3868⟩,⟨Z801,Z1958,Z2813,Z3965⟩,⟨(R (R Z1046 u5 5) u22 22),Z2224,Z3183,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4073,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1161 71),Z2264,(R u64 Z3274 64)⟩,⟨⟨(R u65 Z431 65),(R Z4143 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1516,Z2427,Z3689⟩,⟨Z652,Z1813,Z2653,Z3914⟩,⟨Z880,(R Z2060 u120 120),(R u57 Z2921 57),Z3989⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4093,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1231 u120 120),(R u101 Z2313 101),Z3385⟩,⟨⟨(R u90 Z486 90),(R Z4159 u60 60),(R u90 Z486 90),(R u90 Z486 90)⟩,Z1592,(R Z2487 u128 128),Z3756⟩,⟨(R u71 Z733 71),Z1869,(R Z2698 u120 120),(R Z3933 u60 60)⟩,⟨Z919,Z2138,(R u57 Z2952 57),(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z293,(R Z4110 u120 120),Z293,Z293⟩,(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),Z2358,Z3509⟩,⟨Z546,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2562,Z3792⟩,⟨Z775,(R u37 Z1910 37),Z2784,Z3952⟩,⟨Z992,Z2193,(R u57 Z3118 57),Z4040⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4126 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1392 u92 92) u123 123),Z2377,Z3614⟩,⟨Z585,Z1727,Z2618,Z3876⟩,⟨Z807,(R u37 (R u7 Z1974 7) 37),(R Z2855 u120 120),Z3970⟩,⟨(R Z1072 u69 69),Z2232,(R (R (R Z3207 u94 94) u122 122) u128 128),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4061 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1109,Z2250,(R u64 Z3214 64)⟩,⟨⟨(R u71 Z368 71),Z4131,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1447,Z2382,Z3645⟩,⟨Z599,Z1755,Z2627,Z3898⟩,⟨(R u1 Z814 1),Z2011,(R u64 Z2868 64),(R Z3976 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4078,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1171 71),Z2270,Z3319⟩,⟨⟨Z451,Z4148,Z451,Z451⟩,Z1565,(R u64 Z2438 64),Z3713⟩,⟨(R Z701 u94 94),Z1839,Z2663,Z3922⟩,⟨(R u90 Z899 90),(R u57 Z2074 57),(R u57 Z2927 57),Z3994⟩⟩,⟨⟨⟨Z158,(R Z4098 u60 60),Z158,Z158⟩,(R u121 (R u90 Z1265 90) 121),Z2325,Z3432⟩,⟨⟨Z499,(R Z4164 u120 120),Z499,Z499⟩,Z1600,(R u57 Z2499 57),Z3764⟩,⟨(R u71 Z745 71),(R u101 Z1889 101),(R u101 Z2736 101),Z3939⟩,⟨Z935,Z2143,(R u57 Z3013 57),(R Z4012 u22 22)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4115,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1362,Z2366,Z3525⟩,⟨Z563,(R u37 (R u1 Z1666 1) 37),Z2568,Z3830⟩,⟨Z790,(R u101 Z1935 101),Z2798,(R Z3957 u60 60)⟩,⟨Z999,Z2205,(R u121 Z3138 121),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4066,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1123 u94 94),Z2257,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z410,(R Z4136 u120 120),Z410,Z410⟩,(R Z1495 u94 94),Z2394,Z3654⟩,⟨Z628,Z1763,(R Z2644 u123 123),Z3905⟩,⟨(R u65 Z847 65),Z2030,Z2882,(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z88,Z4086,Z88,Z88⟩,Z1182,(R u37 Z2278 37),Z3328⟩,⟨⟨(R u90 Z472 90),Z4152,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1582,Z2466,Z3719⟩,⟨Z705,Z1846,Z2681,Z3926⟩,⟨Z906,(R u121 Z2102 121),(R u121 Z2940 121),Z3998⟩⟩,⟨⟨⟨Z187,Z4103,Z187,Z187⟩,(R u121 Z1274 121),Z2336,Z3437⟩,⟨Z525,Z1606,(R u121 Z2523 121),Z3780⟩,⟨(R u71 Z751 71),(R u101 Z1895 101),Z2753,Z3944⟩,⟨Z958,Z2161,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z4016 u22 22)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4119,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1366,Z2370,Z3578⟩,⟨Z571,(R u101 (R u65 Z1692 65) 101),(R Z2589 u122 122),Z3854⟩,⟨Z798,(R u101 Z1939 101),Z2807,(R Z3961 u22 22)⟩,⟨Z1009,(R Z2221 u123 123),(R u121 Z3149 121),Z4049⟩⟩⟩,⟨⟨⟨⟨Z35,Z4070,Z35,Z35⟩,(R u7 Z1141 7),Z2261,(R u64 Z3268 64)⟩,⟨⟨(R u65 Z422 65),Z4140,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1503,Z2414,Z3663⟩,⟨(R Z646 u69 69),Z1788,Z2648,Z3910⟩,⟨(R u65 Z856 65),Z2052,(R u57 Z2917 57),Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4090,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1219,(R u101 Z2307 101),Z3339⟩,⟨⟨(R u90 Z482 90),Z4156,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1586,(R Z2484 u128 128),Z3733⟩,⟨(R u7 Z722 7),Z1866,Z2688,Z3930⟩,⟨(R u90 Z910 90),Z2117,(R u121 Z2944 121),(R Z4004 u22 22)⟩⟩,⟨⟨⟨Z285,Z4107,Z285,Z285⟩,(R u121 Z1280 121),Z2346,Z3463⟩,⟨Z540,(R u64 Z1616 64),Z2541,Z3786⟩,⟨Z769,(R u101 Z1901 101),Z2764,Z3949⟩,⟨Z969,(R Z2168 u122 122),Z3105,Z4037⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4123,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1389 u92 92) u123 123),Z2374,Z3609⟩,⟨Z577,Z1712,Z2613,Z3873⟩,⟨Z803,(R u37 (R u7 Z1962 7) 37),Z2830,Z3966⟩,⟨Z1051,Z2225,Z3192,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4074,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1163 71),Z2265,(R u64 Z3278 64)⟩,⟨⟨Z436,(R Z4144 u60 60),Z436,Z436⟩,Z1553,Z2430,Z3707⟩,⟨Z675,Z1814,Z2654,Z3916⟩,⟨(R u90 Z892 90),(R Z2061 u120 120),(R u57 Z2922 57),Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4094,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1235,(R u101 Z2316 101),Z3386⟩,⟨⟨Z488,Z4160,Z488,Z488⟩,Z1594,Z2488,Z3759⟩,⟨(R u71 Z736 71),(R u37 Z1873 37),Z2700,(R Z3934 u60 60)⟩,⟨Z921,Z2139,(R u57 Z2954 57),(R Z4008 u22 22)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4111 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R u90 Z1338 90) u92 92) u122 122),Z2359,Z3510⟩,⟨Z549,(R (R Z1656 u94 94) u128 128),Z2563,Z3823⟩,⟨Z776,(R u37 Z1912 37),Z2786,Z3953⟩,⟨Z993,Z2194,(R u57 Z3124 57),Z4041⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z4127 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1399,Z2378,Z3615⟩,⟨(R Z593 u92 92),Z1732,Z2619,Z3880⟩,⟨Z808,(R u101 (R u71 Z1988 71) 101),(R Z2856 u120 120),Z3972⟩,⟨(R Z1075 u69 69),Z2234,(R (R Z3209 u94 94) u122 122),Z4057⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460308 ok2460308)
