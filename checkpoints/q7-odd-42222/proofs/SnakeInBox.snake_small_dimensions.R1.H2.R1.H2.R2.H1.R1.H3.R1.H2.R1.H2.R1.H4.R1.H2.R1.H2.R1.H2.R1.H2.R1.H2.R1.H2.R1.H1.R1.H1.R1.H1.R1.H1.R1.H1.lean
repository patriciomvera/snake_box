import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2376025 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506487) (lf 155653) (lf 155653)) (lf 53330676293663) (lf 1414162721943142426) (lf 68725718556701)) (node (node (lf 918828892453707908) (lf 3252619) (lf 918828892453707908) (lf 918828892453707908)) (lf 88255274378863047984037892) (lf 11953940565911115702276) (lf 13134568226422339960868)) (node (node (lf 86321931657349) (lf 105564659515436) (lf 86321931657349) (lf 86321931657349)) (lf 32438747488291) (lf 8707854109071898083468) (lf 13651140118577370775602)) (node (node (lf 7969822190145161576584) (lf 138552827412566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12550824099) (lf 53332287348761) (lf 3162383))) (node (node (node (lf 4630814725) (lf 3342661) (lf 4630814725) (lf 4630814725)) (lf 106113677910169) (lf 106115557138605) (lf 139103053717709)) (node (node (lf 10805715085) (lf 3506557) (lf 10805715085) (lf 10805715085)) (lf 125906229436549) (lf 21878194247) (lf 127558517047462)) (node (node (lf 30238247673875) (lf 125356405981236) (lf 30238247673875) (lf 30238247673875)) (lf 11068532857727317475340) (lf 5704933395) (lf 136904835801273)) (node (lf 102815008776339) (lf 101716973625493) (lf 136903762043093) (lf 3424537))) (node (node (node (lf 40133852209157) (lf 3473749) (lf 40133852209157) (lf 40133852209157)) (lf 8265006124671624741008) (lf 1581243) (lf 53332555800609)) (node (node (lf 10134659219) (lf 136349643374616) (lf 10134659219) (lf 10134659219)) (lf 1384489) (lf 119310502125705) (lf 136904835670185)) (node (node (lf 100615985488019) (lf 116560715481146) (lf 100615985488019) (lf 100615985488019)) (lf 26941189365801) (lf 12544200349672429731908) (lf 1711436586065690716)) (node (lf 88521223397525) (lf 12416639155) (lf 136904298930329) (lf 3359011))) (node (node (node (lf 900803498022609028) (lf 3490145) (lf 900803498022609028) (lf 900803498022609028)) (lf 1351717) (lf 12953559225) (lf 7181475939)) (node (node (lf 29139004497941) (lf 94569274638376) (lf 29139004497941) (lf 29139004497941)) (lf 92919941079177) (lf 5436448837) (lf 130307497500845)) (node (node (lf 10330573015638421438472) (lf 117661166649416) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 3691421747) (lf 103367511432038939215151174) (lf 3293443)) (node (lf 2214846487) (lf 136901614297241) (lf 120960977617050) (lf 3326251)))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (lf 35736342732817) (lf 11585104749883086422042) (lf 123709890978005)) (node (node (lf 1302673) (lf 3424633) (lf 1302673) (lf 1302673)) (lf 99517413499043) (lf 125908377215173) (lf 128108474179749)) (node (node (lf 117108257235077) (lf 123156845821996) (lf 117108257235077) (lf 117108257235077)) (lf 102815948431523) (lf 1513262256791060552) (lf 15168323762)) (node (node (lf 32437539397651) (lf 138553498501216) (lf 32437539397651) (lf 32437539397651)) (lf 1387137825643986964) (lf 53332287332425) (lf 3293455))) (node (node (node (lf 13221568645) (lf 3490121) (lf 13221568645) (lf 13221568645)) (lf 106113677893785) (lf 139101174472877) (lf 9298167940976811344076)) (node (node (lf 11879456905) (lf 92369177608216) (lf 11879456905) (lf 11879456905)) (lf 1368103) (lf 44535120453701) (lf 57731139051561)) (node (node (lf 47832447000599) (lf 102266795671606) (lf 47832447000599) (lf 47832447000599)) (lf 130304812916909) (lf 14698586323) (lf 136904768684216)) (node (lf 981871590655615122) (lf 846777897163571348) (lf 123709622509721) (lf 3195163))) (node (node (node (lf 40134926082057) (lf 3408215) (lf 40134926082057) (lf 40134926082057)) (lf 2885984291) (lf 12550856863) (lf 12986944728738600452128)) (node (node (lf 10403111059) (lf 98966515908636) (lf 10403111059) (lf 10403111059)) (lf 57727649128487) (lf 128107668906121) (lf 13355992207901063921706)) (node (node (lf 963870386419859607) (lf 1523770) (lf 963870386419859607) (lf 963870386419859607)) (lf 26941055115281) (lf 12544200349672429617172) (lf 16980476092)) (node (lf 103914654638221) (lf 12282388631) (lf 9150593986187843141784) (lf 3211559))) (node (node (node (lf 24740957921293) (lf 3424613) (lf 24740957921293) (lf 24740957921293)) (lf 29140078338083) (lf 106115557171361) (lf 15369789603)) (node (node (lf 46732801155093) (lf 105564391079976) (lf 46732801155093) (lf 46732801155093)) (lf 128105521225897) (lf 7315628109) (lf 130307430383788)) (node (node (lf 119307280507029) (lf 136352864600136) (lf 119307280507029) (lf 119307280507029)) (lf 3959873587) (lf 118761685926086) (lf 3416479)) (node (lf 6375596055) (lf 101716973658265) (lf 53332555816989) (lf 3522861)))) (node (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (lf 53330676293657) (lf 106115557187741) (lf 121510733455517)) (node (node (lf 2214731785) (lf 3539321) (lf 2214731785) (lf 2214731785)) (lf 95119098552453) (lf 117111747289221) (lf 1044961022799544484)) (node (node (lf 117110136348821) (lf 138550008840236) (lf 117110136348821) (lf 117110136348821)) (lf 1417261) (lf 123709085556881) (lf 1684412239320891446)) (node (node (lf 10404368998033204142098) (lf 2031736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387137825643986964) (lf 48933972287513) (lf 3178773))) (node (node (node (lf 13221666949) (lf 3260747) (lf 13221666949) (lf 13221666949)) (lf 123708011454621) (lf 139100905971869) (lf 9298167940976408625308)) (node (node (lf 14027202705) (lf 102264782405656) (lf 14027202705) (lf 14027202705)) (lf 10846928735012546469922) (lf 57729259970569) (lf 15638241481)) (node (node (lf 10256777031044749778962) (lf 117659958689846) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 8707709976289488486564) (lf 14698569875) (lf 8389615707)) (node (lf 51129237069837) (lf 1499191) (lf 123709622493385) (lf 3391773))) (node (node (node (lf 92919001325701) (lf 3277149) (lf 92919001325701) (lf 92919001325701)) (lf 87650737709102135901454371) (lf 105565600006302) (lf 123709890896033)) (node (node (lf 1220629) (lf 109961632350236) (lf 1220629) (lf 1220629)) (lf 57727649128457) (lf 8560262142083443769480) (lf 68726792478765)) (node (node (lf 13745439023113) (lf 116561118134336) (lf 13745439023113) (lf 13745439023113)) (lf 11215908654132681342992) (lf 121510599237829) (lf 139104060407996)) (node (lf 121508719730829) (lf 101717107974313) (lf 6241869907) (lf 3375401))) (node (node (node (lf 9887797112474236461060) (lf 3228009) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 24741763391493) (lf 55530505183301) (lf 59930162520101)) (node (node (lf 46732801122309) (lf 123156577386536) (lf 46732801122309) (lf 46732801122309)) (lf 8560081976655523119240) (lf 15906513101) (lf 974931)) (node (node (lf 119307817394325) (lf 125358553464916) (lf 119307817394325) (lf 119307817394325)) (lf 3959840787) (lf 118211594469526) (lf 3514795)) (node (lf 10671579287) (lf 136902151184553) (lf 53332555767885) (lf 3391797)))) (node (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (lf 87046201075363972919787536) (lf 139100906021045) (lf 123709890928797)) (node (node (lf 5436088337) (lf 3391869) (lf 5436088337) (lf 5436088337)) (lf 125905424130181) (lf 1026932878649892996) (lf 15638225095)) (node (node (lf 7822230218758660702340) (lf 109963242962996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 59926403964965) (lf 123159329734800) (lf 206716307161176)) (node (lf 120407194837147) (lf 103915996995733) (lf 66526963769369) (lf 3293463))) (node (node (node (lf 13745036271621) (lf 3211601) (lf 13745036271621) (lf 13745036271621)) (lf 123708011454609) (lf 9298010295745849426076) (lf 1576312652513886238)) (node (node (lf 1812111379) (lf 117657945423896) (lf 1812111379) (lf 1812111379)) (lf 11342766243) (lf 99135754527527676485861384) (lf 15638012073)) (node (node (lf 118207768879251) (lf 136351656640566) (lf 118207768879251) (lf 118207768879251)) (lf 3288719403) (lf 51132995624981) (lf 2072701)) (node (lf 85837127537679366701088780) (lf 1396180759362289702) (lf 119311307448473) (lf 3178785))) (node (node (node (lf 110511187435657) (lf 3318163) (lf 110511187435657) (lf 110511187435657)) (lf 15235063971) (lf 21475368992) (lf 123709823778976)) (node (node (lf 29139004465171) (lf 125354795368476) (lf 29139004465171) (lf 29139004465171)) (lf 10920940892388331929608) (lf 181426532859980) (lf 68726792233005)) (node (node (lf 48930482233365) (lf 1572928) (lf 48930482233365) (lf 48930482233365)) (lf 106114751733905) (lf 972894631594852500) (lf 3219847)) (node (lf 8117414157133615939724) (lf 106115288719513) (lf 8255135771) (lf 3522857))) (node (node (node (lf 95118293049477) (lf 3482023) (lf 95118293049477) (lf 95118293049477)) (lf 55528088969221) (lf 55531042086981) (lf 13134568226422340206660)) (node (node (lf 117108257235091) (lf 138549740404776) (lf 117108257235091) (lf 117108257235091)) (lf 1400875) (lf 13758931085) (lf 1007667)) (node (node (lf 6789122479188201341064) (lf 123159664394326) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12148170899) (lf 66526426882133) (lf 3227913)) (node (lf 18144022470681) (lf 9150418326558640242840) (lf 53332555702301) (lf 3522869))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 286725) (lf 286725)) (lf 18143888220177) (lf 1414197357163462698) (lf 68725718491165)) (node (node (lf 253969) (lf 3309943) (lf 253969) (lf 253969)) (lf 95119098552483) (lf 117111747322053) (lf 130307497681093)) (node (node (lf 99516339658901) (lf 109962706092076) (lf 99516339658901) (lf 99516339658901)) (lf 58827831894059) (lf 1712209) (lf 1859795)) (node (node (lf 7969822190145161560200) (lf 125359358771296) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12550824083) (lf 66526426882121) (lf 3211535))) (node (node (node (lf 78582687194285503361908741) (lf 3211591) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 123705863954585) (lf 106115557138589) (lf 121510330736797)) (node (node (lf 11879456909) (lf 3539325) (lf 11879456909) (lf 11879456909)) (lf 6641602578041397330052) (lf 14430052551) (lf 1908841)) (node (node (lf 47830433718291) (lf 1474612) (lf 47830433718291) (lf 47830433718291)) (lf 11068532859376786243596) (lf 6107619411) (lf 16712007896)) (node (lf 120409073901723) (lf 103915996881045) (lf 119311441764505) (lf 3473689))) (node (node (node (lf 22541666230281) (lf 3490133) (lf 22541666230281) (lf 22541666230281)) (lf 8265006124671490523280) (lf 12953510047) (lf 12986944728738600517712)) (node (node (lf 10403094675) (lf 138548666662936) (lf 10403094675) (lf 10403094675)) (lf 26940786663461) (lf 119311039013061) (lf 7315742819)) (node (node (lf 118209782145171) (lf 117660227125306) (lf 118209782145171) (lf 118209782145171)) (lf 35737416622125) (lf 12544200349672429731860) (lf 208915598770268)) (node (lf 103914654638235) (lf 101717107957927) (lf 136903761928345) (lf 3391779))) (node (node (node (lf 900812294652502148) (lf 3514795) (lf 900812294652502148) (lf 900812294652502148)) (lf 24741763391523) (lf 12953559217) (lf 6778806307)) (node (node (lf 46731190542357) (lf 98967321215016) (lf 46731190542357) (lf 46731190542357)) (lf 101716168335497) (lf 6241755205) (lf 139104127393965)) (node (node (lf 88520954929301) (lf 123158724870216) (lf 88520954929301) (lf 88520954929301)) (lf 3959857203) (lf 103367511432038939215151126) (lf 3318163)) (node (lf 6375612447) (lf 106115288703145) (lf 1810525) (lf 3391789)))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (lf 53330676293661) (lf 12550758555) (lf 139103322218715)) (node (node (lf 1294480) (lf 3449251) (lf 1294480) (lf 1294480)) (lf 125905692565667) (lf 117111478853765) (lf 130307497435301)) (node (node (lf 117110136316053) (lf 125355869110316) (lf 117110136316053) (lf 117110136316053)) (lf 11544125602) (lf 1513254010118275088) (lf 8121147479)) (node (node (lf 50031738724379) (lf 1867876) (lf 50031738724379) (lf 50031738724379)) (lf 169328347856932) (lf 66526963769429) (lf 3326223))) (node (node (node (lf 11074117765) (lf 3162443) (lf 11074117765) (lf 11074117765)) (lf 123705863938201) (lf 139101174472861) (lf 8265136760400524181660)) (node (node (lf 14026940553) (lf 94568200896536) (lf 14026940553) (lf 14026940553)) (lf 25841275035683) (lf 57729796874309) (lf 66527500509225)) (node (node (lf 47832446984211) (lf 105565330604086) (lf 47832446984211) (lf 47832446984211)) (lf 130304812884133) (lf 14295916691) (lf 136904768684216)) (node (lf 981886983952621714) (lf 828761849185206420) (lf 136903762043081) (lf 3244315))) (node (node (node (lf 9740205143287027277828) (lf 3490135) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 2886000675) (lf 1532087) (lf 12986944728738332016672)) (node (node (lf 12013723795) (lf 100066027552796) (lf 12013723795) (lf 12013723795)) (lf 57727112241161) (lf 8560262142083443769540) (lf 1941613)) (node (node (lf 963870386419851410) (lf 136351925076026) (lf 963870386419851410) (lf 963870386419851410)) (lf 35737416605713) (lf 119311307530437) (lf 16980345020)) (node (lf 121508719763613) (lf 12282290327) (lf 9150593986187708924056) (lf 3227943))) (node (node (node (lf 24740957888517) (lf 3457381) (lf 24740957888517) (lf 24740957888517)) (lf 55528357404707) (lf 869298094524989600) (lf 1859747)) (node (node (lf 29139004465157) (lf 109962437656616) (lf 29139004465157) (lf 29139004465157)) (lf 128105521160329) (lf 7315496973) (lf 138554371571884)) (node (node (lf 119307280507017) (lf 138551887888456) (lf 119307280507017) (lf 119307280507017)) (lf 3691405347) (lf 118761685926038) (lf 3449251)) (node (lf 10805829787) (lf 136901614280873) (lf 68725718605909) (lf 3178801)))) (node (node (node (node (lf 872488965) (lf 3440961) (lf 872488965) (lf 872488965)) (lf 53330676293649) (lf 139101174472891) (lf 139103053766813)) (node (node (lf 3288473609) (lf 3187075) (lf 3288473609) (lf 3288473609)) (lf 125905692598437) (lf 125907840311429) (lf 1062975421309026468)) (node (node (lf 117110136283269) (lf 100067638165556) (lf 117110136283269) (lf 117110136283269)) (lf 26941055131685) (lf 123709085524113) (lf 2039929)) (node (node (lf 10404369013426501148690) (lf 2064508) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 169328347742228) (lf 66526426865689) (lf 3211543))) (node (node (node (lf 13221798021) (lf 3293515) (lf 13221798021) (lf 13221798021)) (lf 106113677861009) (lf 139100905906333) (lf 53332690034775)) (node (node (lf 7674638256168252833928) (lf 105563317338136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1324083581899038754) (lf 99135754527527676485877828) (lf 15638241449)) (node (node (lf 10256777044239291965458) (lf 123157516910646) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 8707709976289488486540) (lf 981902380739747986) (lf 8389615675)) (node (lf 18143888187405) (lf 30239992635415) (lf 136904298930389) (lf 3440925))) (node (node (node (lf 110511187370117) (lf 3211615) (lf 110511187370117) (lf 110511187370117)) (lf 11208532131) (lf 1581121) (lf 123709823844560)) (node (node (lf 15944596496403) (lf 116558702215196) (lf 15944596496403) (lf 15944596496403)) (lf 10920688686960707141640) (lf 8560262142083443753096) (lf 68726792429645)) (node (node (lf 48929945346069) (lf 117660629778496) (lf 48929945346069) (lf 48929945346069)) (lf 106114751766697) (lf 121510330671253) (lf 3162371)) (node (lf 6936696433977169445004) (lf 101717107974297) (lf 6241869851) (lf 3408169))) (node (node (node (lf 95117487743109) (lf 3359083) (lf 95117487743109) (lf 95117487743109)) (lf 55528357437477) (lf 55531042054213) (lf 59930430971941)) (node (node (lf 83418980732527781374738436) (lf 125355600674856) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8560118005452542083208) (lf 14027432077) (lf 974899)) (node (node (lf 119309428007061) (lf 1736788) (lf 119309428007061) (lf 119309428007061)) (lf 12282405043) (lf 1777753) (lf 3547567)) (node (lf 1302683) (lf 136902151184537) (lf 68725987057749) (lf 3424565)))) (node (node (node (node (lf 4630618117) (lf 3178821) (lf 4630618117) (lf 4630618117)) (lf 88521357631641) (lf 103916399599773) (lf 139103322218701)) (node (node (lf 5436219409) (lf 3416479) (lf 5436219409) (lf 5436219409)) (lf 99517413499013) (lf 1026937276964839556) (lf 1908935)) (node (node (lf 7822230220957683957892) (lf 116560312827956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 59926672416805) (lf 1728595) (lf 1693419988264484952)) (node (lf 102814874558611) (lf 99517816152213) (lf 66526426767385) (lf 3326231))) (node (node (node (lf 22541129293829) (lf 3375445) (lf 22541129293829) (lf 22541129293829)) (lf 7084274890716363292816) (lf 9298023808193998979228) (lf 1576312102422495262)) (node (node (lf 5570207763) (lf 123155503644696) (lf 5570207763) (lf 5570207763)) (lf 12282306727) (lf 114912455614661) (lf 136904835899593)) (node (node (lf 100615985504407) (lf 138550679928886) (lf 100615985504407) (lf 100615985504407)) (lf 3288719399) (lf 46734814781461) (lf 1711436586065690716)) (node (lf 10478164982626875818004) (lf 1396180759362289686) (lf 136903762026649) (lf 3211553))) (node (node (node (lf 110512261177481) (lf 3342687) (lf 110512261177481) (lf 110512261177481)) (lf 11476983971) (lf 175926222913568) (lf 123709555343520)) (node (node (lf 46731190509587) (lf 1277980) (lf 46731190509587) (lf 46731190509587)) (lf 10920940892388331913224) (lf 1794253) (lf 13429720636300764741676)) (node (node (lf 10330573015638421454868) (lf 136352327729216) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 105564995944592) (lf 990909030104334484) (lf 3227907)) (node (lf 8117414155484147122316) (lf 136902151184567) (lf 14832853203) (lf 3195179))) (node (node (node (lf 112711552966797) (lf 3359091) (lf 112711552966797) (lf 112711552966797)) (lf 29140078338053) (lf 55531042021381) (lf 13134568226422340206628)) (node (node (lf 99516339626131) (lf 98967589650476) (lf 99516339626131) (lf 99516339626131)) (lf 32438747504683) (lf 15906611405) (lf 811091)) (node (node (lf 7969714099905612644488) (lf 125358687682646) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550856883) (lf 48934106603545) (lf 3178765)) (node (lf 35736342749213) (lf 9150449853405433495704) (lf 68725987057693) (lf 3359031))))) (node (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (lf 35736342732825) (lf 1414197357163462682) (lf 105180088500219139439820828)) (node (node (lf 385041) (lf 3375481) (lf 385041) (lf 385041)) (lf 99517145063587) (lf 125907840344261) (lf 125909316706469)) (node (node (lf 117108525703317) (lf 116559775957036) (lf 117108525703317) (lf 117108525703317)) (lf 10994736874783114616866) (lf 53331750395977) (lf 1859763)) (node (node (lf 1269787) (lf 1835104) (lf 1269787) (lf 1269787)) (lf 6863008549520194945170) (lf 48934106505241) (lf 3244303))) (node (node (node (lf 10000343173) (lf 3227975) (lf 10000343173) (lf 10000343173)) (lf 123708011454623) (lf 139101174472885) (lf 139103053717661)) (node (node (lf 14026940557) (lf 3383707) (lf 14026940557) (lf 14026940557)) (lf 8412490009117514285188) (lf 14362935495) (lf 66527500738633)) (node (node (lf 30238650343447) (lf 136351522422836) (lf 30238650343447) (lf 30238650343447)) (lf 103915728511147) (lf 5839151123) (lf 16712007864)) (node (lf 120409073868947) (lf 6936804533563976614036) (lf 123709622509769) (lf 3490073))) (node (node (node (lf 40133852274697) (lf 3539285) (lf 40133852274697) (lf 40133852274697)) (lf 1335331) (lf 1581239) (lf 106389051217826615441096736)) (node (node (lf 12013707411) (lf 92369446043676) (lf 12013707411) (lf 12013707411)) (lf 22542605918217) (lf 128107668906181) (lf 7315742763)) (node (node (lf 819742003801809042) (lf 123157785346106) (lf 819742003801809042) (lf 819742003801809042)) (lf 35737416622121) (lf 12544182333624451366932) (lf 139104127525053)) (node (lf 103914386186381) (lf 12416639143) (lf 9150593986187843240136) (lf 3457315))) (node (node (node (lf 900812294652559497) (lf 3539297) (lf 900812294652559497) (lf 900812294652559497)) (lf 29139809902627) (lf 12953559201) (lf 7181459491)) (node (node (lf 29138736029701) (lf 100066832859176) (lf 29138736029701) (lf 29138736029701)) (lf 97318121808009) (lf 7315497029) (lf 138554371768524)) (node (node (lf 84122774184073) (lf 125357748158536) (lf 84122774184073) (lf 84122774184073)) (lf 3557187619) (lf 103367511405016791359471638) (lf 3326211)) (node (lf 2080595991) (lf 106115288703129) (lf 53332555817045) (lf 3440941)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (lf 35736342700049) (lf 846779546229620890) (lf 123709890977949)) (node (node (lf 1187857) (lf 3473785) (lf 1187857) (lf 1187857)) (lf 125906229436579) (lf 125907571875973) (lf 1062977070778040516)) (node (node (lf 99516339626117) (lf 1409068) (lf 99516339626117) (lf 99516339626117)) (lf 12483657899) (lf 1513262256791060496) (lf 8121147447)) (node (node (lf 50031738740763) (lf 136354743648356) (lf 50031738740763) (lf 50031738740763)) (lf 169328347856916) (lf 53332287332377) (lf 3490065))) (node (node (node (lf 13221601413) (lf 3195211) (lf 13221601413) (lf 13221601413)) (lf 106113677893777) (lf 103915996946589) (lf 9298167940976811344028)) (node (node (lf 11879587985) (lf 98966247473176) (lf 11879587985) (lf 11879587985)) (lf 30239321546787) (lf 44535120437257) (lf 1621353596925313064)) (node (node (lf 47832447049751) (lf 109963377180726) (lf 47832447049751) (lf 47832447049751)) (lf 130303739076749) (lf 14698602707) (lf 136904768684216)) (node (lf 1286173) (lf 846776247694688404) (lf 119311441666201) (lf 3277083))) (node (node (node (lf 84122371432581) (lf 3539287) (lf 84122371432581) (lf 84122371432581)) (lf 3422904355) (lf 1532063) (lf 12986944727638820388896)) (node (node (lf 12013756563) (lf 102265050841116) (lf 12013756563) (lf 12013756563)) (lf 57727649128485) (lf 7969930299079227113608) (lf 68726792478821)) (node (node (lf 1253401) (lf 138550948364346) (lf 1253401) (lf 1253401)) (lf 35737416572945) (lf 121510330785989) (lf 139104060407996)) (node (lf 121506572181645) (lf 828762948696850582) (lf 1794139) (lf 3260711))) (node (node (node (lf 42334217674757) (lf 3506533) (lf 42334217674757) (lf 42334217674757)) (lf 55528894275619) (lf 1613893) (lf 1876069)) (node (node (lf 46731190509573) (lf 116559507521576) (lf 46731190509573) (lf 46731190509573)) (lf 6789194545579406164104) (lf 14027432133) (lf 1007735)) (node (node (lf 119309428007063) (lf 117661971955796) (lf 119309428007063) (lf 119309428007063)) (lf 3691405331) (lf 972895731106496662) (lf 3457285)) (node (lf 10805829783) (lf 136901614280857) (lf 51133398294557) (lf 3309873)))) (node (node (node (node (lf 1409359877) (lf 3506497) (lf 1409359877) (lf 1409359877)) (lf 87046200935750735069642768) (lf 103916399665325) (lf 123709890928845)) (node (node (lf 5435957257) (lf 3219847) (lf 5435957257) (lf 5435957257)) (lf 99517145063557) (lf 125908377182341) (lf 1062977070777794724)) (node (node (lf 6641530511650192507012) (lf 102266661453876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 26941055131661) (lf 123159329734856) (lf 1693419988264484952)) (node (node (lf 87421711769747) (lf 138555109113976) (lf 87421711769747) (lf 87421711769747)) (lf 101716973740181) (lf 66526963769417) (lf 3227927))) (node (node (node (lf 7231862348606289805445) (lf 3342667) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123705863905425) (lf 7084401006900703232156) (lf 53332690001951)) (node (node (lf 1204243) (lf 109961363914776) (lf 1204243) (lf 1204243)) (lf 1324087980348203042) (lf 99135754527523827993837576) (lf 16712016073)) (node (node (lf 87421443301523) (lf 125356540198966) (lf 87421443301523) (lf 87421443301523)) (lf 8707709974640019669132) (lf 1744981) (lf 8255266875)) (node (lf 51129505521677) (lf 65424633159703) (lf 123709622493337) (lf 3473693))) (node (node (node (lf 110512261111941) (lf 3244383) (lf 110512261111941) (lf 110512261111941)) (lf 11476967587) (lf 175926222913568) (lf 1013430876934635680)) (node (node (lf 29138736029715) (lf 117658213859356) (lf 29138736029715) (lf 29138736029715)) (lf 10920940892388331929636) (lf 745549) (lf 68726792429613)) (node (node (lf 18143619768329) (lf 123158187999296) (lf 18143619768329) (lf 18143619768329)) (lf 97318390276241) (lf 990910679573217476) (lf 3187075)) (node (lf 8117288054694580748428) (lf 136901614297269) (lf 6376087579) (lf 3424553))) (node (node (node (lf 95118293082253) (lf 3309933) (lf 95118293082253) (lf 95118293082253)) (lf 29139809902597) (lf 46734143692805) (lf 57731139018789)) (node (node (lf 86321931657363) (lf 1376296) (lf 86321931657363) (lf 86321931657363)) (lf 8560118009301034123400) (lf 14832738501) (lf 1007715)) (node (node (lf 119307817394313) (lf 136353669906516) (lf 119307817394313) (lf 119307817394313)) (lf 12550840499) (lf 53332287348821) (lf 3383707)) (node (lf 1302679) (lf 136901614182553) (lf 53332555767837) (lf 3473717)))) (node (node (node (node (lf 2483200005) (lf 3195205) (lf 2483200005) (lf 2483200005)) (lf 106113677910173) (lf 139100906021037) (lf 123709890863261)) (node (node (lf 82209907429036952849055752) (lf 3441021) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 125906229502117) (lf 1630279) (lf 1859783)) (node (node (lf 1237015) (lf 117659824472116) (lf 1237015) (lf 1237015)) (lf 11068262641749675245580) (lf 5839167571) (lf 1693419988264484952)) (node (lf 120407060603027) (lf 103916265447589) (lf 123709622509781) (lf 3375385))) (node (node (node (lf 40133315338245) (lf 3391829) (lf 40133315338245) (lf 40133315338245)) (lf 8265006124671624773784) (lf 12953542839) (lf 1843297)) (node (node (lf 1812127763) (lf 125354526933016) (lf 1812127763) (lf 1812127763)) (lf 12282290339) (lf 119310502125765) (lf 136904835899561)) (node (node (lf 118208171548823) (lf 105565599039546) (lf 118208171548823) (lf 118208171548823)) (lf 3154468903) (lf 51133264076821) (lf 208915598884972)) (node (lf 10478164982626875817996) (lf 11437512780695877238806) (lf 136904298930377) (lf 3277089))) (node (node (node (lf 110512261243017) (lf 3408225) (lf 110512261243017) (lf 110512261243017)) (lf 12013854883) (lf 175926222913568) (lf 1013430876934635680)) (node (node (lf 46732801122323) (lf 136349911810076) (lf 46732801122323) (lf 46732801122323)) (lf 97318121824421) (lf 1786060) (lf 139104127590605)) (node (node (lf 10330573011789929414664) (lf 138551351017536) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 105564995911824) (lf 990910679573102740) (lf 3252619)) (node (lf 8117414157133615890572) (lf 101717107875993) (lf 14832853147) (lf 3260715))) (node (node (node (lf 918820095555379332) (lf 3391859) (lf 918820095555379332) (lf 918820095555379332)) (lf 55528894341157) (lf 11953868503918762827780) (lf 13134550210374361710628)) (node (node (lf 117108525670547) (lf 100067101294636) (lf 117108525670547) (lf 117108525670547)) (lf 32438613270563) (lf 14832738445) (lf 811059)) (node (node (lf 7969822190145161576596) (lf 1753174) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12282388643) (lf 53332287348809) (lf 3244301)) (node (lf 35736342749209) (lf 9150449853405299277976) (lf 68725718556749) (lf 3408183))))) (node (node (node (node (node (lf 141839281831940) (lf 3391803) (lf 141839281831940) (lf 141839281831940)) (lf 53328528777241) (lf 1414197357163397146) (lf 105181121531399715726917660)) (node (node (lf 148437157003280) (lf 3408249) (lf 148437157003280) (lf 148437157003280)) (lf 125905424130211) (lf 112713432342661) (lf 130307766132933)) (node (node (lf 99516071190661) (lf 117659287601196) (lf 99516071190661) (lf 99516071190661)) (lf 10994736881380318601250) (lf 53331750363153) (lf 1728691)) (node (node (lf 32437673631771) (lf 136354475212896) (lf 32437673631771) (lf 32437673631771)) (lf 1482805) (lf 66526426882073) (lf 3260687))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (lf 88521223381137) (lf 106115557073053) (lf 139103053652125)) (node (node (lf 10805715081) (lf 85772107743256) (lf 10805715081) (lf 10805715081)) (lf 8412526040113556504708) (lf 1646665) (lf 66527500738601)) (node (node (lf 47830836387863) (lf 138550545711156) (lf 47830836387863) (lf 47830836387863)) (lf 95119232770189) (lf 14430150867) (lf 16711876792)) (node (lf 837756402579759250) (lf 846777897163571364) (lf 136904298930391) (lf 3522841))) (node (node (node (lf 40134926016521) (lf 3359063) (lf 40134926016521) (lf 40134926016521)) (lf 2617548835) (lf 1581215) (lf 12986944728738600517664)) (node (node (lf 14161191059) (lf 94568469331996) (lf 14161191059) (lf 14161191059)) (lf 57727112241189) (lf 119310502109321) (lf 7181459499)) (node (node (lf 963857191877664914) (lf 125356808634426) (lf 963857191877664914) (lf 963857191877664914)) (lf 35737416605737) (lf 12544200348022960848916) (lf 16980476124)) (node (lf 103914654638229) (lf 12416639127) (lf 8265118743802991411352) (lf 3178789))) (node (node (node (lf 1155085) (lf 3391845) (lf 1155085) (lf 1155085)) (lf 55528088969251) (lf 106115557171377) (lf 1876195)) (node (node (lf 46730922074117) (lf 102265856147496) (lf 46730922074117) (lf 46730922074117)) (lf 128105521160357) (lf 5167947789) (lf 138554371768492)) (node (node (lf 101715094462613) (lf 1638472) (lf 101715094462613) (lf 101715094462613)) (lf 3557187603) (lf 119311441748167) (lf 3350935)) (node (lf 6375596059) (lf 136902151184565) (lf 68725987057755) (lf 3457325)))) (node (node (node (node (lf 10872832132) (lf 3375425) (lf 10872832132) (lf 10872832132)) (lf 53328528744465) (lf 106115557187765) (lf 139103053766869)) (node (node (lf 1140957193) (lf 3506553) (lf 1140957193) (lf 1140957193)) (lf 99517413531813) (lf 125908377247941) (lf 1062977070778040484)) (node (node (lf 117108525670533) (lf 136350985551916) (lf 117108525670533) (lf 117108525670533)) (lf 12483649698) (lf 123709085556937) (lf 7986667575)) (node (node (lf 10404224882845128286226) (lf 138553766936676) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1387137825643986964) (lf 66526426865737) (lf 3490067))) (node (node (node (lf 11074183301) (lf 3244363) (lf 11074183301) (lf 11074183301)) (lf 123705863938193) (lf 139100905971885) (lf 9298167940976811278492)) (node (node (lf 14027071633) (lf 100065759117336) (lf 14027071633) (lf 14027071633)) (lf 30239724216359) (lf 48933166948361) (lf 16712016101)) (node (node (lf 10256632915856673923090) (lf 116560447045686) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 6936768500368374268044) (lf 14430134419) (lf 8389615723)) (node (lf 51129505521691) (lf 846777897163456660) (lf 136903762043033) (lf 3326235))) (node (node (node (lf 92918464454789) (lf 3178845) (lf 92918464454789) (lf 92918464454789)) (lf 6644129827) (lf 1499295) (lf 123709890961617)) (node (node (lf 7748434236364146507923) (lf 105563585773596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 57727112224777) (lf 8560262138234951729288) (lf 59930565189677)) (node (node (lf 18143619768341) (lf 109964048269376) (lf 18143619768341) (lf 18143619768341)) (lf 11215841098488869093392) (lf 117112149942421) (lf 139104060407996)) (node (lf 121508719730837) (lf 106115288719541) (lf 6376104027) (lf 3309863))) (node (node (node (lf 42334217805837) (lf 3539301) (lf 42334217805837) (lf 42334217805837)) (lf 29140078370853) (lf 46734412161093) (lf 59930162520133)) (node (node (lf 46732801187861) (lf 117659019165736) (lf 46732801187861) (lf 46732801187861)) (lf 8560118009301034123428) (lf 14832771277) (lf 974947)) (node (node (lf 88520954912905) (lf 123159530176596) (lf 88520954912905) (lf 88520954912905)) (lf 3959840803) (lf 118761685827734) (lf 3482023)) (node (lf 1319071) (lf 106115288604825) (lf 68725718605853) (lf 3375413)))) (node (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (lf 87046201075363972919820304) (lf 103916399665309) (lf 139103322218709)) (node (node (lf 3288604689) (lf 3375485) (lf 3288604689) (lf 3288604689)) (lf 125906229469349) (lf 954875284611965060) (lf 1908963)) (node (node (lf 7822122132367603810436) (lf 105565196386356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 59926672416811) (lf 114912656949392) (lf 206716307161192)) (node (lf 102815008792731) (lf 103915996995749) (lf 53332287234073) (lf 3277079))) (node (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (lf 123708011454617) (lf 9298023808194401632412) (lf 12913153249393756520478)) (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (lf 100616656707747) (lf 99135754527527676485877768) (lf 16712016041)) (node (node (lf 100615582834835) (lf 1490998) (lf 100615582834835) (lf 100615582834835)) (lf 8707709976289488437388) (lf 51132995625029) (lf 8255135803)) (node (lf 10477894764999764770828) (lf 1396146124410372118) (lf 136903762026697) (lf 3490077))) (node (node (node (lf 92919001391241) (lf 3277151) (lf 92919001391241) (lf 92919001391241)) (lf 12013838499) (lf 21475369008) (lf 123709823844512)) (node (node (lf 46730922074131) (lf 123155772080156) (lf 46730922074131) (lf 46730922074131)) (lf 10920940888539839889416) (lf 876635) (lf 59930162339885)) (node (node (lf 48930482233367) (lf 125357211287616) (lf 48930482233367) (lf 48930482233367)) (lf 106114751766673) (lf 990910679573217428) (lf 3195139)) (node (lf 8117414157133615939732) (lf 106115288719529) (lf 6107586587) (lf 3457321))) (node (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (lf 55528894308389) (lf 55530236715013) (lf 59930162274341)) (node (node (lf 99516071190675) (lf 136350717116456) (lf 99516071190675) (lf 99516071190675)) (lf 8560118009301034107016) (lf 15906480325) (lf 1007699)) (node (node (lf 119309428072601) (lf 138552693194836) (lf 119309428072601) (lf 119309428072601)) (lf 12148170915) (lf 48934106603593) (lf 3211529)) (node (lf 1318945) (lf 7084382990303170461848) (lf 68725987057741) (lf 3506485)))) (node (node (node (node (lf 4630683653) (lf 3227973) (lf 4630683653) (lf 4630683653)) (lf 123705863954589) (lf 139100906021021) (lf 139103322218653)) (node (node (lf 9731940489) (lf 3473789) (lf 9731940489) (lf 9731940489)) (lf 125905692565637) (lf 21878079559) (lf 15235342503)) (node (node (lf 17044108140563) (lf 123157382692916) (lf 17044108140563) (lf 17044108140563)) (lf 11068532859376786292772) (lf 6107603027) (lf 206716307046488)) (node (lf 120409073885339) (lf 103916265447573) (lf 119311441764553) (lf 3408153))) (node (node (node (lf 22541666164741) (lf 3424597) (lf 22541666164741) (lf 22541666164741)) (lf 8265006124671624773776) (lf 12953542815) (lf 53332690051105)) (node (node (lf 82814444134824463330082835) (lf 1245208) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 100066833784994) (lf 119311039013063) (lf 128108474212521)) (node (node (lf 118209782161559) (lf 109963645616186) (lf 118209782161559) (lf 118209782161559)) (lf 1450033) (lf 51132995510293) (lf 208915598884956)) (node (lf 10478164982626875768844) (lf 1396180759362191382) (lf 123709622395033) (lf 3326241))) (node (node (node (lf 756688309946753156) (lf 3440993) (lf 756688309946753156) (lf 756688309946753156)) (lf 8338730055520019054755) (lf 175926222913568) (lf 1859683)) (node (node (lf 15944596496389) (lf 138548935098396) (lf 15944596496389) (lf 15944596496389)) (lf 101716168335525) (lf 1679437) (lf 139104127590573)) (node (node (lf 10330573015638421454856) (lf 116561655005256) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1466419) (lf 1761367) (lf 3285391)) (node (lf 2214846491) (lf 136901614297257) (lf 14698569883) (lf 3309867))) (node (node (node (lf 918828891648401540) (lf 3539315) (lf 918828891648401540) (lf 918828891648401540)) (lf 55528894275589) (lf 11953940561512800755716) (lf 13134568224772871192612)) (node (node (lf 117110136283283) (lf 102266124582956) (lf 117110136283283) (lf 117110136283283)) (lf 58827831877675) (lf 15906480269) (lf 679987)) (node (node (lf 7969822186296669536392) (lf 136353804124246) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12282388627) (lf 66526963769431) (lf 3326221)) (node (lf 53328528793625) (lf 1531963) (lf 51132995575837) (lf 3424567))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e24cbc4890aa9 0x191a4ccc57f0b32 0xeea4cdc5e90c66 0x4b431a85630dfe) (w 0x189e31384dc933b 0x3dc007499f8c26 0xe9c1d482951343 0x95418549a387d2)) (q (w 0x269e1f58728934b 0x26a61428295001d 0x26ae117821f0115 0x26b620d840b0665) (w 0x1fae3c088930fd5 0x221c4d7c89b0fe1 0x26ce3fd83ba9363 0x22644dac89b110d))) (q (q (w 0x1cf44dcc717136f 0x26f6399873c9377 0x1d224dfc76b0fe5 0x185c3a349c1884a) (w 0x1d6c440882e9387 0x11e44e2c00709b2 0x27260448450938f 0x10d24e5c89b1079)) (q (w 0x13724e6c4450896 0x274630789cf8c42 0x11544e9c773102d 0x275e1b0838c93ab) (w 0x21aa4ecc3630715 0x27763fa89db90f2 0x1d743ad49df8cf6 0x22543c1475b800e)))) (q (q (q (w 0x278600380870eae 0x278e0358189030e 0x204a4f2c1bf0376 0x27a644489e79116) (w 0x22943fd49eb88b2 0x1c924f7c80f13db 0x14c438449f187d6 0x27d61ea872493e7)) (q (w 0x1c9a4fbc9ed1109 0x27ee1f089f98b76 0x20444fec89b1131 0x280622c873f13ff) (w 0x1162501c89b1021 0x8445004a0593fe 0x281e30a84dc9403 0x9541874a098c12))) (q (q (w 0x258212ac3370666 0xd8c1c64a0b8a3a 0x283e3b88842941b 0x2582508c9bf1139) (w 0x9dc1c54a138b5e 0x1cf418b8456942b 0x22644098a178806 0x1dd43b4876b100a)) (q (w 0x286e3b988909433 0x22a50ec7f90e36 0xe2a50fc2250472 0x9bc1c54a2184fa) (w 0x21c3b3878a9447 0x289603a83368f17 0xeb2513c25f001d 0x8840454a298222))))) (q (q (q (q (w 0x21ee43d87009457 0x125a516c2350115 0x180439f4a2f89ee 0x1a44517868e9463) (w 0x28d62bc89609467 0x28de07c852b0aad 0x1cf251cca0f0fed 0x226c3cf4a3b8d96)) (q (w 0x57451fc7f1147b 0x290e29385689483 0xe34522c7730ff1 0x29262c38960948f) (w 0x22144438a191111 0x183426e4a198e32 0x1d22526c61d1497 0x14a43844a4f8d96))) (q (q (w 0x294e44587fe94a3 0x3a52ac5270ad5 0x3240a24a5786fe 0xddc0074a5983e2) (w 0x1c2252ec37914b7 0x222c4444a5f8a56 0xea407f89a894c3 0x1af43474a63874e)) (q (w 0x200e3b9880294cb 0xea2533c0ff001d 0x117a534c37901fe 0x226c42e4a6b9022) (w 0x2186431886094db 0x1c92537c9ff08bd 0x185c2ab4a718d5e 0x29d6312874a94e7)))) (q (q (q (w 0x155a53bc9d10e95 0x19a43844a798c32 0x1c0c2a5869094f7 0xf340fa814694fb) (w 0x2a0627d86ea94ff 0x13643c188951059 0x22943ce4a83810e 0x2a1e0ad8a858ff6)) (q (w 0x1c9a544c2590e11 0x1abc3914a8b8b42 0x2a3e1ea8726951b 0xac43cb88770f99) (w 0xac60018001025e 0x13a42e986c509b1 0x1ecc3f281bf0646 0x2a461c487f30ed6))) (q (q (w 0x40c982ff09b1 0x2a4e41687a90106 0x2a5626b818b060d 0x155408584891241) (w 0x247254bc5b90aae 0x2a663a58953084a 0xfa454dc29705e5 0xf8c54d4a9d8d7e)) (q (w 0x22cc45e88a9115a 0x170c2d6897e9537 0xfb41f488f6953f 0x2a84085817e9543) (w 0x230435d8a9a9547 0x25a2552c8b5117a 0x23a2551caa30b76 0x5fa553c3e507d2)))))) (q (q (q (q (q (w 0x23b2554c10b0b72 0x2aae5548971153a 0x2ab6474823711e1 0x2aaa557c51d0a8d) (w 0x248c45f8ab1954e 0x2a744c54ab392ce 0x2ad439688f6956b 0x1b044c64ab5954e)) (q (w 0x1aec47b4ab7953a 0x259c55a8ab711e6 0xaca552caa51246 0x1f363cb875f0f9a) (w 0x2ad6042803b0006 0x15242b985791549 0x6fc3d9876b107e 0x2a9636b84e91566))) (q (q (w 0x145c2da82370cb9 0x2ace4a7896312be 0xfbc55cc2370301 0x245c471891f0b72) (w 0x2acc5588abb9236 0x22a435f8a9a957b 0x2af454dc8b5117a 0x2ae62df8ab8957b)) (q (w 0x2afe554896f12a2 0x12642da810b0ab9 0x2a9c55f896312be 0x2b0455d8ab29583) (w 0x2aee212874a9567 0x2acc46188b3115a 0x17fc3018abd0cda 0x1ed40df85e30bf2)))) (q (q (q (w 0x2a9419187e70ede 0x13a419145f989be 0x1ec43f18aa5837e 0x1ecc3f28aa49567) (w 0x17e41c487f30ed6 0x2acc3b4881108aa 0x1eb443b87dc8bf3 0xdc00885f88fbb)) (q (w 0x5c00a80190026 0xec01e8039011a 0x260a2fcc0930122 0x1cb2552c957046e) (w 0x2aa44b94ab38d76 0x22fc4918967154e 0x1ecc3b5883f155e 0x16fc0c04abd837e))) (q (q (w 0x2a964c18aa51583 0x2ab64788aad1581 0x2b065538aa5153a 0x2b044a78abb12d5) (w 0x247c1f78ab89583 0x2b0448c891711c6 0x222c4344a9b9536 0x2b0629580ce90d3)) (q (w 0x2b0e3ac87c90565 0x2af4562c5d31526 0x6400980370006 0x17e4048803d002a) (w 0xecc0008ab50262 0x21401c803b0562 0x2af608e82a90106 0x25d2563c0f9001d))))) (q (q (q (q (w 0x15cc2e185b90e32 0xfd41f7895a9593 0x170c2dc89749597 0x2a44561882c959b) (w 0x540098003157a 0xecc0498091002e 0x21401c803b0562 0x15e438c4a918106)) (q (w 0x246414b8964957b 0xfd41f489249587 0x2adc35f8920959f 0x2464551895e956f) (w 0x1ec456281be9547 0x2a4422a88110ed2 0x24400a80130006 0x2ad409885f90126))) (q (q (w 0xec15883b30002 0xaa404180850072 0x170c39645f9823a 0x1f6c54a8a929523) (w 0x25d2549c0850006 0x245a54ac9251552 0x2a6a55ac3e907de 0x2a6e2f186010bea)) (q (w 0x2b161d380f714b5 0x2b4654e828f1215 0x2b44490829311f5 0x2b4e36f874e95a3) (w 0x1f340984ad5885e 0xe401d80030002 0x6fa3e6c083010a 0x2b5e41f876b0f66)))) (q (q (q (w 0x4c01b8a9b155e 0xf401c80150032 0xaa408e80910076 0x280c3d84a9b8f9a) (w 0x2abe0df8a0388aa 0xfa41798abd156d 0xbcc55e8ace956f 0x2b4455b89210d7e)) (q (w 0x25ac56a8902956f 0x222455b891912ca 0x204c2f186010ed6 0x221a55bc455155e) (w 0x2b6e2a28ad99396 0xfac4608579157a 0x22b435f829305e6 0x2adc45a88ab117a))) (q (q (w 0x6400980371536 0x24c048803d002a 0xec15883b50552 0x17e404180850072) (w 0xeba3e6c7cd0a3a 0x23a45538421158a 0x180456a88f89537 0xa7454d8aaf0bc6)) (q (w 0x238447988a911c6 0x5400980110f9a 0xe401d80930122 0xd4c17647cd8bf2) (w 0x2b4448b88fb156f 0x240a558cab51562 0x2ac44a78ac3156e 0xfa45554ab1956a))))))) (q (q (q (q (q (q (w 0x2a5c38186909557 0x248448d86bf0912 0x1c7254bcad11556 0x5fc351871d8ae6) (w 0x2a8c1f4810b05e6 0x2a5c48c895f1586 0x204c2f1876b1112 0x2a5e5588455155e)) (q (w 0x1c143348a670759 0x1a5434882f10652 0x22b424486bf0526 0x22d445588b7117a) (w 0x14ac5134a97952e 0xa742ac87030e0e 0x238c2dc84890216 0x238447688f31152))) (q (q (w 0x443e68a9711d6 0xf400a8013006e 0xaa408e80930122 0xe401d82b1076a) (w 0x17e417c8083010a 0x242c1f78ab68f9b 0x178426e4a2792ae 0x1a543818485152f)) (q (w 0x18044ae86df0d1e 0x22543ed4aab8bc6 0x2aae55581be9563 0x1afc17983ef1202) (w 0x540098037144e 0x263255bc1850122 0x17d436085490b16 0xfbc1a98aa505ea)))) (q (q (q (w 0x2422552c9571216 0x16fc562c5490bea 0x22c11081810ae6 0xa4c48083ef15a3) (w 0x6401b8ab7154a 0x2ade08e808d002a 0xfbc1a9829305d9 0x2b564a789651206)) (q (w 0x1ecc4218455156e 0x1da43b587711022 0xe3c3f887f30fee 0xf400b8015006e) (w 0xecc15480930122 0x21401c803b0562 0x2ade3e685f90106 0x1c0c28c8a090aa9))) (q (q (w 0x1a5434884d30dc2 0x254448085b90912 0x289c35f82f307de 0x2b7607c817e944f) (w 0xa0c56fc5b9001e 0x255c485897107de 0x2b762dc8adc95c3 0x2404482800f07de)) (q (w 0x2b865708293050e 0x2042513cad5144e 0x11541c48ae3935e 0x4455b8a2695cb) (w 0x47401e808d006e 0x1f3457285f90552 0xe401d82b10766 0x2440498083010a))))) (q (q (q (q (w 0xbc255bc015002e 0x22cc1a982930d7e 0x2adc45a88ab117a 0x17e4154803d006e) (w 0xac41d987cd15ca 0x20c04280390076 0x5400b80910126 0x2b9e36f8748956f)) (q (w 0x23e436f84290ea1 0x1ecc0df85e30c02 0x23a41c787f30ed6 0x2ba635886908ea3) (w 0x14ac007828b04bd 0x178c2aa87030e0e 0x1fcc3b587b3037e 0x23b42dc8489071e))) (q (q (w 0x238447988a90ea2 0x1f345728ab711d6 0x5c00a80130022 0xaa40498091007a) (w 0xe401d82b10766 0x17e417c8083010a 0x1da4443871a8ea3 0x2ade35c82f28f9b)) (q (w 0x151456bc5f515ad 0x8dc2b9851b1212 0x3dc0bc817f019e 0x23ec55b89a906f2) (w 0xbd2575cab51202 0xa3c48b83530d72 0x2bae55a8aeb156e 0x5fc11b85731589)))) (q (q (q (w 0xa9c006811b02f2 0x19b40d68901156e 0x2ac43e4411b8a6a 0x1984562c2b3060a) (w 0x1b145624aed8006 0x1dbc4358ac58cfe 0x640018aef8fea 0x21401d8aed002e)) (q (w 0xd4c14782ec95e3 0x2bce4a789191206 0x1c5a575cab515d6 0x2bd64338769110e) (w 0x16fc48485f5155d 0x2bde4d480f702fe 0x219c57cc76914d5 0x2bf6049809115f7))) (q (q (w 0x2b1257fc28f1245 0xe3c5758ac595fa 0x4c01b800315e2 0xf400b80150032) (w 0xaa40c2811d0122 0x20c01c82b10766 0xec2fc875115da 0x2aa44824af1810a)) (q (w 0x2aa44a84afd91f6 0x2b7c48d4b01922e 0xbb4581c28f0506 0x2ad457e8b0106a6) (w 0x2562579cab515e6 0xe3a582c90d06a6 0xc5798aef95de 0x5400c80370022)))))) (q (q (q (q (q (w 0x2bb4154803d002e 0x240a583c0850076 0x2bec33e4afd95fa 0x2c0c1794afb8d46) (w 0x29741d54afb95f6 0x24644af810b051e 0x248a57dcafd15f6 0x2b9457d8b0387d2)) (q (w 0xdc0088af1160e 0xf400b80150032 0xaa408e80930122 0x20c01c82b10766) (w 0xec2fc875115da 0xf8c1764af1810a 0x22fa57dc353051e 0xea2578c03915e2))) (q (q (w 0x2c261bc8b0781ee 0x2a6c1448b0b801e 0x2a6e4748aa70842 0xc54d8aef11c5) (w 0x5c00a80190022 0x2bb404182b10766 0xe445488e1010a 0xc5624a9b8076)) (q (w 0x21457680170032 0x1d445788a9b0076 0x8840bc45f98bf2 0x1c6a3a8c0f70116) (w 0x29b441e4a9b95b2 0x222c3f24a6d8c9a 0x25643a8800e958b 0x2ad455b8285156a)))) (q (q (q (w 0x2bb63608a908ea3 0x22fc491875112cd 0xc7456287f28ea3 0x226c3f143898712) (w 0x115418e881115df 0x2bca1c4c3890ea2 0x2bec456475195d6 0x1d463a888ab1166)) (q (w 0xbcc1498ad11201 0x22543d44ad18d7e 0x2aaa578c79315d7 0x2b441f789010526) (w 0x640098aa50d7e 0x289c0c28091002a 0xdc046803d023a 0x1ecc4218ad50022))) (q (q (w 0x1fcc3fb876b0ee2 0x17e41c48751071e 0xac400880930766 0x6141548083010a) (w 0xf401d8091023a 0x5400b808d0072 0x289e01b80130032 0x241411085b90301)) (q (w 0x46e1a9811b0116 0x88c4aa85f5037d 0x17d44aa4aa58302 0x2a942b985bf0a92) (w 0x2a9456e8950954b 0x2404141800f0116 0xe1c17982f50236 0x162c2a4411b8d72))))) (q (q (q (q (w 0x128c3504aa58bea 0x2b461f789589557 0x1c5c4b4411b8236 0xd4c17a86a30d6e) (w 0x46c4a7890307de 0x1dc444387b31086 0x1fcc3fb87690ed6 0x1d44513838f0fe2)) (q (w 0x24c1d985f90712 0x21415883b50022 0x4740c282a90106 0xe401e803b0122) (w 0x6400a8017011a 0x1d0208dc0370026 0x46c45f47518c02 0x286c38b411b8072))) (q (q (w 0x23ea513c45d102e 0x27a422e4ad595ee 0x2bfc56a8afc95e7 0x60256acb0305e6) (w 0x1ae456a4af78446 0xf4009803712ce 0xecc57282a9023a 0x21401c803b0562)) (q (w 0x5c04880930106 0x18043a14ad5802a 0x46c56a88be95ff 0x4c01b80110712) (w 0xf40468017002a 0xaa408e80930122 0xe401d82b10766 0x46e2fc8083010a)))) (q (q (q (w 0x1da41c4c85d0c99 0x17e62e18ab28767 0x1512559ca2b0301 0x2c362bc8ad58a3a) (w 0x1562587c03b11e9 0x2b1e3818669158e 0x2c4636f84290e91 0x2a942fa858b14d9)) (q (w 0x2abe3008aae9627 0x1f3c09887630f31 0x222438c82b30afe 0x422e88130ed6) (w 0x1d8e15883b50006 0x2c3a3ccc5290aad 0xfa4576411b8236 0x2c561bb83a6961f))) (q (q (w 0x3dc58bc2b9001d 0xfa417983ab1633 0xda41dc4b1b94ba 0x25542128988963b) (w 0x1ecc0df86010bea 0x146c2a2883f0ed6 0x5fc06785730b7e 0xa144d489a301ee)) (q (w 0x29741f481851636 0x2c6e1f48aa912e6 0x268c58fc285074d 0x1ae458d49a387d2) (w 0xbd412982a69637 0x1c3c58e4b2185ee 0x1eb409781310326 0x20c43ac875f0f26)))))))) (q (q (q (q (q (q (q (w 0x13a436284d91526 0x6fc191831d0ba6 0x1dac3fd87b30fca 0xe4c3f787f30eea) (w 0x5c00a80130002 0x24c04880390106 0xa1c00741938236 0x162c54d8aa48fcb)) (q (w 0x2c76589891a9527 0x248a591c89b10cd 0xdc0088b1b0326 0x24400a80190026) (w 0x2c4c4874193823a 0x24241c38b0f15fa 0x2aca57ec3ef1572 0x2c961f78b1b8b86))) (q (q (w 0x24041f78b051641 0x122456386909643 0x2c4c57089050b72 0x2c944878b210cda) (w 0x24041f78ab91212 0x26d64da886695c3 0x240457e86b915c1 0x6401b80110326)) (q (w 0x24401e808d002a 0x268a0c9c11d012a 0x64c4b34ae1884a 0x21e43f34193807a) (w 0x2a92590c89f15fb 0x1bfc2a34ad795ae 0x1dac3f9883f0722 0x2c962fa81bf0f66)))) (q (q (q (w 0xf32593c76f0fe9 0x22a594c2b706fa 0x218c4504b2b83de 0xa3c58d8924965b) (w 0x2c6e1f7835305ee 0x210643588791081 0x64c04686b91635 0x22a58dc037023a)) (q (w 0x2c944c3443f887e 0x1fda597cab91522 0x2cc63db838f0ee2 0x2cbc599cacd1565) (w 0x2c92597c11d07de 0x5c00a80190026 0x261c5998b358122 0x4c58d8b2f0d82))) (q (q (w 0x23400b80150032 0x4741f78ab90122 0x2b5c48d4b1b806e 0xa3c48f800f15ba) (w 0x2ae41a982f70506 0x13fc03e4b2f87de 0x2cba03ec32f0662 0xd841dc4b2f8d72)) (q (w 0x1dc43fb83929667 0x25e428e85451086 0x2acc2b985ad15ae 0x19f259bc3ef1572) (w 0xee259cc38f13ba 0xe3c3f787750ff6 0x110c4974b3b86c2 0x16b44b6870b1676))))) (q (q (q (q (w 0x2cdc56f8ab30116 0xfbc1a982f70506 0x2c6c5978b378d72 0x6400980370022) (w 0x2440468017002a 0x2c6e0c9811b023a 0x1f41d2825b1341 0x2bec147842114ba)) (q (w 0x60203ec35307de 0x257a12dc2370b82 0x96c4b18b3513f2 0x1f448c83ef023a) (w 0x4401b808d035a 0xd841c7425b807a 0x1fdc15d892d074b 0x14742a288430ee2))) (q (q (w 0x258c2b985a912c2 0x22c1108ad70302 0x26861a983ef05ea 0x8dc443871d0301) (w 0x2a4c3f889630ed2 0x1c763868361071e 0x24b4221c4430115 0xfbc4d086a30e3a)) (q (w 0x26863868b3a8e3b 0x3c14182b705d9 0x22c110817901f2 0x1c744af89a1125a) (w 0x1f448c825b12d2 0x441f783531636 0x5400c8013006e 0x24401e808d002e)))) (q (q (q (w 0x64c08d81ad023a 0x2b2c576895a80fb 0x25542df8af684b7 0x22a38ec08b1626) (w 0x2a4e0c089a18446 0x1c7412d4af78b7e 0x2bee15c82f28e3b 0x1c744a88adf0506)) (q (w 0x2cec55a471d8d72 0x1c741ee892b0e1a 0x253c12d80950236 0x4740c9807d007a) (w 0x5400b808d0122 0x1f600880370032 0x1cb208dc4890d21 0xa3c17b41938b6e))) (q (q (w 0xe8c560425b86a6 0x21e444f471d9352 0xc8c590873c95bf 0xe403e88be9637) (w 0x2c86333869080fb 0x2cbe41f888b0f65 0x2cd62a386f70e7d 0x259c4c88acf1521)) (q (w 0x2b5454f4acf807a 0x1ccc39f4b3b8ae6 0x25a259fc601167b 0xf456786b90d6e) (w 0x2d0657c883c959f 0x5e45a1c1ef047d 0x114c0d689a901ee 0x2c5c1794b458b7e)))))) (q (q (q (q (q (w 0x2d1e0bf80f71352 0x22c0f78b1902f1 0x2c665a38b4505e6 0x114c0d6808d1685) (w 0x2d0e03e808d1342 0x16fc2dc8b1d123d 0x4458c8b430302 0x23400a8019006e)) (q (w 0x1f408e80950122 0x14ac2ac4b19959e 0x2c0e5818b18963b 0x1c2c55e851d15b5) (w 0x2b6e251856c957b 0x258a58cc2b905e1 0x42c4af8b131342 0x26861f4818102fe))) (q (q (w 0x298c38ec71d0755 0x259a5a1c3e90216 0x2232581c03d1606 0x1ae45814b458ede) (w 0x2a4e1f48a92968f 0x14745a4ca9b0a89 0x15cc2d489610e16 0x257c58989631526)) (q (w 0x445a38a5d1686 0x23400a8019006e 0x47404a8091007a 0x2c0c3518acf030a) (w 0x2a4c35c89189527 0x1fc2549c03d1606 0x2be61c98acf95f2 0x244549807d0126)))) (q (q (q (w 0x25e203ec015002e 0x16fc2d6896f15aa 0x1b7c3a34a938ae6 0x1cb25a3c9931607) (w 0x2c9659289630b82 0x2c944af85bb0e59 0x5457c4b2587ea 0x2d2e0498091002e)) (q (w 0xbca5a6c42f074d 0x13d43a34b4f8576 0xe445f4b5189ee 0x22a03ec07d16a7) (w 0x178c3a34b55889e 0x1ec25acc6cb16af 0xa245a64b5b9136 0xa7436f868e969b))) (q (q (w 0x2d7e14483ac96bb 0x1f447a4b61885e 0x199c346407d8076 0x2d96214874a96c7) (w 0x21ac3b787f50725 0x26c438b4b678cfa 0x2dae57c892296d3 0x2db61c18381001d)) (q (w 0x6025b7ca390721 0x195a5b8c5bf0456 0x2daa5b9c22b0c3e 0x24c0488017002a) (w 0xcc6184833096d7 0x16ac2a2851d1171 0x1dc4421872b0ae6 0x28e42a24b758fee))))) (q (q (q (q (w 0x2de6114895096ef 0xf325bdcacb15d9 0xd7c1b0892d056e 0x210c3b887f7071e) (w 0x2584007851d0a8a 0x16ec2d780f512be 0x8a40c081790ae6 0x2dec4a7891911a2)) (q (w 0x10f44a54b7b9596 0xe3c1b083631272 0x2cec42187710fee 0x24941148181159a) (w 0x2dec4b488dd12b6 0x10f44584acb9596 0x2dee1b08363115e 0x22dc5bd8b75071d))) (q (q (w 0x230436083f10326 0x2b2c45a88b3115a 0xbd412982f696eb 0x2df6223808a96f7) (w 0xdc0088b6b16e9 0xe400b80150032 0x2dae03e811d007a 0x23245bac21b0115)) (q (w 0x60403e808d1696 0x24725bfc11d006e 0x16b45a5891b157a 0x645bf85730b72) (w 0x246255ecb6b002a 0x2af601e8abd1696 0x6442eb85d30a8d 0x4c43c987590f52)))) (q (q (q (w 0x5400c8001161a 0x175e03e80390106 0x175a5bfc70d0e31 0x2e0604980911682) (w 0x24745c1c52715b5 0x247c38687190afe 0x204c3b588890456 0x16e4082817b08be)) (q (w 0x47401b8b811236 0xf448c807d1192 0x2af41ee8b4b1226 0x2af6048809316d6) (w 0x1e540c7875d0f55 0xe941c7812f06c6 0x20c00b80150002 0x2aca0c7c07d0072))) (q (q (w 0x233c469875d8b72 0x6040828b788f2b 0x1c2c4b647ab82fe 0x2b262dc85ad1592) (w 0x254a3cac7ab0f29 0x8ac4aa857f1706 0x1c34082871902f6 0xfbc467892b12a2)) (q (w 0x1e56564879507ba 0xfbc114810502f1 0x1e544a788d112be 0x1dc444388430bae) (w 0x63c3f887f70ed2 0x47401e808d006e 0x2ae446b47ab80fa 0x2df448b4b79919e))))))) (q (q (q (q (q (q (w 0x23455e87ab170b 0x19223d5cb5316d6 0x1c62324c5d50ba6 0x4c43868abd8afe) (w 0x1ea43ac8793025e 0x1ea600086490322 0x18945a9c42b0e95 0x234458788dc96d7)) (q (w 0xc8c562883e970f 0x25ac48186d50a8a 0x10c42168ac30a3a 0x16bc4d183ab12c2) (w 0xe1c4b48aa314ba 0xfa4081817f0ae6 0x1da42f983889587 0x10c441e89950713))) (q (q (w 0x261c52e89a31676 0x15cc56185c3159a 0x40c0bc817f0456 0x2de2561c3e9170e) (w 0x20c01b87a908ba 0x25404980910072 0x1f401e88d1023a 0x1da4443885d1022)) (q (w 0x2aa446985d7107a 0x1eac56183e911a2 0x24c04a811d00fa 0x5c01e803b0122) (w 0xdc0098019002a 0x1c2c4bc4ac58022 0x217444387a90e32 0x20c2eb883d0ed2)))) (q (q (q (w 0x1f404a80910072 0x205c50d87188f53 0x1c2c50dc45f102f 0x1ea4580896d159b) (w 0x25403e8ac3070e 0xf401d80910126 0x4c00c8015002e 0x5e411582290022)) (q (w 0x5fc2d68aa90ae6 0x1eac1f48ac50206 0x20f23d4c11d006e 0x10c42eb896b0712) (w 0x29745a189a312be 0x8ac2b987a912c6 0x2b14081817902fe 0xdc00883e91586))) (q (q (w 0x5c00a80190026 0x24c048803b007a 0x1f40c2811d012a 0x44438e43898f56) (w 0x1ea61f5871d94c6 0xfac396c5bd0e59 0x3ec4d44a638d82 0x2b161f583a9074e)) (q (w 0x15cc536ca6d0a91 0x10c446189a70be6 0x22dc53188bb158a 0x1ea652e86c10f52) (w 0x26a400786b915f5 0x298e07d83a8934f 0x22ca4d3ca5d134e 0x20444d3842308b6))))) (q (q (q (q (w 0x22dc2eb883d0ed2 0x230452e80930e3a 0x22d403e88a70f52 0x4740c287ab007a) (w 0x6400a8091012a 0xe41c48011006e 0x97c381855688b7 0xaa417c85e30ae6)) (q (w 0xee4201873f0e32 0x1fec40288991112 0xda43ba87690ed6 0x203c40888130e66) (w 0x105c22f88c31162 0x26a400783ad0862 0x2e0445b81111582 0xf8c4598a5d0126))) (q (q (w 0x116c1e888af0e1a 0x1f445387a91182 0x6143d5803d116a 0x540488095023a) (w 0xe41c480110032 0x116e218874a8713 0x6041148af911d1 0x24400b8015006e)) (q (w 0x1f4462811d0126 0x22a401e88eb0b86 0x1c7601d80390712 0x1c741f98b4b11d1) (w 0xec1c480391152 0x1ea630f874a8e3b 0xc7419186c5060d 0x269e082817a8f57)))) (q (q (q (w 0x210c2eb88ed1592 0x1fdc3b48771110e 0x47401b818f0fe2 0x1c7447b803d11d6) (w 0x23145a588e90452 0xe41c488a900fa 0x16e44d3418f8076 0x2a842e1817e8baf)) (q (w 0x120c03f471d91ee 0x1d0a4d3c1db0aba 0x178c31288f90daa 0x29ac3b48899134e) (w 0xa2414688e111e6 0x2b0400785b9075a 0x2314454810314ba 0x269e008811d030a))) (q (q (w 0x1dd43fd87630771 0x239c40783690ec7 0x1c344d3841708be 0xf4c11588e511e2) (w 0x2e044768aa90bae 0x24404680850106 0x2314081871d0126 0x22a40c788e300fa)) (q (w 0xe2401e88eb0072 0x1c7601b803b023a 0x23a4553822902f1 0x238c38e89a78206) (w 0xe2446288a9031e 0xec01c803700fa 0x280c0db407d823a 0xe2659881b6831f)))))) (q (q (q (q (q (w 0x23444b486b71649 0xfd4576471d9232 0x1dac3f983929407 0x249446e81b70f66) (w 0x64009871d1406 0x24401e8017002a 0x2dd40c0471d80fa 0x280c5a58924958b)) (q (w 0x2b2608e8aca9407 0x1894565c41f0e95 0x6b45018ac895db 0x5400b803d0e3a) (w 0x280e00880370032 0x246257dc5e30e95 0x6b45648a0315f2 0x6401b80110e3a))) (q (q (w 0x24401e8017002a 0x17d44c3471d8126 0x280e2b985bf0a92 0x280c564cb2b0301) (w 0x6dc3d9876b107e 0xfa41c38b0f152a 0x1caa501c11d170e 0x282c2a24a958d6e)) (q (w 0x20fc54a85730b5e 0x2a8c0db87b30ed6 0xfa41c38a0312d2 0x2b0a501c11d170e) (w 0x4438e8a03035a 0x5400c8013006e 0xec01e808d002e 0x47404a80930122)))) (q (q (q (w 0x7ac045471d80fa 0x63c57c88c89407 0x1126224808a9417 0x15144a88b371209) (w 0x1eac56485730b72 0xd8c3c987590fb6 0xe4409782b10dfe 0x1fcc41f87e7074a)) (q (w 0x1ecc3da876b0ede 0x20c0018001036e 0x282c01d8039010a 0x244049811d00fa) (w 0x6400a8017011a 0x1c7400880370026 0x2b5c3ae891a825f 0xac648b8ab9123e))) (q (q (w 0xac20dccb2f0371 0x1f438e8a0b025e 0x2340488093023a 0x4c00c8015002e) (w 0xd841c4412f806e 0xf741f78ab51256 0x24c03e8a0b025e 0x4c00a80170122)) (q (w 0xac62c58718825f 0xfbc55943898f2a 0x2c3446a475d919e 0x1e562dc85ad11a6) (w 0x1d723b3c7671069 0x1fdc3b888430f2a 0x5c00a80190722 0xdc08e871d011a))))) (q (q (q (q (w 0x10f446547b586c6 0x210c3b887f7074a 0x2334467875d0f2a 0x23408e871d0f6a) (w 0xdc00c8015002e 0x4c505812f1192 0x24c0488017002a 0x1bcc38c412f80fa)) (q (w 0x189429385568ebb 0x10323dac1050f2b 0x1d8c40747e78612 0x1d8e386836908be) (w 0x1d8c48983dd1589 0x2140418b73123e 0x47457c803b0072 0x5c04680910126))) (q (q (w 0x1c740978037002a 0x1dd440284048ec7 0x244c40783691417 0x29b254ac3dd08be) (w 0x246c536c58b0be6 0x2dc40bf891f020a 0x1d8c4938733152a 0x47457c807d012a)) (q (w 0x5400b80910126 0x1c7409780370032 0x22c0cb840c8ec7 0x1eac47d841b0612) (w 0x4c43c987590fb6 0x1da43f1883d161a 0x3d422f800f1022 0x8ac2eb817b1236)))) (q (q (q (w 0x21404180030002 0x1d8c48a8b6d0072 0x47438e812f15f2 0x5c04680910126) (w 0xdc0098019002a 0xac448d40018022 0x1dac4448b2b0bae 0x20e386845f1026)) (q (w 0x2b2404183dd1225 0x47457c8001123e 0x5c04680910126 0x1c740978037002a) (w 0x24745a08b0c8003 0x42dc85ad1236 0x5c048809315f2 0x638e8019002a))) (q (q (w 0x1c62041c37d14ad 0x2dc2042c769110e 0x175e08e803715a2 0x47404680371589) (w 0x1da444383888eb3 0x24ac4aa87f10e1a 0x1d641ee83ef0726 0x23400b8015006e)) (q (w 0x175c38e81ad023a 0x2c341b18b6e8713 0x175e4a88953127a 0x175a3acc6f10e31) (w 0x175e2dc85ad16fa 0x1fdc1d2844b1255 0x254c58688430ee2 0x10fc4a84763887e))))))))) (q (q (q (q (q (q (q (q (w 0x1f6e226808a8f57 0x16e42eb87630f55 0x1c741c4808d0b5a 0xe2600c8015002e) (w 0xe422ebc6a30e29 0xe245c2476386c6 0x6046812f0002 0x246457c8b7d129d)) (q (w 0x23400b80150002 0x60498091007a 0x2b22097c70d1435 0x474000808d07d2) (w 0x2b3446a4389806e 0x24400a8013031e 0x15cc38e807d0126 0x268a1c4c3890b5a))) (q (q (w 0xa5c1d547ab8862 0x268e5ba81788fc7 0xe241f48a578206 0x408e808d006e) (w 0x25842d489a08713 0x26865898b0d12c6 0x5fc0f585b5047d 0x257c0858b4302f2)) (q (w 0x1ecc3b5883f1342 0x114c1f488d1036e 0xe241f48a5714ba 0x6400980370022) (w 0x24401e808d002a 0x1c7403e811d012a 0xfa457b423f8002 0x60451589548713)))) (q (q (q (w 0x28ac46747b387d2 0xfa40c087b315ae 0x2a4c59781b68f67 0x297457049a196f2) (w 0x2b5c4678a6d11be 0x2aa41c487b31342 0x15cc564438987d2 0x25dc42e85fb0c9a)) (q (w 0x29743d88ae10ed2 0x2c044698abf036e 0xfa455483870712 0x2a942fa81b8836f) (w 0x6de0db89668373 0x297453687ab12b9 0x8ac4a78b0112aa 0x6dc08181790452))) (q (q (w 0x41c383e9047e 0x4c01b80110e3a 0xf404680150032 0x1f408e80950122) (w 0x6de3b887b68003 0x601c8001117d 0x1a3a11fc82d09b1 0x66c56043898cd2)) (q (w 0x1eae31184dc8e3b 0x96a3d8c4890d19 0xfcc393425b87c6 0x1ece2e18af911d2) (w 0x1ecc4718aa10e4d 0x5c00a88f70b86 0xf447580930122 0xec01c80011152))))) (q (q (q (q (w 0x2be45be88e88f67 0x2440468017002a 0x401d88e30126 0x20b637c873e8f6f) (w 0x2686474818f1189 0x26820dcc1b911d9 0x24403e80010126 0x268600980150076)) (q (w 0xf945568aa90371 0xdc46289a108a6 0x24400a80190026 0xf4475807d023a) (w 0xec01c80011152 0x23ba0dcc7b70f66 0x162c2bf88ed0f2a 0x15cc0bd822b11e2))) (q (q (w 0xf4c472870d1436 0x40c4d384310752 0x24c04880370372 0x1ecc01c88a9023a) (w 0xec00087b714ba 0x2abc46241b98022 0x29b44788aad16e2 0x23ba3cacaa911da)) (q (w 0x29b42bf88ed1706 0x15cc0bd822b11e2 0x63c46281031436 0x2a9c1e988e50e1a) (w 0x1edc0dc88f90f2a 0x447588a90f66 0x4c01b811d00fa 0xf401c80150032)))) (q (q (q (w 0x25404980910076 0x22744218b348003 0x1fcc3fb876b0ee2 0xe6445883e802b) (w 0x8ac4aa403b913a 0x1aac38f403d8452 0x63e4ee838a80fb 0x1bd437c81b98cfa)) (q (w 0x12d404a84b28ee3 0x1ece28e85628f2b 0x8f611e80890485 0x1d5a121c88b1139) (w 0x4fc56d47b7912a 0x1362421c527107f 0x290a3aac7551056 0x122c267482b8946))) (q (q (w 0x4242ac49a180a6 0x295e143868e934f 0x1162536c5290aa9 0x14b42b44a9383ee) (w 0xa6424a8690952b 0x2a8e29387089543 0x2a96333848915d1 0x156a553cabb119d)) (q (w 0x224c3c84aa98a52 0x3ce00380f30ea6 0x1cf23c8c29905e5 0xdd41d34aad936e) (w 0x13ec26e4aaf881e 0x211e45288469567 0x157255ac0e90725 0x2aa255cc6170b66)))))) (q (q (q (q (q (w 0x26c41c54aa98c1e 0x844537873c957f 0x2b1637a873c9587 0x27fc22b4ac98cf6) (w 0xbba566c7330e7a 0x26c41c64ad18d66 0x2382570c71515af 0x1a0413e82770d6e)) (q (w 0x165438d4ae98d46 0x1ac43504af78e1a 0x1c7a580c6670946 0x4fc1e64b0f8b36) (w 0x2c962ca871e9627 0x125a111c2231459 0x1a3c34884f70052 0x2a8414c8a2d85e6))) (q (q (w 0x199c3598a56965f 0x2cc61b18a2294af 0x19ea59ac5af1519 0x21ac59bc7410dea) (w 0x1fd43b5876f113a 0x279c3d0476b8fe6 0x2d060ad84551677 0x1e925a1c48d0d21)) (q (w 0x2dc64478b4b90c6 0x5725b9c71f02b6 0x1242cd8b0f16e2 0x2dd60f881aa96e3) (w 0xcda5bcc2af0771 0x1d7c4184b8180f6 0x20c6428875f89b2 0x1a4a5c1c27105b5)))) (q (q (q (w 0x2b5c38f4b85891e 0x2b5e56b8718970f 0x1a3a5c4c0e90a89 0x1240b04b8b8d66) (w 0x1c8a5c7c591171b 0x81c5c64b918d76 0x2e562d787269727 0x11cc2a44b9787e6)) (q (w 0x2e6e2398ad49733 0x15125ccc5891731 0x2e625cec67d0df6 0x2dd25cfc0ef0bea) (w 0x8440ad4b758192 0x18fc0ad4ba18b1a 0x28f651e883c9747 0x2e963eb88790f45))) (q (q (w 0x219e41e88671739 0x13625d3c20508b1 0x50c1e6482f905e 0x19f442085449753) (w 0x221c38d86ef0de2 0x1f523b4c8670ed2 0x219e22e884193ce 0x1f24f3c0e31725)) (q (w 0x13e43494bab95e6 0x2ebe14e83ac975b 0x2ec614b83e3074d 0xb6a3eac88b0fa9) (w 0x2b642a148419082 0x2ece385851d0e36 0x82c5dacaf30e3d 0x2ee6442871a976f))))) (q (q (q (q (w 0x21c41b88930f01 0x1dbe3b787d69777 0x1c9a5dec58b176d 0x1c3438b4bbf8b86) (w 0x2d165a287d69783 0x1c8a5e1c07b0669 0x4a44d94bc58d6a 0xea23bac7750e1e)) (q (w 0x2afc38d49b38222 0x2f2608583a8978f 0x27e25e5c3471755 0x28fc0b04bcd87e6) (w 0x1e0e3c18086979f 0x1e9a5e8c81108b1 0x26c438f47738ee6 0x222c3d047a7871e))) (q (q (w 0x2cb659687a48f43 0x21aa5c9c5971725 0x2b7e39d886b95be 0x22a3f5c7eb010d) (w 0x1c3c1dd4bd386ae 0xadc53f4bd58252 0x2f66434867897af 0x150a5edc5a70e4d)) (q (w 0x2f763a0803b8076 0x15c23ebcb270fad 0x1bfc2a14b27823a 0x20f45f0c38f17bf) (w 0xaa41e64be38fe2 0xe9613b83a497cb 0x2f9e092812113c1 0x150a5f4c3610715)))) (q (q (q (w 0x2a5426e4beb8dee 0x27bc5ea4bed8946 0x2fc61b4845517df 0x133a5f9c5f30a85) (w 0x21ac33d4bf580ba 0x1be437e874110d7 0x2fe613082ec97ef 0xeba5fdc0e902c1)) (q (w 0x3840b04bfd8846 0xeac383855897ff 0x1cc439789c49803 0x2ed61a38bb49807) (w 0x2262602c9eb0e31 0x141c25b4085810a 0x18642d8855c980f 0x302e30785e09813))) (q (q (w 0xe32606c0e10719 0x1e963d288630fee 0xef25ffcbff01c2 0x1e940b04c0f86c2) (w 0xdd420a83ac8f4b 0x163407487a49823 0x2f544f784589827 0x20d641a84d8982b)) (q (w 0x1cfa60bc3e3075d 0x306e3998c198bf6 0x156c2ae85270b91 0x2b5a60fc625183b) (w 0x226c41e80ef17be 0x150a610c719110e 0x30961c68c239472 0x309e29385a10ad5))))))) (q (q (q (q (q (q (w 0x57a614c5a70ad5 0x30b65ea8c2b950a 0x29c012816f00c1 0xece1d9889882df) (w 0x2aca617c3eb075d 0x30c63a587490bb6 0x1502619c66b0e11 0x22043bc4ad995b2)) (q (w 0x30d6090815c8ef3 0xbd261bc70b1579 0x57261cc2bb00ba 0x220440f4c3b8252) (w 0x224c3a98006903f 0x1d411381dc987b 0x3106184825e987f 0x310e1418309065d))) (q (q (w 0x15aa622c58f0ed1 0x2144164c47823a 0x90c39f4c498de6 0xe3437682438fe6) (w 0x2b5a625cc4915ae 0x1cfa626c6ff0de2 0x90c1c64c4f810a 0x1bcc3788c2498a3)) (q (w 0x31560748c4a98a7 0x1e4262bc5e30b26 0x136c316479180aa 0xc645f4462d8c62) (w 0x22743f784030e82 0x1fec44588a51012 0x5e408e83bb0ffe 0xd6402b846b039e)))) (q (q (q (w 0x111c4a2808b0e66 0x24cc38683610882 0x8a42f183ef088a 0x18c639c85350c5a) (w 0x90e39982431661 0x18c44788441128a 0x315c4aa88bb0bc6 0x1c64376873e8c63)) (q (w 0x226c4458887113a 0x31241c587f10fe6 0x1fce4db87428fe3 0x15923fdc6d51315) (w 0x162c3f847ff8a3a 0x150a624c5e30c62 0x221c38f4c598de2 0x317644c889b18b7))) (q (q (w 0x262a62fcb7f126d 0x1bdc2a04c6184fa 0x227441e8c638e7e 0x2224443888b1136) (w 0x319e386893698cb 0x1a542368c6518bd 0x317e63082610b16 0x312c36c80dd1805)) (q (w 0x1a8c62e873f0e86 0x9a413d858b18be 0x178c3188c49088a 0x256439c83111502) (w 0x300e02b80b28c63 0x312638c89b71679 0x10e40e88c0316f9 0x8dc1f7846b0882))))) (q (q (q (q (w 0x1d0a0e8c739070e 0x211c4424c5d810a 0x31861ac8b7c98bf 0x18c4188895903a2) (w 0x2df20e8cc57117e 0x73c21c4c698a26 0x15c23581830882 0x19441f78b7d06b2)) (q (w 0x1ce41c389590c9e 0x315c0e888bf0622 0x144c32d41cf8c62 0x15ac38383cc83a3) (w 0x194622289588c9f 0x24f2635c3590115 0x23a42f1844b0486 0x288a121c1cf088a))) (q (q (w 0x9bc4794c6d86c2 0x163c5e34c6f84fa 0x31a432d4c718d56 0x31c44b385bf18d3) (w 0x1c3413788bf046e 0x256449b88f506c2 0x315c31881cf0486 0x90e0fa808a839f)) (q (w 0x2fb427a84ef0995 0x8dc31646318946 0x4dc0bc4bed8452 0x31c6015808098af) (w 0x150a3e6c7cd1131 0x1fcc38b48998a3a 0x31d609c856a98e7 0x31de37d853b0cf9)))) (q (q (q (w 0x275a63cca4d119d 0x1c5c44888190ff2 0x2b6438c4c7b8e1a 0x1c6256cc51d0af2) (w 0xd8455f4c7d93ee 0x3206251856898ff 0x2f1a641c7331291 0xd8438686a704ee)) (q (w 0x321e1f7846a990b 0x2332634c5a518d1 0x1d40e94c89949a 0x1c2c38689309917) (w 0x162c2bc8978991b 0x324613b890a991f 0x324e2c585931175 0xcdc64ac6cb0e75))) (q (q (w 0x2f8c2a182610dee 0x22742f180d1039a 0x226c41e88891116 0x26120e6c719110e) (w 0x14d431681cd0b16 0x16b46404be38e72 0x17740e98be3191a 0x2cc27786290bb6)) (q (w 0x2fb41ab805900ea 0x1ce429a862d084e 0x21dc3c34be396fa 0x24345f189588f0f) (w 0x26b412a4877839e 0x74c2ee862909f6 0x8b41ab8075039a 0x1ce429a862d084e)))))) (q (q (q (q (q (w 0x95664981cd96fa 0x9543868c55115d 0x21dc4868c930bc6 0x74212ac1cf12b2) (w 0x14d45be85bf17da 0x128c2b7462d8e72 0x2f8e4db873e90ef 0x1fe446d80ef1419)) (q (w 0x2fb659e88a31032 0x2df2628c0ef18a1 0x31a46464c5586ae 0x325e1fc846a98d3) (w 0x236a64cc357087d 0x11044584c9b9842 0x29345f68c9b0b26 0x8c44654c9b8bc6))) (q (q (w 0x1bb43868c6918a2 0x18b464d85e30de6 0x1ee212ac95904aa 0x258a316c7811126) (w 0x25623dcc58f0b16 0x73612a87b9039a 0x190e32184a90ac1 0x732316c62d010d)) (q (w 0x7360e7890d18ce 0x11cc634cc770a81 0x163c6108c789937 0x178c495894f0e1a) (w 0x322263cc1cd04aa 0x308463c81cd0882 0x2224445889d167a 0x22262f1870d0e32)))) (q (q (q (w 0x110449f8a4d17d9 0x9542f188890b1e 0x312a444cc79039a 0x2934465888b81de) (w 0x2224496858f0bc6 0x1c220e6c1cd04aa 0x1a9438d425584ba 0x31e602881789113)) (q (w 0x2aca644c2771315 0x9840e983370bba 0x1d462587f101a2 0x109c2f18443045a) (w 0x60402c84428fe3 0x1ee409f803d07b2 0x15cc2c58c8f1926 0xf60e689590fe2))) (q (q (w 0xf43dcc3570885 0x22f201ec959039a 0x1cea3f8c8a904ee 0x1740c14c8f936e) (w 0xf6526803c993b 0x110a64fc3d908d5 0x4fc2b74ca180ea 0x329622581cc9947)) (q (w 0x24f41b1873318a1 0xf446785e3194a 0xee01d873e807b 0x20f45efcbdf0719) (w 0x221c40c889b0ff2 0x164c45c47f99122 0x111401e483d8af2 0x1114480403d839a))))) (q (q (q (q (w 0xf60e781cd007a 0x73626c87670fc1 0x106c0ec840b065d 0x17cc2c58c48839f) (w 0x1d9e0c884088817 0x1c6a43dc8a510f5 0x224c3e34c498d56 0x1d4e00382810ea6)) (q (w 0x764017819b0231 0x73e03a81cf03ba 0x19ea652c22f16a9 0x19a412f4ca78dfa) (w 0x32ae0568b2a9953 0x32b62f9858b1895 0x1fbc402c8a51009 0xd843998a0d080a))) (q (q (w 0x195a657c933128a 0x32b4657846b02e6 0x30fc0ec80d1030a 0x32b6220842700ea) (w 0x1a02405c8191015 0x2df2446c88d13b6 0x32b64ac803d195a 0x17cc2c580850e75)) (q (w 0x32c6353898a995f 0x25642138c9f1959 0x109c0e7843e993f 0xbb20e7c535070e) (w 0xc3c1974cad809e 0x256401e81ce9967 0xa4465941cf993e 0x77406181190016)))) (q (q (q (w 0xe1c5be807503b2 0x1a65ac4270a6a 0xf465a47578eae 0x325c0e78c9f12b2) (w 0x25642138713070e 0xbc6594c97993e 0x77406181190016 0x109c221807503b2)) (q (w 0xf429a8387039e 0x30e64b8c9f12b2 0x314208cc44112b1 0x1edc3c941cf8c02) (w 0x1e1c0434793800e 0x1ede2518bf48f0f 0x2fd628e81290ac5 0x222e46d86011115))) (q (q (w 0x18045f686571289 0x222c2b9858b11b6 0x2fb65f5873e9117 0xf406181191115) (w 0x222e1bb8b4c8187 0x2d8254ec05d1539 0x16e44d04b4d86ee 0x2d862948c0a9343)) (q (w 0x2fd25fdc59317f5 0x15e45d94bf58af6 0x279e2c489e69767 0x190a4cec70f1339) (w 0x1d9400346438afa 0x1e3b080068ecb 0x21a011c76d0045 0x1e0404347618f0a)))))))) (q (q (q (q (q (q (q (w 0x21e3c480868edb 0x2fa04ec78d0139 0x1f0c12840bf8f1e 0x1e163e282508f03) (w 0x1362128c7c104a1 0x21cc36444d99066 0x1e2643e87008d93 0x1c42380c87f0e01)) (q (w 0x229412847119106 0x1b2645286c884a3 0x1e12011c8790045 0x218c414478590f2) (w 0x1e3e431884a8f1b 0x2fa04ec8630139 0x226c40340bf90c6 0x1e0644d87808f83))) (q (q (w 0x1fa23c4c89b0f11 0x20643ec47c39032 0x1db6449876c8f8b 0x1d5a3ecc8951039) (w 0x225411f4757912a 0x1fa64408824847f 0x21c23e5c8810f95 0x216400348079102)) (q (w 0x21e42c8086800f 0x1dfa26cc85909b1 0x20343cd477f901a 0x1ebe40687ae8f37) (w 0x1f823dfc80d0f7d 0x20343b247e1901a 0x20363878bf48ecb 0xa0240cc6ab16e1)))) (q (q (q (w 0x1d6c3e3882f0da6 0x694007481d987a 0x6941c1840c834b 0xd841dd41a5801e) (w 0x231413b88d8904b 0x20ce383855a9053 0x17740d283810819 0x180c397882e834b)) (q (w 0x212e3a1873d0bde 0x14ac09a81a1019d 0xe0c56041a18706 0x218e331887a90b3) (w 0x21c627d84f70ab5 0x21ce1b283670eb5 0x21e62cc85951169 0x21e445d859b12c5))) (q (q (w 0x160c2cd88b890f3 0x21f452488b490fb 0x21fe4d787fc90fb 0x22061b08825071a) (w 0x26644bc85871175 0xcc37283369107 0xd5417646e5892a 0xf3409d808b00ae)) (q (w 0x4ee1bd8283056e 0x2892449c78b10b5 0xb8c0be48958836 0xaa41de811d02f6) (w 0xee4376840285c7 0x226e1b482af05f6 0xb4a452cbc512bd 0xb6a512c2ad04c6))))) (q (q (q (q (w 0x1a8c4b88a4984e6 0x22940248723151a 0x2e9c1a388130faa 0x1a4283809c914b) (w 0x2dc45128be696e3 0x1245c9815f01be 0x16ac2d3895f12de 0x1e843ea896d1136)) (q (w 0x20545f889ed100a 0x8141a3880f1026 0x1e025b8c573174e 0xbf41dc8bf58dde) (w 0xda45f382ad04c6 0x10c481893f1136 0x56c0b0803f0092 0x204c4f688050f42))) (q (q (w 0x302e22c880f1022 0x20d2628c0e3040a 0x1bdc39a85430bfe 0xbec20084030bb2) (w 0x38c1b4876517ce 0x199c51945d98242 0x1b2c33d45ff8d5e 0x2f1432b8986992f)) (q (w 0x327e2c6859112ce 0x98c16b4cb3917e 0xd0416c4cb5855a 0x248a65bcbe7055e) (w 0x1c9c65cc95907ce 0x32f61b487749977 0x253c65fcabb1231 0x32f43ce815d0092)))) (q (q (q (w 0xf9c3934cbd8252 0x253455d89149983 0x11d42a44cc3927a 0x265455d8924998b) (w 0x2f9a663ccbb12b6 0xee444d8cc9855a 0xfc1b489ed100a 0x1a44f24ccb8086)) (q (w 0xee444d81bf055a 0x1e7c4f6880516b6 0x18ea666c3690f3a 0x2154326864b0bca) (w 0x4945f3875b0a0e 0x57c06b80e7144a 0x169c46b82111816 0x21845ea889b11aa))) (q (q (w 0x27b440287a10faa 0x115c4078813102a 0x233446883690092 0x21561a3857318a2) (w 0xab413182fd17e9 0x250c1b485d91996 0x56c01f80430252 0x20144e587a102c2)) (q (w 0x117c40788111026 0x17661a380e3040a 0x235c46a821117e1 0x16f42d585d9119a) (w 0x17661a3857310aa 0x261c66585f518b1 0x1e842d2816102b6 0x2044409897f1396)))))) (q (q (q (q (q (w 0x314422b8bf1101e 0x252c46e80e3040a 0x21562b983470bb2 0x28964aa8abb123d) (w 0x32d45fac89b13c9 0x193403484ab8956 0x1dbc42f81bf0a92 0x27b44028b5b1396)) (q (w 0x1e743cf87a30f42 0x38c4a780491726 0x246262cc2070bea 0x19340348abb0956) (w 0x1dbc42f81bf0a92 0x27b44028b5b1396 0x1e743cf87a30f42 0x81c2fa80e302c2))) (q (q (w 0x12ac0248cbe8957 0x2a642d38a2518b2 0x1dd43ce44ab8ae6 0x12aa65fc15d18b3) (w 0x12ae0718573197a 0x6fc65a806917e9 0x27b44028b5b0ede 0x2e4c3ce879f0f46)) (q (w 0x12407185f5040e 0x26040948cbe8f47 0x1a8c3d189890b4e 0x249c02483e70e4a) (w 0x15cc255896b12ba 0x2322255c36901c6 0x33340ad47a3954e 0x81c62c815a954f)))) (q (q (q (w 0x2a6409480e3144a 0x1e8c25585bd0b56 0x1e8e66183690ae6 0x81c3878129154d) (w 0x16ac4c489810bea 0x237c07184ab0b7a 0x12ae3d18cc30ae6 0x2e823d1c2af1991)) (q (w 0x242448387a10252 0x2e9c2de85ab1026 0x231c071857318a2 0x2a66217874a944b) (w 0x2b6c236851b0a89 0x56c01b811d099e 0x1332553c4a302c2 0x2a6448a4bf58946))) (q (q (w 0x316654c88ac922b 0x32f648c85ab1239 0x115a65fc7a30771 0xfdc3934cc9868e) (w 0x333638185689997 0x1d2c667c4311245 0x76407d81aa99a3 0x327c6284cd383ba)) (q (w 0x234a64fc96f11ae 0x163462848a5914a 0x1ad446d8c9f114a 0x234a452c7230cae) (w 0x176645285d916e2 0x38c6598bc51815 0x24141028a25114b 0x176645f85d9118e))))) (q (q (q (q (w 0x22c410288551149 0x176446688ff1282 0x10bc66545d999a2 0x176422983b10e96) (w 0x2f545c78cbc90ab 0x203c40989ed0f42 0x23240718205174e 0x21543a5842f1236)) (q (w 0x176462c83690bb2 0x298a42ac5d9122a 0x10cc3a548a586f2 0x17662ec88551193) (w 0x21561bb8289074d 0x1ad448ac5ab0e45 0x17662ec8992944b 0x1f760c887dd0609))) (q (q (w 0x26bc4088ba711b5 0x2dc6074838c94c7 0x298c5b88c0d11a5 0x23261b088bf1192) (w 0x332440889af1445 0x2432605c8ab14c7 0x26bc4088c519992 0x2dc4511890498b3)) (q (w 0xd844648c0b18b2 0x302e40884569193 0x23244c94c9f935e 0x3ec00745d98bb2) (w 0x2642659c10d1193 0x1cd420145d98bb2 0x1e2c4f2883505fa 0x61c0c5806900de)))) (q (q (q (w 0x1fbc40281bb037e 0x245a0ddc7f7036e 0x331a4f2ca9916ca 0x245c3a584310956) (w 0x2a664f289511202 0x1d2c21584ab1975 0x2a6455d891b11f6 0x14842a144ab93ca)) (q (w 0x16ac35a8aa693cb 0x16344f382071206 0x195a54ccbd5120e 0x2a644848aa78b4e) (w 0x2a665ea8907118e 0x3a410385f50375 0x1a44f141bb96e2 0x26124f1c6cb0646))) (q (q (w 0x16ac4b14cbb8cae 0x25e401f802308ea 0x11d40114cbd93c2 0x25843b080490eb6) (w 0x8e65e85a70b7a 0xbf44f18349062a 0x101420181870312 0x1ac4f0418795fa)) (q (w 0x8e09281210046 0xc561a480690645 0x220459982ad0046 0x6ec65d81870dda) (w 0x2a64137889b11b6 0x2d2c5078afd17aa 0x1fdc3fa89ed100a 0xda40748b710fde))))))) (q (q (q (q (q (w 0x1b2c3a5842b0852 0x12ac4ac89730e8e 0x582011c5d9117e 0x21fc1c74187841e) (w 0x12ae62a846a8377 0x32fa011c0231321 0x304c0ad8c53007e 0x25142c682070bea)) (q (w 0x1b2c4668315154e 0x250c3a587470856 0x2d2c3f789ed17aa 0xe3c3fa8afd0fee) (w 0x23fc137836101d2 0x25044588cc316ca 0x1764011893d1296 0x1aa42398b9c8047))) (q (q (w 0x21fe2d58b908bb3 0x283c4068ba30a85 0x1fbc3fb88471696 0x2336094851d0b1a) (w 0x1fa63b087e9093d 0xda44a0c7750fdd 0x8e01189929297 0xe9a4f1c4730cf9)) (q (w 0x45a54cc3d506e6 0x1a3a5b2c00d0016 0x150a5c8c6670d5e 0x16340718c558bea) (w 0x32fe423879c997b 0x272c65e4cc38ac6 0x81446b4cc79022 0x4740ae4cd18422)))) (q (q (q (w 0xaa41d583cd01a2 0xdcc16d82d904c2 0x335e139867a99ab 0x335266cc6dd09b9) (w 0x259a66dc7c50ee6 0x1e843ea8cd50092 0x1a8c1ea845f1026 0x1e7c4e58b988fab)) (q (w 0x33761a3890c99ab 0x10bc2188cd10faa 0x1c942d385ab0e96 0x337e1ea87270ae6) (w 0xd1c28e8cc708bd 0x2614486897d11b6 0x8143ea4cc799a2 0x16f448688db068e))) (q (q (w 0x1d2c2178431198e 0x1c9c392857319be 0x1f5645f893707aa 0x1f543a5842512b1) (w 0x17d466a89e68fab 0x1d5441b4cc781c6 0x1f5449148378a16 0x9bc57c47d58046)) (q (w 0x337e571845899ab 0x1c2670cacf1419 0x338e5c4801b09ce 0x2be2672c7d705b5) (w 0x339e670894704ee 0x33a60748c9f1419 0x2c0c4864ceb9292 0x236a581cceb068e))))) (q (q (q (w 0x9bc6484ceb8866 0x1aa43b782da9923 0x2ad449f87f50092 0x251413b87230b7a) (w 0x339c1088ce9128e 0x1d2a49fcb0301d2 0x33a61028ce799d6 0x26144be851d1979)) (q (w 0x1c8c4b385bd0b56 0x1fdc5a58a0f171e 0x339c4a480e9141a 0x198c64b4ce799d2) (w 0x48c3c187570e8e 0x2e8401f82d1024e 0x242448382111826 0x176448185bd0b56))) (q (w 0x2d2c50789db0ae6 0x28343fb87f50e46 0x23fc648890b06c6 0xd341a3834519ce) (w 0x24fe0748b03127e 0x2e3c581c6b512cd 0x252450687f71696 0xce781d2)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645524643845),(3,222653386473476),(10,11400650838089163898900),(17,36558070215485636061212566570985250857),(28,3449173),(29,37783433282890696774795284),(30,8154023897059201384501),(62,1693419986250965033),(65,12282388612),(66,209465086230616),(67,222654191878160),(78,129660245848911147956273160),(95,129660319644891343849947155),(97,435807185773673309542933856309),(121,25388696716618210033680388),(140,1531968),(141,8560320698775009566884),(151,4464508418342739378208),(157,56524071293056889939845273),(183,109961968525449),(195,84628386437704854328713224),(199,196266382737444),(201,1121523864859910328),(208,7859155235952030548115),(210,8154447272264659714180),(219,3514653),(220,31435797993673398306619428),(221,1400648624526098452),(230,164384102629452),(231,4612235504314728464413),(232,1013428676904353937),(273,15100813465),(286,1008911880453062808),(287,216061149134924),(289,1237136),(296,124825206662251983023669283),(298,124258908168355),(301,8560158544446727987336),(344,1693419988264427605),(369,51511966255614090670908775577913057330),(394,90673421170501635002310673),(408,71333560175304735051776163),(452,1062977070777532579),(466,11363649243207575085076),(473,14056855883913974382624),(517,4612231018859996028987),(543,12953542800),(545,12953510032),(548,12550856848),(557,139102986346653),(597,869298094524965024),(620,222658218901580),(747,1693481561117081688),(748,7221379648655332684584615657373716),(764,1121522214787023001),(767,9187509989583680209028),(787,139103053758621),(790,158882517467152),(792,1044956624082100425),(801,58492968690803916469930165103328043077),(804,12986944727088527310875),(807,7969961814929762992278),(808,1499200),(868,15237560103419438186538),(882,5111694644239442183116442404225157),(896,15938536383717355175986),(904,1819520228142006326),(910,64382199778489626327679123),(918,1121523865665216696),(936,14020088513050138288157),(937,30224768984008544149979140),(938,213862125879372),(939,216056316706820),(940,206716306915411),(941,218255339962372),(942,206716306915379),(943,220459195646028),(944,217706389553168),(945,1387141124380196884),(946,224852409729028),(947,52177918776150750376049100243536674834),(948,299612925305010673274476331028),(949,93394131737694472273362980),(950,213858098855952),(951,3481897),(952,4538367472023697268772),(953,3547417),(954,1860034478551220249),(956,3252489),(959,3350797),(960,126034132481866612198375459),(961,215507366297616),(962,128451984121095870547787811),(963,220455168622608),(964,15385134061506068627506),(965,224853215133712),(966,3514697),(967,3514711),(968,70126147051758942621581445),(969,153384153923588),(970,99135754527523827993837585),(972,990912329042010260),(973,3350807),(976,3449113),(977,16624242828369326241873924),(978,26598323611591230288461832),(979,36573843362455771744075796),(980,139103321948317),(981,121510666346653),(983,3350811),(984,8707908163813708046537),(985,103367511432038939215175702),(986,9335025397028340605081),(987,70125667499472768617226393),(988,106115154452653),(991,3350817),(992,3416379),(993,3547437),(994,3547433),(997,3252519),(998,1715937986401337432),(1002,23112771382555830661935218227704515318830116274217),(1003,2531625),(1004,3219781),(1005,1532048),(1006,17614096474918247351157474233877225490),(1008,3350827),(1009,8449437547608159887508),(1010,1031417234474549380),(1011,6936818042713255731354),(1012,324298208920715280),(1013,167678610489360),(1016,8412471985915394564120),(1017,207266331328604),(1020,13909259411126936313876),(1021,125352715067437),(1023,103367511405016791560798230),(1025,3547447),(1026,3383611),(1027,3252585),(1029,3547451),(1030,12617996332616766644249),(1035,176479737397336),(1036,4464440851152175808532),(1038,20771398479256599329133785817098108932),(1039,3252549),(1042,1396180759362314262),(1044,8412471988114417819676),(1045,118761685950665),(1046,208915598639155),(1047,217710416576588),(1048,191871893323852),(1049,990909029164671124),(1050,224307486343244),(1051,3911115112128210075664),(1054,963853891261898837),(1055,7969961829224622252185),(1056,11843278096073809494024),(1057,7969961830873889693849),(1059,3383639),(1061,1783634368037486621),(1066,846777897163530403),(1068,7859155233203050152083),(1072,3514721),(1073,124826092412244734289264675),(1075,163281839194144),(1076,3449189),(1077,14056905430107817787428),(1080,1067470223769706644),(1081,218256615301124),(1083,118761685852310),(1084,1008916277895307353),(1085,15237560108916392214578),(1086,963880281621602393),(1087,136904567349449),(1088,531454996156432404),(1089,1008923974476701785),(1092,13872496543862459400265),(1093,1139511872942612643),(1094,13909331477518141128740),(1097,192967377928208),(1098,71333523232275341860118673),(1100,12544200349672563974164),(1101,94912114086816707875545129),(1106,846777897163399315),(1124,815240603533222020),(1126,93393098625440303915671572),(1162,136904768676041),(1183,42041886261159949757585350430703296537),(1184,1391660117304688665),(1189,1391660117573165081),(1227,8449599696438547857609),(1228,963853891261964377),(1229,106389051204313617468227613),(1230,103374594995274042564861983),(1231,16980353181),(1232,8560248627436069265541),(1233,55616380669045303128752264),(1234,11544125605),(1235,7969952822025031721093),(1236,99517145063570),(1237,15100813469),(1238,71333523232275341390340236),(1239,3416373),(1240,3088693),(1241,7859159753297432559773),(1242,3088741),(1243,3121529),(1244,209465086230632),(1245,4612235524110300315752),(1246,208915598770235),(1247,3449141),(1248,139104060186805),(1249,139104060448981),(1250,3911115109376611991556),(1251,262473817026242664836754456580),(1252,105565600006289),(1253,3416405),(1254,851280946967969948),(1255,139103053758677),(1256,16980353237),(1257,3547457),(1258,238048629882912),(1259,169328482099220),(1260,169328750534692),(1261,3481957),(1262,2924853),(1263,11400574283493642354724),(1264,1697253593662491852804),(1265,107598235323386772274618404),(1266,12544200349672429223955),(1267,84628386424220445135052825),(1268,3088705),(1269,25300574240),(1270,3383607),(1271,2629943),(1272,136904768397481),(1273,124259512238227),(1274,136904768413877),(1275,3088695),(1276,136903493353625),(1277,136903493345433),(1278,3416445),(1279,3121473),(1280,4612235510914415599641),(1281,10805797008),(1282,25569009696),(1283,123709890969813),(1284,15101305045),(1285,1860053720273141786),(1286,169328750534676),(1287,3514709),(1288,3121461),(1289,9187455939787927240776),(1290,1387164214124494889),(1291,7708108025918066479717601157464109),(1292,2535603294400404307076915082444845),(1293,4464643538976615301152),(1294,1391678813230661720),(1295,15101075617),(1296,1387164214124494893),(1297,1387137825644060713),(1298,16711868617),(1299,4464643547772708323360),(1300,7859159751647963676829),(1301,106113677861008),(1302,4706086072897311371056559204647076),(1303,1067469673342738564),(1304,1711436586065502237),(1305,70126147164364328548991108),(1306,7896107249999589056584),(1307,990910679572750483),(1308,2793781),(1309,208923115102330),(1310,2793753),(1311,2531609),(1312,11400484168065083408392),(1313,118761685950662),(1314,3547445),(1315,238047824592916),(1316,89464348029139844178714632),(1317,123709890855069),(1318,15101304989),(1319,16980082797),(1320,124259512524978),(1321,3449143),(1322,118761685950614),(1323,129757741392035),(1324,100065961246871),(1325,99517815996548),(1326,12148170884),(1327,124259109585043),(1328,3449209),(1329,292763116193030185),(1330,9187541524128665510052),(1331,959366237305086084),(1332,959370087072440467),(1333,228702781046816),(1334,990912329042010308),(1335,209461327560736),(1336,16711983288),(1337,9335065929974743187604),(1338,139102516641949),(1339,16980287676),(1340,8302007727800892760212),(1341,125908175700131),(1342,8560320693827207323812),(1343,64684320575458385446764690),(1344,138554371711148),(1345,3911115109377417396240),(1346,2547993),(1347,11474271148208413655060),(1348,115460667646115),(1349,136903627808952),(1350,16711983320),(1351,136903694672053),(1352,1121523864054464665),(1353,21476155457),(1354,120411020517574),(1355,120960373588122),(1356,1121499673590669476),(1357,1535794001306517592),(1358,8449514108801221181593),(1359,977391630326628438),(1360,8560320698775009304709),(1361,124259244089522),(1362,125908377215140),(1363,1121520017039089824),(1364,1139531116543770772),(1365,1044959372793946278),(1366,207266331443308),(1367,869297544769216676),(1368,3219755),(1369,15906611418),(1370,1387155418031357977),(1371,7416419872882549883016),(1372,9335174021313602289812),(1373,139102986444981),(1374,1693419988264427607),(1375,207261499015204),(1376,7859114700806403817619),(1377,37783433354953237272592409),(1378,208915598770275),(1379,69219378967641615043338372),(1380,114861087508179586827198500),(1381,139102986395805),(1382,563009331411771440),(1383,169878908960800),(1384,8449437544858776813732),(1385,1139536614571606189),(1386,12544182334724164321300),(1387,4464643538975810011156),(1388,4464643541177115254852),(1389,972895731106521238),(1390,64382716314343088936083592),(1391,1607853794636169308),(1392,36574359943366671304376340),(1393,2629941),(1394,19647000148815909365219348),(1395,139103590383789),(1396,881488572200419183259267137589),(1397,3219739),(1398,139102516633757),(1399,3416365),(1400,2318615),(1401,207262304305184),(1402,196270946697320),(1403,13872496536165609447479),(1404,2398315446753187594260),(1405,16980082781),(1406,3481901),(1407,1711436585125978141),(1408,125908511432870),(1409,16712015944),(1410,97318120980524),(1411,6936804533563976523923),(1412,846777897163366547),(1413,6936804533562902782084),(1414,12544330953511867547668),(1415,1693419987324706841),(1416,139103590424749),(1417,7932928714643804045465),(1418,846777897163456675),(1419,92919940923524),(1420,8560081976655388893320),(1421,37783433354926297895436300),(1422,972894630654935187),(1423,6936804533563976655011),(1424,127558718357668),(1425,3416421),(1426,1693419987324903497),(1427,118211594469399),(1428,828762948092846230),(1429,1319056),(1430,3121433),(1431,574473397570418527482049511557),(1432,1387141124380270633),(1433,1396180759362314278),(1434,136904567349401),(1435,940942028867007175288410570788),(1436,257522057164172478927826354196),(1437,2629913),(1438,208915598639163),(1439,1711436583582261277),(1440,26598766324441800062976020),(1441,8560320698774203957381),(1442,3088681),(1443,125908846747772),(1444,299617156656059788919784898580),(1445,3514649),(1446,1139510223138218132),(1447,8560118013149324804232),(1448,16980222149),(1449,139102986444957),(1450,1499280),(1451,16980475997),(1452,16979435613),(1453,3416349),(1454,9335097462319832539309),(1455,6936791021115491508372),(1456,139102919499930),(1457,129757943210180),(1458,954852741670437013),(1459,31435797993673398306504724),(1460,169882667630696),(1461,139102516682909),(1462,12550824068),(1463,1535756613347213332),(1464,1387155418031472665),(1465,36573843362444225194147860),(1466,119859250946199),(1467,11400484201054459166740),(1468,11437512780695877312553),(1469,8560118009301034098824),(1470,1581200),(1471,206716306915383),(1472,71334187369106840803901597),(1473,89464347790447414391930885),(1474,8707894651364686012580),(1475,4464580488581026824212),(1476,102761941677051505598177305),(1477,1062975421308805284),(1478,84628054328766330044620820),(1479,84627943648301887787311124),(1480,136905037226148),(1481,84628386370159656615223316),(1482,136903627571353),(1483,136903627645081),(1484,102762421346446116274118676),(1485,102762421305910970848714772),(1486,7221379649562506678158901750562836),(1487,102762421346442267177951261),(1488,84628386424216046014742548),(1489,693275741956238865851345977364),(1490,2433305),(1491,175926222757913),(1492,7932928714643804045459),(1493,36573252999098015563456544),(1494,8707894651364148805773),(1495,8449455562006669402260),(1496,8449478083853298319529),(1497,4464580490782332067860),(1498,36573843362462368478339104),(1499,36573843403007410850627613),(1500,1855549574849822808),(1501,185270796533776),(1502,36573843403005761583185949),(1503,136902688047257),(1504,206716307046455),(1505,71334187369105191335133341),(1506,16711876809),(1507,36574359943366671304376356),(1508,7859159753297432559769),(1509,36573252999098015362129952),(1510,136903493427353),(1511,11400484171913575432200),(1512,27917819936),(1513,106114751766686),(1514,1396163716932059161),(1515,529893954154155095229902028946),(1516,15532644956004581916740),(1517,136904298913976),(1518,309521886043754414385807376404),(1519,102770058275972434868215828),(1520,841892317396766186440424194068),(1521,207266331443292),(1522,828762948696719399),(1523,16624427273292065200537604),(1524,169328482099236),(1525,12544339963460102823956),(1526,114860497212360430954651668),(1527,1445703312833134617),(1528,26296534919090384597680153),(1529,102763306790159455309414420),(1530,7969961828125110730888),(1531,37782916828106975730884644),(1532,6789194545579405934629),(1533,84629271867924987473240072),(1534,7121271974300132548756),(1535,26598323611591230556938248),(1536,65289853454972069885542548),(1537,62870636635070971071570060),(1538,545000432003981344),(1539,812120101421584147896101642248),(1540,8301994210404001357972),(1541,27917819952),(1542,1387137825643929625),(1543,11437512780696078565398),(1544,842272647731773588),(1545,29319587310865558299418632),(1546,3210026233041166532633),(1547,7121289988698977632404),(1548,1711436586065600541),(1549,1711436584387567645),(1550,614085967448973804700899147924),(1551,5132063715691063278097326744469652),(1552,36574359889323477923438621),(1553,11400502217102437531668),(1554,27808540860944495759736852),(1555,136903627808918),(1556,1121520016703504534),(1557,11474271148208413655048),(1558,217903743080170592250078871560),(1559,9187325324954447413396),(1560,16980271292),(1561,14094319779),(1562,84628054247692739853574152),(1563,206716306989143),(1564,70125113957529071935365273),(1565,84628054391824420939399176),(1566,213857293451268),(1567,66497856833785376866992273),(1568,68311208692245968312369315),(1569,56826413396899792099238028),(1570,299612925304997155878524452884),(1571,118761685925911),(1572,13872496543861586862121),(1573,4612231004565740625940),(1574,544983938993922068),(1575,4612235524110300184664),(1576,175933403701289),(1577,4390739469092807680020),(1578,102762273731957281458987028),(1579,55617339931263982684496008),(1580,169886089748521),(1581,228706539602008),(1582,4612231018860734283864),(1583,3088727),(1584,12953460905),(1585,114860497212360430954651716),(1586,13909408032113864384580),(1587,12214804599),(1588,59157542089216054855065195877165727765),(1589,106114751733918),(1590,1387138925357015081),(1591,1026913077574344741),(1592,918828893057810573),(1593,4612231018860734382172),(1594,972895731106128019),(1595,107598235323379625314517013),(1596,55616823422429918951276677),(1597,544992733207896084),(1598,170982179258456),(1599,207261633257508),(1600,118761685926089),(1601,12483272827),(1602,4464566977782278955049),(1603,7121289985950198530201),(1604,125347882672165),(1605,56825896815999337094086801),(1606,117659958976631),(1607,1697925787183579228),(1608,1026915276597567525),(1609,1008889887535603797),(1610,1711498158918287452),(1611,13135149190774271000612),(1612,106115422888109),(1613,59157542089216054855065195877501272085),(1614,65289410679062857581273236),(1615,20737171504),(1616,869295345007566989),(1617,972895730301067417),(1618,123707340365981),(1619,13134568226422339821604),(1620,8449410519962276364451),(1621,1450145),(1622,55617081717386495296413829),(1623,37783433413511580186583125),(1624,125352446599209),(1625,99516675235989),(1626,89464347821972611783745544),(1627,402911603513980299844104984482434380791812),(1628,136901613322292),(1629,120960775880800),(1630,12544222866021097381913),(1631,2810137),(1632,136903694753973),(1633,84931392682915844300881942),(1634,102762089264516543759417349),(1635,30528955996465789566951449),(1636,175926222889001),(1637,75263602129241704745992344),(1638,124809067028678),(1639,139100905775156),(1640,1008892082800304153),(1641,4462669911486872444990746554245260),(1642,19647000139807061178581012),(1643,107598382910851810972770345),(1644,139104127590618),(1645,71948197688366405637382416504971272200),(1646,94562362466345),(1647,20737171488),(1648,2398342471100536193044),(1649,56497625724535842859483891440925409293),(1650,11400556238304780255240),(1651,616564566355683559577280053273),(1652,9335043388327172775961),(1653,139100905906204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2376025,get4 s2376025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2376025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33b655a8a3f171d 0x3392673cce919cd 0x28341a3826f0092 0x1aec4a4890d12ce) (w 0x327c55a46bb8d46 0x1aee07486bb1922 0x1aea64fc5910bb1 0x1aee49f8ce719ba)) (q (w 0x2fa49fc3db0e49 0x1e2c2908189023e 0xbfc41788350eb6 0x3a41b182fd05f6) (w 0x47e3dc846a817f 0x1c417f87550ef5 0x2fa3dcc323063e 0xc8c18f806f00d6))) (q (q (w 0x1fd457e87f7062a 0x24da035c26f156a 0x1bfc5c4406f888a 0x21b45228a0f071e) (w 0x256205fc67d10de 0x22fc3ea86bb00de 0x81467040238046 0x2b8c1c5431581c2)) (q (w 0x8e01189728d77 0x121624286b10d19 0x1f5628f85e50a85 0x2642436c4451271) (w 0x1f2c15a40238046 0x339e1b18b7099c3 0x1ca635a85ab0e51 0x2312011c0231325)))) (q (q (q (w 0xa6c1d74ce98856 0x8e01188f499df 0x99c3318c7710f5 0x85a679c36f19e3) (w 0x1e4c0994cf58c5a 0x150a3c9c51d0a42 0x115a67bc51f0b9e 0x7f422c4cf9868a)) (q (w 0x150c271860699f7 0x215c31b851d161a 0x33dc3b68787109e 0x1d7c42886068c6f) (w 0x150c2718544909f 0x11fa67fc23f19fb 0x1d9440d836f10c6 0x262a431c8350eaa))) (q (q (w 0xdcc1fd4d018dbe 0xea2681c3ad075e 0xb5a682c373079e 0x33f44274d078092) (w 0x342e10584589a13 0x3436021820d02c1 0x244a687c2670cf5 0x10c446d4d118e1a)) (q (w 0x81466e845e9a27 0x274c4ac842f1a26 0x10942c9871f1122 0x6c42024d158e96) (w 0x150c0b082cf0646 0x201457789cb0f42 0x204c37986ed0de2 0x117c50d880f1022))))) (q (q (q (q (w 0x1b2c2c9820519ba 0x236c4ac8747121a 0x109421784311a2a 0x1c2c3d94d158e96) (w 0x291467389228f67 0x345e2c9871f1122 0x31646734d199a2a 0x195a62cc7471a02)) (q (w 0x34764be8d1b8b4a 0x236c65e8967130a 0x283c62c89590856 0x2b5c3fb86f10e16) (w 0x164c491836319ce 0x346435586a71a2a 0x344c3a54c598e96 0x38c07489231a2b))) (q (q (w 0x1b8c26e4c5998b2 0x10c10181609a33 0xb5c08e8be49a3f 0x34861a482da97cb) (w 0x2522691ccd91315 0x1c5a011c02318b2 0x274c6644c598dde 0x8e01188be9a4b)) (q (w 0x24ba693c21108b1 0x8c4b94d29888a 0x34ae05e84088047 0x34b616d824705b1) (w 0x1e401a4d2f8eb6 0x1cdc67e88349a63 0xb6a699c6f70e6a 0x1c269ac03f04f2)))) (q (q (q (w 0xbf418f831d09d6 0x8343b0431d84c6 0x8e011899289d7 0x34de1dc87a30775) (w 0x98e13182ad05a9 0x1d6c16ac03f1705 0x14b43844b8384c6 0x34ee4f484569a73)) (q (w 0x34f6386844511c9 0x1a3a011c02311e9 0x343a69fc6670d62 0x346c4964d0f8cc6) (w 0x35063868c8d1266 0x235a6a1c379001d 0xfc69b4d459966 0x7942024d478086))) (q (q (w 0x1bc42908d470266 0x11fc2a28b0d0dfe 0x20d43aa879b1036 0x231a3cdc03f0b26) (w 0x1812463c4230842 0x166c4af46059062 0x351e02484b49063 0x35260ff812502bd)) (q (w 0x24326a5c6f30805 0x353e46d8d4d885a 0x35461a6820d08bd 0x15026a9c29d1a05) (w 0xdc46954d558a3e 0x297652e83ac9a57 0x262c0ee829d00f2 0x21ea6abc8db121a)))))) (q (q (q (q (q (w 0x20bc28f85410cde 0x1c341b48cf30eb6 0x24340ee8ca1126e 0x21d2337c0d111b6) (w 0xd4226cc6db09b2 0x1d5a1a8c0870fda 0xe2c3c186db84ca 0x35407286da8fdb)) (q (w 0x3544506838b0f06 0x274c5228cf919f6 0x9e45ce487586c6 0x328659189cb08f6) (w 0x2e3c2a281e10f25 0x1e4e2c984731032 0x221c4fe89bd0045 0x1d9a6acc5930e3e))) (q (q (w 0x101a3b3c6ff0a42 0x1d9c43d83710322 0x20146a587870f5a 0x180439986c30d8a) (w 0x17f42f58a830bd6 0x274c6a88cf919f6 0x164c38f88851122 0x20bc331875a9a97)) (q (w 0x35646a589589ab7 0x34944484d4b8046 0x2e3c3cd4d598e3e 0x1e6e2c9816102b6) (w 0x35c073831d0eb5 0x1e2c10b83410f36 0x20d43df877f105e 0xbf41b887648f7f)))) (q (q (q (w 0x5742038405007e 0x164c3cd81e103be 0xbf42014407906a 0x35c073875b06de) (w 0x942203c82f080e 0x1d6c155c2ab0602 0x1bfc37d85210cee 0x272c2a185491942)) (q (w 0x99c33182aa8603 0x35c073875b06de 0x25c16d42ab8602 0x10c2a481610cee) (w 0x1ccc6a5873e8603 0x1c7c44389fd0046 0xda40374d4b8b26 0x35762228d410f12))) (q (q (w 0x206640c81e1171d 0x357e1b481250775 0xda469b4d6180de 0x2de61b48b789ac7) (w 0x25f26b2c44518cd 0x2df26b3c9671602 0x198433c4d69811a 0x358e6b1806e9ad7)) (q (w 0x1bc438687931ab9 0x358a3c9c9cb0dde 0x1e4c4428d5d93da 0x221c44887731942) (w 0x26f23c9c5930e3e 0x164c38f888713fa 0x85c40c847e9ac7 0x1d543cd87bb1036))))) (q (q (q (q (w 0x7840ae4755847e 0x1e6c3aa803f042e 0x1d562c9823f0f76 0x1bfc0efc1df0809) (w 0x1d543dd8545042e 0x1d562c9823f0f36 0x12842228d471a81 0x350443148198e16)) (q (w 0x99c3b48c9f0a6e 0x30d2002c593000a 0x1e4c037875b0086 0x22144178445000a) (w 0x272c44887731646 0x164c38f88871942 0x1b3439985f30bd6 0x2a0a002cd630da6))) (q (q (w 0x27b441782ab1ac2 0x1f143b98301110a 0x150c28f86f11122 0x164c38f88871396) (w 0x358c36986cd000a 0x2064679875a800b 0x164c11f882f1046 0x17ac29f80e701ae)) (q (w 0x1b4c36687330be6 0x1406b80e70cde 0x1b5436686d3118e 0x2c8c4e588850e66) (w 0x2cfc6b1888f0f1a 0x164c38f888713fa 0xdc42908788800b 0x22144f68d608557)))) (q (q (q (w 0x6441b484088603 0x85c3dd8aeb00de 0x20146ae803f02c2 0xaac6b4859308a6) (w 0x221426c86c30d8a 0xc0444388910ee6 0x85e2c9871f1aca 0xc641388d2b0eb5)) (q (w 0x10c69682db02ba 0x20bc3cd8755012e 0x1f14442880513da 0x221c4e588910ee6) (w 0x85c36885930e3e 0x1ccc2f985eb0bfa 0x27f459f8d6308a6 0x142c9871f110e))) (q (q (w 0x221c4fe87330e7e 0x355a10bc5930e3e 0x101c3df4271918e 0x10c1a48d2e8557) (w 0x9c4368882f0556 0x1ccc2f985eb0bfa 0x1f0c442880513da 0x272c44887730f8a)) (q (w 0x221c4fe8b3f08a6 0x35c06885930e3e 0x1410b873f01ce 0x221c4fe8d4b1ac6) (w 0x8c39985930e3e 0xdbc3318788800b 0x9c618e8756842f 0x47a002c00512e5))))))) (q (q (q (q (q (q (w 0x77c22c411f879e 0x7840f4864683bf 0x345c00288be8603 0x335a002c8bf12e6) (w 0x144a4431d8cc2 0xdc614e8d3e800b 0x3442a2846d1641 0x142a1e7c29d1aa6)) (q (w 0x17cc326854109c2 0xf3c4c544078422 0xe453087190de2 0x1a9c3518713113a) (w 0xdc44b343cf8b26 0x1cf436583719316 0x1a9c3558733079e 0x13861a38ac2879f))) (q (q (w 0x354467d8bbb080d 0x142e07d81dc880f 0x1b2203fc07f001e 0x1c6454186ef05fe) (w 0x29846a88cf919f6 0x225c451889d13a6 0x137229bc7330e7a 0x3c07d81d7033a)) (q (w 0x34fc24282a1051a 0x17f446d85370d96 0x164c33386010bd6 0x35c07382708a6f) (w 0x814378877b0a86 0x117c38c876d0f06 0x29846a88cf919f6 0x22744e987c30072)))) (q (q (q (w 0xd1c29b873f1146 0x2564486898b12ce 0x1aac1e785930e66 0x9c601180050d4e) (w 0x22fa1e7c5f3189d 0xe42a0427184e2 0x1cec3788537913a 0x3412337c5f3195e)) (q (w 0x1c345f9893701a2 0xe453087190de2 0x1b262f9873f113a 0x1234146808d00fd) (w 0x1a3469f84850556 0x16942518a9480ff 0x344586897d09ba 0x272c4fe8b3f1aae))) (q (q (w 0x19bc38c8985110e 0x1b8449b846d0e1a 0xdc408f86910d96 0x259c3998311053a) (w 0x1fa08fc98b0cce 0x1b2c36c86d10bd6 0x2cfc39e873f11b6 0x1f0c3b989cb13fa)) (q (w 0x224444389ed100a 0x262c3338733110a 0x359438c407f921a 0x47c364807f0557) (w 0x164c229873312ce 0x1fe35586a70d46 0x22fa08fc58b079d 0x8c002827100fe))))) (q (q (q (q (w 0x9c6556871880ff 0x101a03fc07f12e5 0xe445189d319f2 0x1cfc4508861113a) (w 0x108c4ac85f30e66 0x227401c8cbd11b6 0x17cc08f873f0de2 0x15221e7c5930e66)) (q (w 0x11b4203c89d0072 0x1a440718601167e 0x19be188829d1a9e 0x1b6436885eb1069) (w 0x33e439e873f0f16 0x7f410689d313fa 0x1c6450d8891110e 0xd1c68d897d0e16))) (q (q (w 0x2614333866f121a 0x1ccc4ac898b12ce 0x1aac03f83cf0b26 0x8c00286a30d4e) (w 0x29843ac8542879f 0x180459f889d0072 0x108c46d859301c6 0x22fc03f8023079e)) (q (w 0x1b2c346407f92e6 0x22745c4873d08da 0x1fdc4df86f1141e 0xd8c3338a0d15ae) (w 0x1ccc491898b01d2 0x22fc35386a30b26 0x14011807f12e6 0x14c41bc8708800b)))) (q (q (q (w 0x1600289488047 0x2fca03fc5f31401 0xa2446443cf8b1a 0xdcc54c83a90536) (w 0x15ec44c466f87aa 0xf541b983aa8d93 0x101e203873a8eab 0x2b6a3c4c57b15a9)) (q (w 0x3a3c9c1430a5e 0x3445f9479b8542 0x2e4451786908f77 0x1a8415f800b04a6) (w 0x1e3c40047bf8cce 0x12ae21084aa8f1f 0x1efa40cc1f50289 0x14dc39f47bf8d5e))) (q (q (w 0x2e3a29bc51f0bd6 0x20d2431c0e3040a 0x101436281910f5e 0x1bec2a047af8806) (w 0x11cc35488c78cf2 0x151451e815c9193 0x2ab62d38722945f 0x335a56ac2bf0d41)) (q (w 0x284459e4b0d8daa 0x1d9264fcce71777 0x31dc41a8cf104f2 0x1b3437f86f10a42) (w 0x232429b85410da6 0x225c23986a91732 0x1cfc44e88690072 0xe2a29bc5890be6)))))) (q (q (q (q (q (w 0x1cf2464c73d1422 0x1b54678c9db113e 0x1e8442f4cf3961a 0x345e1f384aa90bf) (w 0x227e4ed889f0e85 0x1562695ca6f0e85 0x34b624486910e06 0x1dda697c10b1821)) (q (w 0x162c025847d0fb2 0x12be25780190b32 0x1dde1b5836d0ead 0x1f66093812313c1) (w 0x149629185251389 0x34fe1b983d30799 0x58218ec6cf0639 0x195a6a0c03f01be))) (q (q (w 0xc424c4d478c12 0xe326a9c5571a97 0x7b40a24d5796d2 0x2fe13b80be828b) (w 0xe3a6aeca450725 0x1bf437d8b7796ee 0xe9a05fc277017e 0x35861478375082a)) (q (w 0x20326b1c5a11485 0x2dda3c7cbd50f1e 0xe3a00bc0170032 0x845c44b7784fe) (w 0x1e7c4d789cb071e 0x5e072801702c2 0x339a6b2c3eb1ac1 0x1cf26b6c45915c6)))) (q (q (q (w 0x8446094d6f93fe 0x35c610084589827 0x305a6b9c495001d 0x16545db4d75852e) (w 0x35e638385569aef 0x1a82420c84108bd 0xddc6b94d7b8cce 0x35ce1d58c0106f2)) (q (w 0x1ba26bec0cd0bc1 0x35fe3a58747085e 0x57a6c0c285001d 0x1aa402482db174a) (w 0x360e35e8724974b 0x2ec26c2c20702b5 0x16cc3934d87884a 0x362e51e815a9b13))) (q (q (w 0x2fa6c6c5bd0e45 0x182c26e40bf81d2 0x22026c8c61b1b1f 0x16cc3914d9381d2) (w 0x3a446683a49b2b 0xef4542815c919b 0x36662d087229b2f 0x366e116835908d5)) (q (w 0x2f5257dcafb0d91 0x27b4591867b0dfa 0x1f4616d87d10fa6 0x1d2a6cec21108b9) (w 0x1d243748d9f89f6 0x368e2db8bc49b43 0x1c9250ac3611429 0xcc24b4da58d6e))))) (q (q (q (q (w 0x1bfc3788d369b4f 0x36ae0708b929b53 0x269a676c0e919d9 0x183c2ab4dad8916) (w 0x1564014817e9b5f 0x149c2aa4db18212 0x36d623b88729b67 0x1c26dbc51d0ac1)) (q (w 0x1a323b6c76d0ef6 0x2a1c412477b9b4e 0x1a3c36e8496950f 0x1cfa24bc6690d22) (w 0x323c38a4da78dea 0x2a42647c6ef0dea 0x26bc1c54a9187da 0xbca6dcc8110df2))) (q (q (w 0x57a6ddc025005e 0x64a6dec4591676 0x11b42ad4dbf8d82 0x1a043b88cf09b83) (w 0x11cc05f4cf184ee 0x370e366882e817f 0x1cfc5b886f71845 0x2f7a611c0e9105a)) (q (w 0x228c44e8a450072 0x1cea611c0e91846 0xf7c6c14dc58dea 0x329e653838a9b8f) (w 0x1d5c43980d50719 0x195a6e4c7830ec2 0x3944394dcb8c32 0x373e1c9838b1b9b)))) (q (q (q (w 0x374606885e30aad 0x8145e7cbcf0725 0x18cc5414dd381c2 0x84c22f4dd58c6a) (w 0x1dc429b4dd7869a 0x3766354827708e6 0xb0e1dc82c30715 0x1cf427485e7105d)) (q (w 0x1cc439f4ddb8e7e 0x360a6efc5e71bbb 0x4140be4de187ea 0x16bc3954de38452) (w 0x37962f387428e57 0x291440182c308ad 0x1cf2161c36113a6 0x204c22b4de78df2))) (q (q (w 0x35c07387569bd3 0x37b6094815e9bd7 0x27126f7c11114f1 0x15926f8c6cd04ce) (w 0x191a6f9c3bd0dfe 0x37d6108858d0be6 0x15a42b7852f1031 0x37de13086909033)) (q (w 0x1cfa6fcc6b50b8d 0x5726e8c38d1ba2 0x217c0af42c5858a 0x37062f18dc090bf) (w 0x37ee15782ad13c1 0x18e2520ca410749 0x330c0af4dfd90a6 0x37220ffc1ff0c6a)))))))) (q (q (q (q (q (q (q (w 0x22043fe80e5135e 0x18d6094836117aa 0x330e07280d50ead 0x16cc6ffc6b70e45) (w 0x27c635b89f09c03 0x380e1d483791351 0x381647f86d5128d 0x381e2f9858d1845)) (q (w 0x372a704c6bd0e45 0x169c6ff4e0b8b66 0x1cbc368873c9c1b 0x149c2d085569c1f) (w 0x384e1f88da49c23 0x5440aa8cdf0719 0xece1d9874282a3 0x328a0ccc1990bc1))) (q (q (w 0x8a46434e158946 0x385e1b08bd4990f 0x22a70cc2bf1601 0x1a0210ec22d043a) (w 0x9b43ad4e1b84ee 0xe2c37e867c9c3b 0x388606c838c9c3f 0x1a9c13b8abf0e2d)) (q (w 0x1d82711c6ef0dfa 0x11b45b34e258f96 0x2d9e2ab855501a2 0xe32713ccab0305) (w 0x204c4d78a610eba 0xaec178475d9022 0x2d3e1ee8b4e9c53 0x38ae2c585f51841)))) (q (q (q (w 0xe2a716c9b50cf5 0x206c23e4e2f905a 0x38c6272881b987a 0x190a622c4731889) (w 0x357444846338c66 0x1b546f3838a8c87 0x180c6e14d5d84fa 0x20b43ad873d0bde)) (q (w 0x36407586f906ca 0x37726e1c3930716 0x166438c45ef8bde 0x3842cc8c4a9bbb) (w 0x4dc56e4e338bf6 0x356e3308d5a9c6b 0x1bf471bce2d0e35 0x1bec33c4e398de6))) (q (q (w 0x2afc38f4e3b8a8a 0x1cf271fce391c7b 0x28a2720c72f0d9a 0x2fac39d4e43885a) (w 0xb1616283bc9c8b 0x2f1a723c0ef1765 0x23925e3c3610e1a 0xf945834e4984de)) (q (w 0xa3458a4b0786f2 0x2eb627f8bac962b 0x272c5f986f7023d 0x582725c719110e) (w 0x1292726c0490b2e 0xa643f244c18982 0x2ea61bf8ba88fcb 0x393e07780e1116d))))) (q (q (q (q (w 0x394617780a905e5 0x2fe2c886a9017d 0x1cfa729c6010d91 0x940c04e558be6) (w 0x4147084e5782fa 0x29ce2ce8a729cb3 0xc0e41783030ec1 0x396e072804102c1)) (q (w 0x397608285b90ab9 0x39320f8c1f1028d 0x1cd42024e5f8422 0x1e1c3d68a830322) (w 0x92419c89e09cc3 0x22e2731c2130806 0x22ee45b88bb0aea 0x39962c6857b12f1))) (q (q (w 0x39944b7858112d9 0x10b41d748bb9176 0x39a64e586c89ccf 0x1032735c4451275) (w 0x299c2ab430b8616 0x39b625184ce94cf 0x126a737c4231a09 0xa54617449b89ee)) (q (w 0x39ce20b83a89ce3 0x2c7a738c10d1ce1 0x39c40078b1f86ee 0xa6417b4e71914a) (w 0x32606481f09ceb 0x156a0f8c2bb0799 0x2a840878e778e06 0x2f5e1be8bd69cf3)))) (q (q (q (w 0x39ee177802705e9 0x39f61778e5106b5 0xece10385fb0765 0x3ee1bc80fb0755) (w 0x15642ab84f50931 0x178c44f86789cff 0x227e2ac855708da 0x3a06311861109b9)) (q (w 0x318a73cc4951cf2 0xeaa631c9cb13fa 0x3a0e29589a90e0e 0x227401c8869118d) (w 0x112c4a448c78e82 0x2f72743c7331d0b 0x3a2628e860101c6 0x231a745c21d08d5))) (q (q (w 0x7d41e64e8d88e6 0x11c423b89c49d1f 0x3a4e28384b89d23 0x76a74ace411bb5) (w 0x193274bc41b0336 0x15c2283c5070426 0x2f5a74cc52f0286 0xd0c7304bd7801a)) (q (w 0x2c860188b209d37 0xbda74ec3290dd5 0x15a274fc359009e 0x3040074ea18e0e) (w 0x3a8e2aa85570062 0x186728806105e5 0x307a6bdc6b31af5 0x1afc3c84ea5821e)))))) (q (q (q (q (q (w 0x32b61488cac8f23 0x35ea753c10f001d 0x149c4bf4ea98576 0x9fc33e4eab92ea) (w 0x52c0c04ead88ee 0x1d0a757c08900ae 0x1b2c3a14eb19422 0x3ad637b873c9d67)) (q (w 0x361609485811b09 0x17a75bc4890ab1 0xfb41d54eb98156 0x3af614a83aa9d77) (w 0x1f5c1c54ebf820e 0x3b062f185408faf 0x1c065ea88030e01 0xd8407481bb0779))) (q (q (w 0x68607c81a08377 0x2caa761cd011219 0x34644864ec58112 0x1ece2bc87b29d8f) (w 0x3692242c6670909 0xd546564ec987be 0x30361b18c0c995b 0x20fa337c42d0cdd)) (q (w 0x1e44597483f8b5a 0x4ee1ee813a8f23 0x3a8a24bc00b092d 0xb43724b2f8e06) (w 0x1d9e37b87668dcb 0x29ca319c5230c65 0x1c2c56c4a738a4e 0x1b9624886e495b3)))) (q (q (q (w 0x5e23b3c51f0ecd 0x1d1a751c3ef00ae 0x1c0c3464ecb8c1e 0x3b3e0cf85e09d9b) (w 0x3bc28e85751849 0x67c0ed4ed18bea 0x3b5643382d89da7 0x3b5e0af8a85077d)) (q (w 0x155a524c6a91491 0xa0c6204ed99d02 0x15a2620c3810cd6 0xa6c0074edb8d36) (w 0xeea76fc2891dbb 0x4a42504a85950a 0x85631682149dc3 0x1d6a316c5a90cad))) (q (q (w 0x39ca13ac27504ca 0x15dc01d4e738206 0x3a52771c6010a3a 0x27f41c9838b1b9a) (w 0x179c5414dcd935e 0x3b9e2fb87429dcb 0x14bc63a4ee98da6 0x29144e58be098eb)) (q (w 0x3912775c891110e 0x3a32722c9cb13fa 0x10c0af4e8d8daa 0xcda777c20f1ddb) (w 0x9cc58d433780f2 0x163c71d4b1b8daa 0xc6439e4ef188e6 0x29144fe84090716))))) (q (q (q (q (w 0x22144488887100a 0xa74721431986c6 0x3bce24a88328813 0x1ba264fc5f3193d) (w 0x35c4f24ef589f6 0x3bde0738ca093cb 0x1f9a77cc0e90a85 0x1f9e20d819f16da)) (q (w 0x2e4c77dca3f0725 0x3ac4394efd81c2 0x3c061ba83a89dff 0x26bc4fe882d0719) (w 0x23e42fa8ce89e07 0x330c3c14ce991e2 0x1cf2661ceef02ba 0x367c3a44f058dda))) (q (q (w 0x115c5718a149b3f 0x16bc2e184a49e0f 0x3841028af89e13 0x122c08785589e17) (w 0x120c31185549e1b 0x262c35489669e1f 0x13dc5448bc29e23 0x106c1c0800b0932)) (q (w 0x1eac2aa4bc38612 0x2c3f38bc31e27 0x3c5624784dc9787 0x2c3f38bc31e26) (w 0x2f0c78784dc9787 0x13725e1c00b0fce 0xa247214f0f8dc2 0x2c3f384dc9e27)))) (q (q (q (w 0x3c6603d84dc9e2f 0x2c3f3841b1886 0x2c3f38f189e37 0x7fc15786349e3b) (w 0x4a4024870f1dae 0x22fc4918967126e 0x7dc04688f5130a 0x112c2ae897d0ae6)) (q (w 0x1c240e0851b0a4e 0x1f6c27880b3081a 0x96426e862309ee 0x3c6c0318333065e) (w 0x2c3f3841b048a 0x3c741c08f130612 0x24cc78389548383 0x7fe4c188f1123e))) (q (q (w 0x1f9c20d87ab03b9 0x7046558f1d0016 0x106c3d581d884b3 0x2a1a0ecc00b0fce) (w 0x4a42c082110e1e 0x22fc491893712b2 0x22fc72f89668c6b 0x115c40987a111ea)) (q (w 0x149c2d08bc29daf 0x255431a89529787 0x18d476b81fe8c6b 0xe04789825901a2) (w 0xd5464c833f1786 0x32ac0ec81f30116 0x1f9c78781c11e3a 0x24da0ecc44b0016))))))) (q (q (q (q (q (q (w 0x26bc1c581ff86c2 0x112c22b89231022 0x70419f83811e26 0xc240ec833504c2) (w 0x32644ac841b1e3a 0x1b845c241c18382 0x2fdc49a41d98516 0x228c522838b06c2)) (q (w 0x1eac61f42598e86 0x106c0e081050fb6 0xfda0e0c00b0fce 0x26ac0ee81050882) (w 0x18642d9844b0e4e 0xa2c78783348c6b 0x3c7478986348f57 0x70620d83810382))) (q (q (w 0x310c31ac3550115 0x103478e81f30382 0x706184841b0702 0x134a0c9c6b50325) (w 0x89c1fb4b858d6a 0x7025e1c7db0896 0x188c28041c19b46 0x23d464489229887)) (q (w 0x3b5e130867a9913 0x310263fcc7f1781 0xb0c4484c418572 0x256449b870d1782) (w 0x248c65884410896 0xe0478981c11322 0x3c743d58c4111ea 0x106c00587e70612)))) (q (q (q (w 0x3c6e68c89928383 0x189a5fac5ab17e9 0x106c3a6800b0fce 0x140426e46279326) (w 0x147409485648a03 0x1f9c78d86269e3f 0x15ec78f46278016 0x256478389369e37)) (q (w 0x326419f82891246 0xc2478e841b0666 0xe45f04c998896 0x1cec451889d148a) (w 0x2f8607485f30b1a 0xee278fc0bf1259 0x20444f689fd1e0a 0xcfc1548457101e))) (q (q (w 0x23d2790c32f04be 0x16f45c24f239882 0x32c463f8936970b 0x326419a4f259322) (w 0x326678e83090836 0x26fc4ed889d1591 0x14fc4974f278fea 0x33c47938a150726)) (q (w 0x2f0c32b425984b2 0x17cc4c2872d0b7a 0x26fc44e87430bc6 0x3c444b98937142a) (w 0x326436582590d46 0x31047918f25070e 0x70431384410896 0x2c3f38f1d0f56))))) (q (q (q (q (w 0x1eac4c5841b0612 0x2c3f383091e3a 0xd8479042598836 0xcd44ab89350d96) (w 0x3c8c12c826104ee 0xc2478e87ab0702 0x189c20d800b0fce 0x96622584410cd6)) (q (w 0xc2478e87ab1315 0x2f0e20d800b0fce 0x1f4c4e58b231c75 0x1242c8847305b2) (w 0x38ee1ae832e8fa7 0xede1df86f3076d 0x11741db815505b1 0xb664f683b682ab))) (q (q (w 0x27b44e987c502a9 0x5565e088851122 0x259c10880491da9 0x14cc5538bf5130a) (w 0x5560aa89910e12 0x26121dfcae313ad 0x25cc49188bf1c0e 0x22fc08181dc8a67)) (q (w 0x23d465889909dab 0x2c3f387ab1e43 0x106c1848f1d1882 0xaa40aa8ed49e47) (w 0x2a4058849b09f6 0xcd412f833f1956 0x25644918289065e 0x1f6c79188f5126e)))) (q (q (q (w 0x70478b8381001a 0x1f9c1848f1d0f56 0x3104335841b0016 0x55612c844b0882) (w 0x17cc5d08e450f3d 0x25f445d89850252 0x22fc4b98bf5170a 0x3c443e989669177)) (q (w 0x189c4b988bf1176 0x1eac0e0849b0d96 0xcfc278800b0fce 0x38ec054825f0552) (w 0x110478b8bc31932 0x3c74197866b1882 0x106c1d383ed0612 0x55460880d10702))) (q (q (w 0x256422589370512 0x23d412c89230882 0xfac58f400b9882 0x5562f98d2a8153) (w 0x10fa0e0c28714c9 0x1baa12cc4111b36 0x1372197c69109ee 0x19a40e044118c26)) (q (w 0x10fe1f18b1e8383 0x126e1b681210779 0x1e0a313c20517e1 0x1eae11f83430696) (w 0xef23e9c34b1505 0x29144ec47e7816e 0x11cc446871a9177 0x444737488d8b1e)))))) (q (q (q (q (q (w 0x2e16212874c94cb 0xcda5e1c28f182d 0x11cc63243378522 0xc9c2064bf58be6) (w 0xcc26284989933 0x1a262ad85570d12 0x30426cdc3471b39 0x10641d44e3b853a)) (q (w 0xdcc1e983a89c8b 0x3b5613783929cdf 0x3c5e1b983d30755 0x1cfa78ec20717fd) (w 0x40c5fe4f238b9e 0x3ca606887549e4b 0xa84795c52b001d 0x40c7374f2d851a))) (q (q (w 0x18de6f586369e5f 0xe4a15ace250569 0x37ec1de4eff9dfe 0x3cce30187429e63) (w 0x278279ac42d1e5d 0x4a46c949e1848e 0x30e1a980c29e6f 0x209a79cc11d18f1)) (q (w 0x10cc53a4f3b8eca 0x3cfe20e874a9e7b 0x1d227a0c41d0e9d 0x11cc5c44f438826) (w 0x37de2368df69e8b 0x1bcc0748b89071e 0x272c4488a450de2 0x167c5214f47910e)))) (q (q (q (w 0x3a0446f4f498946 0x28fc1c74f4b92ee 0x25ec36f8906947f 0x3d3e244855c9e9b) (w 0x1aee37986bb08bd 0xb6a7a8cec31325 0x25ca3ebc6f30fae 0x169c4c04f53817e)) (q (w 0x25f27aac9951312 0x1bbc13b8b670a4e 0x2ffe1028bfe96cf 0x2f40c88af10265) (w 0x262c7a989668267 0x25b405f897a95e3 0x283c1e74f5392c2 0xe3c4b589630fee))) (q (q (w 0x1bc437980e9017e 0x2f940ae4f5784ee 0x1fdc3fa8b4b0ede 0x3b3a5f2c6f3071e) (w 0x263a767c60d0a5a 0x1b2c5c84f579eae 0x167c4cb4f5984c2 0x3d7606a87649eb7)) (q (w 0x1554068846d1671 0x149c37786f31c22 0x28fc5c94b398b42 0x1adc35a88ea947f) (w 0x1bc42c88ef89ebf 0x16342c889629df3 0x155c5a88d4a9ec3 0xc42ab4d4b8aaa))))) (q (q (q (q (w 0x11b460f4f638aaa 0xa4012855c9ecb 0x2e82014c29105e2 0x1f945684ba181d2) (w 0x19fc236855c95a3 0x24ec38789809ecf 0x232c38788d49ed3 0x7742ee81aa9197)) (q (w 0xe0461945dd83a6 0x3dae208874a8703 0x121e02a84871cd9 0x3d6a4efc9df0715) (w 0x1bb460c4e6d8a4e 0x3db61088cde9833 0x4844a48e9b08a9 0x57a74dc41f024a))) (q (q (w 0x1b2c0938f05165a 0x1c463898b910e22 0x1bcc596cc890715 0x39045414f6f870e) (w 0x216e42d863a9ee3 0x1a842a583c30e11 0x168425286670d22 0x1d1a1e1c7230b6e)) (q (w 0x3dce4e8855d0d0e 0x31be6378c9111c1 0xf0e1e187211ee5 0x20a66378f3d1051) (w 0x24ca1e1c2610786 0xf0a648c9790e1e 0xe341c580d101c2 0xe1c1fb86f319be)))) (q (q (q (w 0xf0e1088453029a 0xe341c580e11051 0x322464b89c29053 0x276c37789851316) (w 0x1c8c54686a30fea 0xe1c3798a8d1052 0x270e2d989849053 0xf0e4c983c31052)) (q (w 0x20a649b870f12f9 0xf0c1ef8dff0b42 0x236c79e890c8787 0x1f5c6e98347192f) (w 0x32244b38f110092 0x25ea7b9c38711ea 0x25827bac9350e1e 0x37427bbc92d0e1e))) (q (q (w 0x1bb437989af13fa 0x3dee5028f049ef3 0x1aea523c0d1148d 0x1bb41088ac31eb2) (w 0x3d660ce85e09587 0x9140074f7d89ba 0x236c3ec810f1eff 0x14ac0688dd302ba)) (q (w 0x2d9c2aa855d0b0a 0x19f439f846d0bc6 0x22741a683451d5a 0x26fc3eb8b4b13b6) (w 0xe2c02487f70fea 0x262c47a8c8912ce 0x1bbc37686f30d6a 0x1c8c35183c3070e))))))))) (q (q (q (q (q (q (q (q (w 0x13625b3cdff151a 0x17dc2f387850d8a 0x57c39e873f0fb2 0x1fd44df8b4b113a) (w 0x1bbc376838b0fee 0x1e1637987a501ca 0x9d400387110ec1 0xaa43c2826104ca)) (q (w 0x1a841a68347068a 0x39433686671586 0x84437987a501aa 0x1cfc0938ee4800f) (w 0x227436986cd02be 0x1e7c388c34d068a 0x373435d89bf1e4e 0x262c6448f111ede))) (q (q (w 0x259c1088049000e 0x1bb447a898512fa 0xe1c1fb83b1094a 0x16cc2db8453029a) (w 0x2d9c2b987210b42 0xf7c41440078786 0x1e5b385a1000e 0x23921e1c5e30ab9)) (q (w 0x23a447783db0e1e 0x255c1ed8f748f0b 0x20a434d8a429587 0x1c8c003895907b6) (w 0x20a41ed895896cf 0x3ab64e887469b9b 0x1c5b385a11b99 0x2d9e2d08dfe800f)))) (q (q (q (w 0x1c35786b515e1 0x15be1e3856e9b9b 0x2b9a5ffc6f317fd 0x37343914ee58866) (w 0x3d162c88f449b9b 0x283c54688f31ebe 0x37344768b710fee 0x1c8c00386f10de6)) (q (w 0x3d7e00389729b9b 0x2b927c0c3c50d41 0x20843bf8ce3040a 0x2bf4191801b08fe) (w 0x283c67e8b890fea 0x1fdc5a58d0d0de2 0xd1c07486f316e2 0x1b2c33684a71ea2))) (q (q (w 0x33843be477f8ae6 0xb4c038833d0496 0x6c4b3804910c6 0x3d441a3831f0646) (w 0x2d2c3368d0d0efe 0x33f43fa8afd0ede 0x1b2c348826101d2 0x283c5c4846d0d1a)) (q (w 0x15cc3798b710fee 0x256433387210de2 0x3c12038c3db0762 0x26fc44e82d38d96) (w 0x1a3403886f316e2 0x1fdc5078b8908da 0x1bc43798f5f16e2 0x199c6e687210ae6))))) (q (q (q (q (w 0xd1c3eb407191ea 0x16f4578477d84de 0x252416887b88eff 0x10cc20f867b121a) (w 0x236c3a3874b0d96 0x1bbc4c589931912 0x304c65e87d5002e 0x30942f183870422)) (q (w 0x33f43fa89db15fa 0x15cc68686f1141e 0x1bcc5b887f71696 0x3734038898501d2) (w 0x3734003877f1ebe 0x1dfc299401780e2 0x1c00b814d070e 0xf6c4ac8dcd00e2))) (q (q (w 0x2fc4b1401791ea 0x94c15f40719306 0x264c230874a857f 0x5341c3801707ee) (w 0x1bcc0748c250bc6 0x37343788f5f0ae6 0x16ac2de8c908eff 0x1b2c782877e8faf)) (q (w 0x22745c4846d0d1a 0x2dc43fb89bf141e 0x1bc437986671ebe 0x1dfe6e687210ae6) (w 0xabc1da82ad1985 0x1243548d4905ae 0x2d2c3b7896f12be 0x1fdc3fa8aad122a)))) (q (q (q (w 0x1c3c13b8a1512da 0x15cc003892f12e2 0x1dfc00b8dcd0e42 0x3da45a988ca876b) (w 0x2b9621588da9197 0x24547ab8b538e96 0x1c8431e8cbd1196 0x5341c3801707ee)) (q (w 0x1bc461285e30efe 0x1bcc5b887f7141e 0xed40748dcd0ae6 0x3ddc05f8ac29197) (w 0x2b0c55680709587 0x114c6e687210fae 0x5341c3801707ee 0x232a038c3b50efe))) (q (q (w 0x1fdc507807117e6 0x1bcc1da80e916e2 0x1c66e685730de2 0x17cc47c8ce90e95) (w 0x3a461288f10bc6 0x1c43c288ed155a 0x1c8400b83f708a6 0x1bc43798dcd0ae6)) (q (w 0x5e003814d070e 0x10cc038cd9f1ed5 0x1b0448a8828876b 0x1e162e38dfe8eff) (w 0x1b743848d7d09b9 0x1f9429789931197 0x2b0e33386910d1a 0x25241a1834b1cc1)))))) (q (q (q (q (q (w 0x494090841f08aa 0x1bcc49688d11206 0x242c74d88d89923 0x32447a28045126a) (w 0x2014378874b19d6 0x204c3fb8a0f0fde 0x32463798b71137e 0x32444c78f4512d5)) (q (w 0x2e841088c131586 0x11b43ea8cfd1696 0x178c3bf87851712 0x32f4074858d184a) (w 0x2dc437887f7141e 0xf7c31e86f31ebe 0x2b0e0a68007002e 0x13743f2852d1eb1))) (q (q (w 0x255c33386dd0d22 0x233c4a787471e8a 0x2e242368ac312ba 0x30942f1877f0f0a) (w 0x283c65e80e90b1a 0x3d7c5b886f10fee 0xf7c31e83f10de6 0x1adc0a68007002e)) (q (w 0x1f5c3914007802e 0xb7c348477f8d82 0x3d147ba86671af6 0x1e1637884a51eee) (w 0x1a443f2852f1195 0x1d1c7a289830cce 0x157c5568f5512c6 0x2e242f1846d0f0a)))) (q (q (q (w 0x1bc43918573184a 0x1fdc50780e90e26 0x1dfc3798f5f16e2 0x1adc00b83df000e) (w 0xb4c3464007802e 0x258c7a289830cce 0x2e242368785155a 0x26fc44e87230ae6)) (q (w 0x283c00383cf0efe 0x3a43798b710fee 0x5c1ef8f5f0de2 0x1a42003c0170d6e) (w 0x3df200bc6670526 0x2d2c38842d3891e 0x1fdc4df88411e4e 0x3dcc1c580491326))) (q (q (w 0x25f4644898b12ce 0x1bb437985a111ea 0x8442b986a3070e 0x1c9435b8a710d6a) (w 0x23d21e7c0070e4e 0x1ad41e7871195e2 0x1c39286b714e2 0x25bc30f88d2879f)) (q (w 0x26146c48af08eff 0x1c941e78a710d6a 0x1c9435b88f5000e 0x111441443cf800e) (w 0x1c9c1e785a112b2 0x29c435a8711000e 0x1e00387250d6e 0x314a1e7c6f31e39))))) (q (q (q (q (w 0x2612388c0e90be6 0x111449947859b12 0x1cb635a872c8faf 0x2b0e4c58f4512cd) (w 0x1bcc13b86a70f4d 0x324629484dc8f4f 0x25f2661c0071321 0x338e6618ce18e16)) (q (w 0x33a629389d11eb5 0x259a6e6cf4919c5 0x125460f4e9b8d56 0x344070800f11b6) (w 0x24dc72f837d06fe 0x1c7c448877312ce 0x21e438680071d36 0x25f42938709029a))) (q (q (w 0x307e3338cc30e16 0x29146068ea5119d 0x3c24a807d1122 0xdec1be837f127a) (w 0x24ac4a785270e12 0x1c2c0038c1f12a6 0x53466188790e1a 0x3a9446b4c1f8cce)) (q (w 0xdfc007849517fe 0x124293870906fa 0x25544b1893312f2 0x1c2c0038667183e) (w 0x53466188790e1a 0x236c7b2867c91af 0x344070898b1912 0x1dcc59189671cbe)))) (q (q (q (w 0x32c438f8891110e 0x21e400383870dde 0x235c6618959029a 0x2b4a46bc9851b9a) (w 0x235c47a4bff8866 0x98436588c891af 0x1ac43338aa50f62 0x3d42464c6ed0de6)) (q (w 0x98446486bb068e 0x1ac43338aa50f62 0xdec38446bb8cda 0xa7c7a88692983f) (w 0x2f2c0078911092a 0x24ec4b5837d06fe 0x43c2ad4bcb8cda 0xdf41bf800f092a))) (q (q (w 0x1f2468c92d11a2 0x23443844dcd93d6 0x1c346e6896b1c66 0x234629382110b32) (w 0x36741c582cd0e3d 0x22744e98a4514c2 0x1bb4379873f1146 0x2f2c38442cd8b32)) (q (w 0x149c46885e3059a 0x1c34385866712fa 0xb362cc82110d76 0x133c2658f0d1d71) (w 0x1224358859f0946 0xb344ac46bb8a4e 0x354467c87ec859b 0x20144e98a4503be))))))) (q (q (q (q (q (q (w 0x221444880e501aa 0x2514355807d170e 0x232460f887912c6 0x24cc4bc86670a4e) (w 0x1bcc166898912aa 0x1c2c46b814d0dda 0x1572166ccc30e1a 0x29147b747ed8916)) (q (w 0x2346658871f1122 0x2afc03e48d78b32 0x330c46b898492ab 0xb3647a82cd11af) (w 0x5425e5c99f11b9 0x1fdc5a58ba10de6 0x5463798b711826 0x117a6e6c2cf0e3d))) (q (q (w 0x2e1c3ae82d185a2 0x8442cc80e91826 0x330c16686f312e6 0x112c6b688e69d4b) (w 0x84475288ed11ca 0x2564661870d059a 0xaf453f42cd930a 0x3040e381149d4b)) (q (w 0x15ac7b1874b0cae 0x149c2ce861714e6 0x71e6708973022b 0x71a539c5b11055) (w 0xb344c9814d070e 0x29cc4b941c79986 0x3c9c1c54a7392fa 0x29ce3858a729d73)))) (q (q (q (w 0x167403e8f79110d 0x25f44b989670a4e 0xb340e38a730e16 0xf2c43b41c79986) (w 0x169425389371ace 0x144c01b84cc9e1b 0xf24236808b17ca 0x128c43b844f0ed2)) (q (w 0x24dc658898b1912 0x330c0e380e90e1a 0x534003838707fa 0x338478682cd0b4a) (w 0xb34661870d0e16 0x178c76187468793 0x259c0248c530efa 0x19b40748e9b1326))) (q (q (w 0x71c29a83c915e2 0xb443d243c99986 0x347474d42d18de6 0x2e1c2f182d103ee) (w 0x3a41e48c4b0eba 0x1c2c16686f3038e 0x29ca0e3c9591986 0xb3466181c70b26)) (q (w 0x330c0e3859b12ce 0x1b8434a41c791ea 0x178c60e42cd891e 0xf264da867c85a3) (w 0x12540878f4b0ab5 0x1c241bf837d001e 0x24ec4c086670a4e 0x1c3438581ad16d6))))) (q (q (q (q (w 0x149c3078f5a8efb 0x1ac43d8897d19b2 0x1d1a539c70b0cce 0x312e3108be58dba) (w 0x259c46d8049079d 0x71c3eb859914e6 0x1df44c98cc30e1a 0x1e9a1e7ccc3038e)) (q (w 0x1c2c46a897b01c2 0x71c5b58f490b32 0x259c6448a3e8efb 0x236c07083870de6) (w 0x26140e38b6b0efa 0xf3e1e789931986 0x1cfa3bec5e31679 0x125408789fd05a2))) (q (q (w 0xdf4592800f110e 0x259c74d893706fe 0x23244be85270e12 0x1c0a686ed0cce) (w 0xf3c661870d0e16 0x27f43be8c1c85a3 0x3c4438495021e 0xdfc1be89450e3e)) (q (w 0x1c2460f88791d36 0x24cc33385270d76 0x1c0a682d112f2 0xf3c661870d0e16) (w 0x261471988da85a3 0xb461e78cc305a2 0x1bcc7888c891c79 0x33847a48599070e)))) (q (q (q (w 0xb464c28cc305a2 0xb440e3870d1a51 0x1a9c4b242d19986 0x10ac03843cf8d56) (w 0x1c4235dc1c71326 0x330c16886bb0b26 0x37341c746bb930a 0x2114522877317f6)) (q (w 0x3d1c46d8207197a 0x1bc437986670d62 0x330c168859301d2 0x3a6c5c3438f8d76) (w 0xe3c2c980e90de6 0x71c3eb8cc305a2 0xb4646b8cc30e1a 0x32321c7c42b0f51))) (q (q (w 0x186c5f246bb888a 0x1df606681a68e23 0x182c2968d390bc2 0x111c220866709ba) (w 0x39ac1c787110d76 0x21b21c7ccc30e1a 0x20623d3c0070e1e 0x25a42d287d78946)) (q (w 0x4544ba8445017e 0x26544c687a712fe 0xe3c003814d070e 0x144c2d2865a90db) (w 0x2fc50f808b125a 0x11142238935125e 0x5341c386bb022a 0x21b43868e6b0e1a)))))) (q (q (q (q (q (w 0xe3e16881c7071e 0x287c32b8d47140d 0x1e9c4bf86bb8b3a 0x17823d3c00712ea) (w 0x196428884dd0a5a 0x15cc3eb896890db 0x21b42f18c251df2 0x20145078405030a)) (q (w 0x28344bf87ef0fee 0x24e44a48a1f0e1e 0x1bcc222844116fa 0x3a40a686f10dda) (w 0x71c16880070f4e 0x323435d892e8f4f 0x1f5e38686bb888a 0x14d42208a1f0009))) (q (q (w 0x71c168814d0fae 0xf435d47d78f4e 0xb441c784530fae 0xb463d3870d038e) (w 0xb4447b8d3d038d 0x14bc3844007800e 0xb46309874a838f 0x76c0f680a10481)) (q (w 0x20c384438f83ae 0x1aee35986671542 0x259a3d3cf6d0719 0x1c7a3ebc98b0d4a) (w 0x1aea436c7d713d6 0x21b400388c98a4e 0x21e44c28f490422 0x5346618ce31e92)))) (q (q (q (w 0x274c693898490db 0x21b449b48d79122 0x21b64ac8cc30e1a 0x259615d8e7b0105) (w 0x330c386806f10d9 0x4ce0f2813290db 0x2562436c86d12e5 0x11144c2886d02a2)) (q (w 0x546661870d126e 0x1962436c0fd1d4d 0x10cc4d586e909e2 0xe1c08a897c940f) (w 0x4563858151029a 0x1ae42518ccd0d41 0x1f5c38f4a1f8b4a 0x1f9404181c6947f))) (q (q (w 0x1acc33386910532 0x54415d8a1f147e 0x11b44d78887000e 0x2dc43fb8a0f1712) (w 0x25cc37885930de6 0x456661811519c2 0x237a51fc48309b9 0x167406880e114f2)) (q (w 0x372c46f4a738a4e 0x2d2c0ad81f7040a 0x166c539838d0fee 0x15ac08e86f312d6) (w 0x29ce0a8859d0a4e 0x23243eb8b0f12cd 0x149c5398f79110e 0x544670859d1e92))))) (q (q (q (q (w 0x330c08a8959000e 0x2e1c07489729193 0x164c4184a738de6 0x2d43d789489063) (w 0x1a540fe87e50896 0x11b425886cb17f6 0x283c44e8b891e0a 0x17f42f588051696)) (q (w 0x2e1c3f787f7137e 0x3a45b88c53039e 0x1bcc359897312ce 0x20c400386f10dda) (w 0x12c43eb8a728963 0x338450f88311326 0x256400382bb02a2 0x1e08a8cc31192))) (q (q (w 0x1bc0038c671985 0x6e2003ccc30e1a 0x25ac13b84730d52 0x1bbc3798977131e) (w 0x1bbc35489e2822b 0x32ac01782ec82a3 0x12c60288e5702fe 0x5e23c8c6b30f21)) (q (w 0xf344b28dbb1956 0x20c602883dd0576 0x1c39283e1117d 0xe2c6fb85409193) (w 0x228c44e8a450072 0x22fa4f1c5f30e7e 0x278c4b54a1f800e 0x1bb4379896312be)))) (q (q (q (w 0x45447c495f8de2 0x25cc6ec8966822b 0x261408a88f51316 0x278e1138182822b) (w 0x398a539c0590115 0x1644f14a798402 0x3b441da88d893c7 0x9dc637897b12e2)) (q (w 0x262c0a8896691b3 0xe2c3fa89db12e6 0x236637988d902a3 0x6e637786f30371) (w 0x23140dc83b518dd 0x11cc47986f31da2 0x23bc47988eb11da 0x11cc0dc48d991b2))) (q (q (w 0x25bc4b18b8984ee 0x27ec46c88f11306 0x1ad435786a3143e 0x27ec08a48d99192) (w 0x1ad435788d9143e 0x37436d41159192 0x1bcc1c6838b003a 0x23261f08b948db7)) (q (w 0x3c5208ac115143e 0x23662ab855d0a52 0x5425cac6b51b19 0x23d41c38c890de6) (w 0xf84538872d13f6 0x26447648115143e 0x137430d862c822b 0x5462b5852d0446)))))))) (q (q (q (q (q (q (q (w 0x77c3c1834d08ad 0x1cb637686f319f2 0x2f9635a85af0e45 0x178c2f98e5912e5) (w 0x2fee60c873f11b6 0x45450f8be51051 0x307e3768e5497cb 0x3462629c4111189)) (q (w 0x31be46d890d0c26 0x330e391852d1db5 0x2ce2671cd9f09b9 0x6e42398973139e) (w 0x330c5818c891316 0xe1c3918b350d46 0x273e50f88290b5e 0x2fea59cc6111e29))) (q (q (w 0x2cb25fdc89d0dda 0xe1c3798bfb137e 0x2cd44c98a1f1052 0x273e50f8829139e) (w 0x27e42ac81671851 0x11b423989730a4e 0x32244c589850372 0x16bc1c389671e22)) (q (w 0x287c4148b35139e 0x59e5f2811511ea 0x22e2395c3f50e55 0x1c92414c8af0e1e) (w 0x1adc003882907ea 0x20a43958a1e9053 0x4560b386b7022a 0x34c20b3c5a30f69)))) (q (q (q (w 0x4544c8472b8202 0x88c6c8862c822b 0x28e05181d48c5b 0xcca3dac2331455) (w 0xa7c3494333861e 0x21ac39e4829892a 0x273e017800e90d7 0x269a2eec0750bb9)) (q (w 0x4fc52a49a7892a 0x2cb604183cc9457 0x2cb25f2c6ab1649 0x2cb61ee82bb1062) (w 0x1e0a5fdc5f31679 0x1bcc0ef8cf90db6 0x112c4584c298dda 0x1c344578a4513b2))) (q (q (w 0x452661c007022a 0x28ac49b4d1d99c2 0x287c08a870d1a53 0x5ea698cd1d12e6) (w 0x136080804d044e 0x3364007848d1d99 0x1ac4580852d057a 0x2b4a69ec83f0f26)) (q (w 0x243423684331d82 0x9847a8869311b6 0x29144e5838b1446 0x2e1c448888701de) (w 0x162c69e8e9b0e3e 0x19b408a86f10de6 0x34f64c287390cce 0x45435186ab12bd))))) (q (q (q (q (w 0x27f460f899292bf 0x257c60fc71f110e 0x4542c585350cce 0x287c4c28e151a7a) (w 0x1c3449b8d311a3a 0x9dc4b8495f822a 0x2244522838b14aa 0x38541e78967164a)) (q (w 0x2c9609f81150de6 0x4fc5928a5512dd 0x287c08a870d126e 0x234252acd1d12be) (w 0x4542c581150582 0x234652a895f130a 0x234450f862d1a39 0x163c39f896a8c5b))) (q (q (w 0x29841c6871f0a7a 0x204440989af13fa 0x257e08a86ed0de6 0x22444028a451851) (w 0x259c2c7871f110a 0x2344b9895f1292 0x385474d844b16aa 0x257e68e81151456)) (q (w 0x18b44af8c670229 0x2940ea462d943e 0x2e1c32a88cf01a2 0x5444ae803d039e) (w 0x112c5aa858f0356 0x25443558223089e 0x21dc293852d129e 0x24ac63a813f0ad6)))) (q (q (q (w 0x287c468862d12a6 0x1c3438586ed0de6 0x1aac5c44151822a 0x2ffc46d4223822a) (w 0x24342a080ef0bc6 0x3d44349846d12e6 0x272c1c58a2304c2 0x1c7c4488887148a)) (q (w 0x168c2d68e9b170e 0x45437886f3143e 0x1ce468e81510ae6 0x1c7a316c6670cda) (w 0x1fc43538cc31122 0x4541608007117a 0x251a32ac1510ae6 0x25c436d872d0896))) (q (q (w 0x274c522838b04ee 0x1c7c4428891100a 0x19542d185ad079e 0x5442b981150de6) (w 0x24ba396c62d1a3a 0x16b449a892d0446 0x18b432a872d0b46 0x34740a881150e1a)) (q (w 0x307c74d81148447 0x168c2d68973022a 0x15cc1118a1f1a3a 0x1e54286462d82a2) (w 0x13a429f84a10966 0x1cf439f88231072 0x29144fe878d0db6 0x2e1c4488887111e)))))) (q (q (q (q (q (w 0x26244b186ab00fa 0x168c2d689730c5a 0x1c2c37686f3143e 0x34740a88573022a) (w 0x22fa03ec9590446 0x54468e807d0b52 0x1c3449b8445000e 0xc43484007822a)) (q (w 0x5465f1871e80fb 0x115c22c8a790715 0x37440289d3148a 0x2e1c442889101e2) (w 0x45437686f30e3e 0x12ce2d68e148447 0x88a003c00711e9 0x20a111c1150b16))) (q (q (w 0x143638282bb0f22 0x4fc2d18db1001d 0x32b413e89088c5b 0x260c2398b550372) (w 0xaec4b78963001e 0x25cc11189488373 0x25641ee844b0372 0x20fc286862d0fae)) (q (w 0x2ea41e6870706fa 0x4fc00383dd0576 0x111450f81151a3a 0x6e608a870d126e) (w 0x4fc1ee85a90c9d 0x1c15d8d1d143e 0x45438689370372 0x3fc089800e800f)))) (q (q (q (w 0x6e60068ea4822b 0x88e1d582951cfd 0x3352316c2271655 0x4dc38e464f868e) (w 0x41c007437b86f6 0x2e6236dc0f70cab 0x11cc59189cb18d2 0x1cb64f4871e8e3b)) (q (w 0x2b4a3c8ceff0715 0x9d43c84795883a 0x7ec104876084eb 0x17d407788988f23) (w 0x20fe1a3845e8fe3 0x20d40fd82090f15 0x22662f78e0f107e 0x1c5245ec0330ab5))) (q (q (w 0xa343cd48d18d4e 0x66c645808a8f37 0x257e1a38bb6926b 0x2f7a10dc21b03a5) (w 0x115a4b8c9af1396 0x317c38c49838eba 0x89c0bc4a1f8f66 0x4044d18a2b80ae)) (q (w 0x41c1d549a380a2 0x25c1a1821494ab 0x1cfa53cc45908ae 0x274446947cd8f9a) (w 0x2c96245803495a7 0x2762325c09b0c95 0x29c5954b8784ee 0x4fc5c4c17f02fa))))) (q (q (q (q (w 0x2f7e2fd8f02976f 0x9d613a83671c41 0x97a0cbc1970435 0x1bd44ef421b85f2) (w 0x42400749df8df2 0x122435f84ce97c7 0x1acc3f28b4e983f 0x3dc09b817e9853)) (q (w 0x15fc2ba897498bf 0xeac75f8d8098cf 0x3cac73f4c698216 0xeac14282971917) (w 0x32b602e80510216 0xf746568c5f18d1 0xa7c3954c5f86e6 0xe4a656c48d0e57))) (q (q (w 0x175c1794cc384fa 0xf8439345d7910e 0x39fc019855899ab 0x34c63cd83ac9a3b) (w 0x37ea69ec47b0cf9 0x36061dc83bb0256 0x32660cd8c9903a5 0x1a82325c0970c95)) (q (w 0x3cec24f42bf857e 0x36461ba8e449b1b 0x38b2016c02d0931 0x3bc4eb4db18dea) (w 0x1ac43338b5c9b77 0x14e0298cac9b97 0xeea656c29b0759 0x9e469e4dcd988e)))) (q (q (q (w 0x37de1a5845c9a7b 0xcc270ac3bf08b1 0x12943df43318512 0x2a4635a8a909c43) (w 0x27ca716c3751ce5 0xfb439349f38706 0x33be0838cee9c8b 0x1c5a0d4c1f30351)) (q (w 0x6a42064e558d4e 0x3e607c8be28353 0x1ec19381a50c51 0xe2a193c1d303ae) (w 0xbc2314c87304d2 0x380c1d74be38522 0x2dda36dcb1f0db6 0x354c6d94b7781e2))) (q (q (w 0xeac14b82229aa7 0x88e0858c690a56 0xeaa634c5291b5d 0x2c626d7c37901ee) (w 0x208c24f4b198506 0x25c19d89e09c07 0x278622b84591666 0x2b1a701ce030ffd)) (q (w 0x10c453a4e578212 0x2a9479685589cb3 0xa841d74e638912 0x2dc4f04e73820e) (w 0x1caa4f0c01d104a 0x115a395c051092a 0x39ee6b88e0f0fa6 0x3a9651086d51d61))))))) (q (q (q (q (q (q (w 0x399a3d5c7ab08ad 0x35c43d54e678206 0x166464988b68f57 0x3a9e371874e9927) (w 0x181a1a7c7eb069d 0x642303ccfd0ba6 0x5823f5c51f0a42 0x9bc26c4eb1807e)) (q (w 0x383c3e94ec184ee 0xdcc1ea83a88fa7 0x3be658f8cb29db7 0xea2009c0130ed9) (w 0x2faa3b6c37307a2 0xa546a14eff9396 0x2a41f58c2f0752 0x30be0058cb28153))) (q (q (w 0x572684cd0917d5 0xb6a65fc7ff197e 0xc72782c0490d56 0x39c7584f0d8d4e) (w 0x105414e83a69d63 0x3c9e20b8e709e3b 0x3cee49d83d111f1 0x33c03d853109b9)) (q (w 0xe3e0cd838f1d2e 0x1e0a1c4c28d0711 0x15e42a14f45841a 0x26a447b4f478a3a) (w 0x3d2e2f5873e9e93 0x399a7aac58f0e29 0x8246fb4e67851e 0x37de02b81828413)))) (q (q (q (w 0x33e0a08195019d 0x3a0a0cedf1219 0x27fc51841958016 0x229458a89ce9eaf) (w 0xdd420b83a70752 0x75c03a8b2a939f 0x3c0cd8a4d1d2e 0x29366598c110536)) (q (w 0x3a7adc02110e5 0x7740eb80790336 0x92c1594f5f8016 0x105c0058a4c9ecb) (w 0x22746a88f70949b 0x322455a89bf1026 0x3da649188f51316 0x13aa64cc3831931))) (q (q (w 0x78c10a44eb83fa 0x3c6678c8e9683c7 0x2b2a7b5c29b1821 0x169c5464f6d8c3e) (w 0xc443744f6f9c42 0x3dd62bb8b9a9ee7 0x3d127bbc36116e1 0x362c5cd4f4583fa)) (q (w 0x362e2c8820501c6 0x15dc4eb8a391735 0x28c651888da9473 0x1c62526ca4d1219) (w 0x1bdc6844b9b8b26 0x399e1f48e669a13 0x1ffa7bcc20d1435 0x38c0ad4f7d823a))))) (q (q (q (q (w 0x1ddc1dd4f83840a 0x3e161028c048eef 0x3747c3c3670719 0x3e2e37d85469f13) (w 0x1f5a7c6c05705d9 0x30e61ee86a31872 0x3c4a016c4f90059 0xf9479244f986ee)) (q (w 0x2f0e2108bc29e27 0x3d4221fc425087d 0x18f46494f258cda 0x2cce0038b329927) (w 0x38aa412c0071049 0x19a40ec4e2b800e 0x3a8e1198ea283b3 0x210a00bc6b3002d))) (q (q (w 0xfa475f48438b3e 0xcc620a83309d7f 0xdea6d6c5b91b59 0xdfc067437b81fa) (w 0x364e0038d92819f 0x22020ddc0070375 0x1ae42434881800e 0x3cde3878f36890f)) (q (w 0x314a3dbc5ad0f6d 0xdf40dc4c5389f6 0x3d461f486da8373 0x2b5a793c3eb1e4d) (w 0xb040024ad7800e 0x2a1e0038a86800b 0x2fd2590c2991641 0x1acc5964bf58b12)))) (q (q (q (w 0x24d620d8934965b 0x4a111c3e90445 0x106c7af4013811e 0x30860038c209ebf) (w 0x3e12161c0070585 0x1c3c3804f8f800e 0x392e2c58e4a8e03 0x3602503c61f140d)) (q (w 0xdd478e4d818e1e 0x1ede35c87b69e3b 0xc623f8c5750fe1 0x1a9444643198e66) (w 0x1c762c4871c911b 0x1f4a64cc41b1931 0x25c0f147d38686 0x6a20f1c45908ae))) (q (q (w 0x26a41d74f918612 0x1f603e8a329f27 0x3042542ca851f05 0xf440f84f95851e) (w 0x3e5e369867883e3 0x3e6608382a10755 0x39fa7cdc4e90f5d 0xe3a7cec05d00a2)) (q (w 0x2d4426e438f9d02 0x3c0ec84dc9f3f 0x14a478a855d0212 0x3e86019800e83b3) (w 0x3e8e24a81090ab9 0x34b27d2c1090fd9 0x1afc72bc11b1cae 0x1b542704fa78912)))))) (q (q (q (q (w 0xe9c1bb8cb289c3 0x1b4c6784fa9875e 0x25e2678c6a908e2 0x15927d5c5970b0a) (w 0x10b405445658246 0xdd420b89b28153 0x3d8c07e800e9f5b 0x299e7b18a669f5f)) (q (w 0x155a7d8c10f03b9 0x38470a4faf9f5e 0x3844404fb3840a 0x3eac2c089609f6b) (w 0x28a24b1cfab12c6 0x197c76b4fab882e 0x17ac28f803a9daf 0x1b6436888348077))) (q (q (w 0x10261b984089f6f 0x3eaa7dcc5e71f6d 0xe0c0074fab86ea 0x3845e74fbb8e12) (w 0x219e4338a48979f 0xda45ea4fbd868e 0x1aa46728b869f7f 0x10c47384ce584ee)) (q (w 0xe047dd4e7187d6 0x75c0cd89a89f77 0x3ef27e0c1111f56 0x2b8c41f4fbd8092) (w 0x1c0c3358a6695c7 0x9c0128d2c9f87 0x133c26580ab00be 0xa2448640258912)))) (q (w 0x1552144c00f00bf 0x19a408a44cb947e 0x34b614783fa899f 0x388e13b8e230cf9) (w 0x272c2a2cc4d0a89 0x163c2398717110e 0xc4d8d4a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12645524643845),(2,66498742336049359281397801),(3,974901),(5,102815948365981),(9,2804112281281264459785),(10,11400650838089163898900),(11,125907236135081),(17,124259512262803),(18,574473397201542202150809305240),(20,4706063786954326470570747131904133),(22,125357748953229),(28,3449173),(29,4612235507615612444692),(30,8154023897059201384501),(38,7969700589106730508421),(41,8449514104402369257605),(47,99516876611628),(48,574464631308560197744541761668),(53,17946403570428333224464582416668008473),(55,1581110),(56,16980082845),(62,70126147164364328548991125),(63,4612235510913945837593),(65,12282388612),(66,209465086230616),(67,222654191878160),(78,129660245848911147956273160),(81,66497450946868960168149137),(84,9187293795359009251476),(95,3726625148993387438105),(97,3914933431841384533235083862605877),(100,117658147291287),(103,7748456757111532191891),(121,25388696716618210033680388),(124,117108861247637),(125,828761848245624979),(138,117110136389781),(140,1531968),(141,8560320698775009566884),(143,4612235524110300225621),(151,4464508418342739378208),(153,3320801272524366372887),(157,6899906537418279641241),(160,99516876472364),(162,819743653069250706),(168,4612235524109360660568),(170,37782916796572980434305056),(179,1139528917520195737),(183,109961968525449),(195,84628386437704854328713224),(199,196266382737444),(201,136903493492920),(202,842268248611373188),(203,56826413320329801267052684),(204,990912328638914717),(208,959369535638675603),(210,8154447272264659714180),(212,65893393987040003075834002),(219,3514653),(220,963871487609299096),(221,25691703047370651400871958),(224,1121526064956645539),(227,124259243802771),(230,164384102629452),(231,4612235504314728464413),(232,1013428676904353937),(236,567043036882735793081651765394),(239,96725650673923516201844767),(241,96717607771910188025741336),(248,824258249557876886),(255,12214247475),(260,1441187617906597905),(266,29015916919841163728584720),(267,126035018231859363464044579),(269,8338730053320861573163),(270,12953329821),(273,65289853472984818926297241),(286,1008911880453062808),(287,216061149134924),(289,1237136),(296,124825206662251983023669283),(298,124258908168355),(300,869297544769118365),(301,8560158544446727987336),(305,89464347821974261319671843),(312,4612235524110300315736),(314,1788098380413870109),(324,815242252062326828),(341,206721139023960),(344,1693419988264427605),(346,1992455546986249306128),(351,8560307172580884021413),(353,1950094376470749225),(354,421996660355358394052522362193109764456468),(358,8560320691627646886052),(360,139102919295133),(361,69219120699712135027204243),(362,89464347790447414392070149),(364,227052842434582),(369,51511966255614090670908775577913057330),(384,12986944727638819987479),(385,119686976898087566174306320),(389,6936818042713188614298),(394,2398342471100536168473),(396,13909408013969573388314),(398,13134563722822712401961),(403,2810198823243975121044387654569303705350471812),(407,76171071437373599133302948),(408,8707705475438841536675),(409,71333560170801135424389260),(411,71333560125763489614766213),(423,1807988108998335512592),(424,2361403943108284235792),(440,1062949029472403528),(445,7859155249146438557843),(448,14094393507),(452,1062977070777671843),(455,304928395351236802528041623586290516787347),(466,11363649243207575085076),(473,37782916796574630708224025),(474,16979959965),(475,170427993604118),(479,176475307679764),(481,972894630654935133),(484,13909313461470162878500),(487,1026930674324283433),(515,309521886043754414385807261716),(516,8449568153097066619037),(517,4612231018859996028987),(520,139103053643933),(543,1139516820744904867),(545,12953510032),(548,12550856848),(557,139102986346653),(578,129757741686985),(579,7969961826475843068037),(587,76473118411316372855619747),(589,11437512780695071825939),(597,869295895300382880),(599,36573585112554985096347657),(600,65288783422208707308732549),(601,118210990366873),(608,119311374540937),(613,8117549295912521187529),(615,1031449123533267093),(620,4021867644610805334060),(624,309521885785522502704942096409),(629,1783461189653897241),(636,959366238043398301),(640,8707854114569657548940),(643,106389051208817216156344337),(645,66497856869815823421825164),(646,1031425482019987625),(658,3911101602428839280644),(665,1008922876844376189),(667,37783433323428041223381033),(674,102763159175672818578137108),(690,846786653429897554816791683091),(695,972895730301083831),(747,8437938008136792852718887415758936),(748,7221379648655332684584615657373716),(750,3813553571473073569255707299168401),(759,208915598630941),(764,1121522214787023001),(767,9187509989583680209028),(770,32040076413534074370097180),(771,473729549459023703516738106775474431811604),(787,26296534919090384597655577),(788,14648101932350692417540),(790,10805813401),(792,1044956624082100425),(793,7140254967139149950700523096711237),(794,97318390276254),(795,294108571749779158203435840828541299994743827926818832),(801,207261498900500),(804,12986944727088527310875),(805,12986944728738331762705),(807,2398315445104255696916),(808,1499200),(810,815240603264786578),(823,1121496924677316765),(836,70428046519326764671738004),(861,1031441426750562473),(868,12544200349122673451028),(877,846777897163497625),(882,76170185836009530773053573),(896,36875853451942888150024217),(904,139103590686925),(910,1032473428561996332260836057124),(916,136903627710648),(917,69218862265128575325905029),(918,176479737282648),(936,14020088513050138288157),(937,30224768984008544149979140),(938,1121496924677243028),(939,216056316706820),(940,206716306915411),(941,218255339962372),(942,1445722006745423892),(943,220459195646028),(944,217706389553168),(945,1387141124380196884),(946,224852409729028),(947,777511577077821967731574161436),(948,299612925305010673274476331028),(949,93394131737694472273362980),(950,846777347407683732),(951,3481897),(952,4538367472023697268772),(953,3547417),(954,1860034478551220249),(955,14500537022695069630468),(956,3252489),(957,584377824689863854081204355237),(958,837767947586076827),(959,9335047913369357680668),(960,126034132481866612198375459),(961,215507366297616),(962,136903493353568),(963,220455168622608),(964,12544177830023884120084),(965,224853215133712),(966,3514697),(967,3468379745757912514585),(968,1783461189653897245),(969,972895730502394003),(970,1139536614571597997),(972,990912329042010260),(973,125906229436562),(976,3449113),(977,16624242828369326241873924),(978,26598323611591230288461832),(979,3578961113415845879828),(980,139103321948317),(981,96717976715812607380430893),(983,52174673558427725714591216836771282962),(984,8707908163813708046537),(985,12618117933655130808342),(986,12953329817),(987,968384433957970073),(988,408356786708674301568382375699105685045252),(989,102764192359980730937942098),(991,75264081834669510554468520),(992,3416379),(993,3547437),(994,3547433),(997,3252519),(998,37783433413511579918106712),(1000,17946687563785328159506962974660304904),(1001,940872212109508208661860032542),(1002,12544222869320035377172),(1003,125357748330601),(1004,26295833830209098598187012),(1005,1532048),(1006,17614096474918247351157474233877225490),(1008,3350827),(1009,8449437547608159887508),(1010,125905424130194),(1011,93696104699460626340290579),(1012,324298208920715280),(1013,10404346509172259651611),(1014,8117540287063193190533),(1016,12544222867120810532893),(1017,207266331328604),(1020,13909259411126936313876),(1021,125352715067437),(1023,103367511405016791560798230),(1025,3547447),(1026,3383611),(1027,3252585),(1029,3547451),(1030,12617996332616766644249),(1035,176479737397336),(1036,972895730301059224),(1037,25390246441303525124358148),(1038,20771398479256599329133785817098108932),(1039,3252549),(1042,170427993726998),(1044,8707894651364685750405),(1045,118761685950665),(1046,208915598639155),(1047,217710416576588),(1048,8560113501852042182789),(1049,990909029164671124),(1050,224307486343244),(1051,3911115112128210075664),(1054,963853891261898837),(1055,1441187617906696224),(1056,31434469602905265302405128),(1057,968391031363395737),(1059,3383639),(1061,1783634368037486621),(1063,37480611550193828399513628),(1066,846777897163530403),(1068,7859155233203050152083),(1069,1837520880809984030),(1071,13023797650400015990792),(1072,3514721),(1073,84627943648315082530856985),(1075,250085953230147709618180325384),(1076,3449189),(1077,37783433354957087979618340),(1078,117108861280405),(1080,1067470223769706644),(1081,218256615301124),(1082,15975173134247400906777),(1083,118761685852310),(1084,1008916277895307353),(1085,15237560108916392214578),(1086,963880281621602393),(1087,136904567349449),(1088,30240126713876),(1089,1008923974476701785),(1092,13872496543862459400265),(1093,1139511872942612643),(1094,36574359961388218787110948),(1097,192967377928208),(1098,71333523232275341860118673),(1100,7708107968794513465291524056358941),(1101,94912114086816707875545129),(1103,4381527900319562712592897033412706),(1106,846777897163399315),(1117,238048227270692),(1118,8117526774612627718277),(1123,2535603290470878943056946906439748),(1124,136903627563161),(1125,76473302878764807875084435),(1126,250093207596888775321025060889),(1128,13872496543862459400233),(1131,207272974753817),(1132,1031445275444158612),(1162,136904768676041),(1178,56523665361096229757550739),(1183,136904768495799),(1184,1391660117304688665),(1189,1391660117573165081),(1194,36573252999091418627907620),(1199,299612925157436709688140177437),(1201,1008923977697665049),(1202,8560118013149995991209),(1208,15384998937023700443156),(1217,4464508418342605160468),(1227,8449599696438547857609),(1228,963853891261964377),(1229,106389051204313617468227613),(1230,103374594995274042564861983),(1231,16980353181),(1232,8560248627436069265541),(1233,6789163013784072274053),(1234,11544125605),(1235,8449581680390569140357),(1236,99517145063570),(1237,15100813469),(1238,71333523232275341390340236),(1239,3416373),(1240,3088693),(1241,7859159753297432559773),(1242,3088741),(1243,3121529),(1244,209465086230632),(1245,4612235524110300315752),(1246,208915598770235),(1247,3449141),(1248,139104060186805),(1249,136903762026592),(1250,3911115109376611991556),(1251,262473817026242664836754456580),(1252,105565600006289),(1253,3416405),(1254,851280946967969948),(1255,1031427131354554525),(1256,16980353237),(1257,3547457),(1258,238048629882912),(1259,169328482099220),(1260,169328750534692),(1261,3481957),(1262,2924853),(1263,4538385488073688784932),(1264,6491138631658601474521819810873365),(1265,65289410679056260041703569),(1266,12544200349672429264915),(1267,84628386424220445135052825),(1268,3088705),(1269,25300574240),(1270,3383607),(1271,2629943),(1272,16711590057),(1273,124259512311955),(1274,136904768413877),(1275,3088695),(1276,136903493353625),(1277,136903493345433),(1278,3416445),(1279,3121473),(1280,4612235510914415599641),(1281,10805797008),(1282,25569009696),(1283,9335119979768146534557),(1284,15101305045),(1285,1860053720273141786),(1286,169328750534676),(1287,3514709),(1288,3121461),(1289,9187455939787927240776),(1290,1387164214258737193),(1291,7708108025918066479717601157464109),(1292,2535603294400404307076915082444845),(1293,4464643538976615301152),(1294,1391678813230661720),(1295,36574359898330677312659478),(1296,1387164214124494893),(1297,1387137825644060713),(1298,16711868617),(1299,4464643547772708323360),(1300,7859159751647963676829),(1301,55616823408919120069165201),(1302,4706086072897311371056559204647076),(1303,217903139613466025860607934472),(1304,1711453628697362517),(1305,70126147164364328548991108),(1306,7896107249999589056584),(1307,990910679572750483),(1308,30528587061584316315639828),(1309,208923115102330),(1310,2793753),(1311,119861063262405),(1312,2048741264040418498981349084528648),(1313,118761685950662),(1314,3547445),(1315,238054267068466),(1316,89464237222574612355031048),(1317,123709890855069),(1318,1013412732643549228),(1319,16980082797),(1320,124259512524978),(1321,3449143),(1322,6789217068525211033733),(1323,129757741392035),(1324,100065961246871),(1325,99517815996548),(1326,846776246755033220),(1327,124259109585043),(1328,3449209),(1329,292763116193030185),(1330,959372835784401053),(1331,8117540287063797440674),(1332,959370087072440467),(1333,228702781046816),(1334,990912329042010308),(1335,209461327560736),(1336,16711983288),(1337,110511523045513),(1338,139102516641949),(1339,16980287676),(1340,96717607636791203014606872),(1341,125908175700131),(1342,8560320693827207323812),(1343,64684320575458385446764690),(1344,138554371711148),(1345,3911115109377417396240),(1346,2393542236369883328220079344263190),(1347,26598397412078324008796180),(1348,115460667646115),(1349,136903627808952),(1350,16711983320),(1351,136903694672053),(1352,136902688022681),(1353,21476155457),(1354,120411020517574),(1355,120960373588122),(1356,1121499673590669476),(1357,1535794001306517592),(1358,8449514108801221181593),(1359,977391630326628438),(1360,8560320698775009304709),(1361,124259244089522),(1362,125908377215140),(1363,1121520017039089824),(1364,1139531116543770772),(1365,1044959372793946278),(1366,136904768757975),(1367,869297544769216676),(1368,3219755),(1369,15906611418),(1370,1387155418031357977),(1371,7416419872882549883016),(1372,9335174021313602289812),(1373,139102986444981),(1374,1693419988264427607),(1375,207261499015204),(1376,7859114700806403817619),(1377,102767107283307751627202585),(1378,208915598770275),(1379,69219378967641615043338372),(1380,114861087508179586827198500),(1381,139102986395805),(1382,563009331411771440),(1383,169878908960800),(1384,8449437544858776813714),(1385,1139532212229275676),(1386,8560307172580884021410),(1387,544983936980631572),(1388,544986138285875268),(1389,972895731106521238),(1390,64382716314343088936083592),(1391,1607853794636169308),(1392,36574359943366671304376340),(1393,1391648022005620768),(1394,139101174472732),(1395,139103590383789),(1396,881488572200419183259267137589),(1397,3219739),(1398,139102516633757),(1399,3416365),(1400,8412670170687277965337),(1401,207262304305184),(1402,196270946697320),(1403,13872496536165609447479),(1404,2398315446753187594260),(1405,102768029566469341289062420),(1406,3481901),(1407,1711436585125978141),(1408,125908511432870),(1409,16712015944),(1410,97318120980524),(1411,869298094323474579),(1412,846777897163366547),(1413,6936804533562902782084),(1414,107599010100150317097525289),(1415,1693419987324706841),(1416,139103590424749),(1417,7932928714643804045465),(1418,1031427681110368419),(1419,92919940923524),(1420,8560081978854747693192),(1421,37783433323401100503883788),(1422,972894630654935187),(1423,846777897163497635),(1424,1044961018973954181),(1425,3416421),(1426,64382716224268346938425477),(1427,118211594469399),(1428,828762948092846230),(1429,1319056),(1430,1031424931324436630),(1431,8375812720143709257879),(1432,1387141124380270633),(1433,170427993727014),(1434,136904567349401),(1435,940942028867007175288410570788),(1436,1031445824998514845),(1437,2629913),(1438,208915598639163),(1439,1711436583582261277),(1440,26598766324441800062976020),(1441,8560320698774203957381),(1442,3088681),(1443,125908846747772),(1444,299617156656059788919784898580),(1445,3514649),(1446,1139510223138218132),(1447,8560113501852780404872),(1448,16980222149),(1449,139102986444828),(1450,1499280),(1451,16980475997),(1452,16979435613),(1453,3416349),(1454,9335097462319832539309),(1455,6936791021115491508372),(1456,139102919499930),(1457,129757943210180),(1458,954852741670437013),(1459,136903627808937),(1460,169882667630696),(1461,139102516682909),(1462,12550824068),(1463,1535756613347213332),(1464,1387155418031472665),(1465,36573843362444225194147860),(1466,119859250946199),(1467,11363649259700249575429),(1468,11437512782895236112425),(1469,8560118009301034098824),(1470,1581200),(1471,206716306915383),(1472,71334187369106840803901597),(1473,8052849504587070771455789512204306),(1474,1139540462862344373),(1475,1387164214527172649),(1476,972878684850667668),(1477,1062975421308805284),(1478,84628054328766330044620820),(1479,84627943648301887787311124),(1480,136905037226148),(1481,84628386370159656615223316),(1482,16711950537),(1483,136903627645081),(1484,102762421346446116274118676),(1485,1693419988264329241),(1486,7221379649562506678158901750562836),(1487,102762421346442267177951261),(1488,84628386424216047893815318),(1489,693275741956238865851345977364),(1490,2048741269480400219812491260272662),(1491,175926222757913),(1492,968375087236694163),(1493,36573252999098015563456544),(1494,1031448573240443021),(1495,8449455562006669402260),(1496,8449478083853298319529),(1497,4464580490782332067860),(1498,36573843362462368478339104),(1499,7969961814929762885780),(1500,1855549574849822808),(1501,169882935853115),(1502,36573843403005761583185949),(1503,136902688047257),(1504,206716307046455),(1505,869294245496037524),(1506,16711876809),(1507,4464580488581161066532),(1508,7859159753297432559769),(1509,1139547059998621724),(1510,136903493427353),(1511,26598323548540835773751304),(1512,27917819936),(1513,106114751766686),(1514,1396163716932059161),(1515,7896035226495780937880),(1516,15532644956004581916740),(1517,136904298913976),(1518,309521886043754414385807376404),(1519,15385147560757058314260),(1520,309521886043776930732528926745),(1521,70124191570778093303955589),(1522,1693419986854944809),(1523,16624427273292065200537604),(1524,169328482099236),(1525,12544339963460102823956),(1526,114860497212360430954651668),(1527,1445703312833134617),(1528,26296534919090384597680153),(1529,102763306790159455309414420),(1530,13909408037062270689353),(1531,37782916828106975730884644),(1532,6789194545579405934629),(1533,1711436584387780667),(1534,7121271974300132548756),(1535,1139536614571483293),(1536,65289853454972069885542548),(1537,62870636635070971071570060),(1538,545000432003981344),(1539,812120101421584147896101642248),(1540,8301994210404001357972),(1541,27917819952),(1542,1387141124380139545),(1543,11437512780696078565398),(1544,842272647731773588),(1545,29319587364910404303265800),(1546,3210026233041166532633),(1547,7121289988698977632404),(1548,1711436585864273949),(1549,1711436584387567645),(1550,614085967448973804700899147924),(1551,69218973125754597615673480),(1552,4464526445387645886493),(1553,4612100397977322299417),(1554,27808540860944495759736852),(1555,136903627808918),(1556,8449433037409784840328),(1557,11474271148208413655048),(1558,217903743080170592250078871560),(1559,842272647731716245),(1560,16980271292),(1561,14094319779),(1562,84628054247692739853574152),(1563,206716306989143),(1564,68915524019091294072545385),(1565,84628054391824420939399176),(1566,213857293451268),(1567,66497856833785376866992273),(1568,102815948415139),(1569,71334482607099957166186636),(1570,36573843421020160629440532),(1571,118761685925911),(1572,13872496543861586862121),(1573,139103590588621),(1574,36574359929854224497025044),(1575,4612235524110300184664),(1576,175933403701289),(1577,9335119975916029411356),(1578,102762273731957281458987028),(1579,55617339931263982684496008),(1580,206716307046499),(1581,228706539602008),(1582,4612231018860734283864),(1583,7969952807180618244249),(1584,12953460905),(1585,15385147558010628513860),(1586,13909408032113864384580),(1587,1117009262330716247),(1588,1139531116745236628),(1589,106114751733918),(1590,1387138925357015081),(1591,1139541012684046364),(1592,918828893057810573),(1593,4612231018860734382172),(1594,118761685459091),(1595,107598235323379625314517013),(1596,55616823422429918951276677),(1597,544992733207896084),(1598,170982179258456),(1599,544992733207896100),(1600,118761685926089),(1601,12483272827),(1602,4464566977782278955049),(1603,7121289985950198505625),(1604,125356406538277),(1605,68916741670850388150091908),(1606,117659958976631),(1607,37783396461468940426248280),(1608,14295916748),(1609,954846692007223385),(1610,1711498158918287452),(1611,139102515462172),(1612,56523665383615327406030995),(1613,59157542089216054855065195877501272085),(1614,65289410679062857581273236),(1615,4612122914324446879769),(1616,1032473428561955796012945801221),(1617,972895730301067417),(1618,123707340365981),(1619,107605761626497342771732516),(1620,8449410519962276364451),(1621,1450145),(1622,6936791021115491385477),(1623,37783433413511580186583125),(1624,125352446599209),(1625,99516675235989),(1626,89464347821972611783745544),(1627,402911603513980299844104984482434380791812),(1628,136901613322292),(1629,120960775880800),(1630,12544222866021097381913),(1631,2393542236975084175330592359088136),(1632,136903694753973),(1633,1387164214124453908),(1634,102762089264516543759417349),(1635,30528955996465789566951449),(1636,175926222889001),(1637,75263602129241704745992344),(1638,124809067028678),(1639,139100905775156),(1640,1008892082800304153),(1641,4462669911486872444990746554245260),(1642,136903694672025),(1643,107598382910851810972770345),(1644,139104127590618),(1645,71948197688366405637382416504971272200),(1646,94562362466345),(1647,20737171488),(1648,14362288247),(1649,16980328636),(1650,30528070435645666550423560),(1651,1387155418434150425),(1652,1139536614236266697),(1653,139100905906204),(1654,25692367130158954212229145),(1655,6936804533563640979589),(1656,4612140924325849374761),(1657,37783433336941040000933929),(1658,29016581061176261829951504),(1659,12544213862120780636180),(1660,175926222905385),(1661,175926222774297),(1662,12544182333624451440660),(1663,973123633484091255527666499604),(1664,139104127131748),(1665,614076294861681134167680811156),(1666,869298094457921684),(1667,89464347903035205851840537),(1668,56494705144215067146147939322301743124),(1669,175928370536477),(1670,84628054292737532555853841),(1671,13134568226422339739683),(1672,819754096349077556),(1673,139100905971740),(1674,139102986346524),(1675,1121502422235455648),(1676,139104127500461),(1677,1013430876867469472),(1678,68916741670855888258506900),(1679,84628054184644544429195281),(1680,89464347776934416151093256),(1681,139104127500388),(1682,238048629858345),(1683,175928370536473),(1684,972895731307454518),(1685,4612172457769041264672),(1686,614076294751005180472480538776),(1687,7859155248048000762009),(1688,8449455562006669197458),(1689,123322977940653436698058772),(1690,89464348029139843910148101),(1691,767558489697981452629196275716),(1692,124259512541362),(1693,25300574256),(1694,107598235323386772274356229),(1695,824258248752439446),(1696,84628054184646193965113349),(1697,99517816127620),(1698,8264956585624875040796),(1699,1013430327178862752),(1700,84628386437721347741392904),(1701,76472970796833586428920008),(1702,103915996815404),(1703,103915995889692),(1704,1441187617638129681),(1705,564567156804174040833103331528),(1706,12544200351321898524740),(1707,4464643547771903033364),(1708,4464580488581832089641),(1709,3726688208735562776580),(1710,14020912673430744506413),(1711,11437512782895235981337),(1712,842274297536159913),(1713,136903627808966),(1714,1121499123700572329),(1715,125905222156360),(1716,1581073),(1717,13134568228071808999492),(1718,3136239258945552908313),(1719,176480005865580),(1720,175928370536479),(1721,69218973125745250625945748),(1722,8449478083853298245780),(1723,36573843402999164513419293),(1724,990910679572963476),(1725,125907370320038),(1726,990912328639078547),(1727,1139536064815923381),(1728,767549120522879439253427847172),(1729,136904567095465),(1730,84628386433217747979804692),(1731,9335083931726721204393),(1732,136904298897592),(1733,250090185208498724753669038102),(1734,324298208115310596),(1735,139103322218700),(1736,1139513522411446420),(1737,382836208453230614),(1738,136904768757973),(1739,2393542227302386202213211216969736),(1740,136904768676053),(1741,11806353092075116109849),(1742,1441205211434975257),(1743,16980222140),(1744,139103523274924),(1745,16711852233),(1746,16711614633),(1747,208915598696540),(1748,93694813427370517996896260),(1749,84628386370166254490329113),(1750,959382182840967301),(1751,828761848245592211),(1752,13909399033711776538660),(1753,990910679707459780),(1754,14647169698224553762867),(1755,103367511432038939215175750),(1756,176479871082532),(1757,1387155418165714973),(1758,3246919708542524112904),(1759,1121513418694000809),(1760,959382179283705925),(1761,114859316620744658996461597),(1762,1711436585126092892),(1763,136904567087273),(1764,762587084164157736837386993668),(1765,1139536613296480429),(1766,93699720981962980090896434),(1767,1788098380413829145),(1768,7708078285741688073339318464585778),(1769,26598766346961997491544072),(1770,32040113316027771239383056),(1771,1441205211434917905),(1772,37782658542155949037494313),(1773,14611532742964030554209),(1774,1693419988264427545),(1775,208915598680155),(1776,136904566972569),(1777,65289853441461269392728214),(1778,1711436585126076507),(1779,208915598770227),(1780,28186255408),(1781,1769961385082691605),(1782,84628054391824421409202184),(1783,8302007727800892956829),(1784,2535571101913720717392102952157188),(1785,6937351642939786918200585111257110),(1786,106390084249006641368277017),(1787,65288783422205408773832849),(1788,75264229462674642682151064),(1789,16624242828372074685399044),(1790,1765463836863447070),(1791,16711876777),(1792,136904298897577),(1793,970648358311143152312474206230),(1794,8412553061708635938874),(1795,563003285439946777),(1796,136904567357609),(1797,1121520016568877213),(1798,136904298913961),(1799,208915598762029),(1800,1121517267924459668),(1801,16711688361),(1802,292764215905878036),(1803,1396163716932083737),(1804,8449577170191993077922),(1805,107598382910851808959569961),(1806,14647169687227289714692),(1807,107605761608481292780216356),(1808,75264081843683307013193896),(1809,107598862526197725407911977),(1810,162181052350480),(1811,7969822199491010396296),(1812,8560113505701406736520),(1813,544988886930464797),(1814,842274297536028825),(1815,14020912673430140526628),(1816,32946327961800136819097604),(1817,4612231007312170688537),(1818,64382716314359581811826824),(1819,299617156803705807900666167332),(1820,36573991008492346287743012),(1821,1031427131153162388),(1822,4464580488581026824228),(1823,36573991008492346287759396),(1824,208915598762085),(1825,7859128224800969097373),(1826,136903694655641),(1827,36573843380488864300179485),(1828,6715371477258046119973),(1829,4612231018859996028948),(1830,84628386370159656816549908),(1831,954846687443263509),(1832,8560118005452542083217),(1833,102763306745121806009704468),(1834,1693419988264460329),(1835,574473397201542202150675054745),(1836,139102516584605),(1837,84628054328772927114387461),(1838,8117526769666905841817),(1839,84628386370172851560062996),(1840,52174024439606996133911289381980880912),(1841,8449581680389965389972),(1842,1008923970248548377),(1843,815246651652546713),(1844,15384998936473944399892),(1845,138551418126390),(1846,1031445275377049801),(1847,846777347407552660),(1848,1139547607070482589),(1849,8449455563656138006661),(1850,70126146975193350909526149),(1851,1022438075987951764),(1852,8560320691625230835845),(1853,7708107968795288341149104558424109),(1854,70124781916129697379696804),(1855,68916741670855888258367620),(1856,14832803997),(1857,7859263336088862007444),(1858,1499194),(1859,12281946235),(1860,309521886043736399437541646361),(1861,869298094524989597),(1862,2535603289261842402443279603408941),(1863,828762948696850591),(1864,32040260867454665727688722),(1865,812120101421584147895967424520),(1866,14611532742964030513249),(1867,66497819940297229112336524),(1868,118210789040275),(1869,109959283810345),(1870,1135037411917013169),(1871,70124818809616195195641989),(1872,118761685827763),(1873,7121204404911619604625),(1874,4612140932570844381229),(1875,1139531665762648237),(1876,125907370434729),(1877,1117008714118381652),(1878,16980476117),(1879,4381530368342878032642343640907921),(1880,84628054382809525573066757),(1881,208923115102300),(1882,208915598770259),(1883,8449581680390569533588),(1884,37782916828106973113630756),(1885,9187293798107452743828),(1886,6789217068525546537093),(1887,815249400431583365),(1888,32947139699608022897991717),(1889,139104126533676),(1890,1319071),(1891,139104127500332),(1892,16711606441),(1893,139104060399829),(1894,1062977070777917636),(1895,1013430327111540893),(1896,3579060210200035606557),(1897,66499000599488434212601996),(1898,1387137825308483604),(1899,13135104188313571754085),(1900,972894631594533012),(1901,1121499673590669460),(1902,815246651384152210),(1903,99517413499026),(1904,1468212514876760087),(1905,37783433260371048564760596),(1906,139103590260893),(1907,1711436585126076493),(1908,1711436584656314445),(1909,113944653095951862283403284),(1910,84628054184646193696653329),(1911,84628386437713650757320721),(1912,7221379654700699738004498948890644),(1913,8449599694786998206597),(1914,130307430523052),(1915,1032473428561955796012945842181),(1916,6936804533563372576917),(1917,154484940767252),(1918,29319144589002841736323097),(1919,15385138550811373772820),(1920,846779546632364180),(1921,1878069770264682516),(1922,89464975092337560468619289),(1923,3726535067105235435561),(1924,136903761911961),(1925,2398315446753187569689),(1926,13134626774866763030569),(1927,130307497607341),(1928,125357748199465),(1929,869294244891959449),(1930,125908712857797),(1931,824258248618221716),(1932,66498963701488990584733843),(1933,103367511400512091415044121),(1934,1031427131354554541),(1935,495231025565569714135125794841),(1936,136354744041577),(1937,1711436586065584219),(1938,130307496837164),(1939,1121499123700539549),(1940,1121496924677242901),(1941,117112149655684),(1942,1031441426817654949),(1943,846777347407585433),(1944,51509978297187238379037696593942937604),(1945,1711436585125912605),(1946,824258249222234265),(1947,391859900516835353),(1948,55616823422429918816935959),(1949,9297992278594801811496),(1950,139102516519069),(1951,139102986395821),(1952,1139540462862295213),(1953,139104060186811),(1954,1765446791144415257),(1955,12544330956260780974100),(1956,9150400302811999830056),(1957,1711436586065551445),(1958,9335119972063175688236),(1959,8449599696438547783828),(1960,103366241099929),(1961,564565343267803042475728511001),(1962,13872496543862660702281),(1963,1445724208050642973),(1964,990912328638898323),(1965,1787966988774432805),(1966,15089675361768039424004),(1967,8117409660681015500948),(1968,1008916273667153945),(1969,990910679573217413),(1970,1324083582100373543),(1971,7221082577807133477003678033133604),(1972,310367429669555364913007184059487863685145),(1973,842272647731642501),(1974,139103321940125),(1975,75264081893222902914269352),(1976,940872212515399634725365858320),(1977,130307430383661),(1978,12544240881519320178708),(1979,1387155418165714969),(1980,36574359871296432546979857),(1981,563015381611454496),(1982,103368729025234195102474310),(1983,9798975523),(1984,1044959371652964535),(1985,84628054382822719511273494),(1986,4464643538976615145497),(1987,169328347611155),(1988,169330495365139),(1989,12544231877068844466196),(1990,55617081717386495296479377),(1991,4464508418342605004825),(1992,539798683541831706846969430162),(1993,6936804533563372503186),(1994,842272647731814548),(1995,107599010100150317097787460),(1996,8449437547608159756421),(1997,52174673558428632925464761872519757842),(1998,564565947767651419570452988041),(1999,16980328645),(2000,108312969625746),(2001,8449599696438547390597),(2002,8117540287063193231493),(2003,69218973125754595669475481),(2004,846777897163456669),(2005,959369537115160733),(2006,959369537316626589),(2007,8117540287063797285021),(2008,66498779238544706290942085),(2009,292764215905853465),(2010,247727118509875222),(2011,1837537374759501869),(2012,15053106174030309466157),(2013,124258908332164),(2014,30528070462662865798299673),(2015,1396163717200535577),(2016,544757999522279844321422475421),(2017,1022438076189417653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2376025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa221e4c6fd0791 0xe4a7e2c29b1612 0x17ac6aa4fc781de 0x2c2432a83ae9aab) (w 0xfa4147842f1116 0x18a6314875a8cab 0x3f26078827b0725 0x1dec3474fcb8c52)) (q (w 0x3c31a83368ef7 0x19f46f88678866f 0x19f26aacd551ab6 0x3d6c55a4df19ab6) (w 0x3d2e3988f4a9eb7 0x1d7a7e6c47918c5 0x1d0c631872f09ca 0x1d7e4fe8f4b0e7e))) (q (q (w 0xee01d8cfd1505 0x1d0a50fc70b143d 0x3f462fe8fcf8db2 0x3f4e08682a10759) (w 0xea086c10d1959 0x1ccc17f82fd1bd6 0x32b61ea8bda8077 0x9c240cc5a71031)) (q (w 0x2384479870b0daa 0x211c4064fd591de 0x3d4c4774fd78fde 0x27127ecc91d1ea7) (w 0x5342994fdb9e96 0x164c56b4fdd8a6a 0x16344c24fdf81d2 0x237c30e89889fc3)))) (q (q (q (w 0x2b9e2178ae69fc7 0x171a7f2c99f08b5 0xf7c39287270d82 0xeb469683a89fcf) (w 0x1a9c68083709a5b 0x27b470b4fe98d56 0x3fb636089149fd7 0xfda7f7c36115ad)) (q (w 0x15cc39387230d6e 0x1b745b14ff1829a 0x9bc6764b5196a2 0x186c371874699db) (w 0x1c6c4da8ef08dc7 0x1d6465e4ff38d4a 0x3fd61b18ad68eb3 0x3fde7e88f4b0fa5))) (q (q (w 0x3fe622c86ed102d 0x18ea7fdc21100fe 0xeec42b8df5024a 0x20544f6875f10c2) (w 0x1bb4398880f1022 0x17cc03f84590df2 0xd0c541475f8422 0x37d67a58fd11c1e)) (q (w 0x116410681fd149a 0x27f444889d308ae 0x26b41934ffd910e 0x43403a88951a8a) (w 0x3fdc3ed89090016 0x27f41ba85351ffa 0x8440fe81f7110e 0x274c22b833f08b2))))) (q (q (q (q (w 0x264c4c88b7f1122 0x742193c93711b6 0x261c4b487db1356 0x164c2c6859111ba) (w 0x2a0a0e8c3270ae6 0x1be439783b90676 0x1cf40fe820d0bfa 0x116422b8f4b0e86)) (q (w 0x221c4f689d313fa 0x1c345bf88851122 0x164c49b86cb1322 0x16344c343279322) (w 0x13ec32c48958b26 0x26ac76784dd09e2 0x26b61088c0491bb 0x164c38688dd1312))) (q (q (w 0x237c4ca893b1302 0x7464a481d1064e 0x92c36283170fb9 0x3d2c39e81210676) (w 0xee4202840308ae 0x274c4fe8d5f0776 0x224444389ed100a 0x164c3868b7f110a)) (q (w 0x24dc1b487331322 0x174c2a1432783a2 0x34cc20281910fd6 0x8347a2878b15d6) (w 0x115c090814f0676 0xeec1dc8d5f08b2 0x27b440289d31396 0x2dfc4428891110e)))) (q (q (q (w 0x53e1b4870d0b26 0x74419389951276 0x116437c8bee83a3 0x224a193c21100fe) (w 0x20341db86390676 0x24dc42389ed0252 0x3d2c0fe820d0422 0x274c4fe845908ae)) (q (w 0x1c644428891110e 0x7442bd89910e16 0x214c6f58cfe8fbb 0x79c363824f0c72) (w 0x18dc7a241e78baa 0xcec0fe820d0422 0xedc22c845706d6 0x27b44e989cb17aa))) (q (q (w 0x287c4428891110e 0x24ec094857b16fe 0x7460e887dd132a 0x93e30e807719a5) (w 0x1db22eac72d08ad 0x18de47a83d11df2 0x1452584db049d 0x112c2278b551356)) (q (w 0x236c29a814d0c6e 0x18de2c98ffa849f 0x93e31b824f1309 0x1d0c272872f1505) (w 0x142f18ad90e7e 0x221c4fe8f4b0a6a 0x264231bc70b0e32 0x7464c981d1049e)))))) (q (q (q (q (q (w 0x24da127ca050e79 0x236c20b8949029e 0xec201414f9322 0xd0c37986f11e8a) (w 0x116422b8cfb0e32 0x20144e9803914c2 0x164c44b88a3113a 0xc3412f403b8e66)) (q (w 0x32cc15b86690de3 0x1cf43fd82970756 0xf445aa808d0076 0x2524399837311ea) (w 0x10b420b89911a9e 0x2d0406b89c48077 0x100c20282fd0266 0x140fb8eb11292))) (q (q (w 0x1bcc376873f0bc6 0x3d2c7078fd10e32 0x20144fe87a114c2 0x332440788111026) (w 0xec429a814d068e 0x1620b8d4f0b26 0x7dc0fe83450c6d 0x274c6a8845908ae)) (q (w 0x1438587191122 0x164c0a684170076 0x53c4c988db1322 0x205c664400583a2) (w 0x2ab434d88188077 0x7466f38bd4829f 0x101231bc9f111e9 0x1f044e5840303ce)))) (q (q (q (w 0xeec3c787010ffa 0x15ec28e812906d2 0x18de31b800483cf 0x3a380c21117a1) (w 0x1ccc0f3472d84a6 0x1e3e34d8aac83cf 0x25f4002814d029d 0x26142c6875e8fbb)) (q (w 0x37ea3afc7dd126e 0x1c3c0f347dd81ce 0x20666648a4c83cf 0xedc0ae836d0fb9) (w 0x204c4f687a117aa 0x7f41068819101e 0x124094857b1b7a 0x18f40f3894912ce))) (q (q (w 0x18dc0028937172a 0xc9c4c241e78ebe 0x236c3af81e7126e 0x336c437868083cf) (w 0xd1c3fd847304e6 0x259c486898b0092 0x1a8c53883d50cde 0x2a3c4fa85730b7a)) (q (w 0x1fc4c2432787aa 0xc9c22589490e66 0x1431b81e711b6 0x3ddc49140059326) (w 0x24dc5bf8891148a 0x1fe4c885931322 0x1c8c39386c107ed 0x38341fb41e78b7a))))) (q (q (q (q (w 0x215c31c432797b6 0x18de79b897c876f 0x53419389371246 0x1403f8fdd08a6) (w 0xa041a284ea80ff 0x3d6c33b8c3d0f8e 0x151439e8df50042 0x27f40fe820d156a)) (q (w 0x221c22c8a451396 0x1be41b283671122 0x3f7c4c18b9b0eba 0x1c07489910b26) (w 0x169c2b742819246 0xd147b4454597b6 0x339c742456f91ea 0x3e02337c811135e))) (q (q (w 0x1d7653886af0cce 0x129c2528ec90ade 0x178c2f585fd154e 0x7dc22b85911846) (w 0x248c4b3845903fa 0x248c3378281172a 0x534299807f000a 0x164c980050a6a)) (q (w 0x11cc7788b590a91 0x33643a4407f8d4a 0x14ce7f280048503 0x2dfa2b7c1ef08a1) (w 0x236a337c45913d2 0x13c428b45338a66 0x248a3afc6591392 0x27ac15845338a66)))) (q (q (q (w 0x3fb466547c78e1a 0x35b44a445ab8b56 0x1d7e68d875e8fbb 0x264440ccfef126d) (w 0xd841b189289127 0x1d7e2b7875e91bb 0x1d7c31bc637126d 0x1d7e30f8f6d0e8e)) (q (w 0x236c3af88951125 0x14cc074800508a6 0x33f43d6876691bf 0x2f9c73087870496) (w 0x115472d80930686 0x2ccc1088c130faa 0x24346c981250242 0x3fc44b38937130a))) (q (q (w 0x3a41c3814d0b56 0x1d2c21984530ebe 0x1fdc5078b4b100a 0x1fbc4f689bf1026) (w 0x237446f894919ce 0x18dc29980051596 0x2d8c4c547678a66 0x15245cc846d1a46)) (q (w 0x1fdc47a8a0f0d6e 0x26144b38f771cbe 0x3fc44b8879f126e 0x3a41c3814d0b56) (w 0x184c2f184530ebe 0x14cc00287670c6e 0x25e231bc8db11be 0x339c4a4475f9e6e))))))) (q (q (q (q (q (q (w 0x23d41e089648ecf 0x1a8c74d8d390162 0x1c6c3338d1b0cb2 0x26445aa89ab0b26) (w 0x281c30f874719b2 0xf0630f87470f52 0x1cd639a87371a11 0x101436385d3109d)) (q (w 0x33f439a887b0806 0x164c7a3851d0d8f 0x25244c8897d06c6 0x3a400387390782) (w 0xf064028f6d0c7a 0x1cde30f8ca5154d 0x14742bd86c70d91 0x25241b1873712fa))) (q (q (w 0x201450788870782 0x1d9c3f787f7135e 0x14cc07480070e72 0x147b6863d0c6e) (w 0x1fac3038c248783 0xbec3c387ad10a2 0xd8c39a8403080a 0xf061e088da8c0f)) (q (w 0x1b1e5aa80af0ca5 0x1cd64a282110fb9 0x1c39bc7191321 0x1cd467389af110e) (w 0x225429980051596 0x1fe439b47358782 0x1c44a87350bc6 0x1cd61e0853301d2)))) (q (q (q (w 0x371c7f686f71585 0x193c09988f5080a 0x26141088ba10faa 0x157c1d880e9121a) (w 0x2d2c3f7880506c6 0x252467387f7141e 0x3f843a58acb0866 0x4cc5d089848e6f)) (q (w 0x30945f5851f080a 0x157c7f087370bc6 0x20141b183b101d2 0x1fdc5078b4b0fde) (w 0x7f4303413399ce 0x24244788d0d0c9e 0x2d2c3f7880501d2 0x181e67387f7141e))) (q (q (w 0x1cde483864f11dd 0x39841a1834511c1 0x1474091812719fa 0x1f5422a80930e6e) (w 0x181c1088ba11826 0x2d2c402836301d2 0x39943f789bf1026 0xed467387f7141e)) (q (w 0x1cd44a481331fce 0x14cc39c8535029a 0x1431b844b0782 0x334422587dc800b) (w 0x14cc31b83c1000a 0x4ce7ab8458800b 0xed622c89e91735 0x1410289370e1a))))) (q (q (q (q (w 0x2bcc38d43c19322 0x272c20c8afa8a67 0x3e0c1b4879f1292 0x181e094870f150a) (w 0x8141da86ed0265 0x144c88993076b 0xaec1e88bf88c6f 0x3ef423988f50ed2)) (q (w 0x32ac05389670fae 0x19644e6890d0b4a 0x1b8c288898b0ca6 0x164c6cf87110c36) (w 0x1a7469c451196aa 0x17840d3837f1d32 0x144426e860b0a5a 0x8140d6844f0896))) (q (q (w 0x14ca288c00501c6 0x14ce47a8f21068e 0x273434ec37303e1 0x32ac05382f48e6b) (w 0x196435c8b55078e 0x1cd408e8d8b12ce 0x243427885330576 0x186c371898b0e8e)) (q (w 0x8140d68d9f0e22 0x25f43858593000a 0xf044c886370a22 0x207c181831e8a67) (w 0x1c6c093847f059e 0x3e0c0b088631d62 0x1e84530878919fa 0x20444098aef1396)))) (q (q (q (w 0x1cd447a834708aa 0xdcc3848531028e 0x1ba44e6866d0cce 0x8140d6814d121a) (w 0x14742c9800501c6 0x2524227897d0e16 0x1b2c5aa808d0896 0x3c82093c4dd0b9a)) (q (w 0x221c38d86a31c52 0xd8c3d289af006e 0xcac194892319ce 0x1d1c093842f168e) (w 0x164c07182050e96 0x25f43858005076a 0x14cc22589490a22 0x363c1e089910c6e))) (q (q (w 0x1d62093c6370a66 0x204c53088111396 0x2254102898508b2 0x49e00281271322) (w 0x11640998eff1021 0xc0e4c981338c02 0x1410280e30265 0x362c490432b9326)) (q (w 0xed60948f371232 0x24dc1e0c0e30c0d 0x140a6814f12fa 0x24720a7c32b024e) (w 0xb62288c9311f66 0x3e0c6bd879d0552 0xb6649b8129076a 0xb647b783b5126d)))))) (q (q (q (q (q (w 0x79c19384a50a22 0x14d4229814d029e 0x3dd20a7c127000a 0x262c47a8863147a) (w 0x25f40f3c0e312ce 0x32b42de89f10d5e 0x49c0028a8f13ea 0x38c72942d9829e)) (q (w 0x23bc3278f4c864f 0x1c442d3877b123a 0x19b43338a8d0d5e 0x15121dacb950a6a) (w 0xcac1da8fd90f1e 0x1407182050a6a 0x2e540a78ec905b2 0x1d740f342d9824e))) (q (q (w 0x2e5416c855f094a 0x49c002814f1d92 0x16445ca8966829f 0x247a0a7c127029e) (w 0x3d8418141e78ebe 0x262216cc20501c6 0x399449989790782 0x361459d84588607)) (q (w 0xcae102893b1302 0x26120f3c1e71265 0x27c409343b5829e 0x11545ae8cdc8a23) (w 0x262c40986670d5e 0x23d45c98cc70f42 0xb644b380e3040a 0x141da8511144a)))) (q (q (q (w 0x24ca16cc14f024e 0x19121dac91f1f66 0xcec256878b10b6 0x147c22a8b330a92) (w 0x1ff442e8a0f008a 0x1e9461281251022 0xd846c989710fee 0x248c49b89671eee)) (q (w 0xed42fa80e3040a 0x157c16c8ff10b56 0x49c0028453029a 0xf044be43b5829e) (w 0x116473488108783 0xcac2fa83c11262 0x38c10281330606 0x53c1da8e65000a))) (q (q (w 0x24746c289128267 0x204440989710f42 0x4cc0f385f508b2 0x38c10283b51cca) (w 0x248a099c14f000a 0x81422c881112e2 0x26142fa858d01c6 0x79e0a7800505b2)) (q (w 0x5345478df913e9 0x79c09981270a6a 0x8143ee4127829e 0x4cc093844b1246) (w 0x349c4c44005800a 0x272c591807e824f 0x1fe352871b110e 0x4ce02782910069))))) (q (q (q (q (w 0x2cda0a7c52d0ad5 0x2a1a0f3cb2313fa 0x12f42b842d98252 0x2840eb43038ad6) (w 0x66c185432b83b6 0xed64fb8bd48617 0x14fc6f843c18e36 0x116a256c5f10bca)) (q (w 0x9fc70e45118c26 0x3aac2ce856a8a67 0x25d408e812912fe 0x11644f788248a7f) (w 0xfac4d989728a8b 0x3ae22b8c41706ea 0x264c4c587fb04fa 0x25ca2d5c6a30d7a))) (q (q (w 0x16ac4c280051b2a 0x24dc486892306c2 0x264447a80050ae2 0x179609485448ae3) (w 0x25fc755859d0aad 0x24944f6811117aa 0x186422c8545101e 0x24e44c383690a7e)) (q (w 0x25ca29fc00512ea 0x142f8c3eb0f0a 0x203c3ba88ee8c0f 0xda430c84591c22) (w 0x23b447288f10222 0x252429f80050c0e 0x144b946078ae2 0x248c1b485aa8c6f)))) (q (q (q (w 0x18da322c937121a 0x19146cc47119c02 0x24cc2a2812912f2 0x1c4631b8711123e) (w 0x23b447883f71b11 0x252429f86070e22 0x14229814d0ae2 0x15c620b8fc08a7f)) (q (w 0x18a422b834309d5 0x9ec6e444eb901e 0x203c50b460797d2 0x1ff44f687c113fa) (w 0x26bc27547118e66 0x1ff44f680d501ca 0x13ae0948e171102 0x246c2758e0d12d9))) (q (q (w 0xd842d54735800a 0x1cd639a8d951246 0x25e42d085ab0e45 0x25bc48f836109d6) (w 0x13ae79380050e6a 0x13ac4828e0b1211 0x13ae49b800503ee 0x17c431b86451b29)) (q (w 0x13ac4a48985000a 0x23b470588f089d7 0x14fc0fb899109d6 0xe047d744eb800a) (w 0x17dc695453f8a4e 0x376c3988fb7138a 0x9ec06a875b0eca 0x2fa44eb8e0f04d2)))))))) (q (q (q (q (q (q (q (w 0x367440889af13fa 0xa3418545ab8422 0x3eac1ba84170f36 0x17c65ea88ee8617) (w 0x1cf42f186f91c22 0xc2c47986d50e86 0xeaa185c1111e4e 0xa5c73c80fb14b6)) (q (w 0x3ee08883eb0d7a 0x149c7088b390ab1 0x44407d88ef0b42 0x3ec3fd873c81f7) (w 0x25241b4873317aa 0x27b44fe89730616 0x84422c880f1022 0x3ee4868993000a))) (q (q (w 0x9a41a583430c0d 0x20945f485ab024a 0x20444d780051236 0x84422c880f13da) (w 0x1cfc3768dcc824b 0x149c29f85e3105a 0x27f440789ed0b42 0xc2e10884591022)) (q (w 0x27b44918e1712f9 0x14fe1088459101e 0x178c47181c11f5d 0x1cf439f8dd10d96) (w 0xc2c4a483690e66 0x26bc29f85a10a4e 0x84422c881113fa 0x248c62388248383)))) (q (q (q (w 0x203c4f685a10a4e 0x247436a81d08617 0x28844bd41d19242 0xc2c0e883611c2e) (w 0x26bc4fe81250382 0x1164407881113da 0x95c1c241258422 0x74635e8d988383)) (q (w 0x8440e885e51301 0x746493800512ee 0x2fa44df8813024d 0x249c0e8898f04fa) (w 0x3ec31e812511f2 0x241a092c4eb1322 0x151408e8129184e 0x3ec092890511f6))) (q (q (w 0x26442758211000a 0x9f45f440fb926e 0x189473888ec824b 0x36544c2412788b6) (w 0x23c42d9855483a3 0x1d1c0e886bd0d0e 0x232c1c2430b8a52 0xdc52882f104ba)) (q (w 0x2aa40af86830d16 0x200419f80d11696 0x4a470b8bf105b2 0x1c8c2b985a112fa) (w 0x1d1c26e85290d7a 0xc2c47a82111896 0xc2e62584dd1246 0x16842938fed1a95))))) (q (q (q (q (w 0x14093892289d7 0x26bc092898a8a7f 0x13ac4be8e170ffa 0x3fac47745ab8c4a) (w 0xfdc0928a8b0fde 0xc2c29f85ab11e6 0x18dc3128aed1292 0x26440938453029a)) (q (w 0xc2e49b800501f6 0x241c29fc2110bc9 0x1c8c6ca85a11212 0x16ae00289050d7a) (w 0x365455c846d15d1 0x179469389088bcb 0x27b40688b23101e 0x4a470b88810ffa))) (q (q (w 0x16ac48584eb120e 0x23ec31287470d96 0xc2c48288fd11c2 0x1407d8991024e) (w 0x20bc3988dda81f7 0xc2e1ef8a8a824f 0x3ec4c88ec911e9 0x1adc0e8897281f7)) (q (w 0x2d9c31b44eb800a 0x38410282d88b57 0x248c4be89630bcb 0x25f2303c63d0d82) (w 0x1c8c2b989230bca 0x24dc2d584eb0c0e 0x264407d88db13e2 0x2bc11d40fb91ea)))) (q (q (q (w 0x2cf45088a0c8477 0x264476480fa8bcb 0x27fc68540fb91ea 0x3c5434946079836) (w 0x1a2e07089d68c8b 0xa3c6088c410229 0x15602a8b248d6f 0x207235ec581130d)) (q (w 0x1b1405c85d301ca 0x276459e873d0492 0x27f42018405141a 0x203c4088805135e) (w 0x2e61b1873308b2 0x1d52124c59d0cad 0x84405c4657851e 0xda41088c148e6b))) (q (q (w 0x27c4489891f123a 0x1cde4a48b671c02 0x264407d8d651245 0x1cde4c886370e6e) (w 0x195a3accbd512f9 0xc2c5eb8923022a 0x3ec0a6873707be 0x2642185c9910c6e)) (q (w 0x160454345ab8b56 0x1b9401a45818252 0xba4645841b00f2 0x1c8c17586c105ce) (w 0x2c704886d0e4e 0xb9e07d89910c6e 0x3b4a02ac07900a9 0xe0c1c742e98c22)))))) (q (q (q (q (q (w 0x2cac0ee42eb8836 0x1e424886230266 0x1e417484dd0836 0x16cc43682eb001e) (w 0x534005841b05ce 0x18dc4c880fb08a6 0xb9e6ff89908267 0xbae31b8e011321)) (q (w 0x236a1c1ce15126d 0x16cc668838301c2 0x18dc4c8813305ce 0x14fc4c041338616) (w 0x8444c242e79312 0xbac49b82e70172 0xc442d581331292 0x112c05cc30b01f6))) (q (q (w 0x26441ef87848267 0x3ec18889490e6a 0xc2c05c81331326 0x133c71d40b98c6e) (w 0x4545288f908267 0x38ec0998fab01fe 0x4ce1ba8415053a 0x349a05cc0b911e9)) (q (w 0x27c449142e793a6 0x3842c042eb9322 0x236c4be84eb040a 0x18dc79e8b67126e) (w 0x3ec4c882eb1d92 0xb6447742eb8172 0xfdc3938a8b0ae6 0x23b4229814d11ca)))) (q (q (q (w 0x351a185c8e3000a 0x16cc37184dd0d8e 0x1e9c47843838c2e 0x38418583630706) (w 0x10bc20e88e31292 0x3cf4462820514ee 0x264405c82eb11da 0x2242175c00501f6)) (q (w 0x16644d642e785ce 0x8ea1c1c70d0617 0x15ac124865303da 0x37bc504859d0a4e) (w 0x248a11dc59d0a4e 0x15ac08e89370a8a 0x114c11d859d0a4e 0x92430c88da8477))) (q (q (w 0x53411d81f7040a 0x1e1c1db85628477 0x92646a81290b0e 0x1cc42918f230ac5) (w 0x235454181290b0e 0x1b6475a8248871f 0x926707838f09aa 0x158a1c7c34308ad)) (q (w 0xede37b87310c72 0x3edc29185cf0ac5 0x215c1db873f0e7a 0x15c21dbc7870f16) (w 0x55c50c43df8c32 0x1ccc1b487110776 0x13562c3897c899f 0x14fe4f584eb8e32))))) (q (q (q (q (w 0xf7c1244571991a 0x211c4e989fd071e 0x13ac4428891110e 0x7dc31e84cf1292) (w 0x24dc10681fd040a 0x8ec4868c8d0ae2 0xeda124c2eb0c6e 0x211c4e989fd071e)) (q (w 0x1c644428891110e 0x8344be81290b0e 0x18f449b853f03fa 0x3fac442420d991a) (w 0x23ec48385870e32 0x3234124820d11fa 0x83631b82eb0476 0x264a11dc32b1655))) (q (q (w 0x235c38c420d841a 0x2612124c2eb0e1a 0xbac10682490b32 0x11640a983be841b) (w 0x56444041538a8a 0x24da0a9c15302ae 0x16746f74159841a 0x9dc16d420d8a4e)) (q (w 0x7a60f488248493 0x1cf419c8317069d 0x27f420181df08ae 0x2244443880513a6) (w 0x6aa18bc733110a 0x2ca1dbc52b0a52 0x94c15282dd05c2 0x10b41ce83cd16aa)))) (q (q (q (w 0xdcc0ea81dd16ea 0x2b0439683cc877f 0x256407d88be87bf 0xbd207dc2c10e26) (w 0x2b405384c50796 0x3ec0a182410b92 0x156c0078ac1019e 0x3a0c14a82850aae)) (q (w 0x70c0e5862d1356 0xf443b683ab085a 0x2b60888a6506e6 0x10b40e588bd0549) (w 0x3ee08883a90756 0x156c2e48483152d 0x4440e181cb0aae 0x2b407d83d307aa))) (q (q (w 0x674007429586e6 0x13740cc82410656 0x3a042ad80330906 0x3ec1e9811114ca) (w 0xdcc14a8a29015a 0xa562e48ed88333 0x220c4bf86bd1181 0x4440cc8294898b)) (q (w 0x2b407d83d507a6 0x1b9c28040fb86e6 0x3c0198b2b015e 0x10c421681cb0392) (w 0x14ac0888edb0eaa 0x30720ccc0fb0a52 0xcc0e4c9ab1d02 0xa561e983d50222))))))) (q (q (q (q (q (q (w 0xf4c1ea81110391 0x133e4f58b0e8393 0x3465583330549 0x188c27b81db0356) (w 0x724016849909b6 0xe740568111052a 0x13820e4c44f0896 0x243c4ca82958e66)) (q (w 0x23044c3898d1292 0x26ea199c95b1e92 0x1b54399870b0d4e 0x23a4480893d12ae) (w 0x2a92275c95d12a6 0x18442f0453f8f36 0x366c46145458a52 0xec41e98f3b0ae3))) (q (q (w 0x1d0c3998e048b03 0xf4475e45ab8e7e 0x26dc2d545b386e6 0x15c447c46178e2a) (w 0x27f42d589891222 0x15c6448888713a6 0x241c47784e11171 0x1c2c4bc897b1302)) (q (w 0x33e454145ab8dda 0x35442fb85e70c73 0x22ac484891119f6 0x1ccc7ea46579992) (w 0x242a35ec8e711f2 0x2442360ce411c1e 0x195c36089890b02 0x221c2b889d313fa)))) (q (q (q (w 0x16ac35e87191122 0x3eac721858189d6 0x13141e88a6506e6 0x1602363c3d307aa) (w 0xf4c1ea84c507a2 0x3a2c0c44b098b 0xe742c084f9021a 0x29941b9852b0d8e)) (q (w 0x13740ce8ede821b 0x390c21680fb03ae 0x3a04088837309f2 0x172424184c501f7) (w 0x4442ad83d50aae 0x29941e9810d1d02 0x3eac54482a4898b 0x122c24180fb098a))) (q (q (w 0x4342ad85570b92 0xf4474083730222 0xefa07dc3d307aa 0x43674081110392) (w 0x1a9c5878b451e09 0x23a4459894f04e6 0x23d2262c90112ae 0x1a9c2674581868e)) (q (w 0x242c47089030422 0x133a363c8ab1212 0x23ac47882110d4a 0x3562267c8f31152) (w 0x1b1c26786e3879e 0x70c19f80b2899f 0x3c2628b551582 0xeb472183c7099e))))) (q (q (q (q (w 0x18c26d84ed021a 0xf4453283730932 0x167c016857307a6 0x3a04088855b0aae) (w 0x18e07d85270896 0x1a9c4dd86ef19e5 0x255c47486d50e66 0x133c4ae8901127a)) (q (w 0xcc7218573021b 0xf44532837300c6 0x156c2ab859f07a6 0x149c2258e810222) (w 0x2dd40ea406381f6 0x18c27c810c878f 0x155c2b9859f0896 0x299408880fb0a4e))) (q (q (w 0x18e1e983d11d02 0x120c2d88c911bdd 0x131608880fb9812 0x131443e86e31fa9) (w 0x8341e983d10e66 0x133e6d889ba898b 0x1b5438585870e3e 0x250c47386a704e6)) (q (w 0xf4426289471162 0x25644c9820d07a6 0x240a262ca6500c6 0x19f423684771812) (w 0x282c3ec86fd04f2 0x173c2e982170ac6 0x181467c8d510a46 0x1b4c42389d31646)))) (q (q (q (w 0x221444888870d9a 0x1ccc38d86171376 0x23fc38585870d4e 0x2404488890b11c2) (w 0x14d426289071156 0xf445328111035a 0x18c106863d07a6 0xb40e481dc841b)) (q (w 0x3a040888f2b0ab6 0x390c216829b01f6 0xdcc088820d09f2 0xd2031c44b00c6) (w 0xedc0e2808900ca 0xd4117806481f7 0x2eb426e41c983aa 0xf4460480fb0392))) (q (q (w 0x3f4c294844b07a6 0xa84740811106e6 0xd207dc703092a 0x172426484dd175a) (w 0x157407d84950d22 0x14a400784950542 0x44438185270a56 0x3ee1e983d51d02)) (q (w 0x156c24a82d3001d 0x18c740811101f6 0xdcc1e286f081f7 0xa3433484090896) (w 0x2642031c06301f6 0x18e72c806307aa 0x1bd44088b230cfd 0x9cc36a84e11b36)))))) (q (q (q (q (q (w 0x6ae22781aa81f7 0x18b419988790219 0x2b4152800d1356 0x126426d84ed077e) (w 0x105c7408a65005a 0xcc1d4842d0862 0x4441b980630756 0x152c4f18146821b)) (q (w 0x113c5aa83cd0a4e 0xeac00682531512 0x7261b980630222 0xf3417a80c90145) (w 0x2cc0e28a968147 0x131c26180a305ba 0x1a24045859f0b72 0x2b474180cf0aae))) (q (q (w 0x120c0e482a51f42 0xea42168e81021a 0xdcc03183ab0066 0x72415240a38222) (w 0xcc1d4842d1b7e 0x4441b980630756 0x18b40a340c98146 0xa941ef800d03da)) (q (w 0x13b41df80ad0386 0x324016849909b6 0x105c74080a31c22 0xeac01983a9085a) (w 0xce088837300c6 0xa343428a5f1f41 0x18c08883ab0066 0x6ac0ea403386e6)))) (q (q (q (w 0x149c20b8d890332 0x10b4152802b0a52 0x14ac3cd8e830752 0xeac74080330ab6) (w 0x28e088837300c6 0x113c1db89ab03a9 0x5e2056c5270b92 0x2b2064c62d078e)) (q (w 0x9c01580c90146 0x1e6c741842d054a 0x156c29483ab0a56 0xea420b80330aba) (w 0x4441b98e8100c6 0x2444786898e8147 0x2c8c4fe86570d82 0x2244443857113a6))) (q (q (w 0x13ac2d586bd0e32 0x28c2db8c090666 0xa94013802b0192 0x10b4218841714ca) (w 0x3a0c29485270752 0x14ac3cd855d0ae6 0xeac74080330ab6 0x28e088837300c6)) (q (w 0x5ac064807709b9 0x94c5aa83cd14fe 0x149c29585290146 0x105c019855b0aba) (w 0x3a0403183a90756 0x2b32019c11106e6 0x2b22031c3470daa 0xb040ac40778daa))))) (q (q (q (q (w 0x2b638689ba8147 0x27f45308c190e31 0x1c62064c8111026 0x1c2cc80cf957e) (w 0x1a942cd8e3c821b 0x6662fd87cc828f 0x2c320d5c0ff1821 0x4b43f441c38d52)) (q (w 0x36320e2c5630ac2 0x14743d985610256 0x3dc0bc41c98af2 0x240068135054e) (w 0x8362d08db2826b 0xe4a10bc4db0dd1 0x1684252425396d2 0xb4e2cd8888854f))) (q (q (w 0x137216ec5990e35 0xf443f143339896 0x39dc34943bf86e6 0xf1e1b18a20878b) (w 0xee420182a90435 0x86e1b4880b1006 0x1574295848b001d 0x1c241bb8a66879b)) (q (w 0x1bf47b343df8a4e 0x10261c9838b01a2 0x10c64e589fd17d9 0x120e39786cd0e75) (w 0x29c2261cedd075d 0x149c44f44c587da 0x13261f689f8898f 0x3312275c37716bd)))) (q (q (q (w 0x357c798452381ce 0x28741d2454b86d2 0x36122b0c70d0d4e 0x159c252457181c2) (w 0x43c24a855c8acf 0x277c37e886a8b57 0x746e445c99d72 0x185e0248ce48b9f)) (q (w 0x1b5c19184e70d01 0x195e63484dc89cf 0x132a342c9dd1c35 0x26d433c44cb8e06) (w 0x1a8c13082528d13 0x122400387b10d26 0x1c385891c84a7 0x1b060948fb48d7b))) (q (q (w 0x512363c8dd0715 0x355a0a2c1630182 0x3f141d74163800e 0x2b7a371c90d0842) (w 0x15b2372c1c30daa 0x3a7a09cc52f0272 0x3d2c417456d8532 0x2e2a37bce0f1fa2)) (q (w 0x174443d46fd8cce 0x1cf427486050ce2 0xd8c0038b3d1c82 0x221c4fe88850e66) (w 0x29141b18b710ba3 0x17455b47119122 0x8ee0cd823a8e5b 0x3e247ed4735801e))))))))) (q (q (q (q (q (q (q (q (w 0x1d7606a8f868e6f 0x28ea361c6c310f5 0x3704340475f8e66 0x1da60688e4a8ecf) (w 0x10c326809b05b5 0x4443b64775841e 0x1dee1038bce8edb 0x1da3c7c5331b9d)) (q (w 0x20fc4088b2313fa 0x1da3cec6a704e6 0x1de4fe8b2304e6 0x1e8639f8fb90e79) (w 0x360a3d3ccb5196d 0x189472e47a987e2 0x14e436147ad8912 0x13a444280070e6e))) (q (q (w 0xd8c44389fd0e7e 0x14e64488a45141a 0x3d92361c0791f61 0xcec04b82c91c4a) (w 0x11641dc840303be 0x274c401880b08ae 0x1f4a39bc3690e1a 0x19041a782150bde)) (q (w 0xb2404b815703c2 0x13a422b84590676 0xeec399873d0e7e 0x55e1b4870d0772) (w 0x1aac16485090139 0x1f2441c80010566 0x2a0c30381af0362 0x1b143d789c5047e)))) (q (q (q (w 0x2f42e9833d0496 0x2014202840303ca 0xee40ab880f102a 0x13a438c83690776) (w 0x1cdc451873d0e7e 0x6399870d0e2e 0x1b1432081af0c09 0x101420184590ba6)) (q (w 0x1ff44f687c1101e 0x1cfc39e84e90002 0x1c5c38c87371146 0x27639983690e1a) (w 0x2f42e981af1f35 0x77c22c89bb0e7e 0x1cdc4fe83bb080a 0x221c4f6880513a6))) (q (q (w 0xda438688851122 0x28ac5aa41af8e66 0x2d520d8c3dd026e 0x8561ee82b71f1a) (w 0xcf6353807718b5 0x1664064c0c91a15 0x190607b8c568a13 0x9423d9c113075d)) (q (w 0x1f2633182ad05fa 0xebc1d3870500f9 0x1f66165815c80fb 0xb723eec2031dd9) (w 0x41c1d642dd8d4e 0x1fae4d88abc8fc7 0x1fe624485b91cad 0x26fc346889d1d65))))) (q (q (q (q (w 0x3440848393158e 0x149c2d185569007 0x20760288e749017 0x51e3528e39028d) (w 0x1d2a41cce8103ad 0x16e47d3484f8826 0x215e299882e90a3 0x12da314c6290ded)) (q (w 0x154c0c1485b8122 0x18044b848638aa2 0x1dac5fb8a2290d7 0x27f431448798daa) (w 0x221c07880dd148a 0x18a638c8ad71122 0x3c471e826d0a71 0x31342c787171376))) (q (q (w 0x1ccc1b180070d4a 0x1cf413285389107 0x2244522873313b2 0x3122444c88713fa) (w 0x163c5e348958b1e 0x13e0278be2913f 0x2e8a455c6010f99 0x2aea406c80d0252)) (q (w 0x1be465748b18bc6 0x22f62f98c649167 0x1162279c4f30a2d 0x201420148cb83c2) (w 0x237e2488c4291af 0x2b5c67d838f0b9d 0x29141c5826913a6 0xd8c00387191122)))) (q (q (q (w 0xc642e98fb68b9f 0x27f4399873d167a 0xd2c7bc4319910e 0x5722e7c0070b9e) (w 0x1dcc68f80490f4e 0x164c38d45d38f8a 0x199c35786908f4f 0x248c1b9893691c3)) (q (w 0x2232478c0070e1a 0x147461248f384e6 0x23ee07786010af2 0x104247ec1191291) (w 0x162c62e441189f6 0x1c8456a48ff8be6 0x24062d1897c8e43 0x34184800b0351))) (q (q (w 0xeb43cd86e69207 0x300a373c00d09d6 0x2c1c007435986b2 0x128c78d897c920b) (w 0x1146034907893a 0x1fec4e089929213 0x109c745490b8d96 0x243e229890d160a)) (q (w 0xfd44ac82eb117d 0x2446160871307e2 0xfd415f849715a9 0x1abc78485c307c2) (w 0xfd63338a8d14e2 0x278248fc5c31789 0x2242ee48cb9196 0x17760d88b550c5a)))))) (q (q (q (q (q (w 0x248625d8ecd0ad5 0x15cc35182611c79 0x15c0c082f505da 0x4741548b7d0f6a) (w 0xfbc00388810772 0x24a60fd8458924b 0x10265228b230811 0x24ce335837d0e11)) (q (w 0x5840ae820317cd 0x1aec2958ad08407 0x167c56d49438576 0x251e2d18bb6928b) (w 0x254e1e983731f31 0x2c3a4aec6670e11 0x128c09c49638d56 0x1f8e14d87e28273))) (q (q (w 0x36824b2c65f0e11 0x25c6212896f8622 0x398a4bac2c105d5 0x29f229fc53f01fe) (w 0x1f424bcc52b0f36 0x240a4c1c3af04c2 0x3a324c3c66b14a2 0x11044a449898c02)) (q (w 0x1efa4d5c733131b 0x15624d6c7271e12 0xebc38383771f42 0x2c2408585bb0752) (w 0x27c17b49b387da 0x26d61308850813f 0x3c52197c32f0df9 0x13bc26949b79a72)))) (q (q (q (w 0x1c31449cd89ea 0x178c40185588c53 0x12242dc8e6d0a4e 0x277602b82f69007) (w 0x37da4f0c5b91cc5 0x1afc5a149e38466 0x27be15c872c93d3 0x27de37686f51c6d)) (q (w 0xddc14283e30755 0xdcc1e883aa93f3 0x1ce4019815893ff 0x224438888ba82b3) (w 0x1c640ab87168e23 0x22442e888ba940b 0x1c44186a50e2e 0x26bc29e8a0c8ba3))) (q (q (w 0x27445187fd0e7e 0x27639987370002 0x27b44e988cb0775 0x31fc0b188851122) (w 0x14f61b080070e2e 0xcae1958b2b03ad 0x58a39bc19b1071 0x20e638b888901e2)) (q (w 0x14f40d7809d0e31 0x1c41c409d800e 0xf94677483986c6 0x22260898f6a9107) (w 0x20cc34985e31929 0x370a465c705092a 0x16e45634a0784ee 0x29145034a098912))))) (q (q (q (q (w 0x281e44389fd1122 0x375226cc85709b1 0x26e32686470136 0x1c8a323c35f0e11) (w 0x26f2153cda3054e 0x261242bc9d909b2 0xa4c37e45bd8b7a 0xca61948b189417)) (q (w 0x128c3db8a95147d 0x286636e8484942f 0x26122d8c5b11309 0x169c4c242318462) (w 0x17062e089848b4f 0x26122dac5b51309 0x8bc4c2461f8c3e 0x8ae1158984845f))) (q (q (w 0x261230cc6191309 0x186c4c2450f8a1e 0x187630e89848c37 0x261230ac6151309) (w 0x16fc4c245138a26 0x16962d289848b7f 0x26122d4c5a91309 0x8dc4c2459d8b3a)) (q (w 0x18263048984846f 0x2612305c60b1309 0x8944c2460d8c1a 0x87e10f8984844b) (w 0x261211cc2391309 0x19744c24235846a 0x194e32989848cbb 0x261232cc6591309)))) (q (q (q (w 0x18f411e465b8cb6 0x145631e8514847b 0x171a28cc63d0a31 0x18f431545c78c7a) (w 0x18be31e862e8c57 0x172a120c63d0481 0x18f42e245cb8c7a 0x18f64e8877e8b8b)) (q (w 0xd623bfc5b91f49 0x16b409c42338466 0xd661f789e28273 0x1f22484c5971211) (w 0x114c06147c984d6 0x21e613788788187 0x5620e2c70f0389 0x1c3c0e441598582))) (q (q (w 0x16fc11b865c8393 0x278e2e08726930b 0xf9c50ec5a70e4d 0x32ec0578652943f) (w 0x1ac433387b09453 0x14fe2d8853e9477 0x178251ec5271aa5 0x182465d8a291406)) (q (w 0x199c4db4a038a52 0x292e14b8dae936f 0x293625185a50ad1 0x294628982390cb5) (w 0x3440718bfd11b5 0x297e399819894b7 0x86e38d821b1121 0x1c22532c005117d))))))) (q (q (q (q (q (q (w 0x8bc04545df8bbe 0x13c432c4a7f843e 0x133628984cc950b 0x234e4698b71114d) (w 0x36004800d0545 0x15de28e85770a85 0x3882544c61b09b9 0xe3254ac91f166a)) (q (w 0xe124a0c3631282 0x17047224a97892e 0x187430684dc954f 0x1c2c3f589d8955b) (w 0x2c8c62c867c956b 0x2ade4098a611022 0x19621efcfc307bd 0x42c27545038a06))) (q (q (w 0x2af640f882e9573 0x109460b4abf88fa 0x2b0e55484dc9583 0x26b2563c3730e11) (w 0x22924d6ca9107da 0xdd421b48a58846 0x1f61508a5500fa 0x265e2948609132d)) (q (w 0x9601284a312f9 0xcaa3d0c78b0f41 0x2ec1c6419f833e 0x14cc338836710f6) (w 0x169c25240bb800e 0x634202432b8b7a 0xbec009808f0f72 0xc8c70d84e70032)))) (q (q (q (w 0x2bf44ed8249063e 0x1fbc3fa88050ede 0x9dc4ef8b8706c6 0x2274562867e8027) (w 0x2fa43fa89bf13b6 0x63602d82f0811f 0xbee76086c50805 0x1c5a299c9b91835)) (q (w 0x28b2362c70d035e 0x199c14b86b3153a 0x1c342678bc09373 0x89411c808a899f) (w 0x27ae4f58716844b 0x11aa516c42f0e91 0x111c5be8c6b0472 0x32ec277865a94ab))) (q (q (w 0x2a263058a8889df 0x3a562c22b0305 0x1efa564cb091ce6 0x2b22568c32b0b7a) (w 0x2b7e1f28ac9962a 0x30a2579c56f0cb1 0x15a257dcb2d026e 0x18a426c4b0d8b4e)) (q (w 0x20b439784e50716 0x3d2c6278c650e86 0x29147c4888713fa 0x2c9600387191122) (w 0x292a59acf891f95 0x163c5924a4b87d2 0x8400f8392966f 0x2ce640b84568043))))) (q (q (q (q (w 0x34742b981990b69 0x271259dc4a70d4a 0x14840768c7704d6 0x2c8c2a085490a3e) (w 0x40c562426b9396 0x2d062fa8742958b 0xbca5acc88716fd 0x2144de4b5d8d46)) (q (w 0x2d7e1b48c14810b 0x14ac31a87e51cf9 0x1acc4a1850d1d1e 0x46a286c2bb0d76) (w 0x3640b149438d7e 0x27f42f784d906ce 0x1c3398717110e 0x206a26cc6d30d9a))) (q (q (w 0x2bfc06c84e31d22 0x27f40b186790e86 0x1bd439787311646 0x1c5c4dd88870df2) (w 0x1a943e644e3800e 0x1c6074b678b2a 0x2dc613e85c896d3 0x2faa5c5c3f3177d)) (q (w 0x3a45f086f916de 0x28522c6c58d0be6 0x1ed40c1476b8ed6 0x19e469e89c69727) (w 0x120c687873b0dea 0xdac15687808e77 0x99e3ad8d5b04ce 0x3b423d8f8b1a79)))) (q (q (q (w 0x93415683b881db 0x1b4c41789c504ce 0x27f42418b230e76 0x57c0fc8dfa849b) (w 0xab410187a301a6 0x71e1bc81c68407 0x51e13e86d5028d 0x2dc2133cb231c3d)) (q (w 0x36d409347818daa 0x2c8c4fe838b1c3e 0x1e8e2e486cd135e 0xc4468b81710dc5) (w 0xa6c3d946e387e6 0x2dfa3d9ca69001e 0x21543d949c78b26 0x11c1a682488f67))) (q (q (w 0x2dc66678992808f 0x2e5602e85b90305 0x1a3a5cdc6b311e9 0xa644f44ba18cce) (w 0x23147d688ec93d3 0x16fc64e48c591ce 0x16d44e88a3691cf 0x2efe2da8cba9747)) (q (w 0x1c342c38c7d17a9 0x4947634bcf86c2 0x1d6c3c84bd19a46 0x29e407582690686) (w 0xe341c5845708b2 0x5ec02e896681d7 0x1c6408e81f70b06 0x204c443882508b2)))))) (q (q (q (q (q (w 0x1fbc4df89af13da 0x23d45e788bf0e1a 0x29e23c8c36114c6 0x27b44e98825025a) (w 0x262a5edc8851122 0xd84092838b136a 0x1dfc194800e936b 0x27445d1874b0e8e)) (q (w 0xd3a194c6a300ba 0x115c22c833b012e 0x27b44128b33025a 0x2f864df88130fde) (w 0x2f8e3838dad16d9 0x1a325f6c33f08ad 0xb045f0468d9e1e 0x1224333868c97c3))) (q (q (w 0x1a8c3898f21132e 0x25cc4b38be10d1b 0x1c5c2b985790b06 0x30dc486870d0e32) (w 0xd3a5f0c9af110e 0x234164833b03c2 0x2094599845708b2 0x264c0ab89490fb6)) (q (w 0x204c3f789ed1512 0x1c6438b89bf113a 0x2fbe4d788870e1a 0x2fde154811d16d1) (w 0x3a6c6b38bf990ee 0x2ff64be8cb10d56 0x155a5fccbf91555 0x25cc45f852701f2)))) (q (q (q (w 0x2fe44b3858f0b36 0x24342b98c410cce 0x2ff447a86a312fa 0x55c4a48be10ae6) (w 0x1c6438b87ef13da 0x204c4d788870e1a 0x2fe20abc9bf113a 0x1a8c3eb84a3199a)) (q (w 0x300c0ab8b469807 0x1fbc4f6890d17de 0x15cc38b8be112fa 0x26bc443870d0e32) (w 0xa2c07c855882af 0x2c623fcc7f90912 0x268409e800f0c6a 0x128c56d813900ba))) (q (q (w 0x22fc29387f91e42 0x16542cc897312ce 0x15cc35181570562 0x2f844be87190e2e) (w 0x1c3438989af110e 0xae45554157921a 0x18c459749a18cd6 0x2aae64087d68c63)) (q (w 0x14bc007848709b9 0x128c2b489a10a5a 0x1a8c3898f210fae 0x18de31b88be890f) (w 0x1f5c24385ad0b3e 0x3c0b98c98890f 0x634027822705ea 0x13e02e87db06aa))))) (q (q (q (q (w 0x11640e4863f15b1 0x1a9455a826d0cea 0x22444e98885108e 0xaa4027418d986e) (w 0x6344a48c411666 0x16fc61b888513da 0x36ec5bb88bf11b6 0x24341b08973000a)) (q (w 0x3c84351898b02ae 0x121c4be87d70e26 0x16e45e788be809f 0x121c4be87d7009e) (w 0x3a040cf8f18809f 0x3441308055001e 0x106c1b089d70716 0x144b9868b11b6))) (q (q (w 0x24d202ac157121a 0x3d43ed844d044e 0x52c316817a831b 0x3c0808079032e) (w 0x1741d8841b031a 0x182426e4197917e 0x134c03985190393 0x1dfc24589cd006a)) (q (w 0x1a7c7dd40738d46 0x221461b851309a2 0xaa40458b3313da 0x14ac0d0863505e2) (w 0x3441308073001e 0x36ec4eb838b12e6 0x22fc02e819711b6 0x24341b08c4100aa)))) (q (q (q (w 0x1c4c79086a302ae 0x13c243897d0fae 0x7bc0fa817a80ab 0xca44b940738c6a) (w 0x30dc48687190af2 0xaa41dc89ed110a 0x1c3402e807305e2 0x25f4351890d06c2)) (q (w 0x2834068809d1326 0x1ce0ab89d904c2 0x25cc0bdcf3d11b5 0x1cc45f80050d16) (w 0x1544a4809d1326 0x3c843eb8487009e 0x13e0ab890d0e26 0x14f202ac45308a1))) (q (q (w 0x1364271404f809e 0x28dc7d1800e80e7 0x17ec3ad85b5048a 0x65e3a1884b0bc6) (w 0x68648686cb1415 0x5c4be814f1e29 0x1c6408e85730b06 0x22744f68a6116d2)) (q (w 0x1c340d08197112e 0x22fc4288967121a 0x91c13081570d16 0x13c33682c10ea6) (w 0x264c4e88794832f 0x236c027890d032e 0x2a9474d853c832f 0x6840cb88f48343)))))))) (q (q (q (q (q (q (w 0x98402788db01b2 0x3a040cf401d803a 0x36620d82cd09ba 0x13c06c86a30a79) (w 0x2ac1ae4197921a 0x137437088df1702 0x125403c803505d2 0x65c00e41a18836)) (q (w 0x3a6a00ec26101a2 0x2747924197954a 0x23d4027890d1416 0x744a4853d032e) (w 0x2fa200ec04f04c2 0x741c6419782ae 0x760ab8361032e 0x178c2f9822b1ebd))) (q (q (w 0x3c0298967166e 0x264c4eb818d01a2 0x13c486800b1dca 0x36ec46d8005117e) (w 0x14e0ab801d12e6 0x252404e8ee51325 0x25cc6dd88db00a6 0x24340ab804f003a)) (q (w 0x1a8c66c8ba0803b 0xd2c1a18760809f 0x32ec2df851680a7 0x65e137895482af) (w 0x91e11a85130cb5 0x1f6c2b742e996aa 0x28a465d832996aa 0x31a47cf855c86bb)))) (q (q (q (w 0x13462258936889b 0x10d226cca890e95 0x24dc3ed801d0622 0x163c4b382e9048e) (w 0x187c46d8c210ae6 0x22fc22983870bc6 0xd7221ac4d9000a 0x36ec5ed44e38b52)) (q (w 0x22445228005003a 0x146600385790e32 0x24340c283130801 0x3bc46d843303aa) (w 0xd8c50689d901a2 0x112c5aa8949014a 0x7dc32c8519126e 0x2214402845908ae))) (q (q (w 0x1c644488a4513a6 0x138c4be80070af2 0x136400288bf08a6 0x17746444313886a) (w 0x252450689d901a2 0x10cc77283870896 0x100600e8937121a 0xc4c715807111b5)) (q (w 0x1d6c02984568867 0x25244ec8d7104d2 0x3f247c48433083e 0x236c4e98a450802) (w 0xc4c1588e2b1122 0xc4e00288bf000e 0x3c44fe85391379 0x1c38c8ad7110e))))) (q (q (q (q (w 0x259a200c73306c6 0x10042b9858f05d2 0x24dc00288bf048a 0x264c003840b003a) (w 0x99445d42e98626 0x15e438c84011122 0x20e474d813912fa 0x1c07a81b111ea)) (q (w 0x73c46d8005117e 0xd8c18989930e66 0x27f4332885681eb 0x17f42f5887b148a) (w 0x2214448888701ba 0x1c6456b8b250802 0xd8c00385790a3a 0x99618989930e66))) (q (q (w 0xba4007804d16a9 0xd8c39981cf11b6 0x1c20585a901ea 0x25f409f83131326) (w 0x22fc00e893704ca 0x74268404d800a 0x1340e7c94901eb 0x162c2f98b24809b)) (q (w 0x1bda132c3131326 0x2914174c9fd166a 0xbc2200c891110e 0x23d4171805d17da) (w 0x2fa463680d104c2 0x112c49b836113ae 0x259c2b987170d46 0x1c20087190b1e)))) (q (q (q (w 0x1445f82650456 0x228c4e9889713da 0x264c0268b350dee 0x77c07542e38626) (w 0xb8c4a483630e66 0x225c451880513a6 0x1347c48b350dee 0x1413283131326)) (q (w 0x328c490865c81d7 0x178c36587fb027e 0x281459e89bd126e 0x259c2b987170d46) (w 0x1c642bc897d0b1e 0x264c003804d0802 0x22fc132822b0626 0x204c3f789ed000a))) (q (q (w 0x99607589bf113a 0x2ff4243866d0d59 0x9944a4844b126e 0x27b444e86f7100e) (w 0x1c5c07587ef137e 0x15e44be858f0ae6 0x1c02684010e32 0x1a52075c3131326)) (q (w 0x11b457f86cb0fca 0x26fc00a88f5113a 0x24dc6dd8bfd090e 0x17943fe89490896) (w 0x236c30080ef1e06 0x15e44be8c7501d6 0x1c5c38c86a30ae6 0xc4c4c9804d0802)))))) (q (q (q (q (q (w 0x560038005117e 0x6a2026c61509b9 0x1c2429580eb934a 0x16d44cb8aa50cce) (w 0x6c18383208353 0x11f43f0838f0006 0x207c41a8afd1026 0x180c3fa89bf011e)) (q (w 0x3a94510827d1096 0x2f8c0d4898b0ff6 0x544b9809d1292 0xc4421d8361094e) (w 0x17bc2298739070e 0xe00e8e0f11b6 0x29144da8c6d11e9 0x25cc00e80031146))) (q (q (w 0x332447a4003802a 0x117a132c9d30353 0xcfc66183230366 0xbd44c587fb04c2) (w 0xf7415d8afb169e 0x29144e9826500ba 0x1c5c35188a30f86 0x6ce003889d14c2)) (q (w 0x38d41488283001d 0x1a8c02e83dd169e 0x6cc486868d0507 0x1c44e8a610e2e) (w 0x236c00a89730b6a 0x3caa0d9c003126e 0xa463fc828b053e 0x262c7908a070e2d)))) (q (q (q (w 0xa7e47a80070e26 0xa4655286b10521 0xa2c71780f90785 0xb8e00a897304c2) (w 0x25cc2da8291053d 0x1ca17ac8db002a 0x29146e1827f04da 0x1ce00387171122)) (q (w 0x1cc4c5829310a1 0x25cc48682f50506 0xc49b88db002a 0x17457d42f58366) (w 0xc4e4de8e84860f 0xc4a1e1c3070ff6 0x1c5c3518b630d96 0x99414f88910912))) (q (q (w 0x24dc0d982f50786 0x25cc00388db0006 0x2bd47114003802a 0x1c38988f51e42) (w 0x9f404741b39316 0xf7449b801d0ff6 0x11b44c581b311ce 0x8ac0828e5d1e9e)) (q (w 0x25cc2da80030c32 0x3d7c4a44003802a 0x174430c822b020a 0x221c4fe807311b6) (w 0x1f5c3c08717121a 0x544b980071316 0x1432039c00312ce 0x8d459542f587ba))))) (q (q (q (w 0x1cc2da88d88627 0x7221e1c01512e6 0x10064b981c98c2a 0x12947544433802a) (w 0xf741be82b71626 0x25f45b68aa2886b 0x224c04e85831292 0x3443348435126e)) (q (w 0x3e8c51b83c3001e 0x259c2da87130866 0x544b980730006 0x10ce636801c8787) (w 0x16d430c810511b1 0x1b2c1718692886b 0x76213ac2751096 0x20c384852b0a9a))) (q (w 0x236c3338275092a 0x24dc132890d086a 0x221c52289fd0866 0x23d474d87171122) (w 0x16d400180730786 0xe00a8973000e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,113650464588117320581734455),(1,5645266703035440570421),(2,5704785945),(3,974901),(5,102815948365981),(6,810742502202318995),(9,2190757759250105664670738095087644),(10,66526158266421),(11,125907236135081),(14,544971292731154476),(16,169329421623301),(17,124259512262803),(18,574473397201542202148795908182),(20,4706063786954326470570747131904133),(22,125357748953229),(25,117110270763165),(28,3449173),(29,4464643538976615276585),(30,8154023897059201384501),(35,732891939054826204498636382225),(38,121510666346592),(39,1139536614437191785),(41,1783461189855322142),(42,102266796490817),(47,99516876611628),(48,574464631308560197744541761668),(49,4612140917727840018473),(53,17946403570428333224464582416668008473),(55,1581110),(56,16980082845),(59,15385147564608570368041),(62,2810209715104812892140836472701421534626128005),(63,626434234238332274973526794260),(65,12282388612),(66,4612231018860734251067),(67,222654191878160),(71,37782916814578032423903268),(77,58488181990142461647066170787612704800),(78,4612230989720387510325),(79,70124486732194071404748941),(81,9297978762851137363993),(84,9187293795359009251476),(86,4612235524109629194295),(92,1134973081157435417),(93,1022658469701064707502051336229),(95,3726625148993387438105),(97,477897147441575260404673323061),(100,4612231007314519793693),(103,4464643538975810011172),(108,574473397090744628722795782292),(117,539798683541831706297347834002),(118,7221379649562506696173298448048133),(121,25388696716618210033680388),(122,842239655134273580),(124,117108861247637),(125,309515538777264968922904731673),(134,4464548944141980303385),(138,117110136389781),(140,1531968),(141,8560320698775009566884),(143,4612235524110300225621),(146,1387164214258737197),(147,14611532742962956738636),(151,4464508418342739378208),(153,1031441425207042221),(154,4624845003556936266237876657873032),(156,118210990121107),(157,6899906537418279641241),(160,99516876472364),(162,100066363891861),(163,309521583554027071049585500185),(167,120411020517526),(168,4612235524109360660568),(169,400856104655298585),(170,37782916796572980434305056),(171,66498631736649710384054368),(172,527417166975350715090345664537),(177,544992733073653780),(179,1139528917520195737),(183,109961968525449),(189,139102516518940),(195,84628386437704854328713224),(198,842268248611430547),(199,196266382737444),(201,136903493492920),(202,842268248611373188),(203,36573252999091418627940393),(204,309521886523486862689465729053),(207,8117553784117240504468),(208,38053472008014293418654931751623884933),(210,8154447272264659714180),(212,175933135265837),(213,7859155248048000762003),(215,13909408048055239270455),(216,6752269525636653154451),(217,1026913082137935925),(219,3514653),(220,963871487609299096),(221,25691703047370651400871958),(224,6863008549520194969746),(225,107599010086637867270250537),(226,6936816843775835070807063835033616),(227,124259243827347),(228,14832803936),(230,164384102629452),(231,544971292932481068),(232,136904768659552),(239,96725650673923516201844767),(241,96717607771910188025741336),(243,126035128867289459990429732),(244,1396168114978594847),(248,824258249557876886),(255,12214247475),(257,381130873575051144230966258209465569443844),(260,1441187617906597905),(262,1121517267924459716),(266,6752301057431852834969),(267,130307430506668),(269,307644838346153365677445880116340106682423),(270,12953329821),(271,88521357631584),(273,65289853472984818926297241),(274,12953329760),(277,88521223381088),(279,88521223315552),(280,106113677893728),(281,7674714822310257369228),(282,88520954880096),(283,106113677860960),(284,106113677795424),(285,66497856896837970941870227),(286,864779649611399265),(287,216061149134924),(288,7084274890716094791777),(289,1237136),(291,972888030699462752),(292,89464348029142593159110664),(294,38093843208603221235298223706137040377829551915012),(295,563017030878896160),(296,124825206662251983023669283),(297,584376917884760125819025006612),(298,124258908168355),(300,869297544769118365),(301,8560158544446727987336),(305,89464347821974261319671843),(307,126041880357604387694485540),(309,567608602404690197668475052486980079558685),(312,4612235524110300315736),(320,139103590629564),(321,64382716309850485700108393),(324,815242252062326828),(328,8449581680389965324441),(330,309515538777251454825487736857),(335,8412471971076551122973),(339,136904768659655),(341,206721139023960),(344,1693419988264427605),(346,1992455546986249306128),(351,8560307172580884021413),(353,1950094376470749225),(354,421996660355358394052522362193109764456468),(358,8560320691627646886052),(360,139102919295133),(361,13872496543862459277337),(362,89464347790447414392070149),(364,26599578012717786016718868),(366,113643491687321268010688537),(371,207264451928089),(372,15385971734884177584173),(373,65975060070425),(378,8449568158045003128985),(381,52174673558427725714591218487381008421),(384,12986944727638819987479),(385,968389382096068758),(387,1031434827868741785),(389,545000432607961113),(393,10805780576),(394,2398342471100536168473),(395,113945870477463641831833616),(396,15054241089929949388845),(398,13134563722822712401961),(403,12544348967910376710169),(404,12886220944),(405,136903761911904),(407,76170886956420410264330404),(408,8707705475438841536675),(409,139103590629589),(411,584364524439556024235174633618),(414,4612231009513542885417),(423,1807988108998335512592),(424,2361403943108284235792),(428,7969862727489610219665),(430,120960776142944),(440,1062949029472403528),(445,7859155249146438557843),(448,14094393507),(449,544988885588303897),(452,1062977070777671843),(455,175926222905389),(466,11363649243207575085076),(473,37782916796574630708224025),(474,1697904891965882393),(475,959382731590189211),(479,1031424932129874068),(480,299617156656059790017484439577),(482,71335072956957909446852756),(483,1387164214527172653),(484,13909313461468149473316),(486,66498890031627179731992724),(487,1026930674324283433),(495,990910679707459765),(506,1139547610292060313),(512,14831845460),(515,309521886043754414385807261716),(516,8783315866872827332288973847830564),(517,4612231018859996028987),(520,139104127525021),(536,15385147558010628513812),(537,11363739320697814949929),(543,1139516820744904867),(545,12953510032),(548,12550856848),(550,1139531666501050516),(557,139102986346653),(577,1711436585059000412),(578,129757741686985),(579,1026938920661491777),(587,76473118411316372855619747),(589,11437512780695071825939),(597,869295895300382880),(598,59152755433120743936193198454640623620),(599,36573585112554985096347657),(600,65288783422208707308732549),(601,118210990366873),(608,119311374540937),(609,56826302738953347508895890),(610,136904567070873),(611,4381532852986414218824968510939234),(612,136903493329049),(613,8375812721243422630089),(614,65289410742128094764662880),(615,37783396461468940560162852),(616,1531958),(618,117655865073689),(620,16980082784),(624,309521885785522502704942096409),(625,990910128407650400),(627,881503981245039526144649830436),(629,846776247359135892),(631,118761014427744),(633,114912388055181),(636,959366238043398301),(640,8707854114569657548940),(641,120957017260113),(643,106389051208817216156344337),(644,4612231007312975994905),(645,66497856869815823421825164),(647,114912724066400),(648,139102919237789),(649,114912455172192),(650,114912656949345),(657,102762089264516543759458309),(658,3911101602428839280644),(665,37783396506504936565465117),(667,37783433323428041223381033),(671,1031441426146566240),(674,120410818715802),(677,51509978307092269850572739081467461636),(688,36573732681992429199761428),(690,846786653429897554816791683091),(691,119311173222599),(694,70126147015730145602445445),(696,84628386433217749590450201),(699,12544200349122673844244),(704,92363339210797),(710,37782916796572979628900377),(718,119311441764448),(722,119311441666144),(723,136903762042976),(724,119311441272928),(725,8449599696438547423365),(728,119311307448416),(729,824258248953725061),(730,119311307055200),(734,136903761928288),(735,119310501748832),(736,136903761535072),(738,9150562459341049888865),(739,8006850814871858249825),(740,4612172464368526991396),(741,9150562458240732561505),(743,36573252963065920345186329),(745,589386341256043423616385643722413902561284),(746,544992735422586928),(747,8437938008136792852718887415758936),(748,7221379648655332684584615657373716),(751,124259512238235),(754,563000534916046868),(759,208915598630941),(760,93699646983232286051598361),(764,1121522214787023001),(767,9187509989583680209028),(770,32040076413534074370097180),(771,563003284097818653),(772,121510733455456),(773,139103053766752),(774,121510732996704),(779,30528070435645666550423577),(780,121510330343520),(781,139103053652064),(782,121509793472608),(783,139103053258848),(787,26296534919090384597655577),(788,37783396371386499431022637),(789,8154442781860312612961),(790,10805813401),(791,9298154428527721807969),(792,574472792738641408632747737239),(793,7140254967139149950700523096711237),(794,97318390276254),(795,14228324417),(796,792313664997619406184848277520),(798,1139532208202743836),(800,55617340025843423485517960),(801,207261498900500),(802,8707894651365021622436),(803,15168323635),(804,12986944727088527310875),(805,12986944728738331762705),(807,2398315445104255696916),(808,1499200),(809,120960776274016),(810,1139510223138267289),(811,1139529467276394644),(812,120960239009888),(813,118761215754336),(814,990910679237263456),(823,544983937785978912),(834,93393504530379916156772393),(836,13909331477518141374532),(837,1387138925356883993),(846,100617462030486),(859,959369537115234473),(861,1031441426750562473),(862,117659824758903),(864,391843407708004377),(865,66498779238551853317988485),(866,4612231011161266937911),(867,1387210952025743396),(868,12544200349122673451028),(877,846777897163497625),(881,9187455935941516304537),(882,309521885785527021149855522857),(883,76171071239188824028635284),(888,68311171798757271137452195),(894,129757741392036),(896,228704928669721),(904,933444572279714365328356245529),(910,1032473428561996332260836057124),(912,616562451879706345881340280994),(916,136903627710648),(917,69218862265128575325905029),(918,7416419872882549883033),(922,544750443698901163755055513732),(923,64382236712511820130320531),(925,517288350901207520161416034507152096043026),(936,14020088513050138288157),(938,1121496924677243028),(939,216056316706820),(940,1396233535920422937),(941,218255339962372),(942,169328347652115),(943,208923115102267),(944,217706389553168),(945,1387141124380196884),(946,224852409729028),(947,7221065244830796495382119323508772),(948,5497692750447240814677),(949,2535568626940742411777438338326564),(950,7859159752747676672157),(951,3481897),(952,4538367472023697268772),(953,3547417),(954,58492035665299827319294999847390879761),(955,14500537022695069630468),(956,3252489),(957,29319697991322303774007304),(958,837767947586076827),(959,990909029500002437),(960,563007134804385837),(961,215507366297616),(962,136903493353568),(963,220455168622608),(964,12544177830023884120084),(965,224853215133712),(966,3514697),(967,14648101958739508273170),(968,6267799402360057274934479645220909),(969,972895730502394003),(972,990912329042010260),(973,125906229436562),(974,37783396429922298933616672),(976,940872213290194394525817094160),(977,8458074321168365901028926635286564),(978,26598323611591230288461832),(979,13872496543862660702233),(980,136904567169193),(981,96717976715812607380430893),(982,9335083942723179487385),(983,52174673558427725714591216836771282962),(984,8707908163813708046537),(985,959370087072440493),(986,12953329817),(987,968384433957970073),(988,408356786708674301568382375699105685045252),(989,102764192359980730937942098),(991,75264081834669510554468520),(992,3416379),(993,3547437),(994,3547433),(995,4464548961735173136416),(996,1022569000003632902621381337123),(997,3252519),(998,37783433413511579918106712),(1000,17946687563785328159506962974660304904),(1001,940872212109508208661860032542),(1002,12544222869320035377172),(1003,125357748330601),(1004,693278159549389463959103520788),(1005,1532048),(1006,84628054184644544429211665),(1009,6936791021115491426437),(1011,93696104699460626340290579),(1012,324298208920715280),(1013,1391678813230604375),(1014,8117540287063193190533),(1016,12544222867120810532893),(1017,207266331328604),(1021,125352715067437),(1023,103367511405016791560798230),(1025,4706086069572802265091030636732452),(1026,3383611),(1029,990910129816936596),(1030,56830176134682654428045087389484523540),(1035,176479737397336),(1036,819721658540924948),(1037,25390246441303525124358148),(1038,70126146975193350909665413),(1039,3252549),(1042,170427993726998),(1044,8707894651364685750405),(1045,118761685950665),(1046,208915598639155),(1047,217710416576588),(1048,8560113501852042182789),(1049,990909029164671124),(1050,224307486343244),(1051,3911115112128210075664),(1054,963853891261898837),(1055,1441187617906696224),(1056,31434469602905265302405128),(1057,968391031363395737),(1059,3383639),(1063,139102986444987),(1064,8449568162991865888921),(1066,846777897163530403),(1068,7859155233203050152083),(1069,812120101089506725772310880273),(1071,13023797650400015990792),(1072,3514721),(1073,66801010733993954571919496),(1075,250085953230147709618180325384),(1076,3449189),(1077,126035128777207018860814356),(1078,117108861280405),(1080,1067470223769706644),(1081,218256615301124),(1082,15975173134247400906777),(1083,118761685852310),(1084,37782769240638636752740393),(1085,15237560108916392214578),(1086,963880281621602393),(1087,136904567349449),(1088,30240126713876),(1089,7121289988699245977733),(1092,959369537115234437),(1093,1139511872942612643),(1094,36574359961388218787110948),(1097,1116992769052024852),(1098,13872496543861385535529),(1100,7708107968794513465291524056358941),(1101,94912114086816707875545129),(1103,36573843348955968313925668),(1106,869295895300251795),(1109,309521886523486862688861724701),(1112,139101174407261),(1113,37783396506507135588933683),(1118,13909408034862643454020),(1122,55617266180278545673420828),(1123,2535603290470878943056946906439748),(1124,136903627563161),(1125,7707882690307532032794962535882874),(1126,250093207596888775321025060889),(1128,13872496543862459400233),(1129,93095110232458807612948508),(1131,1860053720273141802),(1134,102266795630643),(1135,71334482607099954548801669),(1136,136904567193764),(1139,60755311598650549368684640),(1144,12013478007),(1145,299617156803692288304012959785),(1149,37783396366882899803652125),(1150,524346),(1151,4612231018860734324821),(1152,119311307055190),(1153,8043627195683594150051),(1154,7121289988698507780228),(1155,103370574064449628414599193),(1156,99135754568056224639819793),(1157,1026926830060150829),(1159,869295894494945324),(1160,16711622825),(1162,136904768676041),(1167,16711753881),(1170,51511499777524971436995572602646183956),(1172,175926222774301),(1177,14094360739),(1183,136904768495799),(1184,3209999211443603578900),(1185,8449626716386238996644),(1186,968391031967522966),(1187,7933059319583089041556),(1189,1391660117573165081),(1193,1031424932129742981),(1198,15369650354),(1199,299612925157436709688140177437),(1201,1693419985244069913),(1202,14094319715),(1207,139103523274797),(1208,1139536063003795501),(1210,92916786143257),(1212,8560320693827207323829),(1217,17174696153585400665661545812768036687495945199624),(1218,8117504251668567629920),(1219,7859159754946498633891),(1220,2535603289261842384427231020949533),(1222,1581114),(1227,8449595192838920413280),(1228,963853891261964377),(1229,106389051204313617468227613),(1230,103374594995274042564861983),(1231,16980353181),(1232,1044953324540207267),(1233,6789163013784072274053),(1235,8449581680390569140357),(1236,99517145063570),(1237,12953034875),(1238,75264081834659613808853145),(1239,3416373),(1240,3088693),(1241,1121513417821560985),(1243,1031442526463631538),(1244,69218825421186621683056793),(1245,4612235524110300315752),(1246,208915598770235),(1247,3449141),(1248,139104060186805),(1249,136903762026592),(1250,3911115109376611991556),(1251,1693419986049490969),(1252,105565600006289),(1253,3416405),(1255,1031427131354554525),(1256,16980353237),(1257,3547457),(1258,238048629882912),(1259,169328482099220),(1260,169328750534692),(1261,3481957),(1262,70124486732194071404814481),(1263,4538385488073688784932),(1264,8449568162992671105172),(1265,136901546942560),(1266,12544200349672429264915),(1267,84628386424220445135052825),(1268,1031448572972048517),(1269,545000433077723168),(1270,3383607),(1271,7416419872882415657113),(1272,16711590057),(1273,124259512311955),(1274,136904768413877),(1275,37178933551661625973080100),(1276,869294245227552916),(1277,136903493345433),(1278,3416445),(1279,824258248953856148),(1280,4612235510914415599641),(1281,120411020501088),(1282,63145956778169798496904768084127473719),(1284,8449631219985866236036),(1286,169328750534676),(1287,3514709),(1288,3121461),(1289,9187455939787927240776),(1290,1387164214258737193),(1291,7969961830873889579161),(1292,139103590523081),(1293,4464643538976615301152),(1294,136903627571296),(1295,1121514517668733024),(1296,1387164214124494893),(1297,1387137825644060713),(1298,16711868617),(1299,4464643547772708323360),(1300,120960775757920),(1301,55616823408919120069165201),(1302,139104060088493),(1303,217903139613466025860607934472),(1304,1711453628697362517),(1305,70126147164364328548991108),(1306,7896107249999589056584),(1307,990910679572750483),(1308,30528587061584316315639828),(1309,129757741752521),(1310,68916889258322026468835528),(1311,119861063262405),(1312,2048741264040418498981349084528648),(1313,118761685950662),(1314,3547445),(1315,238054267068466),(1316,89464237222574612355031048),(1317,1031423831812808851),(1318,118211594494048),(1319,16980082797),(1320,972888033383817312),(1321,3449143),(1322,869298094524932192),(1323,129757741392035),(1324,100065961246871),(1325,58337460013466681006563349),(1326,846776246755033220),(1327,309521584181288440346236641309),(1328,3449209),(1329,292763116193030185),(1330,10201243713),(1331,8117540287063797440674),(1332,959370087072440467),(1333,228702781046816),(1334,990912329042010308),(1335,209461327560736),(1336,16711983288),(1337,110511523045513),(1338,139102516641949),(1339,16980287676),(1340,96717607636791203014606872),(1341,125908175700131),(1342,8560320693827207323812),(1343,10805813344),(1344,138554371711148),(1345,3911115109377417396240),(1346,1067474071724490848),(1347,26598397412078324008796180),(1348,16980353120),(1349,136903627808952),(1350,16711983320),(1351,136903694672053),(1352,136902688022681),(1353,21476155457),(1354,9187509989582472282265),(1355,344404307581064233851292830727154263425170),(1356,1121499673590669476),(1357,1535794001306517592),(1358,8449514108801221181593),(1359,977391630326628438),(1360,8560320698775009304709),(1361,124259244089522),(1362,125908377215140),(1363,136901345615968),(1364,1139531116543770772),(1365,8412688193342661402729),(1366,14832345184),(1367,869297544769216676),(1368,3219755),(1369,15906611418),(1371,11843354688057827164196),(1372,7859159751647628124313),(1373,139102986444981),(1374,178677753790540),(1375,32039855012065095822385156),(1376,9334921795542260678804),(1377,1139527817404907668),(1378,65288783476246955034738784),(1379,124258908299445),(1380,1031427681110368409),(1381,139102986395805),(1382,563009331411771440),(1383,169878908960800),(1384,75264081857194104687231072),(1385,1139532212229275676),(1386,8560307172580884021410),(1387,544983936980631572),(1388,544986138285875268),(1389,972895731106521238),(1390,64382716314343088936083592),(1391,1031430430157873305),(1392,36574359943366671304376340),(1393,1391648022005620768),(1394,139101174472732),(1395,139103590326445),(1396,881488572200419183259267137589),(1397,3219739),(1398,139102516633757),(1399,3416365),(1400,8412670170687277965337),(1401,8117504246720295780448),(1403,13872496536165609447479),(1404,2398315446753187594260),(1406,3481901),(1408,125908511432870),(1409,16712015944),(1410,97318120980524),(1411,869298094323474579),(1412,846777897163366547),(1413,6936804533562902782084),(1414,1121514518809722976),(1415,1693419987324706841),(1416,139103590424749),(1417,7932928714643804045465),(1418,1031427681110368419),(1419,92919940923524),(1421,37783433323401100503883788),(1422,972894630654935187),(1423,846777897163497635),(1424,1044961018973954181),(1425,3416421),(1427,118211594469399),(1428,828762948092846230),(1430,1031424931324436630),(1432,1387141124380270633),(1433,170427993727014),(1436,545000432003981360),(1437,20828773647193616740343593013083842280780309536797),(1438,208915598639163),(1439,1711436583582261277),(1440,14020088505352818696221),(1441,8560320698774203957381),(1442,3088681),(1444,299617156656059788919784898580),(1445,3514649),(1446,1139510223138218132),(1448,139103792046285),(1449,139102986444828),(1450,1499280),(1451,16980475997),(1452,228706539470903),(1453,3416349),(1454,6789163018732612681833),(1455,3210026235240525332505),(1456,139102919499930),(1457,129757943210180),(1458,954852741670437013),(1459,309521886523486861040198320201),(1460,1396146124611698710),(1461,139102516682909),(1462,12550824068),(1463,1535756613347213332),(1464,103914385932340),(1465,36573843362444225194147860),(1466,119859250946199),(1468,11437512782895236112425),(1469,8560118009301034098824),(1470,1581200),(1471,206716306915383),(1473,8052849504587070771455789512204306),(1474,1139540462862344373),(1475,1387164214527172649),(1476,972878684850667668),(1477,136902688120985),(1478,84628054328766330044620820),(1479,84627943648301887787311124),(1480,136905037226148),(1481,7969862735735947427976),(1482,64382716314351885700243604),(1483,136903627645081),(1484,102762421346446116274118676),(1485,15638241320),(1486,7221379649562506678158901750562836),(1487,102762421346442267177951261),(1488,129757943210148),(1489,1139527813981954144),(1490,2048741269480400219812491260272662),(1491,175926222757913),(1492,968375087236694163),(1493,36573252999098015563456544),(1494,1031448573240443021),(1495,8449455562006669402260),(1496,8449478083853298319529),(1497,4464580490782332067860),(1498,36573843362462368478339104),(1499,7969961814929762885780),(1500,1855549574849822808),(1501,169882935853115),(1502,36573843403005761583185949),(1503,990909026748538976),(1504,206716307046455),(1505,869294245496037524),(1506,16711876809),(1507,4464580488581161066532),(1508,7859159753297432559769),(1509,1139547059998621724),(1510,136903493427353),(1511,544983387359059993),(1512,11364333890417566605365),(1513,106114751766686),(1514,1396163716932059161),(1515,7896035226495780937880),(1516,15532644956004581916740),(1518,309521886043754414385807376404),(1519,15385147560757058314260),(1522,1693419986854944809),(1523,16624427273292065200537604),(1524,169328482099236),(1525,12544339963460102823956),(1528,26296534919090384597680153),(1529,102763306790159455309414420),(1530,13909408037062270689353),(1531,1396207703839662133),(1532,767592950393374635976808652853),(1533,1711436584387780667),(1535,1139536614571483293),(1536,65289853454972069885542548),(1538,545000432003981344),(1541,27917819952),(1542,1387141124380139545),(1548,1711436585864273949),(1549,1711436584387567645),(1551,69218973125754597615673480),(1557,11474271148208413655048),(1558,217903743080170592250078871560),(1559,842272647731716245),(1560,16980271292),(1561,14094319779),(1562,84628054247692739853574152),(1563,206716306989143),(1564,68915524019091294072545385),(1565,84628054391824420939399176),(1567,66497856833785376866992273),(1568,102815948415139),(1570,36573843421020160629440532),(1572,13872496543861586862121),(1573,139103590588621),(1575,4612235524110300184664),(1576,175933403701289),(1577,9335119975916029411356),(1578,102762273731957281458987028),(1583,7969952807180618244249),(1584,12953460905),(1585,15385147558010628513860),(1586,13909408032113864384580),(1587,1117009262330716247),(1588,1139531116745236628),(1589,106114751733918),(1590,1387138925357015081),(1591,1139541012684046364),(1592,918828893057810573),(1593,4612231018860734382172),(1595,107598235323379625314517013),(1596,55616823422429918951276677),(1597,544992733207896084),(1601,12483272827),(1602,4464566977782278955049),(1603,7121289985950198505625),(1604,125356406538277),(1606,117659958976631),(1607,37783396461468940426248280),(1609,954846692007223385),(1611,139102515462172),(1613,59157542089216054855065195877501272085),(1615,4612122914324446879769),(1616,1032473428561955796012945801221),(1619,107605761626497342771732516),(1620,8449410519962276364451),(1624,125352446599209),(1625,99516675235989),(1626,89464347821972611783745544),(1628,136901613322292),(1629,120960775880800),(1630,12544222866021097381913),(1631,2393542236975084175330592359088136),(1632,136903694753973),(1633,1387164214124453908),(1635,30528955996465789566951449),(1636,175926222889001),(1642,136903694672025),(1643,107598382910851810972770345),(1644,139104127590618),(1647,20737171488),(1648,14362288247),(1649,16980328636),(1652,1139536614236266697),(1653,139100905906204),(1654,25692367130161153571029017),(1655,6936804533563640979589),(1656,4612140924325849374761),(1657,37783433336941040000933929),(1658,29016581061176261829951504),(1659,12544213862120780636180),(1660,175926222905385),(1662,12544182333624451440660),(1664,139104127131748),(1665,614076294861681134167680811156),(1666,869298094457921684),(1667,89464347903035205851840537),(1669,175928370536477),(1671,13134568226422339739683),(1672,819754096349077556),(1673,139100905971740),(1674,139102986346524),(1675,1121502422235455648),(1676,139104127500461),(1678,68916741670855888258506900),(1679,84628054184644544429195281),(1680,89464347776934416151093256),(1681,139104127500388),(1682,238048629858345),(1683,175928370536473),(1684,972895731307454518),(1685,4612172457769041264672),(1686,5030513007506928803144281770623124),(1687,7859155248048000762009),(1688,8449455562006669197458),(1690,89464348029139843910148101),(1691,767558489697981452629196275716),(1692,124259512541362),(1693,25300574256),(1695,824258248752439446),(1696,84628054184646193965113349),(1697,99517816127620),(1700,84628386437721347741392904),(1701,76472970796833586428920008),(1702,103915996815404),(1703,103915995889692),(1706,3969995450128760450332245769810732243763740676),(1709,3726688208735562776580),(1710,14020912673430744506413),(1711,11437512782895235981337),(1712,842274297536159913),(1713,136903627808966),(1714,1121499123700572329),(1715,125905222156360),(1716,1581073),(1717,13134568228071808999492),(1719,176480005865580),(1720,175928370536479),(1721,69218973125745250625945748),(1722,8449478083853298245780),(1723,36573843402999164513419293),(1724,990910679572963476),(1725,125907370320038),(1726,990912328639078547),(1727,1139536064815923381),(1728,767549120522879439253427847172),(1731,9335083931726721204393),(1736,1139513522411446420),(1739,2393542227302386202213211216969736),(1741,11806353092075116109849),(1742,1441205211434975257),(1743,16980222140),(1745,16711852233),(1746,16711614633),(1747,208915598696540),(1748,93694813427370517996896260),(1749,84628386370166254490329113),(1750,959382182840967301),(1751,828761848245592211),(1753,990910679707459780),(1755,103367511432038939215175750),(1756,176479871082532),(1757,1387155418165714973),(1762,1711436585126092892),(1763,136904567087273),(1765,1139536613296480429),(1767,1788098380413829145),(1769,26598766346961997491544072),(1770,32040113316027771239383056),(1771,1441205211434917905),(1772,37782658542155949037494313),(1773,14611532742964030554209),(1774,1693419988264427545),(1775,208915598680155),(1776,136904566972569),(1777,65289853441461269392728214),(1778,1711436585126076507),(1780,28186255408),(1781,1769961385082691605),(1782,84628054391824421409202184),(1785,6937351642939786918200585111257110),(1789,16624242828372074685399044),(1790,1765463836863447070),(1793,970648358311143152312474206230),(1795,563003285439946777),(1799,208915598762029),(1801,16711688361),(1803,1396163716932083737),(1804,8449577170191993077922),(1805,107598382910851808959569961),(1807,107605761608481292780216356),(1808,75264081843683307013193896),(1811,7969822199491010396296),(1813,544988886930464797),(1814,842274297536028825),(1815,14020912673430140526628),(1816,32946327961800136819097604),(1817,4612231007312170688537),(1820,36573991008492346287743012),(1821,1031427131153162388),(1822,4464580488581026824228),(1823,36573991008492346287759396),(1824,208915598762085),(1826,136903694655641),(1827,36573843380488864300179485),(1828,6715371477258046119973),(1830,84628386370159656816549908),(1831,954846687443263509),(1832,8560118005452542083217),(1834,1693419988264460329),(1838,8117526769666905841817),(1843,815246651652546713),(1845,138551418126390),(1846,1031445275377049801),(1847,846777347407552660),(1852,8560320691625230835845),(1853,7708107968795288341149104558424109),(1855,68916741670855888258367620),(1856,14832803997),(1857,7859263336088862007444),(1858,1499194),(1859,12281946235),(1860,309521886043736399437541646361),(1861,869298094524989597),(1862,2535603289261842402443279603408941),(1864,32040260867454665727688722),(1865,812120101421584147895967424520),(1866,14611532742964030513249),(1867,66497819940297229112336524),(1869,109959283810345),(1870,1135037411917013169),(1872,118761685827763),(1873,7121204404911619604625),(1875,1139531665762648237),(1876,125907370434729),(1878,16980476117),(1879,4381530368342878032642343640907921),(1883,8449581680390569533588),(1885,9187293798107452743828),(1887,815249400431583365),(1889,139104126533676),(1890,1319071),(1891,139104127500332),(1893,139104060399829),(1896,3579060210200035606557),(1898,1387137825308483604),(1899,13135104188313571754085),(1904,1468212514876760087),(1905,37783433260371048564760596),(1907,1711436585126076493),(1908,1711436584656314445),(1909,113944653095951862283403284),(1911,84628386437713650757320721),(1913,8449599694786998206597),(1914,130307430523052),(1915,1032473428561955796012945842181),(1917,154484940767252),(1918,29319144589002841736323097),(1920,846779546632364180),(1923,3726535067105235435561),(1924,136903761911961),(1925,2398315446753187569689),(1927,130307497607341),(1928,125357748199465),(1929,869294244891959449),(1930,125908712857797),(1931,824258248618221716),(1932,66498963701488990584733843),(1934,1031427131354554541),(1935,495231025565569714135125794841),(1936,136354744041577),(1938,130307496837164),(1940,1121496924677242901),(1941,117112149655684),(1942,1031441426817654949),(1943,846777347407585433),(1945,1711436585125912605),(1946,824258249222234265),(1947,391859900516835353),(1948,55616823422429918816935959),(1951,139102986395821),(1952,1139540462862295213),(1953,139104060186811),(1955,12544330956260780974100),(1957,208915598630997),(1959,8449599696438547783828),(1960,103366241099929),(1961,564565343267803087557919940633),(1962,13872496543862660702281),(1964,990912328638898323),(1966,15089675361768039424004),(1967,8117409660681015500948),(1969,990910679573217413),(1976,940872212515399634725365858320),(1977,130307430383661),(1978,12544240881519320178708),(1979,1387155418165714969),(1981,563015381611454496),(1982,103368729025234195102474310),(1983,9798975523),(1986,4464643538976615145497),(1989,12544231877068844466196),(1991,4464508418342605004825),(1993,6936804533563372503186),(1994,842272647731814548),(1995,107599010100150317097787460),(1998,564565947767651419570452988041),(2000,108312969625746),(2004,846777897163456669),(2006,959369537316626589),(2007,8117540287063797285021),(2011,1837537374759501869),(2013,124258908332164),(2014,30528070462662865798299673),(2015,1396163717200535577),(2019,1387155418031357981),(2022,126035128835757664656597069),(2023,1711436584052170797),(2027,11400511223751936237593),(2033,9298154421375527026716),(2036,9334867747945464012841),(2039,544983937114873876),(2041,6896318882398371636432019523182612),(2042,544983937383309332),(2044,554009280526164000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2376025 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9845528e9b13d5 0x544b980070726 0x38410282c1053e 0x15cc2c3802480e7) (w 0x1c5c38c86a31d36 0x1c03989af110e 0xc45f801512e6 0x2a92012c2c1053e)) (q (w 0x2aac60f8d7b05c2 0x25f44b385270946 0x1c642b985870b36 0x274c5d340738e2e) (w 0x23d4039889103b3 0x544b98007004a 0x24da012c003117e 0x9842958be90d76))) (q (q (w 0x99652b86fd001e 0x34426f80d90dd5 0xe2c1c6860504c2 0x1be4398872f1292) (w 0x1b2c3a1873d137a 0x25cc3598e7904ca 0x3d7a06cc8db0e72 0x11241c6822f01a2)) (q (w 0xcda117c73d0df2 0x106c7af8f19043e 0x1b4c41785cd10da 0x310449b822f0d96) (w 0x35744a4890d003a 0x262c388878f1c82 0x29144fe875d01b2 0x1c0398891110e)))) (q (q (q (w 0x236c30c8003117e 0x1ce00a8973004a 0x259c74d8887161d 0x1fec76a8253135e) (w 0x3c335800b121a 0x25cc068810f01fa 0x236c00188bf002a 0x1b2c03988f5004a)) (q (w 0x9d6003803a81b3 0x15cc2cd8f4f12cd 0xc45f87fb04ea 0x25cc01288db0c32) (w 0x3d7a14fc8f5002a 0x36414f890d14fe 0x25cc01288db0c32 0x1c5a06cc073002a))) (q (q (w 0x1c4c58cb10e22 0xb860128003117e 0xb8e295837f0e11 0x6e42ce89b71b65) (w 0xa7c486433786fa 0xcdc007810f1052 0x24dc170866705c6 0x1b2c06c8949013a)) (q (w 0x25cc01288db0c32 0x1cc1fe88f5002a 0x114c3898003070e 0x3c2d885aa81b3) (w 0x24dc17183371d36 0x1c399809d1376 0x25cc01288db0c32 0x1cc1fe88f5002a))))) (q (q (q (q (w 0x114c3898003070e 0x243204ec66701b2 0x10cc5118937045e 0x26ec52289fd0df2) (w 0x1c6474d8891110e 0x186400385730b62 0x544b9802511b6 0x8be06c807311ea)) (q (w 0x243214fcf2b1f5d 0x25f4005858704ea 0x16ac5b68aa3053e 0x199c04e8949045e) (w 0x236c30c8003117e 0x23d400a8973004a 0x32242e4400380e6 0x364001898b1962))) (q (q (w 0xe1c3807311ea 0x9614c84950789 0x22fa039c59d1485 0x236a04ece5d1a4e) (w 0x22444e9809d1a16 0xc736897d186e 0x27600a89730912 0x142445f85b90521)) (q (w 0x36600a89730006 0x364117ce8111b5 0x243400a8973013a 0x844398126813b) (w 0x1b3452289fd0716 0x17242728891110e 0x3c8464481b30e2e 0x1c1c387131316)))) (q (q (q (w 0x1b2c5b140d98006 0x228c38b873d0d46 0xe2c37c8d251122 0x544b98489000e) (w 0xb0406c809d04de 0x1a8c401897c8367 0x366c38b8c37117e 0x26fc4d78813110e)) (q (w 0x1c04e826f0366 0x364001801512e6 0x237c007409d8582 0x8ec05780a109ba) (w 0x2c20d8449033e 0x178c36588db1ebe 0x2524068873d0332 0x27641c986f9105a))) (q (q (w 0x544b980071c7a 0x221c4fe85951d36 0x34944868433126e 0x259c5f28891148a) (w 0x3a050c003013a 0x2c082837b0342 0x252469388db117e 0x1c37c83630332)) (q (w 0x36400a897308a6 0x274c2ca8e9b0582 0x34944868433126e 0x259c5f28891148a) (w 0x2841308003013a 0x106c0d08734833f 0xbec4a48f5f0016 0x13a42f185e711b6)))))) (q (q (q (q (q (w 0x1c39e873f0332 0x36400a897308a6 0x221440285950582 0x3494486888713fa) (w 0xc4b38be51122 0x58c06880a104c2 0x3a1c04e8e9b033e 0x22445228433126e)) (q (w 0xc04e896717ca 0x259c2ca80c8813b 0x25cc28488bf10a2 0x27447a8003002a) (w 0x3260038c048143 0x36618d8ee70fa5 0x636395818d0329 0x63448680d908ad))) (q (q (w 0x3241088201117e 0x23d4001801512e6 0x98405088db013a 0x27f444889d30e62) (w 0x2860038719110e 0x32600a8aa512e5 0x3244b385950141 0x1bf2050c2610006)) (q (w 0x221c4fe873d0d96 0xc00385950e32 0x326130809d11ea 0x22fc365859904e1) (w 0x1afc24488510d2a 0x25cc00380c912ce 0x27447a8003002a 0x2844a440c984c2)))) (q (q (q (w 0x259a050c0c90e66 0x1a8c2ca897d1006 0x221c38b8719186e 0x4341c588bf135e) (w 0xc00a8973000e 0xc2c45f40c98142 0x23d40018007060e 0x3241b08937013a)) (q (w 0x1b2c012826481b3 0x27f41c9873d01a2 0x224444385e3148a 0x259c2ca8719189e) (w 0x28406486f901b2 0xc00a8973000e 0x376a012c09d11ea 0x29144fe87a30176))) (q (q (w 0x221444888870d9a 0x1a942fb87171376 0x11f2050c00716ce 0x2ec13340c98042) (w 0x1c38b8885110e 0xa0c6e788be8177 0x24dc06480bb0ce6 0x243400e881f0bee)) (q (w 0x357474a873f0e7a 0x27447a801512e6 0x944c580a112ce 0x149c555409d8006) (w 0x30dc2b980a192fa 0x1c05dc7170e32 0x94001801512e6 0x357439981ce8007))))) (q (q (q (q (w 0x221c52289fd013a 0x944c580031122 0x9657689488007 0x25cc0018c971325) (w 0x22444e98d0b002a 0x3264e98d0a813b 0x2bb446d40d99122 0xf1c4a480d9031b)) (q (w 0x25cc4488a45013a 0x262c0018993002a 0x544b980070176 0x25f46748966813b) (w 0x1c38c8c370b2a 0x544b980031326 0x65617380bb813a 0x2ea0ccc0d90175))) (q (q (w 0x2da449b419f9a76 0xe3405b8ea90566 0x9a413d875b10e6 0x9205bc7cb0582) (w 0x35c402980b713b2 0x24340d4819f0686 0x59c3d68bff094a 0x25cc0cc88db0c4a)) (q (w 0xc4c9809d002a 0x29144e9888513da 0x65445f80bb1122 0x264c7928eac804b) (w 0x14e00a89730006 0x31a404ecec71d59 0xc4c98a0d01a2 0x2244522801512e6)))) (q (q (q (w 0x3e409d8c88816f 0x3a9c3658657194e 0x2dc4a4841d1e82 0x22444438a451646) (w 0x274400383870e2e 0x24dc48680031326 0x16d4029898b003a 0x2ee012801512e6)) (q (w 0x2ec79082830fad 0x243400a89730e26 0x2ee029801d126e 0x236c3c984d51f1d) (w 0x2744620829f001e 0x24dc48680031326 0x544b985b1003a 0x161c050413b804a))) (q (q (w 0x4ec4a480b70e32 0x1f5c15d85b10052 0x1c38986a31e42 0xc4c9802513a2) (w 0x24dc486801512e6 0x2ec45f8053003a 0x2524606817a803b 0x1c5c4488a4501ea)) (q (w 0x544b98007003a 0x22fc48680031326 0xc540bd401d8176 0x544b980031326) (w 0xcfc05d88bf121a 0x221a00ec1cf003a 0x25ca014c8910812 0xc4c9801515da))))))) (q (q (q (q (q (q (w 0x134c28786e880a7 0x113400783810a9e 0x22fc5d1877f00ba 0xc44243897d0b0e) (w 0x1c4c79086a30e32 0x9f401487170fae 0x944e8801d0d96 0x544b980031326)) (q (w 0x3eea014c66d000e 0x14a42aa8f630d06 0x2744014898b1a46 0xc4c9801512e6) (w 0x16d47c788be8053 0x9400a89730ae6 0x14e4a4805311b6 0x30e44df833f1bd1))) (q (q (w 0x1c4c4c58f211986 0x389c61c40a1803a 0x3d3c790805d07ba 0x1c5c38c858312ce) (w 0x264c4e880070e26 0x2de00a89730006 0x252402980291d59 0x544b980031326)) (q (w 0x21c3e782b28053 0x24a422b82090676 0x26fc4f688130772 0x283446d82450fde) (w 0x1c068810501f2 0x74531801512e6 0x1d1a029c02906c6 0x31a44be879117a2)))) (q (q (q (w 0x27442da80531016 0x25cc0018993004a 0x173a029c01d002a 0x7402988bf02a6) (w 0x1e4c00740538052 0x25f42938f631266 0x15cc2cd858712ce 0xc4c989d10b9e)) (q (w 0xa400e801512e6 0x34a205dc053126e 0x2ec45f85b500a6 0x3d6012801512e6) (w 0x282469180d104a5 0x16d43368f4f132e 0x28209dc9d10efe 0x221c38b80b701a2))) (q (q (w 0x4ec4c583c7135e 0x24dc014801d000e 0x2ec45f85b500a6 0x264c012801512e6) (w 0xe07a897d0006 0x291451082f51315 0x1c640cb889111ea 0x25f400189670b06)) (q (w 0x24dc05d88bf01ea 0x74014836300a6 0x1c229801512e6 0xaec589897c8007) (w 0x561ee870b11e2 0x602014c6010861 0x25a2029c05d0b7e 0x60a050ca9f1426))))) (q (q (q (q (w 0x16ca05bc2370b6a 0x2a4c0bc40bb820e 0x4ee2e08cd481eb 0x2e7a0a9c13f0d39) (w 0x20c44ab86a31536 0x268c4678167965a 0x16a42b98917000e 0x253c2d7895b02a6)) (q (w 0x5fc2d189510b5a 0x111409f83dd00a2 0x5fe15d8ba882f7 0x4fc594817b001e) (w 0xf740bf417b87ba 0xc43db417f92fa 0xaec258419582f6 0x4fc594817f001e))) (q (q (w 0x59a0ccc97d07ba 0x16a44ad8007088a 0x253c0cc85730b5e 0x4244678951032a) (w 0x5ec0bf800f0202 0x2ca42228153122e 0x4064be83dd027e 0x3d20a9c2350301)) (q (w 0x2b5c44880d113a6 0x264449180070e2e 0xd7c02886a30b5e 0x20c408085731626) (w 0xf745948ba9001e 0x4fc0cc82bb1a7e 0x39445aa40f592fa 0x37f2080c3dd050e)))) (q (q (q (w 0x4fe67e8cf7047e 0x54a0b3c3d31711 0x54e1e5808b14e6 0x13340c0849d1ef9) (w 0x5ee0458a73046a 0x2eda0bfc667158d 0x19620cac3d30b52 0x171430d41998c16)) (q (w 0x33643a384dd1432 0x71c295853107ea 0x4dc3338167158e 0xeac4a9828d001e) (w 0x342a0cfc37307a6 0x68638688db102e 0x1bc20d4c5e31975 0x3bc5b741b38cd6))) (q (q (w 0x177c2f041c78fe2 0x8262ce83de839f 0x8ee2bd86d51d11 0x352a129c5bd1789) (w 0x16ec391426593a2 0x9c63078a6c84cf 0x388213ac5271619 0x157c2538a8d1386)) (q (w 0x1abc5b142838582 0xa6615382be8523 0x28fa0a9c5bf02a5 0xaee2ac82b38c12) (w 0x2682170c6691285 0xf3453342e38d72 0x45217ac9d10b62 0x26a41d5810b17ae)))))) (q (q (q (q (q (w 0x149c295837307a2 0xd9c0108e30860f 0xe2c70f8ca706ca 0xc562ce8db28043) (w 0x1554068857315c1 0x29ea18dc0070ab6 0x1aac683433786fa 0xd0e01488868677)) (q (w 0x4d663582e50269 0x3552172c36d0fcd 0xd9e37d85211f2e 0xdee3978731105d) (w 0x32ea1becabd08fd 0x38456b43c38392 0x199c3758692878b 0xf362fd8c4e8797))) (q (q (w 0xef467a80df0405 0x27b41b48d5f16f2 0x1dcc0af815d110a 0x2c8c01042039122) (w 0x864488887148a 0xf7608583e91729 0x21efc6a70d89 0x203c4f6881314c2)) (q (w 0xff630f845a8003 0x265a123c2470fb5 0x16742ab44098b62 0x179c627441d8a4e) (w 0x1b2c3f944338e62 0x10ee1128cba886b 0x113624581130ab1 0x2e4a22dc70d1bb9)))) (q (q (q (w 0x1661f2810b00b2 0x1694243ca5116f9 0x13362ce856a8963 0x165446044d38a4e) (w 0x29432c44d58b2e 0x14a43cd864489bf 0x2252274c7030a56 0x11cc135450d800e)) (q (w 0x9ae36b86cf0d4a 0x1466290851f1389 0x80610082130f05 0x57a109c41914ed) (w 0x1dcc02284b70132 0x116447878d1122 0x330a240cabd0901 0x318423544b781c2))) (q (q (w 0x14e6214890c8a3f 0x25fc077883d15ad 0x14f646a896d123a 0x22b22a6c1c711a5) (w 0x29142a6891317aa 0x150441d884513da 0x22da2a6cc670a3a 0x24bc569891b0d82)) (q (w 0xc0c751853d0a9a 0x1c9415180cb018a 0x2df41af8257070a 0x1094214895d08c2) (w 0x1d24236848d04c2 0x199c5b1868f1e86 0x183c30586130bc6 0x147a181c6b10bb6))))) (q (q (q (q (w 0x2df229ec3ef0f6a 0x2f0c12d816f00b6 0x3a0b7c4250a3e 0x361c6ba83791642) (w 0x270212dc43f084a 0x96c0b78abb1dea 0x27946f2873a82df 0x17cc4e58b2313fa)) (q (w 0x17ec1058d2a8a9b 0x18245148b548a9f 0x29c41f08a948ad7 0xd9c2a0456f9bc2) (w 0x11cc4e58b231dee 0x194a1b3c6a90b22 0x27446d98a430976 0x39ec2fb8fce8977))) (q (q (w 0x221c4e989fd071e 0x15fc61b84331122 0x274c3d545838e1a 0x1b6436888910866) (w 0x1c3447f82b10b16 0x26604c885a8b57 0x17bc7db8f331069 0xd2c7078a790f16)) (q (w 0x178c20e45ad88ae 0x16ce4e88cba8b5f 0x171626e861b1fc5 0x3a261ccb30985) (w 0xbac45445c994d2 0x174619b81148b9f 0x18bc27d84fd0669 0x6ac0078309034a)))) (q (q (q (w 0x24320d2c4151112 0x38477d42938526 0x2fdc35044fd8ae2 0x1776335800e8ae3) (w 0x177e35086671315 0x17863558d671961 0x18da2f5cda31e21 0x25ca302c5eb123e)) (q (w 0x94c45f8cb9119a 0x114c5c587250bd6 0x18144ac46158d46 0x262c35489670c2a) (w 0x181448a897c8c0b 0x1a8c4c586a912ce 0x3a42bd8cbe8c0b 0x18144c846158252))) (q (q (w 0x143e287865a8c0b 0x276230fc5bf090d 0xc0c3a3462f9776 0xf942128ac88607) (w 0x18fe22081c08c6f 0x2ca2edc5db0e12 0x10ac234846718e2 0x1a4400685db0e96)) (q (w 0x388426084bd097e 0xf9c1538a8d0cce 0x119e58884db0e4a 0x1c941f385db152d) (w 0x2400685fe88d3 0x1104230874b08d2 0x2c442338b011a72 0x1c941f386a1054e)))))))) (q (q (q (q (q (q (q (w 0x2d4426e866716fa 0xaa41d882c11326 0x22fa233c9590d46 0xb2c4b980070c2a) (w 0x248c1f982a7093a 0x199c350872507ce 0x22e2234c2a90d46 0x1b2c234896d0b1a)) (q (w 0xb1c58084bd0522 0x2a3419583f3054e 0x248c15486670d42 0x11a6351872507ce) (w 0xa8c26b83110609 0x17fc3bd82570322 0x2ac43cb80110262 0x1e0c3c38dfb15d6))) (q (q (w 0x101420180bd03ca 0x1c245be808d0776 0xb2c16382ad055e 0xd84003832b0ae6) (w 0x159c39283e71246 0xec41538e210abe 0x2a3422089490582 0xaa435186670d42)) (q (w 0x27643f789ed100a 0x11a422089490e66 0x256439283e71246 0x1814163899108ce) (w 0x14a455940bd8d46 0x2432098ceb71e9e 0x3c2453241918516 0x2f454682a712e6)))) (q (q (q (w 0xaa435186670d42 0x16fc65d40bd8c0a 0x16fc189850e8517 0x2f605e89908547) (w 0xb2e11884230a15 0x572195cad11519 0x1e6a0aec1290af6 0x262c46d8a5b114a)) (q (w 0x128c4bd446781c6 0x17821e7c6a7079e 0x1712234c0bd0552 0x3141c244bf8c1a) (w 0x3eec12b839b018b 0x2aa4294802f12ba 0x1ec408d848919b2 0x2a0a260c6670762))) (q (q (w 0x4ac17f8dfb00da 0x1ffc191831f03d2 0x27b44238afd038a 0x23459887ef0fea) (w 0x2df448686cb11fa 0xc4ac8b110606 0xb2416382af0762 0x15e428e86ab0e1a)) (q (w 0x127423484c112e6 0xaa426e85cd0d42 0x286405e86a30cce 0x30cc20c8c3080db) (w 0x3c1bb8ca9061a 0x8c3cd8691091a 0x137403689231b96 0x286433386a30552))))) (q (q (q (q (w 0x1b605e8e9b1326 0x7160948deb1c05 0xa7429f85831219 0x212181c0031246) (w 0x16c421d448d8afe 0xc44540848d0877 0x1022246c6cb0e72 0x248c26e89d90fd6)) (q (w 0x1234486829d0dc2 0x199c08d87b111fa 0x1c3408d830312b2 0x8c26e43038cce) (w 0x2e845b184851f42 0x1a42204c6670712 0x121c01184bd0f36 0xc9c16588da890b))) (q (q (w 0xa8c34888bf0f36 0x137427d84f709fe 0x248c3338409090a 0x212452289cb13b2) (w 0x187c45f42a3909a 0x256447e82a3120e 0x11fc27288fe8547 0x4ac00f87651042)) (q (w 0x211c4e587ff17e6 0x1c6456c8885110e 0x1a8424e82a30be6 0x1a9c355870d055a) (w 0x25cc2bc851d0cce 0xb1c0368e9b0606 0x2f423482a90d46 0xc0c4b985791672)))) (q (q (q (w 0xb1c351806d1d36 0x11a405e870d0592 0x862036c0bd1962 0xdf2095c7870f7a) (w 0x10c439784e5003e 0x3d2c627874318c6 0x68c045421993fa 0xa8e445890c8347)) (q (w 0x2d0a163c34b062d 0x2432165c2a10d62 0x17dc17d4303853a 0x294c44b8a048697) (w 0xdf63868809100a 0x100c0ef8339069d 0x115c04b831706fa 0xda4399800108b2))) (q (q (w 0x25e54487468003 0xc5e53883d50655 0x243219cc0f11941 0x10bc486434f9622) (w 0x2aec6cf862a86fb 0x25f425889668813 0x10a4511890c8863 0x42c3cd8c0088af)) (q (w 0x36b4504446987ca 0x4c4349447f8e06 0x1d2c3058d18890b 0x12aa243c42f145a) (w 0x3040c1448d87ca 0x2ae448244ab8302 0x12f61f2842119de 0x42c244847f0909)))))) (q (q (q (q (q (w 0x10ac3a4447f853a 0x1306512897c890b 0x2bf454182ff0641 0xd041a481f9036a) (w 0x288c03587a50fea 0x1644070804904de 0x23d2035c3630bda 0x2522035c06b0f52)) (q (w 0x1d1c365806b109e 0x1e24364846f0bc6 0x38454685a712fa 0x1ae4c88b11121a) (w 0x1ac0dac25312cd 0x33b447a406b9322 0x25f443f87a912ce 0x243403582070fe2))) (q (q (w 0x23d2035c9911622 0x3ddc49b8dc71daa 0x24340358845148a 0x1ae07089911622) (w 0x384c1c38c890725 0x26444228a4501c2 0xbfe002895900d6 0x21ec36686d30a31)) (q (w 0x1c39983630ea2 0x227441d826d04fe 0x15dc4be426d8072 0xfcc2fc8b9712ce) (w 0x9fe300895901de 0x1e7c4f385a71519 0x21fc4b3859110d6 0x9fc45f832712fa)))) (q (q (q (w 0x1fc44f1427f81de 0x22fc1f98b9712fa 0x256413f899300d6 0x15ba035c8f51322) (w 0x264400288bf0a6a 0x26443d4806b04ff 0x278a035c27f12b2 0xc864c8827f87e6)) (q (w 0x11be4c883f314e1 0x1ccc13686710ea1 0x10a422089931292 0x14f41c8827d121a) (w 0x211452283a511ea 0x11bc4c5836101de 0x2e7c5c5896684db 0x11bc4c583211322))) (q (q (w 0xe444e826c8643 0x256432889370642 0x9b66b2890c8073 0x29a408a89a91581) (w 0x26a2190c43f084a 0x24446d2439194d2 0xa5c1ba83aa887f 0x2dc45848f9288df)) (q (w 0x2dc458f8b0a89af 0x323c34444db9246 0x136c2f986d50e2a 0x162c4918e67121a) (w 0x209226dc43f1322 0x139657b888513da 0x10fc4c8870d09b6 0x9426d44ff88e6))))) (q (q (q (q (w 0x24dc222801512b2 0x1f5c4b3847309fe 0x60c08e805100ba 0x10fc4c8862d02fa) (w 0x9449144db8cda 0x111462f8959004b 0x259a27fc43f1322 0x2e5408e87d709ca)) (q (w 0xc4ac82291bc6 0x24dc336843f1322 0x13fe26d897309fe 0x72c1c8c3911f51) (w 0x15642ab8f9d10c6 0x25cc27f89231d06 0x5f20e5c66d09b6 0x60c02b817d8486))) (q (q (w 0x24320e5c1cb0456 0x5f2061c6290186 0xc4ac822906b2 0x2b120bec43f1322) (w 0x1ccc007811f00a2 0x25cc1bb88f116e2 0x35cc1d583af1292 0x248c5258297139e)) (q (w 0x26440e5898b02fa 0x28ac3ed411f887e 0x158c0d7811d1292 0x211c4e9838f03c6) (w 0x6b438c88851122 0x399c4868573029a 0x147438580031246 0x16d44b985a912fa)))) (q (q (q (w 0x5f621f8991023e 0x27fa0e5c4d71245 0x5f449b81b11352 0x264400181cb1246) (w 0x27fc491417d887e 0x78e21f89910006 0x248c0f181b11351 0x6c621f89910006)) (q (w 0x16ac2c1890112e5 0x72c0be81b1126e 0xc4918e67121a 0x5f608f843f1322) (w 0x35d44d48135190d 0x8a473384231e26 0x35ea09ac17d12b2 0x9a407982e50552))) (q (q (w 0xe2c252898b04f6 0x29142dc85a31442 0x2214448897313da 0x6b438c86291126) (w 0x1c3408f8573029a 0x248c1b0843f1322 0x25642228937026a 0x109c64340f382fa)) (q (w 0x2564079890d160a 0x10ac29e40f382fa 0x3cc4c9817d12b2 0x259c2c7889281e7) (w 0x344440811d00a6 0x24dc114810512e6 0x248c0018959088a 0x10fc4c880f30206))))))) (q (q (q (q (q (q (w 0x30e2c580c2823f 0x248c001853d12b1 0x10fc4c880f30206 0x47c06189930856) (w 0x8a4222893706c2 0x248c4b9800312b2 0x26440798103020a 0xc4ac40c3887e)) (q (w 0xfbc08fc92301e7 0x10fc4c880c307d2 0x2dc421681588187 0x30c45f800512e6) (w 0x10fc4c880031246 0x25247ca8158826b 0x1c6444289ed1f7e 0x248c00289730222))) (q (q (w 0x26442c3870d0006 0x5f606188bf087e 0x25f40be8a751325 0x4d40888619083a) (w 0x30c45f800512e6 0x10fc4c880031246 0x26442cc866e826b 0x256409a8211087e)) (q (w 0x4d20bec0c3117e 0x248c1e889370706 0x10fc4c889590006 0x26f209ac0c3117e) (w 0x20144fe8d5f0f5e 0x221c06a85f713da 0x2b5c6278433110a 0x22fc0d685990e32)))) (q (q (q (w 0x10fc4c880070186 0x1ccc1eb893706c2 0x6c609a83e31246 0x29645e784d312f9) (w 0x6c430c823103ae 0x22fc21f8991084e 0x248c1eb89370186 0x32ea0d8c13507c6)) (q (w 0x13cc32c41cb8b3a 0xb7c19741e389be 0x262c33386b31af6 0x264c4b384a5028e) (w 0x26444be8587121a 0x248c0e5843b087e 0x22fc30c823107c6 0x264c0d881350186))) (q (q (w 0x9ec7ae41479292 0x4347fa831904d2 0x51c086c5990e32 0x30c45f81b1121a) (w 0xd8421f8991000e 0x25244c983d7126e 0x51e09a83e31246 0x161c4b382e312f9)) (q (w 0x30c45f88930b36 0x248c1eb843f1322 0x43c007813507c6 0x51e0a380d101fa) (w 0x10ac1688ec70909 0x4d45b581468363 0x51c2208134828f 0x164c1eb8818828f))))) (q (q (q (q (w 0x25cc074843f1322 0x248c06188bf028e 0x256209ac13507c6 0x1db449b4147843a) (w 0x5f44918b7112e6 0x51c2298003000a 0x22fc21f89910e72 0x449b417d8186)) (q (w 0x3eb401983111292 0xb04002897302b2 0x30c45f843f1322 0xe444b94033826a) (w 0xcc0a34159826a 0x51a0bec17d1326 0x26440be89230006 0x4d44874147887e))) (q (q (w 0x51c09a851e82fb 0xd8c003810c843b 0x1a8c04f81d4821b 0x101438d8261030a) (w 0x26bc3e0888513b2 0x22043fe89ed01a2 0x4a42318b7d1c2e 0x25f42c38445126e)) (q (w 0xd8c08686190396 0x8742118923000e 0x30c45f873302fa 0x2dac4c98147026a) (w 0x252204fc43f1322 0x27e09a809f04b2 0x248c0198b7102b1 0x14d404f89590006)))) (q (q (q (w 0x147a019c43f1322 0x25cc00289590846 0x51c06188bf0066 0x3fd44a4409f826a) (w 0x27c49180e904b2 0x25cc002859312b2 0x22fc21f89910066 0xefa019c1350186)) (q (w 0x2f5a04fc3070ba2 0x21c427b8115062a 0x1d1c183809f0dd2 0x2564001892313a2) (w 0x10dc0a6843f1322 0x7cc02a40c38066 0x27443a38cd916c2 0x3a0c2d88556821b))) (q (q (w 0x56c16980d112ce 0x20044f68b4b110a 0x248c2c38fbf0252 0xcc46d82050006) (w 0x4d621f89910e1a 0x167429384bb04c9 0x4344c5813512fa 0x10dc4e880c3126e)) (q (w 0x30e4ac80331292 0x10dc09ac3110001 0x155c4e881479326 0x42c62f8e83126e) (w 0x252401982c10b6a 0x26444ac80031246 0x1bcc46b4159887e 0x8145d389eb101e)))))) (q (q (q (q (q (w 0xbe419282ef0d46 0x45415b85dd04be 0xdcc4ff811301fe 0x264c3998001126e) (w 0x30c188842f051e 0x25241608159117e 0xc491803311b6 0x30e21f899112b2)) (q (w 0x2d5431a86a313b9 0x5422785790f9a 0xa3c000893701ea 0x10dc30087330622) (w 0x236c4a482c11326 0x264400189230066 0x256400288bf087e 0x7d402985168003))) (q (q (w 0x186c194808b0cb6 0x3d42d484e31392 0x1a8c5dc415992fa 0xeec1ad8b7b13da) (w 0x41c08e8eaf001e 0x248c47380530956 0x10fc4c889370006 0x14e2df805d12b2)) (q (w 0x195402981ef00a9 0x1c2c2af80031246 0xda421f89910af2 0x1445f8159126e) (w 0x30c4b989590002 0x8d419440539292 0x5f64ac8005117e 0x221c3658b5704d5)))) (q (q (q (w 0x1f5c130871b111a 0x236c5258daf1316 0x243421f89910066 0x3a0c2c9670caa) (w 0x27b41bb83bb1e72 0x1c6c06888850756 0x26444c587d700fe 0x6144d48967087e)) (q (w 0xe6463c800e8397 0xaa44dc421d86ee 0x22fc44289ed0772 0xda44b9870b000a) (w 0x10fc4c880031246 0x207405885168487 0x2d440278a330332 0x90c38d8b9b0cce))) (q (q (w 0x5f40c289a90396 0xb0449b836900a6 0x15e438580031246 0x22fc4a4800102b2) (w 0x30c4b98959000a 0x1972029c43f1322 0x2ca40b480b11512 0x26a400789ff042a)) (q (w 0xc4c1b98b551d7e 0x2d5418980570c82 0x1445f800100a6 0xc49180c312e6) (w 0x621f899112b2 0x10fc4c882c1028d 0x14e4ac89490066 0x1f5c17882b905e9))))) (q (q (q (q (w 0x57c38d80370d46 0x27b419f8b4b110a 0x4a45f8810d1002 0x10744be85871f7e) (w 0x1c344b9805313a2 0x22fc49b8005040a 0xfa41e8839f073a 0xcc46d89490002)) (q (w 0x26444ac80031246 0x3d4445f4001887e 0x248c53b8973000a 0x14e21f89910006) (w 0x2c7c53481151f25 0x24dc09a80a28163 0x144b980b107a2 0x248c1608f51117e))) (q (q (w 0x264c21f89910006 0x25644a4800100a6 0xc04f89228003 0x116a029c43f1322) (w 0x2644685881314c2 0x236c0298937087e 0x2d7438f409f8066 0x35cc2ca821d02ea)) (q (w 0x2a7408589670756 0x22fc1f486db1496 0xee408e82a9013e 0x204c4f68a610776) (w 0x1c341b48d0b101e 0xcc46d8053126e 0x248c14b80011292 0x10fc4c889590006)))) (q (q (q (w 0x1a8c15b810080a7 0x2ec0688bb3001e 0x1f1c49b83bf01ea 0xcc46d85f50416) (w 0x248c00288bf1496 0x27e21f89910006 0x854422833f13a9 0x25ca05dc00f1e8e)) (q (w 0x25640008053013e 0x3dc1d180ba80a7 0x2644001892301a2 0x1445f80f5087e) (w 0x26a409b81f0813f 0x3afc04f80bb93fe 0xfa436d893706e6 0x17d42c588bf0342))) (q (q (w 0xc4918973000a 0xcc46d80010416 0x27e21f899112b2 0x248c1b9810b0175) (w 0x2ee21f89910006 0x50c4be870b1f09 0x236c4ff89a90d3a 0x264400189230066)) (q (w 0x3fc2ee40c3887e 0xc1c38480c30226 0x2644001892306e6 0x2ec45f8599087e) (w 0x25f205dc43f1322 0x15fc3eb88bf142e 0x6844f585730b32 0x27c05d89370e1a))))))))) (q (q (q (q (q (q (q (q (w 0x82c21f899100a6 0x256401988db0002 0x14e45589928003 0x24dc04fc4450001) (w 0xcc02988da8177 0x32ea029c43f1322 0xf32061c2370b52 0x109436d40f58e66)) (q (w 0x1fc4b3410187de 0x1acc35c80e31316 0x236c080816f117e 0x10fc4c8870d0066) (w 0x102c4c9407f87c6 0x1c344b9858b00fe 0x252405d843f1322 0x1f5c4c4410d8002))) (q (q (w 0x163c01988db1316 0x4d621f899112ce 0x1a4440e84931d39 0x2e6c3338d751466) (w 0x243409a82970dfa 0x25cc1608bc311ce 0x4044c9823707c6 0x259c2c78052826b)) (q (w 0xae44dc872d0fae 0x3dc08389a9001e 0x4044c98733026a 0x2ec38689731292) (w 0x41f1843f1322 0x2e144c94053821a 0x152436585e30c02 0x11cc44389cb1fe6)))) (q (q (q (w 0x10fc4c8859305a6 0x40601988db01c6 0x25cc2c9807f0001 0x264405d8053117e) (w 0x146c526407f887e 0x1fec11d8bdd12fa 0x180452a8421121a 0x259c03f89930e66)) (q (w 0x1c344a4898b0202 0x164c086800107c6 0xcc46d897301c6 0x264405d8053117e) (w 0x1804203407f887e 0x96c23689930e66 0x2e6c33386910d96 0x38c03f82970dfa))) (q (q (w 0xb0402988bf0b26 0x44a4803311b6 0x14e21f899112e6 0x429e84631249) (w 0x3bc1c687ef13da 0x2ec1b4803311b6 0x10fc4c889731292 0x271c45f80531246)) (q (w 0x3bc1c689af110e 0x2ec1b480531246 0x236c21f899112e6 0x10c2029c9490066) (w 0x10fc4c8859b0b0e 0x474440407f8002 0x177a05dc527099a 0x16c44b384a50d4a))))) (q (q (q (q (w 0x10fc4c881c91976 0x264438d80530d46 0xaa44d78887087e 0x4a416c83bd03ee) (w 0x14c03f80bb12fa 0xe343f789ed0e1a 0x10fc4c8894906d2 0xd4c2d9843880ff)) (q (w 0x249429e82370b6a 0xe343f789ed070e 0x14c000807f117e 0x26444a4803306d2) (w 0xd645be407f887e 0x236c07088bf0b6a 0x14c03f80d10066 0xae4030407f8002))) (q (q (w 0x259c2cd821b0d46 0xe641708669117e 0x1c3408981150216 0x1ccc21f89910162) (w 0xf8c02983211326 0x248c14b89490002 0x1acc550406180fe 0xeac3828379001e)) (q (w 0x14c14b806113f2 0x403f892307c6 0x2de02880b680c3 0x1d042f1841d0eb1) (w 0x221444389ed13fa 0xda4386896705a6 0x1fec4c589490e66 0x2c4210890d00c2)))) (q (q (q (w 0x2dc45f83211326 0xf8c4fc8379001e 0x4029807f1246 0x113205bc43f1322) (w 0xde400780b70b62 0x44fc83e31d06 0x2de03f892300a6 0x3a0c2d882bb14cd)) (q (w 0x248c00083e313f2 0x79a05dc05300fe 0xb4c4438b230ece 0x259c3eb8b3b117e) (w 0x2dc1d582610176 0x1c3401988db1d06 0x2524399843f1322 0x243403087fb1316))) (q (q (w 0xc844c980b10842 0x1fc49183e300a6 0xae40d940618002 0x1841d18399022a) (w 0xf8c02980b10842 0x1bc03f89230002 0x16641e240618002 0x264c2b980f480ff)) (q (w 0xe141f18321089a 0x252401988db001e 0x1c1c03080530002 0x27c21f899111e2) (w 0x26bc01b85d6816f 0x81c60680e10f4a 0x1cb445f40378b32 0x23c41af8061006e)))))) (q (q (q (q (q (w 0x252401988db04ba 0x10fc4c883771246 0x25144be403784ae 0x2a1c16c811d0177) (w 0x22fc2cc820701c2 0xddc491803707de 0x14c000803311b6 0x10fc4c8870700c2)) (q (w 0x2ea01bc09f126e 0x166410380e105b2 0x32c383806100a6 0xde4491803311b6) (w 0x27c49b8037016e 0x2b7205dc43f1322 0x2ec45f83ef00ba 0x401b80b70196))) (q (q (w 0x3a8c5be403780a6 0x2de000805301f2 0x2bdc0bc8a471121 0xbcc63586a30442) (w 0x2df205dc3ef05da 0x248c05d805780ae 0x2dc12e825706ee 0x27c49b803712ce)) (q (w 0x2644000806106be 0x13c27240b7887e 0x248c07a899318d2 0x3c73f837704ae) (w 0x236c0b2805102d6 0x1c1c02989490066 0x165404f893711e2 0x10fc4c8803712ce)))) (q (q (q (w 0x2dc065811d00c2 0xc8452f899280a3 0xbdc12e86a3070a 0x252401988db05da) (w 0x165404f88f100a6 0x10fc4c8803712ce 0x32c00083ef00c2 0x702028c051016e)) (q (w 0x31aa04fc09f1352 0x27c000805103ea 0x1df2028c0b70196 0x13745be8b610112) (w 0x221c169898b1896 0x14c0008c0d135e 0x14445f80f51326 0x18401b89670b2a))) (q (q (w 0xcc46d894911e2 0xc82028c43f1322 0x264c028892307c6 0xdc4b3859501ea) (w 0x236c21f899111e2 0x14c00089490066 0x116c037403780c2 0x264c60d889d14c2)) (q (w 0x14c00083e30642 0x236c030843f1322 0xf72028c9490066 0x262c5b389670f6a) (w 0x24dc1d5870d052e 0x14445f84450216 0xc844c987330bf6 0x236c21f899107c6))))) (q (q (q (q (w 0x14c00089490066 0x2e52028c03700c2 0x15fc56b80d10f6a 0x42dc8a1712fa) (w 0x25241b1806100a6 0x10fc4c880511246 0x2d4453e8656813f 0xf1c4c5895d1736)) (q (w 0xb0429e8429121a 0x98402980370002 0x144491894913b2 0x264c44880d1148a) (w 0x165407a871915ae 0xcc46d809f12ce 0x25241b1800700c2 0x10fc4c880511246))) (q (q (w 0x27c03f88be813f 0xd8c030803311b6 0x264402889231292 0x25743eb407f887e) (w 0x47438d8527128a 0xb64543888712fa 0x81c60680e1135e 0x252401988db0b32)) (q (w 0x1c01b806100a6 0x10fc4c880511246 0x403f83ef117e 0x464000c00100de) (w 0x10fc4c88003006f 0x10341aa81a280a3 0x3c18489030662 0xa3c67783af01ee)))) (q (q (q (w 0x41ba83e9082a 0x420c8f5080a7 0x1fe220800080c3 0x156411182b30aad) (w 0xfa408585b51d06 0x27bc007409f86ea 0xc4c47384ab0746 0x14449183e900ba)) (q (w 0xa45ac893680bb 0x26a41d580d10896 0x236c1f4843f1322 0x25cc03089930066) (w 0x248c0008375013e 0x133c49b40b780a2 0x262c3fd87d704c2 0x2dc5258daf0896))) (q (q (w 0x243402e89670b1e 0x26447a88d611d7e 0x264c1ba83e9087e 0x248c04f897300c2) (w 0x3d5202ec00100a2 0x163c352847318ca 0x1c3400a8936813f 0x28ca00ac43f1322)) (q (w 0x2e6c14b8f1d00fa 0x180404f898b0cce 0x10fc4c882c10a6a 0x1fc00a83e90002) (w 0x1844c9803311b6 0x1f625380511246 0x1f5c59d87fb13ed 0x15cc48682611316))))))) (q (q (q (q (q (q (w 0x35841d5846f1d06 0x1f44b9810b0446 0xfa421f8991094e 0x236c00a800106ea) (w 0x248c03089930066 0x160c49b407d80a2 0x317c02e897d121a 0x42dc8a171ac2)) (q (w 0x248c030899307d2 0x256421f899100a2 0x1f44b3809f80fe 0x259c2df805c816f) (w 0x1b2c029405d80fa 0x1742d588ff121a 0x2dc4b9844b126e 0x10fc4c8807f12b2))) (q (q (w 0x248c03089930002 0x25ca00ac01500a2 0x5445f80050426 0x10fc4c880031246) (w 0x2a2455d40518002 0xde028803680a7 0x221c3fd89fd1681 0x2c422d890d12e6)) (q (w 0x103c5d889371ac2 0x248c1ba843d07c6 0x264400a88bf1c66 0x236c01b8993087e) (w 0x2562028c0010066 0x2644028805d8a12 0x22fc01988db087e 0x14601b8993002a)))) (q (q (q (w 0x41d886b70145 0x26440018923006e 0x22fc0028973087e 0xde00084d1002a) (w 0x41f1840f0161 0x15c2030c03712b2 0xb8c2938adb0c62 0x259c4be89ed0946)) (q (w 0x166c2c386a30fde 0x3fbc63d89d70ae6 0x236c030892301c2 0x256421e89370066) (w 0x5445f8001006e 0x295203ec43f1322 0x3fbc49183e3081e 0x1f44b9859301c6))) (q (q (w 0xdc4ac843d126e 0x400a88bf00a2 0x10fc4c8803311b6 0x164c1a187188003) (w 0x564b980e30e1a 0x208c0ae803f0ead 0xdac1b6849f038a 0x211c09483b50ffe)) (q (w 0xce4488773110a 0x34da01bc36911f9 0x15346aa86770eea 0x262c6588ef71f9a) (w 0x27b4386800111ea 0x2c8c44887c5110a 0x17cc4f2888f10c2 0xfe44389cb0b26))))) (q (q (q (q (w 0xddc1c487690dcd 0x12c401f86b11c32 0x129c019897d006e 0x1ce400088f50b26) (w 0x2564211870d0762 0x1eec6984037800a 0x3a842b4851b0a5e 0x1b2c4598d36807f)) (q (w 0x37ec19d82610d26 0x127425a890908da 0x148c4c58667007e 0x172c6a489e506ce) (w 0x164c0a687130be6 0x144ac84230e1a 0x1f143b9888513da 0x1e3444389cb1122))) (q (q (w 0x259c0248e9b111e 0x5446d89c7006e 0xfe00088f512e6 0x34da028c3691319) (w 0x447a870d1ad2 0x1f6002895900a2 0x140a03fc0d71869 0x11d429184b90bc6)) (q (w 0x256401f823100fa 0x272c44289ed000a 0x3a6c447878d110e 0x236c01b89670092) (w 0x447a8015138e 0x2f5200ac9730b26 0x25f4002895900a2 0x271c44289ed002a)))) (q (q (q (w 0x30bc7af401592e6 0x262c3fd88f2806f 0xfe386800111ea 0x24dc028c0050ca1) (w 0x257200ac973002a 0x400782a5018e 0x10c690407d805e 0x34dc4858e388147)) (q (w 0x3bdc4f6800512b2 0x221444385931316 0x1e9c44887c50146 0x32c402889370e1a) (w 0x2434130800111ea 0x10941bb888b074e 0x544c9800512b2 0x36a465e40b192e6))) (q (q (w 0x31c4be8adb0b4a 0x3c4b380330182 0x27b4130802f0bb2 0x3bdc59189cb110a) (w 0x164c68f898b110e 0x32c43d388910ee6 0x447a80d10e1a 0xe9c1af8d368067)) (q (w 0x32cc46d8d1f0066 0x256421280d10162 0x1dcc44289ed000a 0x1e9c4438ef71122) (w 0x264c02889370e1a 0x25cc4c58593002a 0xce00088f51962 0x2f9c2a588b113c9)))))) (q (q (q (q (q (w 0xa6c48687c90146 0xde41bb8b79001e 0xea44a4826106be 0x3bdc0198d91075e) (w 0x221c4f687c51396 0x32c43d388851122 0x447a85931316 0x1c340028959084a)) (q (w 0x544c98051126e 0x1f41d4403392e6 0x2c5414e879b06f2 0x31242e9889080fb) (w 0x1a4c4b38e9b1d86 0xc600880310596 0x32cc1bc88db022e 0x119c03e83af074e))) (q (q (w 0xcc3368667162a 0x447a8593029a 0x1c340028959084a 0x544c98051126e) (w 0xc4007403392e6 0x32cc38488db018e 0x447a80d1072a 0xc6333866d0e1a)) (q (w 0x5745c684a10131 0x1e3444887730092 0x1c342c98c49111e 0x3bbc770890880fb) (w 0x1f407188db07fa 0x1d6c3b28761104e 0x1dcc03f888f0f1a 0x1243868c491122)))) (q (q (q (w 0x447a8051126e 0x2b9c486407d8b26 0x2de46af807d196a 0x221444889ed0f8a) (w 0x259c74d80491892 0xdd400882cb1292 0x23d42c983ad14ba 0x144ac84250002)) (q (w 0x199c02889370e1a 0x2034296897c80fb 0x272c34985431a46 0x221c23688470ee6) (w 0x1e9c5a488851122 0x146c336870d0b26 0x1fc288804e80ff 0xc43848b6507fa))) (q (q (w 0x53403e80d1072a 0x24dc33380330b26 0x25cc00a899300a2 0x1e6c01182808063) (w 0x256421286670062 0x25cc00a8993000a 0x1094527867a8063 0xce591800512b2)) (q (w 0x27946ad85cd09b9 0x109455d8d9f0bc6 0x3bdc4e5800512b2 0x1a0423c85930066) (w 0x1e9c36588871646 0x24dc386800111ea 0xc4658898b00a2 0x23d44b980151326))))) (q (q (q (q (w 0x32f446d40338002 0x3b1c55d81b10c16 0x144ac803304e6 0x1e9c44389cb1316) (w 0x24dc38680311962 0x25cc00a899300a2 0x2c9a019c00111ea 0x14ec4b382c5120e)) (q (w 0x19ec33c897d08e6 0x146c37f86fb0a3a 0x211c4f686cb0066 0x2c8c4488773110a) (w 0x1e9c4c58593110e 0x24dc38680311962 0x447a897300a2 0x144ac84250e92))) (q (q (w 0x564b980151326 0x274c32e81f708a9 0x13c44b388910b7e 0x32c437488f30e36) (w 0x24342c088f51316 0x2bca018c6cb0002 0x15404481ef02ae 0x15e438580310dba)) (q (w 0xc64ac84e312fa 0x3c1d182bd1951 0x33644a9819f0046 0x1ba2019c3730cce) (w 0x8d41868033150a 0x10643a2803116aa 0x25c02984d9085e 0xc600a88bf12e6)))) (q (q (q (w 0xce38584b312f9 0x1f1c50d8e9b126e 0x23d42c5820b177a 0x23c401d404f8002) (w 0x13c46d8103075a 0x199c66c80230f36 0x162c00a88bf11ea 0x42c0803112e6)) (q (w 0x32c42ea403b921a 0x447a85810076 0x24344b980310b16 0x2abc71680ea8077) (w 0x14e58383e506ea 0x5e202ac4090061 0xac01381d316ea 0x3c4c1d48377054a))) (q (q (w 0x14c02a81030452 0x256431b83e5042e 0x5445f80010076 0x220c42a800e804f) (w 0x3a015c3e5160e 0xee584885519de 0x3dc0118ed70759 0x315446d405386f2)) (q (w 0x30cc06881030a36 0xa240078a5d06ee 0xd344ce8d8080ab 0x5dc0a7845d12fa) (w 0xeec0ee811d03ee 0xd7c0d0861300f2 0x15400881070fc6 0xf4c49b870d00a6)))))))) (q (q (w 0x274c4e58b230076 0x224444389ed108e 0xac4ac871f110a 0xc447f48d011a32) (w 0x447a86cb004e 0xc42c58015117e 0x13a008c74912e6 0x236c4ac890d0b02)) (w 0x445b88425085e 0x25cc00087390062 0x4600a88bf070e 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,169),(1,8120705077),(2,5704785945),(3,974901),(5,102815948365981),(6,810742502202318995),(8,139102449475705),(9,2190757759250105664670738095087644),(10,116560380239897),(11,125907236135081),(14,66524815990828),(16,113945095876355877987852324),(17,124259512262803),(18,98964167467073),(20,15385147555811403472916),(21,869298094323638425),(22,125357748953229),(24,1139527266104975456),(25,905324140684058743),(27,8117409665079934451869),(28,5645244165243946835997),(29,846777897163530393),(30,8154023897059201384501),(31,68913383949034579401564205),(34,933438224939442465862746030097),(35,732891939054826204498636382225),(38,121510666346592),(40,12281618457),(43,106114214731913),(44,65289853477495015824629905),(46,7084112740784852410393),(47,99516876611628),(48,14295670953),(49,4612140917727840018473),(53,12544817360413565296669),(54,57728051781671),(55,1581110),(56,16980082845),(57,118211795796064),(59,15385147564608570368041),(65,12282388612),(66,4612231018860734251067),(67,222654191878160),(71,37782916814578032423903268),(77,58488181990142461647066170787612704800),(78,139102852390956),(79,117111478624409),(80,977365239832690760),(84,9187293795359009251476),(86,4612235524109629194295),(92,1134973081157435417),(94,540489683336241191),(95,3726625148993387438105),(97,990910128474759264),(98,6863008549520194945173),(100,238050777505821),(103,4464643538975810011172),(108,207264451928093),(118,7221379649562506696173298448048133),(121,12885893173),(122,37783396506501087670788125),(124,117108861247637),(125,309515538777264968922904731673),(138,117110136389781),(140,1531968),(141,8560320698775009566884),(143,12886376569),(146,1387164214258737197),(147,14611532742962956738636),(149,29016581061176261829918736),(151,4464508418342739378208),(152,8744788134014546944148),(153,1031441425207042221),(156,118210990121107),(157,136901479833696),(159,6896281737547621393248951015292948),(160,99516876472364),(162,100066363891861),(168,4612235524109360660568),(169,60755311661704792778154080),(170,37782916796572980434305056),(177,544992733073653780),(179,7969817698090406297748),(189,3813721466314585450023059886524820024948613205),(191,125908175741109),(195,84628386437704854328713224),(198,139102516633628),(199,196266382737444),(200,125905155678252),(201,136903493492920),(202,7932924209942987178080),(203,36573252999091418627940393),(204,1139531116207931488),(210,5111714453999784876925434979385441),(212,118757994004573),(213,7859155248048000762003),(215,13909408048055239270455),(216,139101174210604),(218,16710893640),(219,3514653),(220,963871487609299096),(221,25691703047370651400871958),(225,107599010086637867270250537),(227,29319661241958691688972317),(228,14832803936),(230,164384102629452),(231,1017934476763349170),(232,136904768659552),(236,238048629727257),(239,96725650673923516201844767),(241,990901879922860128),(243,126035128867289459990429732),(244,1396168114978594847),(255,12214247475),(256,1765464384605634593),(257,4203851099152730105072508142746416425509978120),(260,990910129817165920),(262,1121517267924459716),(265,139102516633781),(267,130307430506668),(268,8458074326306927837209202734571592),(271,88521357631584),(274,12953329760),(277,88521223381088),(279,14832803868),(280,106113677893728),(281,7674714822310257369228),(283,106113677860960),(284,106113677795424),(286,864779649611399265),(287,216061149134924),(288,7084274890716094791777),(291,972888032981229664),(292,89464348029142593159110664),(294,38093843208603221235298223706137040377829551915012),(295,563017030878896160),(296,124825206662251983023669283),(297,16711753824),(298,124258908168355),(305,89464347821974261319671843),(307,136904768659609),(310,1121499123700539436),(312,1139531116745236676),(314,1121514519011049568),(319,136902150922336),(321,75264081699504339678732329),(324,815242252062326828),(325,990902429678772320),(328,136905037226180),(329,125905424130092),(330,309515538777251454825487736857),(332,75264192578191493346689189),(335,8117540287060576018564),(337,1139511872942530604),(339,136904768659655),(341,206721139023960),(344,1693419988264427605),(346,1992455546986249306128),(351,8560307172580884021413),(353,1950094376470749225),(355,933444570951382153886985199656),(357,1031448572972146821),(358,8560320691627646886052),(360,139102919295133),(361,13872496543862459277337),(362,89464347790447414392070149),(366,113643491687321268010688537),(371,207264451928089),(372,15385971734884177584173),(373,65975060070425),(381,52174673558427725714591218487381008421),(383,103070260715127122262466585),(384,12986944727638819987479),(385,125906229436460),(389,545000432607961113),(393,10805780576),(395,9187509989582405173344),(397,544758000333977082971577294898),(398,13134563722822712401961),(403,12544348967910376710169),(405,9187509989582472282208),(409,139103590629589),(411,125908175741091),(412,1032473428561955796013751279621),(414,4612231009513542885417),(421,3501387157625706261008083017318264805100167205),(423,139103590424620),(424,2361403943108284235792),(430,120960776142944),(440,1062949029472403528),(445,217711691915340),(446,139100905971756),(448,14094393507),(449,544988885588303897),(455,175926222905389),(466,11363649243207575085076),(473,37782916796574630708224025),(475,959382731590189211),(479,1031424932129874068),(480,299617156656059790017484439577),(481,118761551298656),(484,13909313461468149473316),(485,9298190449627622637732),(487,8412611580464902881321),(495,37783396429922299873255465),(506,1139547610292060313),(512,14831845460),(520,139104127525021),(526,990910129816895584),(537,4612231018859996078168),(538,207273847660636),(545,12953510032),(548,12550856848),(550,7969952822025367494789),(555,93096623032126378974003241),(557,1693419986854797337),(564,567041827846159142921486672018),(575,69218973125754596474855577),(576,32040223973972566092587012),(577,1711436585059000412),(578,139104060186781),(579,139100369035360),(582,869294245495963801),(587,76473118411316372855619747),(589,11437512780695071825939),(598,59152755433120743936193198454640623620),(599,36573585112554985096347657),(600,118210990448736),(601,118210990366873),(603,11363649242107526488089),(606,959372835650117785),(607,995381837633945628),(608,16711753814),(609,56826302738953347508969618),(610,136904567070873),(611,4381532852986414218824968510939234),(612,136903493329049),(613,8375812721243422630089),(615,37783396461468940560162852),(617,118211795402848),(618,1116976276981882953),(620,16980082784),(624,309521885785522502704942096409),(627,881503981245039526144649830436),(628,1062975420436734133),(629,846776247359135892),(631,118761014427744),(633,114912388055181),(636,959366238043398301),(638,29319661106850701928275993),(640,8707854114569657548940),(643,106389051208817216156344337),(644,4612231007312975994905),(646,13872496525718638207017),(649,114912455172192),(650,114912656949345),(658,3911101602428839280644),(665,37783396506504936565465117),(667,37783433323428041223381033),(668,139101174472748),(671,1031441426146566240),(674,120410818715802),(679,4612172460517820334109),(688,36573732681992429199761428),(690,846786653429897554816791683091),(691,119311173222599),(693,986407079945625696),(694,70126147015730145602445445),(695,136904567324825),(704,92363339210797),(718,119311441764448),(722,119311441666144),(724,119311441272928),(725,37783396411918896882704429),(726,7708107968795251335054472438333464),(727,968391027805913181),(728,119311307448416),(729,1139529467276034144),(730,119311307055200),(734,136903761928288),(735,119310501748832),(736,136903761535072),(738,995415372738592796),(739,8006850814871858249825),(740,7859159753297432428676),(743,756688308335550504),(750,15234908292),(754,563000534916046868),(757,1121521665835868201),(759,208915598630941),(760,93699646983232286051598361),(764,1121522214787023001),(771,563003284097818653),(772,121510733455456),(773,139103053766752),(774,121510732996704),(779,30528070435645666550423577),(780,121510330343520),(782,121509793472608),(787,26296534919090384597655577),(788,37783396371386499431022637),(789,8154442781860312612961),(791,563000534916046884),(793,7140254967139149950700523096711237),(795,1139536612759609497),(796,792313664997619406184848277520),(798,1139532208202743836),(799,7121262966552128692370),(801,207261498900500),(802,8707894651365021622436),(803,15168323635),(804,12986944727088527310875),(805,12986944728738331762705),(807,2398315445104255696916),(808,1499200),(809,120960776274016),(812,120960239009888),(814,990910679237263456),(834,93393504530379916156772393),(837,1387138925356883993),(862,117659824758903),(865,66498779238551853317988485),(866,4612231011161266937911),(867,1387210952025743396),(881,9187455935941516304537),(882,309521885785527021149855522857),(894,129757741392036),(896,228704928669721),(910,1032473428561996332260836057124),(912,616562451879706345881340280994),(916,136903627710648),(923,64382236712511820130320531),(938,1121496924677243028),(941,218255339962372),(942,169328347652115),(943,208923115102267),(945,1387141124380196884),(949,2535568626940742411777438338326564),(951,3481897),(952,4538367472023697268772),(953,3547417),(955,14500537022695069630468),(956,3252489),(960,563007134804385837),(961,215507366297616),(962,136903493353568),(966,3514697),(967,14648101958739508273170),(972,990912329042010260),(973,125906229436562),(974,37783396429922298933616672),(976,940872213290194394525817094160),(981,96717976715812607380430893),(985,959370087072440493),(988,408356786708674301568382375699105685045252),(991,75264081834669510554468520),(993,3547437),(994,3547433),(1000,17946687563785328159506962974660304904),(1002,12544222869320035377172),(1004,693278159549389463959103520788),(1006,84628054184644544429211665),(1009,6936791021115491426437),(1012,324298208920715280),(1014,8117540287063193190533),(1016,12544222867120810532893),(1021,125352715067437),(1026,3383611),(1029,990910129816936596),(1037,25390246441303525124358148),(1039,3252549),(1042,170427993726998),(1044,8707894651364685750405),(1045,118761685950665),(1047,217710416576588),(1049,990909029164671124),(1051,3911115112128210075664),(1055,1441187617906696224),(1056,31434469602905265302405128),(1057,968391031363395737),(1059,3383639),(1063,139102986444987),(1066,846777897163530403),(1068,7859155233203050152083),(1071,13023797650400015990792),(1072,3514721),(1075,250085953230147709618180325384),(1076,3449189),(1081,218256615301124),(1082,15975173134247400906777),(1083,118761685852310),(1084,37782769240638636752740393),(1086,963880281621602393),(1088,30240126713876),(1089,7121289988699245977733),(1092,959369537115234437),(1100,7708107968794513465291524056358941),(1101,94912114086816707875545129),(1103,36573843348955968313925668),(1106,869295895300251795),(1118,13909408034862643454020),(1122,55617266180278545673420828),(1123,2535603290470878943056946906439748),(1124,136903627563161),(1125,7707882690307532032794962535882874),(1126,250093207596888775321025060889),(1128,13872496543862459400233),(1134,102266795630643),(1136,136904567193764),(1149,37783396366882899803652125),(1150,524346),(1153,8043627195683594150051),(1167,16711753881),(1177,14094360739),(1183,136904768495799),(1184,3209999211443603578900),(1187,7933059319583089041556),(1189,1391660117573165081),(1193,1031424932129742981),(1198,15369650354),(1199,299612925157436709688140177437),(1201,1693419985244069913),(1202,14094319715),(1207,139103523274797),(1208,1139536063003795501),(1210,92916786143257),(1212,8560320693827207323829),(1217,17174696153585400665661545812768036687495945199624),(1218,8117504251668567629920),(1219,7859159754946498633891),(1222,1581114),(1228,963853891261964377),(1229,106389051204313617468227613),(1231,16980353181),(1235,8449581680390569140357),(1237,12953034875),(1238,75264081834659613808853145),(1239,3416373),(1240,3088693),(1241,1121513417821560985),(1246,208915598770235),(1247,3449141),(1249,136903762026592),(1250,3911115109376611991556),(1253,3416405),(1256,16980353237),(1257,3547457),(1260,169328750534692),(1261,3481957),(1263,4538385488073688784932),(1264,8449568162992671105172),(1268,1031448572972048517),(1269,545000433077723168),(1270,3383607),(1272,16711590057),(1273,124259512311955),(1274,136904768413877),(1275,37178933551661625973080100),(1277,136903493345433),(1278,3416445),(1280,4612235510914415599641),(1281,120411020501088),(1286,169328750534676),(1287,3514709),(1288,3121461),(1290,1387164214258737193),(1292,139103590523081),(1293,4464643538976615301152),(1294,136903627571296),(1295,1121514517668733024),(1296,1387164214124494893),(1297,1387137825644060713),(1298,16711868617),(1299,4464643547772708323360),(1300,120960775757920),(1303,217903139613466025860607934472),(1304,1711453628697362517),(1306,7896107249999589056584),(1307,990910679572750483),(1308,30528587061584316315639828),(1309,129757741752521),(1310,68916889258322026468835528),(1311,119861063262405),(1312,2048741264040418498981349084528648),(1314,3547445),(1316,89464237222574612355031048),(1320,972888033383817312),(1326,846776246755033220),(1328,3449209),(1330,10201243713),(1331,8117540287063797440674),(1333,228702781046816),(1335,209461327560736),(1336,16711983288),(1337,110511523045513),(1339,16980287676),(1341,125908175700131),(1342,8560320693827207323812),(1343,10805813344),(1344,138554371711148),(1345,3911115109377417396240),(1348,16980353120),(1349,136903627808952),(1350,16711983320),(1351,136903694672053),(1352,136902688022681),(1356,1121499673590669476),(1360,8560320698775009304709),(1361,124259244089522),(1362,125908377215140),(1363,136901345615968),(1364,1139531116543770772),(1366,14832345184),(1371,11843354688057827164196),(1372,7859159751647628124313),(1373,139102986444981),(1375,32039855012065095822385156),(1377,1139527817404907668),(1379,124258908299445),(1381,139102986395805),(1382,563009331411771440),(1383,169878908960800),(1386,8560307172580884021410),(1388,544986138285875268),(1391,1031430430157873305),(1393,1391648022005620768),(1394,139101174472732),(1396,881488572200419183259267137589),(1399,3416365),(1400,8412670170687277965337),(1404,2398315446753187594260),(1409,16712015944),(1412,846777897163366547),(1417,7932928714643804045465),(1419,92919940923524),(1421,37783433323401100503883788),(1422,972894630654935187),(1425,3416421),(1432,1387141124380270633),(1433,170427993727014),(1436,545000432003981360),(1438,208915598639163),(1439,1711436583582261277),(1440,14020088505352818696221),(1442,3088681),(1445,3514649),(1446,1139510223138218132),(1448,139103792046285),(1449,139102986444828),(1450,1499280),(1453,3416349),(1455,3210026235240525332505),(1456,139102919499930),(1462,12550824068),(1464,103914385932340),(1465,36573843362444225194147860),(1468,11437512782895236112425),(1470,1581200),(1471,206716306915383),(1473,8052849504587070771455789512204306),(1475,1387164214527172649),(1477,136902688120985),(1479,84627943648301887787311124),(1480,136905037226148),(1483,136903627645081),(1484,102762421346446116274118676),(1486,7221379649562506678158901750562836),(1487,102762421346442267177951261),(1488,129757943210148),(1489,1139527813981954144),(1490,2048741269480400219812491260272662),(1491,175926222757913),(1493,36573252999098015563456544),(1494,1031448573240443021),(1495,8449455562006669402260),(1498,36573843362462368478339104),(1502,36573843403005761583185949),(1503,990909026748538976),(1504,206716307046455),(1507,4464580488581161066532),(1508,7859159753297432559769),(1509,1139547059998621724),(1510,136903493427353),(1513,106114751766686),(1514,1396163716932059161),(1516,15532644956004581916740),(1519,15385147560757058314260),(1524,169328482099236),(1525,12544339963460102823956),(1530,13909408037062270689353),(1532,767592950393374635976808652853),(1533,1711436584387780667),(1541,27917819952),(1542,1387141124380139545),(1548,1711436585864273949),(1549,1711436584387567645),(1557,11474271148208413655048),(1558,217903743080170592250078871560),(1563,206716306989143),(1565,84628054391824420939399176),(1567,66497856833785376866992273),(1570,36573843421020160629440532),(1572,13872496543861586862121),(1573,139103590588621),(1576,175933403701289),(1577,9335119975916029411356),(1584,12953460905),(1586,13909408032113864384580),(1589,106114751733918),(1590,1387138925357015081),(1591,1139541012684046364),(1593,4612231018860734382172),(1595,107598235323379625314517013),(1601,12483272827),(1602,4464566977782278955049),(1604,125356406538277),(1606,117659958976631),(1607,37783396461468940426248280),(1609,954846692007223385),(1613,59157542089216054855065195877501272085),(1615,4612122914324446879769),(1624,125352446599209),(1628,136901613322292),(1629,120960775880800),(1632,136903694753973),(1635,30528955996465789566951449),(1636,175926222889001),(1642,136903694672025),(1643,107598382910851810972770345),(1647,20737171488),(1648,14362288247),(1649,16980328636),(1653,139100905906204),(1655,6936804533563640979589),(1656,4612140924325849374761),(1657,37783433336941040000933929),(1660,175926222905385),(1665,614076294861681134167680811156),(1666,869298094457921684),(1671,13134568226422339739683),(1672,819754096349077556),(1673,139100905971740),(1674,139102986346524),(1675,1121502422235455648),(1678,68916741670855888258506900),(1681,139104127500388),(1682,238048629858345),(1683,175928370536473),(1685,4612172457769041264672),(1686,5030513007506928803144281770623124),(1687,7859155248048000762009),(1690,89464348029139843910148101),(1691,767558489697981452629196275716),(1692,124259512541362),(1696,84628054184646193965113349),(1697,99517816127620),(1700,84628386437721347741392904),(1701,76472970796833586428920008),(1702,103915996815404),(1703,103915995889692),(1709,3726688208735562776580),(1711,11437512782895235981337),(1713,136903627808966),(1717,13134568228071808999492),(1719,176480005865580),(1720,175928370536479),(1721,69218973125745250625945748),(1723,36573843402999164513419293),(1724,990910679572963476),(1726,990912328639078547),(1727,1139536064815923381),(1739,2393542227302386202213211216969736),(1741,11806353092075116109849),(1742,1441205211434975257),(1743,16980222140),(1745,16711852233),(1747,208915598696540),(1749,84628386370166254490329113),(1753,990910679707459780),(1755,103367511432038939215175750),(1756,176479871082532),(1757,1387155418165714973),(1762,1711436585126092892),(1769,26598766346961997491544072),(1770,32040113316027771239383056),(1771,1441205211434917905),(1772,37782658542155949037494313),(1773,14611532742964030554209),(1775,208915598680155),(1778,1711436585126076507),(1782,84628054391824421409202184),(1785,6937351642939786918200585111257110),(1789,16624242828372074685399044),(1795,563003285439946777),(1799,208915598762029),(1801,16711688361),(1803,1396163716932083737),(1805,107598382910851808959569961),(1813,544988886930464797),(1814,842274297536028825),(1815,14020912673430140526628),(1817,4612231007312170688537),(1820,36573991008492346287743012),(1821,1031427131153162388),(1822,4464580488581026824228),(1823,36573991008492346287759396),(1824,208915598762085),(1826,136903694655641),(1827,36573843380488864300179485),(1828,6715371477258046119973),(1830,84628386370159656816549908),(1831,954846687443263509),(1834,1693419988264460329),(1845,138551418126390),(1846,1031445275377049801),(1847,846777347407552660),(1855,68916741670855888258367620),(1856,14832803997),(1858,1499194),(1861,869298094524989597),(1862,2535603289261842402443279603408941),(1864,32040260867454665727688722),(1865,812120101421584147895967424520),(1866,14611532742964030513249),(1867,66497819940297229112336524),(1869,109959283810345),(1875,1139531665762648237),(1878,16980476117),(1885,9187293798107452743828),(1889,139104126533676),(1890,1319071),(1891,139104127500332),(1893,139104060399829),(1896,3579060210200035606557),(1905,37783433260371048564760596),(1908,1711436584656314445),(1909,113944653095951862283403284),(1911,84628386437713650757320721),(1913,8449599694786998206597),(1918,29319144589002841736323097),(1920,846779546632364180),(1923,3726535067105235435561),(1925,2398315446753187569689),(1927,130307497607341),(1928,125357748199465),(1930,125908712857797),(1931,824258248618221716),(1935,495231025565569714135125794841),(1936,136354744041577),(1940,1121496924677242901),(1941,117112149655684),(1942,1031441426817654949),(1943,846777347407585433),(1946,824258249222234265),(1947,391859900516835353),(1951,139102986395821),(1955,12544330956260780974100),(1957,208915598630997),(1961,564565343267803087557919940633),(1964,990912328638898323),(1969,990910679573217413),(1976,940872212515399634725365858320),(1977,130307430383661),(1978,12544240881519320178708),(1979,1387155418165714969),(1981,563015381611454496),(1983,9798975523),(1989,12544231877068844466196),(2000,108312969625746),(2014,30528070462662865798299673),(2019,1387155418031357981),(2022,126035128835757664656597069),(2027,11400511223751936237593),(2044,554009280526164000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2376025 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2c61b8219110d 0x16ac49b84b312fa 0x1aac35385f30b16 0x9e00088f51d36) (w 0x2b641bb8d3912f9 0x1a44011846d001e 0x24341b8829d1e1e 0x3a6c33382cb004e)) (q (w 0x1a8c3538cb10d56 0x9e00088f50be6 0x13e49b86c51291 0x14e08389531c76) (w 0x29744a48c1b1a9d 0x156486829d1c76 0x3440818beb1461 0x2434029805480fb))) (q (q (w 0x252420b8e6e80a7 0x2ef45fd893711b6 0x1f402985ab0b02 0x1c7c44389cb13fa) (w 0x14e2c585f30002 0x804025834505b5 0x11ec11f87790c9a 0x3d2c09388370cee)) (q (w 0x2fd43a18c651bae 0x218444887c513a6 0x27f42418fcd111e 0x14c4c585f3110e) (w 0x447a80270e3e 0x9e4c9858b117e 0x23d46588bc100dd 0x4e44be404b8002)))) (q (q (q (w 0x3d2c12640538e16 0x14c222893700ab 0x3441d78289016a 0x259c23d888513da) (w 0x108444188bd08e6 0x221c3a187fb121a 0x447a8cb10096 0x162c2f983e51316)) (q (w 0x4e47bf4053917e 0x25f441785210eb6 0x14c7a387d50a86 0x1fec48684211106) (w 0x3f344e584830e86 0x259c23d85f3110e 0x22fc02588bd08e6 0x221c4fe898b0b16))) (q (q (w 0x1084015404b8096 0x227453082aa8057 0x103c46d89491836 0x25640258adf0846) (w 0x264c45f858b004e 0x1c640198e9a804f 0x23d45bf89370e3e 0x2cfc4a440338002)) (q (w 0x2b7c211840f11b6 0x25f2025c8bf13fa 0x12c42df846d02f6 0x1fec13989670d02) (w 0x24dc486870d007e 0xf94222848d088e 0x23d4658898b046e 0x211c4c9804b0002))))) (q (q (q (q (w 0xcc4438b23110a 0x2d5201fc8bf004e 0x236c6a78103187e 0x12e48685e30c02) (w 0x11cc4b385bf02f5 0x25f43858ad908da 0x113c025807d032a 0xcf44fe89cb07a6)) (q (w 0x12e00088f51316 0x180446d822b006d 0x2ab401b40538bc6 0x36c02a40378456) (w 0x2c8c4e580ed0052 0xdc46d402993fa 0xf7c4a480530052 0x243402589370e1a))) (q (q (w 0x23d44c58cb1067a 0x6bc4a440298002 0x40c79a8e3b126e 0x1f471d8948806f) (w 0xdc46d8601167e 0x314444389fd1396 0x274c01f89590052 0x224444389ed108e)) (q (w 0x447a8033110a 0xa60138993117e 0xf4c589844f02a5 0x4f443b403386e6) (w 0x114c1ff8450806f 0xfc1238948807f 0x15e44be8033006e 0xa42b9858f12ce)))) (q (q (q (w 0x22fc4b98011004e 0x12c44ac4033802a 0x15e44b3897d0066 0x4401380290b1e) (w 0x22fa008c973002a 0x26444b9813b00a2 0x1fec4c140158022 0x3a2c68b833f121a)) (q (w 0x38c46d82310846 0x262c2398a2f01a2 0x147409480490506 0x1a8c4be88bf12ce) (w 0x287c2b985c10b7a 0x23d466083e70e4a 0x22fa013c9370002 0x9c4ac8005154e))) (q (q (w 0x444c88973002a 0x1e6c3fd8acc802b 0x40c71683af1292 0xec48685811612) (w 0x9e000899107da 0x2b34014c9ad0ff5 0x38b46a789490b02 0x1445f83ed035a)) (q (w 0x4008899112e6 0x160401481548067 0x181c4a48415121a 0x5401988db0416) (w 0x26444b98005117e 0x153a019c0010022 0x243446d85810052 0x4019803b004e)))))) (q (q (q (q (q (w 0x1445f83ed002a 0x9e008899112e6 0x1604014ca6f1681 0x236c48687fb0416) (w 0x3cbc01d8b090f36 0x22fc1f680011532 0x1fec0144033800a 0x82c4c980010b02)) (q (w 0x259a014c95911b6 0x1ccc01bc5371522 0xa448684151292 0x22fc00088f51316) (w 0x26444c98033000a 0xa74794402992b2 0xffc39984371dc6 0x259c464897d1d0a))) (q (q (w 0xfb446d80290bf2 0x9c0198005117e 0x26444c9801512b2 0x262a013c9730022) (w 0x252439984c5006e 0x22fc1f680271c5a 0x447a8959000a 0x26444c9801512e6)) (q (w 0x3a3458140278022 0xf9c53840298d46 0x130a019c0111322 0x259c66388db114a) (w 0x108442a88bf0d6a 0x330400088f50dc6 0x262c4c883e70e4a 0xdc014890c806f)))) (q (q (q (w 0x26ac2b980331316 0x9c66083e70e4a 0x542f980111322 0x243200ac9731326) (w 0x106c48640278842 0xce213890c8053 0x243201bc3571219 0x1054486403f8536)) (q (w 0x14636f890c8097 0x2432029c311086d 0x1ec48640558dc2 0x1f619a890c80f7) (w 0x243203fc3110619 0x1e4486409786a6 0x266196890c80f3 0x202051c3110dd5))) (q (q (w 0x1d448640818622 0x2c65a6890c80eb 0x243205ac31115d1 0x33ac48640b797a6) (w 0x306697890c8177 0x2432063cd171219 0x13e448640cb9d2e 0x36e5d7890c81af)) (q (w 0x2432071ce3b1219 0xb34486400b8016 0x2a6054890c81d7 0x2432076c1331219) (w 0x13ac48641019a5a 0x45e0d5890c821b 0x2a02099cf0f1219 0x1b0c48641358622))))) (q (q (q (q (w 0x4f679f890c8273 0x24320a1c8551219 0xc440064017802e 0x51e481890c801b) (w 0x24320a7c9871219 0x33bc48641539112 0x55e3f1890c82ab 0x24320accab91219)) (q (w 0x1ecc486415d9052 0x5a6753890c82cb 0x85a0b5c3110795 0x694486416f8622) (w 0x5e6243890c82eb 0x24320bdc48d1219 0x11fc486417d897a 0xee01d890c830b))) (q (q (w 0x25ba015c02b1219 0x2564212802b0c6e 0x18ac538816e8057 0x6563a58d9f0e92) (w 0x67e00884c51321 0x262c139871d14d5 0x236c2fa820b033e 0x170c4b387250d46)) (q (w 0x444c883ed1c8a 0x23d429a802b068e 0x2dc4038402b8002 0xea038c993070e) (w 0xfb4038802b06fa 0x14d400889911326 0x236c6638b028057 0x1c943a481b11d86)))) (q (q (q (w 0x1465c8959084a 0x14d40088991070e 0x65201dc00111ea 0x1d2455d803b0822) (w 0x144ac8cb9084a 0x264c1c3802b117e 0xae29a80111322 0xee27b84fb0aa9)) (q (w 0x186408889c30aad 0x15747d083ac80e3 0x44406b87070a56 0x270c6a680710c32) (w 0x65602f8fa080e3 0x520cfc225018d 0x520d0c78502f2 0xfc79541a38a6a))) (q (q (w 0x6ae0cf8958834b 0x1c8c4be869b04e9 0x6be0d189731386 0xfc02f8f2b1a39) (w 0x81461541b18742 0x1242c2812917aa 0xda44b388bf11b6 0x1c41ea8da3126e)) (q (w 0x6ac2e781a312e6 0x1c4c0d083eb07da 0x1345334071835e 0xdd40a981471e56) (w 0x270c50180711292 0x1c60bc81a312e6 0x1c40bcc37d0029 0x68e026841c8343))))))) (q (q (q (q (q (q (w 0x25f409485851859 0x259c10280490346 0x353c49b8369117e 0x280c4ac85cf1b46) (w 0x270c1ea83eb073e 0x252455381a10f0a 0x1c4c0cf80710096 0x67e1be8a7680e3)) (q (w 0x4543f641a19326 0x68e2db8a671e56 0x45401f8d4f0759 0x1c820d5c7071e56) (w 0x353c1d683af0e0a 0x16842528113007e 0x25f20d7c1a314ce 0x1c4108893716be))) (q (q (w 0xb406588da8367 0x156c0d9894901da 0x16840d7800f01fe 0x68c4ba81ab14ce) (w 0xfc00740cb8e26 0x16ec1d58a370357 0x6ce06588bf07da 0x16ec45380a9035d)) (q (w 0x1c1c1bc8d79001e 0x2a608a80cb0366 0x53a065c10b1d75 0x236a0a7c3770096) (w 0x1c2054c0a901ae 0x35e05481a10c0e 0x21ba0d5c3790355 0x19f44c541af83b2)))) (q (q (q (w 0x11b478888bf035e 0x156c32f85cf04c2 0x45438481a3022e 0x53c4d98f2b001e) (w 0x9b4025815301da 0x2a406b894906ea 0x4a442f40a98e26 0x11c4366897d0136)) (q (w 0x19f433d85a1068a 0x9840d8865f1082 0x5d42e48f2b0e12 0xdd40258153029e) (w 0x165c0248949035e 0x262c49b89670c0e 0x8446d185e3035a 0x132445f80b90bd6))) (q (q (w 0x1ce403880a90e26 0x8bc054409b8342 0x1544546409b8136 0x2a404d830311c2) (w 0x3c55181b88137 0x1d5408980ff0bba 0x2a61ea83730196 0x3cac563869713e9)) (q (w 0x26c054803f00be 0x4340d283ac8137 0x54c0a38f2a8153 0x17c79540b98096) (w 0xf9c0b2405f807e 0x156a065c09b12b2 0x256206bc8330152 0x26e04d80cb004e))))) (q (q (q (q (w 0x32e23d80e71739 0x3a073c09b02f1 0x4341f68b0902aa 0x25640738005117e) (w 0xea2073c09b12e6 0xf9c1d7803f1a86 0xfe0738027021a 0x41c1f682a3001d)) (q (w 0x26c00a803f01ee 0x26c4b98005117e 0x7dc06340e792b2 0x25cc01f80d1171e) (w 0x21143b980e70136 0x26c4b980711732 0x259c47a803f01a2 0x3b607383e70e52))) (q (q (w 0x1c9207bce1301cd 0xf9c39385c70d6a 0x39c04d8071029a 0x17cc3a58992820f) (w 0x3dc07641138bc6 0x25cc07380270226 0x1c608380710136 0xf9c39286af1315)) (q (w 0x1c645f807101ce 0x1c9a04dc0c701cd 0x39c1f3809b02e2 0x1a4a01fc03f00e2) (w 0xf02038c30300a2 0x447a409b8e1a 0x3c4464d8b98818f 0x283c4c580c712ce)))) (q (q (q (w 0x39e3fa89db0fee 0x49a076c0e117bd 0xbec4ec40f78eb6 0x41e1b18811135e) (w 0x1e0a089c12d0775 0x2f415782490122 0x1fbc4f68b3308aa 0x26fc40987f50ede)) (q (w 0x371433f4091942a 0x2f636984790bfa 0x45e74a8ee906f5 0x2502093c26f1df9) (w 0x182c2e2412d81d2 0x4a40248a40828f 0x1e3c08b414f81c2 0x35408bc9af13fa))) (q (q (w 0x8446ce8af91022 0x26bc3ae811682ab 0x2cf41a589d8822f 0x5961b189bd0e66) (w 0x34e09180d302b5 0x3fe1bc80ff01b5 0x79a091cfd71eed 0x1e820adc2730daa)) (q (w 0x15620b8c7331136 0x1fa20bac05f0742 0x37546db85630602 0x51e39c814682f3) (w 0x5ea0d1c3011bf5 0xddc53d417b846e 0x2e629480b8834b 0x16e40858b1d08d1)))))) (q (q (q (q (q (w 0x14e453b41af8912 0x6ce5c389488363 0x11b42f18da70cf9 0x98402f81750aae) (w 0x306060804b1e02 0x4520bac23111b5 0x40608083fb0286 0x1e120a1c20b0c9d)) (q (w 0x186446d41b987b6 0x7162d28bf88383 0x2852019c03311b5 0x41446d41cb8d0a) (w 0x178c2fd855d020b 0x10ac1688d2283a7 0x8ac46d41d9890a 0x7be23980b483cf))) (q (q (w 0x16b20f8c00711a1 0xe3c22c8ba703f6 0x224444389d313fa 0x7ee06c871e83eb) (w 0xda45bf82c71671 0x16422142018e1a 0x8561f3878480b3 0x236a10bc4f11ee5)) (q (w 0x3f439b41118222 0x86e0038d108433 0x25ca10ecae31445 0x8864918993007a) (w 0x882111c1ad097d 0x88600889230006 0x87422f86f91add 0x8c64d782e88457)))) (q (q (q (w 0x8d633086cf0cf5 0x237472485791c79 0x8ee489892f1262 0x23740cbc58f032d) (w 0x244c497892d11ca 0x51420e81488487 0x18241ae414583da 0xc140c581cc8293)) (q (w 0x194a0c5c403080a 0x184446d41cd89da 0x88e11188da83db 0x2b1a123c011023d) (w 0x17c2ac424d8a52 0x184c46d405f832a 0x1662dc805884b3 0x46a12dcd231325))) (q (q (w 0x1aa08dc669051a 0x19b40ec88db05fe 0x6ec1678d9680d7 0x1b407481290af6) (w 0x77446d41bb86c2 0x16d4304855683b3 0x35e405441dd8a52 0x1c1c054425d8aae)) (q (w 0xd1c03b8c0a8153 0x944164831e84cb 0x198c17e836f1a1e 0x2e7c050425184e6) (w 0x337c5c340a18fe2 0x27b4749817084d3 0x221c4fe8885100a 0x1c34624888f0f1a))))) (q (q (q (q (w 0x228c60c871682e3 0x114c123426b9122 0x18f4565894884db 0x2e82009c8db0026) (w 0x105c46d42758d96 0xa064cf88da84f7 0x31a141ccc9018d 0x20444d7828998da)) (q (w 0x377c31c42838506 0x18840b4428f9dd2 0x352c6d589c282d3 0x1d2c6d180bb12ce) (w 0x2e1c3fb8b4b1322 0xfda14dc05105d6 0xa764e187850ad6 0x183c294829b1d85))) (q (q (w 0x252214dc8bf013a 0x274307829b027a 0x7600e809d1d96 0x2760028973029a) (w 0xa7a09ec0031321 0xad40878619048a 0x5846e981fd11b6 0x43e068800512e6)) (q (w 0x16144be81c90419 0x11c16b8345021e 0x2a344c58c890c2e 0x270c39186a30092) (w 0x25cc3c283f70762 0xc17582c1000a 0x2d2c229814d070e 0x28343fa876f0fee)))) (q (q (q (w 0x3a1409e81b501a2 0xe1c229878507ee 0x25cc17582c1029a 0x43e001813d000a) (w 0xa42076c0ed0e01 0x26fc4c5889d0ebe 0xc1758a0d04d2 0x4f4087821101a2)) (q (w 0x3b607688da82c3 0x259c0c9844b07ed 0x114c3fb8b4b1c9a 0x25cc160814d070e) (w 0xc10882eb000a 0x9844708c888327 0x25240c9c1930726 0x34409e810f02c2))) (q (q (w 0xc17582c1070e 0xe1c0c98990821f 0x252400182eb0582 0x64e6b8828e82c3) (w 0x52402641b59c82 0x264422989c30aba 0x144b98161009b 0x25ca0a4c003021e)) (q (w 0xc0878005009a 0x27f44398dda809b 0x8ac40886f90da2 0xbac1a38d9b043a) (w 0x93a0b0c2110006 0x14043658d271b72 0x29c057803504c2 0x1e409c8ec50482)))))))) (q (q (q (q (q (q (q (w 0x53422985291e56 0x236c014800b0422 0x43c0b0894901c2 0x394026800512e6) (w 0x144b9855b0292 0x3a044b940af821e 0x236c057810f800a 0x228a057c14901c2)) (q (w 0x52600182eb10ea 0xbac4078805020d 0x26f46ef87330006 0x41e0a48b3d0bee) (w 0x13602680af1a4e 0x732057ca7f11b5 0x270c14e84dd09ea 0x5341c38453027a))) (q (q (w 0xbac160800512e6 0x4f64c9804d0006 0x112c69381071291 0x64a083c993027a) (w 0x20444df86cd113a 0x24dc08b8a15011e 0x4f413b804d08da 0x23e00182eb1326)) (q (w 0x90404681071316 0x41e09e8453029a 0x114c1fb8a711321 0xbac160814d070e) (w 0x3d6400741178006 0x14a43088117066e 0x25cc08384951e2a 0x8f44c9804d000a)))) (q (q (q (w 0x41e09e8453029a 0x25241a68449011d 0xbac13b826902aa 0x4f410889930006) (w 0x262a047c1070112 0x7ac2a2808f1e2a 0x534229823d020e 0x4f4026800512e6)) (q (w 0x9a4175408f9326 0x41e09e82110006 0x45c294808312b9 0x41c4c584951e2a) (w 0x264c026800512e6 0x4e410c800e809b 0x2524014800b021e 0x23c0028973009a))) (q (q (w 0x1b444fe80f68017 0x39406a83650db2 0x193c10e822b1022 0xc17583471b36) (w 0xa609e82111326 0x4f4014800b01d9 0x3840a1400b9326 0xbac005809d11b6)) (q (w 0x20c1fb40298006 0x1a1c4c887090e4a 0x14a45548683092a 0x114c3a38c4b09ba) (w 0x344160814d070e 0xd1c137821115f2 0xa431282eb013a 0x2c001800512e6))))) (q (q (q (q (w 0x2b2c0d9898a809b 0x144b980290c4a 0xbac41f8811135e 0x844001800b013a) (w 0x3c2c0094029809a 0x26444e187230d46 0x2741a3826f1316 0xa475686cb05d6)) (q (w 0xc005800512e6 0x137414e89908027 0x2c01480131896 0x25cc00182eb0582) (w 0xe1c229814d000a 0x2e2dd8a8c8007 0x15ba009c003117d 0xa6009800b8016))) (q (q (w 0xe2c3a1826104e9 0x1d1a026c9af13fa 0x29427940839d8e 0x2762cd8966811f) (w 0x3222052c03f1321 0x479040d58002 0x2e61ba80b881cb 0xb2a076c66d04b5)) (q (w 0x2bc406340f78cce 0x43e4f88316820f 0x31a08bc5b90309 0x1c3c08941398d4e) (w 0x4f638781ba8227 0x26a0a4c585029d 0x1c4c035409b8b0e 0x40601f810080d7)))) (q (q (q (w 0x236a0a7c19b11b5 0x188c46d4155833a 0x1ee03d88da82c3 0x236a081c10311b5) (w 0x108c46d40fd81fa 0x64e20f88da830b 0x236a0cdc22911b5 0x8b446d419d844e)) (q (w 0x1e603c88da8377 0x236a03ac07511b5 0x187446d41cd8c1a 0x7f610f88da83d7) (w 0x236a0ebc1d711b5 0x75446d41db83b6 0x69e0d681a683ab 0x18aa040c1ad0101))) (q (q (w 0x6b4029420d835a 0x23e04781d880a7 0x32ec51481fd0115 0x7f628980b2835b) (w 0x28f210ccda312e5 0x61a01dc5270076 0x12045418041003e 0x27b44238df2803f)) (q (w 0x61e2f1815a8083 0x157210ec5851875 0x1e6210fc1050382 0x9dc3b5422783da) (w 0x9dc0c78e1a8453 0x8ae082880a831f 0x8b61f7819b08d5 0x14a11ec66b04a9)))))) (q (q (q (q (q (w 0x221c46842418896 0x35ca122c6a702b6 0x702127c5b50216 0xb40ec4255840a) (w 0x353c0e0825c84b7 0xa141d642698222 0x344c08883a884eb 0x9d61bb8274850b)) (q (w 0x3952147c0070e35 0xa4600381b31362 0x1241698b451491 0xa760518ba08537) (w 0x18ea14fc0031245 0x214c32580931bda 0x3904774823f1506 0x144e889728127))) (q (q (w 0x12447798d7e8547 0x144b981151066 0xa7c1bb8379001e 0x31c270898a854b) (w 0x264c4a489c30e66 0xdd43838f63054a 0x4541bc800f1de6 0xa7c1bb800512e6)) (q (w 0x24dc36289908553 0xaa407282ab9292 0x45477983731326 0x25cc1bb8379001e) (w 0xa9414f8375000a 0x5340008d028553 0x25cc08a88331f42 0xde41bb8453000a)))) (q (q (q (w 0xace14f82a9007e 0x14242ce8c8d13d5 0xad6102800512e6 0x181c5af859d12fd) (w 0x31c78882b51272 0xdcc1598d4f040a 0x3bcc24587071ec6 0x25cc08a8833001e)) (q (w 0xfc1bc8377000a 0x762159c29f0552 0x7de0fb82051a9e 0xa7c1ba82b31291) (w 0x1c3435289ea8567 0x24ec4c7896b132a 0xaa401f81f70566 0x122c0168373054a))) (q (q (w 0xde40078ef31066 0xddc0028973022a 0x1c344f541f7853e 0xa8e15181f6854b) (w 0x125415081350d25 0x3c00289730e0a 0xa7c0fb837706f2 0xa544c941358546)) (q (w 0x252409a898b018e 0x724151829f06ea 0x4d60fb800512e6 0x28040fb80050801) (w 0x4d401f89950e66 0xa7c1ba89490546 0x24ea09ac1f70bc6 0x27f4530873f08b6))))) (q (q (q (q (w 0x84422c88111026 0xdcc00289730392 0x4d40fb85e3053e 0x15cc226809c8393) (w 0x25cc1088254852b 0x3fe40e44255800a 0xddc1bc800f052a 0x1c1c0028973053e)) (q (w 0x4d609a81f704aa 0x1bb4386873f1275 0x204c4fe8a610e32 0x274409a41c99022) (w 0x4d60fb800512e6 0xeba0fbc59f0995 0x96426e41038206 0x76e0aa81da84ab))) (q (q (w 0x2dcc0a880d10b5d 0xf3c251811d013a 0x39fa0a8c07309a6 0x5b41138559147e) (w 0x26004814f10b2 0x22a0a7ca730305 0x7d438c408b833a 0x60e0b7820c82db)) (q (w 0x11ac0cec03716f9 0x58403d81d883eb 0x35c2d8825a80f7 0x58608882690382) (w 0x8361a484331505 0x2a0c4e281211ddd 0x1c3410682d504c6 0x126c5c141218b32)))) (q (q (q (w 0x20bc0908341055e 0x182c06141218e1a 0x8360e08cba8187 0xfcc0fa42279386) (w 0x20920cdc0330336 0x221c6244259823a 0x1c345809d135e 0x22740d4873e84b7)) (q (w 0x3c4423989bf0ee2 0x31c06a8967142a 0x247c1c3898b03ce 0x79c10642638b82) (w 0x98c49b420d8b82 0x83610689730276 0x2642131cf11018d 0x2a9c4c8420d841a))) (q (q (w 0x8361068923052b 0x7360e681eb09b9 0x7ae1068535048d 0x25cc2da8269023d) (w 0x31a0f5c20d03d6 0x25640f5813904ca 0x1d2a09cc98b041a 0x4e44c981470176)) (q (w 0x24dc36581ca83d7 0x259c09d84730e8e 0x4ee11189931322 0x2a9c4ca81471a29) (w 0x79c65d41cb9246 0x72c09d85bf0446 0x94c4c8413b9316 0x63a111cf11041b))))))) (q (q (q (q (q (q (w 0x634365894906c6 0x87c23689931d5a 0x88c09d89730b6a 0x4ee09c81cb1316) (w 0x170432e82170e8d 0x4ec47c88f7028e 0x4ee09c81e703d6 0x163c28683c91c79)) (q (w 0x72e13b86a708e6 0x47a09cc1391325 0x4ec09c81471a2a 0x4ee00989228273) (w 0x7ae4ac81e7814a 0x51c45f8d15053d 0x7ae09c81ea842f 0x47c6a780af02c1))) (q (q (w 0x7ac4ac8a6512e6 0x204466441eb8272 0x764033832315de 0x262c36a834704e6) (w 0x18c4a4827b015e 0x25cc08881c11316 0x4c49181eb14ca 0x85c4c9813912b2)) (q (w 0xa6a009c13912b2 0x31a031c34719c2 0xc4c65d40138026 0x9dc32181f0815f) (w 0x259a0f5c5930273 0x1fdc50780ef1eea 0x25f410682771f8e 0x85e00989231316)))) (q (q (q (w 0x85a10fc2771f8d 0x19f210bc973048e 0x3c444b384731f16 0x283c4ed82531316) (w 0x87c4c887f70fea 0x262c491827701de 0x9964b982470c02 0x1bec2a385e3015d)) (q (w 0x3bc2d484730cfa 0x276c13b87f7141e 0x2ba134c21f0fea 0x16a4134896b1512) (w 0x262c111820d1246 0x85c13282470026 0xa52106c9730026 0x1445f820d048e))) (q (q (w 0x242106c95912e6 0x33c4541823f068a 0x26fc44e85ef1c82 0x1dbc023827717d2) (w 0x27b41b081130fea 0x11e13b8be90fde 0x26440238da312cd 0x25f412c84d2808f)) (q (w 0x2fa43f789ed008e 0x27ec39189370d46 0x16d449182771322 0x42c1208e6e808f) (w 0x262c14a80468123 0x11e10689590026 0x131c6464113823e 0x4dc02f42178dde))))) (q (q (q (q (w 0x42c0b380911e2e 0xaac08580c080bf 0x221c59189fd00ee 0x24dc35387131782) (w 0x44c39c85b500be 0x2564009898b008e 0x27440574047841a 0x83402385b51326)) (q (w 0xdd40258100808f 0x256402381e680bf 0x259c02488668123 0x26441a3820504a6) (w 0x11c4c588bf0122 0x13a048c01312b2 0x814457404f8d4e 0x9cc36a879d099e))) (q (q (w 0x1a9c09d804f00be 0x1c2c0a8897c809f 0x112c4a4873313d6 0x22fc102898b0d4e) (w 0x8340238091009e 0x13e4c5801312b2 0x24ea02fc05f0555 0x4d4080837d054a)) (q (w 0x25f2057c8bf040a 0x24dc4a486270412 0xd1c4c989d10426 0x83409d80af117e) (w 0x4c4ac8047009e 0x2be4c580910d4e 0x256410681a10275 0x206a060c047009e)))) (q (q (q (w 0x34c273868104a2 0x1dcc3e18b231a82 0x1c6c4428891110e 0x25f4031870b0b0e) (w 0xd1c13986a7040a 0xec0fb8ac680c7 0x5bc03185270b3a 0x84c75689490d96)) (q (w 0x14d445f899313a2 0x24405780c11316 0x834023813b009e 0x4063801312b2) (w 0xee3668d6a8027 0x248a023cd4f0205 0x2642027c003014a 0x18e45f80130336))) (q (q (w 0x1ff447689af1429 0x8a2048ce171e6e 0x4b426040af8352 0x25244c8810712e6) (w 0x18c49180130882 0x3c7c4724063814a 0x4c031806e8183 0x4c0ba822680c7)) (q (w 0x4c0ba8bbe81a7 0xfe40fa41018382 0xcc0b080d30202 0x1114069c01302ea) (w 0x63a031c01300c6 0x22a445b88b508e6 0x1b54057410186c2 0x98c08085c1018e)))))) (q (q (q (q (q (w 0x1b54491801302ea 0x2e2c00940af9316 0x18c4c980af117e 0x8d40f4813e815f) (w 0x4f428e857b0246 0x27b413e8a2512fa 0x276c3fb8a0f0fde 0x3a41b08a210fea)) (q (w 0x40451285f08203 0xd8451087ef13da 0x41c4b9898b00c6 0x544c88923015e) (w 0x2be037801280c7 0x4c0ba822700c6 0xe44b940639322 0x4c22988bf0203))) (q (q (w 0xc9c4be41039246 0x40c0838973144a 0x262c50a87f7141e 0x4c03788f51246) (w 0x2e5c51c89808207 0x2e2c009898b12d6 0x18c07780131186 0x28944a58980820f)) (q (w 0x2fc220896b1292 0x4c4c583a5020e 0x39ac03180ef11f2 0x18c009810312ee) (w 0x40e4c880151246 0x41e0098bcd117d 0x5244be869b00e5 0x854491810712ce)))) (q (q (q (w 0x368c4c5801303a2 0x41e00981b9126e 0x44e26981451975 0x40c0318107018d) (w 0x167408940639322 0x7640b981ac8207 0x15cc642407580ea 0x248c11081079976)) (q (w 0x1d4235411382ea 0x5d42238b7d016e 0x238c454803d0066 0x262c229811311da) (w 0x4c1d880d300c6 0xec403180d30022 0x2de289898480eb 0x92418280190075))) (q (q (w 0x21c6fd83510fbe 0x2de40c481e50496 0x10142018b33104a 0x27b4402876f13b6) (w 0x25243f787f50e66 0x23449183610366 0x1c34229844116fa 0x1d400980630d4e)) (q (w 0x22fa01dc0c71316 0x264c009803b02f6 0x21e42f181068077 0x444c589230d4e) (w 0xf0a03ac013046e 0x1d42da8013046e 0x31c01d88bf00c6 0x27201dc0af1326))))) (q (q (q (q (w 0x248a03ac57314a2 0x34d469b40878022 0xda46af8b7906a2 0x22444f687c51292) (w 0x1c3403a871b110a 0x23422086a708a6 0x262c009893716fa 0xec0318013088a)) (q (w 0x61c51440af818e 0x25f444380110b3a 0x1e0404d871b1246 0x1b5471c89370e1a) (w 0x2df403a82730d4e 0x18c009898b088a 0x2be06380af0076 0x32c08e84d312ed))) (q (q (w 0x2c8c69b83bb04f2 0x221c4c089ed1396 0xda438d809b110a 0x2df44a6808d00ea) (w 0x24ec38686a70882 0x2bc47c898b0026 0x4c222803b00c6 0x118426c403b8002)) (q (w 0x4aa031c0130076 0x19c2f181bf03c2 0x29cc28980b30cba 0x6dc2b9896116f2) (w 0x38f4622888113da 0x9dc07787ef0fee 0x234477891d0366 0x25241b4821b029a)))) (q (q (q (w 0x2be38980e48137 0x30c2d484ef09b9 0x291460689228167 0xea061c71b1122) (w 0x18c235803712de 0xde0098b7d0472 0x3d4c04880c1125d 0x9fc39388bf0b7a)) (q (w 0x18c4c58785143a 0x248c4c88013088a 0x4c01d8037084a 0x26c72389228123) (w 0x8ec45f85e312e6 0x38f40e58a348137 0x26c05b89731246 0xda445f845304e6))) (q (q (w 0x2b944a485390476 0x26e0638413084a 0x19740a580ab0301 0x26c2da89d11746) (w 0x26e45f80b3117e 0x86c04d80750185 0x11942318091015e 0x18c222844716fa)) (q (w 0x104c2128ae51292 0x262c01d8013006e 0x39040bc40138002 0x228c1a2834d017a) (w 0x3c1c426886510de 0x17cc2ba851d0586 0x25f449b80d51bb2 0x1c4c580c71326))))))))) (q (q (q (q (q (q (q (q (w 0x37645128966806f 0x262c01b80c71326 0x25cc4ac80131246 0x22746eb81b4806f) (w 0xee50a89bf1026 0x9b44ca88f71272 0x262c009803712b2 0x3a1201bc0151246)) (q (w 0x18e13b85f30c5e 0x264a03acd251145 0x25cc009898b00c6 0x544914037806e) (w 0x24da01bc0c7006e 0x3dc201dc9230076 0x22740ef8dd719f2 0x17dc2f388051026))) (q (q (w 0x2e1c31787ef137e 0x112c4a483630e66 0x4c4c5892304ee 0x246421891880c7) (w 0x4c4c580630075 0x6c55f403b92b2 0x2c8c19181c30cfe 0x1bd43d5881115de)) (q (w 0x383c39e8de51dd2 0x1d436a8273068e 0x3a031c0a50a6a 0x1d6025815902a6) (w 0x2404dc0c904d5 0x2e40258bc900ea 0x262c353810b0026 0x85c38b400986ea)))) (q (q (q (w 0x1dc2b9804b910e 0x1d635386d5067a 0x55c0bb807b0931 0x16e4054855b1792) (w 0x1ee6a7810b04ba 0x7640d58177008d 0x156c2dc802d00f6 0x56408580a904ba)) (q (w 0x24155402d9a9e 0x18c38986a700ea 0xdc08580131316 0x2645f803b12b2) (w 0x18cc2be85070f71 0xedc0ea404792fa 0x16e40a740638ab6 0x259c2f1804680eb))) (q (q (w 0x1bbc236801b00c6 0x3c4467984e70d02 0x1f0c434886100ea 0x22840458067108e) (w 0x2c6c44b88a3113a 0x25240298733137a 0x2941a386d50896 0x39bc22780131316)) (q (w 0x9841e9894712b2 0x2401b810b1e2e 0x26c6a740478076 0x2582029c10b1cde) (w 0x15fc2ca808b029e 0x1b5419e854f0ae6 0x11c3538053068e 0x113c08583d3128e))))) (q (q (q (q (w 0xdc4ac80131316 0x264c45f803b0012 0x6c23e4009818e 0xdec19181c3103e) (w 0x20442fb8aef1646 0x366c07d86f51a56 0x13841a382730daa 0x844002898b009e)) (q (w 0xb9c38f401b8026 0x262c00d86a70b32 0x264c00489590026 0x1a9c2cc81fa8013) (w 0x2600480c68037 0x3bc2fa8eeb051d 0x31bc3a540378b16 0x2405d803b8e92))) (q (q (w 0x22fc48f8990808f 0x1fdc5078b9f12ce 0x9b44918047043e 0x14d44ac80131316) (w 0x11c12380a4808f 0x7445640478a6a 0x16ec6d18d4a803b 0x3b1c4c889d10a52)) (q (w 0x13e00489731d5a 0x35dc35e80910435 0x13a029c20b144e 0x2564009801d004a) (w 0x76004804712e6 0x2640ca81db09b9 0xb406b874f1a06 0x5a401f89d10222)))) (q (q (q (w 0x3645e0402d86fa 0x22fc0858e6f126e 0x2941be86a7005a 0x262c0238973003a) (w 0x764ac80090026 0x25ba023c283126d 0x170c073404f8e8a 0x2e1c4c88cd50ae6)) (q (w 0x13c3a481931292 0x22fc13985e3008e 0x262c0098959003a 0x259a027c9730012) (w 0xf8448f872503de 0x1fd44ed80471322 0x1b2c0c98949170e 0x22fc02787470e96))) (q (q (w 0x244c58959003a 0x2d2023c92312e6 0x16ec2ae872308da 0x2e1c3fa89db1322) (w 0x6343a389490d96 0x22fc02389d1020a 0x262c00e80091246 0x11e4ac8013004a)) (q (w 0x492027c0ef0285 0xd1c4fd8937159e 0x13c4b988bf1322 0x4c105898b1246) (w 0x1c02988ac809f 0x13c353826d144e 0x4c4c580470416 0x11e4ac801d068e)))))) (q (q (q (q (q (w 0x11c00e8d1312dd 0xac4b9404f8012 0x1d240c1874a80a7 0x1ce402940679b3e) (w 0x14e0048013008e 0x11c02984c91321 0x19240de4047917e 0x2afc03480950bd2)) (q (w 0x64273831d095e 0x2d6c5778b2310c2 0x21044088815156e 0x257c6bb8bbd107e) (w 0x13c10580470d4e 0x256400e834704e6 0xa9a00cc0131316 0x25f46b18aa30d32))) (q (q (w 0x259c2cb8ba50252 0x84409a898b1b46 0x67c13983470026 0x764c580031246) (w 0x2a3c2db8fbd12cd 0x4c108801d126e 0x262c0018923033e 0x256400289731322)) (q (w 0xb200ec0190012 0x144b980250036 0x24009898b12b2 0x7aa002c019003a) (w 0x8445da400981d2 0x1664002801b92b2 0x262c00c801d0d4e 0x314c3a540058026)))) (q (q (q (w 0x31a00cc0bb0e92 0x350c1d64005800a 0x1bd45ec401d84ea 0x963a188c7113a) (w 0x3c02002c0010009 0x3dec185402d84f6 0x8b2023c8bf0422 0x12027cae518c2)) (q (w 0x1e044c9405392e2 0x162436a802480d3 0x25cc4c985f308e6 0x1ddc3c14025979a) (w 0x1ee0dd8b7c80eb 0x2460c2808b88d6 0x2561f783f311ed 0x2660028ae512dd))) (q (q (w 0x2e2c131802512cd 0x262c00280131322 0x86478840258132 0x22fc03489931c0e) (w 0x944c8809b9316 0x4c49180c70132 0x283c0508972804b 0x25241b184570fee)) (q (w 0x2f3439380670826 0x248c009898b07e6 0x26440028025018e 0x25cc3f8897c80cf) (w 0x1fdc6d18a25141e 0x22fc09384b712ce 0x94063898b0026 0x19e03389911246))))) (q (q (q (q (w 0x114c04ccbcd0201 0x2644033809b000a 0x4c49180c7004a 0x2914598898c804b) (w 0x31c2c581f11122 0x25cc4c58013000a 0x940028ae514ee 0x11b44e88db280cf)) (q (w 0x210c49b8361031e 0x15fc2ca897d12ce 0x3ab204dce3f0ae6 0xdc4b9809b0d96) (w 0x262c13e8013018e 0x26e0338025015e 0xdc16e81270041 0x19c04d80c7117e))) (q (q (w 0x1c0128013015e 0x1a2010c98b04fa 0x262c01280c70d4e 0x14c010c9230042) (w 0x26445e68014804b 0x960108005004a 0x8400289711325 0xcfc3e88936806f)) (q (w 0x1592029c091088a 0x3a4425485250dde 0xc746878cd708ee 0x22744cd88690d02) (w 0x1d0c424885d0a0a 0x17ec103815b0766 0x259c4be804900a6 0x368c54585730d46)))) (q (q (q (w 0x541f387270e4a 0xdc39c86d51322 0x140098025117e 0x262c06382730042) (w 0x14e4e88aba804b 0x16e402c80770095 0x31c35380050216 0x4401b898b0daa)) (q (w 0xcf2025c021004a 0x31c02588bf0b32 0x9400980371316 0x341405689368097) (w 0x166008810b030a 0x27dc2fd8c8f0dc9 0x1a9c36a82730b2a 0x352418e812080cf))) (q (q (w 0x1f1459185e70bee 0x221c12289ed0ee6 0x12438688851122 0x341445f893712c6) (w 0x19c0c2811100b2 0x12c4b3859513ee 0x1a9c01b86d50022 0x840028013004a)) (q (w 0x864c580c704e6 0x2f2c012c3f10115 0xcc00c874b012e 0x265404b80248033) (w 0x8400c803311f2 0xcc01d4019800a 0x2602012c021000a 0x2fc466896b144a))))))) (q (q (q (q (q (q (w 0x25dc735819b1186 0x248c00c8025132a 0x8400280131316 0x1b2c6ad867a8033) (w 0xa04041874d0b9a 0x12b463b854108f2 0x3c406e89cb1646 0x162c1478139110e)) (q (w 0x4c4b980d51246 0x31c35380210066 0x22a012c0051316 0xfe201bc033033a) (w 0x25c116403b888a 0x2340d1404b8066 0x1665be8b33104a 0x223c430888513da))) (q (q (w 0x37425686a7051e 0x221c2b08b230672 0x1114353828f1276 0x162c02588f904ee) (w 0x230c00480c68097 0x944bb89270096 0x14009898b0032 0x114c01c40098042)) (q (w 0x14004892312e6 0x1422082908033 0x64491898b018e 0x11e4330818a8033) (w 0xab40c7867b13be 0x1c5998b7900da 0x2894498402584ee 0x276c01288af0182)))) (q (q (q (w 0x1fbc3fa89ed100a 0x252446e8763038e 0x26443a486cb0882 0x393c01085390026) (w 0x144c582770582 0x31c4b98005088a 0x9600c80091246 0x324c4918e4f0271)) (q (w 0x64009898b018e 0x264c980250012 0x264c01081b10009 0x8405240098012) (w 0x644e880108033 0x244c980051576 0x22a41f888c08013 0xfcc4c84019812a))) (q (q (w 0x12012c8bf000a 0x264201cc021006e 0xe400284530132 0x9601288bf1246) (w 0x291401cc9d91319 0x86c38b82771122 0x94353800507b2 0xec491898b018e)) (q (w 0x9438982c1000a 0x17ec717403b818e 0x221c52289fd006e 0x1c13b87171122) (w 0x9401d89230d4e 0x14009898b018e 0x2642012c0090042 0x24c124403b87b6))))) (q (q (q (q (w 0x368c4b382630b2e 0x2de43c1820f0086 0x25cc49b823f1abe 0xf6c6ef8e411dd2) (w 0x1dbc44e8991193e 0x26fc4f68b4b10c2 0x27643f787f70fea 0x1400380090026)) (q (w 0x94063898b04ee 0x1401b8005131a 0x9dc01c40438042 0x1c644488a45018e) (w 0x1400980430b32 0xe600380251316 0x5341fc8e070431 0x9dc77e89670582))) (q (q (w 0x140638e330076 0xe400480131316 0x2a2c4be403b804a 0x24dc70384fd12e6) (w 0x31c13b8e331322 0x4c00480390076 0x1422280251316 0x5f445f40259246)) (q (w 0x240028739002a 0x9201cc021004a 0x156a01dc021014a 0x259433e846d045e) (w 0x2c8c130814106f2 0x262c353871f110e 0x44401380a90b32 0x1401c80250022)))) (q (q (q (w 0x4c01d80c70042 0x262c35380ac8087 0x12e01d8009018e 0x12c365830f00f9) (w 0x1ccc0218a5d00f2 0x44408684411292 0x8401280270022 0x1bc01d8009000a)) (q (w 0x2cf44c64021800a 0x221c4fe85fb004b 0x842cc86a70e3e 0x2401c80c70076) (w 0x164c58013000a 0x123c14e40098cda 0x199c35982970d22 0x7e403a4013800a))) (q (q (w 0x8743ee815f01be 0x1dcc44289ed0252 0x2972010c0491122 0x1418180db1196) (w 0x1b2c4de88fc804f 0x9a01cc0051476 0x9e00280e31906 0x10cc70786d9003d)) (q (w 0x1c3444d89bd02e2 0x27f4442880513da 0x16640248d49110e 0x2422d88910ee6) (w 0xeb479687088013 0x244a4801f86ea 0xe474d8967004e 0x24dc22d888713fa)))))) (q (q (q (q (q (w 0x61422986670a6a 0x12004c0050222 0x14fc0f1401f803e 0x4440c2817503b2) (w 0x2600480050382 0x24dc38680f511f9 0x80a013c59908a6 0x134c24e811d008a)) (q (w 0x2de4010897d00e6 0x3124024888513da 0x3a6c4b389490e1a 0x2742298441126e) (w 0x2400280270a7e 0x264c880c71246 0xc0c0888d4f1a05 0xa5c00e4021800a))) (q (q (w 0x1433386b31542 0x9e6cd8958803b 0x5346a7801d0041 0xe0c49e40218222) (w 0xe62cc870d010a 0x9ec01c80471255 0xa5c37e801d0d96 0x760028111029a)) (q (w 0x74474838311c9 0xfec10088c4803b 0x27400988e911ca 0x53429a801d0a7e) (w 0x24b200ec0050042 0x4bc2f18c8d1cda 0x8440e48bab1436 0x16644ac8027068e)))) (q (q (q (w 0xaac4ac4027800a 0x9c29f80399d36 0x7416083fb005a 0x140a681110042) (w 0x8c0d2800e803b 0x2a8407584dd0a52 0x1418186670d66 0x3a6c02f8958804f)) (q (w 0xc0c5528027018e 0x1bf2013c005029a 0x23a422d8297086a 0x1428485fb1256) (w 0x2394386816c805b 0x14fc04e801311d2 0x24b2016c005005a 0xd1c1028bab025e))) (q (q (w 0x17429f809d12b2 0x248c00e8027005a 0x264c880050012 0x763048529039d) (w 0x4c2004c0091325 0x2a942dc819101f2 0xbda013c0051476 0xa4c04b83ef00ae)) (q (w 0x1912016c0050d66 0x1201dc0050cce 0x61456f404395be 0x14cc4a44045800a) (w 0x10c20780c71d36 0x24dc00281af0e1a 0x1c22021c991008a 0xa3456f8f2b072e))))) (q (q (q (q (w 0xf94021824f0542 0x248c0048667117e 0xe40634043800a 0x42c05280e3022e) (w 0x248c0048043117e 0x42c4f04039800a 0x1b646394045800a 0x7c13d88990c06)) (q (w 0x274c4fe838f0556 0x25645e08891110e 0x199c38680c71d36 0x1140858937000a) (w 0x10c45f80391322 0x264c980091246 0x1224002401f888a 0x10e24a80048073))) (q (q (w 0x12022c48f0009 0x15400240478dba 0x12e14680048093 0x1202ac2a10009) (w 0x1a1c0024057850e 0x19e348800480bf 0x12034caa10009 0x125c002406d8d26)) (q (w 0x1ce5d6800480df 0x1203acf150009 0x29f40024077934e 0x1f63cd800480f3) (w 0x12041c56d0009 0xefc00240858266 0x23647080048117 0x12048c6af0009)))) (q (q (q (w 0x2a9400240939722 0x25e3588004812b 0x1204ccb510009 0x1bf4002409b8cce) (w 0x29635980048143 0x12054c7bf0009 0x286400240ab94e2 0x2be4a98004815b)) (q (w 0x12059c9e90009 0x25e400240b587ea 0x2e62748004816f 0x1205dca3b0009) (w 0x5ac00240bd92ba 0x2e0058004817f 0x12060c0f70009 0xcac00240c3821e))) (q (q (w 0x5e00b80048193 0x12065c15d0009 0xc0c00240d3869e 0x146028800481ab) (w 0x12038c0710009 0x3fc00240d7834a 0x36e08d800481b3 0x12035c06b0009)) (q (w 0x13400240298052 0x37e7798004809b 0x12071c0ed0009 0x5fc00240e58666) (w 0x304073cf2b000b 0x1f2060c09701b6 0x9ec5638d030a56 0x1b206dc09b0222)))))))) (q (q (q (q (q (q (w 0x12603a84dd0092 0x354010805d003a 0x6a010c3730136 0x30404e80c71d36) (w 0x29c04480628037 0xd6021803500ca 0x22c01a8073017d 0x26c08881c10182)) (q (w 0x14ac795807d0086 0x44404580db000a 0xdcc12083ac806b 0x1540734035806a) (w 0x454010801b006a 0x93200dc991117e 0x112c03f40218136 0xaf404d804b04be))) (q (q (w 0x84025804906e6 0x39a00dc01b0136 0x42c0578f170096 0x248c00f89930036) (w 0x11405140098012 0xfc04680930037 0x26c01f80130532 0x248c04889f50122)) (q (w 0x1ec0eb40098012 0x1d401981ed02aa 0x22fa009c0fd002e 0x31c49b896704b6) (w 0x7e74d88f4802f 0x26c050801b00cd 0x5944c6401b814a 0x201452289fd0043)))) (q (q (q (w 0x221444888870866 0x22fc4b389630b32 0xd604a8007018e 0xfe04e84d51169) (w 0xfa01ac0350011 0xfe2b989991056 0x1c01a8261019e 0xd64c8800906c2)) (q (w 0xd4021c0f30011 0x2304001895a808b 0x24dc0048035008a 0x4c58b86a0806b) (w 0xfe425280a500d2 0x26c0e080370206 0x3340d34013812a 0xe1c00b8012808b))) (q (q (w 0x241c3811f012a 0x9bc0634013806a 0x40c43e8049978e 0x6c00b801f0382) (w 0x4c04a80350012 0x2df2009c9371322 0x7040ba865d0a26 0x1f645e340178b62)) (q (w 0x3842c381290082 0x1c06388bf12fa 0x71415f849d002e 0x1fbc4f6809b012e) (w 0x2fa400087f71696 0x7c38b401784c2 0x221c0038001002e 0x47c1308be9135e))))) (q (q (q (q (w 0xa44914017870e 0x5c49b401b92b2 0x1ce400480350026 0x154c05840139322) (w 0xdf406c874f001e 0x4c4c9401780a2 0x32c00b80708053 0x34c08f401780a2)) (q (w 0x31201ac09b002e 0xbc12b839b16da 0x38c2948aa9017a 0xbe01c80bb012a) (w 0xa12020c0531245 0x25641fd895f026a 0xd401f80411246 0xbc000801f018e))) (q (q (w 0x400f80490026 0xfc009802f126e 0x72017c8bf006a 0x1040718959026a) (w 0x11201acead0136 0x137400e8b6103e6 0xc4ac884f15ca 0x29dc7568047006a)) (q (w 0xa401789d1117e 0x4e4c880130136 0x245a002c0b90009 0x14a412680bd026a) (w 0x1114009401d89ba 0x22fc004800312b2 0x4c00289228053 0x14023801c800b)))) (q (q (q (w 0xa445f809b0082 0xc32840058026 0xe00988bf000a 0x2b5435080790479) (w 0x24449f4005857e 0x1c8c15380048027 0x24404d8e130026 0x35c56a40058006)) (q (w 0x27d439182a7016e 0x244002801b00c2 0xb4001c09b0006 0x4e0138002800b) (w 0x8200ec09b15a9 0x224452288051bbe 0x1c5c442888713fa 0x140038013003e))) (q (q (w 0x98401d4021818e 0x34452281dd13b2 0xc38b81631122 0x4c46e801f000e) (w 0x182465d40139292 0x9c0428012804f 0x842da82370882 0xe1c08f8003000a)) (q (w 0x1dc00740058012 0x4e29489f30702 0x164c880051325 0x1b1a010c289126d) (w 0x1b2c13087431422 0x16e405d809503a6 0x82013c0030072 0x7c38b8891148a)))))) (q (q (q (q (w 0x240038001004e 0x10c4c980050882 0x16d41e140059322 0x160028003046e) (w 0x14003c0f31321 0x2400384450012 0x47a003c0d3000b 0x1c4c8809b002e)) (q (w 0x8cc5be4007800a 0x13c04c80810a2a 0x5e02080048013 0x168c209801319c5) (w 0x4e002809b0006 0x69a013cead0009 0x28dc1158b61088e 0x9c02384dd0c1e))) (q (q (w 0x1400185a30026 0x29403480088027 0x1c001809b013e 0x114c08c4007800a) (w 0x2b413884dc8013 0x1400180390b72 0x1a8411e801c8053 0x14a4307831b00be)) (q (w 0x1294013804709ba 0x5c46e8029003e 0x4c00380090136 0x8dc2d94007800a) (w 0x1400180070b6a 0x2608480de800f 0x3a003c007023d 0x8c05e80d701be)))) (q (q (q (w 0x42c04d85290c1e 0x11c01d40138006 0x156c561852b00fa 0xc00980750216) (w 0x1e002800713a2 0x2f41bf8009001d 0xc294860f1266 0x2644002800701ca)) (q (w 0x140488266800b 0x164b980038006 0xac444389fd0049 0x264c10d80050be6) (w 0x2b9412a874a800f 0x4e5728d9f0013 0x25ca004c0ad0011 0xc49180131c56))) (w 0x7800e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,169),(1,213),(2,84),(3,869294795721220193),(4,139101711376412),(5,2039961),(6,810740302977589293),(8,14228562041),(9,16980123676),(10,16913170613),(12,869296440961466392),(13,16711680180),(15,109962438058089),(16,169337004924973),(21,99514124607573),(24,1139527266104975456),(25,106115556016156),(27,106115220471836),(30,8154023897059201384501),(38,15385629461312967188530),(43,11342749859),(44,479169084124263263727440951203228647833604),(53,9335174003712825139225),(55,9335097452972238733475),(64,918811848412078109),(65,8560158546095726796933),(67,14228070452),(70,16711712932),(71,66498631718650705507155996),(72,2040041),(75,1908937),(76,16980443341),(77,227),(82,1908905),(84,9187433421792811073704),(85,2039992),(86,16980222153),(89,124258304204933),(90,139104932757657),(94,1720498),(97,136903426220128),(99,40),(100,1121512867662987360),(105,16980123692),(158,31737512881189049751379993),(163,139103052759068),(186,106113677393948),(203,36573142318626976370630697),(204,1139531116207931488),(226,767592950393370124673553457205),(230,14831845404),(254,60755016410204726159802464),(255,12214247475),(274,12953329760),(280,1878069769794920493),(284,106113677795424),(289,4300366068211634319650163846987821),(291,14228652153),(325,990902429678772320),(638,29319661106850701928275993),(646,13872496525718638207017),(649,114912455172192),(691,119311173222599),(754,563000534916046868),(773,139103053766752),(788,37783396371386499431022637),(799,7121262966552128692370),(803,15168323635),(812,120960239009888),(1103,36573843348955968313925668),(1134,102266795630643),(1149,37783396366882899803652125),(1183,136904768495799),(1239,3416373),(1270,3383607),(1274,136904768413877),(1287,3514709),(1298,16711868617),(1449,139102986444828),(1470,1581200),(1589,106114751733918),(1629,120960775880800),(1726,990912328639078547),(1757,1387155418165714973),(1801,16711688361),(1822,4464580488581026824228),(1831,954846687443263509),(1896,3579060210200035606557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2376025 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x1e00380030021 0x1c00bc003048d 0x163c31440079322 0x5cc047401d91d6) (w 0x7341458cbb0cb2 0x5d4019803707f2 0xc0434023800e 0x1ff40e288ee804b)) (q (w 0xd8431482310af2 0x25cc04b809b11ca 0xa2c45f40278006 0x25f42bc8e3d027a) (w 0x843f789ed038a 0x9c13781ff126e 0xc04d8973007a 0x264c04b817508a6))) (q (q (w 0x23941b0801c8043 0x24dc44f8966803b 0x7c4b9801d04de 0x7e1b08196803b) (w 0x25dc49d896b11f2 0x1c0118021003a 0x5c01280010006 0x259c04b81c48003)) (q (w 0x26c063897d0a1a 0x1fbc4d789ed110e 0x141b08dbb11f6 0x40128993126e) (w 0x60018011000e 0x259a008c14716a5 0x7604380c7003e 0x7f200fc05700dd)))) (q (q (q (w 0x86059808100b6 0x3c2988d7d0179 0x182c3a584610106 0x31ac010801f09ba) (w 0x264112844716fa 0x34c001809b014a 0x66426e400f8022 0x2b45be82390a26)) (q (w 0x12008c0070002 0x90c0698003003a 0x34c00780110882 0x91c00380010006) (w 0xc00080310006 0x5c2228991000e 0x17cc2f240019322 0x1ff442e8058800f))) (q (q (w 0x3c402688af0032 0x17cc00380dd01d2 0x252439285730e26 0x244391844111ba) (w 0x248c00289930002 0x2003c0010036 0x384c064400b8016 0xc00d800b000e)) (q (w 0x1e00180150002 0x4048893f0035 0x24400389f5000e 0xc06140078002) (w 0x13f2005c0010036 0x25b4476892f04de 0xc06480b5116e 0x384c1ed8009144a))))) (q (q (q (w 0x2ac1f3892301a6 0x3b42007c001000e 0x1ac45788b906c2 0x2d40048a25001e) (w 0xc70983db0192 0x1c05583e71246 0x4c00340098002 0x234006863e801f)) (q (w 0x1fdc507854908da 0x3c72785f5071a 0x159c00280bd0c8e 0x248c2b980090152) (w 0xf9c39180c901a6 0x26c70980ab07b6 0x400380b50122 0xac00540058006))) (q (w 0x1ce4002801b12e6 0x18001000e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h56 h58 h63 h64 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u127 := (R (R (R Z4164 u56 56) u63 63) u120 120)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u55 := (R u119 Z2806 119)
  have u115 := (R (R u119 (R (R (R Z2855 u87 87) u103 103) u117 117) 119) u120 120)
  have u51 := (R u115 Z2594 115)
  have good : Claims4 f s2376025 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,(R u1 Z5 1),(R u1 Z5 1)⟩,Z768,(R (R Z1468 u30 30) u31 31),Z2348⟩,⟨⟨(R Z298 u69 69),Z3854,(R Z298 u69 69),(R Z298 u69 69)⟩,Z887,(R Z1737 u33 33),(R Z2567 u58 58)⟩,⟨⟨Z477,Z4002,Z477,Z477⟩,Z1034,Z1957,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z597,Z4145,Z597,Z597⟩,(R u121 Z1279 121),Z2230,Z3382⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R u1 Z45 1),(R u1 Z45 1)⟩,Z790,Z1537,Z2372⟩,⟨⟨(R u71 Z362 71),Z3878,(R u71 Z362 71),(R u71 Z362 71)⟩,Z910,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51),(R (R u115 Z2644 115) u123 123)⟩,⟨⟨Z496,Z4028,Z496,Z496⟩,(R Z1101 u30 30),(R u57 Z2074 57),Z3098⟩,⟨Z637,Z1328,Z2252,Z3434⟩⟩,⟨⟨⟨Z156,Z3712,Z156,Z156⟩,Z809,(R u127 (R u95 Z1583 95) 127),Z2448⟩,⟨⟨(R u65 Z415 65),Z3957,(R u65 Z415 65),(R u65 Z415 65)⟩,Z970,Z1853,Z2693⟩,⟨⟨Z531,Z4056,Z531,Z531⟩,Z1183,(R Z2138 u58 58),(R (R Z3183 u30 30) u58 58)⟩,⟨Z679,(R u95 Z1368 95),Z2268,Z3477⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3762,(R Z189 u67 67),(R Z189 u67 67)⟩,Z864,(R u95 Z1633 95),(R u57 Z2493 57)⟩,⟨⟨Z452,Z3980,Z452,Z452⟩,Z999,(R u37 Z1906 37),Z2798⟩,⟨⟨(R Z572 u28 28),Z4106,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u57 Z1239 57),Z2191,Z3325⟩,⟨(R u7 Z710 7),Z1430,(R (R Z2325 u111 111) u125 125),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,Z772,(R Z1472 u30 30),Z2356⟩,⟨⟨(R u71 Z320 71),Z3860,(R u71 Z320 71),(R u71 Z320 71)⟩,Z895,Z1752,Z2583⟩,⟨⟨Z481,Z4010,Z481,Z481⟩,Z1054,(R (R Z2032 u39 39) u56 56),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z605,Z4151,Z605,Z605⟩,(R (R Z1309 u28 28) u30 30),Z2234,Z3388⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3658,(R u65 Z65 65),(R u65 Z65 65)⟩,Z796,Z1541,Z2376⟩,⟨⟨(R u71 Z366 71),Z3940,(R u71 Z366 71),(R u71 Z366 71)⟩,Z917,Z1819,Z2663⟩,⟨⟨Z503,Z4034,Z503,Z503⟩,Z1117,(R u121 Z2096 121),(R (R Z3102 u122 122) u123 123)⟩,⟨(R Z647 u69 69),(R Z1337 u122 122),Z2256,Z3443⟩⟩,⟨⟨⟨Z161,Z3718,Z161,Z161⟩,(R u1 Z817 1),(R u95 Z1591 95),(R Z2459 u64 64)⟩,⟨⟨(R u65 Z424 65),Z3962,(R u65 Z424 65),(R u65 Z424 65)⟩,Z977,Z1864,(R Z2722 u55 55)⟩,⟨⟨(R Z544 u67 67),(R (R Z4061 u56 56) u120 120),(R Z544 u67 67),(R Z544 u67 67)⟩,Z1194,(R Z2143 u58 58),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z692,(R u95 Z1379 95),Z2274,Z3500⟩⟩,⟨⟨⟨Z261,Z3778,Z261,Z261⟩,Z869,Z1644,(R u121 Z2523 121)⟩,⟨⟨Z456,Z3984,Z456,Z456⟩,Z1014,(R u37 Z1913 37),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z576,Z4111,Z576,Z576⟩,(R u57 Z1248 57),(R (R Z2217 u111 111) u123 123),Z3331⟩,⟨(R u7 Z723 7),Z1434,Z2333,Z3534⟩⟩⟩,⟨⟨⟨⟨Z35,Z3615,Z35,Z35⟩,Z777,Z1529,Z2362⟩,⟨⟨(R u7 Z339 7),Z3864,(R u7 Z339 7),(R u7 Z339 7)⟩,Z902,Z1756,(R Z2591 u122 122)⟩,⟨⟨Z485,Z4015,Z485,Z485⟩,Z1076,Z2052,(R (R Z3024 u51 51) u63 63)⟩,⟨⟨(R Z621 u5 5),(R (R Z4162 u56 56) u120 120),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1313 u30 30) u58 58),Z2238,Z3412⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3666,(R u65 Z70 65),(R u65 Z70 65)⟩,Z800,Z1545,Z2381⟩,⟨⟨(R u71 Z370 71),Z3944,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z938 u3 3),Z1834,(R u115 Z2676 115)⟩,⟨⟨(R Z515 u3 3),Z4042,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1124,(R u121 Z2109 121),(R u57 Z3111 57)⟩,⟨Z661,Z1341,Z2260,Z3452⟩⟩,⟨⟨⟨Z181,Z3746,Z181,Z181⟩,Z833,(R u95 (R Z1600 u87 87) 95),Z2476⟩,⟨⟨Z440,Z3968,Z440,Z440⟩,Z989,Z1869,Z2762⟩,⟨⟨Z548,Z4070,Z548,Z548⟩,(R Z1206 u56 56),Z2154,(R (R Z3210 u122 122) u128 128)⟩,⟨Z698,Z1422,(R u37 Z2281 37),Z3508⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3795,(R Z269 u5 5),(R Z269 u5 5)⟩,Z876,Z1724,Z2548⟩,⟨⟨Z460,Z3992,Z460,Z460⟩,Z1019,(R u101 Z1934 101),(R u57 Z2921 57)⟩,⟨⟨Z585,Z4134,Z585,Z585⟩,(R u57 Z1254 57),(R (R Z2222 u111 111) u123 123),Z3337⟩,⟨(R u71 Z742 71),Z1438,Z2340,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,Z783,Z1533,Z2368⟩,⟨⟨(R u7 Z343 7),Z3874,(R u7 Z343 7),(R u7 Z343 7)⟩,Z906,(R Z1761 u97 97),(R u115 Z2623 115)⟩,⟨⟨Z490,Z4022,Z490,Z490⟩,Z1083,(R (R Z2061 u103 103) u120 120),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩,⟨Z629,Z1320,Z2242,Z3428⟩⟩,⟨⟨⟨Z152,Z3690,Z152,Z152⟩,Z804,Z1551,(R (R Z2406 u39 39) u63 63)⟩,⟨⟨(R u1 Z392 1),Z3952,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u115 Z947 115),Z1844,(R u115 Z2683 115)⟩,⟨⟨Z523,Z4047,Z523,Z523⟩,(R u7 Z1132 7),Z2124,Z3158⟩,⟨Z674,(R (R Z1363 u28 28) u31 31),Z2264,Z3469⟩⟩,⟨⟨⟨Z185,Z3756,Z185,Z185⟩,(R u65 Z847 65),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z2485 u111 111) u128 128)⟩,⟨⟨Z446,Z3974,Z446,Z446⟩,(R Z995 u28 28),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2773⟩,⟨⟨Z559,(R (R Z4075 u56 56) u120 120),Z559,Z559⟩,Z1225,(R Z2167 u122 122),Z3320⟩,⟨Z702,Z1426,(R u37 Z2296 37),Z3515⟩⟩,⟨⟨⟨Z290,Z3830,Z290,Z290⟩,Z880,Z1729,(R Z2562 u58 58)⟩,⟨⟨Z470,Z3997,Z470,Z470⟩,Z1023,(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨⟨Z593,Z4140,Z593,Z593⟩,(R u121 Z1271 121),Z2226,Z3353⟩,⟨Z759,Z1444,Z2344,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,(R u1 Z6 1),(R u1 Z6 1)⟩,Z769,(R (R Z1469 u30 30) u31 31),Z2349⟩,⟨⟨(R u7 Z304 7),Z3856,(R u7 Z304 7),(R u7 Z304 7)⟩,Z891,Z1749,Z2573⟩,⟨⟨Z478,Z4005,Z478,Z478⟩,Z1038,Z2011,(R u121 Z2942 121)⟩,⟨⟨Z598,Z4147,Z598,Z598⟩,(R u121 Z1280 121),Z2231,Z3384⟩⟩,⟨⟨⟨Z61,Z3644,Z61,Z61⟩,Z791,Z1538,Z2373⟩,⟨⟨(R u71 Z363 71),Z3879,(R u71 Z363 71),(R u71 Z363 71)⟩,Z911,(R u115 Z1799 115),Z2647⟩,⟨⟨Z497,(R (R Z4030 u56 56) u120 120),Z497,Z497⟩,(R Z1102 u30 30),(R u57 Z2076 57),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨Z641,Z1331,Z2253,Z3436⟩⟩,⟨⟨⟨Z158,Z3713,Z158,Z158⟩,Z810,(R u95 Z1585 95),(R Z2456 u64 64)⟩,⟨⟨(R u65 Z418 65),Z3958,(R u65 Z418 65),(R u65 Z418 65)⟩,Z971,Z1855,(R u37 Z2706 37)⟩,⟨⟨Z535,Z4057,Z535,Z535⟩,Z1184,(R Z2140 u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z681,Z1369,Z2269,Z3479⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3763,(R Z191 u67 67),(R Z191 u67 67)⟩,Z865,(R u95 Z1634 95),(R u57 Z2497 57)⟩,⟨⟨Z453,Z3981,Z453,Z453⟩,Z1004,(R u37 Z1910 37),Z2799⟩,⟨⟨Z573,Z4107,Z573,Z573⟩,(R u57 Z1242 57),Z2193,Z3326⟩,⟨(R u7 Z714 7),Z1431,Z2329,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,Z774,(R u95 Z1487 95),Z2358⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103),Z3861,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103)⟩,Z897,Z1753,Z2586⟩,⟨⟨Z482,Z4011,Z482,Z482⟩,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z2034 u39 39) u56 56),(R u57 Z3002 57)⟩,⟨⟨Z609,(R (R Z4154 u56 56) u120 120),Z609,Z609⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2235,Z3390⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R u65 Z67 65),(R u65 Z67 65)⟩,Z797,Z1542,Z2377⟩,⟨⟨(R u71 Z367 71),Z3941,(R u71 Z367 71),(R u71 Z367 71)⟩,Z918,Z1830,Z2667⟩,⟨⟨Z509,Z4035,Z509,Z509⟩,Z1120,(R u121 Z2100 121),(R (R Z3103 u123 123) u128 128)⟩,⟨(R Z651 u69 69),(R Z1338 u122 122),Z2257,Z3445⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3722,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u1 Z823 1),(R u127 (R u95 Z1592 95) 127),(R Z2460 u64 64)⟩,⟨⟨(R u65 Z427 65),Z3963,(R u65 Z427 65),(R u65 Z427 65)⟩,Z980,Z1865,Z2753⟩,⟨⟨(R Z545 u67 67),Z4062,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1196,Z2145,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z694,(R u95 Z1384 95),Z2275,Z3501⟩⟩,⟨⟨⟨Z264,Z3780,Z264,Z264⟩,Z871,(R Z1658 u128 128),(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨Z457,Z3987,Z457,Z457⟩,Z1016,(R u37 Z1915 37),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z581,Z4112,Z581,Z581⟩,(R u57 Z1250 57),(R (R Z2219 u111 111) u123 123),Z3333⟩,⟨(R u71 Z733 71),Z1435,Z2335,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3616,(R u1 Z36 1),(R u1 Z36 1)⟩,Z778,Z1530,Z2365⟩,⟨⟨(R u7 Z340 7),Z3866,(R u7 Z340 7),(R u7 Z340 7)⟩,Z903,Z1757,(R Z2592 u122 122)⟩,⟨⟨Z486,Z4017,Z486,Z486⟩,Z1077,Z2055,Z3052⟩,⟨⟨(R Z625 u5 5),(R (R Z4163 u56 56) u120 120),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2239,Z3424⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,(R u65 Z71 65),(R u65 Z71 65)⟩,Z801,Z1546,Z2383⟩,⟨⟨Z386,Z3945,Z386,Z386⟩,(R (R Z940 u3 3) u51 51),Z1839,(R u115 Z2677 115)⟩,⟨⟨(R Z519 u3 3),Z4043,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1126,(R Z2112 u97 97),(R u57 Z3112 57)⟩,⟨Z663,Z1355,Z2261,Z3454⟩⟩,⟨⟨⟨Z182,Z3752,Z182,Z182⟩,(R u65 Z840 65),Z1606,(R (R Z2482 u111 111) u128 128)⟩,⟨⟨Z441,Z3971,Z441,Z441⟩,(R Z991 u28 28),Z1870,Z2770⟩,⟨⟨Z550,Z4071,Z550,Z550⟩,Z1219,Z2161,Z3317⟩,⟨Z699,Z1423,(R u37 Z2285 37),Z3509⟩⟩,⟨⟨⟨Z285,Z3801,Z285,Z285⟩,Z877,Z1726,Z2554⟩,⟨⟨Z462,Z3993,Z462,Z462⟩,Z1020,(R u101 Z1935 101),(R u57 Z2922 57)⟩,⟨⟨Z588,(R (R Z4136 u56 56) u120 120),Z588,Z588⟩,(R u121 Z1265 121),Z2223,Z3339⟩,⟨(R u95 (R u71 Z745 71) 95),Z1439,Z2341,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3632,(R u1 Z42 1),(R u1 Z42 1)⟩,Z785,Z1534,Z2369⟩,⟨⟨(R u7 Z344 7),Z3875,(R u7 Z344 7),(R u7 Z344 7)⟩,Z907,(R Z1763 u97 97),(R u119 (R u115 Z2626 115) 119)⟩,⟨⟨Z491,Z4025,Z491,Z491⟩,Z1089,Z2064,(R (R Z3076 u28 28) u58 58)⟩,⟨Z631,Z1322,Z2243,Z3430⟩⟩,⟨⟨⟨Z153,Z3707,Z153,Z153⟩,Z805,Z1552,(R (R Z2408 u39 39) u63 63)⟩,⟨⟨(R u1 Z396 1),Z3953,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u115 Z952 115),Z1845,Z2687⟩,⟨⟨Z525,Z4048,Z525,Z525⟩,(R u7 Z1135 7),Z2126,(R (R Z3179 u58 58) u64 64)⟩,⟨(R Z675 u30 30),(R (R Z1364 u28 28) u31 31),Z2265,Z3470⟩⟩,⟨⟨⟨Z186,Z3757,Z186,Z186⟩,(R u65 Z849 65),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R Z2486 u111 111) u128 128)⟩,⟨⟨Z447,(R (R Z3976 u56 56) u120 120),Z447,Z447⟩,(R Z996 u28 28),(R u101 Z1891 101),(R Z2776 u56 56)⟩,⟨⟨(R Z569 u28 28),Z4076,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R Z1232 u87 87) u120 120),(R Z2168 u122 122),Z3321⟩,⟨Z703,Z1427,(R u101 Z2307 101),Z3519⟩⟩,⟨⟨⟨Z293,Z3833,Z293,Z293⟩,Z881,Z1732,(R Z2563 u58 58)⟩,⟨⟨Z472,Z3999,Z472,Z472⟩,Z1025,(R u101 Z1939 101),(R u57 Z2926 57)⟩,⟨⟨Z594,Z4141,Z594,Z594⟩,(R u121 Z1274 121),Z2227,Z3372⟩,⟨Z761,Z1445,Z2345,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,Z770,(R (R Z1470 u30 30) u31 31),Z2351⟩,⟨⟨(R u7 Z305 7),Z3858,(R u7 Z305 7),(R u7 Z305 7)⟩,Z892,Z1750,Z2577⟩,⟨⟨Z479,Z4008,Z479,Z479⟩,(R Z1046 u5 5),Z2022,(R u121 Z2943 121)⟩,⟨⟨Z599,(R (R Z4149 u56 56) u120 120),Z599,Z599⟩,Z1282,Z2232,Z3385⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R u65 Z63 65),(R u65 Z63 65)⟩,Z794,Z1539,Z2374⟩,⟨⟨(R u71 Z364 71),Z3881,(R u71 Z364 71),(R u71 Z364 71)⟩,Z913,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2661⟩,⟨⟨Z499,Z4031,Z499,Z499⟩,Z1104,(R u57 Z2080 57),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨Z644,Z1335,Z2254,Z3437⟩⟩,⟨⟨⟨Z159,Z3715,Z159,Z159⟩,Z811,(R u127 (R u95 Z1586 95) 127),Z2457⟩,⟨⟨(R u65 Z421 65),Z3960,(R u65 Z421 65),(R u65 Z421 65)⟩,Z973,Z1858,(R u37 Z2710 37)⟩,⟨⟨(R Z540 u67 67),Z4058,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1187,(R Z2141 u58 58),Z3204⟩,⟨Z686,(R u95 Z1372 95),Z2270,Z3483⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3764,(R Z192 u67 67),(R Z192 u67 67)⟩,Z866,(R u95 Z1635 95),(R u57 Z2506 57)⟩,⟨⟨Z454,Z3982,Z454,Z454⟩,Z1008,(R u37 Z1911 37),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z574,Z4108,Z574,Z574⟩,(R u57 Z1244 57),Z2194,Z3327⟩,⟨(R u7 Z716 7),Z1432,Z2330,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,Z775,(R Z1498 u125 125),Z2359⟩,⟨⟨Z334,Z3862,Z334,Z334⟩,Z899,Z1754,(R Z2588 u122 122)⟩,⟨⟨Z483,(R (R Z4013 u56 56) u120 120),Z483,Z483⟩,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z2035 u39 39) u56 56),(R u57 Z3003 57)⟩,⟨⟨Z615,Z4155,Z615,Z615⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2236,Z3397⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R u65 Z68 65),(R u65 Z68 65)⟩,Z798,Z1543,Z2378⟩,⟨⟨(R u71 Z368 71),Z3942,(R u71 Z368 71),(R u71 Z368 71)⟩,Z919,Z1831,(R (R Z2670 u51 51) u56 56)⟩,⟨⟨Z512,Z4038,Z512,Z512⟩,Z1121,(R u121 Z2102 121),(R (R Z3104 u122 122) u128 128)⟩,⟨Z652,(R Z1339 u122 122),Z2258,Z3446⟩⟩,⟨⟨⟨Z178,Z3724,Z178,Z178⟩,(R u1 Z828 1),(R u127 (R u95 Z1595 95) 127),(R Z2461 u64 64)⟩,⟨⟨(R u65 Z430 65),Z3964,(R u65 Z430 65),(R u65 Z430 65)⟩,Z983,Z1866,Z2758⟩,⟨⟨Z546,Z4063,Z546,Z546⟩,Z1199,Z2148,(R (R Z3208 u125 125) u128 128)⟩,⟨Z696,(R Z1391 u123 123),Z2276,Z3503⟩⟩,⟨⟨⟨Z266,Z3782,Z266,Z266⟩,Z873,Z1712,Z2541⟩,⟨⟨Z458,Z3990,Z458,Z458⟩,Z1017,(R u101 Z1932 101),(R u57 Z2919 57)⟩,⟨⟨Z582,Z4132,Z582,Z582⟩,(R u57 Z1251 57),(R Z2220 u123 123),Z3334⟩,⟨(R u71 Z736 71),Z1436,Z2336,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3618,(R u1 Z37 1),(R u1 Z37 1)⟩,Z780,Z1531,Z2366⟩,⟨⟨(R u7 Z341 7),Z3868,(R u7 Z341 7),(R u7 Z341 7)⟩,Z904,Z1758,(R Z2593 u122 122)⟩,⟨⟨Z487,Z4018,Z487,Z487⟩,Z1079,(R (R Z2058 u103 103) u120 120),(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z626,Z4165,Z626,Z626⟩,Z1317,Z2240,Z3425⟩⟩,⟨⟨⟨Z87,Z3670,Z87,Z87⟩,Z802,Z1547,Z2389⟩,⟨⟨Z387,Z3948,Z387,Z387⟩,(R (R Z943 u3 3) u51 51),Z1842,(R u115 Z2681 115)⟩,⟨⟨Z520,Z4044,Z520,Z520⟩,Z1127,Z2117,(R u57 Z3123 57)⟩,⟨Z667,Z1361,Z2262,Z3455⟩⟩,⟨⟨⟨Z183,Z3753,Z183,Z183⟩,(R u65 Z843 65),(R (R (R Z1627 u28 28) u30 30) u31 31),(R Z2483 u111 111)⟩,⟨⟨Z443,Z3972,Z443,Z443⟩,(R Z992 u28 28),(R u37 Z1875 37),Z2771⟩,⟨⟨Z551,Z4072,Z551,Z551⟩,Z1220,(R Z2164 u122 122),Z3318⟩,⟨Z700,Z1424,(R u37 Z2291 37),Z3510⟩⟩,⟨⟨⟨Z287,Z3816,Z287,Z287⟩,Z878,Z1727,Z2557⟩,⟨⟨Z467,(R (R Z3995 u56 56) u120 120),Z467,Z467⟩,Z1021,(R u101 Z1936 101),(R u57 Z2923 57)⟩,⟨⟨Z590,Z4137,Z590,Z590⟩,(R u121 Z1268 121),Z2224,Z3341⟩,⟨(R u95 (R u71 Z748 71) 95),Z1440,Z2342,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3633,(R u1 Z43 1),(R u1 Z43 1)⟩,Z787,Z1535,Z2370⟩,⟨⟨Z360,Z3876,Z360,Z360⟩,Z908,Z1765,(R u119 (R u115 Z2632 115) 119)⟩,⟨⟨Z493,Z4026,Z493,Z493⟩,(R Z1097 u30 30),(R u57 Z2067 57),(R (R Z3077 u28 28) u64 64)⟩,⟨Z632,Z1325,Z2250,Z3432⟩⟩,⟨⟨⟨Z154,Z3708,Z154,Z154⟩,Z807,(R u95 Z1580 95),Z2435⟩,⟨⟨(R u1 Z398 1),Z3954,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u115 Z958 115),Z1846,Z2688⟩,⟨⟨Z526,Z4050,Z526,Z526⟩,(R u7 Z1141 7),Z2130,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R Z676 u30 30),(R Z1365 u28 28),Z2266,Z3472⟩⟩,⟨⟨⟨Z187,Z3759,Z187,Z187⟩,(R u65 Z851 65),(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z2487 u128 128)⟩,⟨⟨Z450,Z3977,Z450,Z450⟩,Z997,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z2796⟩,⟨⟨(R Z570 u28 28),Z4077,(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R Z1233 u87 87) u120 120),(R Z2169 u122 122),Z3322⟩,⟨Z704,Z1428,(R u101 Z2311 101),Z3522⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3835,(R Z295 u69 69),(R Z295 u69 69)⟩,Z882,(R Z1734 u33 33),(R Z2565 u58 58)⟩,⟨⟨Z473,Z4000,Z473,Z473⟩,Z1028,(R u101 Z1940 101),(R u57 Z2927 57)⟩,⟨⟨Z595,(R (R Z4143 u56 56) u120 120),Z595,Z595⟩,(R u121 Z1276 121),Z2228,Z3375⟩,⟨Z764,Z1446,Z2346,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3591,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z771,(R (R Z1471 u30 30) u31 31),Z2353⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3859,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z894,Z1751,Z2579⟩,⟨⟨Z480,Z4009,Z480,Z480⟩,(R Z1049 u5 5),Z2029,(R u121 Z2944 121)⟩,⟨⟨Z602,Z4150,Z602,Z602⟩,Z1288,Z2233,Z3386⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,Z795,Z1540,Z2375⟩,⟨⟨(R u71 Z365 71),Z3939,(R u71 Z365 71),(R u71 Z365 71)⟩,Z915,Z1818,Z2662⟩,⟨⟨Z500,Z4032,Z500,Z500⟩,Z1108,(R u121 Z2093 121),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨(R Z646 u69 69),(R Z1336 u122 122),Z2255,Z3439⟩⟩,⟨⟨⟨Z160,Z3716,Z160,Z160⟩,(R u1 Z814 1),(R u127 (R u95 Z1589 95) 127),(R Z2458 u64 64)⟩,⟨⟨(R u65 Z422 65),Z3961,(R u65 Z422 65),(R u65 Z422 65)⟩,Z974,Z1859,(R u37 Z2719 37)⟩,⟨⟨(R Z541 u67 67),Z4059,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1193,(R Z2142 u58 58),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z690,(R u95 Z1373 95),Z2271,Z3488⟩⟩,⟨⟨⟨Z247,Z3776,Z247,Z247⟩,Z868,Z1643,(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨Z455,Z3983,Z455,Z455⟩,Z1011,(R u37 Z1912 37),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z575,(R (R Z4110 u56 56) u120 120),Z575,Z575⟩,(R u57 Z1245 57),Z2198,Z3328⟩,⟨(R u7 Z720 7),Z1433,Z2332,Z3531⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3614,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z776,Z1527,Z2361⟩,⟨⟨(R u7 Z335 7),Z3863,(R u7 Z335 7),(R u7 Z335 7)⟩,Z901,Z1755,(R Z2589 u122 122)⟩,⟨⟨Z484,Z4014,Z484,Z484⟩,(R (R (R Z1075 u69 69) u87 87) u117 117),Z2048,(R u57 Z3015 57)⟩,⟨⟨(R Z620 u5 5),Z4156,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R Z1312 u28 28) u58 58),Z2237,Z3408⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3665,(R u65 Z69 65),(R u65 Z69 65)⟩,Z799,Z1544,Z2379⟩,⟨⟨(R u71 Z369 71),Z3943,(R u71 Z369 71),(R u71 Z369 71)⟩,Z922,Z1833,(R u115 Z2675 115)⟩,⟨⟨(R Z514 u3 3),Z4041,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1123,(R u121 Z2106 121),(R u57 Z3110 57)⟩,⟨Z656,(R Z1340 u122 122),Z2259,Z3449⟩⟩,⟨⟨⟨Z179,Z3742,Z179,Z179⟩,(R u1 Z830 1),(R u127 (R u95 Z1598 95) 127),Z2472⟩,⟨⟨Z436,Z3965,Z436,Z436⟩,Z986,Z1868,Z2760⟩,⟨⟨Z547,Z4067,Z547,Z547⟩,(R Z1205 u56 56),Z2152,(R (R Z3209 u122 122) u125 125)⟩,⟨Z697,Z1421,(R u37 Z2278 37),Z3505⟩⟩,⟨⟨⟨Z267,Z3783,Z267,Z267⟩,Z875,Z1723,Z2547⟩,⟨⟨Z459,Z3991,Z459,Z459⟩,Z1018,(R u101 Z1933 101),(R u57 Z2920 57)⟩,⟨⟨Z583,Z4133,Z583,Z583⟩,(R u57 Z1253 57),(R (R Z2221 u111 111) u123 123),Z3335⟩,⟨(R u95 (R u71 Z739 71) 95),Z1437,Z2339,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,Z782,Z1532,Z2367⟩,⟨⟨(R u7 Z342 7),Z3873,(R u7 Z342 7),(R u7 Z342 7)⟩,Z905,(R Z1760 u97 97),(R u119 (R u115 Z2621 115) 119)⟩,⟨⟨Z488,Z4019,Z488,Z488⟩,Z1080,(R (R Z2060 u103 103) u120 120),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨Z628,Z1319,Z2241,Z3427⟩⟩,⟨⟨⟨Z141,Z3689,Z141,Z141⟩,Z803,Z1550,(R Z2404 u39 39)⟩,⟨⟨(R u1 Z389 1),Z3951,(R u1 Z389 1),(R u1 Z389 1)⟩,Z945,Z1843,(R u115 Z2682 115)⟩,⟨⟨Z522,(R (R Z4046 u56 56) u120 120),Z522,Z522⟩,Z1128,Z2122,(R u57 Z3124 57)⟩,⟨(R Z673 u30 30),(R (R Z1362 u28 28) u31 31),Z2263,Z3456⟩⟩,⟨⟨⟨Z184,Z3754,Z184,Z184⟩,(R u65 Z845 65),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z2484 u111 111) u128 128)⟩,⟨⟨Z444,Z3973,Z444,Z444⟩,(R Z994 u28 28),(R u37 Z1885 37),Z2772⟩,⟨⟨Z553,Z4073,Z553,Z553⟩,Z1222,(R Z2166 u122 122),Z3319⟩,⟨Z701,Z1425,(R u37 Z2294 37),Z3512⟩⟩,⟨⟨⟨Z288,Z3823,Z288,Z288⟩,Z879,Z1728,Z2560⟩,⟨⟨Z469,Z3996,Z469,Z469⟩,Z1022,(R u101 Z1937 101),(R u57 Z2924 57)⟩,⟨⟨Z591,Z4138,Z591,Z591⟩,(R u121 Z1270 121),Z2225,Z3352⟩,⟨Z758,Z1441,Z2343,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3635,(R u1 Z44 1),(R u1 Z44 1)⟩,Z788,Z1536,Z2371⟩,⟨⟨(R u71 Z361 71),Z3877,(R u71 Z361 71),(R u71 Z361 71)⟩,Z909,(R (R (R (R Z1788 u3 3) u33 33) u39 39) u51 51),(R u115 Z2636 115)⟩,⟨⟨Z494,Z4027,Z494,Z494⟩,(R Z1098 u30 30),(R u57 Z2070 57),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩,⟨Z635,Z1326,Z2251,Z3433⟩⟩,⟨⟨⟨Z155,Z3710,Z155,Z155⟩,Z808,(R u95 Z1582 95),Z2439⟩,⟨⟨Z410,(R (R Z3956 u56 56) u120 120),Z410,Z410⟩,(R (R Z964 u67 67) u87 87),Z1849,Z2689⟩,⟨⟨Z529,Z4053,Z529,Z529⟩,Z1182,Z2135,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R Z678 u30 30),(R (R Z1366 u28 28) u31 31),Z2267,Z3475⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3760,(R Z188 u67 67),(R Z188 u67 67)⟩,Z859,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2488⟩,⟨⟨Z451,Z3978,Z451,Z451⟩,Z998,Z1905,Z2797⟩,⟨⟨(R Z571 u28 28),Z4105,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1235,Z2170,Z3324⟩,⟨(R u7 Z707 7),Z1429,(R u101 Z2320 101),Z3524⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3841,(R Z296 u69 69),(R Z296 u69 69)⟩,Z884,(R Z1735 u33 33),(R Z2566 u58 58)⟩,⟨⟨Z476,Z4001,Z476,Z476⟩,Z1032,(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨⟨Z596,Z4144,Z596,Z596⟩,(R u121 Z1277 121),Z2229,Z3380⟩,⟨Z765,Z1447,Z2347,Z3575⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
